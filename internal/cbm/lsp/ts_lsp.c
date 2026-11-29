/*
 * ts_lsp.c — TypeScript / JavaScript / JSX / TSX hybrid LSP type resolver.
 *
 * Phase 2 v1.0 resolver. Covers:
 *   - Categories 1–4: param type inference, return type propagation, method chaining,
 *                     multi-return / destructuring.
 *   - Categories 7–10: object literal property typing, type aliases, class field/method
 *                      dispatch (including `this`/`super`), interface dispatch.
 *   - Category 11 (partial): explicit/implicit generic instantiation via TEMPLATE types.
 *   - Category 12 (partial): hand-curated stdlib seeds (Promise, Array, Map, Set, etc.).
 *   - Category 13: optional chaining `obj?.member()` propagates type through.
 *   - Category 14: `await p` unwraps `Promise<T>` → T.
 *   - Category 15 (partial): `typeof` narrowing inside `if`/ternary.
 *   - Category 16: union member access tries each branch.
 *   - Category 17: literal types (string/number/bool literal types map to BUILTIN).
 *   - Category 20: imports surface `module.symbol` resolution against the registry.
 *   - Category 25: emits unresolved-call diagnostics (confidence 0).
 *
 * Cross-file (Phase 3) merges defs project-wide before per-file resolution; see
 * cbm_batch_ts_lsp_cross.
 *
 * Conventions (mirrors c_lsp / go_lsp):
 *   - Persistent results use ctx->arena; temporary walk/index buffers use tracked allocations.
 *   - ts_emit_resolved_call requires a non-NULL enclosing_func_qn — module top-level
 *     code is walked with the module QN as the caller, matching the extractor.
 *   - eval_depth caps at TS_LSP_MAX_EVAL_DEPTH to defend against pathological recursion.
 */

#include "ts_lsp.h"
#include <limits.h>
#include "../helpers.h" // cbm_ts_field_object_member
#include "lsp_work.h"
#include "../../../src/foundation/platform.h"
// Relative, not "foundation/log.h": this file is compiled into the lsp_all.c unity TU, whose
// rule carries only -Iinternal/cbm and not -Isrc. kotlin_lsp.c reaches a foundation header the
// same way.
#include "../../../src/foundation/log.h" // cbm_log_debug -- ts.resolve.* call-resolution tracing
#include "../../../src/foundation/mem_core.h"
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* TEST HOOK: full per-file cross-registry builds (stdlib + every cross-file
 * def registered + finalized, per file). This is the sequential-mode quadratic
 * that ground an 81k-file TS corpus for hours — the shared-registry dispatch
 * must keep it at ZERO; any nonzero count means a resolve path regressed to
 * the per-file build. */
static _Atomic long g_ts_full_reg_builds;
long cbm_ts_full_registry_builds(void) {
    return atomic_load(&g_ts_full_reg_builds);
}
void cbm_ts_full_registry_builds_reset(void) {
    atomic_store(&g_ts_full_reg_builds, 0);
}

/* Dynamic work budget for parse_ts_type_text (thread-local, reset at every
 * per-file/per-build entry point). The type-text parser is self-recursive
 * over string SLICES and re-derives lengths per call, so an adversarial or
 * generated type text can cost far more than its bytes suggest. Instead of
 * a fixed depth cap, the total work SCALES WITH THE INPUT: budget =
 * 1M + 64 x source_len units, each call charging 1 + slice_len/16 — i.e.
 * total scanned bytes are bounded at ~1024x the source size, generous
 * enough that no real-world file ever hits it. CBM_TS_TYPE_BUDGET (absolute
 * units) overrides. On exhaustion: WARN once per window, then return
 * UNKNOWN — the same graceful degradation the parser already uses for
 * constructs it does not model. -1 = unlimited (no entry point armed it). */
static _Thread_local long g_ts_type_budget = -1;
static _Thread_local bool g_ts_type_budget_warned;
#ifdef CBM_ENABLE_TEST_SEAMS
static _Thread_local unsigned long g_ts_signature_lookup_work;
static _Thread_local int g_ts_max_member_lookup_steps;
static _Thread_local int g_ts_max_method_lookup_steps;
#endif

static void ts_type_budget_reset(size_t source_len) {
    const char *e = cbm_runtime_getenv("CBM_TS_TYPE_BUDGET");
    if (e && e[0]) {
        long v = atol(e);
        g_ts_type_budget = (v > 0) ? v : -1;
    } else {
        g_ts_type_budget = 1000000 + (long)source_len * 64;
    }
    g_ts_type_budget_warned = false;
}

/* Bumped on every degraded eval return (depth cap or budget exhaustion). An
 * evaluation whose subtree bumped this counter must NOT be memoized: its value
 * embeds the degradation, and first-eval-wins would freeze it for call sites
 * that could have evaluated the node fully. */
static _Thread_local unsigned long g_ts_eval_degraded;

/* Expression-type memo (per file): node.id -> evaluated CBMType.
 *
 * ts_signature_for_call re-evaluates a call's argument expressions while
 * resolving overloads, and boolean/spread chains re-enter the same
 * subexpression once per enclosing alternative — the TS suite's
 * objectSpreadRepeatedComplexity.js builds a union of 2^(n-1) members and
 * measured 11+ s for a 3.6 KB file while emitting the same 5-node graph
 * v0.9.0 emits in 0.14 s. Expression types are position-pure within a file
 * pass (one node = one scope path, and the per-file walk is single-threaded
 * and deterministic), so one eval per node is the correct semantics, not a
 * cache trade-off. Degraded results are never stored (see
 * g_ts_eval_degraded). Arena-backed, linear-probed, power-of-two capacity;
 * grows by rehash and dies with the file pass. */
typedef struct TsEvalMemo {
    const void **keys; /* TSNode.id; NULL = empty slot */
    const CBMType **vals;
    uint32_t cap;
    uint32_t count;
} TsEvalMemo;

static uint32_t ts_memo_slot(const TsEvalMemo *m, const void *id) {
    uint64_t x = (uint64_t)(uintptr_t)id;
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    uint32_t i = (uint32_t)x & (m->cap - 1);
    while (m->keys[i] && m->keys[i] != id)
        i = (i + 1) & (m->cap - 1);
    return i;
}

static const CBMType *ts_memo_get(const TsEvalMemo *m, const void *id) {
    if (!m || !m->cap)
        return NULL;
    uint32_t i = ts_memo_slot(m, id);
    return m->keys[i] ? m->vals[i] : NULL;
}

static void ts_memo_put_in(TSLSPContext *ctx, TsEvalMemo **slot, const void *id,
                           const CBMType *t) {
    TsEvalMemo *m = *slot;
    if (!m) {
        m = (TsEvalMemo *)cbm_arena_alloc(ctx->arena, sizeof(*m));
        if (!m)
            return;
        m->cap = 1024;
        m->count = 0;
        m->keys = (const void **)cbm_arena_alloc(ctx->arena, m->cap * sizeof(*m->keys));
        m->vals = (const CBMType **)cbm_arena_alloc(ctx->arena, m->cap * sizeof(*m->vals));
        if (!m->keys || !m->vals)
            return;
        memset(m->keys, 0, m->cap * sizeof(*m->keys));
        memset(m->vals, 0, m->cap * sizeof(*m->vals));
        *slot = m;
    }
    if (m->count * 10 >= m->cap * 7) { /* grow at 70% load */
        TsEvalMemo bigger = {0};
        bigger.cap = m->cap * 2;
        bigger.keys = (const void **)cbm_arena_alloc(ctx->arena, bigger.cap * sizeof(*bigger.keys));
        bigger.vals =
            (const CBMType **)cbm_arena_alloc(ctx->arena, bigger.cap * sizeof(*bigger.vals));
        if (!bigger.keys || !bigger.vals)
            return; /* keep serving from the full table; stores stop */
        memset(bigger.keys, 0, bigger.cap * sizeof(*bigger.keys));
        memset(bigger.vals, 0, bigger.cap * sizeof(*bigger.vals));
        for (uint32_t i = 0; i < m->cap; i++) {
            if (!m->keys[i])
                continue;
            uint32_t j = ts_memo_slot(&bigger, m->keys[i]);
            bigger.keys[j] = m->keys[i];
            bigger.vals[j] = m->vals[i];
        }
        bigger.count = m->count;
        *m = bigger; /* old arrays stay in the arena */
    }
    uint32_t i = ts_memo_slot(m, id);
    if (!m->keys[i]) {
        m->keys[i] = id;
        m->vals[i] = t;
        m->count++;
    }
}

static void ts_memo_put(TSLSPContext *ctx, const void *id, const CBMType *t) {
    ts_memo_put_in(ctx, &ctx->eval_memo, id, t);
}

#ifdef CBM_ENABLE_TEST_SEAMS
/* Complexity-regression seam: expose the thread's remaining eval budget and
 * the warned flag after a cbm_run_ts_lsp call. Budget units consumed are a
 * deterministic work counter — the memo turns the spread-bomb class from
 * O(2^n) evals into O(nodes), which tests assert without wall-clock. */
long cbm_ts_lsp_test_budget_remaining(void) {
    return g_ts_type_budget;
}
bool cbm_ts_lsp_test_budget_warned(void) {
    return g_ts_type_budget_warned;
}
unsigned long cbm_ts_lsp_test_signature_lookup_work(void) {
    return g_ts_signature_lookup_work;
}
int cbm_ts_lsp_test_max_member_lookup_steps(void) {
    return g_ts_max_member_lookup_steps;
}
int cbm_ts_lsp_test_max_method_lookup_steps(void) {
    return g_ts_max_method_lookup_steps;
}
#endif

#define TS_LSP_MAX_EVAL_DEPTH 64
#define TS_LSP_FIELD_LEN(s) ((uint32_t)(sizeof(s) - 1))
#define TS_LSP_OBJECT_DEPTH_MAX 16 /* nested object literals walked for keyed functions */
#define TS_LSP_HOLDER_DEPTH_MAX 32 /* `a.b[c].d` links spelled out for a written holder */

// Tree-sitter grammar entry points for the three TS dialects (compiled into the binary).
extern const TSLanguage *tree_sitter_typescript(void);
extern const TSLanguage *tree_sitter_tsx(void);
extern const TSLanguage *tree_sitter_javascript(void);

// ── Forward declarations ──────────────────────────────────────────────────────

static const CBMType *parse_ts_type_text(CBMArena *arena, const char *text, const char *module_qn);
static void ts_bind_object_pattern_typed(TSLSPContext *ctx, TSNode pat, const CBMType *t);

/* True when embedded part `i` of `rt` does not carry member `name`: an intersection's
 * `Omit<A, "name">` or `Pick<A, "other">` (CBMRegisteredType.embedded_keys, index v64). */
static bool ts_embedded_hides(const CBMRegisteredType *rt, int i, const char *name) {
    const char *keys = rt->embedded_keys ? rt->embedded_keys[i] : NULL;
    if (!keys || !name)
        return false;
    size_t nl = strlen(name);
    bool listed = false;
    for (const char *p = keys + 1; *p && !listed;) {
        const char *e = strchr(p, '|');
        size_t kl = e ? (size_t)(e - p) : strlen(p);
        listed = kl == nl && memcmp(p, name, nl) == 0;
        p += kl + (e ? 1 : 0);
    }
    return keys[0] == '-' ? listed : !listed;
}

/* Sizes for the published inferred-return text (ts_publish_inferred_returns). */
enum { TS_PUB_MAX_PROPS = 16, TS_PUB_TEXT_BUF = 2048 };
static void process_node(TSLSPContext *ctx, TSNode node);
static void ts_process_class_decorators(TSLSPContext *ctx, TSNode holder);
static const char *ts_held_caller_qn(TSLSPContext *ctx, TSNode fn, const char *key);
static const char *ts_fn_expr_caller_qn(TSLSPContext *ctx, TSNode fn);
static void process_function_body(TSLSPContext *ctx, TSNode body, const char *func_qn,
                                  const char *class_qn);
static const CBMType *type_of_identifier(TSLSPContext *ctx, const char *name);
static void ts_note_context(TSLSPContext *ctx, TSNode value, const CBMType *expected, int depth,
                            bool foreign);
static const CBMType *lookup_member_type(TSLSPContext *ctx, const CBMType *recv, const char *name);
static const CBMRegisteredFunc *lookup_method(TSLSPContext *ctx, const CBMType *recv,
                                              const char *method_name);
typedef struct TSLookupState TSLookupState;
static const CBMRegisteredFunc *lookup_method_at(TSLSPContext *ctx, const CBMType *recv,
                                                 const char *method_name, int depth,
                                                 TSLookupState *state);
static char *node_text(TSLSPContext *ctx, TSNode node);

/* The language the extractors' shared name rules take for this file (TSX names as TS). */
static inline CBMLanguage ts_lsp_lang(const TSLSPContext *ctx) {
    return ctx->js_mode ? CBM_LANG_JAVASCRIPT : CBM_LANG_TYPESCRIPT;
}

// Collect a node's children into an arena array via a single O(n) cursor pass.
// Returns NULL (and sets *out_n=0) for a childless node or on OOM. Use this in
// place of the `for (i=0; i<count; i++) ts_node_child(node, i)` idiom: in
// tree-sitter ts_node_child(node, i) is O(i), so that loop is O(n²) on a wide
// node — e.g. a program root holding hundreds of thousands of top-level nodes
// (the reallyLargeFile.ts fixture is 583K lines of comment markup → 583K
// children, which made the per-file LSP passes run for ~133 minutes).
static TSNode *collect_children(CBMArena *arena, TSNode node, uint32_t *out_n) {
    uint32_t nc = ts_node_child_count(node);
    *out_n = 0;
    if (nc == 0)
        return NULL;
    TSNode *kids = (TSNode *)cbm_arena_alloc(arena, (size_t)nc * sizeof(TSNode));
    if (!kids)
        return NULL;
    uint32_t kn = 0;
    TSTreeCursor cur = ts_tree_cursor_new(node);
    if (ts_tree_cursor_goto_first_child(&cur)) {
        do {
            kids[kn++] = ts_tree_cursor_current_node(&cur);
        } while (kn < nc && ts_tree_cursor_goto_next_sibling(&cur));
    }
    ts_tree_cursor_delete(&cur);
    *out_n = kn;
    return kids;
}
static const CBMType *simplify_type(TSLSPContext *ctx, const CBMType *t);
static const CBMType *unwrap_passthrough_template(const CBMType *t);

// ── Helpers ───────────────────────────────────────────────────────────────────

static char *node_text(TSLSPContext *ctx, TSNode node) {
    return cbm_node_text(ctx->arena, node, ctx->source);
}

static bool node_kind_is(TSNode node, const char *kind) {
    if (ts_node_is_null(node))
        return false;
    return strcmp(ts_node_type(node), kind) == 0;
}

// Find the first named child of `node` whose kind matches one of the listed kinds.
static TSNode find_first_kind(TSNode node, const char *kind) {
    if (ts_node_is_null(node))
        return node;
    uint32_t nc = ts_node_named_child_count(node);
    for (uint32_t i = 0; i < nc; i++) {
        TSNode c = ts_node_named_child(node, i);
        if (!ts_node_is_null(c) && strcmp(ts_node_type(c), kind) == 0)
            return c;
    }
    TSNode null_node = {0};
    return null_node;
}

/* `reason` carries the name written at the site when it differs from the
 * callee's leaf (`bar()` through `import { foo as bar }`): the pipeline joins an
 * alias strategy by that name instead of by the callee QN's last segment. */
static void ts_emit_resolved_call_reason_at(TSLSPContext *ctx, const char *callee_qn,
                                            const char *strategy, float confidence,
                                            const char *reason, TSNode site) {
    if (!ctx || !ctx->resolved_calls || !callee_qn || !ctx->enclosing_func_qn)
        return;
    CBMResolvedCall rc = {0};
    rc.caller_qn = ctx->enclosing_func_qn;
    rc.callee_qn = callee_qn;
    rc.strategy = strategy ? strategy : "lsp_ts";
    rc.confidence = confidence;
    rc.reason = reason;
    rc.kind = CBM_RESOLVED_INVOCATION;
    if (!ts_node_is_null(site)) {
        rc.site_start_byte = ts_node_start_byte(site);
        rc.site_end_byte = ts_node_end_byte(site);
    }
    cbm_resolvedcall_push(ctx->resolved_calls, ctx->arena, rc);
}

static void ts_emit_resolved_call_at(TSLSPContext *ctx, const char *callee_qn, const char *strategy,
                                     float confidence, TSNode site) {
    ts_emit_resolved_call_reason_at(ctx, callee_qn, strategy, confidence, NULL, site);
}

// A call bound to a registered function. A builtin target (console.log, Array.map)
// reports "lsp_ts_stdlib" instead of the site's strategy: the pipeline then knows the call
// leaves the project and must not be re-bound to a same-named project symbol.
static void ts_emit_func_call_at(TSLSPContext *ctx, const CBMRegisteredFunc *f,
                                 const char *strategy, float confidence, TSNode site) {
    if (!f)
        return;
    if (f->flags & CBM_FUNC_FLAG_TS_BUILTIN)
        strategy = "lsp_ts_stdlib";
    ts_emit_resolved_call_at(ctx, f->qualified_name, strategy, confidence, site);
}

/* A call through an import, written as `written`. Under a rename (`import { A as
 * B }`, B written) the target's own name is A, and the pipeline joins a resolved
 * call to its call site by name: so the row says "lsp_import_alias" and carries
 * the written name as its reason, the join the Python resolver already uses for
 * aliases (lsp_resolve.h cbm_pipeline_invocation_reason_join_strategy). An
 * unrenamed import keeps `strategy`. */
static void ts_emit_import_call_at(TSLSPContext *ctx, const CBMRegisteredFunc *f,
                                   const char *written, const char *strategy, float confidence,
                                   TSNode site) {
    if (!f || !f->qualified_name || !written || (f->flags & CBM_FUNC_FLAG_TS_BUILTIN)) {
        ts_emit_func_call_at(ctx, f, strategy, confidence, site);
        return;
    }
    const char *dot = strrchr(f->qualified_name, '.');
    const char *leaf = dot ? dot + 1 : f->qualified_name;
    if (strcmp(leaf, written) == 0 || !ctx || !ctx->resolved_calls || !ctx->enclosing_func_qn) {
        ts_emit_func_call_at(ctx, f, strategy, confidence, site);
        return;
    }
    CBMResolvedCall rc = {0};
    rc.caller_qn = ctx->enclosing_func_qn;
    rc.callee_qn = f->qualified_name;
    rc.strategy = "lsp_import_alias";
    rc.confidence = confidence;
    rc.reason = cbm_arena_strdup(ctx->arena, written);
    rc.kind = CBM_RESOLVED_INVOCATION;
    if (!ts_node_is_null(site)) {
        rc.site_start_byte = ts_node_start_byte(site);
        rc.site_end_byte = ts_node_end_byte(site);
    }
    cbm_resolvedcall_push(ctx->resolved_calls, ctx->arena, rc);
}

/* `reason` (may be NULL) is the written name the pipeline joins on, for a
 * strategy cbm_pipeline_reference_reason_matches accepts. */
static void ts_emit_resolved_reference_reason(TSLSPContext *ctx, const char *callee_qn,
                                              const char *strategy, float confidence,
                                              const char *reason, TSNode site) {
    if (!ctx || !ctx->resolved_calls || !callee_qn || !ctx->enclosing_func_qn ||
        ts_node_is_null(site)) {
        return;
    }
    CBMResolvedCall rc = {0};
    rc.caller_qn = ctx->enclosing_func_qn;
    rc.callee_qn = callee_qn;
    rc.strategy = strategy ? strategy : "lsp_ts_value_reference";
    rc.confidence = confidence;
    rc.reason = reason ? cbm_arena_strdup(ctx->arena, reason) : NULL;
    rc.kind = CBM_RESOLVED_CALL_REFERENCE;
    rc.site_start_byte = ts_node_start_byte(site);
    rc.site_end_byte = ts_node_end_byte(site);
    cbm_resolvedcall_push(ctx->resolved_calls, ctx->arena, rc);
}

static void ts_emit_resolved_reference(TSLSPContext *ctx, const char *callee_qn,
                                       const char *strategy, float confidence, TSNode site) {
    ts_emit_resolved_reference_reason(ctx, callee_qn, strategy, confidence, NULL, site);
}

static void ts_emit_unresolved_call_at(TSLSPContext *ctx, const char *expr_text, const char *reason,
                                       TSNode site) {
    if (!ctx || !ctx->resolved_calls || !ctx->enclosing_func_qn)
        return;
    CBMResolvedCall rc = {0};
    rc.caller_qn = ctx->enclosing_func_qn;
    rc.callee_qn = expr_text ? expr_text : "?";
    rc.strategy = "lsp_unresolved";
    rc.confidence = 0.0f;
    rc.reason = reason;
    rc.kind = CBM_RESOLVED_INVOCATION;
    if (!ts_node_is_null(site)) {
        rc.site_start_byte = ts_node_start_byte(site);
        rc.site_end_byte = ts_node_end_byte(site);
    }
    cbm_resolvedcall_push(ctx->resolved_calls, ctx->arena, rc);
}

// Parse a textual TS type into a CBMType. Pragmatic v1: handle the common cases
// (identifier, qualified.identifier, T[], T<U,V>, Promise<T>, T | U, T & U, predefined).
// Anything more complex falls back to NAMED with the original text.
//
// Trims leading whitespace, leading ":" (TS type-annotation prefix produced by
// `cbm_node_text` on a `type_annotation` AST node), and trailing whitespace/`;`.
static bool ts_type_text_space(char c) {
    return c == ' ' || c == '\t' || c == '\n' || c == '\r';
}

/* True when `>` at text[i] closes a bracket, not the arrow of `=>`. */
static bool ts_type_text_closes_angle(const char *text, size_t i) {
    return text[i] == '>' && !(i > 0 && text[i - 1] == '=');
}

/* The index of the `]` that closes the `[` at text[0], or (size_t)-1. */
static size_t ts_type_text_bracket_close(const char *text, size_t len) {
    int depth = 0;
    for (size_t i = 0; i < len; i++) {
        if (text[i] == '[') {
            depth++;
        } else if (text[i] == ']' && --depth == 0) {
            return i;
        }
    }
    return (size_t)-1;
}

/* The index of the `}` that closes the `{` at text[0], or (size_t)-1. */
static size_t ts_type_text_brace_close(const char *text, size_t len) {
    int depth = 0;
    for (size_t i = 0; i < len; i++) {
        if (text[i] == '{') {
            depth++;
        } else if (text[i] == '}' && --depth == 0) {
            return i;
        }
    }
    return (size_t)-1;
}

/* An object type literal `{ a: T; b?: U; m(x: X): R; readonly c: V }`, text[0] `{` and
 * text[len - 1] its `}`: each named property is its type and each method a FUNC
 * returning its declared type. So a member typed inline inside an intersection or a
 * union (`deps: Deps & { audit: Pick<AuditService, "info"> }`) is found by
 * lookup_member_type like one in a parameter's own annotation (bind_parameter, which
 * builds the same type from the AST). Before, any text starting `{` was unknown,
 * which also made the whole `{...} | null` unknown. Index and call signatures,
 * getters and setters are skipped; method parameters are not read. */
static const CBMType *parse_ts_object_type_text(CBMArena *arena, const char *text, size_t len,
                                                const char *module_qn) {
    enum { TS_OBJ_TEXT_MAX = 32 };
    const char *names[TS_OBJ_TEXT_MAX + 1] = {0};
    const CBMType *types[TS_OBJ_TEXT_MAX + 1] = {0};
    int n = 0;
    size_t end = len - 1;
    size_t i = 1;
    while (i < end && n < TS_OBJ_TEXT_MAX) {
        /* One member: up to a `;`, `,` or line break outside any bracket. */
        size_t start = i;
        int depth = 0;
        for (; i < end; i++) {
            char c = text[i];
            if (c == '{' || c == '(' || c == '<' || c == '[') {
                depth++;
            } else if (c == '}' || c == ')' || c == ']' || ts_type_text_closes_angle(text, i)) {
                depth--;
            } else if (depth == 0 && (c == ';' || c == ',' || c == '\n')) {
                break;
            }
        }
        size_t mend = i;
        i++;
        while (start < mend && ts_type_text_space(text[start]))
            start++;
        while (mend > start && ts_type_text_space(text[mend - 1]))
            mend--;
        if (mend - start > 9 && memcmp(text + start, "readonly ", 9) == 0) {
            start += 9;
            while (start < mend && ts_type_text_space(text[start]))
                start++;
        }
        if (start >= mend)
            continue;
        size_t ns = start;
        size_t ne = start;
        const char *name = NULL;
        if (text[ns] == '"' || text[ns] == '\'') {
            ne = ns + 1;
            while (ne < mend && text[ne] != text[ns])
                ne++;
            if (ne >= mend)
                continue;
            name = cbm_arena_strndup(arena, text + ns + 1, ne - ns - 1);
            ne++;
        } else {
            while (ne < mend &&
                   ((text[ne] >= 'a' && text[ne] <= 'z') || (text[ne] >= 'A' && text[ne] <= 'Z') ||
                    (text[ne] >= '0' && text[ne] <= '9') || text[ne] == '_' || text[ne] == '$'))
                ne++;
            if (ne == ns)
                continue; /* `[key: string]: T`, `(x): R`, `new (...)` */
            name = cbm_arena_strndup(arena, text + ns, ne - ns);
        }
        size_t p = ne;
        while (p < mend && ts_type_text_space(text[p]))
            p++;
        if (p < mend && text[p] == '?')
            p++;
        while (p < mend && ts_type_text_space(text[p]))
            p++;
        if (p >= mend || !name)
            continue;
        const CBMType *mt = NULL;
        if (text[p] == ':') {
            mt = parse_ts_type_text(arena, cbm_arena_strndup(arena, text + p + 1, mend - p - 1),
                                    module_qn);
        } else if (text[p] == '(' || text[p] == '<') {
            size_t k = p;
            if (text[k] == '<') {
                int d = 0;
                for (; k < mend; k++) {
                    if (text[k] == '<') {
                        d++;
                    } else if (ts_type_text_closes_angle(text, k) && --d == 0) {
                        k++;
                        break;
                    }
                }
            }
            while (k < mend && text[k] != '(')
                k++;
            size_t close = (size_t)-1;
            int d = 0;
            for (size_t j = k; j < mend; j++) {
                if (text[j] == '(') {
                    d++;
                } else if (text[j] == ')' && --d == 0) {
                    close = j;
                    break;
                }
            }
            if (close == (size_t)-1)
                continue;
            size_t r = close + 1;
            while (r < mend && ts_type_text_space(text[r]))
                r++;
            const CBMType *ret =
                (r < mend && text[r] == ':')
                    ? parse_ts_type_text(arena, cbm_arena_strndup(arena, text + r + 1, mend - r - 1),
                                         module_qn)
                    : cbm_type_unknown();
            const char *no_names[1] = {NULL};
            const CBMType *no_params[1] = {NULL};
            const CBMType *rets[2] = {ret, NULL};
            mt = cbm_type_func(arena, no_names, no_params, rets);
        } else {
            continue; /* `get x(): T` / `set x(v)` */
        }
        names[n] = name;
        types[n] = mt ? mt : cbm_type_unknown();
        n++;
    }
    names[n] = NULL;
    types[n] = NULL;
    return cbm_type_object_lit(arena, names, types, NULL, NULL);
}

static const CBMType *parse_ts_type_text(CBMArena *arena, const char *text, const char *module_qn) {
    if (!text || !text[0])
        return cbm_type_unknown();

    // Strip leading whitespace, then a leading ':' (type annotation), then more whitespace.
    while (*text == ' ' || *text == '\t' || *text == '\n' || *text == '\r')
        text++;
    if (*text == ':')
        text++;
    while (*text == ' ' || *text == '\t' || *text == '\n' || *text == '\r')
        text++;

    size_t len = strlen(text);
    while (len > 0 && (text[len - 1] == ' ' || text[len - 1] == '\t' || text[len - 1] == '\n' ||
                       text[len - 1] == '\r' || text[len - 1] == ';' || text[len - 1] == ','))
        len--;
    if (len == 0)
        return cbm_type_unknown();

    /* Dynamic budget (see g_ts_type_budget): charge proportional to this
     * slice; on exhaustion degrade to UNKNOWN instead of grinding. */
    if (g_ts_type_budget >= 0) {
        g_ts_type_budget -= 1 + (long)(len / 16);
        if (g_ts_type_budget < 0) {
            if (!g_ts_type_budget_warned) {
                g_ts_type_budget_warned = true;
                fprintf(stderr,
                        "  [tslsp] type-text parse budget exhausted (module %s); "
                        "returning unknown\n",
                        module_qn ? module_qn : "?");
            }
            return cbm_type_unknown();
        }
    }

    /* The `readonly` type operator (`readonly T[]`, `readonly [A, B]`) removes only
     * mutators, which a compiling call never reaches, so the type reads as its operand.
     * Kept, the text parsed as a NAMED `readonly T` and the element type was lost. */
    if (len > 9 && memcmp(text, "readonly", 8) == 0 && (text[8] == ' ' || text[8] == '\t')) {
        char *operand = cbm_arena_strndup(arena, text + 9, len - 9);
        return operand ? parse_ts_type_text(arena, operand, module_qn) : cbm_type_unknown();
    }

    // Function type `(params) => returnType` (TS function type literal).
    if (text[0] == '(') {
        int depth = 0;
        size_t close = (size_t)-1;
        for (size_t i = 0; i < len; i++) {
            if (text[i] == '(')
                depth++;
            else if (text[i] == ')') {
                depth--;
                if (depth == 0) {
                    close = i;
                    break;
                }
            }
        }
        if (close == (size_t)-1)
            return cbm_type_unknown();
        size_t after = close + 1;
        while (after < len && (text[after] == ' ' || text[after] == '\t'))
            after++;
        if (after + 2 <= len && text[after] == '=' && text[after + 1] == '>') {
            // Parse return type.
            const char *ret_text = text + after + 2;
            const CBMType *ret = parse_ts_type_text(arena, ret_text, module_qn);

            // Parse params: split by top-level commas, each "name: type" or just "type".
            const char *fn_param_names[16] = {0};
            const CBMType *fn_param_types[16] = {0};
            int pc = 0;
            const char *params_text = text + 1;
            size_t params_len = close - 1;
            if (params_len > 0) {
                size_t start = 0;
                int pdepth = 0;
                for (size_t i = 0; i <= params_len && pc < 15; i++) {
                    char c = (i < params_len) ? params_text[i] : ',';
                    if (c == '(' || c == '<' || c == '[' || c == '{')
                        pdepth++;
                    else if (c == ')' || c == ']' || c == '}' ||
                             (i < params_len && ts_type_text_closes_angle(params_text, i)))
                        pdepth--;
                    else if (c == ',' && pdepth == 0) {
                        if (i > start) {
                            char *part = cbm_arena_strndup(arena, params_text + start, i - start);
                            char *colon = strchr(part, ':');
                            if (colon) {
                                *colon = '\0';
                                const char *nm = part;
                                while (*nm == ' ' || *nm == '\t')
                                    nm++;
                                size_t nl = strlen(nm);
                                while (nl > 0 && (nm[nl - 1] == ' ' || nm[nl - 1] == '?'))
                                    nl--;
                                /* `(this: Ctx, p: P) => void`: `this` takes no argument. */
                                if (nl == 4 && memcmp(nm, "this", 4) == 0) {
                                    start = i + 1;
                                    continue;
                                }
                                fn_param_names[pc] = cbm_arena_strndup(arena, nm, nl);
                                fn_param_types[pc] =
                                    parse_ts_type_text(arena, colon + 1, module_qn);
                            } else {
                                fn_param_names[pc] = cbm_arena_sprintf(arena, "_%d", pc);
                                fn_param_types[pc] = parse_ts_type_text(arena, part, module_qn);
                            }
                            pc++;
                        }
                        start = i + 1;
                    }
                }
            }
            fn_param_names[pc] = NULL;
            fn_param_types[pc] = NULL;
            const CBMType *rets[2] = {ret, NULL};
            return cbm_type_func(arena, fn_param_names, fn_param_types, rets);
        }
        /* `(T)` reads as T. `((p: T) => void) | null`, `(A | B)[]`: split below. Anything
         * else after the parenthesis (`(typeof rows)[number]`) is no type this parser
         * reads: unknown, so what the value infers stands. */
        if (close == len - 1) {
            char *inner = cbm_arena_strndup(arena, text + 1, len - 2);
            return inner ? parse_ts_type_text(arena, inner, module_qn) : cbm_type_unknown();
        }
        size_t rest = close + 1;
        for (;;) {
            while (rest < len && ts_type_text_space(text[rest]))
                rest++;
            if (rest + 1 >= len || text[rest] != '[' || text[rest + 1] != ']')
                break;
            rest += 2;
        }
        if (rest < len && text[rest] != '|' && text[rest] != '&')
            return cbm_type_unknown();
    }

    /* `{=name:QN;name:QN}`: an inferred return object another file published
     * (ts_publish_inferred_returns), resolved by the cross-file collector
     * (pxc_ts_resolve_return_shape). Each QN is already qualified. */
    if (len > 3 && text[0] == '{' && text[1] == '=' && text[len - 1] == '}') {
        const char *names[TS_PUB_MAX_PROPS + 1] = {0};
        const CBMType *types[TS_PUB_MAX_PROPS + 1] = {0};
        int n = 0;
        size_t i = 2;
        while (i < len - 1 && n < TS_PUB_MAX_PROPS) {
            size_t colon = i;
            while (colon < len - 1 && text[colon] != ':')
                colon++;
            size_t end = colon;
            while (end < len - 1 && text[end] != ';')
                end++;
            if (colon >= end || colon == i)
                break;
            names[n] = cbm_arena_strndup(arena, text + i, colon - i);
            types[n] = cbm_type_named(arena, cbm_arena_strndup(arena, text + colon + 1,
                                                               end - colon - 1));
            n++;
            i = end + 1;
        }
        return n > 0 ? cbm_type_object_lit(arena, names, types, NULL, NULL) : cbm_type_unknown();
    }
    /* Object type literal `{...}`: the whole text is one (parse_ts_object_type_text), or
     * it is the first member of a union or intersection (`{...} | null`), split below. */
    if (text[0] == '{') {
        size_t close = ts_type_text_brace_close(text, len);
        if (close == len - 1)
            return parse_ts_object_type_text(arena, text, len, module_qn);
        if (close == (size_t)-1)
            return cbm_type_unknown();
    }

    // TS polymorphic `this` return type: emit a TYPE_PARAM("this") sentinel that
    // ts_eval_expr_type / lookup_method substitute back to the actual receiver at
    // call site. Used by fluent-builder patterns: `class C { a(): this { ... } }`.
    if (len == 4 && memcmp(text, "this", 4) == 0) {
        return cbm_type_type_param(arena, "this");
    }

    // Conditional type `T extends U ? X : Y` — split on top-level " extends "
    // (followed downstream by " ? " and " : "). Detection: must have all three
    // keywords at depth 0, in order.
    {
        int depth = 0;
        size_t ext_pos = (size_t)-1;
        size_t q_pos = (size_t)-1;
        size_t colon_pos = (size_t)-1;
        for (size_t i = 0; i < len; i++) {
            char c = text[i];
            if (c == '<' || c == '[' || c == '(' || c == '{')
                depth++;
            else if (ts_type_text_closes_angle(text, i) || c == ']' || c == ')' || c == '}')
                depth--;
            if (depth != 0)
                continue;
            if (ext_pos == (size_t)-1 && i > 0 && text[i] == ' ' && i + 9 <= len &&
                memcmp(text + i, " extends ", 9) == 0) {
                ext_pos = i;
                i += 8;
                continue;
            }
            if (ext_pos != (size_t)-1 && q_pos == (size_t)-1 && i + 3 <= len && text[i] == ' ' &&
                text[i + 1] == '?' && text[i + 2] == ' ') {
                q_pos = i;
                i += 2;
                continue;
            }
            if (q_pos != (size_t)-1 && colon_pos == (size_t)-1 && i + 3 <= len && text[i] == ' ' &&
                text[i + 1] == ':' && text[i + 2] == ' ') {
                colon_pos = i;
                break;
            }
        }
        if (ext_pos != (size_t)-1 && q_pos != (size_t)-1 && colon_pos != (size_t)-1) {
            char *check_text = cbm_arena_strndup(arena, text, ext_pos);
            char *extends_text =
                cbm_arena_strndup(arena, text + ext_pos + 9, q_pos - (ext_pos + 9));
            char *true_text = cbm_arena_strndup(arena, text + q_pos + 3, colon_pos - (q_pos + 3));
            char *false_text =
                cbm_arena_strndup(arena, text + colon_pos + 3, len - (colon_pos + 3));
            const CBMType *check = parse_ts_type_text(arena, check_text, module_qn);
            const CBMType *extends = parse_ts_type_text(arena, extends_text, module_qn);
            const CBMType *true_branch = parse_ts_type_text(arena, true_text, module_qn);
            const CBMType *false_branch = parse_ts_type_text(arena, false_text, module_qn);
            return cbm_type_conditional(arena, check, extends, true_branch, false_branch);
        }
    }

    // `infer X` — emit CBM_TYPE_INFER. Only meaningful inside conditional `extends`
    // patterns; emitted standalone here and matched later by eval_conditional.
    if (len > 6 && memcmp(text, "infer ", 6) == 0) {
        const char *rest = text + 6;
        while (*rest == ' ' || *rest == '\t')
            rest++;
        const char *end = rest;
        while (*end && *end != ' ' && *end != '\t')
            end++;
        char *name = cbm_arena_strndup(arena, rest, (size_t)(end - rest));
        return cbm_type_infer(arena, name);
    }

    // `keyof T` — emit CBM_TYPE_KEYOF for downstream evaluation.
    if (len > 6 && memcmp(text, "keyof ", 6) == 0) {
        const char *rest = text + 6;
        while (*rest == ' ' || *rest == '\t')
            rest++;
        char *rest_term = cbm_arena_strdup(arena, rest);
        const CBMType *operand = parse_ts_type_text(arena, rest_term, module_qn);
        return cbm_type_keyof(arena, operand);
    }

    // `typeof X` in type position — emit CBM_TYPE_TYPEOF_QUERY.
    if (len > 7 && memcmp(text, "typeof ", 7) == 0) {
        const char *rest = text + 7;
        while (*rest == ' ' || *rest == '\t')
            rest++;
        return cbm_type_typeof_query(arena, rest);
    }

    // Tuple `[T, U]` — first char `[`, balanced. Build TUPLE. `[T, U][]` is a list, below.
    if (text[0] == '[' && len >= 2 && text[len - 1] == ']' && ts_type_text_bracket_close(text, len) == len - 1) {
        const char *inner_text = text + 1;
        size_t inner_len = len - 2;
        const CBMType *elems[16] = {0};
        int ec = 0;
        size_t start = 0;
        int depth = 0;
        for (size_t i = 0; i <= inner_len && ec < 15; i++) {
            char c = (i < inner_len) ? inner_text[i] : ',';
            if (c == '<' || c == '[' || c == '(' || c == '{')
                depth++;
            else if ((i < inner_len && ts_type_text_closes_angle(inner_text, i)) || c == ']' ||
                     c == ')' || c == '}')
                depth--;
            else if (c == ',' && depth == 0) {
                char *part = cbm_arena_strndup(arena, inner_text + start, i - start);
                elems[ec++] = parse_ts_type_text(arena, part, module_qn);
                start = i + 1;
            }
        }
        elems[ec] = NULL;
        return cbm_type_tuple(arena, elems, ec);
    }

    /* Top-level UNION ` | ` or INTERSECTION ` & ` — split at depth 0, outside <>, [],
     * {} and (), so `Deps & { a: X | Y }` splits once. The `>` of `=>` closes nothing. */
    {
        int depth = 0;
        const CBMType *members[16] = {0};
        int mc = 0;
        size_t start = 0;
        bool is_union = false;
        bool is_inter = false;
        for (size_t i = 0; i < len; i++) {
            char c = text[i];
            if (c == '<' || c == '[' || c == '{' || c == '(')
                depth++;
            else if (ts_type_text_closes_angle(text, i) || c == ']' || c == '}' || c == ')')
                depth--;
            else if (depth == 0 && (c == '|' || c == '&') && i > 0 &&
                     (text[i - 1] == ' ' || text[i - 1] == '\t')) {
                if (mc < 15) {
                    char *part = cbm_arena_strndup(arena, text + start, i - start);
                    members[mc++] = parse_ts_type_text(arena, part, module_qn);
                }
                if (c == '|')
                    is_union = true;
                else
                    is_inter = true;
                start = i + 1;
            }
        }
        if (mc > 0 && (is_union || is_inter)) {
            // Cap mirrors the in-loop guard: members[16] holds at most 15
            // real entries + the trailing NULL sentinel. Without this guard,
            // a union/intersection with >=16 members overflows the array
            // (UBSan: index 16 out of bounds for 'const CBMType *[16]').
            if (mc < 15) {
                char *part = cbm_arena_strndup(arena, text + start, len - start);
                members[mc++] = parse_ts_type_text(arena, part, module_qn);
            }
            members[mc] = NULL;
            return is_union ? cbm_type_union(arena, members, mc)
                            : cbm_type_intersection(arena, members, mc);
        }
    }

    // Builtins / predefined type keywords.
    static const char *const builtins[] = {
        "string", "number", "boolean",   "bigint", "any",    "unknown", "void",
        "never",  "null",   "undefined", "object", "symbol", NULL,
    };
    for (int i = 0; builtins[i]; i++) {
        size_t bl = strlen(builtins[i]);
        if (len == bl && memcmp(text, builtins[i], bl) == 0) {
            return cbm_type_builtin(arena, builtins[i]);
        }
    }

    // Trailing `[]` → Array<elem>. Strip and recurse.
    if (len >= 2 && text[len - 1] == ']' && text[len - 2] == '[') {
        char *inner = cbm_arena_strndup(arena, text, len - 2);
        const CBMType *elem = parse_ts_type_text(arena, inner, module_qn);
        const CBMType *args[2] = {elem, NULL};
        return cbm_type_template(arena, "Array", args, 1);
    }

    // Generic instantiation `Foo<...>` — find balanced `<...>` at the end.
    if (len > 2 && text[len - 1] == '>') {
        int depth = 0;
        size_t open = (size_t)-1;
        /* The `>` of an arrow (`Array<{ go: () => number }>`) closes nothing. */
        for (size_t i = len; i-- > 0;) {
            char c = text[i];
            if (ts_type_text_closes_angle(text, i))
                depth++;
            else if (c == '<') {
                depth--;
                if (depth == 0) {
                    open = i;
                    break;
                }
            }
        }
        if (open != (size_t)-1 && open > 0) {
            char *base = cbm_arena_strndup(arena, text, open);
            const char *args_text = text + open + 1;
            size_t args_len = (len - 1) - (open + 1);
            // Split args by top-level commas: one inside an object type, a parameter
            // list or a tuple (`Record<string, { a: A, b: B }>`) is not an arg break.
            const CBMType *args[16] = {0};
            int arg_count = 0;
            size_t start = 0;
            int adepth = 0;
            for (size_t i = 0; i <= args_len && arg_count < 15; i++) {
                char c = (i < args_len) ? args_text[i] : ',';
                if (c == '<' || c == '(' || c == '[' || c == '{')
                    adepth++;
                else if ((i < args_len && ts_type_text_closes_angle(args_text, i)) || c == ')' ||
                         c == ']' || c == '}')
                    adepth--;
                else if (c == ',' && adepth == 0) {
                    char *part = cbm_arena_strndup(arena, args_text + start, i - start);
                    args[arg_count++] = parse_ts_type_text(arena, part, module_qn);
                    start = i + 1;
                }
            }
            args[arg_count] = NULL;
            // Qualify project-local generic bases against the current module so
            // `Container<number>` becomes TEMPLATE("test.main.Container", [number]).
            // Stdlib bases (Array, Promise, Map, Set, Object) stay bare so they match
            // the stdlib registration.
            /* `ReadonlyArray<T>` has Array's read members and no others, and only
             * `Array` is registered with them (`filter`, `map`, ...), so it reads as
             * `Array<T>`: a mutator call on it does not compile. */
            const char *qualified_base = base;
            if (strcmp(base, "ReadonlyArray") == 0 && arg_count == 1)
                qualified_base = "Array";
            static const char *const stdlib_names[] = {
                "Array",
                "Promise",
                "Map",
                "Set",
                "WeakMap",
                "WeakSet",
                "ReadonlyArray",
                "Iterable",
                "Iterator",
                "Generator",
                "AsyncIterable",
                "AsyncIterator",
                "AsyncGenerator",
                "Object",
                "String",
                "Number",
                "Boolean",
                "BigInt",
                "Symbol",
                "Function",
                "Date",
                "RegExp",
                "Error",
                "Partial",
                "Required",
                "Readonly",
                "Pick",
                "Omit",
                "Record",
                "Exclude",
                "Extract",
                "NonNullable",
                "Parameters",
                "ReturnType",
                "Awaited",
                "ThisType",
                "InstanceType",
                "ConstructorParameters",
                "Uppercase",
                "Lowercase",
                "Capitalize",
                "Uncapitalize",
                "NodeList",
                "HTMLCollection",
                NULL,
            };
            bool is_stdlib = false;
            for (int sl = 0; stdlib_names[sl]; sl++) {
                if (strcmp(base, stdlib_names[sl]) == 0) {
                    is_stdlib = true;
                    break;
                }
            }
            if (!is_stdlib && module_qn && strchr(base, '.') == NULL && base[0] >= 'A' &&
                base[0] <= 'Z') {
                qualified_base = cbm_arena_sprintf(arena, "%s.%s", module_qn, base);
            }
            return cbm_type_template(arena, qualified_base, args, arg_count);
        }
    }

    // Qualified identifier (a.b.c) → NAMED with whatever text we have. Caller-side lookup
    // will check both the QN as-given and module-qualified variants.
    if (module_qn && strchr(text, '.') == NULL) {
        // Stdlib names stay bare so they match the stdlib registration QNs.
        static const char *const bare_stdlib_names[] = {
            "Array",
            "Promise",
            "Map",
            "Set",
            "WeakMap",
            "WeakSet",
            "ReadonlyArray",
            "Iterable",
            "Iterator",
            "Generator",
            "AsyncIterable",
            "AsyncIterator",
            "AsyncGenerator",
            "Object",
            "String",
            "Number",
            "Boolean",
            "BigInt",
            "Symbol",
            "Function",
            "Date",
            "RegExp",
            "Error",
            "Math",
            "JSON",
            "console",
            // DOM essentials
            "Element",
            "HTMLElement",
            "Document",
            "Window",
            "Node",
            "EventTarget",
            "Event",
            "Response",
            "Request",
            "Headers",
            "URL",
            "URLSearchParams",
            "FormData",
            "Blob",
            "File",
            "NodeList",
            "HTMLCollection",
            "JSX",
            NULL,
        };
        char *terminated = cbm_arena_strndup(arena, text, len);
        if (!terminated)
            return cbm_type_unknown();
        for (int i = 0; bare_stdlib_names[i]; i++) {
            if (strcmp(terminated, bare_stdlib_names[i]) == 0) {
                return cbm_type_named(arena, terminated);
            }
        }
        // Bare uppercase identifier — qualify against the current module if it looks
        // like a TypeIdent. Lower-case names are likely params/values, fall back.
        if ((terminated[0] >= 'A' && terminated[0] <= 'Z')) {
            const char *qn = cbm_arena_sprintf(arena, "%s.%s", module_qn, terminated);
            return cbm_type_named(arena, qn);
        }
        return cbm_type_named(arena, terminated);
    }
    return cbm_type_named(arena, cbm_arena_strndup(arena, text, len));
}

typedef struct {
    const char *module_qn;
} CBMTSLSPSignatureParserContext;

static const CBMType *cbm_ts_lsp_parse_signature_param_text(CBMArena *arena, const char *text,
                                                            void *parser_ctx) {
    const CBMTSLSPSignatureParserContext *ctx = (const CBMTSLSPSignatureParserContext *)parser_ctx;
    const char *module_qn = ctx && ctx->module_qn ? ctx->module_qn : "";
    return parse_ts_type_text(arena, text, module_qn);
}

// Return param-type CBMType array from a CBMDefinition's param_types text array.
static const CBMType **parse_param_types_array(CBMArena *arena, const char **texts,
                                               const char *module_qn) {
    if (!texts)
        return NULL;
    int count = 0;
    while (texts[count])
        count++;
    if (count == 0)
        return NULL;
    const CBMType **arr =
        (const CBMType **)cbm_arena_alloc(arena, (size_t)(count + 1) * sizeof(const CBMType *));
    if (!arr)
        return NULL;
    for (int i = 0; i < count; i++) {
        arr[i] = parse_ts_type_text(arena, texts[i], module_qn);
    }
    arr[count] = NULL;
    return arr;
}

// ── Partial structural subtyping (relater) ────────────────────────────────────
//
// Answers `is A assignable to B?` for the subset of TS types we support. Modeled
// loosely on typescript-go's `internal/checker/relater.go` but limited to the cases
// that matter for call-edge resolution. NOT a full type-checker — many edge cases
// return false rather than recursing into undecidable territory.
//
// Used by:
// - Conditional type evaluation (`T extends U ? X : Y`)
// - Generic constraint checks (`<T extends Animal>`)
// - Future overload-by-types refinement
//
// Rules implemented:
// - any/unknown/never on either side: liberal acceptance
// - NAMED == NAMED: equal QN OR walk the source's `embedded_types` (extends chain)
// - BUILTIN: identical name; LITERAL("string", X) ≤ BUILTIN("string"), etc.
// - TUPLE: same arity, element-wise
// - UNION source: every member assignable to target
// - UNION target: source assignable to any member
// - INTERSECTION source: any member assignable to target
// - INTERSECTION target: source assignable to all members
// - FUNC: param contravariance, return covariance, parameter-count tolerance
// - TEMPLATE: same name + each arg assignable
// - TYPE_PARAM: same name → true; otherwise check constraint when known
// - ALIAS: resolve and recurse
// - any UNKNOWN type: false
//
// Cycle/depth guard: max 64 nested calls. Pair-cache keyed on pointer identity
// (sufficient given arena-stable types within a single resolver pass).

#define TS_RELATER_MAX_DEPTH 64
#define TS_RELATER_CACHE_SIZE 256

typedef struct {
    const CBMType *a;
    const CBMType *b;
    int8_t result; // -1 = unknown, 0 = false, 1 = true
} TSRelaterCacheSlot;

static int ts_is_assignable_inner(TSLSPContext *ctx, const CBMType *a, const CBMType *b, int depth,
                                  TSRelaterCacheSlot *cache);

static const CBMType *ts_relater_unwrap(const CBMType *t) {
    if (!t)
        return t;
    if (t->kind == CBM_TYPE_ALIAS)
        return cbm_type_resolve_alias(t);
    return t;
}

static bool ts_builtin_compatible(const char *a, const char *b) {
    if (!a || !b)
        return false;
    if (strcmp(a, b) == 0)
        return true;
    // `any` and `unknown` accept anything (handled by caller before this).
    return false;
}

static bool ts_literal_promotes_to_builtin(const CBMType *lit, const CBMType *bi) {
    if (!lit || lit->kind != CBM_TYPE_TS_LITERAL || !lit->data.literal_ts.tag)
        return false;
    if (!bi || bi->kind != CBM_TYPE_BUILTIN || !bi->data.builtin.name)
        return false;
    return strcmp(lit->data.literal_ts.tag, bi->data.builtin.name) == 0;
}

static bool ts_class_extends(TSLSPContext *ctx, const char *sub_qn, const char *super_qn,
                             int depth) {
    if (!ctx || !sub_qn || !super_qn)
        return false;
    if (depth > TS_RELATER_MAX_DEPTH)
        return false;
    if (strcmp(sub_qn, super_qn) == 0)
        return true;
    const CBMRegisteredType *rt = cbm_registry_lookup_type(ctx->registry, sub_qn);
    if (!rt || !rt->embedded_types)
        return false;
    for (int i = 0; rt->embedded_types[i]; i++) {
        if (ts_class_extends(ctx, rt->embedded_types[i], super_qn, depth + 1))
            return true;
    }
    return false;
}

static int ts_is_assignable_inner(TSLSPContext *ctx, const CBMType *a, const CBMType *b, int depth,
                                  TSRelaterCacheSlot *cache) {
    if (depth > TS_RELATER_MAX_DEPTH)
        return 0;
    if (!a || !b)
        return 0;

    // Cache probe (pointer identity is sufficient — arena-stable within a resolver pass).
    int slot = (int)((((uintptr_t)a >> 4) ^ ((uintptr_t)b >> 4)) & (TS_RELATER_CACHE_SIZE - 1));
    if (cache[slot].a == a && cache[slot].b == b && cache[slot].result >= 0) {
        return cache[slot].result;
    }

    a = ts_relater_unwrap(a);
    b = ts_relater_unwrap(b);
    if (!a || !b)
        return 0;

    // any/unknown/never short-circuits.
    if (b->kind == CBM_TYPE_BUILTIN && b->data.builtin.name) {
        if (strcmp(b->data.builtin.name, "any") == 0 ||
            strcmp(b->data.builtin.name, "unknown") == 0)
            return 1;
    }
    if (a->kind == CBM_TYPE_BUILTIN && a->data.builtin.name) {
        if (strcmp(a->data.builtin.name, "any") == 0)
            return 1;
        if (strcmp(a->data.builtin.name, "never") == 0)
            return 1;
    }

    int result = 0;

    // Source unions: every member must be assignable to target.
    if (a->kind == CBM_TYPE_UNION && a->data.union_type.members) {
        result = 1;
        for (int i = 0; i < a->data.union_type.count; i++) {
            if (!ts_is_assignable_inner(ctx, a->data.union_type.members[i], b, depth + 1, cache)) {
                result = 0;
                break;
            }
        }
        goto done;
    }
    // Target unions: source assignable to any member.
    if (b->kind == CBM_TYPE_UNION && b->data.union_type.members) {
        for (int i = 0; i < b->data.union_type.count; i++) {
            if (ts_is_assignable_inner(ctx, a, b->data.union_type.members[i], depth + 1, cache)) {
                result = 1;
                break;
            }
        }
        goto done;
    }
    // Source intersection: any member assignable to target.
    if (a->kind == CBM_TYPE_INTERSECTION && a->data.union_type.members) {
        for (int i = 0; i < a->data.union_type.count; i++) {
            if (ts_is_assignable_inner(ctx, a->data.union_type.members[i], b, depth + 1, cache)) {
                result = 1;
                break;
            }
        }
        goto done;
    }
    // Target intersection: source assignable to all members.
    if (b->kind == CBM_TYPE_INTERSECTION && b->data.union_type.members) {
        result = 1;
        for (int i = 0; i < b->data.union_type.count; i++) {
            if (!ts_is_assignable_inner(ctx, a, b->data.union_type.members[i], depth + 1, cache)) {
                result = 0;
                break;
            }
        }
        goto done;
    }

    if (a->kind != b->kind) {
        // Cross-kind rules: LITERAL → BUILTIN, NAMED-class → NAMED-class via extends.
        if (a->kind == CBM_TYPE_TS_LITERAL && b->kind == CBM_TYPE_BUILTIN) {
            result = ts_literal_promotes_to_builtin(a, b) ? 1 : 0;
            goto done;
        }
        // TYPE_PARAM source: check constraint if known.
        if (a->kind == CBM_TYPE_TYPE_PARAM) {
            // Without registered constraint info available here, treat as "unknown" (fail).
            result = 0;
            goto done;
        }
        result = 0;
        goto done;
    }

    // Same-kind cases.
    switch (a->kind) {
    case CBM_TYPE_NAMED: {
        const char *aqn = a->data.named.qualified_name;
        const char *bqn = b->data.named.qualified_name;
        if (!aqn || !bqn) {
            result = 0;
            break;
        }
        if (strcmp(aqn, bqn) == 0) {
            result = 1;
            break;
        }
        // class hierarchy: A extends B?
        result = ts_class_extends(ctx, aqn, bqn, 0) ? 1 : 0;
        break;
    }
    case CBM_TYPE_BUILTIN:
        result = ts_builtin_compatible(a->data.builtin.name, b->data.builtin.name) ? 1 : 0;
        break;
    case CBM_TYPE_TS_LITERAL:
        if (a->data.literal_ts.tag && b->data.literal_ts.tag &&
            strcmp(a->data.literal_ts.tag, b->data.literal_ts.tag) == 0 &&
            a->data.literal_ts.value && b->data.literal_ts.value &&
            strcmp(a->data.literal_ts.value, b->data.literal_ts.value) == 0) {
            result = 1;
        } else {
            result = 0;
        }
        break;
    case CBM_TYPE_TUPLE: {
        int ac = a->data.tuple.count;
        int bc = b->data.tuple.count;
        if (ac != bc) {
            result = 0;
            break;
        }
        result = 1;
        for (int i = 0; i < ac; i++) {
            if (!ts_is_assignable_inner(ctx, a->data.tuple.elems[i], b->data.tuple.elems[i],
                                        depth + 1, cache)) {
                result = 0;
                break;
            }
        }
        break;
    }
    case CBM_TYPE_TEMPLATE: {
        const char *an = a->data.template_type.template_name;
        const char *bn = b->data.template_type.template_name;
        if (!an || !bn || strcmp(an, bn) != 0) {
            result = 0;
            break;
        }
        int ac = a->data.template_type.arg_count;
        int bcount = b->data.template_type.arg_count;
        if (ac != bcount) {
            result = 0;
            break;
        }
        result = 1;
        for (int i = 0; i < ac; i++) {
            if (!ts_is_assignable_inner(ctx, a->data.template_type.template_args[i],
                                        b->data.template_type.template_args[i], depth + 1, cache)) {
                result = 0;
                break;
            }
        }
        break;
    }
    case CBM_TYPE_FUNC: {
        // Return covariance.
        const CBMType *aret = (a->data.func.return_types && a->data.func.return_types[0])
                                  ? a->data.func.return_types[0]
                                  : NULL;
        const CBMType *bret = (b->data.func.return_types && b->data.func.return_types[0])
                                  ? b->data.func.return_types[0]
                                  : NULL;
        if (aret && bret && !ts_is_assignable_inner(ctx, aret, bret, depth + 1, cache)) {
            result = 0;
            break;
        }
        // Param contravariance + arity tolerance.
        int ap = 0, bp = 0;
        if (a->data.func.param_types)
            while (a->data.func.param_types[ap])
                ap++;
        if (b->data.func.param_types)
            while (b->data.func.param_types[bp])
                bp++;
        if (ap > bp) {
            result = 0;
            break;
        } // source needs more params than target supplies
        result = 1;
        for (int i = 0; i < ap; i++) {
            if (!ts_is_assignable_inner(ctx, b->data.func.param_types[i],
                                        a->data.func.param_types[i], depth + 1, cache)) {
                result = 0;
                break;
            }
        }
        break;
    }
    case CBM_TYPE_TYPE_PARAM: {
        const char *an = a->data.type_param.name;
        const char *bn = b->data.type_param.name;
        result = (an && bn && strcmp(an, bn) == 0) ? 1 : 0;
        break;
    }
    default:
        result = 0;
        break;
    }

done:
    cache[slot].a = a;
    cache[slot].b = b;
    cache[slot].result = (int8_t)result;
    return result;
}

// Public entry point. Allocates a small per-call cache on the stack.
static bool ts_is_assignable(TSLSPContext *ctx, const CBMType *a, const CBMType *b) {
    if (!ctx || !a || !b)
        return false;
    TSRelaterCacheSlot cache[TS_RELATER_CACHE_SIZE];
    for (int i = 0; i < TS_RELATER_CACHE_SIZE; i++) {
        cache[i].a = NULL;
        cache[i].b = NULL;
        cache[i].result = -1;
    }
    return ts_is_assignable_inner(ctx, a, b, 0, cache) ? true : false;
}

// ── Type evaluation ───────────────────────────────────────────────────────────

// `infer X` constraint solver — pattern-matches `source` against `pattern` (which
// may contain CBM_TYPE_INFER nodes) and records bindings into a small fixed-size
// table. Returns true on full match, false otherwise. Bindings table is OWNED by
// caller (typically stack-allocated).
typedef struct {
    const char *name;
    const CBMType *binding;
} TSInferBinding;

#define TS_INFER_MAX 8

static bool match_with_infer(TSLSPContext *ctx, const CBMType *source, const CBMType *pattern,
                             TSInferBinding *binds, int *bind_count, int depth) {
    if (depth > 16 || !source || !pattern)
        return false;

    // Pattern is `infer X`: bind X to source.
    if (pattern->kind == CBM_TYPE_INFER) {
        if (*bind_count >= TS_INFER_MAX)
            return false;
        const char *nm = pattern->data.infer.name;
        if (!nm)
            return false;
        // Re-bind same name → require identical existing binding (else fail).
        for (int i = 0; i < *bind_count; i++) {
            if (binds[i].name && strcmp(binds[i].name, nm) == 0) {
                return ts_is_assignable(ctx, source, binds[i].binding) &&
                       ts_is_assignable(ctx, binds[i].binding, source);
            }
        }
        binds[*bind_count].name = nm;
        binds[*bind_count].binding = source;
        (*bind_count)++;
        return true;
    }

    // Same kind required for structural recursion.
    if (source->kind != pattern->kind) {
        // Non-INFER pattern with different kind: fall back to assignability.
        return ts_is_assignable(ctx, source, pattern);
    }

    switch (pattern->kind) {
    case CBM_TYPE_TEMPLATE: {
        const char *sn = source->data.template_type.template_name;
        const char *pn = pattern->data.template_type.template_name;
        if (!sn || !pn || strcmp(sn, pn) != 0)
            return false;
        int sc = source->data.template_type.arg_count;
        int pc = pattern->data.template_type.arg_count;
        if (sc != pc)
            return false;
        for (int i = 0; i < pc; i++) {
            if (!match_with_infer(ctx, source->data.template_type.template_args[i],
                                  pattern->data.template_type.template_args[i], binds, bind_count,
                                  depth + 1))
                return false;
        }
        return true;
    }
    case CBM_TYPE_TUPLE: {
        int sc = source->data.tuple.count;
        int pc = pattern->data.tuple.count;
        if (sc != pc)
            return false;
        for (int i = 0; i < pc; i++) {
            if (!match_with_infer(ctx, source->data.tuple.elems[i], pattern->data.tuple.elems[i],
                                  binds, bind_count, depth + 1))
                return false;
        }
        return true;
    }
    case CBM_TYPE_FUNC: {
        const CBMType *sret =
            source->data.func.return_types ? source->data.func.return_types[0] : NULL;
        const CBMType *pret =
            pattern->data.func.return_types ? pattern->data.func.return_types[0] : NULL;
        if (sret && pret && !match_with_infer(ctx, sret, pret, binds, bind_count, depth + 1))
            return false;
        // Param-by-param match (positionally).
        int sp = 0, pp = 0;
        if (source->data.func.param_types)
            while (source->data.func.param_types[sp])
                sp++;
        if (pattern->data.func.param_types)
            while (pattern->data.func.param_types[pp])
                pp++;
        if (sp != pp)
            return sp >= pp; // tolerate source having more params than pattern
        for (int i = 0; i < pp; i++) {
            if (!match_with_infer(ctx, source->data.func.param_types[i],
                                  pattern->data.func.param_types[i], binds, bind_count, depth + 1))
                return false;
        }
        return true;
    }
    default:
        return ts_is_assignable(ctx, source, pattern);
    }
}

// Substitute `infer X` bindings into a type tree (recursive).
static const CBMType *subst_infer_bindings(TSLSPContext *ctx, const CBMType *t,
                                           const TSInferBinding *binds, int bind_count, int depth) {
    if (!t || depth > 16 || bind_count == 0)
        return t;
    // TYPE_PARAM matching the bound name → replace with binding's type.
    if (t->kind == CBM_TYPE_TYPE_PARAM && t->data.type_param.name) {
        for (int i = 0; i < bind_count; i++) {
            if (binds[i].name && strcmp(binds[i].name, t->data.type_param.name) == 0) {
                return binds[i].binding;
            }
        }
        return t;
    }
    // NAMED matching the bound name (the parser may module-qualify single-letter
    // names like `U` to `module.U` since it doesn't know about active infer binds).
    // Match on the bare short name.
    if (t->kind == CBM_TYPE_NAMED && t->data.named.qualified_name) {
        const char *qn = t->data.named.qualified_name;
        const char *dot = strrchr(qn, '.');
        const char *bare = dot ? dot + 1 : qn;
        for (int i = 0; i < bind_count; i++) {
            if (binds[i].name && strcmp(binds[i].name, bare) == 0) {
                return binds[i].binding;
            }
        }
        return t;
    }
    if (t->kind == CBM_TYPE_TEMPLATE && t->data.template_type.template_args &&
        t->data.template_type.arg_count > 0) {
        int ac = t->data.template_type.arg_count;
        const CBMType **new_args = (const CBMType **)cbm_arena_alloc(
            ctx->arena, (size_t)(ac + 1) * sizeof(const CBMType *));
        if (!new_args)
            return t;
        for (int i = 0; i < ac; i++) {
            new_args[i] = subst_infer_bindings(ctx, t->data.template_type.template_args[i], binds,
                                               bind_count, depth + 1);
        }
        new_args[ac] = NULL;
        return cbm_type_template(ctx->arena, t->data.template_type.template_name, new_args, ac);
    }
    if (t->kind == CBM_TYPE_TUPLE && t->data.tuple.count > 0) {
        int n = t->data.tuple.count;
        const CBMType **new_elems = (const CBMType **)cbm_arena_alloc(
            ctx->arena, (size_t)(n + 1) * sizeof(const CBMType *));
        if (!new_elems)
            return t;
        for (int i = 0; i < n; i++) {
            new_elems[i] =
                subst_infer_bindings(ctx, t->data.tuple.elems[i], binds, bind_count, depth + 1);
        }
        new_elems[n] = NULL;
        return cbm_type_tuple(ctx->arena, new_elems, n);
    }
    return t;
}

// Walk a type tree to detect any CBM_TYPE_INFER nodes.
static bool contains_infer(const CBMType *t, int depth) {
    if (!t || depth > 32)
        return false;
    if (t->kind == CBM_TYPE_INFER)
        return true;
    if (t->kind == CBM_TYPE_TEMPLATE && t->data.template_type.template_args) {
        for (int i = 0; i < t->data.template_type.arg_count; i++) {
            if (contains_infer(t->data.template_type.template_args[i], depth + 1))
                return true;
        }
    }
    if (t->kind == CBM_TYPE_TUPLE && t->data.tuple.elems) {
        for (int i = 0; i < t->data.tuple.count; i++) {
            if (contains_infer(t->data.tuple.elems[i], depth + 1))
                return true;
        }
    }
    if (t->kind == CBM_TYPE_FUNC) {
        if (t->data.func.return_types) {
            for (int i = 0; t->data.func.return_types[i]; i++) {
                if (contains_infer(t->data.func.return_types[i], depth + 1))
                    return true;
            }
        }
        if (t->data.func.param_types) {
            for (int i = 0; t->data.func.param_types[i]; i++) {
                if (contains_infer(t->data.func.param_types[i], depth + 1))
                    return true;
            }
        }
    }
    return false;
}

// Evaluate a CBM_TYPE_CONDITIONAL `T extends U ? X : Y`. With distribution: when T is
// a UNION, evaluate per member and union the results. Uses the partial relater for
// the extends check.
static const CBMType *eval_conditional(TSLSPContext *ctx, const CBMType *t, int depth) {
    if (!t || t->kind != CBM_TYPE_CONDITIONAL || depth > 16)
        return t;
    const CBMType *check = t->data.conditional.check;
    const CBMType *extends = t->data.conditional.extends;
    const CBMType *tb = t->data.conditional.true_branch;
    const CBMType *fb = t->data.conditional.false_branch;
    if (!check || !extends)
        return t;

    // Distribution: when check is a UNION, evaluate per member and union results.
    if (check->kind == CBM_TYPE_UNION && check->data.union_type.members &&
        check->data.union_type.count > 0) {
        const CBMType **results = (const CBMType **)cbm_arena_alloc(
            ctx->arena, (size_t)(check->data.union_type.count + 1) * sizeof(const CBMType *));
        if (!results)
            return t;
        int n = 0;
        for (int i = 0; i < check->data.union_type.count; i++) {
            const CBMType *member = check->data.union_type.members[i];
            const CBMType *sub = cbm_type_conditional(ctx->arena, member, extends, tb, fb);
            results[n++] = eval_conditional(ctx, sub, depth + 1);
        }
        results[n] = NULL;
        if (n == 1)
            return results[0];
        return cbm_type_union(ctx->arena, results, n);
    }

    // `infer X` in extends pattern: pattern-match check against extends, capturing
    // bindings, then substitute them in the true_branch.
    if (contains_infer(extends, 0)) {
        TSInferBinding binds[TS_INFER_MAX] = {{0}};
        int bind_count = 0;
        if (match_with_infer(ctx, check, extends, binds, &bind_count, 0)) {
            return subst_infer_bindings(ctx, tb, binds, bind_count, 0);
        }
        return fb;
    }

    // Non-distributive: single resolution.
    bool yes = ts_is_assignable(ctx, check, extends);
    return yes ? tb : fb;
}

// Resolve a CBMType against the registry's alias chain when it's a NAMED type that's a
// pure alias (`type Foo = Bar`). Also evaluates inline conditional types.
static const CBMType *simplify_type(TSLSPContext *ctx, const CBMType *t) {
    if (!t || !ctx || !ctx->registry)
        return t;
    if (t->kind == CBM_TYPE_CONDITIONAL) {
        const CBMType *evaluated = eval_conditional(ctx, t, 0);
        if (evaluated && evaluated != t)
            return simplify_type(ctx, evaluated);
        return t;
    }
    if (t->kind == CBM_TYPE_ALIAS)
        return cbm_type_resolve_alias(t);
    if (t->kind != CBM_TYPE_NAMED)
        return t;
    for (int i = 0; i < 16; i++) {
        if (!t || t->kind != CBM_TYPE_NAMED)
            return t;
        const CBMRegisteredType *rt =
            cbm_registry_lookup_type(ctx->registry, t->data.named.qualified_name);
        if (!rt || !rt->alias_of)
            return t;
        t = cbm_type_named(ctx->arena, rt->alias_of);
    }
    return t;
}

/* cbm_scope_lookup intentionally collapses an absent binding and an UNKNOWN
 * binding to the same type. Reference resolution needs the stronger question:
 * even an untyped local/parameter shadows an import and must block promotion. */
static const CBMScope *ts_scope_binding_owner(const CBMScope *scope, const char *name) {
    if (!name) {
        return NULL;
    }
    for (const CBMScope *s = scope; s; s = s->parent) {
        if (cbm_scope_lookup_local(s, name)) {
            return s;
        }
    }
    return NULL;
}

static bool ts_scope_has_binding(const CBMScope *scope, const char *name) {
    return ts_scope_binding_owner(scope, name) != NULL;
}

/* The member an import binding names in its module: the exported name of a
 * renamed named import (`foo` for `import { foo as bar }`, #2297), else the
 * binding itself. Callers have already matched `local` to an import binding. */
static const char *ts_import_export_name(const TSLSPContext *ctx, const char *local) {
    if (!ctx || !local)
        return local;
    for (int i = 0; i < ctx->renamed_import_count; i++) {
        if (strcmp(ctx->renamed_import_locals[i], local) == 0)
            return ctx->renamed_import_exports[i];
    }
    return local;
}

/* Full QN of an imported symbol. An import value is normally the module QN
 * (symbol = module + "." + name), but may already be the symbol QN. When the
 * module QN ends in ".name" the spelling is ambiguous: `Foo.ts` exporting
 * `Foo` (module `x.Foo`, symbol `x.Foo.Foo`) looks exactly like an
 * already-qualified value. Treating it as the symbol typed every imported
 * same-name class as its module (#1354), so the registry decides: a
 * registered `module.name` wins, else the value is the symbol. Two hashed
 * lookups on a finalized/sealed registry, only in the ambiguous case. */
static const char *ts_import_symbol_qn(TSLSPContext *ctx, const char *module_qn, const char *name) {
    if (!ctx || !module_qn || !name) {
        return NULL;
    }
    const char *appended = cbm_arena_sprintf(ctx->arena, "%s.%s", module_qn, name);
    size_t module_len = strlen(module_qn);
    size_t name_len = strlen(name);
    if (module_len > name_len + 1 && module_qn[module_len - name_len - 1] == '.' &&
        strcmp(module_qn + module_len - name_len, name) == 0) {
        if (appended && (cbm_registry_lookup_type(ctx->registry, appended) ||
                         cbm_registry_lookup_func(ctx->registry, appended))) {
            return appended;
        }
        return module_qn;
    }
    /* `import { A as B }` binds B to the definition A, so the value is A's own
     * QN and appending B names nothing. A registered value wins only when the
     * appended spelling is not registered itself. */
    if (appended && ctx->registry && !cbm_registry_lookup_type(ctx->registry, appended) &&
        !cbm_registry_lookup_func(ctx->registry, appended) &&
        (cbm_registry_lookup_type(ctx->registry, module_qn) ||
         cbm_registry_lookup_func(ctx->registry, module_qn))) {
        return module_qn;
    }
    return appended;
}

/* Same-file function values use only the exact current-module QN. No short-name,
 * suffix, overload-arity, or project-wide uniqueness fallback is admissible. */
static const CBMRegisteredFunc *ts_exact_same_module_function(TSLSPContext *ctx, const char *name) {
    if (!ctx || !ctx->registry || !ctx->module_qn || !name ||
        ts_scope_has_binding(ctx->current_scope, name)) {
        return NULL;
    }
    const char *full_qn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, name);
    return full_qn ? cbm_registry_lookup_func(ctx->registry, full_qn) : NULL;
}

/* Return a function only when the local import binding maps to one unambiguous
 * module and that module contains the exact QN of the member the binding names
 * (the exported name for `import { foo as bar }`). A renamed import of a name
 * the module does not export fails closed and remains USAGE. */
static const CBMRegisteredFunc *ts_exact_imported_function(TSLSPContext *ctx, const char *name) {
    if (!ctx || !ctx->registry || !name || ts_scope_has_binding(ctx->current_scope, name)) {
        return NULL;
    }
    const char *matched_module = NULL;
    for (int i = ts_import_first(ctx, name); i >= 0; i = ts_import_next(ctx, name, i)) {
        const char *local = ctx->import_local_names ? ctx->import_local_names[i] : NULL;
        const char *module_qn = ctx->import_module_qns ? ctx->import_module_qns[i] : NULL;
        if (!local || !module_qn || strcmp(local, name) != 0) {
            continue;
        }
        if (matched_module && strcmp(matched_module, module_qn) != 0) {
            return NULL;
        }
        matched_module = module_qn;
    }
    if (!matched_module) {
        return NULL;
    }
    const char *full_qn =
        ts_import_symbol_qn(ctx, matched_module, ts_import_export_name(ctx, name));
    return full_qn ? cbm_registry_lookup_func(ctx->registry, full_qn) : NULL;
}

static bool ts_source_imports_name(TSLSPContext *ctx, TSNode from, const char *name);
static bool ts_module_declares(TSLSPContext *ctx, TSNode site, const char *name);
static TSNode ts_strip_value_wrappers(TSNode v);

/* `{ predicate: hasA }`, `{ overridePendingFor }`: an object key holding a function of
 * this module, or an imported one, by name. The value's type says what the function
 * takes and returns, not which function it is, so `section.predicate()` could not name
 * it: the copy of the signature carries the QN. A name any scope binds is another value.
 * The import comes first: a module cannot declare a name it imports, so a same-module match
 * for one is a function nested elsewhere, and so is any match the module's top level does
 * not declare (a global `fetch` beside another function's local `fetch`, index v71). NULL
 * for any other name. */
static const CBMType *ts_held_function_type(TSLSPContext *ctx, TSNode site, const char *name) {
    const CBMRegisteredFunc *f = ts_exact_imported_function(ctx, name);
    if (!f) {
        f = ts_exact_same_module_function(ctx, name);
        if (f && (ts_source_imports_name(ctx, site, name) || !ts_module_declares(ctx, site, name)))
            f = NULL;
    }
    if (!f || !f->qualified_name)
        return NULL;
    CBMType *held = (CBMType *)cbm_arena_alloc(ctx->arena, sizeof(CBMType));
    if (!held)
        return NULL;
    if (f->signature && f->signature->kind == CBM_TYPE_FUNC) {
        *held = *f->signature;
    } else {
        memset(held, 0, sizeof(*held));
        held->kind = CBM_TYPE_FUNC;
    }
    held->data.func.origin_qn = f->qualified_name;
    return held;
}

/* The registered function a local binding holds, NULL for any other value. */
static const CBMRegisteredFunc *ts_bound_function(TSLSPContext *ctx, const char *name) {
    const CBMType *t = cbm_scope_lookup(ctx->current_scope, name);
    return t && t->kind == CBM_TYPE_FUNC && t->data.func.origin_qn
               ? cbm_registry_lookup_func(ctx->registry, t->data.func.origin_qn)
               : NULL;
}

static void ts_block_shadowed_reference_usage(TSLSPContext *ctx, const char *name, TSNode site) {
    if (!ctx || !ctx->usages || !name || !ctx->enclosing_func_qn || ts_node_is_null(site)) {
        return;
    }
    const CBMScope *binding_scope = ts_scope_binding_owner(ctx->current_scope, name);
    if (!binding_scope) {
        return;
    }
    uint32_t start = ts_node_start_byte(site);
    uint32_t end = ts_node_end_byte(site);
    for (int i = 0; i < ctx->usages->count; i++) {
        CBMUsage *usage = &ctx->usages->items[i];
        if (usage->kind == CBM_USAGE_VALUE && usage->may_be_call_reference && usage->ref_name &&
            usage->enclosing_func_qn && strcmp(usage->ref_name, name) == 0 &&
            strcmp(usage->enclosing_func_qn, ctx->enclosing_func_qn) == 0 &&
            usage->site_start_byte == start && usage->site_end_byte == end) {
            usage->semantic_reference_blocked = true;
            usage->semantic_reference_local_shadow = binding_scope->parent != NULL;
            return;
        }
    }
}

/* Whether every type a value's declared type names is registered: `Check`,
 * `Check[]`, `Array<Check>`, `Check | Other`. A name qualified to the wrong module
 * (an annotation naming an imported type) is not, and neither is anything the
 * resolver cannot look members up on. */
static bool ts_value_type_known(const TSLSPContext *ctx, const CBMType *t, int depth) {
    if (!t || depth > 4)
        return false;
    switch (t->kind) {
    case CBM_TYPE_NAMED:
        return t->data.named.qualified_name &&
               cbm_registry_lookup_type(ctx->registry, t->data.named.qualified_name);
    case CBM_TYPE_TEMPLATE:
        if (!t->data.template_type.template_name ||
            !cbm_registry_lookup_type(ctx->registry, t->data.template_type.template_name))
            return false;
        for (int i = 0; i < t->data.template_type.arg_count; i++) {
            if (!ts_value_type_known(ctx, t->data.template_type.template_args[i], depth + 1))
                return false;
        }
        return true;
    case CBM_TYPE_UNION:
    case CBM_TYPE_INTERSECTION:
        for (int i = 0; i < t->data.union_type.count; i++) {
            if (!ts_value_type_known(ctx, t->data.union_type.members[i], depth + 1))
                return false;
        }
        return t->data.union_type.count > 0;
    case CBM_TYPE_OBJECT_LIT: {
        /* `{ getState: () => State }` (a zustand store, extract_defs.c
         * ts_zustand_store_state): known when every member is; a function member by
         * its return type. */
        const char *const *names = t->data.object_lit.prop_names;
        const CBMType *const *types = t->data.object_lit.prop_types;
        if (!names || !types || !names[0])
            return false;
        for (int i = 0; names[i]; i++) {
            const CBMType *m = types[i];
            if (m && m->kind == CBM_TYPE_FUNC)
                m = m->data.func.return_types ? m->data.func.return_types[0] : NULL;
            if (!ts_value_type_known(ctx, m, depth + 1))
                return false;
        }
        return true;
    }
    default:
        return false;
    }
}

/* True when `name` is bound by `import * as name`: the module itself, so an export
 * of that module that happens to share the name is not what `name` holds. */
static bool ts_is_namespace_import(const TSLSPContext *ctx, const char *name) {
    for (int i = 0; i < ctx->namespace_import_count; i++) {
        if (ctx->namespace_import_locals[i] && strcmp(ctx->namespace_import_locals[i], name) == 0)
            return true;
    }
    return false;
}

/* `ReturnType<typeof f>`: the declared return of the function f names, so
 * `let latest: ReturnType<typeof useThing>` calls into what useThing returns. f is a
 * QN when another file's collector named it (pass_lsp_cross.c
 * pxc_ts_variable_value_type); a bare f, only when `local` (the annotation is this
 * file's own), is this module's function or the one this file's import binds. Looks
 * f up in the registry only, never through identifier typing, so a chain of such
 * variables cannot recurse. Any other type comes back unchanged. */
static const CBMType *ts_resolve_return_query(TSLSPContext *ctx, const CBMType *t, bool local) {
    if (!ctx || !t || t->kind != CBM_TYPE_TEMPLATE || !t->data.template_type.template_name ||
        strcmp(t->data.template_type.template_name, "ReturnType") != 0 ||
        t->data.template_type.arg_count != 1 || !t->data.template_type.template_args)
        return t;
    const CBMType *q = t->data.template_type.template_args[0];
    if (!q || q->kind != CBM_TYPE_TYPEOF_QUERY || !q->data.typeof_query.expr)
        return t;
    const char *expr = q->data.typeof_query.expr;
    size_t el = strlen(expr);
    while (el > 0 && (expr[el - 1] == ' ' || expr[el - 1] == '\t'))
        el--;
    if (el == 0)
        return t;
    const char *name = cbm_arena_strndup(ctx->arena, expr, el);
    const CBMRegisteredFunc *f = NULL;
    if (strchr(name, '.')) {
        f = cbm_registry_lookup_func(ctx->registry, name);
    } else if (local) {
        if (ctx->module_qn)
            f = cbm_registry_lookup_func(
                ctx->registry, cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, name));
        for (int i = 0; (!f || !f->signature) && i < ctx->import_count; i++) {
            const char *lname = ctx->import_local_names ? ctx->import_local_names[i] : NULL;
            const char *mqn = ctx->import_module_qns ? ctx->import_module_qns[i] : NULL;
            if (lname && mqn && strcmp(lname, name) == 0)
                f = cbm_registry_lookup_func(
                    ctx->registry, ts_import_symbol_qn(ctx, mqn, ts_import_export_name(ctx, name)));
        }
    }
    const CBMType *sig = f ? f->signature : NULL;
    if (!sig || sig->kind != CBM_TYPE_FUNC || !sig->data.func.return_types ||
        !sig->data.func.return_types[0] || cbm_type_is_unknown(sig->data.func.return_types[0]))
        return t;
    return sig->data.func.return_types[0];
}

/* `export const WRITES: Array<{ call: () => T }>`: an exported list of an inline
 * object type whose function members the extractor minted under the owner `qn`
 * (cbm_ts_var_object_type). Its elements are that owner, so `action.call()` over
 * it lands on `qn.call`, as bind_variable_declarator does for an unexported one.
 * NULL for any other value type, or when no owner type is registered. */
static bool ts_walk_push_children(TSNode **stack, int *cap, int *top, TSNode n,
                                  const TSNode *inline_buf, const char *walker);

static const CBMType *ts_owned_list_type(TSLSPContext *ctx, const char *qn, const CBMType *vt) {
    if (!ctx || !qn || !vt || vt->kind != CBM_TYPE_TEMPLATE ||
        !vt->data.template_type.template_name || vt->data.template_type.arg_count != 1 ||
        !vt->data.template_type.template_args || !vt->data.template_type.template_args[0] ||
        vt->data.template_type.template_args[0]->kind != CBM_TYPE_OBJECT_LIT)
        return NULL;
    const char *tn = vt->data.template_type.template_name;
    if (strcmp(tn, "Array") != 0 && strcmp(tn, "ReadonlyArray") != 0)
        return NULL;
    /* `qn` names the variable itself, so a type registered under it is the
     * owner the variable's minted members created; no class can share it. */
    if (!cbm_registry_lookup_type(ctx->registry, qn))
        return NULL;
    const CBMType *args[2] = {cbm_type_named(ctx->arena, qn), NULL};
    return cbm_type_template(ctx->arena, "Array", args, 1);
}

/* `import { CHECKS } from './checks'`, where checks declares `export const CHECKS:
 * Check[]`: the variable's declared type, when every type it names is known.
 * NULL for any other binding, so callers keep today's handling of it. */
static const CBMType *ts_import_value_type(TSLSPContext *ctx, const char *name) {
    if (!ctx || !name || ts_scope_has_binding(ctx->current_scope, name) ||
        ts_is_namespace_import(ctx, name))
        return NULL;
    for (int i = 0; i < ctx->import_count; i++) {
        const char *local = ctx->import_local_names ? ctx->import_local_names[i] : NULL;
        const char *mqn = ctx->import_module_qns ? ctx->import_module_qns[i] : NULL;
        if (!local || !mqn || strcmp(local, name) != 0)
            continue;
        const CBMRegisteredFunc *f = cbm_registry_lookup_func(
            ctx->registry, ts_import_symbol_qn(ctx, mqn, ts_import_export_name(ctx, name)));
        const CBMType *vt = f && !f->signature && f->value_type
                                ? ts_resolve_return_query(ctx, f->value_type, false)
                                : NULL;
        if (vt && ts_value_type_known(ctx, vt, 0))
            return vt;
        return NULL;
    }
    return NULL;
}

static const CBMType *type_of_identifier(TSLSPContext *ctx, const char *name) {
    if (!ctx || !name)
        return cbm_type_unknown();

    // Scope lookup (params, locals).
    const CBMType *t = cbm_scope_lookup(ctx->current_scope, name);
    if (ts_scope_has_binding(ctx->current_scope, name)) {
        /* `const f = (): T => ...` at file level: pass 1 binds it from its value, and an
         * arrow expression has no type there, so the binding is unknown. The module's
         * registered function of that name carries the declared return, as it already
         * did for an exported one (pass 1 binds only unexported consts). Only a ROOT
         * binding: an inner one of the same name is another value. */
        if ((!t || cbm_type_is_unknown(t)) && ctx->module_qn) {
            const CBMScope *owner = ts_scope_binding_owner(ctx->current_scope, name);
            if (owner && !owner->parent) {
                const CBMRegisteredFunc *f = cbm_registry_lookup_func(
                    ctx->registry, cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, name));
                if (f && f->signature)
                    return f->signature;
            }
        }
        return t ? t : cbm_type_unknown();
    }

    // Imports: bare identifier matching an import binding. Compute the full symbol QN
    // and look it up in the registry. If it's a registered func, return its signature;
    // if it's a registered type, return NAMED. Falls back to NAMED(module_qn) for
    // namespace-style imports where no specific symbol matches.
    for (int i = ts_import_first(ctx, name); i >= 0; i = ts_import_next(ctx, name, i)) {
        const char *local = ctx->import_local_names ? ctx->import_local_names[i] : NULL;
        const char *mqn = ctx->import_module_qns ? ctx->import_module_qns[i] : NULL;
        if (!local || !mqn || strcmp(local, name) != 0)
            continue;

        // Construct the full symbol QN using the same convention as exact
        // imported function-value resolution.
        const char *full_qn = ts_import_symbol_qn(ctx, mqn, ts_import_export_name(ctx, name));

        // Try the symbol lookup precedence: registered func, then registered type.
        const CBMRegisteredFunc *f = cbm_registry_lookup_func(ctx->registry, full_qn);
        if (f && f->signature)
            return f->signature;
        /* An exported inline-typed list: its elements are the owner type. Read from
         * the declared value itself, before ts_import_value_type's known-type check,
         * which drops an inline member typed by a builtin (`path: string`). */
        if (f && f->value_type && !ts_is_namespace_import(ctx, name)) {
            const CBMType *owned = ts_owned_list_type(
                ctx, full_qn, ts_resolve_return_query(ctx, f->value_type, false));
            if (owned)
                return owned;
        }
        const CBMType *value = ts_import_value_type(ctx, name);
        if (value)
            return value;
        const CBMRegisteredType *rt = cbm_registry_lookup_type(ctx->registry, full_qn);
        if (rt)
            return cbm_type_named(ctx->arena, full_qn);

        // No specific match — fall back to NAMED(module_qn), which is correct for
        // namespace-style imports (`import * as foo from './foo'`).
        return cbm_type_named(ctx->arena, mqn);
    }

    // Module-local function or class.
    if (ctx->module_qn) {
        const char *candidate = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, name);
        const CBMRegisteredType *rt = cbm_registry_lookup_type(ctx->registry, candidate);
        const CBMRegisteredFunc *f = cbm_registry_lookup_func(ctx->registry, candidate);
        if (rt) {
            /* An exported inline-typed list (`export const WRITES: Array<{...}>`):
             * its elements, not the list, are the owner. */
            const CBMType *owned =
                f && !f->signature && f->value_type
                    ? ts_owned_list_type(ctx, candidate, f->value_type)
                    : NULL;
            return owned ? owned : cbm_type_named(ctx->arena, candidate);
        }
        if (f && f->signature)
            return f->signature;
        /* `export const courtCache = new CourtCache()`, called on in its own file:
         * pass 1 binds only unexported consts, so the variable's registered value
         * type is what types it, as ts_import_value_type does across files. */
        const CBMType *vt = f && f->value_type ? ts_resolve_return_query(ctx, f->value_type, true)
                                               : NULL;
        if (vt && ts_value_type_known(ctx, vt, 0))
            return vt;
    }

    // Global / stdlib bare-name lookup (Promise, Array, Map, Set, console, JSON, Object, ...).
    // The TS stdlib registers these with QN equal to the bare name.
    {
        const CBMRegisteredType *rt = cbm_registry_lookup_type(ctx->registry, name);
        if (rt)
            return cbm_type_named(ctx->arena, name);
        const CBMRegisteredFunc *f = cbm_registry_lookup_func(ctx->registry, name);
        if (f && f->signature)
            return f->signature;
    }

    return cbm_type_unknown();
}

// Map BUILTIN type names to their wrapper class for method dispatch.
// `"x".split(...)` works because TS treats string primitives as having String prototype.
static const char *builtin_wrapper_class(const char *builtin_name) {
    if (!builtin_name)
        return NULL;
    if (strcmp(builtin_name, "string") == 0)
        return "String";
    if (strcmp(builtin_name, "number") == 0)
        return "Number";
    if (strcmp(builtin_name, "boolean") == 0)
        return "Boolean";
    if (strcmp(builtin_name, "bigint") == 0)
        return "BigInt";
    if (strcmp(builtin_name, "symbol") == 0)
        return "Symbol";
    return NULL;
}

// Look up a property `name` on a receiver type. Returns the property type or UNKNOWN.
#define TS_LSP_MAX_MEMBER_DEPTH 64
#define TS_LSP_INLINE_VISITED_TYPES 16

typedef struct {
    const char *qn;
    int depth;
} TSVisitedType;

struct TSLookupState {
    TSVisitedType inline_visited[TS_LSP_INLINE_VISITED_TYPES];
    TSVisitedType *visited;
    int visited_count;
    int visited_capacity;
#ifdef CBM_ENABLE_TEST_SEAMS
    int steps;
#endif
};

/* A named type needs another visit only when reached along a shallower path.
 * Grow the visited table rather than silently dropping entries at a fixed cap:
 * the depth bound then limits each named type to at most 64 admitted visits. */
static bool ts_lookup_visit_named(CBMArena *arena, TSLookupState *state, const char *qn,
                                  int depth) {
    for (int i = 0; i < state->visited_count; i++) {
        if (strcmp(state->visited[i].qn, qn) == 0) {
            if (state->visited[i].depth <= depth)
                return false;
            state->visited[i].depth = depth;
            return true;
        }
    }
    if (!state->visited) {
        state->visited = state->inline_visited;
        state->visited_capacity = TS_LSP_INLINE_VISITED_TYPES;
    } else if (state->visited_count == state->visited_capacity) {
        int capacity = state->visited_capacity * 2;
        TSVisitedType *larger =
            (TSVisitedType *)cbm_arena_alloc(arena, (size_t)capacity * sizeof(*larger));
        if (!larger) {
            fprintf(stderr, "[tslsp] lookup visited allocation failed\n");
            return false;
        }
        memcpy(larger, state->visited, (size_t)state->visited_count * sizeof(*larger));
        state->visited = larger;
        state->visited_capacity = capacity;
    }
    state->visited[state->visited_count++] = (TSVisitedType){.qn = qn, .depth = depth};
    return true;
}

/* A field holding an object of functions (`key = { member: ... }`) types as
 * `Class.key`. A class from another file carries no TS field list (the cross
 * registry is built from defs), but the receiver of its members' Methods is
 * registered, so that type standing is the field's evidence. Only an
 * auto-registered member-object receiver counts: a real class at the same QN
 * (`namespace Owner { class field }` merged with the class) is not the field's
 * type. NULL when absent. */
static const CBMType *ts_field_object_member_type(TSLSPContext *ctx, const char *owner_qn,
                                                  const char *name) {
    if (!owner_qn)
        return NULL;
    const CBMRegisteredType *member_obj = cbm_registry_lookup_type(
        ctx->registry, cbm_arena_sprintf(ctx->arena, "%s.%s", owner_qn, name));
    if (member_obj && member_obj->is_member_object && !member_obj->is_interface)
        return cbm_type_named(ctx->arena, member_obj->qualified_name);
    return NULL;
}

/* A field typed by a union holding an inline object type (`expectedTotal: {
 * toString(): string } | null`): the same union with that member, an object literal
 * or left unparsed, swapped for the minted member-object type, so a call on it lands
 * on `T.field.member` while the other members (null, number) still answer for
 * themselves. The union unchanged when it holds no such member. */
static const CBMType *ts_union_with_member_object(TSLSPContext *ctx, const CBMType *u,
                                                  const CBMType *member_obj) {
    int n = u->data.union_type.count;
    if (!member_obj || n <= 0 || !u->data.union_type.members)
        return u;
    const CBMType **ms =
        (const CBMType **)cbm_arena_alloc(ctx->arena, (size_t)n * sizeof(const CBMType *));
    if (!ms)
        return u;
    bool swapped = false;
    for (int i = 0; i < n; i++) {
        const CBMType *m = u->data.union_type.members[i];
        if (!swapped && (!m || cbm_type_is_unknown(m) || m->kind == CBM_TYPE_OBJECT_LIT)) {
            ms[i] = member_obj;
            swapped = true;
        } else {
            ms[i] = m;
        }
    }
    return swapped ? cbm_type_union(ctx->arena, ms, n) : u;
}

static const CBMType *lookup_member_type_at(TSLSPContext *ctx, const CBMType *recv,
                                            const char *name, int depth, TSLookupState *state);

/* Depth and shallower-only named-type visits bound work on cyclic inheritance. */
static const CBMType *lookup_member_type(TSLSPContext *ctx, const CBMType *recv, const char *name) {
    TSLookupState state = {0};
    const CBMType *result = lookup_member_type_at(ctx, recv, name, 0, &state);
#ifdef CBM_ENABLE_TEST_SEAMS
    if (state.steps > g_ts_max_member_lookup_steps)
        g_ts_max_member_lookup_steps = state.steps;
#endif
    return result;
}

/* The value type V of `Record<K, V>`, the one TS utility type whose every key reads the
 * same declared type. NULL for anything else. */
static const CBMType *ts_record_value_type(const CBMType *t) {
    if (!t || t->kind != CBM_TYPE_TEMPLATE || !t->data.template_type.template_name ||
        strcmp(t->data.template_type.template_name, "Record") != 0 ||
        t->data.template_type.arg_count != 2 || !t->data.template_type.template_args)
        return NULL;
    const CBMType *v = t->data.template_type.template_args[1];
    return v && !cbm_type_is_unknown(v) ? v : NULL;
}

static const CBMType *lookup_member_type_at(TSLSPContext *ctx, const CBMType *recv,
                                            const char *name, int depth, TSLookupState *state) {
#ifdef CBM_ENABLE_TEST_SEAMS
    if (state)
        state->steps++;
#endif
    if (!ctx || !recv || !name || !state || depth >= TS_LSP_MAX_MEMBER_DEPTH)
        return cbm_type_unknown();
    const CBMType *base = simplify_type(ctx, recv);
    if (!base)
        return cbm_type_unknown();
    base = unwrap_passthrough_template(base);
    if (!base)
        return cbm_type_unknown();

    /* A loaded module's member (`const { Svc } = await import('./svc')`, `m.Svc`) that
     * is a registered class of that module: the class, so `new Svc()` there builds one
     * (ts_new_bare_class_type) and `s.run()` links. */
    if (base->kind == CBM_TYPE_MODULE) {
        const char *mq = base->data.module.module_qn;
        const char *qn = mq ? cbm_arena_sprintf(ctx->arena, "%s.%s", mq, name) : NULL;
        const CBMRegisteredType *rt = qn ? cbm_registry_lookup_type(ctx->registry, qn) : NULL;
        if (rt && !rt->is_interface && !rt->is_member_object)
            return cbm_type_named(ctx->arena, qn);
        /* A typed Variable of that module (`const { useX } = await import('./store')`):
         * the type it was registered with (ts_register_value_def). */
        const CBMRegisteredFunc *vf = qn ? cbm_registry_lookup_func(ctx->registry, qn) : NULL;
        if (vf && vf->value_type && !cbm_type_is_unknown(vf->value_type))
            return vf->value_type;
        /* A function of that module (`const { fn } = await import('./m')`): its signature
         * and its QN, which a bare `fn()` links to (ts_bound_function). */
        if (vf && vf->qualified_name && vf->signature && vf->signature->kind == CBM_TYPE_FUNC) {
            CBMType *fn = (CBMType *)cbm_arena_alloc(ctx->arena, sizeof(CBMType));
            if (fn) {
                *fn = *vf->signature;
                fn->data.func.origin_qn = vf->qualified_name;
                fn->data.func.module_member = true;
                return fn;
            }
        }
        /* Nothing the registry holds: `default`, or a barrel's re-export. An unknown
         * that keeps the member's QN, so every unknown fallback stands and a call of
         * the name can still say which member it is (ts_emit_module_member). */
        if (qn) {
            CBMType *member = (CBMType *)cbm_arena_alloc(ctx->arena, sizeof(CBMType));
            if (member) {
                memset(member, 0, sizeof(*member));
                member->kind = CBM_TYPE_UNKNOWN;
                member->data.named.qualified_name = qn;
                return member;
            }
        }
        return cbm_type_unknown();
    }

    // BUILTIN primitives delegate to their wrapper class (e.g. string → String).
    if (base->kind == CBM_TYPE_BUILTIN) {
        const char *wrap = builtin_wrapper_class(base->data.builtin.name);
        if (wrap) {
            const CBMType *wrapped = cbm_type_named(ctx->arena, wrap);
            return lookup_member_type_at(ctx, wrapped, name, depth + 1, state);
        }
        return cbm_type_unknown();
    }

    if (base->kind == CBM_TYPE_TEMPLATE) {
        // Look up on the template name (e.g., "Array", "Promise"); generic params are
        // applied via cbm_type_substitute when we know the registered type's params.
        const CBMRegisteredType *rt =
            cbm_registry_lookup_type(ctx->registry, base->data.template_type.template_name);
        if (rt) {
            // Field?
            if (rt->field_names && rt->field_types) {
                for (int i = 0; rt->field_names[i]; i++) {
                    if (strcmp(rt->field_names[i], name) == 0) {
                        if (cbm_type_is_unknown(rt->field_types[i]) ||
                            rt->field_types[i]->kind == CBM_TYPE_OBJECT_LIT) {
                            /* an inline object-type field: see the NAMED branch */
                            const CBMType *member_obj = ts_field_object_member_type(
                                ctx, base->data.template_type.template_name, name);
                            if (member_obj)
                                return member_obj;
                        }
                        return cbm_type_substitute(ctx->arena, rt->field_types[i],
                                                   rt->type_param_names,
                                                   base->data.template_type.template_args);
                    }
                }
            }
            // Method?
            if (rt->method_qns && rt->method_names) {
                for (int i = 0; rt->method_names[i]; i++) {
                    if (strcmp(rt->method_names[i], name) == 0) {
                        const CBMRegisteredFunc *f =
                            cbm_registry_lookup_func(ctx->registry, rt->method_qns[i]);
                        if (f && f->signature) {
                            return cbm_type_substitute(ctx->arena, f->signature,
                                                       rt->type_param_names,
                                                       base->data.template_type.template_args);
                        }
                    }
                }
            }
        }
        /* `cache: Cache<User>` -> `this.cache.key` on a generic class */
        const CBMType *member_obj =
            ts_field_object_member_type(ctx, base->data.template_type.template_name, name);
        if (member_obj)
            return member_obj;
        /* `Record<K, V>`: every key reads a V (`MESSAGES.admin.moved()`) */
        const CBMType *record_value = ts_record_value_type(base);
        return record_value ? record_value : cbm_type_unknown();
    }

    if (base->kind == CBM_TYPE_OBJECT_LIT) {
        if (base->data.object_lit.prop_names && base->data.object_lit.prop_types) {
            for (int i = 0; base->data.object_lit.prop_names[i]; i++) {
                if (strcmp(base->data.object_lit.prop_names[i], name) == 0) {
                    return base->data.object_lit.prop_types[i];
                }
            }
        }
        return cbm_type_unknown();
    }

    if (base->kind == CBM_TYPE_UNION) {
        // Try each branch; if any has the member, return that. (Pragmatic v1 — returns
        // first hit instead of building a union of results.)
        if (base->data.union_type.members) {
            for (int i = 0; i < base->data.union_type.count; i++) {
                if (depth + 1 >= TS_LSP_MAX_MEMBER_DEPTH)
                    break;
                const CBMType *m = lookup_member_type_at(ctx, base->data.union_type.members[i],
                                                         name, depth + 1, state);
                if (!cbm_type_is_unknown(m))
                    return m;
            }
        }
        return cbm_type_unknown();
    }

    if (base->kind == CBM_TYPE_INTERSECTION) {
        if (base->data.union_type.members) {
            for (int i = 0; i < base->data.union_type.count; i++) {
                if (depth + 1 >= TS_LSP_MAX_MEMBER_DEPTH)
                    break;
                const CBMType *m = lookup_member_type_at(ctx, base->data.union_type.members[i],
                                                         name, depth + 1, state);
                if (!cbm_type_is_unknown(m))
                    return m;
            }
        }
        return cbm_type_unknown();
    }

    if (base->kind != CBM_TYPE_NAMED)
        return cbm_type_unknown();

    const char *recv_qn = base->data.named.qualified_name;
    if (!recv_qn)
        return cbm_type_unknown();
    if (!ts_lookup_visit_named(ctx->arena, state, recv_qn, depth))
        return cbm_type_unknown();
    const CBMRegisteredType *rt = cbm_registry_resolve_alias(ctx->registry, recv_qn);
    if (!rt) {
        rt = cbm_registry_lookup_type(ctx->registry, recv_qn);
        if (!rt)
            return cbm_type_unknown();
    }

    // Direct field lookup. A field typed by an inline object type parses to unknown
    // or to an anonymous object literal (parse_ts_object_type_text); when the
    // extractor minted that object's function members (`T.field.member`), the
    // member-object type below is the field's type, since its methods are nodes a
    // call can land on and the literal's are not.
    if (rt->field_names && rt->field_types) {
        for (int i = 0; rt->field_names[i]; i++) {
            if (strcmp(rt->field_names[i], name) != 0)
                continue;
            const CBMType *ftype = rt->field_types[i];
            if (ftype && ftype->kind == CBM_TYPE_UNION)
                return ts_union_with_member_object(
                    ctx, ftype, ts_field_object_member_type(ctx, rt->qualified_name, name));
            if (!cbm_type_is_unknown(ftype) && ftype->kind != CBM_TYPE_OBJECT_LIT)
                return ftype;
            const CBMType *member_obj = ts_field_object_member_type(ctx, rt->qualified_name, name);
            return member_obj ? member_obj : ftype;
        }
    }
    // Method lookup → return the method's FUNC type.
    if (rt->method_qns && rt->method_names) {
        for (int i = 0; rt->method_names[i]; i++) {
            if (strcmp(rt->method_names[i], name) == 0) {
                const CBMRegisteredFunc *f =
                    cbm_registry_lookup_func(ctx->registry, rt->method_qns[i]);
                if (f && f->signature)
                    return f->signature;
                return cbm_type_unknown();
            }
        }
    }
    {
        const CBMType *member_obj = ts_field_object_member_type(ctx, rt->qualified_name, name);
        if (member_obj)
            return member_obj;
    }
    // Walk extends/implements.
    if (rt->embedded_types) {
        for (int i = 0; rt->embedded_types[i]; i++) {
            if (depth + 1 >= TS_LSP_MAX_MEMBER_DEPTH)
                break;
            if (ts_embedded_hides(rt, i, name))
                continue;
            const CBMType *parent = cbm_type_named(ctx->arena, rt->embedded_types[i]);
            const CBMType *m = lookup_member_type_at(ctx, parent, name, depth + 1, state);
            if (!cbm_type_is_unknown(m))
                return m;
        }
    }
    return cbm_type_unknown();
}

// TS utility types like Partial<T>, Readonly<T>, Required<T> are essentially
// transformations on T's properties — for call-edge resolution they pass through
// to T's own method/property surface. NonNullable<T> also unwraps to T.
static const CBMType *unwrap_passthrough_template(const CBMType *t) {
    if (!t || t->kind != CBM_TYPE_TEMPLATE)
        return t;
    const char *name = t->data.template_type.template_name;
    if (!name || !t->data.template_type.template_args || t->data.template_type.arg_count < 1)
        return t;
    // Single-arg utility types pass through to T's surface for method dispatch.
    if (strcmp(name, "Partial") == 0 || strcmp(name, "Required") == 0 ||
        strcmp(name, "Readonly") == 0 || strcmp(name, "NonNullable") == 0 ||
        strcmp(name, "Pick") == 0 || strcmp(name, "Omit") == 0 || strcmp(name, "Awaited") == 0) {
        return t->data.template_type.template_args[0];
    }
    // ReturnType<F>: when F is FUNC, surface F's return type for method dispatch.
    if (strcmp(name, "ReturnType") == 0) {
        const CBMType *f = t->data.template_type.template_args[0];
        if (f && f->kind == CBM_TYPE_FUNC && f->data.func.return_types &&
            f->data.func.return_types[0]) {
            return f->data.func.return_types[0];
        }
        return t;
    }
    // Exclude<T, U> / Extract<T, U>: T is a union; for method dispatch we treat the
    // result as T itself (any member's common methods still resolve via union dispatch).
    if (strcmp(name, "Exclude") == 0 || strcmp(name, "Extract") == 0) {
        return t->data.template_type.template_args[0];
    }
    // Promise<T> intentionally NOT unwrapped — methods (then/catch/finally) live on
    // the Promise registration. await-expression unwraps via ts_eval_expr_type.
    return t;
}

// Build a UNION of LITERAL string types representing keyof T, where T is a registered
// class/interface. Returns UNKNOWN if T has no fields or isn't registered.
static const CBMType *eval_keyof(TSLSPContext *ctx, const CBMType *operand) {
    if (!ctx || !operand)
        return cbm_type_unknown();
    const CBMType *base = simplify_type(ctx, operand);
    if (!base || base->kind != CBM_TYPE_NAMED)
        return cbm_type_unknown();
    const CBMRegisteredType *rt =
        cbm_registry_lookup_type(ctx->registry, base->data.named.qualified_name);
    if (!rt || !rt->field_names || !rt->field_names[0])
        return cbm_type_unknown();
    int fc = 0;
    while (rt->field_names[fc])
        fc++;
    const CBMType *members[64];
    int mc = 0;
    for (int i = 0; i < fc && mc < 63; i++) {
        members[mc++] = cbm_type_ts_literal(ctx->arena, "string", rt->field_names[i]);
    }
    members[mc] = NULL;
    if (mc == 0)
        return cbm_type_unknown();
    if (mc == 1)
        return members[0];
    return cbm_type_union(ctx->arena, members, mc);
}

// Evaluate T[K]: when K is a string literal, look up that field on T. When K is a
// type parameter (or `keyof T` itself), return UNKNOWN — pragmatic v1.
static const CBMType *eval_indexed_access(TSLSPContext *ctx, const CBMType *obj,
                                          const CBMType *key) {
    if (!ctx || !obj || !key)
        return cbm_type_unknown();
    if (key->kind == CBM_TYPE_TS_LITERAL && key->data.literal_ts.value &&
        key->data.literal_ts.tag && strcmp(key->data.literal_ts.tag, "string") == 0) {
        return lookup_member_type(ctx, obj, key->data.literal_ts.value);
    }
    return cbm_type_unknown();
}

/* Depth-guarded entry, same contract as lookup_member_type: the method walk
 * recurses through wrapper classes, union members and the extends/implements
 * chain. A cyclic chain (#1743: the Effect idiom `class Service extends
 * Context.Service<Service, I>()(...)` whose base resolved to the class itself)
 * recursed without bound and overflowed the resolver thread's stack. Past the
 * cap the method is simply not found. */
static const CBMRegisteredFunc *lookup_method(TSLSPContext *ctx, const CBMType *recv,
                                              const char *method_name) {
    TSLookupState state = {0};
    const CBMRegisteredFunc *result = lookup_method_at(ctx, recv, method_name, 0, &state);
#ifdef CBM_ENABLE_TEST_SEAMS
    if (state.steps > g_ts_max_method_lookup_steps)
        g_ts_max_method_lookup_steps = state.steps;
#endif
    return result;
}

/* Depth and shallower-only named-type visits bound cyclic inheritance work. */
static const CBMRegisteredFunc *lookup_method_at(TSLSPContext *ctx, const CBMType *recv,
                                                 const char *method_name, int depth,
                                                 TSLookupState *state) {
#ifdef CBM_ENABLE_TEST_SEAMS
    if (state)
        state->steps++;
#endif
    if (!ctx || !recv || !method_name || !state || depth >= TS_LSP_MAX_MEMBER_DEPTH)
        return NULL;
    const CBMType *base = simplify_type(ctx, recv);
    if (!base)
        return NULL;
    base = unwrap_passthrough_template(base);
    if (!base)
        return NULL;

    // BUILTIN primitives → look up via the wrapper class (string → String, etc.).
    if (base->kind == CBM_TYPE_BUILTIN) {
        const char *wrap = builtin_wrapper_class(base->data.builtin.name);
        if (wrap) {
            const CBMType *wrapped = cbm_type_named(ctx->arena, wrap);
            return lookup_method_at(ctx, wrapped, method_name, depth + 1, state);
        }
        return NULL;
    }

    if (ctx->debug) {
        const char *base_qn = (base->kind == CBM_TYPE_NAMED) ? base->data.named.qualified_name
                              : (base->kind == CBM_TYPE_TEMPLATE)
                                  ? base->data.template_type.template_name
                                  : "<other>";
        fprintf(stderr, "[ts_lsp] lookup_method: recv_kind=%d recv_qn=%s method=%s\n",
                (int)base->kind, base_qn ? base_qn : "(null)", method_name);
    }

    if (base->kind == CBM_TYPE_TEMPLATE) {
        const CBMRegisteredType *rt =
            cbm_registry_lookup_type(ctx->registry, base->data.template_type.template_name);
        if (rt && rt->method_qns && rt->method_names) {
            for (int i = 0; rt->method_names[i]; i++) {
                if (strcmp(rt->method_names[i], method_name) == 0) {
                    return cbm_registry_lookup_func(ctx->registry, rt->method_qns[i]);
                }
            }
        }
        /* A type registered from another file's definitions carries no method list;
         * its members are funcs keyed by receiver, as the NAMED branch below reads
         * them (`r: Req<T>` with `Req` imported, `r.isMet(d)`). */
        if (base->data.template_type.template_name) {
            const CBMRegisteredFunc *tf = cbm_registry_lookup_method_aliased(
                ctx->registry, base->data.template_type.template_name, method_name);
            if (tf)
                return tf;
        }
    }

    if (base->kind == CBM_TYPE_UNION || base->kind == CBM_TYPE_INTERSECTION) {
        if (base->data.union_type.members) {
            for (int i = 0; i < base->data.union_type.count; i++) {
                if (depth + 1 >= TS_LSP_MAX_MEMBER_DEPTH)
                    break;
                const CBMRegisteredFunc *f = lookup_method_at(ctx, base->data.union_type.members[i],
                                                              method_name, depth + 1, state);
                if (f)
                    return f;
            }
        }
        return NULL;
    }

    if (base->kind != CBM_TYPE_NAMED)
        return NULL;
    const char *recv_qn = base->data.named.qualified_name;
    if (!recv_qn)
        return NULL;

    if (!ts_lookup_visit_named(ctx->arena, state, recv_qn, depth))
        return NULL;

    const CBMRegisteredFunc *f =
        cbm_registry_lookup_method_aliased(ctx->registry, recv_qn, method_name);
    if (f)
        return f;

    // Walk extends/implements via the registered type.
    const CBMRegisteredType *rt = cbm_registry_lookup_type(ctx->registry, recv_qn);
    if (rt && rt->embedded_types) {
        for (int i = 0; rt->embedded_types[i]; i++) {
            if (depth + 1 >= TS_LSP_MAX_MEMBER_DEPTH)
                break;
            if (ts_embedded_hides(rt, i, method_name))
                continue;
            const CBMType *parent = cbm_type_named(ctx->arena, rt->embedded_types[i]);
            const CBMRegisteredFunc *pf =
                lookup_method_at(ctx, parent, method_name, depth + 1, state);
            if (pf)
                return pf;
        }
    }
    return NULL;
}

/* Select one overload for both edge emission and call-expression return
 * typing.  The first lookup preserves wrapper/alias/inheritance/template/union
 * traversal; its receiver identifies the concrete overload set. */
static const CBMRegisteredFunc *ts_lookup_method_for_call(TSLSPContext *ctx, const CBMType *recv,
                                                          const char *method_name, TSNode args) {
    const CBMRegisteredFunc *fallback = lookup_method(ctx, recv, method_name);
    if (!fallback || !fallback->receiver_type)
        return fallback;

    int arg_count = ts_node_is_null(args) ? 0 : (int)ts_node_named_child_count(args);
    const CBMRegisteredFunc *selected = NULL;
    if (arg_count > 0 && arg_count <= 16) {
        const CBMType *arg_types[16] = {0};
        for (int i = 0; i < arg_count; i++) {
            arg_types[i] = ts_eval_expr_type(ctx, ts_node_named_child(args, (uint32_t)i));
        }
        selected = cbm_registry_lookup_method_by_types(ctx->registry, fallback->receiver_type,
                                                       method_name, arg_types, arg_count);
    } else {
        selected = cbm_registry_lookup_method_by_args(ctx->registry, fallback->receiver_type,
                                                      method_name, arg_count);
    }
    return selected ? selected : fallback;
}

/* Select a free function/namespace export by the same ordered argument types
 * used for method overloads.  Edge emission and expression return typing must
 * share this decision; otherwise the graph can point at one overload while a
 * chained call is typed from another. */
static const CBMRegisteredFunc *ts_lookup_symbol_in_module(TSLSPContext *ctx,
                                                           const char *lookup_module,
                                                           const char *symbol_name, TSNode args) {
    int arg_count = ts_node_is_null(args) ? 0 : (int)ts_node_named_child_count(args);
    const CBMRegisteredFunc *selected = NULL;
    if (arg_count > 0 && arg_count <= 16) {
        const CBMType *arg_types[16] = {0};
        for (int i = 0; i < arg_count; i++)
            arg_types[i] = ts_eval_expr_type(ctx, ts_node_named_child(args, (uint32_t)i));
        selected = cbm_registry_lookup_symbol_by_types(ctx->registry, lookup_module, symbol_name,
                                                       arg_types, arg_count);
    }
    if (!selected) {
        selected = cbm_registry_lookup_symbol_by_args(ctx->registry, lookup_module, symbol_name,
                                                      arg_count);
    }
    return selected;
}

static const CBMRegisteredFunc *ts_lookup_symbol_for_call(TSLSPContext *ctx, const char *module_qn,
                                                          const char *symbol_name, TSNode args) {
    if (!ctx || !ctx->registry || !module_qn || !symbol_name)
        return NULL;

    /* Import maps may carry either a module QN or an already-qualified symbol
     * QN.  The registry overload APIs accept the former, so one exact trailing
     * `.symbol` is stripped rather than producing x.symbol.symbol. The name as given
     * goes first: `Live.tsx` exporting `Live` is the module `x.Live`, which also ends
     * in the symbol. */
    size_t module_len = strlen(module_qn);
    size_t symbol_len = strlen(symbol_name);
    if (module_len <= symbol_len + 1 || module_qn[module_len - symbol_len - 1] != '.' ||
        strcmp(module_qn + module_len - symbol_len, symbol_name) != 0) {
        return ts_lookup_symbol_in_module(ctx, module_qn, symbol_name, args);
    }
    const CBMRegisteredFunc *own = ts_lookup_symbol_in_module(ctx, module_qn, symbol_name, args);
    if (own)
        return own;
    const char *stripped = cbm_arena_strndup(ctx->arena, module_qn, module_len - symbol_len - 1);
    return ts_lookup_symbol_in_module(ctx, stripped, symbol_name, args);
}

/* Map one local import binding to its module.  Duplicate bindings from
 * different modules are ambiguous and deliberately fail closed. */
static const char *ts_import_module_for_local(TSLSPContext *ctx, const char *local_name,
                                              bool *out_matched) {
    if (out_matched)
        *out_matched = false;
    if (!ctx || !local_name)
        return NULL;
    const char *matched = NULL;
    for (int i = ts_import_first(ctx, local_name); i >= 0; i = ts_import_next(ctx, local_name, i)) {
        const char *local = ctx->import_local_names ? ctx->import_local_names[i] : NULL;
        const char *module_qn = ctx->import_module_qns ? ctx->import_module_qns[i] : NULL;
        if (!local || !module_qn || strcmp(local, local_name) != 0)
            continue;
        if (out_matched)
            *out_matched = true;
        if (matched && strcmp(matched, module_qn) != 0)
            return NULL;
        matched = module_qn;
    }
    return matched;
}

static bool ts_source_imports_name(TSLSPContext *ctx, TSNode from, const char *name);

/* Runtime globals a browser or Node program calls members of without declaring them.
 * Ones the stdlib registers (console, JSON, Math, Object, Promise, ...) are typed
 * already and are not listed. */
static bool ts_runtime_global_name(const char *name) {
    static const char *const globals[] = {
        "Notification", "window",  "document",       "navigator",   "globalThis",
        "self",         "Intl",    "Reflect",        "Atomics",     "localStorage",
        "sessionStorage", "performance", "crypto",   "location",    "history",
        "screen",       "caches",  "indexedDB",      "customElements", "process",
        "Buffer",       "global",  NULL,
    };
    for (int i = 0; name && globals[i]; i++) {
        if (strcmp(name, globals[i]) == 0)
            return true;
    }
    return false;
}

/* The function keys of a file's object literals, sorted by name. `where` has
 * TS_KEY_IN_ARGUMENT for a literal written directly as a call's argument
 * (`POST({ json: async () => body })`) and TS_KEY_ELSEWHERE for any other: a literal a
 * factory, a store or `vi.hoisted` returns is what a call result does hold. */
enum { TS_KEY_IN_ARGUMENT = 1, TS_KEY_ELSEWHERE = 2 };

typedef struct {
    const char *name;
    int where;
} TsLiteralKey;

typedef struct TsLiteralKeys {
    TsLiteralKey *items;
    int count;
    int cap;
} TsLiteralKeys;

static int ts_literal_key_cmp(const void *a, const void *b) {
    return strcmp(((const TsLiteralKey *)a)->name, ((const TsLiteralKey *)b)->name);
}

static void ts_literal_keys_push(TSLSPContext *ctx, TsLiteralKeys *keys, const char *name,
                                 int where) {
    if (keys->count == keys->cap) {
        int cap = keys->cap ? keys->cap * 2 : 32;
        TsLiteralKey *grown = (TsLiteralKey *)cbm_arena_alloc(ctx->arena, cap * sizeof(*grown));
        if (!grown)
            return;
        if (keys->count)
            memcpy(grown, keys->items, keys->count * sizeof(*grown));
        keys->items = grown;
        keys->cap = cap;
    }
    keys->items[keys->count++] = (TsLiteralKey){name, where};
}

/* True when a call's value IS the literal handed to it: `Object.freeze(x)`, `Object.seal(x)`,
 * `Object.assign(a, x)`, `new Proxy(x, h)` (index v71). */
static bool ts_call_returns_its_argument(TSLSPContext *ctx, TSNode call) {
    if (node_kind_is(call, "new_expression")) {
        TSNode c = ts_node_child_by_field_name(call, "constructor",
                                               TS_LSP_FIELD_LEN("constructor"));
        char *t = node_kind_is(c, "identifier") ? node_text(ctx, c) : NULL;
        return t && strcmp(t, "Proxy") == 0;
    }
    TSNode f = ts_node_child_by_field_name(call, "function", TS_LSP_FIELD_LEN("function"));
    if (!node_kind_is(f, "member_expression"))
        return false;
    char *t = node_text(ctx, f);
    return t && (strcmp(t, "Object.freeze") == 0 || strcmp(t, "Object.seal") == 0 ||
                 strcmp(t, "Object.assign") == 0);
}

/* True when a call with type arguments holds the literal it is given:
 * `useRef<Scope>({ register })`. The name decides, not the shape: `POST<Req>({...})`,
 * `useMutation<T>({ reset() {} })` and `userApi<T>({...})` return something else. */
static bool ts_call_holds_typed_literal(TSLSPContext *ctx, TSNode call) {
    if (ts_node_is_null(ts_node_child_by_field_name(call, "type_arguments",
                                                    TS_LSP_FIELD_LEN("type_arguments"))))
        return false;
    TSNode f = ts_node_child_by_field_name(call, "function", TS_LSP_FIELD_LEN("function"));
    if (node_kind_is(f, "member_expression"))
        f = ts_node_child_by_field_name(f, "property", TS_LSP_FIELD_LEN("property"));
    char *t = ts_node_is_null(f) ? NULL : node_text(ctx, f);
    return t && (strcmp(t, "useRef") == 0 || strcmp(t, "useState") == 0);
}

/* The first argument written in an `arguments` node (a comment is a named child). */
static TSNode ts_first_argument(TSNode args) {
    uint32_t n = ts_node_named_child_count(args);
    for (uint32_t i = 0; i < n; i++) {
        TSNode a = ts_node_named_child(args, i);
        if (!node_kind_is(a, "comment"))
            return a;
    }
    return (TSNode){0};
}

static bool ts_object_is_call_argument(TSLSPContext *ctx, TSNode object) {
    TSNode arg = object;
    TSNode up = ts_node_parent(object);
    while (!ts_node_is_null(up) &&
           (node_kind_is(up, "as_expression") || node_kind_is(up, "satisfies_expression") ||
            node_kind_is(up, "parenthesized_expression") ||
            node_kind_is(up, "non_null_expression") || node_kind_is(up, "type_assertion") ||
            node_kind_is(up, "array"))) {
        arg = up;
        up = ts_node_parent(up);
    }
    if (ts_node_is_null(up) || !node_kind_is(up, "arguments"))
        return false;
    TSNode call = ts_node_parent(up);
    if (ts_node_is_null(call))
        return true;
    /* `new Proxy(x, h)` is x: h's `get` and `set` trap the value, they are not its keys. */
    if (ts_call_returns_its_argument(ctx, call))
        return node_kind_is(call, "new_expression") && !ts_node_eq(arg, ts_first_argument(up));
    return !ts_call_holds_typed_literal(ctx, call);
}

static void ts_collect_object_keys(TSLSPContext *ctx, TSNode object, TsLiteralKeys *keys) {
    int where = ts_object_is_call_argument(ctx, object) ? TS_KEY_IN_ARGUMENT : TS_KEY_ELSEWHERE;
    uint32_t n = ts_node_named_child_count(object);
    for (uint32_t i = 0; i < n; i++) {
        TSNode member = ts_node_named_child(object, i);
        TSNode key = {0};
        if (node_kind_is(member, "method_definition")) {
            key = ts_node_child_by_field_name(member, "name", TS_LSP_FIELD_LEN("name"));
        } else if (node_kind_is(member, "pair")) {
            TSNode value = ts_node_child_by_field_name(member, "value", TS_LSP_FIELD_LEN("value"));
            if (node_kind_is(value, "arrow_function") ||
                node_kind_is(value, "function_expression"))
                key = ts_node_child_by_field_name(member, "key", TS_LSP_FIELD_LEN("key"));
        }
        char *name = node_kind_is(key, "property_identifier") ? node_text(ctx, key) : NULL;
        if (name)
            ts_literal_keys_push(ctx, keys, name, where);
    }
}

static TsLiteralKeys *ts_build_literal_keys(TSLSPContext *ctx, TSNode from) {
    TsLiteralKeys *keys = (TsLiteralKeys *)cbm_arena_alloc(ctx->arena, sizeof(*keys));
    if (!keys)
        return NULL;
    memset(keys, 0, sizeof(*keys));
    TSNode root = from;
    for (TSNode up = ts_node_parent(root); !ts_node_is_null(up); up = ts_node_parent(up))
        root = up;
    TSTreeCursor cur = ts_tree_cursor_new(root);
    bool more = true;
    while (more) {
        TSNode n = ts_tree_cursor_current_node(&cur);
        if (node_kind_is(n, "object"))
            ts_collect_object_keys(ctx, n, keys);
        if (ts_tree_cursor_goto_first_child(&cur))
            continue;
        while (!ts_tree_cursor_goto_next_sibling(&cur)) {
            if (!ts_tree_cursor_goto_parent(&cur)) {
                more = false;
                break;
            }
        }
    }
    ts_tree_cursor_delete(&cur);
    if (keys->count > 1)
        qsort(keys->items, keys->count, sizeof(*keys->items), ts_literal_key_cmp);
    int kept = 0;
    for (int i = 0; i < keys->count; i++) {
        if (kept && strcmp(keys->items[kept - 1].name, keys->items[i].name) == 0)
            keys->items[kept - 1].where |= keys->items[i].where;
        else
            keys->items[kept++] = keys->items[i];
    }
    keys->count = kept;
    return keys;
}

/* A sorted set of names, one per file, built on first use. */
typedef struct TsNameSet {
    const char **items;
    int count;
    int cap;
} TsNameSet;

static void ts_name_set_push(TSLSPContext *ctx, TsNameSet *set, const char *name) {
    if (!name)
        return;
    if (set->count == set->cap) {
        int cap = set->cap ? set->cap * 2 : 32;
        const char **grown = (const char **)cbm_arena_alloc(ctx->arena, cap * sizeof(*grown));
        if (!grown)
            return;
        if (set->count)
            memcpy(grown, set->items, set->count * sizeof(*grown));
        set->items = grown;
        set->cap = cap;
    }
    set->items[set->count++] = name;
}

static int ts_name_cmp(const void *pa, const void *pb) {
    return strcmp(*(const char *const *)pa, *(const char *const *)pb);
}

static TsNameSet *ts_name_set_new(TSLSPContext *ctx) {
    TsNameSet *set = (TsNameSet *)cbm_arena_alloc(ctx->arena, sizeof(*set));
    if (set)
        memset(set, 0, sizeof(*set));
    return set;
}

static void ts_name_set_seal(TsNameSet *set) {
    if (set && set->count > 1)
        qsort(set->items, set->count, sizeof(*set->items), ts_name_cmp);
}

static bool ts_name_set_has(const TsNameSet *set, const char *name) {
    return set && set->count && name &&
           bsearch(&name, set->items, set->count, sizeof(*set->items), ts_name_cmp) != NULL;
}

static TSNode ts_root_of(TSNode n) {
    for (TSNode up = ts_node_parent(n); !ts_node_is_null(up); up = ts_node_parent(up))
        n = up;
    return n;
}

/* The holder a write names, past the wrappers a call does not spell: `(h as any)`,
 * `h satisfies T`, `(h)` and `h!`, the same list the extractor strips (es_holder_name), so
 * both drop the same keys. */
static TSNode ts_strip_write_holder(TSNode v) {
    while (!ts_node_is_null(v) &&
           (node_kind_is(v, "as_expression") || node_kind_is(v, "satisfies_expression") ||
            node_kind_is(v, "parenthesized_expression") || node_kind_is(v, "non_null_expression")))
        v = ts_node_named_child(v, 0);
    return v;
}

/* One spelling for a holder, so a write and a read of it meet: `cfg?.h`, `cfg["h"]` and
 * `cfg?.["h"]` are all `cfg.h`. A key that is not a plain name keeps its brackets. In place. */
static void ts_canon_holder(char *text) {
    if (!text)
        return;
    char *w = text;
    const char *r = text;
    while (*r) {
        if (r[0] == '?' && r[1] == '.') {
            r += r[2] == '[' ? 2 : 1;
            continue;
        }
        if (r[0] == '[' && (r[1] == '"' || r[1] == '\'' || r[1] == '`')) {
            const char *k = r + 2;
            const char *e = k;
            while ((*e >= 'a' && *e <= 'z') || (*e >= 'A' && *e <= 'Z') ||
                   (*e >= '0' && *e <= '9') || *e == '_' || *e == '$')
                e++;
            if (e > k && e[0] == r[1] && e[1] == ']') {
                *w++ = '.';
                while (k < e)
                    *w++ = *k++;
                r = e + 2;
                continue;
            }
        }
        *w++ = *r++;
    }
    *w = '\0';
}

/* The holder a write names, spelled as a read spells it: the wrappers ts_strip_write_holder
 * drops are dropped at EVERY level, so `(cfg as any).hs` and `cfg!.hs` are `cfg.hs`, not
 * only the outermost. NULL for a chain that does not end in a name or `this`. */
static char *ts_holder_text(TSLSPContext *ctx, TSNode v, int depth) {
    v = ts_strip_write_holder(v);
    if (ts_node_is_null(v) || depth > TS_LSP_HOLDER_DEPTH_MAX)
        return NULL;
    if (node_kind_is(v, "identifier") || node_kind_is(v, "this"))
        return node_text(ctx, v);
    bool member = node_kind_is(v, "member_expression");
    if (!member && !node_kind_is(v, "subscript_expression"))
        return NULL;
    char *o = ts_holder_text(
        ctx, ts_node_child_by_field_name(v, "object", TS_LSP_FIELD_LEN("object")), depth + 1);
    /* TS_LSP_FIELD_LEN takes sizeof of its literal: one literal per call. */
    TSNode k = member ? ts_node_child_by_field_name(v, "property", TS_LSP_FIELD_LEN("property"))
                      : ts_node_child_by_field_name(v, "index", TS_LSP_FIELD_LEN("index"));
    char *kt = ts_node_is_null(k) ? NULL : node_text(ctx, k);
    if (!o || !kt)
        return NULL;
    return member ? cbm_arena_sprintf(ctx->arena, "%s.%s", o, kt)
                  : cbm_arena_sprintf(ctx->arena, "%s[%s]", o, kt);
}

/* A written name with a computed key in its holder (`rows[i].run`, `h[k].go`) can be any
 * element or key there: "rows.*", the part before that key, so every read under it meets
 * it. A number index stays as written. Call after ts_canon_holder. */
static char *ts_widen_computed(TSLSPContext *ctx, char *name) {
    for (char *b = name ? strchr(name, '[') : NULL; b; b = strchr(b + 1, '[')) {
        if (b[1] >= '0' && b[1] <= '9')
            continue;
        return cbm_arena_sprintf(ctx->arena, "%.*s.*", (int)(b - name), name);
    }
    return name;
}

/* `h["k"] = ...` is "h.k". `h[x] = ...` and `Object.assign(h, ...)` can write any key of h:
 * "h.*", never bare "h", which says the name itself holds another value. */
static void ts_note_key_write(TSLSPContext *ctx, TsNameSet *set, TSNode holder, TSNode index) {
    char *text = ts_holder_text(ctx, holder, 0);
    if (!text)
        return;
    ts_canon_holder(text);
    char *wide = ts_widen_computed(ctx, text);
    if (wide != text) {
        ts_name_set_push(ctx, set, wide);
        return;
    }
    char *raw = !ts_node_is_null(index) && node_kind_is(index, "string") ? node_text(ctx, index)
                                                                          : NULL;
    size_t n = raw ? strlen(raw) : 0;
    if (n >= 3)
        ts_name_set_push(ctx, set,
                         cbm_arena_sprintf(ctx->arena, "%s.%.*s", text, (int)(n - 2), raw + 1));
    else
        ts_name_set_push(ctx, set, cbm_arena_sprintf(ctx->arena, "%s.*", text));
}

/* "h.k" for `h.k`, `(h as any).k`, `h!.k`, `(h as any).g.k` and `h["x"].k`, as a call
 * spells the holder; "h.*" for `h[x].k` (ts_widen_computed). */
static char *ts_written_member_name(TSLSPContext *ctx, TSNode left) {
    TSNode p = ts_node_child_by_field_name(left, "property", TS_LSP_FIELD_LEN("property"));
    char *o = ts_node_is_null(p)
                  ? NULL
                  : ts_holder_text(
                        ctx, ts_node_child_by_field_name(left, "object", TS_LSP_FIELD_LEN("object")),
                        0);
    char *name = o ? cbm_arena_sprintf(ctx->arena, "%s.%s", o, node_text(ctx, p))
                   : node_text(ctx, left);
    ts_canon_holder(name);
    return ts_widen_computed(ctx, name);
}

/* Everything this file assigns to after declaring it: `x = ...`, `x.y = ...`, and the keys
 * it writes by other spellings (ts_note_key_write). */
static TsNameSet *ts_build_assigned_names(TSLSPContext *ctx, TSNode from) {
    TsNameSet *set = ts_name_set_new(ctx);
    if (!set)
        return NULL;
    TSTreeCursor cur = ts_tree_cursor_new(ts_root_of(from));
    bool more = true;
    while (more) {
        TSNode n = ts_tree_cursor_current_node(&cur);
        if (node_kind_is(n, "assignment_expression") ||
            node_kind_is(n, "augmented_assignment_expression")) {
            TSNode left = ts_node_child_by_field_name(n, "left", TS_LSP_FIELD_LEN("left"));
            if (node_kind_is(left, "identifier"))
                ts_name_set_push(ctx, set, node_text(ctx, left));
            else if (node_kind_is(left, "member_expression"))
                ts_name_set_push(ctx, set, ts_written_member_name(ctx, left));
            else if (node_kind_is(left, "subscript_expression"))
                ts_note_key_write(ctx, set,
                                  ts_node_child_by_field_name(left, "object",
                                                              TS_LSP_FIELD_LEN("object")),
                                  ts_node_child_by_field_name(left, "index",
                                                              TS_LSP_FIELD_LEN("index")));
        } else if (node_kind_is(n, "call_expression")) {
            TSNode f = ts_node_child_by_field_name(n, "function", TS_LSP_FIELD_LEN("function"));
            TSNode args = ts_node_child_by_field_name(n, "arguments",
                                                      TS_LSP_FIELD_LEN("arguments"));
            char *t = node_kind_is(f, "member_expression") ? node_text(ctx, f) : NULL;
            if (t && strcmp(t, "Object.assign") == 0 && !ts_node_is_null(args))
                ts_note_key_write(ctx, set, ts_first_argument(args), (TSNode){0});
        }
        if (ts_tree_cursor_goto_first_child(&cur))
            continue;
        while (!ts_tree_cursor_goto_next_sibling(&cur)) {
            if (!ts_tree_cursor_goto_parent(&cur)) {
                more = false;
                break;
            }
        }
    }
    ts_tree_cursor_delete(&cur);
    ts_name_set_seal(set);
    return set;
}

/* The names one top-level statement declares. */
static void ts_note_module_declaration(TSLSPContext *ctx, TsNameSet *set, TSNode st) {
    if (node_kind_is(st, "export_statement"))
        st = ts_node_child_by_field_name(st, "declaration", TS_LSP_FIELD_LEN("declaration"));
    if (node_kind_is(st, "ambient_declaration") && ts_node_named_child_count(st) > 0)
        st = ts_node_named_child(st, 0);
    if (node_kind_is(st, "lexical_declaration") || node_kind_is(st, "variable_declaration")) {
        uint32_t m = ts_node_named_child_count(st);
        for (uint32_t j = 0; j < m; j++) {
            TSNode d = ts_node_named_child(st, j);
            TSNode nm = node_kind_is(d, "variable_declarator")
                            ? ts_node_child_by_field_name(d, "name", TS_LSP_FIELD_LEN("name"))
                            : (TSNode){0};
            if (node_kind_is(nm, "identifier"))
                ts_name_set_push(ctx, set, node_text(ctx, nm));
        }
    } else if (node_kind_is(st, "function_declaration") ||
               node_kind_is(st, "generator_function_declaration") ||
               node_kind_is(st, "function_signature") || node_kind_is(st, "class_declaration") ||
               node_kind_is(st, "abstract_class_declaration")) {
        TSNode nm = ts_node_child_by_field_name(st, "name", TS_LSP_FIELD_LEN("name"));
        if (!ts_node_is_null(nm))
            ts_name_set_push(ctx, set, node_text(ctx, nm));
    }
}

/* True when this file's top level declares `name`. Indexed once per file: a const nested
 * in a function is registered under the same QN as a module-level one. */
static bool ts_module_declares(TSLSPContext *ctx, TSNode site, const char *name) {
    if (!ctx->module_names) {
        TsNameSet *set = ts_name_set_new(ctx);
        if (!set)
            return true;
        TSTreeCursor cur = ts_tree_cursor_new(ts_root_of(site));
        if (ts_tree_cursor_goto_first_child(&cur)) {
            do {
                ts_note_module_declaration(ctx, set, ts_tree_cursor_current_node(&cur));
            } while (ts_tree_cursor_goto_next_sibling(&cur));
        }
        ts_tree_cursor_delete(&cur);
        ts_name_set_seal(set);
        ctx->module_names = set;
    }
    return ts_name_set_has(ctx->module_names, name);
}

/* True when this file assigns to `name` (`x = ...`, `x.y = ...`, "x.*" for any key of x)
 * after declaring it. */
static bool ts_name_assigned(TSLSPContext *ctx, TSNode site, const char *name) {
    if (!ctx->assigned_names)
        ctx->assigned_names = ts_build_assigned_names(ctx, site);
    if (name && (strchr(name, '[') || strchr(name, '?'))) {
        char *c = cbm_arena_sprintf(ctx->arena, "%s", name);
        if (c) {
            ts_canon_holder(c);
            name = c;
        }
    }
    return ts_name_set_has(ctx->assigned_names, name);
}

/* True for a written index past the first: a list's type is its first element's. */
static bool ts_index_past_first(TSLSPContext *ctx, TSNode index) {
    if (!node_kind_is(index, "number"))
        return false;
    char *t = node_text(ctx, index);
    return !t || strcmp(t, "0") != 0;
}

/* True when the function a literal's key held need not be what `obj.key()` calls: `rows[1]`
 * is not the first element, and `obj = ...`, `obj.key = ...` or an assignment to any part
 * of `obj` (`cfg = ...` for `cfg.h.go()`, `rows = ...` or `rows[0] = ...` for
 * `rows[0].run()`) anywhere in the file may have replaced it. A NULL `key` asks about `obj`
 * itself. By spelling, file-wide: a miss beats a link the call cannot reach (index v71). */
static bool ts_held_key_replaced(TSLSPContext *ctx, TSNode site, TSNode obj, const char *key) {
    TSNode o = ts_strip_value_wrappers(obj);
    if (node_kind_is(o, "subscript_expression") &&
        ts_index_past_first(ctx,
                            ts_node_child_by_field_name(o, "index", TS_LSP_FIELD_LEN("index"))))
        return true;
    if (!node_kind_is(o, "identifier") && !node_kind_is(o, "member_expression") &&
        !node_kind_is(o, "subscript_expression"))
        return false;
    char *text = node_text(ctx, o);
    /* No written name holds a call, and cutting one (`mk({ ...big... }).cfg.hs`) at every
     * `.` and `[` costs a pass per cut. */
    if (!text || strchr(text, '('))
        return false;
    ts_canon_holder(text);
    if (key && ts_name_assigned(ctx, site, cbm_arena_sprintf(ctx->arena, "%s.%s", text, key)))
        return true;
    for (;;) {
        if (ts_name_assigned(ctx, site, text) ||
            ts_name_assigned(ctx, site, cbm_arena_sprintf(ctx->arena, "%s.*", text)))
            return true;
        /* `rows[0]` is part of `rows` as `cfg.h` is of `cfg` */
        char *cut = strrchr(text, '.');
        char *br = strrchr(text, '[');
        if (br && (!cut || br > cut))
            cut = br;
        if (!cut)
            return false;
        *cut = '\0';
    }
}

/* The key `h["k"]` names; NULL for any other index. */
static char *ts_string_index_key(TSLSPContext *ctx, TSNode index) {
    char *raw = !ts_node_is_null(index) && node_kind_is(index, "string") ? node_text(ctx, index)
                                                                          : NULL;
    size_t n = raw ? strlen(raw) : 0;
    if (n < 3)
        return NULL;
    raw[n - 1] = '\0';
    return raw + 1;
}

/* A held function's type that no longer says which function it is: the value may be
 * another, so its signature stands and no link rests on it. */
static const CBMType *ts_func_unheld(TSLSPContext *ctx, const CBMType *t) {
    CBMType *copy = (CBMType *)cbm_arena_alloc(ctx->arena, sizeof(CBMType));
    if (!copy)
        return cbm_type_unknown();
    *copy = *t;
    copy->data.func.origin_qn = NULL;
    copy->data.func.module_member = false;
    return copy;
}

/* `t` with its held functions dropped: every one for a null `obj` (a value that is not the
 * literal `t` describes, nested literals too), else each key of `obj` that
 * ts_held_key_replaced says can hold another. A copy, since `t` is shared with its other
 * readers: `rows[0]` and `rows[1]` have one type. */
static const CBMType *ts_held_dropped(TSLSPContext *ctx, const CBMType *t, TSNode site, TSNode obj,
                                      int depth) {
    bool every = ts_node_is_null(obj);
    if (t && t->kind == CBM_TYPE_FUNC && t->data.func.origin_qn && every &&
        !t->data.func.module_member)
        return ts_func_unheld(ctx, t);
    if (!t || t->kind != CBM_TYPE_OBJECT_LIT || depth > 4 || !t->data.object_lit.prop_names ||
        !t->data.object_lit.prop_types)
        return t;
    const char **names = t->data.object_lit.prop_names;
    const CBMType **types = t->data.object_lit.prop_types;
    size_t count = 0;
    while (names[count])
        count++;
    const CBMType **dropped = NULL;
    for (size_t i = 0; i < count; i++) {
        const CBMType *was = types[i];
        const CBMType *now = was;
        if (every)
            now = ts_held_dropped(ctx, was, site, obj, depth + 1);
        else if (was && was->kind == CBM_TYPE_FUNC && was->data.func.origin_qn &&
                 ts_held_key_replaced(ctx, site, obj, names[i]))
            now = ts_func_unheld(ctx, was);
        else if (was && was->kind == CBM_TYPE_OBJECT_LIT &&
                 ts_held_key_replaced(ctx, site, obj, names[i]))
            now = ts_held_dropped(ctx, was, site, (TSNode){0}, depth + 1);
        if (now == was)
            continue;
        if (!dropped) {
            dropped = (const CBMType **)cbm_arena_alloc(ctx->arena,
                                                        (count + 1) * sizeof(*dropped));
            if (!dropped)
                return t;
            memcpy(dropped, types, count * sizeof(*dropped));
            dropped[count] = NULL;
        }
        dropped[i] = now;
    }
    if (!dropped)
        return t;
    CBMType *copy = (CBMType *)cbm_arena_alloc(ctx->arena, sizeof(CBMType));
    if (!copy)
        return t;
    *copy = *t;
    copy->data.object_lit.prop_types = dropped;
    return copy;
}

/* True when `name` is a function key of a literal written as a call's argument in this
 * file, and of no other literal. Indexed once per file: this runs per member call. */
static bool ts_name_only_keys_argument_literals(TSLSPContext *ctx, TSNode site, const char *name) {
    if (!ctx->literal_keys)
        ctx->literal_keys = ts_build_literal_keys(ctx, site);
    const TsLiteralKeys *keys = ctx->literal_keys;
    if (!keys || !keys->count)
        return false;
    TsLiteralKey wanted = {name, 0};
    const TsLiteralKey *hit = (const TsLiteralKey *)bsearch(&wanted, keys->items, keys->count,
                                                            sizeof(*keys->items),
                                                            ts_literal_key_cmp);
    return hit && hit->where == TS_KEY_IN_ARGUMENT;
}

/* The interface a `declare global` block adds a runtime global's members to:
 * `window.gtag()` reads `interface Window { gtag }`, `localStorage.x()` reads `Storage`,
 * `document.x()` reads `Document`, `process.x()` reads `Process` (in `namespace NodeJS`).
 * The global object itself (`window`, `self`, `globalThis`, `global`) is `Window`. */
static const char *ts_runtime_global_interface(TSLSPContext *ctx, const char *root) {
    if (strcmp(root, "window") == 0 || strcmp(root, "self") == 0 ||
        strcmp(root, "globalThis") == 0 || strcmp(root, "global") == 0)
        return "Window";
    if (strcmp(root, "localStorage") == 0 || strcmp(root, "sessionStorage") == 0)
        return "Storage";
    if (root[0] < 'a' || root[0] > 'z')
        return root;
    char *iface = cbm_arena_sprintf(ctx->arena, "%s", root);
    if (iface)
        iface[0] = (char)(iface[0] - 'a' + 'A');
    return iface;
}

static bool ts_name_field_is(TSLSPContext *ctx, TSNode node, const char *want) {
    TSNode nm = ts_node_child_by_field_name(node, "name", TS_LSP_FIELD_LEN("name"));
    if (ts_node_is_null(nm))
        return false;
    char *text = node_text(ctx, nm);
    return text && strcmp(text, want) == 0;
}

/* True when `block` (a `declare global` body, or a namespace inside one) declares
 * `member` on interface `iface`, or, when `as_var` (the global object, at the block's
 * top level only), as a `var` or `function` of the block: `declare global { var trace }`
 * is what `globalThis.trace()` and `global.trace()` call. */
static bool ts_global_block_declares(TSLSPContext *ctx, TSNode block, const char *iface,
                                     bool as_var, const char *member, int depth) {
    uint32_t n = ts_node_named_child_count(block);
    for (uint32_t i = 0; i < n; i++) {
        TSNode st = ts_node_named_child(block, i);
        if (node_kind_is(st, "expression_statement") && ts_node_named_child_count(st) == 1)
            st = ts_node_named_child(st, 0);
        if (node_kind_is(st, "internal_module")) {
            TSNode body = ts_node_child_by_field_name(st, "body", TS_LSP_FIELD_LEN("body"));
            if (depth < 3 && !ts_node_is_null(body) &&
                ts_global_block_declares(ctx, body, iface, false, member, depth + 1))
                return true;
            continue;
        }
        if (node_kind_is(st, "interface_declaration")) {
            TSNode body = ts_node_child_by_field_name(st, "body", TS_LSP_FIELD_LEN("body"));
            if (ts_node_is_null(body) || !ts_name_field_is(ctx, st, iface))
                continue;
            uint32_t m = ts_node_named_child_count(body);
            for (uint32_t j = 0; j < m; j++) {
                TSNode sig = ts_node_named_child(body, j);
                if ((node_kind_is(sig, "property_signature") ||
                     node_kind_is(sig, "method_signature")) &&
                    ts_name_field_is(ctx, sig, member))
                    return true;
            }
            continue;
        }
        if (!as_var)
            continue;
        if ((node_kind_is(st, "function_signature") ||
             node_kind_is(st, "function_declaration")) &&
            ts_name_field_is(ctx, st, member))
            return true;
        if (node_kind_is(st, "variable_declaration") || node_kind_is(st, "lexical_declaration")) {
            uint32_t m = ts_node_named_child_count(st);
            for (uint32_t j = 0; j < m; j++) {
                TSNode d = ts_node_named_child(st, j);
                if (node_kind_is(d, "variable_declarator") && ts_name_field_is(ctx, d, member))
                    return true;
            }
        }
    }
    return false;
}

/* True when the file's top-level `declare global { ... }` declares the member this call
 * names on the runtime global's own type (`interface Window { gtag(...): void }` for
 * `window.gtag()`), so the call may well reach a declaration of this file. A member the
 * block does not declare (`localStorage.getItem()` beside a local `getItem`) is not
 * covered: upstream's builtin-global receiver gate still refuses its same_module match.
 * Only the calling file is read: an augmentation kept in a separate `global.d.ts` does
 * not count, so `window.gtag()` in another file links to no `Window.gtag` by name.
 * Accepted as a limit (PO, 2026-11-01); a project-wide set of augmented members in the
 * cross registry would lift it. */
static bool ts_source_augments_global(TSLSPContext *ctx, TSNode from, const char *global,
                                      const char *member) {
    const char *iface = member ? ts_runtime_global_interface(ctx, global) : NULL;
    if (!iface)
        return false;
    bool as_var = strcmp(iface, "Window") == 0;
    TSNode root = from;
    for (TSNode up = ts_node_parent(root); !ts_node_is_null(up); up = ts_node_parent(up))
        root = up;
    uint32_t n = ts_node_named_child_count(root);
    for (uint32_t i = 0; i < n; i++) {
        TSNode stmt = ts_node_named_child(root, i);
        if (!node_kind_is(stmt, "ambient_declaration"))
            continue;
        uint32_t m = ts_node_named_child_count(stmt);
        for (uint32_t j = 0; j < m; j++) {
            TSNode block = ts_node_named_child(stmt, j);
            if (node_kind_is(block, "statement_block") &&
                ts_global_block_declares(ctx, block, iface, as_var, member, 0))
                return true;
        }
    }
    return false;
}

/* True when this file neither binds nor imports nor declares `name` at module level,
 * so it can only be a runtime global. The import check reads the file's own `import`
 * statements as well as ctx->import_local_names, which the cross-file pass fills only
 * from IMPORTS edges that materialized: both passes then agree on an import whose
 * target did not resolve (`import * as crypto from "@/lib/crypto"`, a bad path). */
static bool ts_name_undeclared_here(TSLSPContext *ctx, TSNode site, const char *name) {
    if (!name || ts_scope_has_binding(ctx->current_scope, name))
        return false;
    if (ts_source_imports_name(ctx, site, name))
        return false;
    for (int i = 0; i < ctx->import_count; i++) {
        const char *local = ctx->import_local_names ? ctx->import_local_names[i] : NULL;
        if (local && strcmp(local, name) == 0)
            return false;
    }
    if (ctx->module_qn) {
        const char *own = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, name);
        if (own && (cbm_registry_lookup_type(ctx->registry, own) ||
                    cbm_registry_lookup_func(ctx->registry, own)))
            return false;
    }
    return true;
}

/* True when a block's own statements declare `name` (`const name = ...`,
 * `function name()`, `class name`): a binding nearer than any enclosing parameter. */
static bool ts_block_declares(TSLSPContext *ctx, TSNode block, const char *name) {
    uint32_t n = ts_node_named_child_count(block);
    for (uint32_t i = 0; i < n; i++) {
        TSNode st = ts_node_named_child(block, i);
        if (node_kind_is(st, "lexical_declaration") ||
            node_kind_is(st, "variable_declaration")) {
            uint32_t m = ts_node_named_child_count(st);
            for (uint32_t j = 0; j < m; j++) {
                TSNode d = ts_node_named_child(st, j);
                TSNode nm = node_kind_is(d, "variable_declarator")
                                ? ts_node_child_by_field_name(d, "name", TS_LSP_FIELD_LEN("name"))
                                : (TSNode){0};
                char *t = node_kind_is(nm, "identifier") ? node_text(ctx, nm) : NULL;
                if (t && strcmp(t, name) == 0)
                    return true;
            }
        } else if (node_kind_is(st, "function_declaration") ||
                   node_kind_is(st, "generator_function_declaration") ||
                   node_kind_is(st, "class_declaration")) {
            TSNode nm = ts_node_child_by_field_name(st, "name", TS_LSP_FIELD_LEN("name"));
            char *t = ts_node_is_null(nm) ? NULL : node_text(ctx, nm);
            if (t && strcmp(t, name) == 0)
                return true;
        }
    }
    return false;
}

/* True when `name` is a formal parameter of a function enclosing `site`: a value the
 * caller hands in, never a declaration of this module. A plain identifier parameter
 * (`f`, `f?`, `f = d` in TS and in JS, the lone `f` of `f => ...`); a destructured one
 * is not judged. The nearest binding wins: a `const f` or `function f` declared in a
 * block between the call and that function shadows the parameter, so it is not one. */
static bool ts_name_is_enclosing_param(TSLSPContext *ctx, TSNode site, const char *name) {
    for (TSNode up = ts_node_parent(site); !ts_node_is_null(up); up = ts_node_parent(up)) {
        const char *k = ts_node_type(up);
        if (strcmp(k, "statement_block") == 0 && ts_block_declares(ctx, up, name))
            return false;
        if (strcmp(k, "function_declaration") != 0 && strcmp(k, "function_expression") != 0 &&
            strcmp(k, "function") != 0 && strcmp(k, "arrow_function") != 0 &&
            strcmp(k, "method_definition") != 0 &&
            strcmp(k, "generator_function_declaration") != 0 &&
            strcmp(k, "generator_function") != 0)
            continue;
        TSNode lone = ts_node_child_by_field_name(up, "parameter", TS_LSP_FIELD_LEN("parameter"));
        if (node_kind_is(lone, "identifier")) {
            char *t = node_text(ctx, lone);
            if (t && strcmp(t, name) == 0)
                return true;
        }
        TSNode params =
            ts_node_child_by_field_name(up, "parameters", TS_LSP_FIELD_LEN("parameters"));
        uint32_t n = ts_node_is_null(params) ? 0 : ts_node_named_child_count(params);
        for (uint32_t i = 0; i < n; i++) {
            TSNode p = ts_node_named_child(params, i);
            /* JS puts `f = d` straight under formal_parameters (an assignment_pattern);
             * TS wraps it in a required_parameter whose `pattern` is the name. */
            TSNode pat = node_kind_is(p, "identifier") || node_kind_is(p, "assignment_pattern")
                             ? p
                             : ts_node_child_by_field_name(p, "pattern",
                                                           TS_LSP_FIELD_LEN("pattern"));
            if (node_kind_is(pat, "assignment_pattern"))
                pat = ts_node_child_by_field_name(pat, "left", TS_LSP_FIELD_LEN("left"));
            if (node_kind_is(pat, "identifier")) {
                char *t = node_text(ctx, pat);
                if (t && strcmp(t, name) == 0)
                    return true;
            }
        }
    }
    return false;
}

/* The names under an `import` clause: a default import, a namespace import, a named
 * specifier (its alias when it has one; a `type` specifier counts). */
static void ts_note_import_clause(TSLSPContext *ctx, TsNameSet *set, TSNode node) {
    if (node_kind_is(node, "import_specifier")) {
        TSNode bound = ts_node_child_by_field_name(node, "alias", TS_LSP_FIELD_LEN("alias"));
        if (ts_node_is_null(bound))
            bound = ts_node_child_by_field_name(node, "name", TS_LSP_FIELD_LEN("name"));
        if (!ts_node_is_null(bound))
            ts_name_set_push(ctx, set, node_text(ctx, bound));
        return;
    }
    if (node_kind_is(node, "identifier")) {
        ts_name_set_push(ctx, set, node_text(ctx, node));
        return;
    }
    uint32_t n = ts_node_named_child_count(node);
    for (uint32_t i = 0; i < n; i++)
        ts_note_import_clause(ctx, set, ts_node_named_child(node, i));
}

/* True when a top-level `import` statement of this file binds `name`. The cross-file
 * pass is handed only the imports that materialized as IMPORTS edges, so a package
 * import (`@nestjs/testing`) is missing from ctx->import_local_names there while the
 * per-file pass has it; the file's own source is what both passes share. Indexed once
 * per file: a held key asks for every name it holds. */
static bool ts_source_imports_name(TSLSPContext *ctx, TSNode from, const char *name) {
    if (!name)
        return false;
    if (!ctx->imported_names) {
        TsNameSet *set = ts_name_set_new(ctx);
        if (!set)
            return false;
        TSTreeCursor cur = ts_tree_cursor_new(ts_root_of(from));
        if (ts_tree_cursor_goto_first_child(&cur)) {
            do {
                TSNode stmt = ts_tree_cursor_current_node(&cur);
                if (!node_kind_is(stmt, "import_statement"))
                    continue;
                uint32_t m = ts_node_named_child_count(stmt);
                for (uint32_t j = 0; j < m; j++) {
                    TSNode clause = ts_node_named_child(stmt, j);
                    if (node_kind_is(clause, "import_clause"))
                        ts_note_import_clause(ctx, set, clause);
                }
            } while (ts_tree_cursor_goto_next_sibling(&cur));
        }
        ts_tree_cursor_delete(&cur);
        ts_name_set_seal(set);
        ctx->imported_names = set;
    }
    return ts_name_set_has(ctx->imported_names, name);
}

/* Type of `new C()` for a bare class name, in TS scoping order: a class
 * declared in this module, else the class an unambiguous import binding
 * names, else the historical current-module spelling. Without the import
 * step (#1354) `new ImportedClass()` was typed as a phantom current-module
 * class, so every method call on the instance missed the registry and the
 * cross-file edge was lost while the same code in the class's own file
 * resolved. One hashed type lookup; the registry is only read. */
/* A class a local binding holds: `Svc` bound by `const { Svc } = await import('./svc')`
 * to that module's registered class (lookup_member_type's module case). NULL for any
 * other binding, and when nothing binds the name. */
static const CBMType *ts_bound_class_type(TSLSPContext *ctx, const char *name) {
    const CBMType *bt = name ? cbm_scope_lookup(ctx->current_scope, name) : NULL;
    if (!bt || bt->kind != CBM_TYPE_NAMED || !bt->data.named.qualified_name)
        return NULL;
    const CBMRegisteredType *rt = cbm_registry_lookup_type(ctx->registry, bt->data.named.qualified_name);
    return rt && !rt->is_interface && !rt->is_member_object ? bt : NULL;
}

static const CBMType *ts_new_bare_class_type(TSLSPContext *ctx, const char *cname) {
    /* A binding in scope shadows the module's names: `const { Svc } = await
     * import('./svc')` then `new Svc()` builds svc's class, never a same-named one here. */
    const CBMType *bound = ts_bound_class_type(ctx, cname);
    if (bound)
        return bound;
    if (!ctx->module_qn)
        return cbm_type_named(ctx->arena, cname);
    const char *local_qn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, cname);
    if (cbm_registry_lookup_type(ctx->registry, local_qn))
        return cbm_type_named(ctx->arena, local_qn);
    bool import_matched = false;
    const char *import_module = ts_import_module_for_local(ctx, cname, &import_matched);
    if (import_module)
        return cbm_type_named(
            ctx->arena, ts_import_symbol_qn(ctx, import_module, ts_import_export_name(ctx, cname)));
    return cbm_type_named(ctx->arena, local_qn);
}

/* Type of a `new_expression`: a bare constructor name follows TS scoping
 * (ts_new_bare_class_type), a dotted one is taken as spelled. NULL when the
 * node carries no constructor. Shared by expression evaluation and by the
 * field-initializer inference in ast_sweep_shapes, so `const t = new C()`
 * and `private t = new C()` type the instance identically. */
static const CBMType *ts_new_expression_type(TSLSPContext *ctx, TSNode node) {
    TSNode ctor = ts_node_child_by_field_name(node, "constructor", TS_LSP_FIELD_LEN("constructor"));
    if (ts_node_is_null(ctor))
        return NULL;
    char *cname = node_text(ctx, ctor);
    if (!cname)
        return NULL;
    /* `new m.Svc()` with `const m = await import('./svc')`: the module's class. */
    if (node_kind_is(ctor, "member_expression")) {
        TSNode obj = ts_node_child_by_field_name(ctor, "object", TS_LSP_FIELD_LEN("object"));
        TSNode prop = ts_node_child_by_field_name(ctor, "property", TS_LSP_FIELD_LEN("property"));
        char *on = node_kind_is(obj, "identifier") ? node_text(ctx, obj) : NULL;
        const CBMType *ot = on ? cbm_scope_lookup(ctx->current_scope, on) : NULL;
        char *pn = !ts_node_is_null(prop) ? node_text(ctx, prop) : NULL;
        if (ot && ot->kind == CBM_TYPE_MODULE && pn) {
            const CBMType *ct = lookup_member_type(ctx, ot, pn);
            if (ct && !cbm_type_is_unknown(ct))
                return ct;
        }
    }
    return strchr(cname, '.') == NULL ? ts_new_bare_class_type(ctx, cname)
                                      : cbm_type_named(ctx->arena, cname);
}

static bool ts_import_is_default(const TSLSPContext *ctx, const char *local);
static bool ts_import_binds_own_name(const TSLSPContext *ctx, const char *local);

/* True when `Name.m()` can be a member of the registered type `qn` itself: a class's
 * static method. An interface (or a minted member object) declares instance members
 * only, so `Money.format()` beside `interface Money` calls the same-named VALUE, a
 * companion object, never the interface's signature. */
static bool ts_type_has_static_members(TSLSPContext *ctx, const char *qn) {
    const CBMRegisteredType *rt = qn ? cbm_registry_lookup_type(ctx->registry, qn) : NULL;
    return rt && !rt->is_interface && !rt->is_member_object;
}

/* True when `qn` is a module-level Variable of the project, typed or not
 * (ts_note_module_variable). Walks the per-file overlay and the shared base. */
static bool ts_is_module_variable(const TSLSPContext *ctx, const char *qn) {
    if (!ctx || !qn)
        return false;
    for (const CBMTypeRegistry *r = ctx->registry; r; r = r->fallback) {
        if (r->ts_values && cbm_registry_lookup_func(r->ts_values, qn))
            return true;
    }
    return false;
}

/* True when the named import `exported` of `import_module` binds a module Variable:
 * `module.X`, or a folder index's `dir.X` (its module QN is `dir.index`). */
static bool ts_import_names_variable(TSLSPContext *ctx, const char *import_module,
                                     const char *exported) {
    if (!import_module || !exported)
        return false;
    if (ts_is_module_variable(ctx, cbm_arena_sprintf(ctx->arena, "%s.%s", import_module, exported)))
        return true;
    size_t ml = strlen(import_module);
    if (ml > 6 && strcmp(import_module + ml - 6, ".index") == 0) {
        const char *dir = cbm_arena_strndup(ctx->arena, import_module, ml - 6);
        return ts_is_module_variable(ctx, cbm_arena_sprintf(ctx->arena, "%s.%s", dir, exported));
    }
    return false;
}

static const CBMRegisteredFunc *ts_lookup_namespace_call(TSLSPContext *ctx, const char *object_name,
                                                         const char *method_name, TSNode args,
                                                         bool *out_is_import) {
    if (out_is_import)
        *out_is_import = false;
    bool import_matched = false;
    const char *import_module = ts_import_module_for_local(ctx, object_name, &import_matched);
    if (out_is_import)
        *out_is_import = import_matched;
    if (import_matched) {
        /* An import binding lexically shadows a same-named local namespace.
         * Ambiguous imports and missing imported symbols both fail closed. */
        if (!import_module)
            return NULL;
        /* A named import of a typed object literal (`import { SINGLE }`): its function
         * is `module.SINGLE.run` (extract_defs.c), not the module's own `run`. Tried
         * first, and only a plain function answers, except on a registered class (its
         * static method, below). The holder is the EXPORTED name: `import { SINGLE as S }`
         * still reaches `module.SINGLE.run`. It goes through ts_import_symbol_qn, so a
         * module named like its literal (`config.ts` exporting `config`) is resolved
         * by the registry like every other import, not read as the symbol already. */
        if (!ts_is_namespace_import(ctx, object_name)) {
            /* An UNTYPED literal's variable is never registered, so ts_import_symbol_qn
             * reads `logger.ts` exporting `logger` as the module itself; the held
             * function is still `module.logger.info`, so that name is tried first. */
            const char *exported = ts_import_export_name(ctx, object_name);
            /* An import of a folder means its index.ts, whose held functions are named
             * under the index module (`dir.index.config.load`, cbm_ts_held_holder_qn),
             * while `dir.config.load` may be a sibling module's own function. */
            const char *barrel =
                exported ? cbm_arena_sprintf(ctx->arena, "%s.index.%s", import_module, exported)
                         : NULL;
            const CBMRegisteredFunc *barrel_held =
                barrel ? ts_lookup_symbol_for_call(ctx, barrel, method_name, args) : NULL;
            if (barrel_held && !barrel_held->receiver_type)
                return barrel_held;
            const char *direct =
                exported ? cbm_arena_sprintf(ctx->arena, "%s.%s", import_module, exported) : NULL;
            const CBMRegisteredFunc *direct_held =
                direct ? ts_lookup_symbol_for_call(ctx, direct, method_name, args) : NULL;
            if (direct_held && !direct_held->receiver_type)
                return direct_held;
            const char *holder = ts_import_symbol_qn(ctx, import_module, exported);
            /* `logger.ts` exporting `export const logger = createLogger()`: an untyped
             * Variable reads as the module itself (above), and the value is not the
             * module, so `logger.info()` is not the module's own `info()` (index v71). */
            if (holder == import_module &&
                ts_import_names_variable(ctx, import_module,
                                         ts_import_is_default(ctx, object_name) ? "default"
                                                                                : exported))
                return NULL;
            const CBMRegisteredFunc *held =
                holder ? ts_lookup_symbol_for_call(ctx, holder, method_name, args) : NULL;
            if (held && !held->receiver_type)
                return held;
            /* `import { Lk }` then `Lk.load()`: the imported CLASS's own (static) method
             * `module.Lk.load`, as the same call resolves in the class's file (the
             * local-namespace step below). Only when the import names a registered
             * type, so a module's function is still looked up in the module. Refusing
             * it lost the call's return type (`const a = await Lk.load(); a.get()`)
             * and left the call to a name match (measured 2026-11-01: backend
             * `TrackRatingBeforeLookup.load()`, `AdjustedBeforeLookup.load()`). */
            if (held && ts_type_has_static_members(ctx, holder))
                return held;
            /* `import { logger }` of `export const logger = createLogger()`: the name
             * binds a VALUE whose type nothing here knows, never the module, so
             * `logger.info()` is not the module's own `info()` (a wrong link). */
            if (ts_import_names_variable(
                    ctx, import_module, ts_import_is_default(ctx, object_name) ? "default" : exported))
                return NULL;
        }
        return ts_lookup_symbol_for_call(ctx, import_module, method_name, args);
    }
    /* TypeScript namespaces are module-like lexical scopes. Inside `namespace
     * App`, `Utils.fn()` addresses App.Utils.fn, not a typed instance named
     * Utils. Require an exact registered function so ordinary unknown objects
     * still fall through to receiver-type dispatch. */
    if (ctx && ctx->module_qn && object_name) {
        const char *local_module =
            cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, object_name);
        /* An interface's member is no namespace function: `Money.format()` beside
         * `interface Money` is the same-named VALUE's (a companion object). */
        if (local_module && cbm_registry_lookup_type(ctx->registry, local_module) &&
            !ts_type_has_static_members(ctx, local_module))
            return NULL;
        return local_module ? ts_lookup_symbol_for_call(ctx, local_module, method_name, args)
                            : NULL;
    }
    return NULL;
}

/* Preserve the generic receiver substitution historically performed by
 * lookup_member_type().  Only substitute when the selected method belongs to
 * that template owner; inherited methods may declare unrelated type params. */
static const CBMType *ts_method_signature_for_receiver(TSLSPContext *ctx, const CBMType *recv,
                                                       const CBMRegisteredFunc *method) {
    if (!method || !method->signature)
        return NULL;
    const CBMType *base = simplify_type(ctx, recv);
    base = base ? unwrap_passthrough_template(base) : NULL;
    if (!base || base->kind != CBM_TYPE_TEMPLATE || !base->data.template_type.template_args) {
        return method->signature;
    }

    const CBMRegisteredType *registered =
        cbm_registry_lookup_type(ctx->registry, base->data.template_type.template_name);
    if (!registered || !registered->qualified_name || !registered->type_param_names ||
        !method->receiver_type || strcmp(registered->qualified_name, method->receiver_type) != 0) {
        return method->signature;
    }
    const CBMType *substituted =
        cbm_type_substitute(ctx->arena, method->signature, registered->type_param_names,
                            base->data.template_type.template_args);
    return substituted ? substituted : method->signature;
}

/* Wrappers that leave a callee the same value. `<T>x`: the first child is `<T>`, the last
 * the operand. */
static bool ts_is_callee_wrapper(TSNode n) {
    return !ts_node_is_null(n) &&
           (node_kind_is(n, "parenthesized_expression") || node_kind_is(n, "as_expression") ||
            node_kind_is(n, "satisfies_expression") || node_kind_is(n, "non_null_expression") ||
            node_kind_is(n, "type_assertion"));
}

static TSNode ts_callee_wrapper_operand(TSNode n) {
    uint32_t count = ts_node_named_child_count(n);
    if (count == 0)
        return (TSNode){0};
    return ts_node_named_child(n, node_kind_is(n, "type_assertion") ? count - 1 : 0);
}

/* The callee of a call_expression, with one known tree-sitter-typescript misparse undone.
 *
 * A call carrying an explicit type argument, under a prefix operator, is parsed with the
 * operator INSIDE the call: `await f<T>(x)` becomes
 * `call_expression { function: await_expression { f }, type_arguments, arguments }`, as if it
 * read `(await f)<T>(x)`, and `!f<T>(x)` / `void` / `typeof` / `-` likewise produce a
 * unary_expression callee. Without the type argument the same calls parse correctly, with
 * the call inside the operator. Measured 2026-10-16: every such call reached resolve_call_at
 * with callee kind `await_expression` or `unary_expression`, fell through to the
 * unhandled-callee tail, and emitted no edge -- while the unawaited and untyped forms of the
 * same calls resolved. On a NestJS backend this is every `await this.svc.get<T>(...)`.
 *
 * The unwrap is unconditional because the shape is never legitimate: a prefix operator cannot
 * be the callee of a call without parentheses, which would produce a parenthesized_expression
 * instead. `*wrapper` returns the operator node (null when nothing was unwrapped) so the type
 * evaluator can apply the operator to the call's result. Every reader of a call's `function`
 * field goes through here, so edge resolution, return typing and callback typing see the same
 * callee. extract_calls.c undoes the same misparse for the textual call it joins against. */
static TSNode ts_call_callee(TSNode call_node, TSNode *wrapper) {
    if (wrapper)
        *wrapper = (TSNode){0};
    TSNode fn = ts_node_child_by_field_name(call_node, "function", TS_LSP_FIELD_LEN("function"));
    if (!ts_node_is_null(fn) &&
        (node_kind_is(fn, "await_expression") || node_kind_is(fn, "unary_expression"))) {
        TSNode inner = ts_node_named_child(fn, 0);
        if (!ts_node_is_null(inner)) {
            if (cbm_log_get_level() <= CBM_LOG_DEBUG) {
                TSNode targs = ts_node_child_by_field_name(call_node, "type_arguments",
                                                           TS_LSP_FIELD_LEN("type_arguments"));
                cbm_log_debug("ts.resolve.prefix_callee_unwrap", "wrapper", ts_node_type(fn),
                              "inner_kind", ts_node_type(inner), "call_type_args",
                              ts_node_is_null(targs) ? "no" : "yes");
            }
            if (wrapper)
                *wrapper = fn;
            fn = inner;
        }
    }
    /* `(ports.listFiles as (p: string) => Promise<string[]>)(prefix)`: a cast (or a `!`)
     * of a member, in parentheses, calls that member, and `(f as Fn)()`, `(<Fn>f)()` and
     * `(f!)()` call `f`. Plain `(f)()` keeps its callee. This names what is CALLED; what
     * the call returns can still be the cast's (ts_call_stated_cast). */
    TSNode in = fn;
    bool cast = false;
    while (ts_is_callee_wrapper(in)) {
        cast = cast || !node_kind_is(in, "parenthesized_expression");
        in = ts_callee_wrapper_operand(in);
    }
    if (!ts_node_is_null(in) && node_kind_is(fn, "parenthesized_expression") &&
        (node_kind_is(in, "member_expression") || (cast && node_kind_is(in, "identifier"))))
        fn = in;
    /* `ports.listFiles!(p)` / `f!(x)`: the asserted member or name. */
    else if (!ts_node_is_null(in) && node_kind_is(fn, "non_null_expression") &&
             (node_kind_is(in, "member_expression") || node_kind_is(in, "identifier")))
        fn = in;
    return fn;
}

/* Promise<T> -> T; anything else unchanged. The `await` operator's typing rule. */
static const CBMType *ts_unwrap_awaited(const CBMType *t) {
    if (t && t->kind == CBM_TYPE_TEMPLATE && t->data.template_type.template_name &&
        strcmp(t->data.template_type.template_name, "Promise") == 0 &&
        t->data.template_type.arg_count >= 1 && t->data.template_type.template_args) {
        return t->data.template_type.template_args[0];
    }
    return t;
}

/* The type of `<op> operand` given the operand's type, for the prefix operators
 * ts_call_callee unwraps. An operator not listed returns the operand type unchanged. */
static const CBMType *ts_apply_prefix_operator(TSLSPContext *ctx, TSNode op_node,
                                               const CBMType *operand) {
    if (node_kind_is(op_node, "await_expression"))
        return ts_unwrap_awaited(operand);
    TSNode op = ts_node_child_by_field_name(op_node, "operator", TS_LSP_FIELD_LEN("operator"));
    char *ot = ts_node_is_null(op) ? NULL : node_text(ctx, op);
    if (!ot)
        return operand;
    if (strcmp(ot, "!") == 0 || strcmp(ot, "delete") == 0)
        return cbm_type_builtin(ctx->arena, "boolean");
    if (strcmp(ot, "typeof") == 0)
        return cbm_type_builtin(ctx->arena, "string");
    if (strcmp(ot, "void") == 0)
        return cbm_type_builtin(ctx->arena, "undefined");
    if (strcmp(ot, "-") == 0 || strcmp(ot, "+") == 0 || strcmp(ot, "~") == 0)
        return cbm_type_builtin(ctx->arena, "number");
    return operand;
}

static const CBMType *infer_return_with_locals(TSLSPContext *ctx, TSNode decl, TSNode body);

static bool ts_node_text_is(const TSLSPContext *ctx, TSNode node, const char *text) {
    if (ts_node_is_null(node) || !text)
        return false;
    uint32_t s = ts_node_start_byte(node);
    uint32_t e = ts_node_end_byte(node);
    size_t n = strlen(text);
    return e - s == n && e <= (uint32_t)ctx->source_len && memcmp(ctx->source + s, text, n) == 0;
}

/* Whether binding pattern `pat` (an identifier, or a destructuring pattern at any
 * nesting: `{ name }`, `{ k: name }`, `[name]`, `...name`) binds `name`. An identifier
 * inside a default value also counts, which only ever makes the lookup step back. */
static bool ts_pattern_binds(const TSLSPContext *ctx, TSNode pat, const char *name, int depth) {
    if (ts_node_is_null(pat) || depth > 8)
        return false;
    if (node_kind_is(pat, "identifier") || node_kind_is(pat, "shorthand_property_identifier_pattern"))
        return ts_node_text_is(ctx, pat, name);
    if (!node_kind_is(pat, "object_pattern") && !node_kind_is(pat, "array_pattern") &&
        !node_kind_is(pat, "pair_pattern") && !node_kind_is(pat, "rest_pattern") &&
        !node_kind_is(pat, "assignment_pattern") &&
        !node_kind_is(pat, "object_assignment_pattern"))
        return false;
    uint32_t n = ts_node_named_child_count(pat);
    for (uint32_t i = 0; i < n; i++) {
        if (ts_pattern_binds(ctx, ts_node_named_child(pat, i), name, depth + 1))
            return true;
    }
    return false;
}

/* What `block` declares under `name` among its own statements (one under `export`
 * counts): 1 = a helper, `function name()` or `const name = () => ...` (or a function
 * expression), with *fn set to the function; -1 = any other binding of the name
 * (a class, a generator, a value, a destructured variable), which shadows outer
 * helpers; 0 = nothing. */
static int ts_block_declares_helper(const TSLSPContext *ctx, TSNode block, const char *name,
                                    TSNode *fn) {
    int found = 0;
    TSTreeCursor cur = ts_tree_cursor_new(block);
    if (ts_tree_cursor_goto_first_child(&cur)) {
        do {
            TSNode st = ts_tree_cursor_current_node(&cur);
            if (node_kind_is(st, "export_statement")) {
                st = ts_node_child_by_field_name(st, "declaration",
                                                 TS_LSP_FIELD_LEN("declaration"));
                if (ts_node_is_null(st))
                    continue;
            }
            if (node_kind_is(st, "function_declaration") ||
                node_kind_is(st, "generator_function_declaration") ||
                node_kind_is(st, "class_declaration")) {
                TSNode nm = ts_node_child_by_field_name(st, "name", TS_LSP_FIELD_LEN("name"));
                if (ts_node_text_is(ctx, nm, name)) {
                    found = node_kind_is(st, "function_declaration") ? 1 : -1;
                    *fn = st;
                }
            } else if (node_kind_is(st, "lexical_declaration") ||
                       node_kind_is(st, "variable_declaration")) {
                uint32_t dn = ts_node_named_child_count(st);
                for (uint32_t j = 0; j < dn && !found; j++) {
                    TSNode d = ts_node_named_child(st, j);
                    TSNode nm = ts_node_child_by_field_name(d, "name", TS_LSP_FIELD_LEN("name"));
                    if (!node_kind_is(d, "variable_declarator") ||
                        !ts_pattern_binds(ctx, nm, name, 0))
                        continue;
                    TSNode v = ts_node_child_by_field_name(d, "value", TS_LSP_FIELD_LEN("value"));
                    found = node_kind_is(nm, "identifier") &&
                                    (node_kind_is(v, "arrow_function") ||
                                     node_kind_is(v, "function_expression"))
                                ? 1
                                : -1;
                    *fn = v;
                }
            }
        } while (!found && ts_tree_cursor_goto_next_sibling(&cur));
    }
    ts_tree_cursor_delete(&cur);
    return found;
}

/* Whether ancestor `up` binds `name` for the code inside it, which shadows helpers
 * declared further out: a parameter of a function (plain, destructured or rest, and
 * `x => ...`), a `for (const name of ...)` / `for ... in` variable, or a catch
 * parameter. */
static bool ts_ancestor_binds(const TSLSPContext *ctx, TSNode up, const char *name) {
    if (node_kind_is(up, "for_in_statement")) {
        TSNode left = ts_node_child_by_field_name(up, "left", TS_LSP_FIELD_LEN("left"));
        if (node_kind_is(left, "lexical_declaration") || node_kind_is(left, "variable_declaration"))
            left = ts_node_child_by_field_name(ts_node_named_child(left, 0), "name",
                                               TS_LSP_FIELD_LEN("name"));
        return ts_pattern_binds(ctx, left, name, 0);
    }
    if (node_kind_is(up, "catch_clause"))
        return ts_pattern_binds(
            ctx, ts_node_child_by_field_name(up, "parameter", TS_LSP_FIELD_LEN("parameter")), name,
            0);
    if (!node_kind_is(up, "arrow_function") && !node_kind_is(up, "function_expression") &&
        !node_kind_is(up, "function_declaration") && !node_kind_is(up, "method_definition") &&
        !node_kind_is(up, "generator_function") &&
        !node_kind_is(up, "generator_function_declaration"))
        return false;
    if (ts_pattern_binds(
            ctx, ts_node_child_by_field_name(up, "parameter", TS_LSP_FIELD_LEN("parameter")), name,
            0))
        return true; /* `x => ...` */
    TSNode params = ts_node_child_by_field_name(up, "parameters", TS_LSP_FIELD_LEN("parameters"));
    uint32_t pn = ts_node_is_null(params) ? 0 : ts_node_named_child_count(params);
    for (uint32_t i = 0; i < pn; i++) {
        TSNode p = ts_node_named_child(params, i);
        TSNode pat = ts_node_child_by_field_name(p, "pattern", TS_LSP_FIELD_LEN("pattern"));
        if (ts_pattern_binds(ctx, ts_node_is_null(pat) ? p : pat, name, 0))
            return true;
    }
    return false;
}

/* Binds every name `pat` declares to unknown in the current scope. */
static void ts_bind_pattern_unknown(TSLSPContext *ctx, TSNode pat, int depth) {
    if (ts_node_is_null(pat) || depth > 8)
        return;
    if (node_kind_is(pat, "identifier") ||
        node_kind_is(pat, "shorthand_property_identifier_pattern")) {
        char *nm = node_text(ctx, pat);
        if (nm)
            cbm_scope_bind(ctx->current_scope, nm, cbm_type_unknown());
        return;
    }
    if (!node_kind_is(pat, "object_pattern") && !node_kind_is(pat, "array_pattern") &&
        !node_kind_is(pat, "pair_pattern") && !node_kind_is(pat, "rest_pattern") &&
        !node_kind_is(pat, "assignment_pattern") &&
        !node_kind_is(pat, "object_assignment_pattern"))
        return;
    uint32_t n = ts_node_named_child_count(pat);
    for (uint32_t i = 0; i < n; i++)
        ts_bind_pattern_unknown(ctx, ts_node_named_child(pat, i), depth + 1);
}

/* Binds to unknown, in the current scope, every variable `st` declares when it is a
 * declaration statement. */
static void ts_bind_declared_unknown(TSLSPContext *ctx, TSNode st) {
    if (!node_kind_is(st, "lexical_declaration") && !node_kind_is(st, "variable_declaration"))
        return;
    uint32_t dn = ts_node_named_child_count(st);
    for (uint32_t j = 0; j < dn; j++) {
        TSNode d = ts_node_named_child(st, j);
        if (node_kind_is(d, "variable_declarator"))
            ts_bind_pattern_unknown(
                ctx, ts_node_child_by_field_name(d, "name", TS_LSP_FIELD_LEN("name")), 0);
    }
}

/* Before a helper's return is inferred over the file's scope: every variable the
 * blocks around it declare (up to the file), every parameter of the functions around
 * it, and every variable declared anywhere in its own body (not in nested functions)
 * is bound to unknown. Otherwise a file-level `repo` would answer for a `repo` that
 * an enclosing describe() or a nested block of the helper declares. */
static void ts_shadow_helper_names(TSLSPContext *ctx, TSNode fn, TSNode body) {
    for (TSNode up = ts_node_parent(fn); !ts_node_is_null(up) && !node_kind_is(up, "program");
         up = ts_node_parent(up)) {
        if (node_kind_is(up, "statement_block")) {
            uint32_t n = ts_node_named_child_count(up);
            for (uint32_t i = 0; i < n; i++)
                ts_bind_declared_unknown(ctx, ts_node_named_child(up, i));
        } else if (node_kind_is(up, "arrow_function") || node_kind_is(up, "function_expression") ||
                   node_kind_is(up, "function_declaration") ||
                   node_kind_is(up, "method_definition")) {
            ts_bind_pattern_unknown(
                ctx, ts_node_child_by_field_name(up, "parameter", TS_LSP_FIELD_LEN("parameter")),
                0);
            TSNode params =
                ts_node_child_by_field_name(up, "parameters", TS_LSP_FIELD_LEN("parameters"));
            uint32_t pn = ts_node_is_null(params) ? 0 : ts_node_named_child_count(params);
            for (uint32_t i = 0; i < pn; i++) {
                TSNode p = ts_node_named_child(params, i);
                TSNode pat = ts_node_child_by_field_name(p, "pattern", TS_LSP_FIELD_LEN("pattern"));
                ts_bind_pattern_unknown(ctx, ts_node_is_null(pat) ? p : pat, 0);
            }
        }
    }
    enum { HELPER_STACK_INLINE = 256 };
    TSNode inline_stack[HELPER_STACK_INLINE];
    TSNode *stack = inline_stack;
    int cap = HELPER_STACK_INLINE;
    int top = 0;
    stack[top++] = body;
    while (top > 0) {
        TSNode n = stack[--top];
        if (!ts_node_is_named(n))
            continue;
        if (!ts_node_eq(n, body) &&
            (node_kind_is(n, "arrow_function") || node_kind_is(n, "function_expression") ||
             node_kind_is(n, "function_declaration") || node_kind_is(n, "class_declaration")))
            continue;
        ts_bind_declared_unknown(ctx, n);
        if (!ts_walk_push_children(&stack, &cap, &top, n, inline_stack, "ts_lsp_helper_shadow"))
            break;
    }
    cbm_walk_stack_release(stack, inline_stack);
}

/* Helpers whose return is being inferred on this thread: a helper that reaches
 * itself (directly or through another) stops instead of recursing. */
enum { TS_HELPER_DEPTH_MAX = 8 };
static _Thread_local const void *g_ts_helper_stack[TS_HELPER_DEPTH_MAX];
static _Thread_local int g_ts_helper_depth;

/* A call `name(...)` at `site` to a helper the file declares without a return type,
 * `function make()` or `const make = () => ...`, in a block the call sits in: a
 * describe() callback, a function, or the file itself (a top-level arrow). Returns
 * the helper's signature with the return inferred from its own body, or NULL when
 * the nearest declaration of `name` is not such a helper, so the caller keeps its
 * existing lookup. A test helper is usually declared inside describe() and returns
 * the service, or an object holding it (`return { service, prisma }`). The lookup is
 * lexical and the result is memoized by the declaring node, never by the name:
 * sibling describe()s often declare a same-named helper (`buildDto`) returning
 * different classes, and the extractor names every one of them `module.buildDto`.
 * Left alone: a top-level `function`, whose registered signature
 * infer_implicit_returns already completed; a helper with a stated return type,
 * which the existing lookups already read; JavaScript, whose edges must not move.
 * Binds types only and emits nothing. */
static const CBMType *ts_local_helper_signature(TSLSPContext *ctx, TSNode site,
                                                const char *name) {
    if (ctx->js_mode || !ctx->module_qn || !name)
        return NULL;
    /* Every helper of the file is a registered `module.name` (the extractor names
     * one at any depth), so a name the module does not register needs no walk: this
     * keeps the lookup off `expect()` and every imported function. */
    if (!cbm_registry_lookup_func(ctx->registry,
                                  cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, name)))
        return NULL;
    TSNode fn = {0};
    for (TSNode up = ts_node_parent(site); !ts_node_is_null(up); up = ts_node_parent(up)) {
        if (node_kind_is(up, "statement_block") || node_kind_is(up, "program")) {
            int r = ts_block_declares_helper(ctx, up, name, &fn);
            if (r < 0 || (r > 0 && node_kind_is(up, "program") &&
                          node_kind_is(fn, "function_declaration")))
                return NULL;
            if (r > 0)
                break;
        } else if (ts_ancestor_binds(ctx, up, name)) {
            return NULL;
        }
    }
    if (ts_node_is_null(fn))
        return NULL;
    TSNode body = ts_node_child_by_field_name(fn, "body", TS_LSP_FIELD_LEN("body"));
    if (ts_node_is_null(body) ||
        !ts_node_is_null(
            ts_node_child_by_field_name(fn, "return_type", TS_LSP_FIELD_LEN("return_type"))))
        return NULL;
    /* An odd address is never a node id, so the key cannot meet an expression's entry. */
    const void *key = (const char *)fn.id + 1;
    const CBMType *ret = ts_memo_get(ctx->eval_memo, key);
    if (!ret) {
        for (int i = 0; i < g_ts_helper_depth; i++) {
            if (g_ts_helper_stack[i] == fn.id)
                return NULL;
        }
        if (g_ts_helper_depth >= TS_HELPER_DEPTH_MAX)
            return NULL;
        g_ts_helper_stack[g_ts_helper_depth++] = fn.id;
        /* Evaluated in a throwaway memo: the body's locals are bound here without
         * the statements between them, and that partial view must not answer the
         * real walk of the helper's body later. And over the FILE's scope, not the
         * call site's: the answer is memoized for every call, so it may read only the
         * helper's own parameters and locals and the file's top level. A name the
         * helper takes from an enclosing block stays unknown, never the caller's. */
        TsEvalMemo *saved = ctx->eval_memo;
        CBMScope *saved_scope = ctx->current_scope;
        while (ctx->current_scope && ctx->current_scope->parent)
            ctx->current_scope = ctx->current_scope->parent;
        ctx->current_scope = cbm_scope_push(ctx->arena, ctx->current_scope);
        ts_shadow_helper_names(ctx, fn, body);
        ctx->eval_memo = NULL;
        unsigned long degraded_before = g_ts_eval_degraded;
        ret = infer_return_with_locals(ctx, fn, body);
        ctx->eval_memo = saved;
        ctx->current_scope = saved_scope;
        g_ts_helper_depth--;
        if (ret && g_ts_eval_degraded == degraded_before)
            ts_memo_put(ctx, key, ret);
    }
    const CBMType *rets[2] = {ret ? ret : cbm_type_unknown(), NULL};
    return cbm_type_func(ctx->arena, NULL, NULL, rets);
}

/* Return the function signature selected at this call site.  This is the
 * single boundary shared by chained return typing and contextual callback
 * typing; both must observe the same overload as edge resolution. */
static const CBMType *ts_signature_for_call(TSLSPContext *ctx, TSNode function, TSNode args) {
    if (!ctx || ts_node_is_null(function))
        return NULL;

    if (node_kind_is(function, "member_expression")) {
        TSNode object = ts_node_child_by_field_name(function, "object", TS_LSP_FIELD_LEN("object"));
        TSNode property =
            ts_node_child_by_field_name(function, "property", TS_LSP_FIELD_LEN("property"));
        if (ts_node_is_null(object) || ts_node_is_null(property))
            return NULL;

        char *method_name = node_text(ctx, property);
        if (!method_name)
            return NULL;

        if (node_kind_is(object, "identifier")) {
            char *object_name = node_text(ctx, object);
            /* An imported typed value (`CHECKS.find()`) is an object, not a module. */
            if (!ts_scope_has_binding(ctx->current_scope, object_name) &&
                !ts_import_value_type(ctx, object_name)) {
                bool is_import = false;
                const CBMRegisteredFunc *namespace_func =
                    ts_lookup_namespace_call(ctx, object_name, method_name, args, &is_import);
                if (namespace_func || is_import)
                    return namespace_func ? namespace_func->signature : NULL;
            }
        }

        const CBMType *recv = ts_eval_expr_type(ctx, object);
        const CBMRegisteredFunc *method = ts_lookup_method_for_call(ctx, recv, method_name, args);
        const CBMType *signature = ts_method_signature_for_receiver(ctx, recv, method);
        /* Callable fields still use ordinary member typing. Reuse the receiver
         * already evaluated above so deep fluent chains remain linear. */
        return signature ? signature : lookup_member_type(ctx, recv, method_name);
    }

    if (node_kind_is(function, "identifier")) {
        char *name = node_text(ctx, function);
        const CBMType *helper = ts_local_helper_signature(ctx, function, name);
        if (helper)
            return helper;
        if (name && ts_scope_has_binding(ctx->current_scope, name))
            return type_of_identifier(ctx, name);
        if (name) {
            const CBMRegisteredFunc *registered = NULL;
            if (ctx->module_qn)
                registered = ts_lookup_symbol_for_call(ctx, ctx->module_qn, name, args);
            if (!registered) {
                const char *module_qn = ts_import_module_for_local(ctx, name, NULL);
                if (module_qn)
                    registered = ts_lookup_symbol_for_call(ctx, module_qn,
                                                           ts_import_export_name(ctx, name), args);
            }
            if (registered && registered->signature) /* a value has none */
                return registered->signature;
        }
    }

    return ts_eval_expr_type(ctx, function);
}

// Pull the underlying return type out of a FUNC signature, collapsing single-element
// return arrays to that element.
static const CBMType *return_type_of(CBMArena *arena, const CBMType *sig) {
    if (!sig || sig->kind != CBM_TYPE_FUNC)
        return cbm_type_unknown();
    if (!sig->data.func.return_types || !sig->data.func.return_types[0])
        return cbm_type_unknown();
    if (!sig->data.func.return_types[1])
        return sig->data.func.return_types[0];
    int count = 0;
    while (sig->data.func.return_types[count])
        count++;
    // Multi-return → build a tuple. Needs a real arena: passing NULL here
    // crashed in cbm_arena_alloc when the cross-resolve path evaluated a
    // multi-return signature (only reachable once the per-file LSP O(n²) was
    // fixed and the resolve phase actually ran).
    return cbm_type_tuple(arena, sig->data.func.return_types, count);
}

/* A dependency-injection container lookup: `moduleRef.get(Svc)`, `app.resolve(Svc)`,
 * `TestBed.inject(Svc)` return an instance of the class passed in. The container's own
 * type usually comes from a package the index does not read, so the call has no
 * signature at all. Returns NAMED(class) only when all of these hold, else NULL:
 *   - the callee is `<receiver>.get|resolve|inject`, and the receiver's type is unknown
 *     or an imported named type no file in the project declares (`module: TestingModule` from
 *     `@nestjs/testing`; measured 2026-10-18, 3 of 4 lookups left on a NestJS backend
 *     were typed this way). A project or builtin type keeps its real signature, e.g.
 *     Map.get;
 *   - the first argument is a bare identifier that is NOT a local or parameter, and
 *     names a project class (a class used as a value, never a variable holding one). */
static const CBMType *ts_di_container_get(TSLSPContext *ctx, TSNode fn, TSNode args);

/* `Object.assign(target, extra)` returns target itself, so its result has target's
 * type (`Object.assign(moduleRef.get(Svc), { waiter }).edit()` calls Svc.edit). Only
 * the global Object (no local or import of that name) and a target whose type is
 * known; NULL otherwise. The extra members are not added: a call on one of them
 * stays unresolved, as it was. */
static const CBMType *ts_object_assign_target(TSLSPContext *ctx, TSNode fn, TSNode args) {
    if (!node_kind_is(fn, "member_expression") || ts_node_is_null(args) ||
        ts_node_named_child_count(args) < 2)
        return NULL;
    TSNode prop = ts_node_child_by_field_name(fn, "property", TS_LSP_FIELD_LEN("property"));
    TSNode recv = ts_node_child_by_field_name(fn, "object", TS_LSP_FIELD_LEN("object"));
    if (ts_node_is_null(prop) || ts_node_is_null(recv) || !node_kind_is(recv, "identifier"))
        return NULL;
    char *pname = node_text(ctx, prop);
    char *rname = node_text(ctx, recv);
    if (!pname || !rname || strcmp(pname, "assign") != 0 || strcmp(rname, "Object") != 0 ||
        ts_scope_has_binding(ctx->current_scope, rname))
        return NULL;
    for (int i = 0; i < ctx->import_count; i++) {
        if (ctx->import_local_names && ctx->import_local_names[i] &&
            strcmp(ctx->import_local_names[i], rname) == 0)
            return NULL;
    }
    TSNode target = ts_node_named_child(args, 0);
    if (ts_node_is_null(target) || node_kind_is(target, "object"))
        return NULL;
    const CBMType *t = ts_eval_expr_type(ctx, target);
    return t && !cbm_type_is_unknown(t) ? t : NULL;
}

static const CBMType *ts_di_container_get(TSLSPContext *ctx, TSNode fn, TSNode args) {
    if (!node_kind_is(fn, "member_expression") || ts_node_is_null(args))
        return NULL;
    TSNode prop = ts_node_child_by_field_name(fn, "property", TS_LSP_FIELD_LEN("property"));
    TSNode recv = ts_node_child_by_field_name(fn, "object", TS_LSP_FIELD_LEN("object"));
    char *pname = ts_node_is_null(prop) ? NULL : node_text(ctx, prop);
    if (!pname || ts_node_is_null(recv) ||
        (strcmp(pname, "get") != 0 && strcmp(pname, "resolve") != 0 &&
         strcmp(pname, "inject") != 0))
        return NULL;
    if (ts_node_named_child_count(args) < 1)
        return NULL;
    TSNode arg = ts_node_named_child(args, 0);
    if (!node_kind_is(arg, "identifier"))
        return NULL;
    char *cname = node_text(ctx, arg);
    if (!cname || ts_scope_has_binding(ctx->current_scope, cname))
        return NULL;
    /* An imported annotated const (`get(DEFAULT_USER)`) is a value, not a class. */
    if (ts_import_value_type(ctx, cname))
        return NULL;
    /* A typed receiver qualifies only when its type is unregistered AND named by an
     * import binding: a `new Map()` in a test is typed as a phantom same-module
     * `Map`, which is just as unregistered, so the import is the evidence. */
    const CBMType *rt = ts_eval_expr_type(ctx, recv);
    if (!cbm_type_is_unknown(rt)) {
        const char *rqn = (rt && rt->kind == CBM_TYPE_NAMED) ? rt->data.named.qualified_name : NULL;
        const char *rshort = rqn ? strrchr(rqn, '.') : NULL;
        bool imported = false;
        if (rshort) {
            (void)ts_import_module_for_local(ctx, rshort + 1, &imported);
            if (!imported)
                imported = ts_source_imports_name(ctx, fn, rshort + 1);
        }
        if (!imported || cbm_registry_lookup_type(ctx->registry, rqn))
            return NULL;
    }
    const CBMType *ct = type_of_identifier(ctx, cname);
    if (!ct || ct->kind != CBM_TYPE_NAMED || !ct->data.named.qualified_name)
        return NULL;
    /* A stdlib type is registered under its bare name; a project class never is. */
    if (strcmp(ct->data.named.qualified_name, cname) == 0 ||
        !cbm_registry_lookup_type(ctx->registry, ct->data.named.qualified_name))
        return NULL;
    return ct;
}

/* `import('./x')` (the awaited call): the module it loads, as a module-typed
 * value, when the cross-file pass resolved the specifier. The extractor
 * records each literal specifier under the synthetic local `import(<spec>)`
 * (extract_imports.c process_es_dynamic_import), so a name reused for many
 * specifiers (`const m = await import(spec)` in function after function)
 * still gets the right module at each declaration. NULL otherwise. */
static const CBMType *ts_dynamic_import_type(TSLSPContext *ctx, TSNode call) {
    if (!ctx || !ctx->cross_file_mode || ts_node_is_null(call) ||
        !node_kind_is(call, "call_expression"))
        return NULL;
    TSNode fn = ts_node_child_by_field_name(call, "function", TS_LSP_FIELD_LEN("function"));
    TSNode args = ts_node_child_by_field_name(call, "arguments", TS_LSP_FIELD_LEN("arguments"));
    if (ts_node_is_null(fn) || ts_node_is_null(args))
        return NULL;
    /* The type form the parser reads through a patched copy of the source is an
     * identifier there and still spells `import` here (cbm.c cbm_ts_type_import_patch). */
    if (!node_kind_is(fn, "import")) {
        char *word = node_kind_is(fn, "identifier") ? node_text(ctx, fn) : NULL;
        if (!word || strcmp(word, "import") != 0)
            return NULL;
    }
    TSNode spec = ts_node_named_child(args, 0);
    if (ts_node_is_null(spec) || !node_kind_is(spec, "string"))
        return NULL;
    char *raw = node_text(ctx, spec);
    size_t n = raw ? strlen(raw) : 0;
    if (n < 3)
        return NULL;
    const char *key = cbm_arena_sprintf(ctx->arena, "import(%.*s)", (int)(n - 2), raw + 1);
    for (int i = 0; key && i < ctx->import_count; i++) {
        const char *local = ctx->import_local_names ? ctx->import_local_names[i] : NULL;
        const char *mqn = ctx->import_module_qns ? ctx->import_module_qns[i] : NULL;
        if (local && mqn && mqn[0] != '.' && strcmp(local, key) == 0)
            return cbm_type_module(ctx->arena, mqn);
    }
    return NULL;
}

/* `await importOriginal<typeof import('./x')>()`, `vi.importActual<...>('./x')`,
 * `jest.requireActual<...>('./x')`: the real module a partial mock wraps, named by the
 * type argument. The module itself, not a promise: awaited or not, the calls on it are
 * the module's. Only these names, since any other generic returns what it likes. */
static const CBMType *ts_actual_module_type(TSLSPContext *ctx, TSNode call) {
    TSNode targs = ts_node_child_by_field_name(call, "type_arguments",
                                               TS_LSP_FIELD_LEN("type_arguments"));
    if (ts_node_is_null(targs) || ts_node_named_child_count(targs) != 1)
        return NULL;
    TSNode query = ts_node_named_child(targs, 0);
    if (!node_kind_is(query, "type_query") || ts_node_named_child_count(query) != 1)
        return NULL;
    TSNode fn = ts_call_callee(call, NULL);
    if (node_kind_is(fn, "member_expression"))
        fn = ts_node_child_by_field_name(fn, "property", TS_LSP_FIELD_LEN("property"));
    char *name = ts_node_is_null(fn) ? NULL : node_text(ctx, fn);
    if (!name || (strcmp(name, "importOriginal") != 0 && strcmp(name, "original") != 0 &&
                  strcmp(name, "importActual") != 0 && strcmp(name, "requireActual") != 0))
        return NULL;
    return ts_dynamic_import_type(ctx, ts_node_named_child(query, 0));
}

/* The type `obj[index]` reads, from what the declaration states. A string-literal key
 * reads that member (`deps["store"]` is `deps.store`); any other key reads the value
 * type of a `Record<K, V>` (V) or the element type of an array (`T[]`, `Array<T>`,
 * `ReadonlyArray<T>`: T). `Readonly<...>` and the other member-keeping wrappers are
 * seen through. Anything else stays unknown. */
static const CBMType *ts_subscript_type(TSLSPContext *ctx, const CBMType *recv, TSNode index) {
    if (!recv || cbm_type_is_unknown(recv))
        return cbm_type_unknown();
    if (node_kind_is(index, "string")) {
        char *raw = node_text(ctx, index);
        size_t n = raw ? strlen(raw) : 0;
        if (n < 3)
            return cbm_type_unknown();
        char *key = cbm_arena_strndup(ctx->arena, raw + 1, n - 2);
        return key ? lookup_member_type(ctx, recv, key) : cbm_type_unknown();
    }
    const CBMType *base = simplify_type(ctx, recv);
    base = base ? unwrap_passthrough_template(base) : NULL;
    if (!base || base->kind != CBM_TYPE_TEMPLATE || !base->data.template_type.template_name ||
        !base->data.template_type.template_args)
        return cbm_type_unknown();
    const CBMType *record_value = ts_record_value_type(base);
    if (record_value)
        return record_value;
    const char *tn = base->data.template_type.template_name;
    if ((strcmp(tn, "Array") == 0 || strcmp(tn, "ReadonlyArray") == 0) &&
        base->data.template_type.arg_count == 1 && base->data.template_type.template_args[0])
        return base->data.template_type.template_args[0];
    return cbm_type_unknown();
}

/* Testing Library's `renderHook(() => useThing(...))` (or `RTL.renderHook`): an object
 * whose `result.current` holds what the callback returns, so `result.current.retry()`
 * calls into useThing's return type. The library's types come from a package the index
 * does not read, so the call had no signature. Only when the callee (or its namespace)
 * is bound by an import of this file and not shadowed by a local, and the first
 * argument is an arrow whose body is an expression of known type. NULL otherwise. */
static const CBMType *ts_render_hook_type(TSLSPContext *ctx, TSNode fn, TSNode call) {
    const char *name = NULL;
    const char *bound = NULL;
    if (node_kind_is(fn, "identifier")) {
        name = node_text(ctx, fn);
        bound = name;
    } else if (node_kind_is(fn, "member_expression")) {
        TSNode obj = ts_node_child_by_field_name(fn, "object", TS_LSP_FIELD_LEN("object"));
        TSNode prop = ts_node_child_by_field_name(fn, "property", TS_LSP_FIELD_LEN("property"));
        if (ts_node_is_null(obj) || ts_node_is_null(prop) || !node_kind_is(obj, "identifier"))
            return NULL;
        name = node_text(ctx, prop);
        bound = node_text(ctx, obj);
    }
    if (!name || !bound || strcmp(name, "renderHook") != 0)
        return NULL;
    if (ts_scope_has_binding(ctx->current_scope, bound) || !ts_source_imports_name(ctx, fn, bound))
        return NULL;
    TSNode args = ts_node_child_by_field_name(call, "arguments", TS_LSP_FIELD_LEN("arguments"));
    if (ts_node_is_null(args) || ts_node_named_child_count(args) < 1)
        return NULL;
    TSNode cb = ts_node_named_child(args, 0);
    if (!node_kind_is(cb, "arrow_function"))
        return NULL;
    TSNode body = ts_node_child_by_field_name(cb, "body", TS_LSP_FIELD_LEN("body"));
    if (ts_node_is_null(body) || node_kind_is(body, "statement_block"))
        return NULL;
    const CBMType *held = ts_eval_expr_type(ctx, body);
    if (!held || cbm_type_is_unknown(held))
        return NULL;
    const char *cur_names[2] = {"current", NULL};
    const CBMType *cur_types[2] = {held, NULL};
    const CBMType *result = cbm_type_object_lit(ctx->arena, cur_names, cur_types, NULL, NULL);
    const char *names[2] = {"result", NULL};
    const CBMType *types[2] = {result, NULL};
    return cbm_type_object_lit(ctx->arena, names, types, NULL, NULL);
}

/* React's `useRef<T>(init)` / `createRef<T>()` (or `React.useRef<T>()`): an object whose
 * `current` holds a T. React's types come from a package the index does not read, so
 * the call had no signature and `ref.current?.x()` no receiver. T is the type argument,
 * else (useRef only) the initial value's type. Only when the callee (or `React`) is
 * bound by an import of this file and not shadowed by a local; a T that is unknown,
 * null or undefined gives nothing. NULL when any of that fails. */
static const CBMType *ts_react_ref_type(TSLSPContext *ctx, TSNode fn, TSNode call) {
    const char *name = NULL;
    const char *bound = NULL;
    if (node_kind_is(fn, "identifier")) {
        name = node_text(ctx, fn);
        bound = name;
    } else if (node_kind_is(fn, "member_expression")) {
        TSNode obj = ts_node_child_by_field_name(fn, "object", TS_LSP_FIELD_LEN("object"));
        TSNode prop = ts_node_child_by_field_name(fn, "property", TS_LSP_FIELD_LEN("property"));
        if (ts_node_is_null(obj) || ts_node_is_null(prop) || !node_kind_is(obj, "identifier"))
            return NULL;
        name = node_text(ctx, prop);
        bound = node_text(ctx, obj);
    }
    if (!name || !bound || (strcmp(name, "useRef") != 0 && strcmp(name, "createRef") != 0))
        return NULL;
    if (ts_scope_has_binding(ctx->current_scope, bound) || !ts_source_imports_name(ctx, fn, bound))
        return NULL;
    const CBMType *held = NULL;
    TSNode targs =
        ts_node_child_by_field_name(call, "type_arguments", TS_LSP_FIELD_LEN("type_arguments"));
    if (!ts_node_is_null(targs) && ts_node_named_child_count(targs) == 1) {
        held = ts_parse_type_node(ctx, ts_node_named_child(targs, 0));
    } else if (strcmp(name, "useRef") == 0) {
        TSNode args =
            ts_node_child_by_field_name(call, "arguments", TS_LSP_FIELD_LEN("arguments"));
        if (!ts_node_is_null(args) && ts_node_named_child_count(args) >= 1)
            held = ts_eval_expr_type(ctx, ts_node_named_child(args, 0));
    }
    if (!held || cbm_type_is_unknown(held) ||
        (held->kind == CBM_TYPE_BUILTIN && held->data.builtin.name &&
         (strcmp(held->data.builtin.name, "null") == 0 ||
          strcmp(held->data.builtin.name, "undefined") == 0)))
        return NULL;
    const char *names[2] = {"current", NULL};
    const CBMType *types[2] = {held, NULL};
    return cbm_type_object_lit(ctx->arena, names, types, NULL, NULL);
}

/* What a call evaluates to when nothing says what it returns. Unknown to everything that
 * asks (cbm_type_is_unknown), and recognised by its address: a member call on it reports
 * lsp_ts_opaque_receiver, which plain unknown (a parameter, a budget cut) never does. */
static const CBMType ts_opaque_call_result = {.kind = CBM_TYPE_UNKNOWN};

/* True for `any` and `unknown`: an annotation that says nothing about the value. */
static bool ts_type_says_nothing(const CBMType *t) {
    return t && t->kind == CBM_TYPE_BUILTIN && t->data.builtin.name &&
           (strcmp(t->data.builtin.name, "any") == 0 ||
            strcmp(t->data.builtin.name, "unknown") == 0);
}

/* The cast that states the type of a call's callee, or a null node. `(mk as () => B)()`
 * calls `mk` and gives back a `B`, and a callback passed to it gets the cast's parameters.
 * The outermost cast that says something wins, as it does for the compiler. `satisfies`
 * and `as const` leave the type alone, and `as any` / `as unknown` say nothing, so the
 * callee's own signature stands under them. A type this file cannot read still counts:
 * the call's result is then unknown, never the wrong callee's. */
static TSNode ts_call_stated_cast(TSLSPContext *ctx, TSNode call_node) {
    TSNode in = ts_node_child_by_field_name(call_node, "function", TS_LSP_FIELD_LEN("function"));
    if (!ts_node_is_null(in) &&
        (node_kind_is(in, "await_expression") || node_kind_is(in, "unary_expression")))
        in = ts_node_named_child(in, 0);
    while (ts_is_callee_wrapper(in)) {
        bool states = node_kind_is(in, "type_assertion") ||
                      (node_kind_is(in, "as_expression") && ts_node_named_child_count(in) > 1);
        if (states && !ts_type_says_nothing(ts_eval_expr_type(ctx, in)))
            return in;
        in = ts_callee_wrapper_operand(in);
    }
    return (TSNode){0};
}

/* `{ store: get<Store>(Store), clock: new Clock() } satisfies Deps`: a member the literal
 * says nothing about takes its type from T; the rest stay the literal's own (index v71). */
static const CBMType *ts_members_from_satisfied(TSLSPContext *ctx, const CBMType *lit,
                                                TSNode type_node) {
    if (lit->kind != CBM_TYPE_OBJECT_LIT || !lit->data.object_lit.prop_names ||
        !lit->data.object_lit.prop_types || ts_node_is_null(type_node))
        return lit;
    const char *const *names = lit->data.object_lit.prop_names;
    const CBMType *const *types = lit->data.object_lit.prop_types;
    int count = 0;
    bool any_unknown = false;
    for (; names[count]; count++)
        any_unknown = any_unknown || cbm_type_is_unknown(types[count]);
    if (!any_unknown)
        return lit;
    const CBMType *declared = ts_parse_type_node(ctx, type_node);
    if (cbm_type_is_unknown(declared))
        return lit;
    const CBMType **filled =
        (const CBMType **)cbm_arena_alloc(ctx->arena, (count + 1) * sizeof(*filled));
    if (!filled)
        return lit;
    for (int i = 0; i < count; i++) {
        const CBMType *m =
            cbm_type_is_unknown(types[i]) ? lookup_member_type(ctx, declared, names[i]) : NULL;
        filled[i] = m && !cbm_type_is_unknown(m) ? m : types[i];
    }
    filled[count] = NULL;
    return cbm_type_object_lit(ctx->arena, (const char **)names, filled, NULL, NULL);
}

const CBMType *ts_eval_expr_type(TSLSPContext *ctx, TSNode node) {
    if (!ctx || ts_node_is_null(node))
        return cbm_type_unknown();
    /* Memo hit: O(1), charges no budget, ignores depth — the value came from a
     * completed, non-degraded evaluation of this exact node. */
    {
        const CBMType *memo = ts_memo_get(ctx->eval_memo, node.id);
        if (memo)
            return memo;
    }
    if (ctx->eval_depth > TS_LSP_MAX_EVAL_DEPTH) {
        g_ts_eval_degraded++;
        return cbm_type_unknown();
    }
    /* Depth alone does not bound WORK: crafted expressions (e.g. the TS test
     * suite's repeated object spreads) stay under the depth cap while fanning
     * out exponentially — one 3.6 KB baseline file measured 11 s here. Charge
     * the same per-file budget the type-text parser uses and degrade to
     * UNKNOWN on exhaustion, exactly like that path. */
    if (g_ts_type_budget >= 0) {
        /* An eval entry does ~two orders of magnitude more work than one
         * text-parse unit (allocations, lookups, recursion bookkeeping), so it
         * charges accordingly — otherwise the default per-file budget still
         * permits ~12 s of evaluation on a crafted file. Normal files run
         * hundreds-to-thousands of entries, far under any budget. */
        g_ts_type_budget -= 16;
        if (g_ts_type_budget < 0) {
            if (!g_ts_type_budget_warned) {
                g_ts_type_budget_warned = true;
                fprintf(stderr, "  [tslsp] expression-eval budget exhausted; degrading to "
                                "unknown\n");
            }
            g_ts_eval_degraded++;
            return cbm_type_unknown();
        }
    }
    ctx->eval_depth++;
    /* Snapshot for the memo-store guard: any degraded return in this subtree
     * bumps the counter and blocks the store below. */
    unsigned long degraded_before = g_ts_eval_degraded;

    const CBMType *result = cbm_type_unknown();
    const char *kind = ts_node_type(node);

    if (strcmp(kind, "identifier") == 0 || strcmp(kind, "shorthand_property_identifier") == 0) {
        char *name = node_text(ctx, node);
        if (name)
            result = type_of_identifier(ctx, name);
    } else if (strcmp(kind, "this") == 0) {
        if (ctx->enclosing_class_qn) {
            result = cbm_type_named(ctx->arena, ctx->enclosing_class_qn);
        }
    } else if (strcmp(kind, "super") == 0) {
        if (ctx->enclosing_class_qn) {
            const CBMRegisteredType *rt =
                cbm_registry_lookup_type(ctx->registry, ctx->enclosing_class_qn);
            if (rt && rt->embedded_types && rt->embedded_types[0]) {
                result = cbm_type_named(ctx->arena, rt->embedded_types[0]);
            }
        }
    } else if (strcmp(kind, "parenthesized_expression") == 0) {
        TSNode inner = ts_node_named_child(node, 0);
        result = ts_eval_expr_type(ctx, inner);
    } else if (strcmp(kind, "non_null_expression") == 0) {
        // `expr!` — strip the assertion, type unchanged.
        TSNode inner = ts_node_named_child(node, 0);
        result = ts_eval_expr_type(ctx, inner);
    } else if (strcmp(kind, "as_expression") == 0 || strcmp(kind, "satisfies_expression") == 0 ||
               strcmp(kind, "type_assertion") == 0) {
        // `expr as T` / `<T>expr` / `expr satisfies T`: type-position field gives the type.
        // The type is read as an annotation is (ts_parse_type_node), through the file's
        // imports: `(w as Waiter).wait()` with `Waiter` imported named `use.Waiter`, a type
        // nothing declares, so the call had no target (index v63).
        TSNode type_node = ts_node_child_by_field_name(node, "type", TS_LSP_FIELD_LEN("type"));
        /* `{...} satisfies T` checks the expression and leaves its type alone, so `lit.run()`
         * is the literal's own `run`, never T's or another literal of T (index v64). T is
         * only the best guess left when the expression has no type of its own. */
        if (strcmp(kind, "satisfies_expression") == 0) {
            result = ts_eval_expr_type(ctx, ts_node_named_child(node, 0));
            if (!cbm_type_is_unknown(result))
                result = ts_members_from_satisfied(
                    ctx, result,
                    ts_node_named_child(node, ts_node_named_child_count(node) - 1));
        }
        if (!cbm_type_is_unknown(result)) {
            /* the expression's own type stands */
        } else if (strcmp(kind, "type_assertion") == 0) {
            /* `<T>expr`: no `type` field; the first child is `<T>`, the last the operand. */
            TSNode args = ts_node_named_child(node, 0);
            if (node_kind_is(args, "type_arguments")) {
                result = ts_parse_type_node(ctx, ts_node_named_child(args, 0));
            }
        } else if (!ts_node_is_null(type_node)) {
            result = ts_parse_type_node(ctx, type_node);
        } else {
            // Last named child is the type for older grammars. `x as const` has no
            // type node: it keeps the expression's own type (index v61).
            uint32_t nc = ts_node_named_child_count(node);
            if (nc == 1 && strcmp(kind, "as_expression") == 0) {
                result = ts_eval_expr_type(ctx, ts_node_named_child(node, 0));
            } else if (nc >= 2) {
                result = ts_parse_type_node(ctx, ts_node_named_child(node, nc - 1));
            }
        }
        /* `(await handler(req)) as any` is still what the call gave back (index v71). */
        if (ts_type_says_nothing(result) && strcmp(kind, "as_expression") == 0 &&
            ts_eval_expr_type(ctx, ts_node_named_child(node, 0)) == &ts_opaque_call_result)
            result = &ts_opaque_call_result;
    } else if (strcmp(kind, "subscript_expression") == 0) {
        /* tree-sitter names a subscript's key `index`, not `property` */
        TSNode obj = ts_node_child_by_field_name(node, "object", TS_LSP_FIELD_LEN("object"));
        TSNode index = ts_node_child_by_field_name(node, "index", TS_LSP_FIELD_LEN("index"));
        if (!ts_node_is_null(obj) && !ts_node_is_null(index)) {
            result = ts_subscript_type(ctx, ts_eval_expr_type(ctx, obj), index);
            /* `o["go"]` reads key go of o, which `o.go = ...` replaces; `rows[0]` is
             * replaced by any write to rows, `rows[1]` is not the first element. */
            char *skey = ts_string_index_key(ctx, index);
            if (result &&
                (result->kind == CBM_TYPE_OBJECT_LIT ||
                 (result->kind == CBM_TYPE_FUNC && result->data.func.origin_qn)) &&
                (skey ? ts_held_key_replaced(ctx, node, obj, skey)
                      : ts_held_key_replaced(ctx, node, node, NULL)))
                result = ts_held_dropped(ctx, result, node, (TSNode){0}, 0);
        }
    } else if (strcmp(kind, "member_expression") == 0) {
        TSNode obj = ts_node_child_by_field_name(node, "object", TS_LSP_FIELD_LEN("object"));
        TSNode prop = ts_node_child_by_field_name(node, "property", TS_LSP_FIELD_LEN("property"));
        if (!ts_node_is_null(obj) && !ts_node_is_null(prop)) {
            const CBMType *recv = ts_eval_expr_type(ctx, obj);
            char *pname = node_text(ctx, prop);
            if (pname)
                result = lookup_member_type(ctx, recv, pname);
            /* `const f = o.go` after `o = ...`: f need not hold what the literal named,
             * nor `const h = cfg.h` any function under it. */
            if (pname && result &&
                ((result->kind == CBM_TYPE_FUNC && result->data.func.origin_qn &&
                  !result->data.func.module_member) ||
                 result->kind == CBM_TYPE_OBJECT_LIT) &&
                ts_held_key_replaced(ctx, node, obj, pname))
                result = ts_held_dropped(ctx, result, node, (TSNode){0}, 0);
        }
    } else if (strcmp(kind, "new_expression") == 0) {
        const CBMType *nt = ts_new_expression_type(ctx, node);
        if (nt)
            result = nt;
    } else if (strcmp(kind, "call_expression") == 0 && ts_actual_module_type(ctx, node)) {
        result = ts_actual_module_type(ctx, node);
    } else if (strcmp(kind, "call_expression") == 0 && ts_dynamic_import_type(ctx, node)) {
        /* A bare `import('./x')` (`const load = () => import('./x')`) is a promise of
         * the module, so `await load()` is the module (ts_unwrap_awaited). */
        result = cbm_type_template(ctx->arena, "Promise",
                                   (const CBMType *[]){ts_dynamic_import_type(ctx, node), NULL}, 1);
    } else if (strcmp(kind, "call_expression") == 0) {
        TSNode wrapper;
        TSNode fn = ts_call_callee(node, &wrapper);
        if (!ts_node_is_null(fn)) {
            TSNode call_args =
                ts_node_child_by_field_name(node, "arguments", TS_LSP_FIELD_LEN("arguments"));
            TSNode stated = ts_call_stated_cast(ctx, node);
            const CBMType *fn_type =
                ts_signature_for_call(ctx, ts_node_is_null(stated) ? fn : stated, call_args);
            if (ctx->debug) {
                fprintf(stderr, "[ts_lsp] eval call_expression: fn_kind=%s fn_type_kind=%d\n",
                        ts_node_type(fn), fn_type ? (int)fn_type->kind : -1);
            }
            if (fn_type && fn_type->kind == CBM_TYPE_FUNC) {
                result = return_type_of(ctx->arena, fn_type);

                // Polymorphic `this` return type: when the registered signature uses
                // `this` (TYPE_PARAM "this"), substitute the actual receiver type
                // from the call site (fn is a member_expression — its `object` is
                // the receiver). Powers fluent-builder patterns.
                if (result && result->kind == CBM_TYPE_TYPE_PARAM && result->data.type_param.name &&
                    strcmp(result->data.type_param.name, "this") == 0 &&
                    strcmp(ts_node_type(fn), "member_expression") == 0) {
                    TSNode obj =
                        ts_node_child_by_field_name(fn, "object", TS_LSP_FIELD_LEN("object"));
                    if (!ts_node_is_null(obj)) {
                        const CBMType *recv = ts_eval_expr_type(ctx, obj);
                        if (recv && !cbm_type_is_unknown(recv))
                            result = recv;
                    }
                }

                // Generic inference at call site: if the function has type parameters
                // referenced in return / param types, infer T from concrete arg types
                // and substitute. This is the simplest form of typescript-go's
                // inferTypeArguments — single-pass, argument-driven.
                if (result && result->kind == CBM_TYPE_TYPE_PARAM &&
                    fn_type->data.func.param_types) {
                    TSNode args = call_args;
                    if (!ts_node_is_null(args)) {
                        // Build a list of inferred type-param names + arg types.
                        const char *inf_names[8] = {0};
                        const CBMType *inf_args[8] = {0};
                        int ic = 0;
                        uint32_t pc = 0;
                        while (fn_type->data.func.param_types[pc])
                            pc++;
                        uint32_t argc = ts_node_named_child_count(args);
                        for (uint32_t i = 0; i < pc && i < argc && ic < 7; i++) {
                            const CBMType *pt = fn_type->data.func.param_types[i];
                            if (!pt || pt->kind != CBM_TYPE_TYPE_PARAM)
                                continue;
                            TSNode arg = ts_node_named_child(args, i);
                            if (ts_node_is_null(arg))
                                continue;
                            const CBMType *at = ts_eval_expr_type(ctx, arg);
                            if (cbm_type_is_unknown(at))
                                continue;
                            inf_names[ic] = pt->data.type_param.name;
                            inf_args[ic] = at;
                            ic++;
                        }
                        if (ic > 0) {
                            inf_names[ic] = NULL;
                            inf_args[ic] = NULL;
                            const CBMType *sub =
                                cbm_type_substitute(ctx->arena, result, inf_names, inf_args);
                            if (sub && !cbm_type_is_unknown(sub))
                                result = sub;
                        }
                    }
                }

                // The misparsed `await f<T>(x)` / `!f<T>(x)` (see ts_call_callee) has no
                // outer operator node to apply the operator's typing rule, so apply it here.
                if (!ts_node_is_null(wrapper))
                    result = ts_apply_prefix_operator(ctx, wrapper, result);

                if (ctx->debug) {
                    const char *res_qn = (result && result->kind == CBM_TYPE_NAMED)
                                             ? result->data.named.qualified_name
                                             : "<other>";
                    fprintf(stderr, "[ts_lsp]   returns kind=%d qn=%s\n",
                            result ? (int)result->kind : -1, res_qn ? res_qn : "(null)");
                }
            } else {
                const CBMType *di = ts_di_container_get(ctx, fn, call_args);
                if (!di)
                    di = ts_react_ref_type(ctx, fn, node);
                if (!di)
                    di = ts_render_hook_type(ctx, fn, node);
                if (di)
                    result = ts_node_is_null(wrapper) ? di
                                                      : ts_apply_prefix_operator(ctx, wrapper, di);
            }
            if (cbm_type_is_unknown(result)) {
                const CBMType *assigned = ts_object_assign_target(ctx, fn, call_args);
                if (assigned)
                    result = ts_node_is_null(wrapper)
                                 ? assigned
                                 : ts_apply_prefix_operator(ctx, wrapper, assigned);
            }
        }
        if (cbm_type_is_unknown(result))
            result = &ts_opaque_call_result;
    } else if (strcmp(kind, "await_expression") == 0) {
        TSNode inner = ts_node_named_child(node, 0);
        const CBMType *dyn = ts_dynamic_import_type(ctx, inner);
        result = dyn ? dyn : ts_unwrap_awaited(ts_eval_expr_type(ctx, inner));
    } else if (strcmp(kind, "string") == 0 || strcmp(kind, "template_string") == 0) {
        result = cbm_type_builtin(ctx->arena, "string");
    } else if (strcmp(kind, "number") == 0) {
        result = cbm_type_builtin(ctx->arena, "number");
    } else if (strcmp(kind, "true") == 0 || strcmp(kind, "false") == 0) {
        result = cbm_type_builtin(ctx->arena, "boolean");
    } else if (strcmp(kind, "null") == 0) {
        result = cbm_type_builtin(ctx->arena, "null");
    } else if (strcmp(kind, "undefined") == 0) {
        result = cbm_type_builtin(ctx->arena, "undefined");
    } else if (strcmp(kind, "array") == 0) {
        // Use first element's type as Array<T> argument.
        const CBMType *elem = cbm_type_unknown();
        uint32_t nc = ts_node_named_child_count(node);
        for (uint32_t i = 0; i < nc; i++) {
            TSNode c = ts_node_named_child(node, i);
            if (!ts_node_is_null(c)) {
                elem = ts_eval_expr_type(ctx, c);
                if (!cbm_type_is_unknown(elem))
                    break;
            }
        }
        const CBMType *args[2] = {elem, NULL};
        result = cbm_type_template(ctx->arena, "Array", args, 1);
    } else if (strcmp(kind, "object") == 0) {
        // Object literal — capture string-keyed property types.
        uint32_t nc = ts_node_named_child_count(node);
        const char *names[32] = {0};
        const CBMType *types[32] = {0};
        int count = 0;
        /* A spread may overwrite any key written before it (index v71). */
        uint32_t replaceable_to = 0;
        for (uint32_t i = 0; i < nc; i++) {
            if (node_kind_is(ts_node_named_child(node, i), "spread_element"))
                replaceable_to = i + 1;
        }
        for (uint32_t i = 0; i < nc && count < 31; i++) {
            TSNode c = ts_node_named_child(node, i);
            if (ts_node_is_null(c))
                continue;
            const char *ck = ts_node_type(c);
            if (strcmp(ck, "pair") == 0) {
                TSNode key = ts_node_child_by_field_name(c, "key", TS_LSP_FIELD_LEN("key"));
                TSNode val = ts_node_child_by_field_name(c, "value", TS_LSP_FIELD_LEN("value"));
                if (!ts_node_is_null(key) && !ts_node_is_null(val)) {
                    char *k = node_text(ctx, key);
                    if (k) {
                        // Strip surrounding quotes if string key.
                        size_t kl = strlen(k);
                        if (kl >= 2 && (k[0] == '"' || k[0] == '\'') && k[kl - 1] == k[0]) {
                            k[kl - 1] = '\0';
                            k++;
                        }
                        names[count] = k;
                        const CBMType *held =
                            i >= replaceable_to && node_kind_is(val, "identifier")
                                ? ts_held_function_type(ctx, val, node_text(ctx, val))
                                : NULL;
                        types[count] = held ? held : ts_eval_expr_type(ctx, val);
                        count++;
                    }
                }
            } else if (strcmp(ck, "shorthand_property_identifier") == 0) {
                char *k = node_text(ctx, c);
                if (k) {
                    names[count] = k;
                    const CBMType *held =
                        i >= replaceable_to ? ts_held_function_type(ctx, c, k) : NULL;
                    types[count] = held ? held : type_of_identifier(ctx, k);
                    count++;
                }
            }
        }
        names[count] = NULL;
        types[count] = NULL;
        result = cbm_type_object_lit(ctx->arena, names, types, NULL, NULL);
    } else if (strcmp(kind, "ternary_expression") == 0) {
        TSNode cons =
            ts_node_child_by_field_name(node, "consequence", TS_LSP_FIELD_LEN("consequence"));
        TSNode alt =
            ts_node_child_by_field_name(node, "alternative", TS_LSP_FIELD_LEN("alternative"));
        const CBMType *a = ts_eval_expr_type(ctx, cons);
        const CBMType *b = ts_eval_expr_type(ctx, alt);
        if (cbm_type_is_unknown(a))
            result = b;
        else if (cbm_type_is_unknown(b))
            result = a;
        else if (a == b)
            result = a;
        else {
            const CBMType *members[3] = {a, b, NULL};
            result = cbm_type_union(ctx->arena, members, 2);
        }
    } else if (strcmp(kind, "binary_expression") == 0) {
        TSNode left = ts_node_child_by_field_name(node, "left", TS_LSP_FIELD_LEN("left"));
        TSNode right = ts_node_child_by_field_name(node, "right", TS_LSP_FIELD_LEN("right"));
        TSNode op = ts_node_child_by_field_name(node, "operator", TS_LSP_FIELD_LEN("operator"));
        const char *op_text = ts_node_is_null(op) ? NULL : ts_node_type(op);
        if (op_text && (strcmp(op_text, "??") == 0 || strcmp(op_text, "||") == 0) &&
            !ts_node_is_null(left) && !ts_node_is_null(right)) {
            /* `a ?? b` / `a || b`: the value is one side or the other, as for a
             * ternary (`this.opt ?? new Svc()` is a Svc). A union keeps both; a
             * method lookup tries its members in turn. */
            const CBMType *l = ts_eval_expr_type(ctx, left);
            const CBMType *r = ts_eval_expr_type(ctx, right);
            if (cbm_type_is_unknown(l))
                result = r;
            else if (cbm_type_is_unknown(r))
                result = l;
            else if (l == r)
                result = l;
            else {
                const CBMType *members[3] = {l, r, NULL};
                result = cbm_type_union(ctx->arena, members, 2);
            }
        } else if (!ts_node_is_null(left) && !ts_node_is_null(right)) {
            // String concatenation `a + b` where either side is string → string.
            const CBMType *l = ts_eval_expr_type(ctx, left);
            const CBMType *r = ts_eval_expr_type(ctx, right);
            if ((l && l->kind == CBM_TYPE_BUILTIN && l->data.builtin.name &&
                 strcmp(l->data.builtin.name, "string") == 0) ||
                (r && r->kind == CBM_TYPE_BUILTIN && r->data.builtin.name &&
                 strcmp(r->data.builtin.name, "string") == 0)) {
                result = cbm_type_builtin(ctx->arena, "string");
            } else {
                result = cbm_type_builtin(ctx->arena, "number");
            }
        }
    }

    ctx->eval_depth--;
    /* Store only completed, non-degraded evaluations (see g_ts_eval_degraded);
     * result is never NULL here (initialized to unknown), so NULL stays the
     * empty-slot sentinel. */
    if (result && g_ts_eval_degraded == degraded_before)
        ts_memo_put(ctx, node.id, result);
    return result;
}

// Walk a parsed type and replace NAMED references whose bare name matches a known
// import binding. Recurses through TEMPLATE / UNION / INTERSECTION compound kinds.
//
// Naming convention: ctx->import_module_qns[i] is the imported module's QN (e.g.
// "test.conn"); to get the full type QN, we append the local-binding name. Falls back
// to the original type if no match.
static const CBMType *resolve_type_with_imports(TSLSPContext *ctx, const CBMType *t) {
    if (!t || !ctx)
        return t;

    if (t->kind == CBM_TYPE_NAMED && t->data.named.qualified_name) {
        const char *qn = t->data.named.qualified_name;
        const char *dot = strrchr(qn, '.');
        const char *bare = dot ? dot + 1 : qn;

        if (!dot && ctx->keep_bare_names)
            return t;

        // TS semantics: locally-declared types shadow ambient/stdlib types with the
        // same name. parse_ts_type_text leaves stdlib names bare to match the stdlib
        // registration QN; if the local module has a type with the same short name
        // (e.g. test files declaring their own `Response`/`File`/etc.), prefer that.
        if (!dot && ctx->module_qn) {
            const char *local_qn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, bare);
            const CBMRegisteredType *local_rt = cbm_registry_lookup_type(ctx->registry, local_qn);
            if (local_rt)
                return cbm_type_named(ctx->arena, local_qn);
        }

        /* An import binds a bare name, or this module's own spelling of one. `v1.Client`
         * is not the `Client` a named import brings in from another module (a wrong
         * link): its first segment says where it lives (index v64). */
        if (dot && ctx->module_qn) {
            size_t ml = strlen(ctx->module_qn);
            bool own = strncmp(qn, ctx->module_qn, ml) == 0 && qn[ml] == '.' &&
                       !strchr(qn + ml + 1, '.');
            if (!own) {
                const char *first = strchr(qn, '.');
                char *head = cbm_arena_strndup(ctx->arena, qn, (size_t)(first - qn));
                if (first == dot && head && ts_is_namespace_import(ctx, head)) {
                    bool matched = false;
                    const char *mod = ts_import_module_for_local(ctx, head, &matched);
                    const char *sym = mod ? ts_import_symbol_qn(ctx, mod, bare) : NULL;
                    if (sym && sym != mod)
                        return cbm_type_named(ctx->arena, sym);
                }
                return t;
            }
        }

        for (int i = ts_import_first(ctx, bare); i >= 0; i = ts_import_next(ctx, bare, i)) {
            const char *lname = ctx->import_local_names ? ctx->import_local_names[i] : NULL;
            const char *mqn = ctx->import_module_qns ? ctx->import_module_qns[i] : NULL;
            if (!lname || !mqn)
                continue;
            if (strcmp(lname, bare) != 0)
                continue;
            const char *exported = ts_import_export_name(ctx, bare);
            /* ts_import_symbol_qn returns module_qn itself when the import value
             * is already the symbol QN; only the appended spelling can be a barrel. */
            const char *direct = ts_import_symbol_qn(ctx, mqn, exported);
            size_t mqn_len = strlen(mqn);

            /* Barrel / index re-export. `import { X } from './svc'` where
             * svc/index.ts carries `export * from './thing'` names a module
             * that does not DEFINE X — X is registered under the defining
             * module (`...svc.thing.X`), so the direct QN never resolves and
             * the receiver type is lost. Barrel files are idiomatic in
             * TypeScript, so this is the common spelling rather than an edge
             * case.
             *
             * When the direct QN is absent from the registry, look for a type
             * with this short name registered under a module NESTED BELOW the
             * imported one — which is exactly where a barrel re-exports from.
             * Require a UNIQUE match: two modules under the same barrel can
             * export the same short name, and guessing between them would
             * invent an edge. Ambiguous or absent falls through to the direct
             * QN, i.e. to today's behaviour. */
            if (direct && direct != mqn && ctx->registry &&
                !cbm_registry_lookup_type(ctx->registry, direct)) {
                const char *found = NULL;
                bool ambiguous = false;
                CBMTypeShortIter it;
                int ti;
                /* _chain, not the plain variant: on the prebuilt path
                 * ctx->registry is a per-file OVERLAY holding only this
                 * module's defs, with the shared project registry behind it as
                 * a fallback. An imported type lives in the fallback by
                 * definition, so a non-chained iterator searches the one
                 * registry guaranteed NOT to contain it. */
                cbm_registry_types_by_short_name_chain(ctx->registry, exported, &it);
                while ((ti = cbm_type_short_iter_next(&it)) >= 0) {
                    const CBMRegisteredType *cand = &it.reg->types[ti];
                    if (!cand->qualified_name || !cand->short_name)
                        continue;
                    if (strcmp(cand->short_name, exported) != 0)
                        continue;
                    /* Must live strictly below the imported module: the '.'
                     * check stops `...svcExtra.X` matching barrel `...svc`. */
                    if (strncmp(cand->qualified_name, mqn, mqn_len) != 0 ||
                        cand->qualified_name[mqn_len] != '.')
                        continue;
                    if (found && strcmp(found, cand->qualified_name) != 0) {
                        ambiguous = true;
                        break;
                    }
                    found = cand->qualified_name;
                }
                if (found && !ambiguous) {
                    return cbm_type_named(ctx->arena, found);
                }
            }
            return cbm_type_named(ctx->arena, direct);
        }
        return t;
    }
    if (t->kind == CBM_TYPE_TEMPLATE && t->data.template_type.template_args &&
        t->data.template_type.arg_count > 0) {
        int ac = t->data.template_type.arg_count;
        const CBMType **new_args = (const CBMType **)cbm_arena_alloc(
            ctx->arena, (size_t)(ac + 1) * sizeof(const CBMType *));
        if (!new_args)
            return t;
        for (int i = 0; i < ac; i++) {
            new_args[i] = resolve_type_with_imports(ctx, t->data.template_type.template_args[i]);
        }
        new_args[ac] = NULL;
        /* parse_ts_type_text qualifies a generic base against THIS module (`Req<T>` is
         * `this.Req`), which names nothing when `Req` is imported. A base that is not
         * registered here resolves through the imports exactly as a plain name does. */
        const char *tname = t->data.template_type.template_name;
        size_t ml = ctx->module_qn ? strlen(ctx->module_qn) : 0;
        if (tname && ml && ctx->registry && strncmp(tname, ctx->module_qn, ml) == 0 &&
            tname[ml] == '.' && !strchr(tname + ml + 1, '.') &&
            !cbm_registry_lookup_type(ctx->registry, tname)) {
            const char *bare = tname + ml + 1;
            const CBMType *via =
                resolve_type_with_imports(ctx, cbm_type_named(ctx->arena, bare));
            if (via && via->kind == CBM_TYPE_NAMED && via->data.named.qualified_name &&
                strcmp(via->data.named.qualified_name, bare) != 0)
                tname = via->data.named.qualified_name;
        }
        return cbm_type_template(ctx->arena, tname, new_args, ac);
    }
    if (t->kind == CBM_TYPE_UNION || t->kind == CBM_TYPE_INTERSECTION) {
        if (!t->data.union_type.members || t->data.union_type.count == 0)
            return t;
        int mc = t->data.union_type.count;
        const CBMType **new_members = (const CBMType **)cbm_arena_alloc(
            ctx->arena, (size_t)(mc + 1) * sizeof(const CBMType *));
        if (!new_members)
            return t;
        for (int i = 0; i < mc; i++) {
            new_members[i] = resolve_type_with_imports(ctx, t->data.union_type.members[i]);
        }
        new_members[mc] = NULL;
        return t->kind == CBM_TYPE_UNION ? cbm_type_union(ctx->arena, new_members, mc)
                                         : cbm_type_intersection(ctx->arena, new_members, mc);
    }
    /* An object type literal parsed from text (parse_ts_object_type_text): its members'
     * types, and its methods' return types, name imports like any other type. */
    if (t->kind == CBM_TYPE_OBJECT_LIT && t->data.object_lit.prop_names &&
        t->data.object_lit.prop_types) {
        int pc = 0;
        while (t->data.object_lit.prop_names[pc] && t->data.object_lit.prop_types[pc])
            pc++;
        if (pc == 0)
            return t;
        const CBMType **new_types = (const CBMType **)cbm_arena_alloc(
            ctx->arena, (size_t)(pc + 1) * sizeof(const CBMType *));
        if (!new_types)
            return t;
        for (int i = 0; i < pc; i++) {
            const CBMType *pt = t->data.object_lit.prop_types[i];
            if (pt->kind == CBM_TYPE_FUNC && pt->data.func.return_types &&
                pt->data.func.return_types[0] && !pt->data.func.return_types[1]) {
                const CBMType *rets[2] = {
                    resolve_type_with_imports(ctx, pt->data.func.return_types[0]), NULL};
                new_types[i] = cbm_type_func(ctx->arena, pt->data.func.param_names,
                                             pt->data.func.param_types, rets);
            } else {
                new_types[i] = resolve_type_with_imports(ctx, pt);
            }
        }
        new_types[pc] = NULL;
        return cbm_type_object_lit(ctx->arena, t->data.object_lit.prop_names, new_types,
                                   t->data.object_lit.call_signature,
                                   t->data.object_lit.index_value);
    }
    return t;
}

/* `T["k"]`, an indexed access with a string-literal key: the type of T's member k
 * (`v: TimezoneSource["latitude"]` reads the field's own type). NULL for any other
 * key (a union of keys, `number`, a type parameter). */
static const CBMType *ts_indexed_access_type(TSLSPContext *ctx, TSNode node) {
    if (ts_node_named_child_count(node) != 2)
        return NULL;
    TSNode obj = ts_node_named_child(node, 0);
    TSNode idx = ts_node_named_child(node, 1);
    if (!node_kind_is(idx, "literal_type"))
        return NULL;
    TSNode str = ts_node_named_child(idx, 0);
    if (ts_node_is_null(str) || !node_kind_is(str, "string"))
        return NULL;
    char *key = node_text(ctx, str);
    size_t kl = key ? strlen(key) : 0;
    if (kl < 3 || (key[0] != '"' && key[0] != '\'') || key[kl - 1] != key[0])
        return NULL;
    key = cbm_arena_strndup(ctx->arena, key + 1, kl - 2);
    const CBMType *owner = ts_parse_type_node(ctx, obj);
    if (!key || !owner || cbm_type_is_unknown(owner))
        return NULL;
    const CBMType *member = lookup_member_type(ctx, owner, key);
    return member && !cbm_type_is_unknown(member) ? member : NULL;
}

const CBMType *ts_parse_type_node(TSLSPContext *ctx, TSNode node) {
    if (!ctx || ts_node_is_null(node))
        return cbm_type_unknown();
    if (node_kind_is(node, "lookup_type")) {
        const CBMType *member = ts_indexed_access_type(ctx, node);
        if (member)
            return member;
    }
    char *text = node_text(ctx, node);
    const CBMType *parsed = parse_ts_type_text(ctx->arena, text, ctx->module_qn);
    return ts_resolve_return_query(ctx, resolve_type_with_imports(ctx, parsed), true);
}

// ── Statement processing ──────────────────────────────────────────────────────

/* S20: `const p: Provider = new Router()` -- the code shows what the name holds,
 * so a call on it runs the built class's method, not the interface's. Only when
 * the declared type is a project interface and the built one a project class;
 * any other declared type (a class, an alias, a union) keeps today's binding. */
static bool ts_built_class_wins(TSLSPContext *ctx, const CBMType *declared, TSNode value,
                                const CBMType *inferred) {
    if (!declared || !inferred || declared->kind != CBM_TYPE_NAMED ||
        inferred->kind != CBM_TYPE_NAMED || ts_node_is_null(value) ||
        !node_kind_is(value, "new_expression"))
        return false;
    const CBMRegisteredType *dt =
        cbm_registry_lookup_type(ctx->registry, declared->data.named.qualified_name);
    const CBMRegisteredType *it =
        cbm_registry_lookup_type(ctx->registry, inferred->data.named.qualified_name);
    return dt && dt->is_interface && it && !it->is_interface;
}

// Bind a variable_declarator: `let x: T = init` / `const x = init` / `var x = ...`.
/* `const make = (): Outbox => new Outbox()` inside a function or a test callback: the
 * value is an arrow, which expression typing does not type, so the binding was unknown
 * and `make().claimBatch()` had no receiver. Its declared return types it as a function
 * returning that type (a top-level one is the module's registered function instead,
 * type_of_identifier). Only a declared return; NULL when there is none. */
static const CBMType *ts_declared_fn_value_type(TSLSPContext *ctx, TSNode value) {
    if (ts_node_is_null(value) ||
        (!node_kind_is(value, "arrow_function") && !node_kind_is(value, "function_expression")))
        return NULL;
    TSNode rt = ts_node_child_by_field_name(value, "return_type", TS_LSP_FIELD_LEN("return_type"));
    if (ts_node_is_null(rt))
        return NULL;
    TSNode tch = node_kind_is(rt, "type_annotation") ? ts_node_named_child(rt, 0) : rt;
    if (ts_node_is_null(tch))
        return NULL;
    const CBMType *ret = ts_parse_type_node(ctx, tch);
    if (!ret || cbm_type_is_unknown(ret))
        return NULL;
    const CBMType *rets[2] = {ret, NULL};
    return cbm_type_func(ctx->arena, NULL, NULL, rets);
}

/* The type a declarator's annotation states, or NULL. */
static const CBMType *ts_declared_type(TSLSPContext *ctx, TSNode tann) {
    if (ts_node_is_null(tann))
        return NULL;
    // type_annotation contains the actual type as a named child.
    TSNode tch = ts_node_named_child(tann, 0);
    return ts_node_is_null(tch) ? NULL : ts_parse_type_node(ctx, tch);
}

/* Pass 1 binds only unexported declarations, but the functions in an exported one take
 * their parameters from its annotation all the same. */
static void ts_note_exported_context(TSLSPContext *ctx, TSNode exported) {
    TSNode st = ts_node_child_by_field_name(exported, "declaration",
                                            TS_LSP_FIELD_LEN("declaration"));
    if (!node_kind_is(st, "lexical_declaration") && !node_kind_is(st, "variable_declaration"))
        return;
    uint32_t n = ts_node_named_child_count(st);
    for (uint32_t i = 0; i < n; i++) {
        TSNode d = ts_node_named_child(st, i);
        if (!node_kind_is(d, "variable_declarator"))
            continue;
        ts_note_context(ctx, ts_node_child_by_field_name(d, "value", TS_LSP_FIELD_LEN("value")),
                        ts_declared_type(ctx, ts_node_child_by_field_name(
                                                  d, "type", TS_LSP_FIELD_LEN("type"))),
                        0, false);
    }
}

static void bind_variable_declarator(TSLSPContext *ctx, TSNode decl) {
    TSNode name = ts_node_child_by_field_name(decl, "name", TS_LSP_FIELD_LEN("name"));
    TSNode tann = ts_node_child_by_field_name(decl, "type", TS_LSP_FIELD_LEN("type"));
    TSNode value = ts_node_child_by_field_name(decl, "value", TS_LSP_FIELD_LEN("value"));
    if (ts_node_is_null(name))
        return;

    const CBMType *declared = ts_declared_type(ctx, tann);
    ts_note_context(ctx, value, declared, 0, false);
    const CBMType *inferred =
        ts_node_is_null(value) ? cbm_type_unknown() : ts_eval_expr_type(ctx, value);
    if (cbm_type_is_unknown(inferred)) {
        const CBMType *fv = ts_declared_fn_value_type(ctx, value);
        if (fv)
            inferred = fv;
    }
    const CBMType *bound = (declared && !cbm_type_is_unknown(declared)) ? declared : inferred;
    /* `const r: any = await handler(req)` is still what the call gave back (index v71). */
    if (inferred == &ts_opaque_call_result && ts_type_says_nothing(declared))
        bound = inferred;
    if (bound == declared && ts_built_class_wins(ctx, declared, value, inferred))
        bound = inferred;

    if (node_kind_is(name, "identifier")) {
        char *nm = node_text(ctx, name);
        /* A file-level variable declared with an inline object type (or a list of
         * one, or cast to one) is that type's owner `module.VAR`, whose function
         * members the extractor minted (cbm_ts_var_object_type), so `action.call()`
         * over `WRITES: Array<{ call: () => T }>` lands on `module.WRITES.call`. */
        bool vlist = false;
        if (nm && ctx->module_qn &&
            !ts_node_is_null(cbm_ts_var_object_type(decl, ctx->source, &vlist))) {
            const char *oqn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, nm);
            if (oqn && cbm_registry_lookup_type(ctx->registry, oqn)) {
                const CBMType *owner = cbm_type_named(ctx->arena, oqn);
                const CBMType *args[2] = {owner, NULL};
                bound = vlist ? cbm_type_template(ctx->arena, "Array", args, 1) : owner;
            }
        }
        if (nm)
            cbm_scope_bind(ctx->current_scope, nm, bound);
    } else if (node_kind_is(name, "object_pattern")) {
        // Destructure object: `const { a, b } = obj` — bind a and b to obj.a and obj.b types.
        ts_bind_object_pattern_typed(
            ctx, name,
            ts_node_is_null(value) ? bound : ts_held_dropped(ctx, bound, decl, value, 0));
    } else if (node_kind_is(name, "array_pattern")) {
        // Destructure array / tuple: `const [a, b] = pair`. The place counts the holes.
        uint32_t nc = ts_node_child_count(name);
        uint32_t i = 0;
        for (uint32_t c = 0; c < nc; c++) {
            TSNode pn = ts_node_child(name, c);
            if (node_kind_is(pn, ",")) {
                i++;
                continue;
            }
            if (!ts_node_is_named(pn) || ts_node_is_extra(pn))
                continue;
            if (!node_kind_is(pn, "identifier")) {
                ts_bind_pattern_unknown(ctx, pn, 1);
                continue;
            }
            char *pnm = node_text(ctx, pn);
            if (!pnm)
                continue;
            const CBMType *et = cbm_type_unknown();
            if (bound && bound->kind == CBM_TYPE_TEMPLATE &&
                bound->data.template_type.template_args &&
                bound->data.template_type.arg_count >= 1) {
                et = bound->data.template_type.template_args[0];
                if (i > 0)
                    et = ts_held_dropped(ctx, et, decl, (TSNode){0}, 0);
            } else if (bound && bound->kind == CBM_TYPE_TUPLE && bound->data.tuple.elems &&
                       (int)i < bound->data.tuple.count) {
                et = bound->data.tuple.elems[i];
            }
            cbm_scope_bind(ctx->current_scope, pnm, et);
        }
    }
}

// Bind a single TS parameter into the current scope. Robust against grammar field-name
// variations: tries `pattern`, `name`, then falls back to first named child of the param.
static void bind_parameter(TSLSPContext *ctx, TSNode param) {
    const char *pk = ts_node_type(param);
    /* JS: a parameter is the bare name (`cb`) or a default (`cb = noop`) straight under
     * formal_parameters, with no required_parameter wrapper. Bound untyped, so it
     * shadows a module declaration of its name (`function cb()`) as a TS parameter does,
     * and `cb()` is never that declaration. */
    if (strcmp(pk, "identifier") == 0 || strcmp(pk, "assignment_pattern") == 0) {
        TSNode id = strcmp(pk, "identifier") == 0
                        ? param
                        : ts_node_child_by_field_name(param, "left", TS_LSP_FIELD_LEN("left"));
        char *nm = node_kind_is(id, "identifier") ? node_text(ctx, id) : NULL;
        if (nm)
            cbm_scope_bind(ctx->current_scope, nm, cbm_type_unknown());
        return;
    }
    if (strcmp(pk, "required_parameter") != 0 && strcmp(pk, "optional_parameter") != 0 &&
        strcmp(pk, "tuple_parameter") != 0 && strcmp(pk, "optional_tuple_parameter") != 0)
        return;

    // Find pattern: try field "pattern", then "name", then first non-type named child.
    TSNode pattern = ts_node_child_by_field_name(param, "pattern", TS_LSP_FIELD_LEN("pattern"));
    if (ts_node_is_null(pattern)) {
        pattern = ts_node_child_by_field_name(param, "name", TS_LSP_FIELD_LEN("name"));
    }
    if (ts_node_is_null(pattern)) {
        uint32_t nc = ts_node_named_child_count(param);
        for (uint32_t i = 0; i < nc; i++) {
            TSNode c = ts_node_named_child(param, i);
            if (ts_node_is_null(c))
                continue;
            const char *k = ts_node_type(c);
            if (strcmp(k, "type_annotation") == 0)
                continue;
            if (strcmp(k, "decorator") == 0)
                continue;
            pattern = c;
            break;
        }
    }
    if (ts_node_is_null(pattern))
        return;

    // Find the type annotation: prefer field "type", fall back to descending into a child
    // of kind "type_annotation".
    TSNode tann = ts_node_child_by_field_name(param, "type", TS_LSP_FIELD_LEN("type"));
    if (ts_node_is_null(tann)) {
        uint32_t nc = ts_node_named_child_count(param);
        for (uint32_t i = 0; i < nc; i++) {
            TSNode c = ts_node_named_child(param, i);
            if (!ts_node_is_null(c) && strcmp(ts_node_type(c), "type_annotation") == 0) {
                tann = c;
                break;
            }
        }
    }

    const CBMType *t = cbm_type_unknown();
    if (!ts_node_is_null(tann)) {
        // The tree may give us either the type_annotation node or its inner type node.
        TSNode tch = (strcmp(ts_node_type(tann), "type_annotation") == 0)
                         ? ts_node_named_child(tann, 0)
                         : tann;
        if (!ts_node_is_null(tch)) {
            const char *tk = ts_node_type(tch);
            // Inline object type `{ a: T; b: U }` — walk members and build OBJECT_LIT
            // directly via AST. Falling back to text-parsing the node would yield UNKNOWN.
            if (strcmp(tk, "object_type") == 0) {
                const char *p_names[32] = {0};
                const CBMType *p_types[32] = {0};
                int pcount = 0;
                uint32_t omc = ts_node_named_child_count(tch);
                for (uint32_t oi = 0; oi < omc && pcount < 31; oi++) {
                    TSNode m = ts_node_named_child(tch, oi);
                    if (ts_node_is_null(m))
                        continue;
                    const char *mk = ts_node_type(m);
                    if (strcmp(mk, "property_signature") == 0) {
                        TSNode pname =
                            ts_node_child_by_field_name(m, "name", TS_LSP_FIELD_LEN("name"));
                        TSNode ptype =
                            ts_node_child_by_field_name(m, "type", TS_LSP_FIELD_LEN("type"));
                        if (ts_node_is_null(pname))
                            continue;
                        char *pnm_text = node_text(ctx, pname);
                        if (!pnm_text)
                            continue;
                        const CBMType *pt = cbm_type_unknown();
                        if (!ts_node_is_null(ptype)) {
                            TSNode ptch = (strcmp(ts_node_type(ptype), "type_annotation") == 0)
                                              ? ts_node_named_child(ptype, 0)
                                              : ptype;
                            if (!ts_node_is_null(ptch))
                                pt = ts_parse_type_node(ctx, ptch);
                        }
                        p_names[pcount] = pnm_text;
                        p_types[pcount] = pt;
                        pcount++;
                    }
                }
                p_names[pcount] = NULL;
                p_types[pcount] = NULL;
                t = cbm_type_object_lit(ctx->arena, p_names, p_types, NULL, NULL);
            } else {
                t = ts_parse_type_node(ctx, tch);
            }
        }
    }

    if (node_kind_is(pattern, "identifier")) {
        char *nm = node_text(ctx, pattern);
        if (nm)
            cbm_scope_bind(ctx->current_scope, nm, t);
    } else if (node_kind_is(pattern, "object_pattern")) {
        ts_bind_object_pattern_typed(ctx, pattern, t);
    } else if (node_kind_is(pattern, "array_pattern")) {
        uint32_t nc = ts_node_named_child_count(pattern);
        for (uint32_t i = 0; i < nc; i++) {
            TSNode p = ts_node_named_child(pattern, i);
            if (!node_kind_is(p, "identifier")) {
                ts_bind_pattern_unknown(ctx, p, 1);
                continue;
            }
            char *pnm = node_text(ctx, p);
            if (!pnm)
                continue;
            const CBMType *et = cbm_type_unknown();
            if (t && t->kind == CBM_TYPE_TEMPLATE && t->data.template_type.template_args &&
                t->data.template_type.arg_count >= 1) {
                et = t->data.template_type.template_args[0];
            }
            cbm_scope_bind(ctx->current_scope, pnm, et);
        }
    }
}

/* `{ a, b: c }` destructured from a value of type `t`: a is t.a, c is t.b. Every name the
 * pattern declares gets a binding, unknown when its type cannot be read, so none keeps
 * an outer variable's type (declarations, parameters, `for...of`, callbacks; index v64). */
static void ts_bind_object_pattern_typed(TSLSPContext *ctx, TSNode pat, const CBMType *t) {
    uint32_t nc = ts_node_named_child_count(pat);
    for (uint32_t i = 0; i < nc; i++) {
        TSNode p = ts_node_named_child(pat, i);
        if (node_kind_is(p, "shorthand_property_identifier_pattern")) {
            char *pnm = node_text(ctx, p);
            if (pnm)
                cbm_scope_bind(ctx->current_scope, pnm, lookup_member_type(ctx, t, pnm));
        } else if (node_kind_is(p, "pair_pattern")) {
            TSNode key = ts_node_child_by_field_name(p, "key", TS_LSP_FIELD_LEN("key"));
            TSNode val = ts_node_child_by_field_name(p, "value", TS_LSP_FIELD_LEN("value"));
            char *knm = ts_node_is_null(key) ? NULL : node_text(ctx, key);
            char *vnm = node_kind_is(val, "identifier") ? node_text(ctx, val) : NULL;
            if (knm && vnm) {
                cbm_scope_bind(ctx->current_scope, vnm, lookup_member_type(ctx, t, knm));
            } else if (knm && node_kind_is(val, "object_pattern")) {
                /* `{ inner: { db } }`: unbound, `db` would stay the outer variable. */
                ts_bind_object_pattern_typed(ctx, val, lookup_member_type(ctx, t, knm));
            } else {
                ts_bind_pattern_unknown(ctx, val, 1);
            }
        } else {
            ts_bind_pattern_unknown(ctx, p, 1);
        }
    }
}

void ts_process_statement(TSLSPContext *ctx, TSNode node) {
    if (!ctx || ts_node_is_null(node))
        return;
    const char *kind = ts_node_type(node);

    if (strcmp(kind, "lexical_declaration") == 0 || strcmp(kind, "variable_declaration") == 0) {
        uint32_t nc = ts_node_named_child_count(node);
        for (uint32_t i = 0; i < nc; i++) {
            TSNode c = ts_node_named_child(node, i);
            if (node_kind_is(c, "variable_declarator"))
                bind_variable_declarator(ctx, c);
        }
    } else if (strcmp(kind, "for_in_statement") == 0 || strcmp(kind, "for_of_statement") == 0) {
        TSNode left = ts_node_child_by_field_name(node, "left", TS_LSP_FIELD_LEN("left"));
        TSNode right = ts_node_child_by_field_name(node, "right", TS_LSP_FIELD_LEN("right"));
        if (!ts_node_is_null(left) && !ts_node_is_null(right)) {
            const CBMType *iter = ts_eval_expr_type(ctx, right);
            const CBMType *elem = cbm_type_unknown();
            if (iter && iter->kind == CBM_TYPE_TEMPLATE && iter->data.template_type.template_args &&
                iter->data.template_type.arg_count >= 1) {
                elem = iter->data.template_type.template_args[0];
            }
            // left is typically `lexical_declaration` of `(let x of arr)` or bare identifier.
            if (node_kind_is(left, "lexical_declaration") ||
                node_kind_is(left, "variable_declaration")) {
                TSNode v = ts_node_named_child(left, 0);
                if (node_kind_is(v, "variable_declarator")) {
                    TSNode nm = ts_node_child_by_field_name(v, "name", TS_LSP_FIELD_LEN("name"));
                    if (node_kind_is(nm, "identifier")) {
                        char *s = node_text(ctx, nm);
                        if (s)
                            cbm_scope_bind(ctx->current_scope, s, elem);
                    }
                }
            } else if (node_kind_is(left, "identifier")) {
                char *s = node_text(ctx, left);
                if (s)
                    cbm_scope_bind(ctx->current_scope, s, elem);
            } else if (node_kind_is(left, "object_pattern")) {
                /* `for (const { guard } of rows)`: the grammar puts the pattern
                 * straight in `left` (index v61). */
                ts_bind_object_pattern_typed(ctx, left, elem);
            } else {
                ts_bind_pattern_unknown(ctx, left, 0); /* `[k, db]`: nothing typed, all fresh */
            }
        }
    }
}

/* A `for...in/of` that declares its name with `const` or `let`. */
static bool ts_for_declares_block_name(TSNode node) {
    if (!node_kind_is(node, "for_in_statement") && !node_kind_is(node, "for_of_statement"))
        return false;
    TSNode decl_kind = ts_node_child_by_field_name(node, "kind", TS_LSP_FIELD_LEN("kind"));
    return !ts_node_is_null(decl_kind) &&
           (node_kind_is(decl_kind, "const") || node_kind_is(decl_kind, "let"));
}

// ── Call resolution + tree walk ───────────────────────────────────────────────

static void resolve_value_references_at(TSLSPContext *ctx, TSNode call_node) {
    if (!ctx || !ctx->enclosing_func_qn) {
        return;
    }
    TSNode args =
        ts_node_child_by_field_name(call_node, "arguments", TS_LSP_FIELD_LEN("arguments"));
    if (ts_node_is_null(args)) {
        return;
    }
    uint32_t count = ts_node_named_child_count(args);
    for (uint32_t i = 0; i < count; i++) {
        TSNode arg = ts_node_named_child(args, i);
        if (node_kind_is(arg, "member_expression")) {
            /* A direct `receiver.method` value can be promoted only when a
             * lexical receiver has one concrete registered method.  Reject
             * unions/intersections here: lookup_method() otherwise returns the
             * first member, which would turn a multi-target value into false
             * precision. */
            if (!ctx->cross_file_mode) {
                continue;
            }
            TSNode object = ts_node_child_by_field_name(arg, "object", TS_LSP_FIELD_LEN("object"));
            TSNode property =
                ts_node_child_by_field_name(arg, "property", TS_LSP_FIELD_LEN("property"));
            if (!node_kind_is(object, "identifier") ||
                !node_kind_is(property, "property_identifier")) {
                continue;
            }
            char *object_name = node_text(ctx, object);
            char *method_name = node_text(ctx, property);
            if (!object_name || !method_name ||
                !ts_scope_has_binding(ctx->current_scope, object_name)) {
                continue;
            }
            const CBMType *receiver = ts_eval_expr_type(ctx, object);
            const CBMType *base = receiver ? simplify_type(ctx, receiver) : NULL;
            base = base ? unwrap_passthrough_template(base) : NULL;
            if (!base || (base->kind != CBM_TYPE_NAMED && base->kind != CBM_TYPE_TEMPLATE)) {
                continue;
            }
            const CBMRegisteredFunc *target = lookup_method(ctx, receiver, method_name);
            if (target && target->qualified_name) {
                ts_emit_resolved_reference(ctx, target->qualified_name,
                                           "lsp_ts_bound_method_value_reference", 0.95f, property);
            }
            continue;
        }
        if (!node_kind_is(arg, "identifier")) {
            continue;
        }
        char *name = node_text(ctx, arg);
        if (ts_scope_has_binding(ctx->current_scope, name)) {
            ts_block_shadowed_reference_usage(ctx, name, arg);
            continue;
        }
        /* Per-file resolution still performs the scope/shadow check above, but
         * promotion waits for the project-wide registry phase where the graph
         * target can be proved and materialized. */
        if (!ctx->cross_file_mode) {
            continue;
        }
        const CBMRegisteredFunc *target = ts_exact_same_module_function(ctx, name);
        const char *strategy = "lsp_ts_same_module_value_reference";
        const char *reason = NULL;
        if (!target) {
            target = ts_exact_imported_function(ctx, name);
            strategy = "lsp_ts_import_value_reference";
            /* The site names `name`, the target's own name may differ: `import { foo as
             * bar }`, a default import, a barrel's rename. The join reads the written one. */
            const char *dot = target ? strrchr(target->qualified_name, '.') : NULL;
            if (target && strcmp(dot ? dot + 1 : target->qualified_name, name) != 0) {
                strategy = "lsp_callable_value_reference";
                reason = name;
            }
        }
        if (target) {
            ts_emit_resolved_reference_reason(ctx, target->qualified_name, strategy, 0.95f, reason,
                                              arg);
        }
    }
}

/* A sub-floor row naming a module member (never an edge, 0.55 < the floor), which the call
 * passes follow through the re-exports and which outweighs a same-named symbol of this file
 * (cbm_pipeline_ts_dynamic_import_target). */
static void ts_emit_module_member(TSLSPContext *ctx, const char *qn, TSNode site) {
    ts_emit_resolved_call_at(ctx, qn, "lsp_ts_dynamic_module_member", 0.55f, site);
}

/* The module member `name` is bound to when only the graph can follow it (the MODULE branch
 * of lookup_member_type_at), else NULL. */
static const char *ts_bound_module_member(TSLSPContext *ctx, const char *name) {
    const CBMType *t = cbm_scope_lookup(ctx->current_scope, name);
    return t && t->kind == CBM_TYPE_UNKNOWN ? t->data.named.qualified_name : NULL;
}

static bool ts_nested_function_wins(TSLSPContext *ctx, TSNode site, const char *name,
                                    bool classes);

/* `new Svc()` where `Svc` came out of `await import()`. A `new` has no row otherwise, so
 * the name alone would pick the file's own Variable for that binding. Only here does a
 * binding of a class type mean the class: a value annotated `const f: Answer` is a value. */
static void resolve_new_at(TSLSPContext *ctx, TSNode node) {
    TSNode ctor = ts_node_child_by_field_name(node, "constructor", TS_LSP_FIELD_LEN("constructor"));
    char *name = !ts_node_is_null(ctor) && node_kind_is(ctor, "identifier") ? node_text(ctx, ctor)
                                                                            : NULL;
    if (!name || !ts_scope_has_binding(ctx->current_scope, name) ||
        ts_name_is_enclosing_param(ctx, node, name))
        return;
    const char *qn = ts_bound_module_member(ctx, name);
    if (!qn) {
        const CBMType *cls = ts_bound_class_type(ctx, name);
        qn = cls ? cls->data.named.qualified_name : NULL;
    }
    /* A name assigned again need not hold what it was declared with, and a nested
     * `class Name` (or `function Name`) nearer than the binding is what `new` builds:
     * the same precedence as a bare call (ts_nested_function_wins). */
    if (qn && !ts_name_assigned(ctx, node, name) &&
        !ts_nested_function_wins(ctx, node, name, true))
        ts_emit_module_member(ctx, qn, node);
}

/* True when the nearest declaration of `name` above `site` is a nested
 * `function name()` (with `classes`, a nested `class name` too), which no scope holds. A
 * nearer parameter, for-of or catch binding of the name ends the walk: it is what `site`
 * reads. */
static bool ts_nested_function_wins(TSLSPContext *ctx, TSNode site, const char *name,
                                    bool classes) {
    for (TSNode up = ts_node_parent(site); !ts_node_is_null(up); up = ts_node_parent(up)) {
        if (ts_ancestor_binds(ctx, up, name))
            return false;
        if (!node_kind_is(up, "statement_block"))
            continue;
        TSNode decl = {0};
        int found = ts_block_declares_helper(ctx, up, name, &decl);
        if (found)
            return (found > 0 && node_kind_is(decl, "function_declaration")) ||
                   (classes && node_kind_is(decl, "class_declaration"));
    }
    return false;
}

/* True when a nested declaration nearer than `name`'s binding (owned by `owner`) is what
 * `site` reads (ts_nested_function_wins): the one check for a bare call and a JSX tag. A
 * binding at the top level (`const { f } = await import(...)` with top-level await) is walked
 * only when it holds a function or a module member, so a plain module name costs no walk. */
static bool ts_nested_decl_shadows(TSLSPContext *ctx, TSNode site, const char *name,
                                   const CBMScope *owner) {
    if (!owner)
        return false;
    if (!owner->parent) {
        const CBMType *t = cbm_scope_lookup(ctx->current_scope, name);
        if (!t || !((t->kind == CBM_TYPE_FUNC && t->data.func.origin_qn) ||
                    (t->kind == CBM_TYPE_UNKNOWN && t->data.named.qualified_name)))
            return false;
    }
    return ts_nested_function_wins(ctx, site, name, false);
}

/* 1 when the nearest declaration of `name` above `site` is a local helper:
 * `const name = () => ...`, a function expression or a nested `function` in an enclosing
 * block. Its function is named at module level, so the module's name IS that function.
 * -1 when a nearer parameter, for-of or catch binding hides that helper: `site` reads the
 * binding, and the module's name stands for the helper it never reaches. 0 otherwise. */
static int ts_local_helper_state(TSLSPContext *ctx, TSNode site, const char *name) {
    bool hidden = false;
    for (TSNode up = ts_node_parent(site); !ts_node_is_null(up); up = ts_node_parent(up)) {
        if (!hidden && ts_ancestor_binds(ctx, up, name))
            hidden = true;
        if (!node_kind_is(up, "statement_block"))
            continue;
        TSNode decl = {0};
        int found = ts_block_declares_helper(ctx, up, name, &decl);
        if (found)
            return found > 0 ? (hidden ? -1 : 1) : 0;
    }
    return 0;
}

static void resolve_call_at(TSLSPContext *ctx, TSNode call_node) {
    TSNode fn = ts_call_callee(call_node, NULL);
    if (ts_node_is_null(fn))
        return;

    TSNode args =
        ts_node_child_by_field_name(call_node, "arguments", TS_LSP_FIELD_LEN("arguments"));

    const char *fk = ts_node_type(fn);

    // cbm_log rather than fprintf(stderr): on the product path indexing runs in a daemon
    // whose fd 2 does not survive, so a raw stderr write is invisible exactly where the
    // measurement matters -- while still appearing in the test harness, which runs
    // in-process. That asymmetry makes a stderr-only trace look like a dead code path.
    // The log sink reaches the logfile from every process. Level-gated, so a suppressed
    // record costs one comparison.
    if (cbm_log_get_level() <= CBM_LOG_DEBUG) {
        cbm_log_debug("ts.resolve.callee", "kind", fk, "caller",
                      ctx->enclosing_func_qn ? ctx->enclosing_func_qn : "?");
    }

    // NOTE: an unawaited generic call `obj.method<T>(arg)` needs no special handling here.
    // Measured 2026-09-16: tree-sitter-typescript parses it as
    // `call_expression { function: member_expression, type_arguments, arguments }`, so the
    // callee is the member_expression and the type argument is simply a sibling field this
    // function never has to read. An `instantiation_expression` wrapper (the TS 4.7 `f<T>`
    // shape) exists in the grammar but is NOT produced for a call. The AWAITED form is
    // different and misparses -- ts_call_callee undoes that before we get here.
    //
    // member_expression: obj.method(...)
    if (strcmp(fk, "member_expression") == 0) {
        TSNode obj = ts_node_child_by_field_name(fn, "object", TS_LSP_FIELD_LEN("object"));
        TSNode prop = ts_node_child_by_field_name(fn, "property", TS_LSP_FIELD_LEN("property"));
        if (!ts_node_is_null(obj) && !ts_node_is_null(prop)) {
            char *mname = node_text(ctx, prop);
            if (mname) {
                // Identifier as namespace import: `name.fn()` or `mod.fn()`.
                if (node_kind_is(obj, "identifier")) {
                    char *on = node_text(ctx, obj);
                    /* `const m = await import('./x'); m.fn()`: the binding is the
                     * loaded module (ts_dynamic_import_type). */
                    const CBMType *bt = on ? cbm_scope_lookup(ctx->current_scope, on) : NULL;
                    if (bt && bt->kind == CBM_TYPE_MODULE && bt->data.module.module_qn) {
                        const CBMRegisteredFunc *f =
                            ts_lookup_symbol_for_call(ctx, bt->data.module.module_qn, mname, args);
                        if (f) {
                            ts_emit_func_call_at(ctx, f, "lsp_ts_dynamic_import", 0.95f,
                                                 call_node);
                            return;
                        }
                        /* The module does not define it: a barrel (`export * from
                         * './events'`). Re-exports live in the graph, which the
                         * resolver does not have, so it leaves a sub-floor row naming
                         * the module and the name (never an edge: 0.55 < the floor)
                         * and the call passes follow it
                         * (cbm_pipeline_ts_dynamic_import_target). */
                        ts_emit_resolved_call_at(ctx,
                                                 cbm_arena_sprintf(ctx->arena, "%s.%s",
                                                                   bt->data.module.module_qn,
                                                                   mname),
                                                 "lsp_ts_dynamic_module_member", 0.55f, call_node);
                    }
                    /* An imported typed value (`CHECKS.find()`) is an object, not a module. */
                    if (on && !ts_scope_has_binding(ctx->current_scope, on) &&
                        !ts_import_value_type(ctx, on)) {
                        bool is_import = false;
                        const CBMRegisteredFunc *f =
                            ts_lookup_namespace_call(ctx, on, mname, args, &is_import);
                        if (f) {
                            ts_emit_func_call_at(ctx, f, "lsp_ts_namespace", 0.95f, call_node);
                            return;
                        }
                        if (is_import) {
                            ts_emit_unresolved_call_at(
                                ctx, cbm_arena_sprintf(ctx->arena, "%s.%s", on, mname),
                                "module_symbol_not_in_registry", call_node);
                            return;
                        }
                    }
                }
                // Type-based dispatch.
                const CBMType *recv = ts_eval_expr_type(ctx, obj);
                /* `(await load()).fn()`, `load` returning `import('./x')`: the receiver is
                 * the loaded module itself, as for a bound name above. */
                if (recv && recv->kind == CBM_TYPE_MODULE && recv->data.module.module_qn &&
                    !node_kind_is(obj, "identifier")) {
                    const CBMRegisteredFunc *mf =
                        ts_lookup_symbol_for_call(ctx, recv->data.module.module_qn, mname, args);
                    if (mf) {
                        ts_emit_func_call_at(ctx, mf, "lsp_ts_dynamic_import", 0.95f, call_node);
                        return;
                    }
                    ts_emit_resolved_call_at(ctx,
                                             cbm_arena_sprintf(ctx->arena, "%s.%s",
                                                               recv->data.module.module_qn, mname),
                                             "lsp_ts_dynamic_module_member", 0.55f, call_node);
                }
                const CBMRegisteredFunc *f = ts_lookup_method_for_call(ctx, recv, mname, args);

                // One record per member call carrying the whole decision, so a failure can
                // be attributed without re-running: the receiver's syntax, the type it
                // evaluated to, whether a type argument was supplied at the call site, and
                // the outcome. Separating "receiver type unresolved" from "receiver fine,
                // method not found on it" is the distinction the single legacy
                // `method_not_in_registry` reason cannot express, and it is what decides
                // which half of the resolver to look at.
                if (cbm_log_get_level() <= CBM_LOG_DEBUG) {
                    bool recv_named = recv && recv->kind == CBM_TYPE_NAMED;
                    TSNode targs = ts_node_child_by_field_name(call_node, "type_arguments",
                                                               TS_LSP_FIELD_LEN("type_arguments"));
                    cbm_log_debug(
                        "ts.resolve.member", "method", mname, "recv_kind", ts_node_type(obj),
                        "recv_type",
                        (recv_named && recv->data.named.qualified_name)
                            ? recv->data.named.qualified_name
                            : (recv ? "<not-a-named-type>" : "<null>"),
                        "type_args", ts_node_is_null(targs) ? "no" : "yes", "outcome",
                        f ? "resolved" : (recv_named ? "method_not_found_on_type"
                                                     : "receiver_type_unresolved"),
                        "caller", ctx->enclosing_func_qn ? ctx->enclosing_func_qn : "?");
                }

                if (f) {
                    ts_emit_func_call_at(ctx, f, "lsp_ts_method", 0.95f, call_node);
                    return;
                }
                /* `for (const s of SECTIONS) s.predicate()`: the literal's key names a
                 * function (ts_held_function_type). The written name is the key, not
                 * the function's, so it joins as a rename does. A list of literals has
                 * its first element's type: one of the functions the call can reach. */
                const CBMType *held = lookup_member_type(ctx, recv, mname);
                if (held && held->kind == CBM_TYPE_FUNC && held->data.func.origin_qn &&
                    !ts_held_key_replaced(ctx, call_node, obj, mname)) {
                    const CBMRegisteredFunc *hf =
                        cbm_registry_lookup_func(ctx->registry, held->data.func.origin_qn);
                    if (hf) {
                        ts_emit_import_call_at(ctx, hf, mname, "lsp_ts_method", 0.95f,
                                               call_node);
                        return;
                    }
                }
                // A container lookup (`moduleRef.get(Svc)`) calls the container, which
                // lives in a package the index does not read. Reported as leaving the
                // project, so no name-only fallback binds it to a same-named project
                // `get` -- a test's `useValue: { get: ... }` stub, measured 7 times on a
                // NestJS backend.
                if (ts_di_container_get(ctx, fn, args)) {
                    ts_emit_resolved_call_at(
                        ctx, cbm_arena_sprintf(ctx->arena, "di_container.%s", mname),
                        "lsp_ts_stdlib", 0.95f, call_node);
                    return;
                }
                // The receiver's type is known and the method is not on it: say so in a
                // sub-floor row (never an edge, 0.55 < the pipeline's floor). The pipeline
                // reads it to refuse a same-file or short-name match when the project has
                // no type of that name -- `client.start()` on a package class, `seen.has()`
                // on a Map. PHP's php_method_typed_unindexed twin.
                if (recv && recv->kind == CBM_TYPE_NAMED &&
                    recv->data.named.qualified_name && recv->data.named.qualified_name[0]) {
                    ts_emit_resolved_call_at(
                        ctx,
                        cbm_arena_sprintf(ctx->arena, "%s.%s", recv->data.named.qualified_name,
                                          mname),
                        "lsp_ts_method_typed_unindexed", 0.55f, call_node);
                }
                /* `Notification.requestPermission()` on a runtime global this file never
                 * declares or imports: never this module's same-named function (an object
                 * literal's `requestPermission`), whatever other files call a type. Not in
                 * a file whose `declare global` declares that member: its own
                 * `Window.gtag` is what `window.gtag()` calls, so that file gets a
                 * `lsp_ts_augmented_global` row instead, which keeps the same_module
                 * match past the builtin-global receiver gate
                 * (cbm_pipeline_ts_augmented_global). Both rows are sub-floor. */
                if (node_kind_is(obj, "identifier")) {
                    char *root = node_text(ctx, obj);
                    if (root && ts_runtime_global_name(root) &&
                        ts_name_undeclared_here(ctx, call_node, root))
                        ts_emit_resolved_call_at(
                            ctx, cbm_arena_sprintf(ctx->arena, "%s.%s", root, mname),
                            ts_source_augments_global(ctx, call_node, root, mname)
                                ? "lsp_ts_augmented_global"
                                : "lsp_ts_not_module_decl",
                            0.55f, call_node);
                }
                /* `const res = await handler(req); res.json()` beside
                 * `handler({ json: async () => body })`: nothing says what the call
                 * returned, and a literal handed INTO a call is no literal it gives back
                 * (cbm_pipeline_ts_opaque_receiver). A key of a returned literal stays a
                 * name match: `get().update()` in a store, `h.write()` after `vi.hoisted`.
                 * Sub-floor, never an edge. */
                if (recv == &ts_opaque_call_result &&
                    ts_name_only_keys_argument_literals(ctx, call_node, mname))
                    ts_emit_resolved_call_at(ctx, mname, "lsp_ts_opaque_receiver", 0.55f,
                                             call_node);
                ts_emit_unresolved_call_at(ctx, mname, "method_not_in_registry", call_node);
            }
        }
        return;
    }

    // identifier: free function call.
    if (strcmp(fk, "identifier") == 0) {
        char *name = node_text(ctx, fn);
        if (!name)
            return;
        const CBMScope *owner = ts_scope_binding_owner(ctx->current_scope, name);
        bool is_param = owner && ts_name_is_enclosing_param(ctx, call_node, name);
        /* `function inner() { function fn() {} fn(); }` under an outer `const { fn } = ...`:
         * a nested declaration binds in no scope, and it is the nearer name. It goes on as
         * a free function. */
        bool nested = !is_param && ts_nested_decl_shadows(ctx, call_node, name, owner);
        if (owner && !nested) {
            /* A parameter holds whatever the caller passed: never this module's
             * same-named declaration (a const nested in another function, named at
             * module level). A sub-floor row (0.55 < the floor) tells the call passes
             * (cbm_pipeline_ts_not_module_decl). */
            if (is_param) {
                ts_emit_resolved_call_at(ctx, name, "lsp_ts_not_module_decl", 0.55f,
                                         call_node);
                return;
            }
            /* A name assigned again need not hold what it was declared with. */
            bool assigned = ts_name_assigned(ctx, call_node, name);
            const CBMRegisteredFunc *bound = assigned ? NULL : ts_bound_function(ctx, name);
            const char *member = assigned ? NULL : ts_bound_module_member(ctx, name);
            if (bound)
                ts_emit_import_call_at(ctx, bound, name, "lsp_ts_dynamic_import", 0.95f,
                                       call_node);
            else if (member)
                ts_emit_module_member(ctx, member, call_node);
            /* `const helper = other` in a function beside a module-level `helper`: the
             * local name, never the module's. A root binding IS the module's own. */
            else if (owner->parent) {
                /* `for (const run of list) run()` under a nested `function run()`: the
                 * loop's run, never the helper the module's name stands for. */
                int helper = ts_local_helper_state(ctx, call_node, name);
                if (helper < 0 || (helper == 0 && ts_module_declares(ctx, call_node, name)))
                    ts_emit_resolved_call_at(ctx, name, "lsp_ts_not_module_decl", 0.55f,
                                             call_node);
            }
            return;
        }

        // Module-local function: ordered argument types first, then arity. Not for an
        // imported name: a module cannot declare a name it also imports, so a same-file
        // match is a literal's property or a function nested elsewhere (`lookup(host)`
        // under `import { lookup } from "node:dns/promises"`, onto a `lookup:` option).
        if (ctx->module_qn) {
            const CBMRegisteredFunc *f = ts_lookup_symbol_for_call(ctx, ctx->module_qn, name, args);
            if (f && !ts_source_imports_name(ctx, call_node, name)) {
                ts_emit_func_call_at(ctx, f, "lsp_ts_local", 0.95f, call_node);
                return;
            }
        }
        // Imported default/named function.
        for (int i = ts_import_first(ctx, name); i >= 0; i = ts_import_next(ctx, name, i)) {
            const char *lname = ctx->import_local_names ? ctx->import_local_names[i] : NULL;
            const char *mqn = ctx->import_module_qns ? ctx->import_module_qns[i] : NULL;
            if (lname && mqn && strcmp(lname, name) == 0) {
                const char *member = ts_import_export_name(ctx, name);
                const CBMRegisteredFunc *f = ts_lookup_symbol_for_call(ctx, mqn, member, args);
                if (!f && ts_import_symbol_qn(ctx, mqn, name) == mqn) {
                    /* `import { A as name }`: the value is A itself. */
                    f = cbm_registry_lookup_func(ctx->registry, mqn);
                }
                if (f) {
                    ts_emit_import_call_at(ctx, f, name, "lsp_ts_import", 0.95f, call_node);
                    return;
                }
                // Fall through to qualified_name fallback.
                /* The written name: coverage joins the row to its call on the leaf. */
                const char *qn = cbm_arena_sprintf(ctx->arena, "%s.%s", mqn, name);
                ts_emit_unresolved_call_at(ctx, qn, "import_symbol_not_in_registry", call_node);
                return;
            }
        }
        ts_emit_unresolved_call_at(ctx, name, "func_not_in_registry", call_node);
        return;
    }

    // Every other callee shape reaches here and emits nothing — no edge and no unresolved
    // record — so it is absent from the graph rather than present-and-wrong. That is the
    // dangerous direction to fail in: an absent edge reads as "nothing calls this".
    //
    // Deliberately a debug trace and NOT an unresolved record: the kinds that land here
    // include ordinary shapes (`f()()`, `a[i]()`, `(f)()`, `a!.b()`) whose volume would
    // swamp the reason histogram and change edge counts the contract tests assert on.
    // Naming a kind and handling it — as ts_call_callee does for `await_expression` — is the
    // way to retire one, not widening a catch-all.
    if (cbm_log_get_level() <= CBM_LOG_DEBUG) {
        cbm_log_debug("ts.resolve.unhandled_callee", "kind", fk, "caller",
                      ctx->enclosing_func_qn ? ctx->enclosing_func_qn : "?");
    }
}

/* What a value is once its `as const`, `satisfies T` or parentheses are off. */
static TSNode ts_strip_value_wrappers(TSNode v) {
    while (!ts_node_is_null(v) &&
           (node_kind_is(v, "as_expression") || node_kind_is(v, "satisfies_expression") ||
            node_kind_is(v, "parenthesized_expression"))) {
        v = ts_node_named_child(v, 0);
    }
    return v;
}

/* The value of a module-level `const name = ...` of this file, or a null node. */
static TSNode ts_module_const_value(TSLSPContext *ctx, TSNode from, const char *name) {
    TSNode root = from;
    for (TSNode up = ts_node_parent(root); !ts_node_is_null(up); up = ts_node_parent(up))
        root = up;
    uint32_t n = 0;
    TSNode *kids = collect_children(ctx->arena, root, &n);
    for (uint32_t i = 0; kids && i < n; i++) {
        TSNode stmt = kids[i];
        if (node_kind_is(stmt, "export_statement"))
            stmt = ts_node_child_by_field_name(stmt, "declaration",
                                               TS_LSP_FIELD_LEN("declaration"));
        if (ts_node_is_null(stmt) || !node_kind_is(stmt, "lexical_declaration"))
            continue;
        uint32_t dc = ts_node_named_child_count(stmt);
        for (uint32_t j = 0; j < dc; j++) {
            TSNode d = ts_node_named_child(stmt, j);
            if (!node_kind_is(d, "variable_declarator"))
                continue;
            TSNode nm = ts_node_child_by_field_name(d, "name", TS_LSP_FIELD_LEN("name"));
            char *text = node_kind_is(nm, "identifier") ? node_text(ctx, nm) : NULL;
            if (text && strcmp(text, name) == 0)
                return ts_node_child_by_field_name(d, "value", TS_LSP_FIELD_LEN("value"));
        }
    }
    return (TSNode){0};
}

/* One cell of a `.each` table. A namespace import is the module itself, which an
 * expression's type does not say. */
static const CBMType *ts_each_cell_type(TSLSPContext *ctx, TSNode cell) {
    cell = ts_strip_value_wrappers(cell);
    char *name = node_kind_is(cell, "identifier") ? node_text(ctx, cell) : NULL;
    if (name && ctx->cross_file_mode && !ts_scope_has_binding(ctx->current_scope, name) &&
        ts_is_namespace_import(ctx, name)) {
        for (int i = 0; i < ctx->import_count; i++) {
            const char *local = ctx->import_local_names ? ctx->import_local_names[i] : NULL;
            const char *mqn = ctx->import_module_qns ? ctx->import_module_qns[i] : NULL;
            if (local && mqn && strcmp(local, name) == 0)
                return cbm_type_module(ctx->arena, mqn);
        }
    }
    return ts_eval_expr_type(ctx, cell);
}

/* `describe.each(TABLE)("name %s", (label, mod) => ...)`, and the same for `it` and `test`,
 * with any `.only` or `.skip` between: the signature of the call the table returns, whose
 * callback takes one row's cells. Vitest and Jest spread a row that is a list, so each cell
 * is a parameter; any other row is the one parameter. The first row stands for the rest, as
 * a list literal's first element does (ts_eval_expr_type). A comment is no row and no cell,
 * and no cell has a known place after a spread or a hole (index v71). NULL for any other
 * callee, and for a table this file does not spell. */
static const CBMType *ts_test_each_signature(TSLSPContext *ctx, TSNode fn) {
    enum { TS_EACH_MAX_CELLS = 8 };
    if (!node_kind_is(fn, "call_expression"))
        return NULL;
    TSNode callee = ts_call_callee(fn, NULL);
    if (ts_node_is_null(callee) || !node_kind_is(callee, "member_expression"))
        return NULL;
    TSNode prop = ts_node_child_by_field_name(callee, "property", TS_LSP_FIELD_LEN("property"));
    char *pname = ts_node_is_null(prop) ? NULL : node_text(ctx, prop);
    if (!pname || strcmp(pname, "each") != 0)
        return NULL;
    TSNode owner = callee;
    while (node_kind_is(owner, "member_expression"))
        owner = ts_node_child_by_field_name(owner, "object", TS_LSP_FIELD_LEN("object"));
    char *oname = node_kind_is(owner, "identifier") ? node_text(ctx, owner) : NULL;
    if (!oname || (strcmp(oname, "describe") != 0 && strcmp(oname, "it") != 0 &&
                   strcmp(oname, "test") != 0))
        return NULL;
    TSNode targs = ts_node_child_by_field_name(fn, "arguments", TS_LSP_FIELD_LEN("arguments"));
    TSNode table = ts_node_is_null(targs) ? targs : ts_node_named_child(targs, 0);
    table = ts_strip_value_wrappers(table);
    if (!ts_node_is_null(table) && node_kind_is(table, "identifier")) {
        char *tname = node_text(ctx, table);
        const CBMScope *owner_scope =
            tname ? ts_scope_binding_owner(ctx->current_scope, tname) : NULL;
        if (tname && (!owner_scope || !owner_scope->parent))
            table = ts_strip_value_wrappers(ts_module_const_value(ctx, fn, tname));
    }
    if (ts_node_is_null(table) || !node_kind_is(table, "array"))
        return NULL;
    TSNode row = {0};
    uint32_t rows = ts_node_named_child_count(table);
    for (uint32_t i = 0; i < rows && ts_node_is_null(row); i++) {
        TSNode c = ts_node_named_child(table, i);
        if (!ts_node_is_extra(c))
            row = c;
    }
    row = ts_strip_value_wrappers(row);
    if (ts_node_is_null(row) || node_kind_is(row, "spread_element"))
        return NULL;
    const CBMType *cells[TS_EACH_MAX_CELLS + 1] = {0};
    if (node_kind_is(row, "array")) {
        /* The children with the commas: `[` first, `]` last. */
        uint32_t cc = ts_node_child_count(row);
        int placed = 0;
        bool filled = false;
        for (uint32_t i = 1; i + 1 < cc && placed < TS_EACH_MAX_CELLS; i++) {
            TSNode c = ts_node_child(row, i);
            if (ts_node_is_extra(c))
                continue;
            if (!ts_node_is_named(c)) {
                if (!filled)
                    break;
                filled = false;
                continue;
            }
            if (filled || node_kind_is(c, "spread_element"))
                break;
            cells[placed++] = ts_each_cell_type(ctx, c);
            filled = true;
        }
    } else {
        cells[0] = ts_each_cell_type(ctx, row);
    }
    if (!cells[0])
        return NULL;
    const CBMType *callback = cbm_type_func(ctx->arena, NULL, cells, NULL);
    const CBMType *params[3] = {cbm_type_unknown(), callback, NULL};
    return cbm_type_func(ctx->arena, NULL, params, NULL);
}

/* Bind a function's parameters in the current scope to the types `expected` states, each
 * parameter's own annotation winning. */
static void ts_bind_callback_params(TSLSPContext *ctx, TSNode arrow, const CBMType *expected) {
    // Tree-sitter typescript shapes for arrow functions:
    //   `(x, y) => body`  → parameters: formal_parameters
    //   `x => body`       → parameter: identifier (singular field)
    TSNode params =
        ts_node_child_by_field_name(arrow, "parameters", TS_LSP_FIELD_LEN("parameters"));
    TSNode bare_param =
        ts_node_child_by_field_name(arrow, "parameter", TS_LSP_FIELD_LEN("parameter"));
    int idx = 0;
    if (!ts_node_is_null(bare_param)) {
        // Single bare param: `x => ...`.
        const char *pk = ts_node_type(bare_param);
        if (strcmp(pk, "identifier") == 0) {
            char *nm = node_text(ctx, bare_param);
            const CBMType *pt =
                (expected->data.func.param_types && expected->data.func.param_types[0])
                    ? expected->data.func.param_types[0]
                    : cbm_type_unknown();
            if (nm)
                cbm_scope_bind(ctx->current_scope, nm, pt);
        }
    } else if (!ts_node_is_null(params)) {
        uint32_t pc = ts_node_named_child_count(params);
        for (uint32_t i = 0; i < pc; i++) {
            TSNode p = ts_node_named_child(params, i);
            if (ts_node_is_null(p))
                continue;
            /* `function (this: Ctx, p) {...}`: `this` takes no argument. */
            if (node_kind_is(ts_node_child_by_field_name(p, "pattern", TS_LSP_FIELD_LEN("pattern")),
                             "this"))
                continue;
            const char *pk = ts_node_type(p);
            const char *pname = NULL;
            const CBMType *expected_pt =
                (expected->data.func.param_types && expected->data.func.param_types[idx])
                    ? expected->data.func.param_types[idx]
                    : NULL;

            if (strcmp(pk, "identifier") == 0) {
                pname = node_text(ctx, p);
            } else {
                // required_parameter / optional_parameter — extract pattern.
                TSNode pp = ts_node_child_by_field_name(p, "pattern", TS_LSP_FIELD_LEN("pattern"));
                if (ts_node_is_null(pp)) {
                    pp = ts_node_child_by_field_name(p, "name", TS_LSP_FIELD_LEN("name"));
                }
                if (!ts_node_is_null(pp) && strcmp(ts_node_type(pp), "identifier") == 0) {
                    pname = node_text(ctx, pp);
                }
                // If the param has its own annotation, use that. Otherwise use expected.
                TSNode tann = ts_node_child_by_field_name(p, "type", TS_LSP_FIELD_LEN("type"));
                if (!ts_node_is_null(tann)) {
                    TSNode tch = (strcmp(ts_node_type(tann), "type_annotation") == 0)
                                     ? ts_node_named_child(tann, 0)
                                     : tann;
                    if (!ts_node_is_null(tch)) {
                        const CBMType *annotated = ts_parse_type_node(ctx, tch);
                        if (!cbm_type_is_unknown(annotated)) {
                            expected_pt = annotated;
                        }
                    }
                }
                /* `rows.forEach(({ guard }) => ...)`: each destructured name is its
                 * member of the parameter's type (index v61). A pattern with no type,
                 * or an array one, still declares its names. */
                if (expected_pt && node_kind_is(pp, "object_pattern"))
                    ts_bind_object_pattern_typed(ctx, pp, expected_pt);
                else if (!ts_node_is_null(pp) && !pname)
                    ts_bind_pattern_unknown(ctx, pp, 0);
            }
            if (pname) {
                cbm_scope_bind(ctx->current_scope, pname,
                               expected_pt ? expected_pt : cbm_type_unknown());
            }
            idx++;
        }
    }
}

// Process an arrow_function or function_expression as a callback whose param types are
// contextually typed by the enclosing call (e.g. `arr.map(x => x.length)` — `x` should
// be bound to `arr`'s element type via Array<T>.map's `(x: T) => U` signature). The
// caller passes `expected` = the FUNC type the callback must conform to.
static void process_callback_arrow(TSLSPContext *ctx, TSNode arrow, const CBMType *expected) {
    if (ts_node_is_null(arrow) || !expected || expected->kind != CBM_TYPE_FUNC)
        return;

    CBMScope *saved = ctx->current_scope;
    ctx->current_scope = cbm_scope_push(ctx->arena, saved);
    ts_bind_callback_params(ctx, arrow, expected);

    /* `forEach(function each(n) {...})`: a named callback is its own caller, as the
     * extractor names it (ts_fn_expr_caller_qn); an arrow or anonymous one is not. */
    const char *saved_func = ctx->enclosing_func_qn;
    const char *own_qn = ts_fn_expr_caller_qn(ctx, arrow);
    if (own_qn)
        ctx->enclosing_func_qn = own_qn;

    TSNode body = ts_node_child_by_field_name(arrow, "body", TS_LSP_FIELD_LEN("body"));
    if (!ts_node_is_null(body)) {
        if (strcmp(ts_node_type(body), "statement_block") == 0) {
            TSTreeCursor cursor = ts_tree_cursor_new(body);
            if (ts_tree_cursor_goto_first_child(&cursor)) {
                do {
                    process_node(ctx, ts_tree_cursor_current_node(&cursor));
                } while (ts_tree_cursor_goto_next_sibling(&cursor));
            }
            ts_tree_cursor_delete(&cursor);
        } else {
            process_node(ctx, body);
        }
    }

    ctx->enclosing_func_qn = saved_func;
    ctx->current_scope = saved;
}

// Try to extract a narrowing fact from an `if`-condition: `x instanceof Foo`,
// `typeof x === 'string'`, or `x.kind === 'lit'` (discriminated union).
// On success: writes the narrowed variable name and target type, plus whether the
// match polarity is `==` (true → consequence) or `!=` (true → alternative).
// Returns true if narrowing applies.
static bool extract_narrowing(TSLSPContext *ctx, TSNode condition, const char **out_var,
                              const CBMType **out_type, bool *out_inverted) {
    *out_var = NULL;
    *out_type = NULL;
    *out_inverted = false;
    if (ts_node_is_null(condition))
        return false;

    // Strip outer parens if any.
    while (!ts_node_is_null(condition) &&
           strcmp(ts_node_type(condition), "parenthesized_expression") == 0) {
        condition = ts_node_named_child(condition, 0);
    }
    if (ts_node_is_null(condition))
        return false;
    const char *k = ts_node_type(condition);

    // `x instanceof Foo`: binary_expression with operator "instanceof".
    if (strcmp(k, "binary_expression") == 0) {
        TSNode op =
            ts_node_child_by_field_name(condition, "operator", TS_LSP_FIELD_LEN("operator"));
        char *opt = ts_node_is_null(op) ? NULL : node_text(ctx, op);
        TSNode left = ts_node_child_by_field_name(condition, "left", TS_LSP_FIELD_LEN("left"));
        TSNode right = ts_node_child_by_field_name(condition, "right", TS_LSP_FIELD_LEN("right"));

        if (opt && strcmp(opt, "instanceof") == 0 && !ts_node_is_null(left) &&
            !ts_node_is_null(right) && strcmp(ts_node_type(left), "identifier") == 0 &&
            strcmp(ts_node_type(right), "identifier") == 0) {
            *out_var = node_text(ctx, left);
            char *class_name = node_text(ctx, right);
            if (class_name) {
                *out_type = parse_ts_type_text(ctx->arena, class_name, ctx->module_qn);
                *out_type = resolve_type_with_imports(ctx, *out_type);
            }
            return *out_var && *out_type;
        }

        // `typeof x === 'string'` / `typeof x !== 'number'`
        if (opt &&
            (strcmp(opt, "===") == 0 || strcmp(opt, "==") == 0 || strcmp(opt, "!==") == 0 ||
             strcmp(opt, "!=") == 0) &&
            !ts_node_is_null(left) && !ts_node_is_null(right)) {
            bool inverted = (strcmp(opt, "!==") == 0 || strcmp(opt, "!=") == 0);

            // typeof x === 'string'
            if (strcmp(ts_node_type(left), "unary_expression") == 0) {
                TSNode op2 =
                    ts_node_child_by_field_name(left, "operator", TS_LSP_FIELD_LEN("operator"));
                char *opt2 = ts_node_is_null(op2) ? NULL : node_text(ctx, op2);
                TSNode arg =
                    ts_node_child_by_field_name(left, "argument", TS_LSP_FIELD_LEN("argument"));
                if (opt2 && strcmp(opt2, "typeof") == 0 && !ts_node_is_null(arg) &&
                    strcmp(ts_node_type(arg), "identifier") == 0 &&
                    strcmp(ts_node_type(right), "string") == 0) {
                    *out_var = node_text(ctx, arg);
                    char *lit = node_text(ctx, right);
                    if (lit) {
                        // Strip surrounding quotes.
                        size_t ll = strlen(lit);
                        if (ll >= 2 && (lit[0] == '"' || lit[0] == '\'') && lit[ll - 1] == lit[0]) {
                            lit[ll - 1] = '\0';
                            lit++;
                        }
                        *out_type = cbm_type_builtin(ctx->arena, lit);
                    }
                    *out_inverted = inverted;
                    return *out_var && *out_type;
                }
            }
        }
    }

    return false;
}

// Look up a union member that satisfies a discriminant: when narrowed via `x.kind ===
// 'foo'`, find the member of x's type whose `kind` property is the literal 'foo'.
// Returns NULL if no match. Pragmatic v1: only handles `member_expression === string`.
static const CBMType *narrow_discriminated_union(TSLSPContext *ctx, TSNode condition,
                                                 const char **out_var) {
    *out_var = NULL;
    if (ts_node_is_null(condition))
        return NULL;
    while (!ts_node_is_null(condition) &&
           strcmp(ts_node_type(condition), "parenthesized_expression") == 0) {
        condition = ts_node_named_child(condition, 0);
    }
    if (ts_node_is_null(condition))
        return NULL;
    if (strcmp(ts_node_type(condition), "binary_expression") != 0)
        return NULL;

    TSNode op = ts_node_child_by_field_name(condition, "operator", TS_LSP_FIELD_LEN("operator"));
    char *opt = ts_node_is_null(op) ? NULL : node_text(ctx, op);
    if (!opt || (strcmp(opt, "===") != 0 && strcmp(opt, "==") != 0))
        return NULL;

    TSNode left = ts_node_child_by_field_name(condition, "left", TS_LSP_FIELD_LEN("left"));
    TSNode right = ts_node_child_by_field_name(condition, "right", TS_LSP_FIELD_LEN("right"));
    if (ts_node_is_null(left) || ts_node_is_null(right))
        return NULL;

    // left = `x.kind`, right = string literal.
    if (strcmp(ts_node_type(left), "member_expression") != 0 ||
        strcmp(ts_node_type(right), "string") != 0)
        return NULL;

    TSNode obj = ts_node_child_by_field_name(left, "object", TS_LSP_FIELD_LEN("object"));
    TSNode prop = ts_node_child_by_field_name(left, "property", TS_LSP_FIELD_LEN("property"));
    if (ts_node_is_null(obj) || strcmp(ts_node_type(obj), "identifier") != 0)
        return NULL;
    if (ts_node_is_null(prop))
        return NULL;
    char *var_name = node_text(ctx, obj);
    char *prop_name = node_text(ctx, prop);
    char *lit = node_text(ctx, right);
    if (!var_name || !prop_name || !lit)
        return NULL;
    size_t ll = strlen(lit);
    if (ll >= 2 && (lit[0] == '"' || lit[0] == '\'') && lit[ll - 1] == lit[0]) {
        lit[ll - 1] = '\0';
        lit++;
    }

    const CBMType *var_type = cbm_scope_lookup(ctx->current_scope, var_name);
    if (!var_type || var_type->kind != CBM_TYPE_UNION)
        return NULL;
    if (!var_type->data.union_type.members)
        return NULL;

    for (int i = 0; i < var_type->data.union_type.count; i++) {
        const CBMType *m = var_type->data.union_type.members[i];
        if (!m || m->kind != CBM_TYPE_NAMED)
            continue;
        const CBMRegisteredType *rt =
            cbm_registry_lookup_type(ctx->registry, m->data.named.qualified_name);
        if (!rt || !rt->field_names || !rt->field_types)
            continue;
        for (int j = 0; rt->field_names[j]; j++) {
            if (strcmp(rt->field_names[j], prop_name) != 0)
                continue;
            const CBMType *ft = rt->field_types[j];
            if (!ft)
                continue;
            // Discriminant fields are typically string-literal types (`'circle'`) or
            // the BUILTIN("string") fallback. For BUILTIN fallback we can't narrow
            // precisely, so skip unless the parsed text matches our literal.
            if (ft->kind == CBM_TYPE_TS_LITERAL && ft->data.literal_ts.value &&
                strcmp(ft->data.literal_ts.value, lit) == 0) {
                *out_var = var_name;
                return m;
            }
            // Some interfaces declare `kind: 'circle'` as NAMED("'circle'") via
            // text fall-through; handle that too.
            if (ft->kind == CBM_TYPE_NAMED && ft->data.named.qualified_name) {
                const char *qn = ft->data.named.qualified_name;
                size_t qnl = strlen(qn);
                if (qnl >= 2 && (qn[0] == '\'' || qn[0] == '"') && qn[qnl - 1] == qn[0]) {
                    if (strncmp(qn + 1, lit, qnl - 2) == 0 && strlen(lit) == qnl - 2) {
                        *out_var = var_name;
                        return m;
                    }
                }
            }
        }
    }
    return NULL;
}

// Resolve a JSX element opening — emits a resolved call edge for component invocations.
// `<Foo prop={x}/>` and `<Foo>...</Foo>` both invoke the component as a function.
// Lowercase first letter is treated as a JSX intrinsic (HTML element) and ignored.
static void resolve_jsx_element(TSLSPContext *ctx, TSNode element_node) {
    if (!ctx->jsx_mode)
        return;
    // The element's first named child is the opening element (or self-closing).
    const char *kind = ts_node_type(element_node);
    TSNode tag = element_node;
    if (strcmp(kind, "jsx_element") == 0) {
        TSNode opening = ts_node_named_child(element_node, 0);
        if (!ts_node_is_null(opening))
            tag = opening;
    }

    // Get the name from the opening / self_closing element. Field is "name".
    TSNode name_node = ts_node_child_by_field_name(tag, "name", TS_LSP_FIELD_LEN("name"));
    if (ts_node_is_null(name_node))
        return;
    char *tag_name = node_text(ctx, name_node);
    if (!tag_name || !tag_name[0])
        return;
    // Lowercase first → intrinsic (HTML element). Skip emission.
    if (tag_name[0] >= 'a' && tag_name[0] <= 'z')
        return;

    /* Parameters and locals own the JSX identifier before module/import
     * symbols.  They may still be callable at runtime, but without a graph
     * node for that lexical value we must fail closed instead of redirecting
     * the tag to a same-named component definition. */
    /* A binding owned by the ROOT scope is a module-level declaration (pass 1
     * binds top-level consts there): `const Card = () => ...` used as
     * `<Card/>` in its own file is the module's own `module.Card`, so it falls
     * through to the same-module lookup below. Any inner binding still fails
     * closed. */
    const CBMScope *tag_owner = ts_scope_binding_owner(ctx->current_scope, tag_name);
    /* A name out of `await import()`: the module's, as for a bare call. A literal's key
     * (`const Icon = item.icon`) stays out: it names one function of a list. */
    /* A nested `function Tag()` nearer than the binding is what the tag reads, as for a
     * bare call: the same-module lookup below names it. */
    bool tag_param = tag_owner && ts_name_is_enclosing_param(ctx, tag, tag_name);
    bool tag_nested = tag_owner && !tag_param &&
                      ts_nested_decl_shadows(ctx, tag, tag_name, tag_owner);
    if (tag_owner && !tag_param && !tag_nested) {
        bool assigned = ts_name_assigned(ctx, tag, tag_name);
        const CBMType *held = assigned ? NULL : cbm_scope_lookup(ctx->current_scope, tag_name);
        const CBMRegisteredFunc *bound = held && held->kind == CBM_TYPE_FUNC &&
                                                 held->data.func.module_member
                                             ? ts_bound_function(ctx, tag_name)
                                             : NULL;
        if (bound) {
            ts_emit_import_call_at(ctx, bound, tag_name, "lsp_ts_jsx_import", 0.95f, tag);
            return;
        }
        const char *member = assigned ? NULL : ts_bound_module_member(ctx, tag_name);
        if (member) {
            ts_emit_module_member(ctx, member, tag);
            return;
        }
    }
    if (tag_owner && tag_owner->parent && !tag_nested)
        return;

    // Resolve as a free-function/component call.
    if (ctx->module_qn) {
        const CBMRegisteredFunc *f =
            cbm_registry_lookup_symbol(ctx->registry, ctx->module_qn, tag_name);
        if (f) {
            ts_emit_func_call_at(ctx, f, "lsp_ts_jsx", 0.95f, tag);
            return;
        }
    }
    // Try imports.
    for (int i = ts_import_first(ctx, tag_name); i >= 0; i = ts_import_next(ctx, tag_name, i)) {
        const char *lname = ctx->import_local_names ? ctx->import_local_names[i] : NULL;
        const char *mqn = ctx->import_module_qns ? ctx->import_module_qns[i] : NULL;
        if (lname && mqn && strcmp(lname, tag_name) == 0) {
            /* A relative module path ("./widget") is unresolved at the per-file
             * stage — it is the raw specifier, not a module QN, so "./widget.Widget"
             * matches no node and (winning the join on equal confidence) would drop
             * the edge. The cross-file pass re-runs with the path resolved to the
             * real module QN and emits the correct resolution, so skip the per-file
             * emission for relative specifiers and let that one stand. */
            if (mqn[0] == '.') {
                ts_emit_unresolved_call_at(ctx, tag_name, "jsx_import_unresolved_path", tag);
                return;
            }
            /* The import establishes lexical ownership, but a raw package or
             * tsconfig-alias specifier is not a semantic target.  Require the
             * current (per-file or cross-file overlay) registry to materialize
             * the exact component before emitting CALLS.  An unresolved
             * per-file row deliberately keeps the file eligible for the
             * cross-file pass, where resolved import QNs and project defs are
             * available. */
            const char *member = ts_import_export_name(ctx, tag_name);
            const char *symbol_qn = ts_import_symbol_qn(ctx, mqn, member);
            const CBMRegisteredFunc *f =
                symbol_qn ? cbm_registry_lookup_func(ctx->registry, symbol_qn) : NULL;
            if (f) {
                ts_emit_import_call_at(ctx, f, tag_name, "lsp_ts_jsx_import", 0.95f, tag);
                return;
            }
            /* A component that is only another name for a library part
             * (`export const Dialog = DialogPrimitive.Root`) is a Variable,
             * and an unannotated Variable is not in the registry, so nothing
             * above matches it. The cross-file pass has the real module QN:
             * name the symbol anyway. The pipeline joins it only when a node
             * of that QN exists (cbm_pipeline_lsp_target_node), and otherwise
             * falls back to the registry exactly as for no row at all, so a
             * package import is unchanged. Not in the per-file pass: there
             * `mqn` is the raw specifier, and a second resolved row at this
             * site would make the join ambiguous. Only for an import that
             * binds the tag under its own exported name: a renamed or default
             * import of a Variable keeps the module binding, and the module
             * plus the LOCAL name would name some other export. Or for one
             * whose value is the registered class itself: the cross-file
             * import map binds a default import of a class to that class
             * (cbm_pipeline_ts_import_definer). A default import of a
             * Variable stays the module, which is not a type, so it never
             * lands on the module node. */
            if (ctx->cross_file_mode && symbol_qn) {
                bool own = ts_import_binds_own_name(ctx, tag_name);
                bool is_value = strcmp(symbol_qn, mqn) == 0;
                bool value_is_type = is_value && cbm_registry_lookup_type(ctx->registry, mqn);
                if (own && is_value && !value_is_type) {
                    /* `Panel.tsx` exporting `const Panel`: for an unregistered
                     * Variable, ts_import_symbol_qn's module-named-like-the-name
                     * branch hands back the MODULE. The export is the module
                     * plus its own name. */
                    symbol_qn = cbm_arena_sprintf(ctx->arena, "%s.%s", mqn, tag_name);
                }
                if (symbol_qn && (own || value_is_type)) {
                    ts_emit_resolved_call_at(ctx, symbol_qn, "lsp_ts_jsx_alias", 0.9f, tag);
                    return;
                }
            }
            ts_emit_unresolved_call_at(ctx, tag_name, "jsx_component_not_in_registry", tag);
            return;
        }
    }
    /* The same alias declared in this file (`<DialogPortal/>` inside the
     * dialog module): no import and no registered function. An exported
     * const is not bound in the root scope at all, so this does not ask for
     * a binding; an inner binding already returned above, and the join keeps
     * the row only when the node `module.tag` exists. */
    if (ctx->cross_file_mode && ctx->module_qn) {
        ts_emit_resolved_call_at(ctx, cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, tag_name),
                                 "lsp_ts_jsx_alias", 0.9f, tag);
        return;
    }
    ts_emit_unresolved_call_at(ctx, tag_name, "jsx_component_not_in_registry", tag);
}

/* Namespace members need the same function boundary handling as top-level
 * declarations. Generic recursion can find their calls, but without setting
 * enclosing_func_qn it cannot attribute those calls to the namespace member. */
static void process_namespace_member(TSLSPContext *ctx, TSNode node) {
    if (!ctx || ts_node_is_null(node))
        return;

    const char *kind = ts_node_type(node);
    if (strcmp(kind, "export_statement") == 0) {
        uint32_t count = ts_node_named_child_count(node);
        for (uint32_t i = 0; i < count; i++)
            process_namespace_member(ctx, ts_node_named_child(node, i));
        return;
    }

    if (strcmp(kind, "function_declaration") == 0 && ctx->module_qn) {
        TSNode name = ts_node_child_by_field_name(node, "name", TS_LSP_FIELD_LEN("name"));
        if (!ts_node_is_null(name)) {
            char *function_name = node_text(ctx, name);
            if (function_name) {
                const char *function_qn =
                    cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, function_name);
                process_function_body(ctx, node, function_qn, NULL);
                return;
            }
        }
    }

    process_node(ctx, node);
}

/* Part of a field initializer that is not a function of its own: its calls are
 * the class's, with `this` bound to the class. */
static void process_under_class(TSLSPContext *ctx, TSNode node, const char *class_qn) {
    CBMScope *saved_scope = ctx->current_scope;
    const char *saved_func = ctx->enclosing_func_qn;
    const char *saved_class = ctx->enclosing_class_qn;
    ctx->current_scope = cbm_scope_push(ctx->arena, saved_scope);
    ctx->enclosing_func_qn = class_qn;
    ctx->enclosing_class_qn = class_qn;
    cbm_scope_bind(ctx->current_scope, "this", cbm_type_named(ctx->arena, class_qn));
    process_node(ctx, node);
    ctx->enclosing_class_qn = saved_class;
    ctx->enclosing_func_qn = saved_func;
    ctx->current_scope = saved_scope;
}

/* A class field initializer. The extractor credits the calls in a field's own
 * function value (`onEvent = () => ...`) to `Class.onEvent`, those in a member of
 * the field's object literal (`key = { search: (q) => this.hash(q) }`) to
 * `Class.key.search`, and every other call in an initializer to the class itself,
 * so walk each part under that caller. An arrow member's `this` is the class; a
 * shorthand method's (`key = { stamp() { ... } }`) is the object, typed
 * `Class.key`. Not walking fields at all left those calls to a name guess. */
static void process_class_field(TSLSPContext *ctx, TSNode field, const char *class_qn) {
    TSNode value = ts_node_child_by_field_name(field, "value", TS_LSP_FIELD_LEN("value"));
    if (ts_node_is_null(value))
        return;
    if (node_kind_is(value, "arrow_function") || node_kind_is(value, "function_expression")) {
        TSNode nm = ts_node_child_by_field_name(field, "name", TS_LSP_FIELD_LEN("name"));
        if (ts_node_is_null(nm)) /* JavaScript's field_definition */
            nm = ts_node_child_by_field_name(field, "property", TS_LSP_FIELD_LEN("property"));
        char *fname = ts_node_is_null(nm) ? NULL : node_text(ctx, nm);
        if (fname && fname[0]) {
            process_function_body(ctx, value, cbm_arena_sprintf(ctx->arena, "%s.%s", class_qn, fname),
                                  class_qn);
        }
        return;
    }
    if (!node_kind_is(value, "object")) {
        process_under_class(ctx, value, class_qn);
        return;
    }
    uint32_t on = ts_node_named_child_count(value);
    for (uint32_t oi = 0; oi < on; oi++) {
        TSNode member = ts_node_named_child(value, oi);
        TSNode fn = member;
        if (node_kind_is(member, "pair"))
            fn = ts_node_child_by_field_name(member, "value", TS_LSP_FIELD_LEN("value"));
        TSNode field_name;
        TSNode key_name;
        if (!ts_node_is_null(fn) && cbm_ts_field_object_member(fn, &field_name, &key_name)) {
            char *fld = node_text(ctx, field_name);
            char *key = node_text(ctx, key_name);
            if (fld && fld[0] && key && key[0]) {
                const char *obj_qn = cbm_arena_sprintf(ctx->arena, "%s.%s", class_qn, fld);
                process_function_body(ctx, fn, cbm_arena_sprintf(ctx->arena, "%s.%s", obj_qn, key),
                                      /* only an arrow keeps the class's `this` */
                                      node_kind_is(fn, "arrow_function") ? class_qn : obj_qn);
                continue;
            }
        }
        process_under_class(ctx, member, class_qn);
    }
}

/* `x => ...`: the lone parameter (field `parameter`, no `parameters` list) is bound
 * untyped, like `(x) => ...`, so a call `x()` in the body is the parameter and never
 * the module's same-named function. A contextually typed callback binds it with its
 * type in process_callback_arrow instead. */
static void ts_bind_lone_parameter(TSLSPContext *ctx, TSNode fn) {
    TSNode lone = ts_node_child_by_field_name(fn, "parameter", TS_LSP_FIELD_LEN("parameter"));
    if (node_kind_is(lone, "identifier")) {
        char *pn = node_text(ctx, lone);
        if (pn)
            cbm_scope_bind(ctx->current_scope, pn, cbm_type_unknown());
    }
}

/* The arrow (or function expression) a JSX attribute's value holds: `onChange={(v) =>
 * ...}`. A null node for any other value. */
static TSNode ts_jsx_attribute_arrow(TSNode attr) {
    TSNode none = {0};
    uint32_t n = ts_node_named_child_count(attr);
    for (uint32_t i = 0; i < n; i++) {
        TSNode c = ts_node_named_child(attr, i);
        if (!node_kind_is(c, "jsx_expression")) {
            continue;
        }
        TSNode v = ts_node_named_child_count(c) > 0 ? ts_node_named_child(c, 0) : none;
        if (node_kind_is(v, "arrow_function") || node_kind_is(v, "function_expression")) {
            return v;
        }
        return none;
    }
    return none;
}

/* What the member `name` of `owner` holds. A function-typed member of another file's
 * interface is registered as a Method, whose signature is what `owner.name(...)` would
 * call. The member's own type otherwise, NULL when nothing says. */
static const CBMType *ts_member_value_type(TSLSPContext *ctx, const CBMType *owner,
                                           const char *name) {
    const CBMType *pt = lookup_member_type(ctx, owner, name);
    pt = pt ? simplify_type(ctx, pt) : NULL;
    if (pt && pt->kind == CBM_TYPE_FUNC)
        return pt;
    const CBMRegisteredFunc *m = ts_lookup_method_for_call(ctx, owner, name, (TSNode){0});
    const CBMType *sig = m ? ts_method_signature_for_receiver(ctx, owner, m) : NULL;
    if (!sig && m)
        sig = m->signature;
    sig = sig ? simplify_type(ctx, sig) : NULL;
    return sig && sig->kind == CBM_TYPE_FUNC ? sig : pt;
}

/* The function type of the prop a JSX attribute sets, when its element is a component
 * function of this project whose first parameter (its props) is typed and declares that
 * prop as a function: `onChange` of `function LocationAutocomplete({ onChange }:
 * Props)`, with `Props.onChange: (value: string, place?: Place) => void`. NULL for an
 * intrinsic element, an unknown component, or any other prop. */
static const CBMType *ts_jsx_prop_callback_type(TSLSPContext *ctx, TSNode attr) {
    TSNode el = ts_node_parent(attr);
    if (ts_node_is_null(el) || (!node_kind_is(el, "jsx_opening_element") &&
                                !node_kind_is(el, "jsx_self_closing_element"))) {
        return NULL;
    }
    TSNode tag = ts_node_child_by_field_name(el, "name", TS_LSP_FIELD_LEN("name"));
    TSNode prop = ts_node_named_child_count(attr) > 0 ? ts_node_named_child(attr, 0) : (TSNode){0};
    if (!node_kind_is(tag, "identifier") || !node_kind_is(prop, "property_identifier")) {
        return NULL;
    }
    char *tname = node_text(ctx, tag);
    char *pname = node_text(ctx, prop);
    if (!tname || !pname || tname[0] < 'A' || tname[0] > 'Z') {
        return NULL;
    }
    /* The component's signature as a call `Comp(...)` would select it, so an imported
     * one is found by its module as well (type_of_identifier misses that here). */
    const CBMType *ft = ts_signature_for_call(ctx, tag, (TSNode){0});
    if (!ft || ft->kind != CBM_TYPE_FUNC || !ft->data.func.param_types ||
        !ft->data.func.param_types[0]) {
        ft = type_of_identifier(ctx, tname);
    }
    if (!ft || ft->kind != CBM_TYPE_FUNC || !ft->data.func.param_types ||
        !ft->data.func.param_types[0]) {
        return NULL;
    }
    const CBMType *props = resolve_type_with_imports(ctx, ft->data.func.param_types[0]);
    if (!props || cbm_type_is_unknown(props)) {
        return NULL;
    }
    const CBMType *pt = ts_member_value_type(ctx, props, pname);
    return pt && pt->kind == CBM_TYPE_FUNC ? pt : NULL;
}

enum { TS_CONTEXT_PARAMS_MAX = 15, TS_CONTEXT_DEPTH_MAX = 8 };

/* The function type `t` is, through aliases and `| null`, with its parameters read through
 * this file's imports (a type written inside a function type is not): what an unannotated
 * function declared to be a `t` conforms to. NULL when `t` is no function, or two kinds.
 * `foreign`: another file wrote `t`, so a global it names stays that global, whatever this
 * file declares under the name. */
static const CBMType *ts_context_func(TSLSPContext *ctx, const CBMType *t, bool foreign) {
    t = simplify_type(ctx, t);
    if (t && t->kind == CBM_TYPE_UNION) {
        const CBMType *only = NULL;
        for (int i = 0; i < t->data.union_type.count; i++) {
            const CBMType *m = simplify_type(ctx, t->data.union_type.members[i]);
            if (m && m->kind == CBM_TYPE_FUNC) {
                if (only)
                    return NULL;
                only = m;
            }
        }
        t = only;
    }
    if (!t || t->kind != CBM_TYPE_FUNC || !t->data.func.param_types)
        return NULL;
    const CBMType *params[TS_CONTEXT_PARAMS_MAX + 1] = {0};
    bool saved = ctx->keep_bare_names;
    ctx->keep_bare_names = foreign;
    for (int i = 0; i < TS_CONTEXT_PARAMS_MAX && t->data.func.param_types[i]; i++)
        params[i] = resolve_type_with_imports(ctx, t->data.func.param_types[i]);
    ctx->keep_bare_names = saved;
    return cbm_type_func(ctx->arena, NULL, params, NULL);
}

/* True when `t` names a type another module of the project wrote. */
static bool ts_type_written_elsewhere(TSLSPContext *ctx, const CBMType *t) {
    const char *qn = NULL;
    if (t && t->kind == CBM_TYPE_NAMED)
        qn = t->data.named.qualified_name;
    else if (t && t->kind == CBM_TYPE_TEMPLATE)
        qn = t->data.template_type.template_name;
    if (!qn || !ctx->module_qn || !strchr(qn, '.'))
        return false;
    size_t ml = strlen(ctx->module_qn);
    if (strncmp(qn, ctx->module_qn, ml) != 0 || qn[ml] != '.')
        return true;
    /* `v.ts` reading `v/o2.ts`: `<mod>.o2.Op2` starts with this module's QN and is still
     * another file's. A further dot is this file's only when the part before it is one of
     * this file's types (`T.field.member`, minted from an inline object). */
    const char *dot = strchr(qn + ml + 1, '.');
    return dot && !cbm_registry_lookup_type(ctx->registry,
                                            cbm_arena_strndup(ctx->arena, qn, (size_t)(dot - qn)));
}

/* The generic declarations of this file, name, type parameters and their defaults, read
 * once per file: a TS type's registration keeps no type parameter names. */
typedef struct {
    const char *name;
    const char **params;
    const CBMType **defaults; /* parallel to params; NULL where a parameter has none */
} TsGenericDecl;

struct TsGenericDecls {
    TsGenericDecl *items;
    int count;
};

/* Whether `text` mentions one of `names` as a whole identifier anywhere in it (`Item` in
 * `(p: Item) => void`, `Item[]`, `Partial<Item>`), not only as the whole text. A byte past
 * ASCII counts as an identifier byte, so a non-ASCII name is one token. */
static bool ts_text_mentions_any(const char *text, const char **names, uint32_t count) {
    for (const char *s = text; *s;) {
        unsigned char c = (unsigned char)*s;
        bool id = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') ||
                  c == '_' || c == '$' || c >= 0x80;
        if (!id) {
            s++;
            continue;
        }
        const char *b = s;
        for (; *s; s++) {
            c = (unsigned char)*s;
            if (!((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') ||
                  c == '_' || c == '$' || c >= 0x80))
                break;
        }
        size_t len = (size_t)(s - b);
        for (uint32_t j = 0; j < count; j++)
            if (strlen(names[j]) == len && strncmp(b, names[j], len) == 0)
                return true;
    }
    return false;
}

static void ts_note_generic_decl(TSLSPContext *ctx, struct TsGenericDecls *set, TSNode st,
                                 int *cap) {
    if (node_kind_is(st, "export_statement"))
        st = ts_node_child_by_field_name(st, "declaration", TS_LSP_FIELD_LEN("declaration"));
    if (!node_kind_is(st, "interface_declaration") &&
        !node_kind_is(st, "type_alias_declaration") && !node_kind_is(st, "class_declaration") &&
        !node_kind_is(st, "abstract_class_declaration"))
        return;
    TSNode tp = ts_node_child_by_field_name(st, "type_parameters",
                                            TS_LSP_FIELD_LEN("type_parameters"));
    TSNode nm = ts_node_child_by_field_name(st, "name", TS_LSP_FIELD_LEN("name"));
    if (ts_node_is_null(tp) || ts_node_is_null(nm))
        return;
    uint32_t n = ts_node_named_child_count(tp);
    const char **params = (const char **)cbm_arena_alloc(ctx->arena, (n + 1) * sizeof(*params));
    const CBMType **defaults =
        (const CBMType **)cbm_arena_alloc(ctx->arena, (n + 1) * sizeof(*defaults));
    TSNode *values = (TSNode *)cbm_arena_alloc(ctx->arena, (n + 1) * sizeof(*values));
    if (!params || !defaults || !values)
        return;
    uint32_t pc = 0;
    for (uint32_t i = 0; i < n; i++) {
        TSNode p = ts_node_named_child(tp, i);
        TSNode pn = ts_node_child_by_field_name(p, "name", TS_LSP_FIELD_LEN("name"));
        char *t = ts_node_is_null(pn) ? NULL : node_text(ctx, pn);
        if (t) {
            values[pc] = ts_node_child_by_field_name(p, "value", TS_LSP_FIELD_LEN("value"));
            params[pc++] = t;
        }
    }
    params[pc] = NULL;
    /* `Item = Prov`: the default, read like any annotation. One that mentions a parameter
     * anywhere (`U = T`, `Fn = (p: T) => void`, `T[]`) stays NULL: read through the
     * imports, the parameter's name could name a class. */
    for (uint32_t i = 0; i < pc; i++) {
        TSNode dt = ts_node_is_null(values[i]) ? values[i] : ts_node_named_child(values[i], 0);
        char *dtext = ts_node_is_null(dt) ? NULL : node_text(ctx, dt);
        bool names_param = dtext && ts_text_mentions_any(dtext, params, pc);
        defaults[i] = dtext && !names_param ? ts_parse_type_node(ctx, dt) : NULL;
    }
    defaults[pc] = NULL;
    if (set->count == *cap) {
        int grown = *cap ? *cap * 2 : 8;
        TsGenericDecl *items =
            (TsGenericDecl *)cbm_arena_alloc(ctx->arena, (size_t)grown * sizeof(*items));
        if (!items)
            return;
        if (set->count)
            memcpy(items, set->items, (size_t)set->count * sizeof(*items));
        set->items = items;
        *cap = grown;
    }
    set->items[set->count].name = node_text(ctx, nm);
    set->items[set->count].params = params;
    set->items[set->count].defaults = defaults;
    set->count++;
}

/* The type parameters of generic `qn`, when this file declares it, else NULL; `*defaults`
 * gets their defaults. */
static const char **ts_own_type_params(TSLSPContext *ctx, TSNode site, const char *qn,
                                       const CBMType ***defaults) {
    *defaults = NULL;
    size_t ml = ctx->module_qn ? strlen(ctx->module_qn) : 0;
    if (!qn || !ml || strncmp(qn, ctx->module_qn, ml) != 0 || qn[ml] != '.')
        return NULL;
    if (!ctx->generic_decls) {
        struct TsGenericDecls *set =
            (struct TsGenericDecls *)cbm_arena_alloc(ctx->arena, sizeof(*set));
        if (!set)
            return NULL;
        memset(set, 0, sizeof(*set));
        int cap = 0;
        TSTreeCursor cur = ts_tree_cursor_new(ts_root_of(site));
        if (ts_tree_cursor_goto_first_child(&cur)) {
            do {
                ts_note_generic_decl(ctx, set, ts_tree_cursor_current_node(&cur), &cap);
            } while (ts_tree_cursor_goto_next_sibling(&cur));
        }
        ts_tree_cursor_delete(&cur);
        ctx->generic_decls = set;
    }
    for (int i = 0; i < ctx->generic_decls->count; i++) {
        const char *name = ctx->generic_decls->items[i].name;
        if (name && strcmp(name, qn + ml + 1) == 0) {
            *defaults = ctx->generic_decls->items[i].defaults;
            return ctx->generic_decls->items[i].params;
        }
    }
    return NULL;
}

/* Whether two arms of a union give a key the same type. cbm_type_equal treats any two
 * function types as different, so a function compares its parameters and returns:
 * `(p: Prov) => void` in both arms agrees. */
static bool ts_arm_types_agree(const CBMType *a, const CBMType *b) {
    if (!a || !b || a->kind != CBM_TYPE_FUNC || b->kind != CBM_TYPE_FUNC)
        return cbm_type_equal(a, b);
    const CBMType **pa = a->data.func.param_types;
    const CBMType **pb = b->data.func.param_types;
    int i = 0;
    for (; pa && pb && pa[i] && pb[i]; i++) {
        if (!ts_arm_types_agree(pa[i], pb[i]))
            return false;
    }
    if ((pa && pa[i]) || (pb && pb[i]))
        return false;
    const CBMType **ra = a->data.func.return_types;
    const CBMType **rb = b->data.func.return_types;
    int j = 0;
    for (; ra && rb && ra[j] && rb[j]; j++) {
        if (!ts_arm_types_agree(ra[j], rb[j]))
            return false;
    }
    return !((ra && ra[j]) || (rb && rb[j]));
}

/* A key's or element's type under a declared `owner`; unknown when it says nothing. Over a
 * union, only what every arm that holds the key agrees on: `(A | B)[]` with a different
 * `run` in each arm says nothing here, since no literal type is read to pick the arm. A
 * generic this file declares takes its arguments: `Handlers<Prov>` with a parameter
 * `Item` is Prov, even with a class `Item` imported. An argument left out, or the whole
 * list (`Handlers` alone), is the parameter's default, else unknown. */
static const CBMType *ts_context_member(TSLSPContext *ctx, TSNode site, const CBMType *owner,
                                        const char *key) {
    const CBMType *base = simplify_type(ctx, owner);
    base = base ? unwrap_passthrough_template(base) : NULL;
    if (base && base->kind == CBM_TYPE_UNION) {
        const CBMType *agreed = NULL;
        for (int i = 0; i < base->data.union_type.count; i++) {
            const CBMType *arm = ts_context_member(ctx, site, base->data.union_type.members[i], key);
            if (!arm || cbm_type_is_unknown(arm))
                continue;
            if (agreed && !ts_arm_types_agree(agreed, arm))
                return cbm_type_unknown();
            agreed = arm;
        }
        return agreed ? agreed : cbm_type_unknown();
    }
    if (base && base->kind == CBM_TYPE_TEMPLATE) {
        const CBMType *value = ts_record_value_type(base);
        if (value)
            return resolve_type_with_imports(ctx, value);
    }
    const CBMType *pt = ts_member_value_type(ctx, owner, key);
    const CBMType *generic = owner && owner->kind == CBM_TYPE_TEMPLATE ? owner : base;
    const char *gname = NULL;
    const CBMType **args = NULL;
    int argc = 0;
    if (generic && generic->kind == CBM_TYPE_TEMPLATE) {
        gname = generic->data.template_type.template_name;
        args = generic->data.template_type.template_args;
        argc = generic->data.template_type.arg_count;
    } else if (owner && owner->kind == CBM_TYPE_NAMED) {
        gname = owner->data.named.qualified_name;
    }
    const CBMType **defaults = NULL;
    const char **params = pt && gname ? ts_own_type_params(ctx, site, gname, &defaults) : NULL;
    int pc = 0;
    while (params && params[pc])
        pc++;
    const CBMType **full =
        pc ? (const CBMType **)cbm_arena_alloc(ctx->arena, (size_t)(pc + 1) * sizeof(*full))
           : NULL;
    if (full) {
        for (int i = 0; i < pc; i++)
            full[i] = i < argc && args && args[i]           ? args[i]
                      : defaults && defaults[i] ? defaults[i]
                                                : cbm_type_unknown();
        full[pc] = NULL;
        pt = cbm_type_substitute(ctx->arena, pt, params, full);
    }
    return pt ? pt : cbm_type_unknown();
}

static const CBMType *ts_context_element(TSLSPContext *ctx, const CBMType *owner, int i) {
    const CBMType *base = simplify_type(ctx, owner);
    if (base && base->kind == CBM_TYPE_TUPLE) {
        return base->data.tuple.elems && i < base->data.tuple.count
                   ? resolve_type_with_imports(ctx, base->data.tuple.elems[i])
                   : cbm_type_unknown();
    }
    return resolve_type_with_imports(ctx, ts_subscript_type(ctx, owner, (TSNode){0}));
}

/* A function in a declared value takes its parameters from the declaration, as a call's
 * argument does from the signature: `const OPS: [string, (p: Prov) => void][] = [["x", (p)
 * => p.pay(1)]]`. Reads the literal beside the type, once per declaration, and leaves each
 * function's type in ctx->context_fns, for whichever walk reaches it to bind its parameters
 * (ts_bind_context_params). `as T` and `satisfies T` state the type themselves. */
static void ts_note_context(TSLSPContext *ctx, TSNode value, const CBMType *expected, int depth,
                            bool foreign) {
    if (ctx->js_mode || depth >= TS_CONTEXT_DEPTH_MAX || ts_node_is_null(value))
        return;
    while (node_kind_is(value, "parenthesized_expression") ||
           node_kind_is(value, "satisfies_expression") || node_kind_is(value, "as_expression")) {
        if (!node_kind_is(value, "parenthesized_expression") &&
            ts_node_named_child_count(value) > 1) {
            const CBMType *stated = ts_parse_type_node(ctx, ts_node_named_child(value, 1));
            if (!cbm_type_is_unknown(stated))
                expected = stated;
        }
        value = ts_node_named_child(value, 0);
    }
    if (!expected || cbm_type_is_unknown(expected) || ts_node_is_null(value))
        return;
    foreign = foreign || ts_type_written_elsewhere(ctx, expected);
    if (node_kind_is(value, "arrow_function") || node_kind_is(value, "function_expression")) {
        const CBMType *fn = ts_context_func(ctx, expected, foreign);
        if (fn)
            ts_memo_put_in(ctx, &ctx->context_fns, value.id, fn);
        return;
    }
    bool is_object = node_kind_is(value, "object");
    if (!is_object && !node_kind_is(value, "array"))
        return;
    TSTreeCursor cur = ts_tree_cursor_new(value);
    int index = 0;
    if (ts_tree_cursor_goto_first_child(&cur)) {
        do {
            TSNode el = ts_tree_cursor_current_node(&cur);
            if (!ts_node_is_named(el) || node_kind_is(el, "comment"))
                continue;
            if (!is_object) {
                ts_note_context(ctx, el, ts_context_element(ctx, expected, index++), depth + 1,
                                foreign);
                continue;
            }
            bool method = node_kind_is(el, "method_definition");
            if (!method && !node_kind_is(el, "pair"))
                continue;
            TSNode key = ts_node_child_by_field_name(el, method ? "name" : "key",
                                                     method ? TS_LSP_FIELD_LEN("name")
                                                            : TS_LSP_FIELD_LEN("key"));
            if (!node_kind_is(key, "property_identifier"))
                continue;
            char *kname = node_text(ctx, key);
            const CBMType *member = kname ? ts_context_member(ctx, el, expected, kname) : NULL;
            if (method) {
                const CBMType *fn = member ? ts_context_func(ctx, member, foreign) : NULL;
                if (fn)
                    ts_memo_put_in(ctx, &ctx->context_fns, el.id, fn);
            } else {
                ts_note_context(
                    ctx, ts_node_child_by_field_name(el, "value", TS_LSP_FIELD_LEN("value")),
                    member, depth + 1, foreign);
            }
        } while (ts_tree_cursor_goto_next_sibling(&cur));
    }
    ts_tree_cursor_delete(&cur);
}

/* Parameters the declaration holding this function types (ts_note_context). */
static void ts_bind_context_params(TSLSPContext *ctx, TSNode fn) {
    const CBMType *expected = ts_memo_get(ctx->context_fns, fn.id);
    if (expected)
        ts_bind_callback_params(ctx, fn, expected);
}

static void process_node(TSLSPContext *ctx, TSNode node) {
    if (!ctx || ts_node_is_null(node))
        return;
    const char *kind = ts_node_type(node);

    /* A nested statement block owns `let`/`const` declarations. Function-body
     * blocks are intentionally unwrapped by process_function_body(), so this
     * branch applies only to nested lexical blocks and cannot hide parameters. */
    if (strcmp(kind, "statement_block") == 0) {
        CBMScope *saved = ctx->current_scope;
        ctx->current_scope = cbm_scope_push(ctx->arena, saved);
        TSTreeCursor cursor = ts_tree_cursor_new(node);
        if (ts_tree_cursor_goto_first_child(&cursor)) {
            do {
                process_node(ctx, ts_tree_cursor_current_node(&cursor));
            } while (ts_tree_cursor_goto_next_sibling(&cursor));
        }
        ts_tree_cursor_delete(&cursor);
        ctx->current_scope = saved;
        return;
    }

    /* `for (const x of rows)` owns x: it ends with the loop and never replaces an outer
     * x (index v64). `for (var x of ...)` and `for (x of ...)` leave it standing. */
    if (ts_for_declares_block_name(node)) {
        CBMScope *saved = ctx->current_scope;
        ctx->current_scope = cbm_scope_push(ctx->arena, saved);
        ts_process_statement(ctx, node);
        TSTreeCursor cursor = ts_tree_cursor_new(node);
        if (ts_tree_cursor_goto_first_child(&cursor)) {
            do {
                process_node(ctx, ts_tree_cursor_current_node(&cursor));
            } while (ts_tree_cursor_goto_next_sibling(&cursor));
        }
        ts_tree_cursor_delete(&cursor);
        ctx->current_scope = saved;
        return;
    }

    // Scope-affecting statements bind first, then we recurse.
    ts_process_statement(ctx, node);

    if (strcmp(kind, "new_expression") == 0)
        resolve_new_at(ctx, node);

    if (strcmp(kind, "call_expression") == 0) {
        resolve_call_at(ctx, node);
        resolve_value_references_at(ctx, node);

        // Contextual callback typing: when an arg is an arrow_function and the
        // corresponding param of the called function is itself a FUNC, propagate the
        // expected callback param types into the arrow's body before walking it.
        // Handle arg processing manually for this path to avoid double-walking via
        // default recurse below.
        do {
            TSNode fn_node = ts_call_callee(node, NULL);
            if (ts_node_is_null(fn_node))
                break;
            TSNode args =
                ts_node_child_by_field_name(node, "arguments", TS_LSP_FIELD_LEN("arguments"));
            if (ts_node_is_null(args))
                break;
            TSNode stated = ts_call_stated_cast(ctx, node);
            const CBMType *fn_type =
                ts_signature_for_call(ctx, ts_node_is_null(stated) ? fn_node : stated, args);
            if (!fn_type || fn_type->kind != CBM_TYPE_FUNC)
                fn_type = ts_test_each_signature(ctx, fn_node);
            if (!fn_type || fn_type->kind != CBM_TYPE_FUNC)
                break;
            if (!fn_type->data.func.param_types)
                break;

            // Process the function child for nested call resolution.
            process_node(ctx, fn_node);

            // param_types is NULL-terminated (no count field). Measure its
            // length so we never index past the terminator: a call may pass
            // more args than the function declares params (e.g. excess/variadic
            // args), and the extra args simply have no expected type. Indexing
            // param_types[i] by the raw arg count read out of bounds → garbage
            // CBMType* → crash on expected->kind.
            uint32_t param_count = 0;
            while (fn_type->data.func.param_types[param_count])
                param_count++;

            uint32_t argc = ts_node_named_child_count(args);
            for (uint32_t i = 0; i < argc; i++) {
                TSNode arg = ts_node_named_child(args, i);
                if (ts_node_is_null(arg))
                    continue;
                const char *ak = ts_node_type(arg);
                const CBMType *expected =
                    (i < param_count) ? fn_type->data.func.param_types[i] : NULL;
                if ((strcmp(ak, "arrow_function") == 0 || strcmp(ak, "function_expression") == 0) &&
                    expected && expected->kind == CBM_TYPE_FUNC) {
                    process_callback_arrow(ctx, arg, expected);
                } else {
                    process_node(ctx, arg);
                }
            }
            return; // Skip default recurse since we processed children manually.
        } while (0);
    }

    // JSX element resolution (TSX / JSX modes).
    if (ctx->jsx_mode &&
        (strcmp(kind, "jsx_element") == 0 || strcmp(kind, "jsx_self_closing_element") == 0)) {
        resolve_jsx_element(ctx, node);
    }

    /* `<LocationAutocomplete onChange={(value, place) => place.geometry.location.lat()} />`:
     * the arrow's parameters take the types of the component's `onChange` prop, as a call
     * argument's do (above). Walked once, here, when the prop is a function type. */
    if (ctx->jsx_mode && strcmp(kind, "jsx_attribute") == 0) {
        TSNode arrow = ts_jsx_attribute_arrow(node);
        const CBMType *expected =
            ts_node_is_null(arrow) ? NULL : ts_jsx_prop_callback_type(ctx, node);
        if (expected) {
            process_callback_arrow(ctx, arrow, expected);
            return;
        }
    }

    // Switch-statement narrowing: `switch (x.kind) { case 'foo': ... }` — narrow x
    // to the union member whose discriminant property matches the case literal.
    if (strcmp(kind, "switch_statement") == 0) {
        TSNode value = ts_node_child_by_field_name(node, "value", TS_LSP_FIELD_LEN("value"));
        TSNode body = ts_node_child_by_field_name(node, "body", TS_LSP_FIELD_LEN("body"));
        // Walk the value expression so any nested calls resolve.
        if (!ts_node_is_null(value))
            process_node(ctx, value);

        // Identify discriminant: switch on `x.kind` member_expression.
        const char *disc_var = NULL;
        const char *disc_prop = NULL;
        const CBMType *var_union = NULL;
        if (!ts_node_is_null(value)) {
            // Strip parens.
            TSNode v = value;
            while (!ts_node_is_null(v) &&
                   strcmp(ts_node_type(v), "parenthesized_expression") == 0) {
                v = ts_node_named_child(v, 0);
            }
            if (!ts_node_is_null(v) && strcmp(ts_node_type(v), "member_expression") == 0) {
                TSNode obj = ts_node_child_by_field_name(v, "object", TS_LSP_FIELD_LEN("object"));
                TSNode prop =
                    ts_node_child_by_field_name(v, "property", TS_LSP_FIELD_LEN("property"));
                if (!ts_node_is_null(obj) && !ts_node_is_null(prop) &&
                    strcmp(ts_node_type(obj), "identifier") == 0) {
                    disc_var = node_text(ctx, obj);
                    disc_prop = node_text(ctx, prop);
                    if (disc_var) {
                        const CBMType *t = cbm_scope_lookup(ctx->current_scope, disc_var);
                        if (t && t->kind == CBM_TYPE_UNION)
                            var_union = t;
                    }
                }
            }
        }

        // Walk each switch_case in the body; narrow x in each case's scope.
        if (!ts_node_is_null(body)) {
            uint32_t bnc = ts_node_named_child_count(body);
            for (uint32_t i = 0; i < bnc; i++) {
                TSNode case_node = ts_node_named_child(body, i);
                if (ts_node_is_null(case_node))
                    continue;
                const char *ck = ts_node_type(case_node);
                if (strcmp(ck, "switch_case") != 0 && strcmp(ck, "switch_default") != 0) {
                    process_node(ctx, case_node);
                    continue;
                }

                // Find this case's literal value.
                const CBMType *narrowed = NULL;
                if (var_union && disc_prop && strcmp(ck, "switch_case") == 0) {
                    TSNode case_value =
                        ts_node_child_by_field_name(case_node, "value", TS_LSP_FIELD_LEN("value"));
                    if (!ts_node_is_null(case_value) &&
                        strcmp(ts_node_type(case_value), "string") == 0) {
                        char *lit = node_text(ctx, case_value);
                        if (lit) {
                            size_t ll = strlen(lit);
                            if (ll >= 2 && (lit[0] == '"' || lit[0] == '\'') &&
                                lit[ll - 1] == lit[0]) {
                                lit[ll - 1] = '\0';
                                lit++;
                            }
                            // Match member with matching discriminant field literal.
                            for (int mi = 0; mi < var_union->data.union_type.count; mi++) {
                                const CBMType *m = var_union->data.union_type.members[mi];
                                if (!m || m->kind != CBM_TYPE_NAMED)
                                    continue;
                                const CBMRegisteredType *rt = cbm_registry_lookup_type(
                                    ctx->registry, m->data.named.qualified_name);
                                if (!rt || !rt->field_names || !rt->field_types)
                                    continue;
                                for (int fj = 0; rt->field_names[fj]; fj++) {
                                    if (strcmp(rt->field_names[fj], disc_prop) != 0)
                                        continue;
                                    const CBMType *ft = rt->field_types[fj];
                                    if (!ft)
                                        continue;
                                    if (ft->kind == CBM_TYPE_TS_LITERAL &&
                                        ft->data.literal_ts.value &&
                                        strcmp(ft->data.literal_ts.value, lit) == 0) {
                                        narrowed = m;
                                        break;
                                    }
                                    if (ft->kind == CBM_TYPE_NAMED &&
                                        ft->data.named.qualified_name) {
                                        const char *qn = ft->data.named.qualified_name;
                                        size_t qnl = strlen(qn);
                                        if (qnl >= 2 && (qn[0] == '\'' || qn[0] == '"') &&
                                            qn[qnl - 1] == qn[0] &&
                                            strncmp(qn + 1, lit, qnl - 2) == 0 &&
                                            strlen(lit) == qnl - 2) {
                                            narrowed = m;
                                            break;
                                        }
                                    }
                                }
                                if (narrowed)
                                    break;
                            }
                        }
                    }
                }

                // Walk case body with narrowed scope if applicable.
                CBMScope *saved = ctx->current_scope;
                if (narrowed && disc_var) {
                    ctx->current_scope = cbm_scope_push(ctx->arena, saved);
                    cbm_scope_bind(ctx->current_scope, disc_var, narrowed);
                }
                // case_node's children include the value and the case body.
                uint32_t cnc = ts_node_child_count(case_node);
                for (uint32_t j = 0; j < cnc; j++) {
                    process_node(ctx, ts_node_child(case_node, j));
                }
                ctx->current_scope = saved;
            }
        }
        return;
    }

    // Flow-sensitive narrowing for `if (...) { consequence } else { alternative }`.
    // Recognises `x instanceof T`, `typeof x === 'string'`, and `x.kind === 'lit'`
    // (discriminated union). Narrowed binding is pushed into a child scope for the
    // matching branch; the other branch sees the original type.
    if (strcmp(kind, "if_statement") == 0) {
        TSNode condition =
            ts_node_child_by_field_name(node, "condition", TS_LSP_FIELD_LEN("condition"));
        TSNode consequence =
            ts_node_child_by_field_name(node, "consequence", TS_LSP_FIELD_LEN("consequence"));
        TSNode alt =
            ts_node_child_by_field_name(node, "alternative", TS_LSP_FIELD_LEN("alternative"));

        // Walk the condition itself so any nested calls there resolve too.
        if (!ts_node_is_null(condition))
            process_node(ctx, condition);

        // 1. Try simple narrowing (instanceof, typeof).
        const char *nv = NULL;
        const CBMType *nt = NULL;
        bool inverted = false;
        bool ok = extract_narrowing(ctx, condition, &nv, &nt, &inverted);

        // 2. Try discriminated-union narrowing if simple narrowing didn't apply.
        if (!ok) {
            const char *dv = NULL;
            const CBMType *dt = narrow_discriminated_union(ctx, condition, &dv);
            if (dv && dt) {
                nv = dv;
                nt = dt;
                inverted = false;
                ok = true;
            }
        }

        // Walk consequence with narrowed binding (for the truthy branch unless inverted).
        if (!ts_node_is_null(consequence)) {
            if (ok && nv && nt && !inverted) {
                CBMScope *saved = ctx->current_scope;
                ctx->current_scope = cbm_scope_push(ctx->arena, saved);
                cbm_scope_bind(ctx->current_scope, nv, nt);
                process_node(ctx, consequence);
                ctx->current_scope = saved;
            } else {
                process_node(ctx, consequence);
            }
        }

        // Walk alternative with negated narrowing for typeof case (instanceof+union
        // narrowing inverse is harder — skip).
        if (!ts_node_is_null(alt)) {
            if (ok && nv && nt && inverted) {
                CBMScope *saved = ctx->current_scope;
                ctx->current_scope = cbm_scope_push(ctx->arena, saved);
                cbm_scope_bind(ctx->current_scope, nv, nt);
                process_node(ctx, alt);
                ctx->current_scope = saved;
            } else {
                process_node(ctx, alt);
            }
        }

        return; // Skip default recurse.
    }

    /* A named nested function -- `const f = () => ...` or `function f()` inside a
     * callback, a function or another arrow -- is one the extractor names `module.f`
     * at any depth and credits its calls to. Measured 2026-10-18 inside a describe(),
     * nested describe()s, a function, a top-level arrow and an object-literal function.
     * Walked under the outer caller, its calls matched nothing the extractor emitted
     * and fell to a name guess: a test helper's `moduleRef.get(Svc)` onto a provider
     * stub's `get`. Two shapes get no node and keep the outer caller: anything inside
     * a class method, and `const f = function () {}`. A `forwardRef`/`memo` component
     * arrow is named by its declarator too (cbm_js_wrapped_component_name), at file
     * level as well: a top-level wrapper call is walked as module code and reaches
     * its arrow here, so a `memo` second argument stays module code. */
    if (ctx->module_qn && !ctx->enclosing_class_qn) {
        char *nested_name = NULL;
        if (strcmp(kind, "function_declaration") == 0) {
            TSNode nm = ts_node_child_by_field_name(node, "name", TS_LSP_FIELD_LEN("name"));
            if (!ts_node_is_null(nm))
                nested_name = node_text(ctx, nm);
        } else if (strcmp(kind, "arrow_function") == 0) {
            TSNode parent = ts_node_parent(node);
            TSNode nm = node_kind_is(parent, "variable_declarator")
                            ? ts_node_child_by_field_name(parent, "name", TS_LSP_FIELD_LEN("name"))
                            : (TSNode){0};
            if (ts_node_is_null(nm))
                nm = cbm_js_wrapped_component_name(node, ctx->source);
            if (!ts_node_is_null(nm) && node_kind_is(nm, "identifier"))
                nested_name = node_text(ctx, nm);
            /* `return { start: () => monitor.start() }`: the extractor names an
             * object-literal arrow by its key (resolve_arrow_func_name), through
             * the same held-literal rule as a top-level one. */
            TSNode key = node_kind_is(parent, "pair")
                             ? ts_node_child_by_field_name(parent, "key", TS_LSP_FIELD_LEN("key"))
                             : (TSNode){0};
            /* No node for a shadowed pair arrow (cbm_js_pair_name_is_shadowed): it
             * keeps the outer caller, as the extractors credit it. */
            char *kname = (!nested_name && !ts_node_is_null(key) &&
                           node_kind_is(key, "property_identifier") &&
                           !cbm_js_pair_name_is_shadowed(ctx->arena, node, ctx->source, ts_lsp_lang(ctx)))
                              ? node_text(ctx, key)
                              : NULL;
            if (kname) {
                process_function_body(ctx, node, ts_held_caller_qn(ctx, node, kname), NULL);
                return;
            }
        } else if (strcmp(kind, "method_definition") == 0 &&
                   node_kind_is(ts_node_parent(node), "object")) {
            /* `return { start() {...} }`: the extractors name it as they name a keyed
             * arrow, and crediting its calls to the outer caller lost them. One whose key a
             * top-level declaration owns gets no node (cbm_js_pair_name_is_shadowed) and
             * keeps the outer caller, as a keyed arrow does. */
            TSNode mname = ts_node_child_by_field_name(node, "name", TS_LSP_FIELD_LEN("name"));
            char *mk = node_kind_is(mname, "property_identifier") &&
                               !cbm_js_pair_name_is_shadowed(ctx->arena, node, ctx->source,
                                                             ts_lsp_lang(ctx))
                           ? node_text(ctx, mname)
                           : NULL;
            if (mk) {
                process_function_body(ctx, node, ts_held_caller_qn(ctx, node, mk), NULL);
                return;
            }
        } else if (strcmp(kind, "function_expression") == 0) {
            /* `return function inner() {...}`: its own name, never the outer caller.
             * An anonymous one has no node and falls through to the outer caller. */
            const char *own_qn = ts_fn_expr_caller_qn(ctx, node);
            if (own_qn) {
                process_function_body(ctx, node, own_qn, NULL);
                return;
            }
        }
        if (nested_name) {
            process_function_body(
                ctx, node, cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, nested_name),
                NULL);
            return;
        }
    }

    // Function-introducing nodes get their own scope + enclosing_func_qn handling.
    if (strcmp(kind, "function_declaration") == 0 || strcmp(kind, "method_definition") == 0 ||
        strcmp(kind, "function_expression") == 0 || strcmp(kind, "arrow_function") == 0 ||
        strcmp(kind, "method_signature") == 0) {
        // Nested functions just get a fresh scope; top-level / class-method walks own
        // their enclosing_func_qn via process_function_body.
        CBMScope *saved = ctx->current_scope;
        ctx->current_scope = cbm_scope_push(ctx->arena, saved);
        TSNode params =
            ts_node_child_by_field_name(node, "parameters", TS_LSP_FIELD_LEN("parameters"));
        if (!ts_node_is_null(params)) {
            uint32_t nc = ts_node_named_child_count(params);
            for (uint32_t i = 0; i < nc; i++)
                bind_parameter(ctx, ts_node_named_child(params, i));
        }
        ts_bind_lone_parameter(ctx, node);
        ts_bind_context_params(ctx, node);
        TSNode body = ts_node_child_by_field_name(node, "body", TS_LSP_FIELD_LEN("body"));
        if (!ts_node_is_null(body)) {
            // Arrow functions with a single-expression body: body IS the expression
            // (often a call_expression). Recursing into children skips it. Always
            // process_node(body) so resolve_call_at fires for that expression.
            process_node(ctx, body);
        }
        ctx->current_scope = saved;
        return;
    }

    if (strcmp(kind, "internal_module") == 0) {
        TSNode name = ts_node_child_by_field_name(node, "name", TS_LSP_FIELD_LEN("name"));
        const char *saved_module_qn = ctx->module_qn;
        if (!ts_node_is_null(name) && saved_module_qn) {
            char *namespace_name = node_text(ctx, name);
            if (namespace_name && namespace_name[0]) {
                ctx->module_qn =
                    cbm_arena_sprintf(ctx->arena, "%s.%s", saved_module_qn, namespace_name);
            }
        }
        TSNode body = ts_node_child_by_field_name(node, "body", TS_LSP_FIELD_LEN("body"));
        if (!ts_node_is_null(body)) {
            uint32_t count = ts_node_named_child_count(body);
            for (uint32_t i = 0; i < count; i++)
                process_namespace_member(ctx, ts_node_named_child(body, i));
        }
        ctx->module_qn = saved_module_qn;
        return;
    }

    // Class / interface declarations are walked by the registry pass; here we just dive
    // into method_definition bodies for inner call resolution.
    if (strcmp(kind, "class_declaration") == 0) {
        ts_process_class_decorators(ctx, node);
        // Find the class name to set enclosing_class_qn for methods.
        TSNode name = ts_node_child_by_field_name(node, "name", TS_LSP_FIELD_LEN("name"));
        const char *class_qn = NULL;
        if (!ts_node_is_null(name) && ctx->module_qn) {
            char *cn = node_text(ctx, name);
            if (cn)
                class_qn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, cn);
        }
        TSNode body = ts_node_child_by_field_name(node, "body", TS_LSP_FIELD_LEN("body"));
        if (!ts_node_is_null(body) && class_qn) {
            uint32_t nc = ts_node_named_child_count(body);
            for (uint32_t i = 0; i < nc; i++) {
                TSNode m = ts_node_named_child(body, i);
                if (node_kind_is(m, "public_field_definition") ||
                    node_kind_is(m, "field_definition")) {
                    process_class_field(ctx, m, class_qn);
                    continue;
                }
                if (!node_kind_is(m, "method_definition"))
                    continue;
                TSNode mname = ts_node_child_by_field_name(m, "name", TS_LSP_FIELD_LEN("name"));
                if (ts_node_is_null(mname))
                    continue;
                char *mn = node_text(ctx, mname);
                if (!mn)
                    continue;
                const char *mqn = strcmp(mn, "constructor") == 0
                                      ? cbm_arena_sprintf(ctx->arena, "%s.%s", class_qn, mn)
                                      : cbm_arena_sprintf(ctx->arena, "%s.%s", class_qn, mn);
                process_function_body(ctx, m, mqn, class_qn);
            }
        }
        return;
    }

    // Default: recurse into children via a cursor (O(n)). ts_node_child(node,i)
    // is O(i) in tree-sitter → O(n²) when `node` is a wide block/root.
    {
        TSTreeCursor cursor = ts_tree_cursor_new(node);
        if (ts_tree_cursor_goto_first_child(&cursor)) {
            do {
                process_node(ctx, ts_tree_cursor_current_node(&cursor));
            } while (ts_tree_cursor_goto_next_sibling(&cursor));
        }
        ts_tree_cursor_delete(&cursor);
    }
}

static void process_function_body(TSLSPContext *ctx, TSNode func_node, const char *func_qn,
                                  const char *class_qn) {
    if (ts_node_is_null(func_node))
        return;
    CBMScope *saved_scope = ctx->current_scope;
    const char *saved_func = ctx->enclosing_func_qn;
    const char *saved_class = ctx->enclosing_class_qn;

    ctx->current_scope = cbm_scope_push(ctx->arena, saved_scope);
    ctx->enclosing_func_qn = func_qn;
    ctx->enclosing_class_qn = class_qn ? class_qn : saved_class;

    if (class_qn) {
        // Bind `this` to the class type for member resolution within methods.
        cbm_scope_bind(ctx->current_scope, "this", cbm_type_named(ctx->arena, class_qn));
    }

    ts_bind_lone_parameter(ctx, func_node);
    TSNode params =
        ts_node_child_by_field_name(func_node, "parameters", TS_LSP_FIELD_LEN("parameters"));
    if (!ts_node_is_null(params)) {
        uint32_t nc = ts_node_named_child_count(params);
        for (uint32_t i = 0; i < nc; i++)
            bind_parameter(ctx, ts_node_named_child(params, i));
    }
    ts_bind_context_params(ctx, func_node);
    if (!ts_node_is_null(params)) {
        // JSDoc / signature-derived param-type fallback: if bind_parameter left a
        // param bound to UNKNOWN (no inline TS annotation), use the registered func's
        // signature param_types[i] (which apply_jsdoc_signatures may have populated).
        if (func_qn) {
            const CBMRegisteredFunc *rf = cbm_registry_lookup_func(ctx->registry, func_qn);
            if (rf && rf->signature && rf->signature->kind == CBM_TYPE_FUNC &&
                rf->signature->data.func.param_names && rf->signature->data.func.param_types) {
                for (int i = 0; rf->signature->data.func.param_names[i] &&
                                rf->signature->data.func.param_types[i];
                     i++) {
                    const char *pname = rf->signature->data.func.param_names[i];
                    const CBMType *ptype = rf->signature->data.func.param_types[i];
                    if (cbm_type_is_unknown(ptype))
                        continue;
                    const CBMType *existing = cbm_scope_lookup(ctx->current_scope, pname);
                    if (existing && !cbm_type_is_unknown(existing))
                        continue;
                    cbm_scope_bind(ctx->current_scope, pname, ptype);
                }
            }
        }
    }

    TSNode body = ts_node_child_by_field_name(func_node, "body", TS_LSP_FIELD_LEN("body"));
    if (!ts_node_is_null(body)) {
        // statement_block: walk every child statement. Expression body (concise
        // arrow): walk the expression directly — process_node on that handles
        // call_expression resolution.
        if (strcmp(ts_node_type(body), "statement_block") == 0) {
            TSTreeCursor cursor = ts_tree_cursor_new(body);
            if (ts_tree_cursor_goto_first_child(&cursor)) {
                do {
                    process_node(ctx, ts_tree_cursor_current_node(&cursor));
                } while (ts_tree_cursor_goto_next_sibling(&cursor));
            }
            ts_tree_cursor_delete(&cursor);
        } else {
            process_node(ctx, body);
        }
    }

    ctx->enclosing_class_qn = saved_class;
    ctx->enclosing_func_qn = saved_func;
    ctx->current_scope = saved_scope;
}

/* Module-level code: the extractor credits a call outside every function to
 * the MODULE, so resolve it with the module as the caller. Nested arrow and
 * function expressions (a `describe(() => ...)` callback) keep that caller,
 * as they do in the extractor, and see the module scope's bindings. */
static void process_module_level(TSLSPContext *ctx, TSNode node) {
    if (!ctx->module_qn || ts_node_is_null(node))
        return;
    const char *saved_func = ctx->enclosing_func_qn;
    ctx->enclosing_func_qn = ctx->module_qn;
    process_node(ctx, node);
    ctx->enclosing_func_qn = saved_func;
}

/* A class decorator's arguments run where the class is declared: `@Module({ providers:
 * [{ useFactory: (impact: ImpactCountService) => ({ k: (c) => impact.k(c) }) }] })`.
 * They were never walked, so a typed call inside had no link, and a same-named
 * function could catch it by name. `holder` is the class_declaration, or the
 * export_statement that carries `@Dec export class X`'s decorators. Module-level code
 * at file level; inside a function, that function's code. */
static void ts_process_class_decorators(TSLSPContext *ctx, TSNode holder) {
    uint32_t nc = ts_node_named_child_count(holder);
    for (uint32_t i = 0; i < nc; i++) {
        TSNode d = ts_node_named_child(holder, i);
        if (!node_kind_is(d, "decorator"))
            continue;
        if (ctx->enclosing_func_qn)
            process_node(ctx, d);
        else
            process_module_level(ctx, d);
    }
}

/* The caller QN of a function a top-level literal holds under `key`: the
 * extractors' `module.VAR<path>.key` for a typed literal, or an untyped one at file
 * level (extract_defs.c, through the same helper), else `module.key`. */
static const char *ts_held_caller_qn(TSLSPContext *ctx, TSNode fn, const char *key) {
    CBMTsHeld held;
    CBMLanguage lang = ctx->js_mode ? CBM_LANG_JAVASCRIPT : CBM_LANG_TYPESCRIPT;
    if (cbm_ts_held_function(ctx->arena, fn, ctx->source, lang, &held) &&
        !ts_node_is_null(held.var)) {
        char *var = node_text(ctx, held.var);
        if (var && var[0]) {
            return cbm_arena_sprintf(
                ctx->arena, "%s.%s%s.%s%s", ctx->module_qn, var, held.path, key, held.fence);
        }
    }
    return cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, key);
}

/* The caller QN the extractors give a `function_expression` (extract_unified.c
 * compute_func_qn, extract_defs.c extract_func_def): its OWN name, through their name
 * rule (cbm_resolve_func_name), in the held-literal form when a literal holds it. So
 * `return function inner() {}` is `module.inner`, `const c = function named2() {}` is
 * `module.named2` (not `module.c`), `{ k1: function namedInObj() {} }` is
 * `module.VAR.namedInObj` (not `.k1`). NULL for an anonymous one: it gets no node, so
 * its calls belong to the enclosing caller. Also NULL inside a class, where a nested
 * function keeps its method (the extractor's rule for a helper in a method). Naming
 * these by declarator or key, or not at all, credited every call inside to a QN no
 * extractor record carried, and the calls were dropped (measured 2026-11-01:
 * `nmiBindingOf`'s returned `function` in a SaaS app). */
static const char *ts_fn_expr_caller_qn(TSLSPContext *ctx, TSNode fn) {
    if (!ctx->module_qn || ctx->enclosing_class_qn || ts_node_is_null(fn) ||
        !node_kind_is(fn, "function_expression") ||
        cbm_js_pair_name_is_shadowed(ctx->arena, fn, ctx->source, ts_lsp_lang(ctx))) {
        return NULL;
    }
    CBMLanguage lang = ctx->js_mode ? CBM_LANG_JAVASCRIPT : CBM_LANG_TYPESCRIPT;
    TSNode nm = cbm_resolve_func_name(fn, lang);
    if (ts_node_is_null(nm) || !node_kind_is(nm, "identifier")) {
        return NULL;
    }
    char *name = node_text(ctx, nm);
    if (!name || !name[0]) {
        return NULL;
    }
    return ts_held_caller_qn(ctx, fn, name);
}

static void process_top_level_array(TSLSPContext *ctx, TSNode arr, int depth);

/* `{...} satisfies T`, `{...} as T` and `({...})` hold the literal itself. */
static TSNode ts_unwrap_literal(TSNode v) {
    for (int i = 0; i < TS_LSP_OBJECT_DEPTH_MAX && !ts_node_is_null(v); i++) {
        if (!node_kind_is(v, "satisfies_expression") && !node_kind_is(v, "as_expression") &&
            !node_kind_is(v, "parenthesized_expression")) {
            break;
        }
        v = ts_node_named_child(v, 0);
    }
    return v;
}

/* A function in a top-level object literal (`export const log = { info: (m) =>
 * console.log(m) }`) is walked as that function, under the name the extractor gives
 * it (ts_held_caller_qn), at any depth, or its calls are credited to the module and
 * match nothing the extractor emitted. Measured on a NestJS backend (2026-10-17): 5
 * builtin `console.log` calls lost their builtin answer this way and were
 * name-matched to the file's own `log`. Any other property is module-level code. */
static void process_top_level_object(TSLSPContext *ctx, TSNode obj, int depth) {
    uint32_t n = ts_node_named_child_count(obj);
    for (uint32_t i = 0; i < n; i++) {
        TSNode p = ts_node_named_child(obj, i);
        /* A shorthand method `{ run() {...} }` is a function the extractors name like
         * a keyed arrow; crediting its calls to the module lost them. TS takes it here;
         * a JavaScript one reaches process_node through process_module_level, which names
         * it the same way. One whose key a top-level declaration owns gets no node
         * (cbm_js_pair_name_is_shadowed: a literal the namers do not hold, such as one
         * default-exported or beside a same-named type), so it stays module code. */
        if (!ctx->js_mode && node_kind_is(p, "method_definition")) {
            TSNode mname = ts_node_child_by_field_name(p, "name", TS_LSP_FIELD_LEN("name"));
            char *mk = (!ts_node_is_null(mname) && node_kind_is(mname, "property_identifier") &&
                        !cbm_js_pair_name_is_shadowed(ctx->arena, p, ctx->source, ts_lsp_lang(ctx)))
                           ? node_text(ctx, mname)
                           : NULL;
            if (mk) {
                process_function_body(ctx, p, ts_held_caller_qn(ctx, p, mk), NULL);
            } else {
                process_module_level(ctx, p);
            }
            continue;
        }
        TSNode key = ts_node_child_by_field_name(p, "key", TS_LSP_FIELD_LEN("key"));
        TSNode v = ts_node_child_by_field_name(p, "value", TS_LSP_FIELD_LEN("value"));
        if (!node_kind_is(p, "pair") || ts_node_is_null(v)) {
            process_module_level(ctx, p);
            continue;
        }
        if (node_kind_is(v, "object") && depth < TS_LSP_OBJECT_DEPTH_MAX) {
            process_top_level_object(ctx, v, depth + 1);
            continue;
        }
        if (!ctx->js_mode && node_kind_is(v, "array") && depth < TS_LSP_OBJECT_DEPTH_MAX) {
            process_top_level_array(ctx, v, depth + 1);
            continue;
        }
        char *kname = (!ts_node_is_null(key) && node_kind_is(key, "property_identifier"))
                          ? node_text(ctx, key)
                          : NULL;
        /* A function expression is named by its own name, or is module code when it
         * has none (ts_fn_expr_caller_qn); only an arrow takes the key. */
        if (node_kind_is(v, "function_expression")) {
            const char *own_qn = ts_fn_expr_caller_qn(ctx, v);
            if (own_qn) {
                process_function_body(ctx, v, own_qn, NULL);
            } else {
                process_module_level(ctx, v);
            }
            continue;
        }
        /* A shadowed key's arrow has no node either: module code, as the extractors credit it. */
        if (kname && (node_kind_is(v, "arrow_function") || node_kind_is(v, "function_expression")) &&
            !cbm_js_pair_name_is_shadowed(ctx->arena, v, ctx->source, ts_lsp_lang(ctx))) {
            process_function_body(ctx, v, ts_held_caller_qn(ctx, v, kname), NULL);
            continue;
        }
        process_module_level(ctx, v);
    }
}

/* A top-level list of object literals (`DRIFT_CHECKS: DriftCheck[] = [{...}]`):
 * each element's functions are named per element by the extractors, so walk each
 * element as an object; anything else in the list is module-level code. Sending
 * the whole list to process_module_level credited every element function's calls
 * to the module. */
static void process_top_level_array(TSLSPContext *ctx, TSNode arr, int depth) {
    TSTreeCursor cur = ts_tree_cursor_new(arr);
    if (ts_tree_cursor_goto_first_child(&cur)) {
        do {
            TSNode el = ts_tree_cursor_current_node(&cur);
            if (!ts_node_is_named(el) || node_kind_is(el, "comment")) {
                continue;
            }
            if (node_kind_is(el, "object") && depth < TS_LSP_OBJECT_DEPTH_MAX) {
                process_top_level_object(ctx, el, depth + 1);
            } else {
                process_module_level(ctx, el);
            }
        } while (ts_tree_cursor_goto_next_sibling(&cur));
    }
    ts_tree_cursor_delete(&cur);
}

/* A top-level `const f = () => ...` is a function the extractor names `module.f`:
 * walk its body as one (a function expression goes by its own name). An object
 * literal's functions are walked by key (above). Any other initializer is
 * module-level code. Bindings were made in pass 1. */
static void process_top_level_declaration(TSLSPContext *ctx, TSNode decl) {
    uint32_t n = ts_node_named_child_count(decl);
    for (uint32_t i = 0; i < n; i++) {
        TSNode d = ts_node_named_child(decl, i);
        if (!node_kind_is(d, "variable_declarator"))
            continue;
        TSNode name = ts_node_child_by_field_name(d, "name", TS_LSP_FIELD_LEN("name"));
        TSNode value = ts_node_child_by_field_name(d, "value", TS_LSP_FIELD_LEN("value"));
        if (ts_node_is_null(value))
            continue;
        /* `const c = function named2() {}` is `module.named2`, and an anonymous
         * `const f = function () {}` has no node, so it is module code
         * (ts_fn_expr_caller_qn); only an arrow takes the declarator's name. */
        if (ctx->module_qn && node_kind_is(value, "function_expression")) {
            const char *own_qn = ts_fn_expr_caller_qn(ctx, value);
            if (own_qn) {
                process_function_body(ctx, value, own_qn, NULL);
            } else {
                process_module_level(ctx, value);
            }
            continue;
        }
        if (ctx->module_qn && !ts_node_is_null(name) && node_kind_is(name, "identifier") &&
            (node_kind_is(value, "arrow_function") || node_kind_is(value, "function_expression"))) {
            char *fn = node_text(ctx, name);
            if (fn) {
                process_function_body(
                    ctx, value, cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, fn), NULL);
                continue;
            }
        }
        TSNode lit = ctx->js_mode ? value : ts_unwrap_literal(value);
        if (ctx->module_qn && !ts_node_is_null(lit) && node_kind_is(lit, "object")) {
            process_top_level_object(ctx, lit, 0);
            continue;
        }
        if (!ctx->js_mode && ctx->module_qn && !ts_node_is_null(lit) &&
            node_kind_is(lit, "array")) {
            process_top_level_array(ctx, lit, 0);
            continue;
        }
        process_module_level(ctx, value);
    }
}

void ts_lsp_process_file(TSLSPContext *ctx, TSNode root) {
    if (!ctx || ts_node_is_null(root))
        return;
    if (ctx->dts_mode)
        return;
    cbm_ts_held_reset(); /* a new file's tree: the list-name cache keys on the old one */

    // Collect top-level children once (O(n)); both passes reuse the array.
    // See collect_children: indexing ts_node_child(root,i) here would be O(n²).
    uint32_t kn = 0;
    TSNode *kids = collect_children(ctx->arena, root, &kn);

    // Pass 1: bind module-level declarations into root scope.
    for (uint32_t i = 0; i < kn; i++) {
        TSNode child = kids[i];
        const char *kind = ts_node_type(child);
        if (strcmp(kind, "lexical_declaration") == 0 || strcmp(kind, "variable_declaration") == 0) {
            ts_process_statement(ctx, child);
        } else if (strcmp(kind, "export_statement") == 0) {
            ts_note_exported_context(ctx, child);
        }
    }

    // Pass 2: process functions, methods, and class bodies.
    for (uint32_t i = 0; i < kn; i++) {
        TSNode child = kids[i];
        const char *kind = ts_node_type(child);

        if (strcmp(kind, "function_declaration") == 0) {
            TSNode name = ts_node_child_by_field_name(child, "name", TS_LSP_FIELD_LEN("name"));
            if (ts_node_is_null(name) || !ctx->module_qn)
                continue;
            char *fn = node_text(ctx, name);
            if (!fn)
                continue;
            const char *fqn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, fn);
            process_function_body(ctx, child, fqn, NULL);
        } else if (strcmp(kind, "class_declaration") == 0 || strcmp(kind, "internal_module") == 0) {
            process_node(ctx, child);
        } else if (strcmp(kind, "lexical_declaration") == 0 ||
                   strcmp(kind, "variable_declaration") == 0) {
            process_top_level_declaration(ctx, child);
        } else if (strcmp(kind, "expression_statement") == 0) {
            /* tree-sitter-typescript wraps a namespace declaration in an
             * expression_statement: unwrap that shape. Any other top-level
             * expression is module-level code (a test file's describe()). */
            uint32_t count = ts_node_named_child_count(child);
            bool namespace_decl = false;
            for (uint32_t j = 0; j < count; j++) {
                TSNode inner = ts_node_named_child(child, j);
                if (node_kind_is(inner, "internal_module")) {
                    namespace_decl = true;
                    process_node(ctx, inner);
                }
            }
            if (!namespace_decl)
                process_module_level(ctx, child);
        } else if (strcmp(kind, "export_statement") == 0) {
            /* `@Dec(...) export class X`: the decorators sit on the export. */
            ts_process_class_decorators(ctx, child);
            // Walk the wrapped declaration.
            uint32_t enc = ts_node_named_child_count(child);
            for (uint32_t j = 0; j < enc; j++) {
                TSNode inner = ts_node_named_child(child, j);
                if (ts_node_is_null(inner))
                    continue;
                const char *ik = ts_node_type(inner);
                if (strcmp(ik, "function_declaration") == 0) {
                    TSNode name =
                        ts_node_child_by_field_name(inner, "name", TS_LSP_FIELD_LEN("name"));
                    if (ts_node_is_null(name) || !ctx->module_qn)
                        continue;
                    char *fn = node_text(ctx, name);
                    if (!fn)
                        continue;
                    const char *fqn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, fn);
                    process_function_body(ctx, inner, fqn, NULL);
                } else if (strcmp(ik, "class_declaration") == 0 ||
                           strcmp(ik, "internal_module") == 0) {
                    process_node(ctx, inner);
                } else if (strcmp(ik, "lexical_declaration") == 0 ||
                           strcmp(ik, "variable_declaration") == 0) {
                    process_top_level_declaration(ctx, inner);
                }
            }
        }
    }
    cbm_ts_held_reset(); /* free it too: a worker thread that exits must not hold it */
}

// ── Initialization ────────────────────────────────────────────────────────────

void ts_lsp_init(TSLSPContext *ctx, CBMArena *arena, const char *source, int source_len,
                 const CBMTypeRegistry *registry, const char *module_qn, bool js_mode,
                 bool jsx_mode, bool dts_mode, CBMResolvedCallArray *out) {
    if (!ctx)
        return;
#ifdef CBM_ENABLE_TEST_SEAMS
    g_ts_signature_lookup_work = 0;
    g_ts_max_member_lookup_steps = 0;
    g_ts_max_method_lookup_steps = 0;
#endif
    memset(ctx, 0, sizeof(TSLSPContext));
    ctx->arena = arena;
    ctx->source = source;
    ctx->source_len = source_len;
    ctx->registry = registry;
    ctx->module_qn = module_qn;
    ctx->resolved_calls = out;
    ctx->js_mode = js_mode;
    ctx->jsx_mode = jsx_mode;
    ctx->dts_mode = dts_mode;
    ctx->current_scope = arena ? cbm_scope_push(arena, NULL) : NULL;

    const char *debug_env = getenv("CBM_LSP_DEBUG");
    ctx->debug = (debug_env && debug_env[0]);
}

/* Record the locals the file's `import * as x from '...'` statements bind. The import
 * lists the runners receive do not say how a local was imported (the cross-file one
 * is built from IMPORTS edges), and a namespace import must never be typed as the
 * module's annotated export of the same name: `import * as logger from './log'`
 * beside `export const logger: Logger` would send `logger.flush()` to `Logger`
 * instead of the module's own `flush`. Read from the file's own syntax so all three
 * runners agree without a new parameter. */
static void ts_collect_namespace_imports(TSLSPContext *ctx, TSNode root) {
    /* A cursor, not ts_node_named_child(root, i): that is O(i) per call, so a
     * file of 400k top-level comments made this loop quadratic. */
    TSTreeCursor cur = ts_tree_cursor_new(root);
    bool more = ts_tree_cursor_goto_first_child(&cur);
    for (; more; more = ts_tree_cursor_goto_next_sibling(&cur)) {
        TSNode stmt = ts_tree_cursor_current_node(&cur);
        if (!node_kind_is(stmt, "import_statement"))
            continue;
        uint32_t sc = ts_node_named_child_count(stmt);
        for (uint32_t j = 0; j < sc; j++) {
            TSNode clause = ts_node_named_child(stmt, j);
            if (!node_kind_is(clause, "import_clause"))
                continue;
            uint32_t cc = ts_node_named_child_count(clause);
            for (uint32_t k = 0; k < cc; k++) {
                TSNode ns = ts_node_named_child(clause, k);
                if (!node_kind_is(ns, "namespace_import") || ts_node_named_child_count(ns) == 0)
                    continue;
                char *local = node_text(ctx, ts_node_named_child(ns, ts_node_named_child_count(ns) - 1));
                if (!local || !local[0])
                    continue;
                const char **grown = (const char **)cbm_arena_alloc(
                    ctx->arena, (size_t)(ctx->namespace_import_count + 1) * sizeof(const char *));
                if (!grown) {
                    ts_tree_cursor_delete(&cur);
                    return;
                }
                for (int m = 0; m < ctx->namespace_import_count; m++)
                    grown[m] = ctx->namespace_import_locals[m];
                grown[ctx->namespace_import_count++] = local;
                ctx->namespace_import_locals = grown;
            }
        }
    }
    ts_tree_cursor_delete(&cur);
}

static void ts_note_default_import(TSLSPContext *ctx, char *local) {
    int n = ctx->default_import_count;
    const char **grown =
        local && local[0]
            ? (const char **)cbm_arena_alloc(ctx->arena, (size_t)(n + 1) * sizeof(char *))
            : NULL;
    if (grown) {
        for (int m = 0; m < n; m++)
            grown[m] = ctx->default_import_locals[m];
        grown[n] = local;
        ctx->default_import_locals = grown;
        ctx->default_import_count = n + 1;
    }
}

/* Record the default-import locals: `import B from`, and `import { default as B } from`,
 * which is the same binding. Read from the file's own syntax, as
 * ts_collect_namespace_imports is, so all three runners agree. Renames are in
 * ts_lsp_collect_import_aliases. */
static void ts_collect_default_imports(TSLSPContext *ctx, TSNode root) {
    TSTreeCursor cur = ts_tree_cursor_new(root);
    bool more = ts_tree_cursor_goto_first_child(&cur);
    for (; more; more = ts_tree_cursor_goto_next_sibling(&cur)) {
        TSNode stmt = ts_tree_cursor_current_node(&cur);
        if (!node_kind_is(stmt, "import_statement"))
            continue;
        uint32_t sc = ts_node_named_child_count(stmt);
        for (uint32_t j = 0; j < sc; j++) {
            TSNode clause = ts_node_named_child(stmt, j);
            if (!node_kind_is(clause, "import_clause"))
                continue;
            uint32_t cc = ts_node_named_child_count(clause);
            for (uint32_t k = 0; k < cc; k++) {
                TSNode named = ts_node_named_child(clause, k);
                if (node_kind_is(named, "identifier")) {
                    /* `import B from`, or the B of `import B, { C } from` */
                    ts_note_default_import(ctx, node_text(ctx, named));
                    continue;
                }
                if (!node_kind_is(named, "named_imports"))
                    continue;
                uint32_t nn = ts_node_named_child_count(named);
                for (uint32_t s = 0; s < nn; s++) {
                    TSNode spec = ts_node_named_child(named, s);
                    if (!node_kind_is(spec, "import_specifier"))
                        continue;
                    TSNode orig = ts_node_child_by_field_name(spec, "name", TS_LSP_FIELD_LEN("name"));
                    TSNode alias =
                        ts_node_child_by_field_name(spec, "alias", TS_LSP_FIELD_LEN("alias"));
                    if (ts_node_is_null(orig) || ts_node_is_null(alias))
                        continue;
                    char *member = node_text(ctx, orig);
                    if (member && strcmp(member, "default") == 0)
                        ts_note_default_import(ctx, node_text(ctx, alias));
                }
            }
        }
    }
    ts_tree_cursor_delete(&cur);
}

/* True for `import local from`. */
static bool ts_import_is_default(const TSLSPContext *ctx, const char *local) {
    for (int i = 0; i < ctx->default_import_count; i++) {
        if (ctx->default_import_locals[i] && strcmp(ctx->default_import_locals[i], local) == 0)
            return true;
    }
    return false;
}

/* True when `local` is imported under the name its module exports it by:
 * neither `import { A as local }` nor `import local from`. */
static bool ts_import_binds_own_name(const TSLSPContext *ctx, const char *local) {
    return !ts_import_is_default(ctx, local) &&
           strcmp(ts_import_export_name(ctx, local), local) == 0;
}

enum { TS_IMPORT_FIRST_CAPACITY = 8, TS_SCRATCH_ARENA_BLOCK = 4096 };

void ts_lsp_add_import(TSLSPContext *ctx, const char *local_name, const char *module_qn) {
    if (!ctx || !ctx->arena || !local_name || !module_qn)
        return;
    /* The arrays double when full: copied on every import, a file of thousands of
     * imports was quadratic. */
    if (ctx->import_count == ctx->import_capacity) {
        int capacity = ctx->import_capacity ? ctx->import_capacity * 2 : TS_IMPORT_FIRST_CAPACITY;
        const char **names =
            (const char **)cbm_arena_alloc(ctx->arena, (size_t)capacity * sizeof(const char *));
        const char **qns =
            (const char **)cbm_arena_alloc(ctx->arena, (size_t)capacity * sizeof(const char *));
        if (!names || !qns)
            return;
        for (int i = 0; i < ctx->import_count; i++) {
            CBM_LSP_WORK(1);
            names[i] = ctx->import_local_names ? ctx->import_local_names[i] : NULL;
            qns[i] = ctx->import_module_qns ? ctx->import_module_qns[i] : NULL;
        }
        ctx->import_local_names = names;
        ctx->import_module_qns = qns;
        ctx->import_capacity = capacity;
    }
    ctx->import_local_names[ctx->import_count] = cbm_arena_strdup(ctx->arena, local_name);
    ctx->import_module_qns[ctx->import_count] = cbm_arena_strdup(ctx->arena, module_qn);
    ctx->import_count++;
}

static void ts_lsp_add_import_alias(TSLSPContext *ctx, const char *local, const char *exported) {
    if ((size_t)ctx->renamed_import_count == ctx->renamed_import_capacity) {
        /* The arena retains old arrays: grow geometrically so collecting A
         * aliases retains O(A) pointers instead of O(A squared). */
        size_t capacity = ctx->renamed_import_capacity ? ctx->renamed_import_capacity * 2 : 8;
        const char **locals =
            (const char **)cbm_arena_alloc(ctx->arena, capacity * sizeof(const char *));
        const char **exports =
            (const char **)cbm_arena_alloc(ctx->arena, capacity * sizeof(const char *));
        if (!locals || !exports)
            return;
        for (int i = 0; i < ctx->renamed_import_count; i++) {
            locals[i] = ctx->renamed_import_locals[i];
            exports[i] = ctx->renamed_import_exports[i];
        }
        ctx->renamed_import_locals = locals;
        ctx->renamed_import_exports = exports;
        ctx->renamed_import_capacity = capacity;
    }
    ctx->renamed_import_locals[ctx->renamed_import_count] = local;
    ctx->renamed_import_exports[ctx->renamed_import_count] = exported;
    ctx->renamed_import_count++;
}

/* Record each `import { foo as bar }` binding of the file (#2297). The import
 * map holds only local bindings, so a renamed binding spelled `<module>.bar`,
 * named nothing, and every call through it lost its CALLS edge. Reading the
 * file's own import statements serves the per-file and both cross-file entry
 * points alike. `default as x` keeps today's local-name lookup (a default
 * import binds no exported member name; ts_collect_default_imports lists it);
 * string export names and identity aliases need no entry. A typed literal's
 * functions are named after the variable the EXPORTING file declares, so
 * `S.run()` through `import { SINGLE as S }` reads this list too. Must run
 * before the type passes, which resolve imported type names. */
static void ts_lsp_collect_import_aliases(TSLSPContext *ctx, TSNode root) {
    if (!ctx || !ctx->arena || ts_node_is_null(root) || ctx->import_count == 0)
        return;
    uint32_t kn = 0;
    TSNode *kids = collect_children(ctx->arena, root, &kn);
    for (uint32_t i = 0; i < kn; i++) {
        if (!node_kind_is(kids[i], "import_statement"))
            continue;
        TSNode named = find_first_kind(find_first_kind(kids[i], "import_clause"), "named_imports");
        if (ts_node_is_null(named))
            continue;
        uint32_t sn = 0;
        TSNode *specs = collect_children(ctx->arena, named, &sn);
        for (uint32_t j = 0; j < sn; j++) {
            if (!node_kind_is(specs[j], "import_specifier"))
                continue;
            TSNode name = ts_node_child_by_field_name(specs[j], "name", TS_LSP_FIELD_LEN("name"));
            TSNode alias =
                ts_node_child_by_field_name(specs[j], "alias", TS_LSP_FIELD_LEN("alias"));
            if (!node_kind_is(name, "identifier") || !node_kind_is(alias, "identifier"))
                continue;
            char *exported = node_text(ctx, name);
            char *local = node_text(ctx, alias);
            if (exported && local && strcmp(exported, "default") != 0 &&
                strcmp(exported, local) != 0)
                ts_lsp_add_import_alias(ctx, local, exported);
        }
    }
}

// ── Stdlib seeds (Phase 5 will replace with generator) ────────────────────────

static const CBMType *tt_builtin(CBMArena *a, const char *n) {
    return cbm_type_builtin(a, n);
}
static const CBMType *tt_param(CBMArena *a, const char *n) {
    return cbm_type_type_param(a, n);
}

static void ts_reg_method(CBMTypeRegistry *reg, CBMArena *arena, const char *recv_qn,
                          const char *name, const CBMType *ret_type) {
    CBMRegisteredFunc rf;
    memset(&rf, 0, sizeof(rf));
    rf.qualified_name = cbm_arena_sprintf(arena, "%s.%s", recv_qn, name);
    rf.short_name = cbm_arena_strdup(arena, name);
    rf.receiver_type = cbm_arena_strdup(arena, recv_qn);
    rf.min_params = -1;
    const CBMType *rets[2] = {ret_type ? ret_type : cbm_type_unknown(), NULL};
    rf.signature = cbm_type_func(arena, NULL, NULL, rets);
    cbm_registry_add_func(reg, rf);
}

static void reg_type_with_methods(CBMTypeRegistry *reg, CBMArena *arena, const char *qn,
                                  const char *short_name, const char **type_params,
                                  const char **method_names, const CBMType **method_returns) {
    CBMRegisteredType rt;
    memset(&rt, 0, sizeof(rt));
    rt.qualified_name = cbm_arena_strdup(arena, qn);
    rt.short_name = cbm_arena_strdup(arena, short_name);
    rt.type_param_names = type_params;
    if (method_names) {
        int count = 0;
        while (method_names[count])
            count++;
        const char **mqns =
            (const char **)cbm_arena_alloc(arena, (size_t)(count + 1) * sizeof(const char *));
        const char **mnames_copy =
            (const char **)cbm_arena_alloc(arena, (size_t)(count + 1) * sizeof(const char *));
        if (mqns && mnames_copy) {
            for (int i = 0; i < count; i++) {
                mnames_copy[i] = cbm_arena_strdup(arena, method_names[i]);
                mqns[i] = cbm_arena_sprintf(arena, "%s.%s", qn, method_names[i]);
            }
            mnames_copy[count] = NULL;
            mqns[count] = NULL;
            rt.method_names = mnames_copy;
            rt.method_qns = mqns;
        }
    }
    cbm_registry_add_type(reg, rt);

    if (method_names && method_returns) {
        for (int i = 0; method_names[i]; i++) {
            ts_reg_method(reg, arena, qn, method_names[i], method_returns[i]);
        }
    }
}

static void ts_stdlib_register_all(CBMTypeRegistry *reg, CBMArena *arena);

// Every function registered here is a builtin, and is flagged so: its QN is the bare
// `console.log`, which the graph lookup would otherwise retry with the project prefix and
// bind to a project module that happens to be called `console`. add_func only appends,
// so the range [first, func_count) is exactly this call's registrations.
void cbm_ts_stdlib_register(CBMTypeRegistry *reg, CBMArena *arena) {
    if (!reg || !arena)
        return;
    int first = reg->func_count;
    ts_stdlib_register_all(reg, arena);
    for (int i = first; i < reg->func_count; i++) {
        reg->funcs[i].flags |= CBM_FUNC_FLAG_TS_BUILTIN;
    }
}

static void ts_stdlib_register_all(CBMTypeRegistry *reg, CBMArena *arena) {
    const CBMType *t_string = tt_builtin(arena, "string");
    const CBMType *t_number = tt_builtin(arena, "number");
    const CBMType *t_boolean = tt_builtin(arena, "boolean");
    const CBMType *t_void = tt_builtin(arena, "void");
    const CBMType *t_unknown = cbm_type_unknown();

    // Array<T>: minimal method surface for v1.
    {
        const CBMType *tparam_T = tt_param(arena, "T");
        const CBMType *tparam_U = tt_param(arena, "U");
        const char **tparams = (const char **)cbm_arena_alloc(arena, 2 * sizeof(const char *));
        tparams[0] = "T";
        tparams[1] = NULL;
        static const char *methods[] = {
            "push",    "pop",      "shift",   "unshift", "slice",  "splice", "concat",    "join",
            "indexOf", "includes", "forEach", "map",     "filter", "find",   "findIndex", "reduce",
            "some",    "every",    "sort",    "reverse", "at",     "flat",   "flatMap",   NULL,
        };
        const CBMType *returns[24];
        const CBMType *t_T = tparam_T;
        const CBMType *t_arr_T_args[2] = {t_T, NULL};
        const CBMType *t_arr_T = cbm_type_template(arena, "Array", t_arr_T_args, 1);
        returns[0] = t_number;  // push
        returns[1] = t_T;       // pop
        returns[2] = t_T;       // shift
        returns[3] = t_number;  // unshift
        returns[4] = t_arr_T;   // slice
        returns[5] = t_arr_T;   // splice
        returns[6] = t_arr_T;   // concat
        returns[7] = t_string;  // join
        returns[8] = t_number;  // indexOf
        returns[9] = t_boolean; // includes
        returns[10] = t_void;   // forEach
        returns[11] =
            cbm_type_template(arena, "Array", (const CBMType *[]){tparam_U, NULL}, 1); // map<U>
        returns[12] = t_arr_T;                                                         // filter
        returns[13] = t_T;                                                             // find
        returns[14] = t_number;                                                        // findIndex
        returns[15] = tparam_U;                                                        // reduce<U>
        returns[16] = t_boolean;                                                       // some
        returns[17] = t_boolean;                                                       // every
        returns[18] = t_arr_T;                                                         // sort
        returns[19] = t_arr_T;                                                         // reverse
        returns[20] = t_T;                                                             // at
        returns[21] = t_arr_T;                                                         // flat
        returns[22] = t_arr_T;                                                         // flatMap
        returns[23] = NULL;
        reg_type_with_methods(reg, arena, "Array", "Array", tparams, methods, returns);

        // Patch the registered Array.{forEach,map,filter,find,findIndex,some,every,
        // flatMap,sort,reduce} signatures with a typed callback (x: T) => U so that
        // contextual typing can bind the callback's first param to T inside the
        // closure body. We rebuild rf.signature carrying through the existing return
        // type. This unlocks `arr.map(x => x.length)`-style resolution.
        const char *p_names[] = {"callback", NULL};
        struct {
            const char *method;
            const CBMType *ret;
            const CBMType *cb_param0;
            const CBMType *cb_ret;
        } cb_specs[] = {
            {"forEach", t_void, t_T, t_void},
            {"map", returns[11], t_T, tparam_U},
            {"filter", t_arr_T, t_T, t_boolean},
            {"find", t_T, t_T, t_boolean},
            {"findIndex", t_number, t_T, t_boolean},
            {"some", t_boolean, t_T, t_boolean},
            {"every", t_boolean, t_T, t_boolean},
            {"flatMap", t_arr_T, t_T, tparam_U},
            {"sort", t_arr_T, t_T, t_number},
            {"reduce", tparam_U, t_T, tparam_U},
            {NULL, NULL, NULL, NULL},
        };
        for (int ci = 0; cb_specs[ci].method; ci++) {
            // Build callback FUNC type: (x: T) => returnType
            const CBMType *cb_param_types[2] = {cb_specs[ci].cb_param0, NULL};
            const CBMType *cb_returns[2] = {cb_specs[ci].cb_ret, NULL};
            const char *cb_param_names[2] = {"x", NULL};
            const CBMType *cb_func =
                cbm_type_func(arena, cb_param_names, cb_param_types, cb_returns);

            // Rebuild Array.<method>'s signature with this callback as param 0.
            const CBMType *outer_param_types[2] = {cb_func, NULL};
            const CBMType *outer_returns[2] = {cb_specs[ci].ret, NULL};
            const CBMType *new_sig =
                cbm_type_func(arena, p_names, outer_param_types, outer_returns);

            // Find Array.<method> in the registry and patch its signature.
            char *qn = cbm_arena_sprintf(arena, "Array.%s", cb_specs[ci].method);
            for (int fi = 0; fi < reg->func_count; fi++) {
                if (reg->funcs[fi].qualified_name &&
                    strcmp(reg->funcs[fi].qualified_name, qn) == 0) {
                    reg->funcs[fi].signature = new_sig;
                    break;
                }
            }
        }
    }

    // Promise<T>
    {
        const CBMType *tparam_T = tt_param(arena, "T");
        const char **tparams = (const char **)cbm_arena_alloc(arena, 2 * sizeof(const char *));
        tparams[0] = "T";
        tparams[1] = NULL;
        static const char *methods[] = {"then", "catch", "finally", NULL};
        const CBMType *returns[4];
        const CBMType *t_promise_T_args[2] = {tparam_T, NULL};
        const CBMType *t_promise_T = cbm_type_template(arena, "Promise", t_promise_T_args, 1);
        returns[0] = t_promise_T;
        returns[1] = t_promise_T;
        returns[2] = t_promise_T;
        returns[3] = NULL;
        reg_type_with_methods(reg, arena, "Promise", "Promise", tparams, methods, returns);
    }

    // Map<K,V>
    {
        const char **tparams = (const char **)cbm_arena_alloc(arena, 3 * sizeof(const char *));
        tparams[0] = "K";
        tparams[1] = "V";
        tparams[2] = NULL;
        static const char *methods[] = {"get", "set", "has", "delete", "clear", "forEach", NULL};
        const CBMType *returns[7] = {
            tt_param(arena, "V"),
            cbm_type_template(arena, "Map",
                              (const CBMType *[]){tt_param(arena, "K"), tt_param(arena, "V"), NULL},
                              2),
            t_boolean,
            t_boolean,
            t_void,
            t_void,
            NULL,
        };
        reg_type_with_methods(reg, arena, "Map", "Map", tparams, methods, returns);
    }

    // Set<T>
    {
        const char **tparams = (const char **)cbm_arena_alloc(arena, 2 * sizeof(const char *));
        tparams[0] = "T";
        tparams[1] = NULL;
        static const char *methods[] = {"add", "has", "delete", "clear", "forEach", NULL};
        const CBMType *returns[6] = {
            cbm_type_template(arena, "Set", (const CBMType *[]){tt_param(arena, "T"), NULL}, 1),
            t_boolean,
            t_boolean,
            t_void,
            t_void,
            NULL,
        };
        reg_type_with_methods(reg, arena, "Set", "Set", tparams, methods, returns);
    }

    // Iterator<T> / Iterable<T>
    {
        const CBMType *tparam_T = tt_param(arena, "T");
        const char **tparams = (const char **)cbm_arena_alloc(arena, 2 * sizeof(const char *));
        tparams[0] = "T";
        tparams[1] = NULL;
        // IteratorResult<T> is loose — we fold it to T-or-undefined via the iterator method's
        // return.
        static const char *iter_methods[] = {"next", "return", "throw", NULL};
        const CBMType *iter_returns[4] = {tparam_T, tparam_T, tparam_T, NULL};
        reg_type_with_methods(reg, arena, "Iterator", "Iterator", tparams, iter_methods,
                              iter_returns);

        const CBMType *iter_t =
            cbm_type_template(arena, "Iterator", (const CBMType *[]){tparam_T, NULL}, 1);
        static const char *iterable_methods[] = {NULL}; // [Symbol.iterator] not modeled by name
        const CBMType *iterable_returns[1] = {NULL};
        (void)iter_t;
        reg_type_with_methods(reg, arena, "Iterable", "Iterable", tparams, iterable_methods,
                              iterable_returns);
    }

    // AsyncIterator<T> / AsyncIterable<T> — methods return Promise<T>
    {
        const CBMType *tparam_T = tt_param(arena, "T");
        const char **tparams = (const char **)cbm_arena_alloc(arena, 2 * sizeof(const char *));
        tparams[0] = "T";
        tparams[1] = NULL;
        const CBMType *prom_T =
            cbm_type_template(arena, "Promise", (const CBMType *[]){tparam_T, NULL}, 1);
        static const char *methods[] = {"next", "return", "throw", NULL};
        const CBMType *returns[4] = {prom_T, prom_T, prom_T, NULL};
        reg_type_with_methods(reg, arena, "AsyncIterator", "AsyncIterator", tparams, methods,
                              returns);
        reg_type_with_methods(reg, arena, "AsyncIterable", "AsyncIterable", tparams, methods,
                              returns);
    }

    // Generator<T> — extends Iterator<T> with yield-based methods.
    {
        const CBMType *tparam_T = tt_param(arena, "T");
        const char **tparams = (const char **)cbm_arena_alloc(arena, 2 * sizeof(const char *));
        tparams[0] = "T";
        tparams[1] = NULL;
        static const char *methods[] = {"next", "return", "throw", NULL};
        const CBMType *returns[4] = {tparam_T, tparam_T, tparam_T, NULL};
        reg_type_with_methods(reg, arena, "Generator", "Generator", tparams, methods, returns);
        reg_type_with_methods(reg, arena, "AsyncGenerator", "AsyncGenerator", tparams, methods,
                              returns);
    }

    // String prototype methods (most common).
    {
        static const char *methods[] = {
            "charAt",      "charCodeAt",  "concat",     "includes",  "indexOf",
            "lastIndexOf", "padStart",    "padEnd",     "repeat",    "replace",
            "slice",       "split",       "startsWith", "endsWith",  "substring",
            "toLowerCase", "toUpperCase", "trim",       "trimStart", "trimEnd",
            "match",       "matchAll",    "normalize",  "at",        NULL,
        };
        // Simplified: most string methods return string or boolean — fold to string for v1.
        int mc = 0;
        while (methods[mc])
            mc++;
        const CBMType **returns =
            (const CBMType **)cbm_arena_alloc(arena, (size_t)(mc + 1) * sizeof(const CBMType *));
        for (int i = 0; i < mc; i++) {
            // booleans: includes, startsWith, endsWith
            const char *m = methods[i];
            if (strcmp(m, "includes") == 0 || strcmp(m, "startsWith") == 0 ||
                strcmp(m, "endsWith") == 0) {
                returns[i] = t_boolean;
            } else if (strcmp(m, "indexOf") == 0 || strcmp(m, "lastIndexOf") == 0 ||
                       strcmp(m, "charCodeAt") == 0) {
                returns[i] = t_number;
            } else if (strcmp(m, "split") == 0) {
                returns[i] =
                    cbm_type_template(arena, "Array", (const CBMType *[]){t_string, NULL}, 1);
            } else {
                returns[i] = t_string;
            }
        }
        returns[mc] = NULL;
        reg_type_with_methods(reg, arena, "String", "String", NULL, methods, returns);
    }

    // console — used so frequently that resolving `console.log` directly is high value.
    {
        static const char *methods[] = {"log", "error", "warn", "info", "debug", NULL};
        const CBMType *returns[6] = {t_void, t_void, t_void, t_void, t_void, NULL};
        reg_type_with_methods(reg, arena, "console", "console", NULL, methods, returns);
    }

    // JSON namespace.
    {
        static const char *methods[] = {"parse", "stringify", NULL};
        const CBMType *returns[3] = {t_unknown, t_string, NULL};
        reg_type_with_methods(reg, arena, "JSON", "JSON", NULL, methods, returns);
    }

    // Object — constructor namespace methods that are commonly chained.
    {
        static const char *methods[] = {"keys",     "values", "entries",        "assign", "freeze",
                                        "isFrozen", "create", "getPrototypeOf", NULL};
        const CBMType *returns[9] = {
            cbm_type_template(arena, "Array", (const CBMType *[]){t_string, NULL}, 1),
            cbm_type_template(arena, "Array", (const CBMType *[]){t_unknown, NULL}, 1),
            cbm_type_template(arena, "Array", (const CBMType *[]){t_unknown, NULL}, 1),
            t_unknown,
            t_unknown,
            t_boolean,
            t_unknown,
            t_unknown,
            NULL,
        };
        reg_type_with_methods(reg, arena, "Object", "Object", NULL, methods, returns);
    }

    // Number wrapper class (so `(42).toString()` and similar resolve).
    {
        static const char *methods[] = {
            "toString", "toFixed", "toExponential", "toPrecision", "valueOf", NULL,
        };
        const CBMType *returns[6] = {t_string, t_string, t_string, t_string, t_number, NULL};
        reg_type_with_methods(reg, arena, "Number", "Number", NULL, methods, returns);
    }

    // Boolean wrapper class.
    {
        static const char *methods[] = {"toString", "valueOf", NULL};
        const CBMType *returns[3] = {t_string, t_boolean, NULL};
        reg_type_with_methods(reg, arena, "Boolean", "Boolean", NULL, methods, returns);
    }

    // Date wrapper class — common date operations.
    {
        static const char *methods[] = {
            "toISOString", "toString", "toJSON",      "toDateString", "toTimeString",
            "getTime",     "valueOf",  "getFullYear", "getMonth",     "getDate",
            "getDay",      "getHours", "getMinutes",  "getSeconds",   "getMilliseconds",
            "setFullYear", "setMonth", "setDate",     "setHours",     "setMinutes",
            "setSeconds",  NULL,
        };
        int mc = 0;
        while (methods[mc])
            mc++;
        const CBMType **returns =
            (const CBMType **)cbm_arena_alloc(arena, (size_t)(mc + 1) * sizeof(const CBMType *));
        for (int i = 0; i < mc; i++) {
            const char *m = methods[i];
            if (strcmp(m, "toISOString") == 0 || strcmp(m, "toString") == 0 ||
                strcmp(m, "toJSON") == 0 || strcmp(m, "toDateString") == 0 ||
                strcmp(m, "toTimeString") == 0) {
                returns[i] = t_string;
            } else {
                returns[i] = t_number;
            }
        }
        returns[mc] = NULL;
        reg_type_with_methods(reg, arena, "Date", "Date", NULL, methods, returns);
    }

    // RegExp wrapper class.
    {
        static const char *methods[] = {"test", "exec", "toString", "compile", NULL};
        const CBMType *returns[5] = {t_boolean, t_unknown, t_string, t_unknown, NULL};
        reg_type_with_methods(reg, arena, "RegExp", "RegExp", NULL, methods, returns);
    }

    // Error class — used heavily in `throw new Error(...)` and catch handlers.
    {
        static const char *methods[] = {"toString", NULL};
        const CBMType *returns[2] = {t_string, NULL};
        reg_type_with_methods(reg, arena, "Error", "Error", NULL, methods, returns);
    }

    // Math namespace — static math operations.
    {
        static const char *methods[] = {
            "floor", "ceil", "round", "trunc",  "abs",   "sqrt", "cbrt", "pow",  "exp",
            "log",   "log2", "log10", "sin",    "cos",   "tan",  "asin", "acos", "atan",
            "atan2", "min",  "max",   "random", "hypot", "sign", NULL,
        };
        int mc = 0;
        while (methods[mc])
            mc++;
        const CBMType **returns =
            (const CBMType **)cbm_arena_alloc(arena, (size_t)(mc + 1) * sizeof(const CBMType *));
        for (int i = 0; i < mc; i++)
            returns[i] = t_number;
        returns[mc] = NULL;
        reg_type_with_methods(reg, arena, "Math", "Math", NULL, methods, returns);
    }

    // Static methods that don't fit reg_type_with_methods cleanly:
    // Promise.resolve(x): Promise<T> — generic in T derived from arg type
    // Promise.all(promises): Promise<T[]>
    // Promise.reject(reason): Promise<never>
    // Array.from(iter): Array<T>
    // Array.isArray(x): boolean
    // Array.of(...items): Array<T>
    {
        const CBMType *tparam_T = tt_param(arena, "T");
        const CBMType *t_T = tparam_T;
        const CBMType *prom_T =
            cbm_type_template(arena, "Promise", (const CBMType *[]){t_T, NULL}, 1);
        const CBMType *arr_T = cbm_type_template(arena, "Array", (const CBMType *[]){t_T, NULL}, 1);
        const CBMType *prom_arr_T =
            cbm_type_template(arena, "Promise", (const CBMType *[]){arr_T, NULL}, 1);
        ts_reg_method(reg, arena, "Promise", "resolve", prom_T);
        ts_reg_method(reg, arena, "Promise", "all", prom_arr_T);
        ts_reg_method(reg, arena, "Promise", "reject", prom_T);
        ts_reg_method(reg, arena, "Promise", "race", prom_T);
        ts_reg_method(reg, arena, "Promise", "allSettled", prom_arr_T);

        ts_reg_method(reg, arena, "Array", "from", arr_T);
        ts_reg_method(reg, arena, "Array", "isArray", t_boolean);
        ts_reg_method(reg, arena, "Array", "of", arr_T);
    }

    // ── DOM essentials ───────────────────────────────────────────────────────
    // Element + Document + Window + Event + Response cover the most-used DOM
    // surface for browser TS code. Hand-curated subset; full lib.dom.d.ts would
    // be Phase 5 (generator).
    {
        // EventTarget base
        static const char *et_methods[] = {
            "addEventListener",
            "removeEventListener",
            "dispatchEvent",
            NULL,
        };
        const CBMType *et_returns[4] = {t_void, t_void, t_boolean, NULL};
        reg_type_with_methods(reg, arena, "EventTarget", "EventTarget", NULL, et_methods,
                              et_returns);

        // Node
        static const char *node_methods[] = {
            "appendChild",   "removeChild",      "replaceChild",        "cloneNode",     "contains",
            "hasChildNodes", "addEventListener", "removeEventListener", "dispatchEvent", NULL,
        };
        const CBMType *node_t = cbm_type_named(arena, "Node");
        const CBMType *node_returns[10] = {
            node_t, node_t, node_t, node_t, t_boolean, t_boolean, t_void, t_void, t_boolean, NULL,
        };
        reg_type_with_methods(reg, arena, "Node", "Node", NULL, node_methods, node_returns);

        // Element
        static const char *el_methods[] = {
            "getAttribute",
            "setAttribute",
            "removeAttribute",
            "hasAttribute",
            "querySelector",
            "querySelectorAll",
            "closest",
            "matches",
            "appendChild",
            "removeChild",
            "replaceChild",
            "addEventListener",
            "removeEventListener",
            "dispatchEvent",
            "getBoundingClientRect",
            "scrollIntoView",
            "focus",
            "blur",
            "click",
            "remove",
            NULL,
        };
        const CBMType *el_t = cbm_type_named(arena, "Element");
        const CBMType *nodelist_t =
            cbm_type_template(arena, "NodeList", (const CBMType *[]){el_t, NULL}, 1);
        const CBMType *el_returns[21] = {
            t_string,  t_void, t_void, t_boolean, el_t,   nodelist_t, el_t,
            t_boolean, el_t,   el_t,   el_t,      t_void, t_void,     t_boolean,
            t_unknown, t_void, t_void, t_void,    t_void, t_void,     NULL,
        };
        reg_type_with_methods(reg, arena, "Element", "Element", NULL, el_methods, el_returns);

        // HTMLElement (extends Element)
        static const char *html_methods[] = {
            "getAttribute",
            "setAttribute",
            "querySelector",
            "querySelectorAll",
            "closest",
            "addEventListener",
            "removeEventListener",
            "click",
            "focus",
            "blur",
            "remove",
            NULL,
        };
        const CBMType *html_t = cbm_type_named(arena, "HTMLElement");
        const CBMType *html_returns[12] = {
            t_string, t_void,
            html_t,   cbm_type_template(arena, "NodeList", (const CBMType *[]){html_t, NULL}, 1),
            html_t,   t_void,
            t_void,   t_void,
            t_void,   t_void,
            t_void,   NULL,
        };
        reg_type_with_methods(reg, arena, "HTMLElement", "HTMLElement", NULL, html_methods,
                              html_returns);

        // Document
        static const char *doc_methods[] = {
            "getElementById",
            "querySelector",
            "querySelectorAll",
            "getElementsByClassName",
            "getElementsByTagName",
            "createElement",
            "createTextNode",
            "createDocumentFragment",
            "addEventListener",
            "removeEventListener",
            NULL,
        };
        const CBMType *doc_returns[11] = {
            html_t,
            html_t,
            cbm_type_template(arena, "NodeList", (const CBMType *[]){html_t, NULL}, 1),
            cbm_type_template(arena, "HTMLCollection", (const CBMType *[]){html_t, NULL}, 1),
            cbm_type_template(arena, "HTMLCollection", (const CBMType *[]){html_t, NULL}, 1),
            html_t,
            node_t,
            node_t,
            t_void,
            t_void,
            NULL,
        };
        reg_type_with_methods(reg, arena, "Document", "Document", NULL, doc_methods, doc_returns);

        // Event
        static const char *event_methods[] = {
            "preventDefault", "stopPropagation", "stopImmediatePropagation", "composedPath", NULL,
        };
        const CBMType *event_returns[5] = {
            t_void,
            t_void,
            t_void,
            cbm_type_template(
                arena, "Array",
                (const CBMType *[]){
                    et_methods[0] ? cbm_type_named(arena, "EventTarget") : t_unknown, NULL},
                1),
            NULL,
        };
        reg_type_with_methods(reg, arena, "Event", "Event", NULL, event_methods, event_returns);

        // Response (fetch API)
        static const char *resp_methods[] = {
            "json", "text", "blob", "arrayBuffer", "formData", "clone", NULL,
        };
        const CBMType *resp_returns[7] = {
            cbm_type_template(arena, "Promise", (const CBMType *[]){t_unknown, NULL}, 1),
            cbm_type_template(arena, "Promise", (const CBMType *[]){t_string, NULL}, 1),
            cbm_type_template(arena, "Promise", (const CBMType *[]){t_unknown, NULL}, 1),
            cbm_type_template(arena, "Promise", (const CBMType *[]){t_unknown, NULL}, 1),
            cbm_type_template(arena, "Promise", (const CBMType *[]){t_unknown, NULL}, 1),
            cbm_type_named(arena, "Response"),
            NULL,
        };
        reg_type_with_methods(reg, arena, "Response", "Response", NULL, resp_methods, resp_returns);

        // Window
        static const char *win_methods[] = {
            "addEventListener",
            "removeEventListener",
            "alert",
            "confirm",
            "prompt",
            "fetch",
            "setTimeout",
            "clearTimeout",
            "setInterval",
            "clearInterval",
            "requestAnimationFrame",
            "cancelAnimationFrame",
            NULL,
        };
        const CBMType *win_returns[13] = {
            t_void,
            t_void,
            t_void,
            t_boolean,
            t_string,
            cbm_type_template(arena, "Promise",
                              (const CBMType *[]){cbm_type_named(arena, "Response"), NULL}, 1),
            t_number,
            t_void,
            t_number,
            t_void,
            t_number,
            t_void,
            NULL,
        };
        reg_type_with_methods(reg, arena, "Window", "Window", NULL, win_methods, win_returns);
    }
}

#define TS_MEMBER_OBJECT_LEVEL_MAX 8 /* = the extractor's TS_NESTED_OBJECT_TYPE_DEPTH_MAX */

/* Register `qn` as an auto-created member-object type (no Class def of its own). */
static void ts_add_member_object_type(CBMTypeRegistry *reg, const char *qn) {
    CBMRegisteredType auto_rt;
    memset(&auto_rt, 0, sizeof(auto_rt));
    auto_rt.qualified_name = qn;
    const char *short_name = strrchr(qn, '.');
    auto_rt.short_name = short_name ? short_name + 1 : qn;
    auto_rt.is_member_object = true;
    cbm_registry_add_type(reg, auto_rt);
}

/* The levels between a minted member's receiver and the type that declares it. The
 * extractor mints a Method only for a function, so in `db: { cronJobState: {
 * findUnique(): T } }` the receiver `T.db.cronJobState` is registered (it receives
 * findUnique) but the level `T.db`, which holds no function directly, receives
 * nothing, and `deps.db` would stay unknown. Walk up from `recv` and register every
 * unregistered level as a member-object type, but only when the walk reaches a
 * registered type within the nesting cap: a prefix that is a module path (an object
 * literal's member, `mod.api.list`) never reaches one, so it registers nothing.
 * Returns how many types it added. */
static int ts_register_member_object_levels(CBMArena *arena, CBMTypeRegistry *reg,
                                            const char *recv) {
    const char *levels[TS_MEMBER_OBJECT_LEVEL_MAX];
    int n = 0;
    size_t len = strlen(recv);
    for (;;) {
        while (len > 0 && recv[len - 1] != '.')
            len--;
        if (len <= 1)
            return 0; /* no registered ancestor: not a nested member object */
        len--;        /* drop the '.' */
        const char *prefix = cbm_arena_strndup(arena, recv, len);
        if (!prefix)
            return 0;
        if (cbm_registry_lookup_type(reg, prefix))
            break;
        if (n == TS_MEMBER_OBJECT_LEVEL_MAX)
            return 0;
        levels[n++] = prefix;
    }
    for (int i = 0; i < n; i++)
        ts_add_member_object_type(reg, levels[i]);
    return n;
}

/* The level walk again for one of this file's Method receivers, once ast_sweep_shapes
 * has registered the file's type aliases: an object-type alias (`type Nest = { outer:
 * { mid: { inner: { ping(): T } } } }`) is not a type until the sweep, so the walk made
 * at def registration found no ancestor for its levels. Only an auto-registered
 * member-object receiver is walked. */
static void ts_register_levels_after_sweep(CBMArena *arena, CBMTypeRegistry *reg,
                                           const char *recv) {
    if (!recv)
        return;
    const CBMRegisteredType *rt = cbm_registry_lookup_type(reg, recv);
    if (rt && rt->is_member_object)
        ts_register_member_object_levels(arena, reg, recv);
}

/* ts_register_levels_after_sweep for each Method of `module_qn` in a cross def list. */
static void ts_register_module_levels_after_sweep(CBMArena *arena, CBMTypeRegistry *reg,
                                                  const char *module_qn, const CBMLSPDef *defs,
                                                  int def_count) {
    if (!module_qn)
        return;
    for (int i = 0; i < def_count; i++) {
        const CBMLSPDef *d = &defs[i];
        if (d->label && strcmp(d->label, "Method") == 0 && d->def_module_qn &&
            strcmp(d->def_module_qn, module_qn) == 0)
            ts_register_levels_after_sweep(arena, reg, d->receiver_type);
    }
}

// ── Single-file entry point ───────────────────────────────────────────────────

/* The next function after `row` (-1: the first) whose receiver is `owner`, in
 * registration order: by name over `receivers` when it could be listed, else by
 * a scan. */
static int ts_receiver_row_next(const CBMTypeRegistry *reg, CBMNameRows *rows, CBMArena *arena,
                                const char **receivers, const char *owner, int row) {
    if (receivers) {
        return row < 0 ? cbm_name_rows_first(rows, arena, receivers, reg->func_count, owner)
                       : cbm_name_rows_next(rows, receivers, reg->func_count, owner, row);
    }
    for (int fi = row + 1; fi < reg->func_count; fi++) {
        CBM_LSP_WORK(1);
        if (reg->funcs[fi].receiver_type && strcmp(reg->funcs[fi].receiver_type, owner) == 0)
            return fi;
    }
    return -1;
}

// Build a registry from result->defs: register Class/Interface as types; Function/Method
// as funcs. Walks AST briefly for class fields/extends.
static void register_file_defs(CBMArena *arena, CBMTypeRegistry *reg, CBMFileResult *result,
                               const char *module_qn) {
    for (int i = 0; i < result->defs.count; i++) {
        CBMDefinition *d = &result->defs.items[i];
        if (!d->qualified_name || !d->name || !d->label)
            continue;

        if (strcmp(d->label, "Class") == 0 || strcmp(d->label, "Interface") == 0) {
            CBMRegisteredType rt;
            memset(&rt, 0, sizeof(rt));
            rt.qualified_name = d->qualified_name;
            rt.short_name = d->name;
            rt.is_interface = (strcmp(d->label, "Interface") == 0);
            // base_classes → embedded_types (extends/implements).
            if (d->base_classes) {
                int bc = 0;
                while (d->base_classes[bc])
                    bc++;
                if (bc > 0) {
                    const char **emb = (const char **)cbm_arena_alloc(
                        arena, (size_t)(bc + 1) * sizeof(const char *));
                    if (emb) {
                        for (int j = 0; j < bc; j++) {
                            const char *b = d->base_classes[j];
                            // For TS, extract_defs returns base text like "extends Animal"
                            // or "extends Foo<Bar>" (raw class_heritage node text). Strip
                            // the keyword and pull the first identifier.
                            if (b) {
                                while (*b == ' ' || *b == '\t' || *b == '\n')
                                    b++;
                                if (strncmp(b, "extends", 7) == 0 &&
                                    (b[7] == ' ' || b[7] == '\t')) {
                                    b += 7;
                                }
                                if (strncmp(b, "implements", 10) == 0 &&
                                    (b[10] == ' ' || b[10] == '\t')) {
                                    b += 10;
                                }
                                while (*b == ' ' || *b == '\t' || *b == '\n')
                                    b++;
                                size_t bl = 0;
                                while (b[bl] && b[bl] != ' ' && b[bl] != ',' && b[bl] != '<' &&
                                       b[bl] != '(' && b[bl] != '\n' && b[bl] != '\t')
                                    bl++;
                                if (bl == 0) {
                                    emb[j] = NULL;
                                    continue;
                                }
                                char *base_name = cbm_arena_strndup(arena, b, bl);
                                if (strchr(base_name, '.') == NULL) {
                                    emb[j] =
                                        cbm_arena_sprintf(arena, "%s.%s", module_qn, base_name);
                                } else {
                                    emb[j] = base_name;
                                }
                            } else {
                                emb[j] = NULL;
                            }
                        }
                        emb[bc] = NULL;
                        rt.embedded_types = emb;
                    }
                }
            }
            cbm_registry_add_type(reg, rt);
        } else if (strcmp(d->label, "Function") == 0 || strcmp(d->label, "Method") == 0) {
            CBMRegisteredFunc rf;
            memset(&rf, 0, sizeof(rf));
            rf.qualified_name = d->qualified_name;
            rf.short_name = d->name;
            rf.min_params = -1;

            // Build return type list.
            //
            // For TS, prefer the RAW d->return_type text over d->return_types[]: the
            // latter is post-cleaned via extract_defs.c::clean_type_name which truncates
            // at the first '<' (so `Promise<number>` becomes `Promise`, losing the
            // generic args). The raw text preserves generics; parse_ts_type_text strips
            // the leading `:` annotation prefix.
            const CBMType **rets = NULL;
            if (d->return_type && d->return_type[0]) {
                rets = (const CBMType **)cbm_arena_alloc(arena, 2 * sizeof(const CBMType *));
                if (rets) {
                    rets[0] = parse_ts_type_text(arena, d->return_type, module_qn);
                    rets[1] = NULL;
                }
            } else if (d->return_types) {
                int n = 0;
                while (d->return_types[n])
                    n++;
                if (n > 0) {
                    rets = (const CBMType **)cbm_arena_alloc(arena, (size_t)(n + 1) *
                                                                        sizeof(const CBMType *));
                    if (rets) {
                        for (int j = 0; j < n; j++) {
                            rets[j] = parse_ts_type_text(arena, d->return_types[j], module_qn);
                        }
                        rets[n] = NULL;
                    }
                }
            }
            /* The counted occurrence-preserving carrier wins even when its
             * explicit count is zero. Legacy names are only safe alongside the
             * legacy fallback because the two legacy projections share shape. */
            bool has_ordered_params =
                d->signature_param_types != NULL || d->signature_param_count > 0;
            const CBMType **params_t = NULL;
            const char **param_names = NULL;
            if (has_ordered_params) {
                CBMTSLSPSignatureParserContext param_parser_ctx = {module_qn};
                params_t = cbm_type_materialize_signature_params(
                    arena, d->signature_param_types, d->signature_param_count,
                    cbm_ts_lsp_parse_signature_param_text, &param_parser_ctx);
            } else {
                params_t = parse_param_types_array(arena, d->param_types, module_qn);
                param_names = d->param_names;
            }
            rf.signature = cbm_type_func(arena, param_names, params_t, rets);

            // Methods: deduce receiver from QN ("module.Class.method" → receiver "module.Class").
            if (strcmp(d->label, "Method") == 0) {
                const char *dot = strrchr(d->qualified_name, '.');
                if (dot && dot != d->qualified_name) {
                    char *recv = cbm_arena_strndup(arena, d->qualified_name,
                                                   (size_t)(dot - d->qualified_name));
                    rf.receiver_type = recv;

                    // Ensure the receiver type is registered (auto-create if missing).
                    const CBMRegisteredType *existing = cbm_registry_lookup_type(reg, recv);
                    if (!existing) {
                        ts_add_member_object_type(reg, recv);
                        ts_register_member_object_levels(arena, reg, recv);
                    }
                }
            }

            cbm_registry_add_func(reg, rf);
        }
    }

    // Second pass: attach method_names / method_qns to each registered type from
    // the registered methods. Lets dispatch find them via lookup_member_type.
    // A type's methods are found by receiver name (lsp_name_rows.h): a scan of every
    // function per type made a file of classes quadratic. The functions do not
    // change in this pass.
    CBMArena rows_arena;
    cbm_arena_init_lazy(&rows_arena, TS_SCRATCH_ARENA_BLOCK);
    CBMNameRows receiver_rows = {0};
    const char **receivers = reg->func_count > 0
                                 ? (const char **)cbm_arena_alloc(
                                       &rows_arena, (size_t)reg->func_count * sizeof(*receivers))
                                 : NULL;
    for (int fi = 0; receivers && fi < reg->func_count; fi++)
        receivers[fi] = reg->funcs[fi].receiver_type;
    for (int ti = 0; ti < reg->type_count; ti++) {
        CBMRegisteredType *rt = &reg->types[ti];
        if (!rt->qualified_name)
            continue;
        const char *owner = rt->qualified_name;

        // Count methods first.
        int mcount = 0;
        for (int fi = ts_receiver_row_next(reg, &receiver_rows, &rows_arena, receivers, owner, -1);
             fi >= 0;
             fi = ts_receiver_row_next(reg, &receiver_rows, &rows_arena, receivers, owner, fi)) {
            mcount++;
        }
        if (mcount == 0)
            continue;

        const char **mnames =
            (const char **)cbm_arena_alloc(arena, (size_t)(mcount + 1) * sizeof(const char *));
        const char **mqns =
            (const char **)cbm_arena_alloc(arena, (size_t)(mcount + 1) * sizeof(const char *));
        if (!mnames || !mqns)
            continue;
        int idx = 0;
        for (int fi = ts_receiver_row_next(reg, &receiver_rows, &rows_arena, receivers, owner, -1);
             fi >= 0 && idx < mcount;
             fi = ts_receiver_row_next(reg, &receiver_rows, &rows_arena, receivers, owner, fi)) {
            const CBMRegisteredFunc *f = &reg->funcs[fi];
            mnames[idx] = f->short_name;
            mqns[idx] = f->qualified_name;
            idx++;
        }
        mnames[mcount] = NULL;
        mqns[mcount] = NULL;
        rt->method_names = mnames;
        rt->method_qns = mqns;
    }
    cbm_arena_destroy(&rows_arena);
}

// AST walk stacks for the passes below. The first chunk lives on the C stack, the
// same 256 slots the old fixed arrays used; a wider pending set grows on the heap
// through cbm_walk_stack_reserve and is released when the walk ends, so nothing
// is cut from the per-file result arena. A fixed cap used to stop pushing without
// a word, which skipped every top-level declaration past the 256th and left the
// return walk short of returns it had never reached (#2388).
enum { TS_WALK_STACK_INLINE = 256 };

static int ts_walk_pending_count(int top, uint32_t count, const char *walker) {
    if (top < 0 || count > (uint32_t)(INT_MAX - top)) {
        char pending[24];
        snprintf(pending, sizeof(pending), "%llu", (unsigned long long)count + (unsigned)top);
        cbm_log_error("extract.walk_stack_alloc_failed", "walker", walker, "pending", pending);
        return -1;
    }
    return top + (int)count;
}

#ifdef CBM_ENABLE_TEST_SEAMS
int cbm_ts_lsp_test_walk_pending_count(int top, uint32_t count) {
    return ts_walk_pending_count(top, count, "ts_lsp_test");
}
#endif

// Push every child of n in cursor order (one O(N) pass). The walk pops the stack,
// so children are visited last-child first: the order these walks have always
// used. False means the stack could not grow; cbm_walk_stack_reserve has logged it.
static bool ts_walk_push_children(TSNode **stack, int *cap, int *top, TSNode n,
                                  const TSNode *inline_buf, const char *walker) {
    uint32_t count = ts_node_child_count(n);
    if (count == 0)
        return true;
    int need = ts_walk_pending_count(*top, count, walker);
    if (need < 0 ||
        !cbm_walk_stack_reserve((void **)stack, cap, need, sizeof(TSNode), inline_buf, walker))
        return false;
    TSTreeCursor cursor = ts_tree_cursor_new(n);
    if (ts_tree_cursor_goto_first_child(&cursor)) {
        uint32_t pushed = 0;
        do {
            (*stack)[(*top)++] = ts_tree_cursor_current_node(&cursor);
            pushed++;
        } while (pushed < count && ts_tree_cursor_goto_next_sibling(&cursor));
    }
    ts_tree_cursor_delete(&cursor);
    return true;
}

static bool ts_walk_push(TSNode **stack, int *cap, int *top, TSNode n, const TSNode *inline_buf,
                         const char *walker) {
    int need = ts_walk_pending_count(*top, 1, walker);
    if (need < 0 ||
        !cbm_walk_stack_reserve((void **)stack, cap, need, sizeof(TSNode), inline_buf, walker))
        return false;
    (*stack)[(*top)++] = n;
    return true;
}

// Find a `return EXPR` inside a body and evaluate EXPR's type. Children are visited
// last-child first, so of several returns the one latest in the body is tried
// first; the first one that resolves wins. Returns UNKNOWN if the body has no
// return, every return is unresolvable, or the walk stack could not grow.
static const CBMType *infer_return_type_from_body(TSLSPContext *ctx, TSNode body) {
    if (ts_node_is_null(body))
        return cbm_type_unknown();

    TSNode inline_stack[TS_WALK_STACK_INLINE];
    TSNode *stack = inline_stack;
    int cap = TS_WALK_STACK_INLINE;
    int top = 0;
    const CBMType *found = cbm_type_unknown();
    stack[top++] = body;
    while (top > 0) {
        TSNode n = stack[--top];
        if (ts_node_is_null(n))
            continue;
        const char *k = ts_node_type(n);
        if (strcmp(k, "return_statement") == 0) {
            // The first named child is the return expression (if any).
            uint32_t rnc = ts_node_named_child_count(n);
            if (rnc == 0)
                continue;
            TSNode expr = ts_node_named_child(n, 0);
            if (ts_node_is_null(expr))
                continue;
            const CBMType *t = ts_eval_expr_type(ctx, expr);
            if (t && !cbm_type_is_unknown(t)) {
                found = t;
                break;
            }
            continue;
        }
        // Don't recurse into nested function bodies — their returns belong to them.
        if (strcmp(k, "function_declaration") == 0 || strcmp(k, "function_expression") == 0 ||
            strcmp(k, "arrow_function") == 0 || strcmp(k, "method_definition") == 0)
            continue;

        if (!ts_walk_push_children(&stack, &cap, &top, n, inline_stack, "ts_lsp_return_walk"))
            break; // "unknown" is the safe answer for a walk that could not finish
    }
    cbm_walk_stack_release(stack, inline_stack);
    return found;
}

// These two AST passes patch the FIRST matching local registration, even when
// the general registry index prefers the last duplicate. Do not follow fallback
// or copy its entries into the overlay. The snapshot lives only across these
// passes, which mutate signatures but never append or rename registered funcs.
typedef struct {
    CBMRegisteredFunc **slots;
    size_t capacity;
} TSSignatureIndex;

static void ts_signature_work(void) {
#ifdef CBM_ENABLE_TEST_SEAMS
    g_ts_signature_lookup_work++;
#endif
}

static size_t ts_signature_slot(const TSSignatureIndex *index, const char *qn) {
    uint64_t hash = 0xcbf29ce484222325ULL;
    for (const unsigned char *p = (const unsigned char *)qn; *p; p++) {
        hash ^= *p;
        hash *= 0x100000001b3ULL;
    }
    size_t slot = (size_t)hash & (index->capacity - 1);
    for (;;) {
        ts_signature_work();
        if (!index->slots[slot] || strcmp(index->slots[slot]->qualified_name, qn) == 0)
            return slot;
        slot = (slot + 1) & (index->capacity - 1);
    }
}

static TSSignatureIndex ts_signature_index(CBMTypeRegistry *reg) {
    TSSignatureIndex index = {0};
    if (reg->func_count <= 0 || (size_t)reg->func_count > SIZE_MAX / 2)
        return index;
    size_t capacity = 16;
    while (capacity < (size_t)reg->func_count * 2) {
        if (capacity > SIZE_MAX / 2)
            return index;
        capacity *= 2;
    }
    if (capacity > SIZE_MAX / sizeof(*index.slots))
        return index;
    index.slots = cbm_alloc(CBM_MEM_CLASS_EXTRACT, capacity * sizeof(*index.slots));
    if (!index.slots)
        return index; // Preserve the original lookup on allocation failure.
    index.capacity = capacity;
    memset(index.slots, 0, capacity * sizeof(*index.slots));
    for (int i = 0; i < reg->func_count; i++) {
        ts_signature_work();
        CBMRegisteredFunc *func = &reg->funcs[i];
        if (!func->qualified_name)
            continue;
        size_t slot = ts_signature_slot(&index, func->qualified_name);
        if (!index.slots[slot])
            index.slots[slot] = func;
    }
    return index;
}

static CBMRegisteredFunc *ts_signature_func(CBMTypeRegistry *reg, const TSSignatureIndex *index,
                                            const char *qn) {
    if (!qn)
        return NULL;
    if (index->slots)
        return index->slots[ts_signature_slot(index, qn)];
    for (int i = 0; i < reg->func_count; i++) {
        ts_signature_work();
        if (reg->funcs[i].qualified_name && strcmp(reg->funcs[i].qualified_name, qn) == 0)
            return &reg->funcs[i];
    }
    return NULL;
}

#ifdef CBM_ENABLE_TEST_SEAMS
int cbm_ts_lsp_test_signature_func_index(CBMTypeRegistry *reg, const char *qn) {
    TSSignatureIndex index = ts_signature_index(reg);
    CBMRegisteredFunc *func = ts_signature_func(reg, &index, qn);
    int result = func ? (int)(func - reg->funcs) : -1;
    cbm_free(CBM_MEM_CLASS_EXTRACT, index.slots);
    return result;
}
#endif

// Rebuild a function's CBMRegisteredFunc signature from the AST directly. extract_defs
// only handles type_identifier / generic_type / predefined_type for params, so function
// types (`(x: Foo) => void`), object types, tuple types etc. are missing from
// def->param_types. This pass walks the AST and rebuilds signatures from scratch.
//
// Called after `register_file_defs` so the func entries already exist; we only mutate
// in place.
static void rebuild_signatures_from_ast(TSLSPContext *ctx, TSNode root, CBMTypeRegistry *reg,
                                        const TSSignatureIndex *index) {
    if (ts_node_is_null(root) || !reg || !ctx->module_qn)
        return;

    // Seeded with every top-level child, so a file with more than 256 of them
    // needs the growing stack (see TS_WALK_STACK_INLINE). If it cannot grow, the
    // walk stops and the declarations not yet reached keep extract_defs' signature.
    TSNode inline_stack[TS_WALK_STACK_INLINE];
    TSNode *stack = inline_stack;
    int cap = TS_WALK_STACK_INLINE;
    int top = 0;
    bool walking =
        ts_walk_push_children(&stack, &cap, &top, root, inline_stack, "ts_lsp_rebuild_signatures");

    while (walking && top > 0) {
        TSNode n = stack[--top];
        if (ts_node_is_null(n))
            continue;
        const char *k = ts_node_type(n);

        // Recurse into export_statement and class bodies.
        if (strcmp(k, "export_statement") == 0 || strcmp(k, "class_body") == 0) {
            walking = ts_walk_push_children(&stack, &cap, &top, n, inline_stack,
                                            "ts_lsp_rebuild_signatures");
            continue;
        }
        if (strcmp(k, "class_declaration") == 0) {
            TSNode body = ts_node_child_by_field_name(n, "body", TS_LSP_FIELD_LEN("body"));
            if (!ts_node_is_null(body))
                walking = ts_walk_push(&stack, &cap, &top, body, inline_stack,
                                       "ts_lsp_rebuild_signatures");
            continue;
        }

        bool is_func = (strcmp(k, "function_declaration") == 0);
        bool is_method = (strcmp(k, "method_definition") == 0);
        if (!is_func && !is_method)
            continue;

        TSNode name_node = ts_node_child_by_field_name(n, "name", TS_LSP_FIELD_LEN("name"));
        if (ts_node_is_null(name_node))
            continue;
        char *fname = node_text(ctx, name_node);
        if (!fname)
            continue;

        // Resolve this declaration's FQN to find its registered func.
        const char *fqn = NULL;
        if (is_func) {
            fqn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, fname);
        } else {
            // Method: climb to enclosing class_declaration.
            TSNode parent = ts_node_parent(n);
            while (!ts_node_is_null(parent) &&
                   strcmp(ts_node_type(parent), "class_declaration") != 0) {
                parent = ts_node_parent(parent);
            }
            if (ts_node_is_null(parent))
                continue;
            TSNode cn = ts_node_child_by_field_name(parent, "name", TS_LSP_FIELD_LEN("name"));
            if (ts_node_is_null(cn))
                continue;
            char *cname = node_text(ctx, cn);
            if (!cname)
                continue;
            fqn = cbm_arena_sprintf(ctx->arena, "%s.%s.%s", ctx->module_qn, cname, fname);
        }

        // Rebuild parameters from AST.
        TSNode params =
            ts_node_child_by_field_name(n, "parameters", TS_LSP_FIELD_LEN("parameters"));
        const char *p_names[32] = {0};
        const CBMType *p_types[32] = {0};
        int pc = 0;
        if (!ts_node_is_null(params)) {
            uint32_t pnc = ts_node_named_child_count(params);
            for (uint32_t i = 0; i < pnc && pc < 31; i++) {
                TSNode p = ts_node_named_child(params, i);
                if (ts_node_is_null(p))
                    continue;
                const char *pk = ts_node_type(p);
                if (strcmp(pk, "required_parameter") != 0 && strcmp(pk, "optional_parameter") != 0)
                    continue;

                // Param name.
                TSNode pat = ts_node_child_by_field_name(p, "pattern", TS_LSP_FIELD_LEN("pattern"));
                if (ts_node_is_null(pat)) {
                    pat = ts_node_child_by_field_name(p, "name", TS_LSP_FIELD_LEN("name"));
                }
                /* A destructured parameter (`({ onPick }: Props)`, a component's props)
                 * still holds its position and type; its pattern text is its name. */
                if (ts_node_is_null(pat) ||
                    (strcmp(ts_node_type(pat), "identifier") != 0 &&
                     strcmp(ts_node_type(pat), "object_pattern") != 0 &&
                     strcmp(ts_node_type(pat), "array_pattern") != 0))
                    continue;
                char *pn = node_text(ctx, pat);
                if (!pn)
                    continue;

                // Param type.
                const CBMType *pt = cbm_type_unknown();
                TSNode tann = ts_node_child_by_field_name(p, "type", TS_LSP_FIELD_LEN("type"));
                if (ts_node_is_null(tann)) {
                    // Fall back to kind-based search.
                    uint32_t pcnt = ts_node_named_child_count(p);
                    for (uint32_t j = 0; j < pcnt; j++) {
                        TSNode c = ts_node_named_child(p, j);
                        if (!ts_node_is_null(c) &&
                            strcmp(ts_node_type(c), "type_annotation") == 0) {
                            tann = c;
                            break;
                        }
                    }
                }
                if (!ts_node_is_null(tann)) {
                    TSNode tch = (strcmp(ts_node_type(tann), "type_annotation") == 0)
                                     ? ts_node_named_child(tann, 0)
                                     : tann;
                    if (!ts_node_is_null(tch))
                        pt = ts_parse_type_node(ctx, tch);
                }

                p_names[pc] = pn;
                p_types[pc] = pt;
                pc++;
            }
        }
        p_names[pc] = NULL;
        p_types[pc] = NULL;

        // Rebuild return type from AST.
        const CBMType *ret = cbm_type_unknown();
        TSNode rt_node =
            ts_node_child_by_field_name(n, "return_type", TS_LSP_FIELD_LEN("return_type"));
        if (!ts_node_is_null(rt_node)) {
            TSNode tch = (strcmp(ts_node_type(rt_node), "type_annotation") == 0)
                             ? ts_node_named_child(rt_node, 0)
                             : rt_node;
            if (!ts_node_is_null(tch))
                ret = ts_parse_type_node(ctx, tch);
        }

        // Build new signature and patch in registry.
        const CBMType *rets[2] = {ret, NULL};
        const CBMType *new_sig = cbm_type_func(ctx->arena, p_names, p_types, rets);
        CBMRegisteredFunc *func = ts_signature_func(reg, index, fqn);
        if (func) {
            // Preserve the ret type if AST gave UNKNOWN but the existing reg sig had one.
            if (cbm_type_is_unknown(ret) && func->signature &&
                func->signature->kind == CBM_TYPE_FUNC && func->signature->data.func.return_types &&
                func->signature->data.func.return_types[0] &&
                !cbm_type_is_unknown(func->signature->data.func.return_types[0])) {
                const CBMType *preserved[2] = {func->signature->data.func.return_types[0], NULL};
                new_sig = cbm_type_func(ctx->arena, p_names, p_types, preserved);
            }
            func->signature = new_sig;
        }
    }
    cbm_walk_stack_release(stack, inline_stack);
}

// Convert NAMED references to TYPE_PARAM for any function whose declaration has a
// `type_parameters` block. Without this, generic functions like `function id<T>(x: T): T`
// register T as NAMED("module.T") instead of TYPE_PARAM("T"), defeating substitution.
static void convert_signature_type_params(TSLSPContext *ctx, TSNode root, CBMTypeRegistry *reg,
                                          const TSSignatureIndex *index) {
    if (ts_node_is_null(root) || !reg || !ctx->module_qn)
        return;

    // Walk: function_declaration, class_declaration { method_definition }, plus exported.
    // Seeded with every top-level child, so a file with more than 256 of them needs
    // the growing stack (see TS_WALK_STACK_INLINE). If it cannot grow, the walk stops
    // and the generics not yet reached keep their NAMED parameters.
    TSNode inline_stack[TS_WALK_STACK_INLINE];
    TSNode *stack = inline_stack;
    int cap = TS_WALK_STACK_INLINE;
    int top = 0;
    bool walking =
        ts_walk_push_children(&stack, &cap, &top, root, inline_stack, "ts_lsp_type_params");

    while (walking && top > 0) {
        TSNode n = stack[--top];
        if (ts_node_is_null(n))
            continue;
        const char *k = ts_node_type(n);

        // Recurse into export_statement and class_body.
        if (strcmp(k, "export_statement") == 0 || strcmp(k, "class_body") == 0) {
            walking =
                ts_walk_push_children(&stack, &cap, &top, n, inline_stack, "ts_lsp_type_params");
            continue;
        }
        if (strcmp(k, "class_declaration") == 0) {
            TSNode body = ts_node_child_by_field_name(n, "body", TS_LSP_FIELD_LEN("body"));
            if (!ts_node_is_null(body))
                walking =
                    ts_walk_push(&stack, &cap, &top, body, inline_stack, "ts_lsp_type_params");
            continue;
        }

        bool is_func = (strcmp(k, "function_declaration") == 0);
        bool is_method = (strcmp(k, "method_definition") == 0);
        if (!is_func && !is_method)
            continue;

        TSNode tparams =
            ts_node_child_by_field_name(n, "type_parameters", TS_LSP_FIELD_LEN("type_parameters"));
        if (ts_node_is_null(tparams))
            continue;

        // Collect type param names.
        const char *names[16] = {0};
        const CBMType *args[16] = {0};
        int tpc = 0;
        uint32_t tnc = ts_node_named_child_count(tparams);
        for (uint32_t i = 0; i < tnc && tpc < 15; i++) {
            TSNode tp = ts_node_named_child(tparams, i);
            if (ts_node_is_null(tp))
                continue;
            // type_parameter has child name (type_identifier or identifier).
            TSNode tname = ts_node_child_by_field_name(tp, "name", TS_LSP_FIELD_LEN("name"));
            if (ts_node_is_null(tname)) {
                // First named child fallback.
                if (ts_node_named_child_count(tp) > 0) {
                    tname = ts_node_named_child(tp, 0);
                }
            }
            if (ts_node_is_null(tname))
                continue;
            char *nm = node_text(ctx, tname);
            if (!nm)
                continue;
            names[tpc] = nm;
            args[tpc] = cbm_type_type_param(ctx->arena, nm);
            tpc++;
        }
        names[tpc] = NULL;
        args[tpc] = NULL;
        if (tpc == 0)
            continue;

        // Resolve the function's QN.
        TSNode name_node = ts_node_child_by_field_name(n, "name", TS_LSP_FIELD_LEN("name"));
        if (ts_node_is_null(name_node))
            continue;
        char *fname = node_text(ctx, name_node);
        if (!fname)
            continue;

        // For methods, the receiver class must be in QN. For free functions, just module.
        const char *fqn = NULL;
        if (is_func) {
            fqn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, fname);
        } else {
            // Climb to enclosing class_declaration.
            TSNode parent = ts_node_parent(n);
            while (!ts_node_is_null(parent) &&
                   strcmp(ts_node_type(parent), "class_declaration") != 0) {
                parent = ts_node_parent(parent);
            }
            if (ts_node_is_null(parent))
                continue;
            TSNode cn = ts_node_child_by_field_name(parent, "name", TS_LSP_FIELD_LEN("name"));
            if (ts_node_is_null(cn))
                continue;
            char *cname = node_text(ctx, cn);
            if (!cname)
                continue;
            fqn = cbm_arena_sprintf(ctx->arena, "%s.%s.%s", ctx->module_qn, cname, fname);
        }

        // Patch the registered func's signature: rewrite NAMED → TYPE_PARAM.
        CBMRegisteredFunc *func = ts_signature_func(reg, index, fqn);
        if (func) {
            const CBMType *old_sig = func->signature;
            if (!old_sig)
                continue;
            const CBMType *new_sig = cbm_type_substitute(ctx->arena, old_sig, names, args);
            if (new_sig)
                func->signature = new_sig;
            // Also store the type_param_names for later overload-by-types use.
            const char **stored = (const char **)cbm_arena_alloc(
                ctx->arena, (size_t)(tpc + 1) * sizeof(const char *));
            if (stored) {
                for (int ti = 0; ti < tpc; ti++)
                    stored[ti] = names[ti];
                stored[tpc] = NULL;
                func->type_param_names = stored;
            }
        }
    }
    cbm_walk_stack_release(stack, inline_stack);
}

// Build once after shape registration, then release before later passes may
// grow the registry. This keeps per-file lookup storage out of the result arena.
static void refine_ast_signatures(TSLSPContext *ctx, TSNode root, CBMTypeRegistry *reg) {
    TSSignatureIndex index = ts_signature_index(reg);
    rebuild_signatures_from_ast(ctx, root, reg, &index);
    convert_signature_type_params(ctx, root, reg, &index);
    cbm_free(CBM_MEM_CLASS_EXTRACT, index.slots);
}

// Parse a JSDoc comment block for `@param {T} name` and `@returns {T}` tags. For each
// match, returns the type as a parsed CBMType. Used in `js_mode` to infer signatures
// for JavaScript files where there are no inline type annotations.
//
// Pragmatic v1: scans the comment text linearly. Handles:
//   * @param {T} name — description
//   * @returns {T} — description
//   * @return {T}
// Skips: nested braces in the type, complex JSDoc syntax (callback definitions,
//        @typedef, etc.). Falls back gracefully on UNKNOWN.
typedef struct {
    const char *name;
    const CBMType *type;
} JSDocParam;

static void parse_jsdoc_block(TSLSPContext *ctx, const char *text, size_t len,
                              JSDocParam *out_params, int *out_param_count, int max_params,
                              const CBMType **out_return) {
    *out_return = NULL;
    *out_param_count = 0;
    if (!text || len == 0)
        return;

    const char *end = text + len;
    const char *p = text;
    while (p < end) {
        // Find next `@` that introduces a tag.
        while (p < end && *p != '@')
            p++;
        if (p >= end)
            return;
        p++; // skip @

        // Match "param" or "returns"/"return".
        const char *tag_start = p;
        while (p < end && (*p >= 'a' && *p <= 'z'))
            p++;
        size_t tag_len = (size_t)(p - tag_start);
        bool is_param = (tag_len == 5 && memcmp(tag_start, "param", 5) == 0);
        bool is_return = ((tag_len == 7 && memcmp(tag_start, "returns", 7) == 0) ||
                          (tag_len == 6 && memcmp(tag_start, "return", 6) == 0));
        if (!is_param && !is_return)
            continue;

        // Skip whitespace.
        while (p < end && (*p == ' ' || *p == '\t'))
            p++;
        if (p >= end || *p != '{')
            continue;
        p++; // skip {
        const char *type_start = p;
        int depth = 1;
        while (p < end && depth > 0) {
            if (*p == '{')
                depth++;
            else if (*p == '}')
                depth--;
            if (depth > 0)
                p++;
        }
        if (p >= end || *p != '}')
            continue;
        size_t type_len = (size_t)(p - type_start);
        char *type_text = cbm_arena_strndup(ctx->arena, type_start, type_len);
        const CBMType *parsed = parse_ts_type_text(ctx->arena, type_text, ctx->module_qn);
        p++; // skip }

        if (is_return) {
            *out_return = parsed;
            continue;
        }

        // Param: skip whitespace then read name.
        while (p < end && (*p == ' ' || *p == '\t'))
            p++;
        const char *name_start = p;
        while (p < end && ((*p >= 'a' && *p <= 'z') || (*p >= 'A' && *p <= 'Z') ||
                           (*p >= '0' && *p <= '9') || *p == '_' || *p == '$' || *p == '.'))
            p++;
        size_t name_len = (size_t)(p - name_start);
        if (name_len == 0)
            continue;
        if (*out_param_count < max_params) {
            char *nm = cbm_arena_strndup(ctx->arena, name_start, name_len);
            out_params[*out_param_count].name = nm;
            out_params[*out_param_count].type = parsed;
            (*out_param_count)++;
        }
    }
}

// For each function_declaration in `js_mode` with a JSDoc-style comment immediately
// before it, parse the comment and patch the registered func's signature.
static void apply_jsdoc_signatures(TSLSPContext *ctx, TSNode root, CBMTypeRegistry *reg) {
    if (!ctx->js_mode || ts_node_is_null(root) || !reg || !ctx->module_qn)
        return;

    uint32_t kn = 0;
    TSNode *kids = collect_children(ctx->arena, root, &kn);
    for (uint32_t i = 0; i < kn; i++) {
        TSNode n = kids[i];
        if (strcmp(ts_node_type(n), "function_declaration") != 0)
            continue;

        // Find the immediate preceding comment sibling (skip whitespace nodes which
        // tree-sitter doesn't expose as named children, but unnamed children may include
        // comment nodes).
        TSNode prev = {0};
        for (int j = (int)i - 1; j >= 0; j--) {
            TSNode candidate = kids[j];
            const char *ck = ts_node_type(candidate);
            if (strcmp(ck, "comment") == 0) {
                prev = candidate;
                break;
            }
            // Anything else: stop — JSDoc must be immediately preceding.
            if (ts_node_is_named(candidate))
                break;
        }
        if (ts_node_is_null(prev))
            continue;

        // Get comment text and check JSDoc shape (`/** ... */`).
        char *ctext = node_text(ctx, prev);
        if (!ctext)
            continue;
        size_t clen = strlen(ctext);
        if (clen < 4 || ctext[0] != '/' || ctext[1] != '*' || ctext[2] != '*')
            continue;

        JSDocParam params[16];
        int pcount = 0;
        const CBMType *ret = NULL;
        parse_jsdoc_block(ctx, ctext + 3, clen - 3, params, &pcount, 16, &ret);

        // Resolve the function's QN and patch the registered signature.
        TSNode name_node = ts_node_child_by_field_name(n, "name", TS_LSP_FIELD_LEN("name"));
        if (ts_node_is_null(name_node))
            continue;
        char *fname = node_text(ctx, name_node);
        if (!fname)
            continue;
        const char *fqn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, fname);

        /* The loop patches the first registration of fqn; start there. */
        const CBMRegisteredFunc *own = cbm_registry_first_own_func(reg, fqn);
        for (int fi = own ? (int)(own - reg->funcs) : reg->func_count; fi < reg->func_count; fi++) {
            if (!reg->funcs[fi].qualified_name)
                continue;
            if (strcmp(reg->funcs[fi].qualified_name, fqn) != 0)
                continue;
            const CBMType *old_sig = reg->funcs[fi].signature;
            const CBMType **rets = NULL;
            if (ret && !cbm_type_is_unknown(ret)) {
                rets = (const CBMType **)cbm_arena_alloc(ctx->arena, 2 * sizeof(const CBMType *));
                if (rets) {
                    rets[0] = ret;
                    rets[1] = NULL;
                }
            } else if (old_sig && old_sig->kind == CBM_TYPE_FUNC) {
                rets = old_sig->data.func.return_types;
            }
            const CBMType **params_arr = NULL;
            const char **param_names_arr = NULL;
            if (pcount > 0) {
                params_arr = (const CBMType **)cbm_arena_alloc(
                    ctx->arena, (size_t)(pcount + 1) * sizeof(const CBMType *));
                param_names_arr = (const char **)cbm_arena_alloc(
                    ctx->arena, (size_t)(pcount + 1) * sizeof(const char *));
                if (params_arr && param_names_arr) {
                    for (int j = 0; j < pcount; j++) {
                        params_arr[j] = params[j].type;
                        param_names_arr[j] = params[j].name;
                    }
                    params_arr[pcount] = NULL;
                    param_names_arr[pcount] = NULL;
                }
            } else if (old_sig && old_sig->kind == CBM_TYPE_FUNC) {
                params_arr = old_sig->data.func.param_types;
                param_names_arr = old_sig->data.func.param_names;
            }
            reg->funcs[fi].signature = cbm_type_func(ctx->arena, param_names_arr, params_arr, rets);
            break;
        }
    }
}

// infer_return_type_from_body evaluated `return { service }` in the MODULE scope, so a
// local such as `const service = new Svc()` was unknown and every field of a returned
// object literal came back unknown. That is the usual test-factory shape
// (`function makeService() { const service = new X(...); return { service, prisma }; }`).
// Bind the parameters and the body's top-level declarations in a throwaway scope first.
// Declarations nested in blocks are not bound; evaluation records nothing, so this
// binds types only and emits no calls.
static const CBMType *infer_return_with_locals(TSLSPContext *ctx, TSNode decl, TSNode body) {
    CBMScope *saved = ctx->current_scope;
    ctx->current_scope = cbm_scope_push(ctx->arena, saved);
    TSNode params = ts_node_child_by_field_name(decl, "parameters", TS_LSP_FIELD_LEN("parameters"));
    if (!ts_node_is_null(params)) {
        uint32_t pn = ts_node_named_child_count(params);
        for (uint32_t i = 0; i < pn; i++)
            bind_parameter(ctx, ts_node_named_child(params, i));
    }
    /* `x => ...`: the lone parameter shadows any outer `x`, untyped. */
    TSNode single = ts_node_child_by_field_name(decl, "parameter", TS_LSP_FIELD_LEN("parameter"));
    if (node_kind_is(single, "identifier")) {
        char *pn = node_text(ctx, single);
        if (pn)
            cbm_scope_bind(ctx->current_scope, pn, cbm_type_unknown());
    }
    if (node_kind_is(body, "statement_block")) {
        uint32_t sn = ts_node_named_child_count(body);
        for (uint32_t i = 0; i < sn; i++) {
            TSNode st = ts_node_named_child(body, i);
            if (!node_kind_is(st, "lexical_declaration") &&
                !node_kind_is(st, "variable_declaration"))
                continue;
            uint32_t dn = ts_node_named_child_count(st);
            for (uint32_t j = 0; j < dn; j++) {
                TSNode d = ts_node_named_child(st, j);
                if (node_kind_is(d, "variable_declarator"))
                    bind_variable_declarator(ctx, d);
            }
        }
    }
    /* An expression-bodied arrow (`() => new X()`) has no return statement. */
    const CBMType *t = node_kind_is(body, "statement_block") ? infer_return_type_from_body(ctx, body)
                                                             : ts_eval_expr_type(ctx, body);
    ctx->current_scope = saved;
    return t;
}

static void infer_implicit_return_of(TSLSPContext *ctx, CBMTypeRegistry *reg, TSNode decl,
                                     TSNode name_node, TSNode body, bool single_only);

// For each top-level function_declaration whose registered signature has no return type,
// infer it from the body and rebuild the signature. This mirrors typescript-go's
// implicit return-type inference at a coarse level (single-return common case).
// A top-level `const make = () => {...}` / `async () => {...}` / `function () {...}`
// (TypeScript only) is the same factory spelled as a value: the usual shape of an
// exported test fixture (`export const fixture = async () => { ...; return { owner }; }`),
// whose object return ts_publish_inferred_returns then publishes, so another file's
// `(await fixture()).owner.signUp()` links. Its own file already reads it
// (ts_local_helper_signature); it is skipped when the module registers its name more
// than once (a nested helper shares the QN), as the patch could land on the other one.
static void infer_implicit_returns(TSLSPContext *ctx, TSNode root, CBMTypeRegistry *reg) {
    if (ts_node_is_null(root) || !reg || !ctx->module_qn)
        return;
    uint32_t kn = 0;
    TSNode *kids = collect_children(ctx->arena, root, &kn);

    for (uint32_t i = 0; i < kn; i++) {
        TSNode n = kids[i];
        const char *k = ts_node_type(n);

        TSNode decl = n;
        if (strcmp(k, "export_statement") == 0) {
            TSNode d =
                ts_node_child_by_field_name(n, "declaration", TS_LSP_FIELD_LEN("declaration"));
            if (!ts_node_is_null(d)) {
                decl = d;
                k = ts_node_type(decl);
            }
        }

        if (strcmp(k, "lexical_declaration") == 0 && !ctx->js_mode) {
            uint32_t dn = ts_node_named_child_count(decl);
            for (uint32_t j = 0; j < dn; j++) {
                TSNode vd = ts_node_named_child(decl, j);
                if (!node_kind_is(vd, "variable_declarator"))
                    continue;
                TSNode vname = ts_node_child_by_field_name(vd, "name", TS_LSP_FIELD_LEN("name"));
                TSNode val = ts_node_child_by_field_name(vd, "value", TS_LSP_FIELD_LEN("value"));
                if (!node_kind_is(vname, "identifier") ||
                    !(node_kind_is(val, "arrow_function") ||
                      node_kind_is(val, "function_expression") || node_kind_is(val, "function")) ||
                    !ts_node_is_null(
                        ts_node_child_by_field_name(vd, "type", TS_LSP_FIELD_LEN("type"))) ||
                    !ts_node_is_null(ts_node_child_by_field_name(val, "return_type",
                                                                 TS_LSP_FIELD_LEN("return_type"))))
                    continue;
                TSNode vbody = ts_node_child_by_field_name(val, "body", TS_LSP_FIELD_LEN("body"));
                if (!ts_node_is_null(vbody))
                    infer_implicit_return_of(ctx, reg, val, vname, vbody, true);
            }
            continue;
        }

        if (strcmp(k, "function_declaration") != 0)
            continue;

        TSNode name_node = ts_node_child_by_field_name(decl, "name", TS_LSP_FIELD_LEN("name"));
        TSNode body = ts_node_child_by_field_name(decl, "body", TS_LSP_FIELD_LEN("body"));
        if (ts_node_is_null(name_node) || ts_node_is_null(body))
            continue;
        infer_implicit_return_of(ctx, reg, decl, name_node, body, false);
    }
}

/* One function of infer_implicit_returns: `decl` holds its parameters, `body` its body.
 * `single_only`: leave it when the registry holds `name` more than once. */
static void infer_implicit_return_of(TSLSPContext *ctx, CBMTypeRegistry *reg, TSNode decl,
                                     TSNode name_node, TSNode body, bool single_only) {
    {
        char *fname = node_text(ctx, name_node);
        if (!fname)
            return;
        const char *fqn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, fname);
        const CBMRegisteredFunc *existing = cbm_registry_lookup_func(reg, fqn);
        if (!existing)
            return;
        if (single_only) {
            int same = 0;
            for (int fi = 0; fi < reg->func_count && same < 2; fi++) {
                if (reg->funcs[fi].qualified_name &&
                    strcmp(reg->funcs[fi].qualified_name, fqn) == 0)
                    same++;
            }
            if (same != 1)
                return;
        }
        // Only infer when the existing signature lacks an explicit return type.
        // An object-literal return is never explicit (a `{ ... }` annotation
        // parses as unknown): in the cross-file pass it is the `{=...}` shape
        // this file published for others (ts_publish_inferred_returns), which
        // keeps only project-class members. Here, in its own file, the full
        // inference wins.
        if (existing->signature && existing->signature->kind == CBM_TYPE_FUNC &&
            existing->signature->data.func.return_types &&
            existing->signature->data.func.return_types[0] &&
            !cbm_type_is_unknown(existing->signature->data.func.return_types[0]) &&
            existing->signature->data.func.return_types[0]->kind != CBM_TYPE_OBJECT_LIT) {
            return;
        }

        /* In a throwaway memo, as ts_local_helper_signature does: this runs before
         * the file walk binds the module's own declarations (`const m = await
         * import('./svc')`), so what the body reads of them is unknown HERE, and a
         * memo entry would keep that answer for the real walk (`new m.Svc()` stayed
         * the unregistered type `m.Svc` there, and `.run()` linked nowhere). */
        TsEvalMemo *saved_memo = ctx->eval_memo;
        ctx->eval_memo = NULL;
        const CBMType *inferred = infer_return_with_locals(ctx, decl, body);
        ctx->eval_memo = saved_memo;
        if (cbm_type_is_unknown(inferred))
            return;

        // Build a new FUNC signature carrying over params from the existing one (if any).
        const char **param_names = NULL;
        const CBMType **param_types = NULL;
        if (existing->signature && existing->signature->kind == CBM_TYPE_FUNC) {
            param_names = existing->signature->data.func.param_names;
            param_types = existing->signature->data.func.param_types;
        }
        const CBMType *rets[2] = {inferred, NULL};
        const CBMType *new_sig = cbm_type_func(ctx->arena, param_names, param_types, rets);

        // Patch the registered func in place: its first registration.
        CBMRegisteredFunc *patched = cbm_registry_first_own_func(reg, fqn);
        if (patched)
            patched->signature = new_sig;
    }
}

/* Interface methods are synthesized after definition extraction and therefore
 * cannot consume the CBMLSPDef ordered carrier.  Build their FUNC type from the
 * AST without matching by QN (overloads intentionally share a QN). */
static const CBMType *interface_method_signature_from_ast(TSLSPContext *ctx, TSNode method,
                                                          int *out_min_params) {
    const CBMType *param_types[32] = {0};
    int param_count = 0;
    int min_params = 0;
    TSNode params =
        ts_node_child_by_field_name(method, "parameters", TS_LSP_FIELD_LEN("parameters"));
    if (!ts_node_is_null(params)) {
        uint32_t count = ts_node_named_child_count(params);
        for (uint32_t i = 0; i < count && param_count < 31; i++) {
            TSNode param = ts_node_named_child(params, i);
            const char *kind = ts_node_type(param);
            if (strcmp(kind, "required_parameter") != 0 &&
                strcmp(kind, "optional_parameter") != 0) {
                continue;
            }

            TSNode pattern =
                ts_node_child_by_field_name(param, "pattern", TS_LSP_FIELD_LEN("pattern"));
            if (ts_node_is_null(pattern)) {
                pattern = ts_node_child_by_field_name(param, "name", TS_LSP_FIELD_LEN("name"));
            }
            if (!ts_node_is_null(pattern)) {
                char *name = node_text(ctx, pattern);
                if (name && strcmp(name, "this") == 0)
                    continue;
            }

            const CBMType *param_type = cbm_type_unknown();
            TSNode annotation =
                ts_node_child_by_field_name(param, "type", TS_LSP_FIELD_LEN("type"));
            if (ts_node_is_null(annotation)) {
                uint32_t child_count = ts_node_named_child_count(param);
                for (uint32_t j = 0; j < child_count; j++) {
                    TSNode child = ts_node_named_child(param, j);
                    if (strcmp(ts_node_type(child), "type_annotation") == 0) {
                        annotation = child;
                        break;
                    }
                }
            }
            if (!ts_node_is_null(annotation)) {
                TSNode type_node = strcmp(ts_node_type(annotation), "type_annotation") == 0
                                       ? ts_node_named_child(annotation, 0)
                                       : annotation;
                if (!ts_node_is_null(type_node))
                    param_type = ts_parse_type_node(ctx, type_node);
            }
            param_types[param_count++] = param_type;

            if (strcmp(kind, "required_parameter") == 0) {
                TSNode value =
                    ts_node_child_by_field_name(param, "value", TS_LSP_FIELD_LEN("value"));
                bool rest =
                    !ts_node_is_null(pattern) && strcmp(ts_node_type(pattern), "rest_pattern") == 0;
                if (ts_node_is_null(value) && !rest)
                    min_params++;
            }
        }
    }
    param_types[param_count] = NULL;

    const CBMType *return_type = cbm_type_unknown();
    TSNode return_node =
        ts_node_child_by_field_name(method, "return_type", TS_LSP_FIELD_LEN("return_type"));
    if (!ts_node_is_null(return_node)) {
        TSNode type_node = strcmp(ts_node_type(return_node), "type_annotation") == 0
                               ? ts_node_named_child(return_node, 0)
                               : return_node;
        if (!ts_node_is_null(type_node))
            return_type = ts_parse_type_node(ctx, type_node);
    }
    const CBMType *return_types[2] = {return_type, NULL};
    if (out_min_params)
        *out_min_params = min_params;
    return cbm_type_func(ctx->arena, NULL, param_count ? param_types : NULL, return_types);
}

/* Parsed type of a `type_annotation` field (`: T`), or unknown. */
static const CBMType *ts_annotation_field_type(TSLSPContext *ctx, TSNode owner) {
    TSNode tann = ts_node_child_by_field_name(owner, "type", TS_LSP_FIELD_LEN("type"));
    if (ts_node_is_null(tann))
        return cbm_type_unknown();
    TSNode tn =
        strcmp(ts_node_type(tann), "type_annotation") == 0 ? ts_node_named_child(tann, 0) : tann;
    return ts_node_is_null(tn) ? cbm_type_unknown() : ts_parse_type_node(ctx, tn);
}

/* True when a class field holds an object literal with at least one function
 * member (`key = { member: (id) => ... }`). Its type is `Class.key`, the receiver
 * of the Methods the extractor mints for those members. */
static bool ts_field_holds_function_object(TSNode field) {
    TSNode obj = ts_node_child_by_field_name(field, "value", TS_LSP_FIELD_LEN("value"));
    if (ts_node_is_null(obj) || strcmp(ts_node_type(obj), "object") != 0)
        return false;
    uint32_t on = ts_node_named_child_count(obj);
    for (uint32_t i = 0; i < on; i++) {
        TSNode fn = ts_node_named_child(obj, i);
        if (strcmp(ts_node_type(fn), "pair") == 0)
            fn = ts_node_child_by_field_name(fn, "value", TS_LSP_FIELD_LEN("value"));
        TSNode field_name;
        TSNode key_name;
        if (!ts_node_is_null(fn) && cbm_ts_field_object_member(fn, &field_name, &key_name))
            return true;
    }
    return false;
}

/* Declared type of a class field (`public_field_definition`) or interface
 * property: the annotation when present, else, for an unannotated field
 * initialised with `new C()`, the type of that instance (#514). No other
 * initializer is inferred: `new` names its type exactly, arbitrary
 * expressions do not. */
static const CBMType *ts_field_decl_type(TSLSPContext *ctx, TSNode m) {
    if (!ts_node_is_null(ts_node_child_by_field_name(m, "type", TS_LSP_FIELD_LEN("type"))))
        return ts_annotation_field_type(ctx, m);
    TSNode val = ts_node_child_by_field_name(m, "value", TS_LSP_FIELD_LEN("value"));
    if (ts_node_is_null(val) || strcmp(ts_node_type(val), "new_expression") != 0)
        return cbm_type_unknown();
    const CBMType *nt = ts_new_expression_type(ctx, val);
    return nt ? nt : cbm_type_unknown();
}

/* A constructor parameter is a TS parameter property, i.e. also declares a
 * class field, iff it carries an accessibility modifier, `readonly` or
 * `override`. */
static bool ts_param_is_property(TSNode p) {
    uint32_t pc = ts_node_child_count(p);
    for (uint32_t ci = 0; ci < pc; ci++) {
        const char *ck = ts_node_type(ts_node_child(p, ci));
        if (strcmp(ck, "accessibility_modifier") == 0 || strcmp(ck, "readonly") == 0 ||
            strcmp(ck, "override_modifier") == 0)
            return true;
    }
    return false;
}

/* Append the parameter properties of a `constructor` method_definition to
 * the field arrays (#514): `constructor(private readonly svc: Svc)` declares
 * field `svc: Svc`, the dominant NestJS injection shape. Any other member is
 * ignored. Returns the new field count. */
static int ts_collect_param_properties(TSLSPContext *ctx, TSNode m, const char **names,
                                       const CBMType **types, int count, int cap) {
    TSNode mname = ts_node_child_by_field_name(m, "name", TS_LSP_FIELD_LEN("name"));
    char *mnm = ts_node_is_null(mname) ? NULL : node_text(ctx, mname);
    if (!mnm || strcmp(mnm, "constructor") != 0)
        return count;
    TSNode params = ts_node_child_by_field_name(m, "parameters", TS_LSP_FIELD_LEN("parameters"));
    uint32_t pnc = ts_node_is_null(params) ? 0 : ts_node_named_child_count(params);
    for (uint32_t pi = 0; pi < pnc && count < cap; pi++) {
        TSNode p = ts_node_named_child(params, pi);
        const char *pk = ts_node_type(p);
        if ((strcmp(pk, "required_parameter") != 0 && strcmp(pk, "optional_parameter") != 0) ||
            !ts_param_is_property(p))
            continue;
        TSNode pat = ts_node_child_by_field_name(p, "pattern", TS_LSP_FIELD_LEN("pattern"));
        if (ts_node_is_null(pat) || strcmp(ts_node_type(pat), "identifier") != 0)
            continue;
        char *pnm = node_text(ctx, pat);
        if (!pnm)
            continue;
        names[count] = pnm;
        types[count] = ts_annotation_field_type(ctx, p);
        count++;
    }
    return count;
}

// AST sweep: walk class/interface bodies to collect field names+types and refine
// embedded_types / type_param_names.
/* `type Core = Omit<Deps, "x">`: Omit, Pick, Partial, Required, Readonly and
 * NonNullable keep the wrapped type's members for call resolution, so the alias
 * is an alias of that type (a SaaS app's payment cores take `deps: Core`). The
 * value is parsed through the file's imports, so an imported `Deps` keeps its own
 * module. NULL when the value is any other generic, or wraps no named type.
 * Only the declaring file sees it: cross-file types are built from extracted
 * defs, which carry no alias, so an IMPORTED alias still has no target. */
static const char *ts_member_kept_qn(const CBMType *t);

static const char *ts_member_keeping_alias_target(TSLSPContext *ctx, TSNode val) {
    return ts_member_kept_qn(ts_parse_type_node(ctx, val));
}

/* The named type a member-keeping wrapper keeps (`Omit<Deps, "x">` -> Deps), else NULL. */
static const char *ts_member_kept_qn(const CBMType *t) {
    static const char *const keeps_members[] = {"Omit",     "Pick",     "Partial",
                                                "Required", "Readonly", "NonNullable",
                                                NULL};
    if (!t || t->kind != CBM_TYPE_TEMPLATE || !t->data.template_type.template_name ||
        !t->data.template_type.template_args || t->data.template_type.arg_count < 1) {
        return NULL;
    }
    bool keeps = false;
    for (int i = 0; keeps_members[i]; i++) {
        if (strcmp(t->data.template_type.template_name, keeps_members[i]) == 0) {
            keeps = true;
            break;
        }
    }
    const CBMType *arg = t->data.template_type.template_args[0];
    if (!keeps || !arg || arg->kind != CBM_TYPE_NAMED || !arg->data.named.qualified_name) {
        return NULL;
    }
    return arg->data.named.qualified_name;
}

/* Appends the string-literal keys of `k` (`"a"`, or a union of them) to *acc, "|" between.
 * False for any other shape: a key list that cannot be read. */
static bool ts_literal_keys(CBMArena *arena, const CBMType *k, const char **acc, int depth) {
    if (!k || depth > 4)
        return false;
    if (k->kind == CBM_TYPE_UNION && k->data.union_type.members) {
        for (int i = 0; k->data.union_type.members[i]; i++) {
            if (!ts_literal_keys(arena, k->data.union_type.members[i], acc, depth + 1))
                return false;
        }
        return true;
    }
    const char *q = k->kind == CBM_TYPE_NAMED ? k->data.named.qualified_name : NULL;
    const char *open = q ? strpbrk(q, "\"'") : NULL;
    const char *close = open ? strrchr(q, open[0]) : NULL;
    if (!close || close == open)
        return false;
    char *key = cbm_arena_strndup(arena, open + 1, (size_t)(close - open - 1));
    *acc = *acc ? cbm_arena_sprintf(arena, "%s|%s", *acc, key) : key;
    return true;
}

/* The key filter of an intersection part (CBMRegisteredType.embedded_keys): NULL when it
 * keeps every member; `Omit<A, "x">` "-x", `Pick<A, "x">` "+x". A list that cannot be read
 * keeps nothing: a miss, where keeping all could link a member the part dropped. */
static const char *ts_part_keys(CBMArena *arena, const CBMType *t) {
    if (!t || t->kind != CBM_TYPE_TEMPLATE || !t->data.template_type.template_name)
        return NULL;
    bool omit = strcmp(t->data.template_type.template_name, "Omit") == 0;
    if (!omit && strcmp(t->data.template_type.template_name, "Pick") != 0)
        return NULL;
    const char *keys = NULL;
    if (t->data.template_type.arg_count < 2 ||
        !ts_literal_keys(arena, t->data.template_type.template_args[1], &keys, 0) || !keys) {
        return "+";
    }
    return cbm_arena_sprintf(arena, "%s%s", omit ? "-" : "+", keys);
}

/* What a type alias's parsed value lets a member lookup walk (index v60): a named
 * value or a member-keeping wrapper is an alias of that type (*alias_of); an
 * intersection is every named part, wrapped or not (*embedded, NULL-terminated), with
 * what each part keeps (*keys, parallel; index v64). A wrapper alone is an alias too,
 * and *keys then holds its one filter: a one-part intersection needs it.
 * Object-type parts add nothing here: their members are minted as `Alias.member`.
 * Shared by the declaring file (ast_sweep_shapes) and every importer
 * (ts_register_alias_def), so both read one alias alike. */
static void ts_alias_value_targets(CBMArena *arena, const CBMType *t, const char **alias_of,
                                   const char ***embedded, const char ***keys) {
    *alias_of = NULL;
    *embedded = NULL;
    *keys = NULL;
    if (!t) {
        return;
    }
    if (t->kind == CBM_TYPE_NAMED && t->data.named.qualified_name) {
        *alias_of = t->data.named.qualified_name;
        return;
    }
    const char *kept = ts_member_kept_qn(t);
    if (kept) {
        *alias_of = kept;
        const char **one = (const char **)cbm_arena_alloc(arena, sizeof(char *));
        if (one) {
            one[0] = ts_part_keys(arena, t);
            *keys = one;
        }
        return;
    }
    if (t->kind != CBM_TYPE_INTERSECTION || !t->data.union_type.members) {
        return;
    }
    int n = 0;
    while (t->data.union_type.members[n]) {
        n++;
    }
    const char **arr = (const char **)cbm_arena_alloc(arena, (size_t)(n + 1) * sizeof(char *));
    const char **kept_keys = (const char **)cbm_arena_alloc(arena, (size_t)(n + 1) * sizeof(char *));
    if (!arr || !kept_keys) {
        return;
    }
    int k = 0;
    for (int i = 0; i < n; i++) {
        const CBMType *m = t->data.union_type.members[i];
        const char *q = (m && m->kind == CBM_TYPE_NAMED) ? m->data.named.qualified_name
                                                        : ts_member_kept_qn(m);
        if (q) {
            kept_keys[k] = ts_part_keys(arena, m);
            arr[k++] = q;
        }
    }
    arr[k] = NULL;
    kept_keys[k] = NULL;
    if (k > 0) {
        *embedded = arr;
        *keys = kept_keys;
    }
}

#define TS_INTERSECTION_PARTS_MAX 8

/* Every object-type part of an intersection (`Deps & { a: X } & { b: Y }`), in order. */
static void ts_intersection_object_parts(TSNode t, TSNode *out, int *count, int depth) {
    if (ts_node_is_null(t) || depth > 8 || *count >= TS_INTERSECTION_PARTS_MAX) {
        return;
    }
    if (node_kind_is(t, "object_type")) {
        out[(*count)++] = t;
        return;
    }
    if (!node_kind_is(t, "intersection_type") && !node_kind_is(t, "parenthesized_type")) {
        return;
    }
    uint32_t n = ts_node_named_child_count(t);
    for (uint32_t i = 0; i < n; i++) {
        ts_intersection_object_parts(ts_node_named_child(t, i), out, count, depth + 1);
    }
}

static void ast_sweep_shapes(TSLSPContext *ctx, TSNode root, CBMTypeRegistry *reg) {
    if (ts_node_is_null(root) || !reg)
        return;
    uint32_t kn = 0;
    TSNode *kids = collect_children(ctx->arena, root, &kn);

    for (uint32_t i = 0; i < kn; i++) {
        TSNode n = kids[i];
        const char *k = ts_node_type(n);
        TSNode decl = n;
        if (strcmp(k, "export_statement") == 0) {
            // Look for declaration field.
            TSNode d =
                ts_node_child_by_field_name(n, "declaration", TS_LSP_FIELD_LEN("declaration"));
            if (!ts_node_is_null(d)) {
                decl = d;
                k = ts_node_type(decl);
            }
        }

        TSNode body;
        TSNode bodies[TS_INTERSECTION_PARTS_MAX];
        int body_count = 0;
        const char *class_qn = NULL;
        bool is_interface = false;
        if (strcmp(k, "type_alias_declaration") == 0) {
            TSNode name = ts_node_child_by_field_name(decl, "name", TS_LSP_FIELD_LEN("name"));
            TSNode val = ts_node_child_by_field_name(decl, "value", TS_LSP_FIELD_LEN("value"));
            if (ts_node_is_null(name) || ts_node_is_null(val) || !ctx->module_qn)
                continue;
            /* `type P = (A & B)`: the parentheses say nothing (index v64). */
            while (node_kind_is(val, "parenthesized_type") &&
                   ts_node_named_child_count(val) == 1) {
                val = ts_node_named_child(val, 0);
            }
            char *nm = node_text(ctx, name);
            if (!nm)
                continue;
            const char *qn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, nm);
            // alias_of: resolved to QN if it's a NAMED text we can qualify.
            char *val_text = node_text(ctx, val);
            /* A member-keeping wrapper is decided first: `Readonly<Deps>` has no space,
             * so the text rule below would record the literal `Readonly<Deps>`. */
            const char *alias_qn = node_kind_is(val, "generic_type")
                                       ? ts_member_keeping_alias_target(ctx, val)
                                       : NULL;
            if (!alias_qn && val_text && val_text[0] && strchr(val_text, ' ') == NULL &&
                strchr(val_text, '|') == NULL && strchr(val_text, '&') == NULL) {
                if (strchr(val_text, '.') == NULL && val_text[0] >= 'A' && val_text[0] <= 'Z') {
                    alias_qn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, val_text);
                } else {
                    alias_qn = cbm_arena_strdup(ctx->arena, val_text);
                }
            }
            /* `type Q = Deps & { own: ... }`: a member of Q is one of its named
             * parts' (index v60), and its object part is swept below as Q's body. */
            const char **alias_emb = NULL;
            const char **alias_keys = NULL;
            bool is_intersection = node_kind_is(val, "intersection_type");
            if (!alias_qn && is_intersection) {
                const char *unused_alias = NULL;
                ts_alias_value_targets(ctx->arena, ts_parse_type_node(ctx, val), &unused_alias,
                                       &alias_emb, &alias_keys);
            }
            // Find or insert.
            CBMRegisteredType *known = cbm_registry_first_own_type(reg, qn);
            if (known) {
                if (alias_qn)
                    known->alias_of = alias_qn;
                if (alias_emb) {
                    known->embedded_types = alias_emb;
                    known->embedded_keys = alias_keys;
                }
            } else {
                CBMRegisteredType nrt;
                memset(&nrt, 0, sizeof(nrt));
                nrt.qualified_name = qn;
                nrt.short_name = nm;
                nrt.alias_of = alias_qn;
                nrt.embedded_types = alias_emb;
                nrt.embedded_keys = alias_keys;
                cbm_registry_add_type(reg, nrt);
            }
            /* S19: an object-type alias (`type Deps = { store: Store; ... }`) holds
             * fields exactly as an interface does, so `deps.store.save()` can type
             * `deps.store`. Its body is swept below like an interface body; so is
             * every object part of an intersection. */
            if (is_intersection) {
                ts_intersection_object_parts(val, bodies, &body_count, 0);
            } else if (node_kind_is(val, "object_type")) {
                bodies[body_count++] = val;
            }
            if (body_count == 0)
                continue;
            class_qn = qn;
            is_interface = true;
        } else {
            if (strcmp(k, "class_declaration") != 0 && strcmp(k, "interface_declaration") != 0) {
                continue;
            }

            TSNode name_node =
                ts_node_child_by_field_name(decl, "name", TS_LSP_FIELD_LEN("name"));
            body = ts_node_child_by_field_name(decl, "body", TS_LSP_FIELD_LEN("body"));
            if (ts_node_is_null(name_node) || ts_node_is_null(body) || !ctx->module_qn)
                continue;
            char *cname = node_text(ctx, name_node);
            if (!cname)
                continue;
            class_qn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, cname);
            is_interface = (strcmp(k, "interface_declaration") == 0);
            bodies[body_count++] = body;
        }

        // Find the registered type and augment with fields.
        CBMRegisteredType *rt = cbm_registry_first_own_type(reg, class_qn);
        if (!rt)
            continue;

        const char *field_names[64] = {0};
        const CBMType *field_types[64] = {0};
        int field_count = 0;
        // Interface method signatures we need to register as separate funcs.
        const char *iface_method_names[64] = {0};
        const char *iface_method_qns[64] = {0};
        const CBMType *iface_method_sigs[64] = {0};
        int iface_method_count = 0;

        for (int part = 0; part < body_count; part++) {
            body = bodies[part];
            uint32_t bnc = ts_node_named_child_count(body);
            for (uint32_t bi = 0; bi < bnc && field_count < 63; bi++) {
                TSNode m = ts_node_named_child(body, bi);
                if (ts_node_is_null(m))
                    continue;
                const char *mk = ts_node_type(m);

                // public_field_definition: TS class fields.
                // property_signature: interface fields. Interface fields can be either
                // a bare property (string name) OR a callable property (function-type field).
                if (strcmp(mk, "public_field_definition") == 0 ||
                    strcmp(mk, "property_signature") == 0) {
                    TSNode fname = ts_node_child_by_field_name(m, "name", TS_LSP_FIELD_LEN("name"));
                    if (ts_node_is_null(fname))
                        continue;
                    char *fnm = node_text(ctx, fname);
                    if (!fnm)
                        continue;
                    field_names[field_count] = fnm;
                    field_types[field_count] = ts_field_decl_type(ctx, m);
                    if (!is_interface && cbm_type_is_unknown(field_types[field_count]) &&
                        ts_field_holds_function_object(m))
                        field_types[field_count] =
                            cbm_type_named(ctx->arena, cbm_arena_sprintf(ctx->arena, "%s.%s", class_qn, fnm));
                    field_count++;
                    continue;
                }
                // JavaScript's field_definition, only when it holds an object of functions.
                if (!is_interface && strcmp(mk, "field_definition") == 0 &&
                    ts_field_holds_function_object(m)) {
                    TSNode fname =
                        ts_node_child_by_field_name(m, "property", TS_LSP_FIELD_LEN("property"));
                    char *fnm = ts_node_is_null(fname) ? NULL : node_text(ctx, fname);
                    if (fnm) {
                        field_names[field_count] = fnm;
                        field_types[field_count] = cbm_type_named(
                            ctx->arena, cbm_arena_sprintf(ctx->arena, "%s.%s", class_qn, fnm));
                        field_count++;
                    }
                    continue;
                }

                // Constructor parameter properties are class fields too (#514).
                if (!is_interface && strcmp(mk, "method_definition") == 0) {
                    field_count =
                        ts_collect_param_properties(ctx, m, field_names, field_types, field_count, 63);
                    continue;
                }

                // Interface method signature: `methodName(params): ReturnType;`
                // Or class method declaration in `.d.ts` ambient mode.
                if (is_interface && (strcmp(mk, "method_signature") == 0)) {
                    if (iface_method_count >= 63)
                        continue;
                    TSNode mname = ts_node_child_by_field_name(m, "name", TS_LSP_FIELD_LEN("name"));
                    if (ts_node_is_null(mname))
                        continue;
                    char *mnm = node_text(ctx, mname);
                    if (!mnm)
                        continue;

                    int min_params = -1;
                    const CBMType *sig = interface_method_signature_from_ast(ctx, m, &min_params);

                    const char *mqn = cbm_arena_sprintf(ctx->arena, "%s.%s", class_qn, mnm);
                    iface_method_names[iface_method_count] = mnm;
                    iface_method_qns[iface_method_count] = mqn;
                    iface_method_sigs[iface_method_count] = sig;
                    iface_method_count++;

                    // Also register a CBMRegisteredFunc so cbm_registry_lookup_method picks it up.
                    // The extractor now mints interface members as Methods, so the defs may
                    // already hold this QN: refine that entry rather than add a second one
                    // (two same-QN overloads with different signatures lose a chained call's
                    // return type, `res.status(200).send()`).
                    /* Overloads share a QN: the n-th signature refines the n-th entry. */
                    int nth = 0;
                    for (int k = 0; k + 1 < iface_method_count; k++) {
                        if (strcmp(iface_method_qns[k], mqn) == 0)
                            nth++;
                    }
                    CBMRegisteredFunc *have = NULL;
                    if (nth == 0) {
                        have = cbm_registry_func_for_update(reg, mqn);
                    } else {
                        for (int fi = 0, seen = 0; fi < reg->func_count && !have; fi++) {
                            if (reg->funcs[fi].qualified_name &&
                                strcmp(reg->funcs[fi].qualified_name, mqn) == 0 && seen++ == nth)
                                have = &reg->funcs[fi];
                        }
                    }
                    if (have) {
                        have->receiver_type = class_qn;
                        have->signature = sig;
                        have->min_params = min_params;
                        continue;
                    }
                    CBMRegisteredFunc rf;
                    memset(&rf, 0, sizeof(rf));
                    rf.qualified_name = mqn;
                    rf.short_name = mnm;
                    rf.receiver_type = class_qn;
                    rf.signature = sig;
                    rf.min_params = min_params;
                    cbm_registry_add_func(reg, rf);
                }
            }
        }
        if (field_count > 0) {
            const char **fn_arr = (const char **)cbm_arena_alloc(
                ctx->arena, (size_t)(field_count + 1) * sizeof(const char *));
            const CBMType **ft_arr = (const CBMType **)cbm_arena_alloc(
                ctx->arena, (size_t)(field_count + 1) * sizeof(const CBMType *));
            if (fn_arr && ft_arr) {
                for (int j = 0; j < field_count; j++) {
                    fn_arr[j] = field_names[j];
                    ft_arr[j] = field_types[j];
                }
                fn_arr[field_count] = NULL;
                ft_arr[field_count] = NULL;
                rt->field_names = fn_arr;
                rt->field_types = ft_arr;
            }
        }

        // Attach interface method names/qns to the registered type.
        if (iface_method_count > 0) {
            const char **mn_arr = (const char **)cbm_arena_alloc(
                ctx->arena, (size_t)(iface_method_count + 1) * sizeof(const char *));
            const char **mq_arr = (const char **)cbm_arena_alloc(
                ctx->arena, (size_t)(iface_method_count + 1) * sizeof(const char *));
            if (mn_arr && mq_arr) {
                for (int j = 0; j < iface_method_count; j++) {
                    mn_arr[j] = iface_method_names[j];
                    mq_arr[j] = iface_method_qns[j];
                }
                mn_arr[iface_method_count] = NULL;
                mq_arr[iface_method_count] = NULL;
                rt->method_names = mn_arr;
                rt->method_qns = mq_arr;
            }
            (void)iface_method_sigs; // sigs already attached via cbm_registry_add_func
        }
    }
}

/* How another file can name a member's class: its QN when this module declares
 * it, `@local` when it is this file's import `local` (the per-file pass spells
 * that `<raw specifier>.local`), else NULL and left out. An import is named,
 * never resolved, here: the cross-file collector resolves `@local` through
 * this file's real import table (pass_lsp_cross.c pxc_ts_resolve_return_shape),
 * the one calls use, so a `.js` specifier, a barrel or a path alias resolves
 * exactly as it does for a call. */
/* The one named type a value of `t` holds: `t` itself, or the named member of
 * `T | null | undefined`. NULL for anything else. */
static const CBMType *ts_shape_named_member(const CBMType *t) {
    if (t && t->kind == CBM_TYPE_UNION) {
        const CBMType *only = NULL;
        for (int i = 0; i < t->data.union_type.count; i++) {
            const CBMType *m = t->data.union_type.members[i];
            if (m && m->kind == CBM_TYPE_BUILTIN &&
                (strcmp(m->data.builtin.name, "null") == 0 ||
                 strcmp(m->data.builtin.name, "undefined") == 0)) {
                continue;
            }
            if (only || !m || m->kind != CBM_TYPE_NAMED)
                return NULL;
            only = m;
        }
        return only;
    }
    return t && t->kind == CBM_TYPE_NAMED ? t : NULL;
}

static const char *ts_shape_member_ref(TSLSPContext *ctx, const char *qn) {
    if (!qn || !ctx->module_qn) {
        return NULL;
    }
    size_t ml = strlen(ctx->module_qn);
    if (strncmp(qn, ctx->module_qn, ml) == 0 && qn[ml] == '.') {
        return qn;
    }
    for (int i = 0; i < ctx->import_count; i++) {
        const char *lname = ctx->import_local_names ? ctx->import_local_names[i] : NULL;
        const char *mqn = ctx->import_module_qns ? ctx->import_module_qns[i] : NULL;
        size_t l = mqn ? strlen(mqn) : 0;
        if (lname && l > 0 && strncmp(qn, mqn, l) == 0 && qn[l] == '.' &&
            strcmp(qn + l + 1, ts_import_export_name(ctx, lname)) == 0) {
            return cbm_arena_sprintf(ctx->arena, "@%s", lname);
        }
    }
    return NULL;
}

/* An unannotated function whose body returns an object literal
 * (`function makeService() { const service = new Svc(...); return { service }; }`,
 * the usual test factory) has that object as its return type here, from
 * infer_implicit_returns -- but only in THIS file's registry. Another file
 * calling it has only the definition. So the inferred object is recorded on
 * the definition as `ts_return_shape`, `{=name:REF;name:REF}` (REF from
 * ts_shape_member_ref), carrying only the members whose type is a project
 * class. It is never the declared return type: that text is shown to users
 * and fed to other passes. The cross-file collector resolves it into the LSP
 * def's return text, which parse_ts_type_text reads back. */
static void ts_publish_inferred_returns(TSLSPContext *ctx, CBMFileResult *result,
                                        const CBMTypeRegistry *reg) {
    for (int i = 0; result && i < result->defs.count; i++) {
        CBMDefinition *d = &result->defs.items[i];
        if (!d->label || strcmp(d->label, "Function") != 0 || !d->qualified_name ||
            (d->return_type && d->return_type[0])) {
            continue;
        }
        const CBMRegisteredFunc *f = cbm_registry_lookup_func(reg, d->qualified_name);
        const CBMType *ret = f && f->signature && f->signature->kind == CBM_TYPE_FUNC &&
                                     f->signature->data.func.return_types
                                 ? f->signature->data.func.return_types[0]
                                 : NULL;
        /* `const executorWith = (a) => new Executor(a)`: a class instance is published
         * as the class's reference alone (`QN` or `@local`), which the collector
         * resolves exactly as a shape member's, and only to a class. A class this
         * module declares must be registered here as one; an imported one is checked
         * by the collector, which sees every file's nodes. */
        /* `const markers = () => Marker.instances`: a list of class instances is
         * published as `REF[]`, the class resolved as above. */
        const char *list_suffix = "";
        if (ret && ret->kind == CBM_TYPE_TEMPLATE && ret->data.template_type.template_name &&
            strcmp(ret->data.template_type.template_name, "Array") == 0 &&
            ret->data.template_type.template_args && ret->data.template_type.template_args[0] &&
            !ret->data.template_type.template_args[1] &&
            ret->data.template_type.template_args[0]->kind == CBM_TYPE_NAMED) {
            ret = ret->data.template_type.template_args[0];
            list_suffix = "[]";
        }
        if (ret && ret->kind == CBM_TYPE_NAMED && ret->data.named.qualified_name) {
            const char *ref = ts_shape_member_ref(ctx, ret->data.named.qualified_name);
            const CBMRegisteredType *crt =
                ref && ref[0] != '@' ? cbm_registry_lookup_type(reg, ref) : NULL;
            if (ref && (ref[0] == '@' || (crt && !crt->is_interface)))
                d->ts_return_shape = cbm_arena_sprintf(ctx->arena, "%s%s", ref, list_suffix);
            continue;
        }
        if (list_suffix[0])
            continue;
        if (!ret || ret->kind != CBM_TYPE_OBJECT_LIT || !ret->data.object_lit.prop_names ||
            !ret->data.object_lit.prop_types) {
            continue;
        }
        char buf[TS_PUB_TEXT_BUF];
        size_t k = (size_t)snprintf(buf, sizeof(buf), "{=");
        int written = 0;
        for (int p = 0; ret->data.object_lit.prop_names[p]; p++) {
            const CBMType *pt = ts_shape_named_member(ret->data.object_lit.prop_types[p]);
            const char *qn = pt ? ts_shape_member_ref(ctx, pt->data.named.qualified_name) : NULL;
            if (!qn) {
                continue;
            }
            int w = snprintf(buf + k, sizeof(buf) - k, "%s%s:%s", written ? ";" : "",
                             ret->data.object_lit.prop_names[p], qn);
            if (w < 0 || (size_t)w >= sizeof(buf) - k - 1) {
                written = 0;
                break;
            }
            k += (size_t)w;
            written++;
        }
        if (written > 0) {
            buf[k++] = '}';
            buf[k] = '\0';
            d->ts_return_shape = cbm_arena_strdup(ctx->arena, buf);
        }
    }
}

void cbm_run_ts_lsp(CBMArena *arena, CBMFileResult *result, const char *source, int source_len,
                    TSNode root, bool js_mode, bool jsx_mode, bool dts_mode) {
    if (!arena || !result || !source || ts_node_is_null(root))
        return;
    ts_type_budget_reset((size_t)source_len);

    // Diagnostic / benchmarking knob: setting `CBM_LSP_DISABLED=1` skips the resolver.
    // This is used by the baseline-vs-LSP comparison tests to measure how many calls
    // the LSP-augmented path adds over plain tree-sitter extraction.
    const char *disabled = getenv("CBM_LSP_DISABLED");
    if (disabled && disabled[0] && disabled[0] != '0')
        return;

    CBMTypeRegistry reg;
    cbm_registry_init(&reg, arena);
    cbm_ts_stdlib_register(&reg, arena);
    /* The passes below ask about every definition of the file, while it fills and
     * after. It is indexed once its defs are in, with the first registration
     * answering as a scan does, and what the passes add after that is found by
     * name behind the index. The index memory is scratch: nothing reads it later. */
    reg.index_first_registered = true;
    CBMArena idx_arena;
    cbm_arena_init_lazy(&idx_arena, TS_SCRATCH_ARENA_BLOCK);
    reg.tail_arena = &idx_arena;
    register_file_defs(arena, &reg, result, result->module_qn);
    cbm_registry_finalize_into(&reg, &idx_arena);

    TSLSPContext ctx;
    ts_lsp_init(&ctx, arena, source, source_len, &reg, result->module_qn, js_mode, jsx_mode,
                dts_mode, &result->resolved_calls);
    ctx.usages = &result->usages;

    // Add imports early so type-resolution passes can rewrite NAMED references that
    // refer to imported symbols. ts_parse_type_node consults these via
    // resolve_type_with_imports.
    for (int i = 0; i < result->imports.count; i++) {
        const CBMImport *imp = &result->imports.items[i];
        if (imp->local_name && imp->module_path && !imp->reexport) {
            ts_lsp_add_import(&ctx, imp->local_name, imp->module_path);
        }
    }
    ts_lsp_collect_import_aliases(&ctx, root);

    ts_collect_namespace_imports(&ctx, root);
    ts_collect_default_imports(&ctx, root);
    ast_sweep_shapes(&ctx, root, &reg);
    for (int i = 0; i < result->defs.count; i++) {
        const CBMDefinition *d = &result->defs.items[i];
        if (d->label && strcmp(d->label, "Method") == 0)
            ts_register_levels_after_sweep(arena, &reg, d->parent_class);
    }
    refine_ast_signatures(&ctx, root, &reg);
    apply_jsdoc_signatures(&ctx, root, &reg);
    infer_implicit_returns(&ctx, root, &reg);
    ts_publish_inferred_returns(&ctx, result, &reg);

    ts_lsp_process_file(&ctx, root);
    cbm_arena_destroy(&idx_arena);
}

// ── Cross-file entry point (Phase 3) ──────────────────────────────────────────

/* A cross-file function's return text, as its one return type. A TS function has ONE
 * return type, so `useFilters(): Filters | null` is a union that parse_ts_type_text
 * reads whole; splitting the text on '|' as a Go result list is split (pass_lsp_cross.c
 * pxc_go_result_list) made it a two-value tuple no member call could read
 * (`useFilters()?.hue()` in another file stayed unresolved), and cut `Promise<A | B>`
 * in two. */
static const CBMType **ts_cross_return_types(CBMArena *arena, const char *text,
                                             const char *module_qn) {
    if (!text || !text[0]) {
        return NULL;
    }
    const CBMType **rets = (const CBMType **)cbm_arena_alloc(arena, 2 * sizeof(const CBMType *));
    if (!rets) {
        return NULL;
    }
    rets[0] = parse_ts_type_text(arena, text, module_qn);
    rets[1] = NULL;
    return rets;
}

/* `export const CHECKS: Check[] = [...]`: an annotated module variable registers as
 * a value, a func with no signature whose value_type is the declared type, so a
 * file importing CHECKS can type `CHECKS.find(...)`. The type is qualified with
 * the variable's own scope, so only a type declared beside it is found
 * (ts_value_type_known turns any other into "unknown"). */
static void ts_register_value_def(CBMArena *arena, CBMTypeRegistry *reg, const CBMLSPDef *d) {
    if (d->receiver_type || !d->return_types || !d->return_types[0])
        return;
    /* Qualify with the prefix the variable's own QN carries: a directory's
     * index.ts names its defs `dir.X`, while its module QN is `dir.index`. */
    const char *scope = d->def_module_qn;
    size_t ql = strlen(d->qualified_name);
    size_t sl = strlen(d->short_name);
    if (ql > sl + 1 && d->qualified_name[ql - sl - 1] == '.' &&
        strcmp(d->qualified_name + ql - sl, d->short_name) == 0)
        scope = cbm_arena_strndup(arena, d->qualified_name, ql - sl - 1);
    const CBMType *vt = parse_ts_type_text(arena, d->return_types, scope);
    if (!vt || cbm_type_is_unknown(vt) || vt->kind == CBM_TYPE_FUNC)
        return;
    CBMRegisteredFunc rf;
    memset(&rf, 0, sizeof(rf));
    rf.qualified_name = d->qualified_name;
    rf.short_name = d->short_name;
    rf.min_params = -1;
    rf.value_type = vt;
    cbm_registry_add_func(reg, rf);
}

/* Record the module Variable `d` in `reg->ts_values` (type_registry.h) when its
 * value is opaque (CBMLSPDef.ts_opaque_value),
 * so ts_is_module_variable can tell an imported value from the module. An object
 * literal is never noted: its untyped members are named after the MODULE
 * (`export default CFG` of `{ isOn() {} }` holds `module.isOn`), so the module
 * lookup is right for it. A class member (receiver set) is no module variable. */
static void ts_note_module_variable(CBMArena *arena, CBMTypeRegistry *reg, const CBMLSPDef *d) {
    if (!reg || reg->read_only || d->receiver_type || !d->qualified_name || !d->ts_opaque_value)
        return;
    const char *dot = strrchr(d->qualified_name, '.');
    if (!reg->ts_values) {
        CBMTypeRegistry *v = (CBMTypeRegistry *)cbm_arena_alloc(arena, sizeof(*v));
        if (!v)
            return;
        cbm_registry_init(v, arena);
        reg->ts_values = v;
    }
    CBMRegisteredFunc rf;
    memset(&rf, 0, sizeof(rf));
    rf.qualified_name = d->qualified_name;
    rf.short_name = d->short_name;
    rf.min_params = -1;
    cbm_registry_add_func(reg->ts_values, rf);
    /* `export { x as y }`, `export default x`: the same value, as importers name it. */
    size_t scope_len = dot ? (size_t)(dot - d->qualified_name) : 0;
    for (const char *p = d->ts_opaque_names; dot && p && *p;) {
        const char *e = strchr(p, '|');
        size_t nl = e ? (size_t)(e - p) : strlen(p);
        rf.short_name = cbm_arena_strndup(arena, p, nl);
        rf.qualified_name = cbm_arena_sprintf(arena, "%.*s.%s", (int)scope_len, d->qualified_name,
                                              rf.short_name);
        cbm_registry_add_func(reg->ts_values, rf);
        p += nl + (e ? 1 : 0);
    }
}

/* Fills rt's fields from `d->field_defs`, "name:type|name:type". */
static void ts_registered_type_set_fields(CBMArena *arena, CBMRegisteredType *rt,
                                          const CBMLSPDef *d) {
    if (!d->field_defs || !d->field_defs[0])
        return;
    int n = 1;
    for (const char *s = d->field_defs; *s; s++)
        if (*s == '|')
            n++;
    const char **fn_arr =
        (const char **)cbm_arena_alloc(arena, (size_t)(n + 1) * sizeof(const char *));
    const CBMType **ft_arr =
        (const CBMType **)cbm_arena_alloc(arena, (size_t)(n + 1) * sizeof(const CBMType *));
    if (!fn_arr || !ft_arr)
        return;
    int idx = 0;
    const char *start = d->field_defs;
    for (const char *s = d->field_defs;; s++) {
        if (*s == '|' || *s == '\0') {
            char *pair = cbm_arena_strndup(arena, start, (size_t)(s - start));
            char *colon = pair ? strchr(pair, ':') : NULL;
            if (pair && colon) {
                *colon = '\0';
                fn_arr[idx] = pair;
                ft_arr[idx] = parse_ts_type_text(arena, colon + 1, d->def_module_qn);
                idx++;
            }
            if (*s == '\0')
                break;
            start = s + 1;
        }
    }
    fn_arr[idx] = NULL;
    ft_arr[idx] = NULL;
    rt->field_names = fn_arr;
    rt->field_types = ft_arr;
}

/* A TS type alias declared in another file (`type Core = Omit<Deps, "x">`, `type Q =
 * Core & {...}`, `type B = Base`): its value crosses files as the Type def's return
 * text (pass_lsp_cross.c, extra prop ts_alias_value) and is registered as the alias
 * or the embedding it names, so `deps.merchantFor()` through `deps: Core` reaches
 * Deps' member (index v60). An alias of an object type has no such text: its members
 * are Methods already, and its receiver is registered by the receiver pass. */
static void ts_register_alias_def(CBMArena *arena, CBMTypeRegistry *reg, const CBMLSPDef *d) {
    if (!reg || !d->return_types || !d->return_types[0] || d->receiver_type ||
        (d->lang != CBM_LANG_TYPESCRIPT && d->lang != CBM_LANG_TSX))
        return;
    /* `&:` marks an intersection (extract_defs.c ts_alias_value_text): its one named
     * part is EMBEDDED, never aliased, so the alias's own members still come first. */
    bool intersection = strncmp(d->return_types, "&:", 2) == 0;
    const char *text = intersection ? d->return_types + 2 : d->return_types;
    const char *alias_of = NULL;
    const char **emb = NULL;
    const char **keys = NULL;
    ts_alias_value_targets(arena, parse_ts_type_text(arena, text, d->def_module_qn), &alias_of,
                           &emb, &keys);
    if (intersection && alias_of) {
        emb = (const char **)cbm_arena_alloc(arena, 2 * sizeof(char *));
        if (!emb)
            return;
        emb[0] = alias_of;
        emb[1] = NULL;
        alias_of = NULL;
    }
    if (!alias_of && !emb)
        return;
    CBMRegisteredType rt;
    memset(&rt, 0, sizeof(rt));
    rt.qualified_name = d->qualified_name;
    rt.short_name = d->short_name;
    rt.alias_of = alias_of;
    rt.embedded_types = emb;
    rt.embedded_keys = emb ? keys : NULL;
    /* An intersection's object parts: `Omit<Base, "svc"> & { svc: New }` holds its own
     * `svc`, which outranks every embedded part (pass_lsp_cross.c folds it; index v64). */
    ts_registered_type_set_fields(arena, &rt, d);
    cbm_registry_add_type(reg, rt);
}

/* Index and seal `reg->ts_values` once every def is noted. */
static void ts_finalize_module_variables(CBMTypeRegistry *reg) {
    if (reg && reg->ts_values && !reg->ts_values->read_only) {
        cbm_registry_finalize(reg->ts_values);
        reg->ts_values->read_only = true;
    }
}

/* Register a batch of CBMLSPDef[] into a registry. Mirrors the inline
 * loop in cbm_run_ts_lsp_cross — KEEP IN SYNC. Shared by the Tier 2
 * pre-built registry builder + per-file overlay builder. Def-driven
 * (return/field/embedded/method info from def strings). */
static void ts_register_lsp_defs(CBMArena *arena, CBMTypeRegistry *reg, CBMLSPDef *defs,
                                 int def_count) {
    for (int i = 0; i < def_count; i++) {
        const CBMLSPDef *d = &defs[i];
        if (!d->qualified_name || !d->short_name || !d->label)
            continue;

        if (strcmp(d->label, "Class") == 0 || strcmp(d->label, "Interface") == 0) {
            CBMRegisteredType rt;
            memset(&rt, 0, sizeof(rt));
            rt.qualified_name = d->qualified_name;
            rt.short_name = d->short_name;
            rt.is_interface = (strcmp(d->label, "Interface") == 0);
            if (d->embedded_types && d->embedded_types[0]) {
                int n = 1;
                for (const char *s = d->embedded_types; *s; s++)
                    if (*s == '|')
                        n++;
                const char **arr =
                    (const char **)cbm_arena_alloc(arena, (size_t)(n + 1) * sizeof(const char *));
                if (arr) {
                    int idx = 0;
                    const char *start = d->embedded_types;
                    for (const char *s = d->embedded_types;; s++) {
                        if (*s == '|' || *s == '\0') {
                            arr[idx++] = cbm_arena_strndup(arena, start, (size_t)(s - start));
                            if (*s == '\0')
                                break;
                            start = s + 1;
                        }
                    }
                    arr[idx] = NULL;
                    rt.embedded_types = arr;
                }
            }
            ts_registered_type_set_fields(arena, &rt, d);
            cbm_registry_add_type(reg, rt);
            if (d->method_names_str && d->method_names_str[0]) {
                int n = 1;
                for (const char *s = d->method_names_str; *s; s++)
                    if (*s == '|')
                        n++;
                const char **mn_arr =
                    (const char **)cbm_arena_alloc(arena, (size_t)(n + 1) * sizeof(const char *));
                const char **mqn_arr =
                    (const char **)cbm_arena_alloc(arena, (size_t)(n + 1) * sizeof(const char *));
                if (mn_arr && mqn_arr) {
                    int idx = 0;
                    const char *start = d->method_names_str;
                    for (const char *s = d->method_names_str;; s++) {
                        if (*s == '|' || *s == '\0') {
                            char *m = cbm_arena_strndup(arena, start, (size_t)(s - start));
                            mn_arr[idx] = m;
                            mqn_arr[idx] = cbm_arena_sprintf(arena, "%s.%s", d->qualified_name, m);
                            idx++;
                            if (*s == '\0')
                                break;
                            start = s + 1;
                        }
                    }
                    mn_arr[idx] = NULL;
                    mqn_arr[idx] = NULL;
                    if (reg->type_count > 0) {
                        CBMRegisteredType *rt_just = &reg->types[reg->type_count - 1];
                        rt_just->method_names = mn_arr;
                        rt_just->method_qns = mqn_arr;
                    }
                }
            }
        } else if (strcmp(d->label, "Function") == 0 || strcmp(d->label, "Method") == 0) {
            CBMRegisteredFunc rf;
            memset(&rf, 0, sizeof(rf));
            rf.qualified_name = d->qualified_name;
            rf.short_name = d->short_name;
            rf.min_params = -1;
            const CBMType **rets =
                ts_cross_return_types(arena, d->return_types, d->def_module_qn);
            CBMTSLSPSignatureParserContext param_parser_ctx = {d->def_module_qn};
            const CBMType **params = cbm_type_materialize_signature_params(
                arena, d->signature_param_types, d->signature_param_count,
                cbm_ts_lsp_parse_signature_param_text, &param_parser_ctx);
            rf.signature = cbm_type_func(arena, NULL, params, rets);
            if (strcmp(d->label, "Method") == 0 && d->receiver_type) {
                rf.receiver_type = d->receiver_type;
            }
            cbm_registry_add_func(reg, rf);
        } else if (strcmp(d->label, "Variable") == 0) {
            ts_register_value_def(arena, reg, d);
            ts_note_module_variable(arena, reg, d);
        } else if (strcmp(d->label, "Type") == 0) {
            ts_register_alias_def(arena, reg, d);
        }
    }
}

/* A Method whose receiver has no Class def is a member of a field's object literal
 * (`Class.key.member`, receiver `Class.key`). Register each such receiver once as a
 * type, as register_file_defs does per file, so lookup_member_type can type
 * `<instance>.key` from another file. Called once, after every def is registered,
 * so a real Class def is never shadowed by a bare one. A nested receiver's levels
 * with no function of their own are registered too (ts_register_member_object_levels).
 * On a finalized registry each lookup is hashed; only the types added here sit in the
 * unindexed tail, so the pass stays linear in the def count. Returns how many types
 * it added. */
static int ts_register_field_object_receivers(CBMArena *arena, CBMTypeRegistry *reg,
                                              const CBMLSPDef *defs, int def_count,
                                              bool ts_only) {
    int added = 0;
    for (int i = 0; i < def_count; i++) {
        const CBMLSPDef *d = &defs[i];
        if (ts_only && d->lang != CBM_LANG_JAVASCRIPT && d->lang != CBM_LANG_TYPESCRIPT &&
            d->lang != CBM_LANG_TSX)
            continue;
        if (!d->label || strcmp(d->label, "Method") != 0 || !d->receiver_type ||
            cbm_registry_lookup_type(reg, d->receiver_type))
            continue;
        ts_add_member_object_type(reg, d->receiver_type);
        added++;
        added += ts_register_member_object_levels(arena, reg, d->receiver_type);
    }
    return added;
}

/* Tier 2: build a project-wide TS/JS/TSX registry ONCE from all defs
 * (filters by lang). Shared READ-ONLY *base* across resolve workers.
 * Per-file overlays (built by cbm_run_ts_lsp_cross_with_registry)
 * chain to this via the registry fallback pointer. */
CBMTypeRegistry *cbm_ts_build_cross_registry(CBMArena *arena, CBMLSPDef *defs, int def_count) {
    if (!arena)
        return NULL;
    CBMTypeRegistry *reg = (CBMTypeRegistry *)cbm_arena_alloc(arena, sizeof(*reg));
    if (!reg)
        return NULL;
    cbm_registry_init(reg, arena);
    cbm_ts_stdlib_register(reg, arena);
    /* Budget scales with the def volume this build parses type texts for. */
    ts_type_budget_reset((size_t)(def_count > 0 ? def_count : 1) * 1024);
    for (int i = 0; i < def_count; i++) {
        CBMLSPDef *d = &defs[i];
        if (d->lang != CBM_LANG_JAVASCRIPT && d->lang != CBM_LANG_TYPESCRIPT &&
            d->lang != CBM_LANG_TSX) {
            continue;
        }
        ts_register_lsp_defs(arena, reg, d, 1);
    }
    cbm_registry_finalize(reg);
    if (ts_register_field_object_receivers(arena, reg, defs, def_count, true) > 0)
        cbm_registry_finalize(reg); /* index the receiver types just added */
    ts_finalize_module_variables(reg);
    reg->read_only = true; /* seal: shared Tier-2 registry is read-only during resolve */
    return reg;
}

/* Tier 2 per-file resolve. Builds a SMALL per-file overlay registry P
 * containing only this file's own-module defs (so the AST refinement
 * passes — which mutate type shapes/aliases of locally-declared types
 * — operate on P, not the shared base). P chains to the shared base
 * `reg` for cross-file + stdlib lookups. This preserves the per-file
 * AST refinement quality while avoiding re-registering imported
 * modules' defs in every file. */
void cbm_run_ts_lsp_cross_with_registry(CBMArena *arena, const char *source, int source_len,
                                        const char *module_qn, bool js_mode, bool jsx_mode,
                                        bool dts_mode, CBMTypeRegistry *reg, CBMLSPDef *defs,
                                        int def_count, const char **import_names,
                                        const char **import_qns, int import_count,
                                        TSTree *cached_tree, CBMResolvedCallArray *out) {
    if (!arena || !out || !reg)
        return;

    ts_type_budget_reset((size_t)source_len);

    /* Per-file overlay: register only the file's own-module defs so the
     * AST passes can refine them. Imports/stdlib resolve via fallback. */
    CBMTypeRegistry overlay;
    cbm_registry_init(&overlay, arena);
    overlay.fallback = reg;
    for (int i = 0; i < def_count; i++) {
        CBMLSPDef *d = &defs[i];
        const char *dm = d->def_module_qn ? d->def_module_qn : "";
        if (module_qn && strcmp(dm, module_qn) == 0) {
            ts_register_lsp_defs(arena, &overlay, d, 1);
        }
    }

    TSTree *tree = cached_tree;
    bool owns_tree = false;
    if (!tree) {
        if (!source || source_len <= 0)
            return;
        TSParser *parser = ts_parser_new();
        if (!parser)
            return;
        const TSLanguage *lang =
            jsx_mode ? (js_mode ? tree_sitter_javascript() : tree_sitter_tsx())
                     : (js_mode ? tree_sitter_javascript() : tree_sitter_typescript());
        ts_parser_set_language(parser, lang);
        tree = cbm_parse_source(parser, source, (uint32_t)source_len, (TSParseOptions){0});
        ts_parser_delete(parser);
        if (!tree)
            return;
        owns_tree = true;
    }
    TSNode root = ts_tree_root_node(tree);
    if (ts_node_is_null(root)) {
        if (owns_tree)
            ts_tree_delete(tree);
        return;
    }

    cbm_registry_finalize(&overlay);
    ts_finalize_module_variables(&overlay);

    TSLSPContext ctx;
    ts_lsp_init(&ctx, arena, source, source_len, &overlay, module_qn, js_mode, jsx_mode, dts_mode,
                out);
    ctx.cross_file_mode = true;
    for (int i = 0; i < import_count; i++) {
        if (import_names && import_qns && import_names[i] && import_qns[i]) {
            ts_lsp_add_import(&ctx, import_names[i], import_qns[i]);
        }
    }
    ts_lsp_collect_import_aliases(&ctx, root);

    ts_collect_namespace_imports(&ctx, root);
    ts_collect_default_imports(&ctx, root);
    ast_sweep_shapes(&ctx, root, &overlay);
    ts_register_module_levels_after_sweep(arena, &overlay, module_qn, defs, def_count);
    refine_ast_signatures(&ctx, root, &overlay);
    apply_jsdoc_signatures(&ctx, root, &overlay);
    infer_implicit_returns(&ctx, root, &overlay);

    ts_lsp_process_file(&ctx, root);

    if (owns_tree)
        ts_tree_delete(tree);
}

void cbm_run_ts_lsp_cross(CBMArena *arena, const char *source, int source_len,
                          const char *module_qn, bool js_mode, bool jsx_mode, bool dts_mode,
                          CBMLSPDef *defs, int def_count, const char **import_names,
                          const char **import_qns, int import_count, TSTree *cached_tree,
                          CBMResolvedCallArray *out) {
    if (!arena || !out)
        return;

    atomic_fetch_add(&g_ts_full_reg_builds, 1);
    ts_type_budget_reset((size_t)source_len);
    CBMTypeRegistry reg;
    cbm_registry_init(&reg, arena);
    cbm_ts_stdlib_register(&reg, arena);

    // Register cross-file defs.
    for (int i = 0; i < def_count; i++) {
        const CBMLSPDef *d = &defs[i];
        if (!d->qualified_name || !d->short_name || !d->label)
            continue;

        if (strcmp(d->label, "Class") == 0 || strcmp(d->label, "Interface") == 0) {
            CBMRegisteredType rt;
            memset(&rt, 0, sizeof(rt));
            rt.qualified_name = d->qualified_name;
            rt.short_name = d->short_name;
            rt.is_interface = (strcmp(d->label, "Interface") == 0);
            // Embedded types (extends list) — pipe-separated.
            if (d->embedded_types && d->embedded_types[0]) {
                int n = 1;
                for (const char *s = d->embedded_types; *s; s++)
                    if (*s == '|')
                        n++;
                const char **arr =
                    (const char **)cbm_arena_alloc(arena, (size_t)(n + 1) * sizeof(const char *));
                if (arr) {
                    int idx = 0;
                    const char *start = d->embedded_types;
                    for (const char *s = d->embedded_types;; s++) {
                        if (*s == '|' || *s == '\0') {
                            arr[idx++] = cbm_arena_strndup(arena, start, (size_t)(s - start));
                            if (*s == '\0')
                                break;
                            start = s + 1;
                        }
                    }
                    arr[idx] = NULL;
                    rt.embedded_types = arr;
                }
            }
            // Field defs (interface members, "name:type|name:type").
            ts_registered_type_set_fields(arena, &rt, d);
            cbm_registry_add_type(&reg, rt);
            // Method names from method_names_str.
            if (d->method_names_str && d->method_names_str[0]) {
                int n = 1;
                for (const char *s = d->method_names_str; *s; s++)
                    if (*s == '|')
                        n++;
                const char **mn_arr =
                    (const char **)cbm_arena_alloc(arena, (size_t)(n + 1) * sizeof(const char *));
                const char **mqn_arr =
                    (const char **)cbm_arena_alloc(arena, (size_t)(n + 1) * sizeof(const char *));
                if (mn_arr && mqn_arr) {
                    int idx = 0;
                    const char *start = d->method_names_str;
                    for (const char *s = d->method_names_str;; s++) {
                        if (*s == '|' || *s == '\0') {
                            char *m = cbm_arena_strndup(arena, start, (size_t)(s - start));
                            mn_arr[idx] = m;
                            mqn_arr[idx] = cbm_arena_sprintf(arena, "%s.%s", d->qualified_name, m);
                            idx++;
                            if (*s == '\0')
                                break;
                            start = s + 1;
                        }
                    }
                    mn_arr[idx] = NULL;
                    mqn_arr[idx] = NULL;
                    // Find the type we just inserted and attach.
                    if (reg.type_count > 0) {
                        CBMRegisteredType *rt_just = &reg.types[reg.type_count - 1];
                        rt_just->method_names = mn_arr;
                        rt_just->method_qns = mqn_arr;
                    }
                }
            }
        } else if (strcmp(d->label, "Function") == 0 || strcmp(d->label, "Method") == 0) {
            CBMRegisteredFunc rf;
            memset(&rf, 0, sizeof(rf));
            rf.qualified_name = d->qualified_name;
            rf.short_name = d->short_name;
            rf.min_params = -1;
            const CBMType **rets =
                ts_cross_return_types(arena, d->return_types, d->def_module_qn);
            CBMTSLSPSignatureParserContext param_parser_ctx = {d->def_module_qn};
            const CBMType **params = cbm_type_materialize_signature_params(
                arena, d->signature_param_types, d->signature_param_count,
                cbm_ts_lsp_parse_signature_param_text, &param_parser_ctx);
            rf.signature = cbm_type_func(arena, NULL, params, rets);
            if (strcmp(d->label, "Method") == 0 && d->receiver_type) {
                rf.receiver_type = d->receiver_type;
            }
            cbm_registry_add_func(&reg, rf);
        } else if (strcmp(d->label, "Variable") == 0) {
            ts_register_value_def(arena, &reg, d);
            ts_note_module_variable(arena, &reg, d);
        } else if (strcmp(d->label, "Type") == 0) {
            ts_register_alias_def(arena, &reg, d);
        }
    }
    ts_register_field_object_receivers(arena, &reg, defs, def_count, false);

    // Use cached tree if available; otherwise parse internally and own it.
    TSTree *tree = cached_tree;
    bool owns_tree = false;
    if (!tree) {
        if (!source || source_len <= 0)
            return;
        TSParser *parser = ts_parser_new();
        if (!parser)
            return;
        const TSLanguage *lang =
            jsx_mode ? (js_mode ? tree_sitter_javascript() : tree_sitter_tsx())
                     : (js_mode ? tree_sitter_javascript() : tree_sitter_typescript());
        ts_parser_set_language(parser, lang);
        tree = cbm_parse_source(parser, source, (uint32_t)source_len, (TSParseOptions){0});
        ts_parser_delete(parser);
        if (!tree)
            return;
        owns_tree = true;
    }
    TSNode root = ts_tree_root_node(tree);
    if (ts_node_is_null(root)) {
        if (owns_tree)
            ts_tree_delete(tree);
        return;
    }

    // Build a faux CBMFileResult so register_file_defs's downstream paths work; we don't
    // need it here because cross-file defs already came in as CBMLSPDef.
    // Finalize registry — O(1) lookups. See go_lsp.c "3c. Finalize"
    // comment for the rationale.
    cbm_registry_finalize(&reg);
    ts_finalize_module_variables(&reg);

    TSLSPContext ctx;
    ts_lsp_init(&ctx, arena, source, source_len, &reg, module_qn, js_mode, jsx_mode, dts_mode, out);
    ctx.cross_file_mode = true;

    // Add imports early so type passes can resolve imported types.
    for (int i = 0; i < import_count; i++) {
        if (import_names && import_qns && import_names[i] && import_qns[i]) {
            ts_lsp_add_import(&ctx, import_names[i], import_qns[i]);
        }
    }
    ts_lsp_collect_import_aliases(&ctx, root);

    ts_collect_namespace_imports(&ctx, root);
    ts_collect_default_imports(&ctx, root);
    ast_sweep_shapes(&ctx, root, &reg);
    ts_register_module_levels_after_sweep(arena, &reg, module_qn, defs, def_count);
    refine_ast_signatures(&ctx, root, &reg);
    apply_jsdoc_signatures(&ctx, root, &reg);
    infer_implicit_returns(&ctx, root, &reg);

    ts_lsp_process_file(&ctx, root);

    if (owns_tree)
        ts_tree_delete(tree);
}

// ── Batch cross-file (Phase 3) ────────────────────────────────────────────────

void cbm_batch_ts_lsp_cross(CBMArena *arena, CBMBatchTSLSPFile *files, int file_count,
                            CBMResolvedCallArray *out) {
    if (!arena || !files || !out || file_count <= 0)
        return;
    // Project-scope merging happens implicitly: every file's CBMLSPDef set already
    // includes both same-file and cross-file defs (built by the caller). The plan §17
    // finding #4 fix ensures the *caller* (pass_calls.c) merges interface declarations
    // by QN before passing them in.
    for (int i = 0; i < file_count; i++) {
        CBMBatchTSLSPFile *f = &files[i];
        cbm_run_ts_lsp_cross(arena, f->source, f->source_len, f->module_qn, f->js_mode, f->jsx_mode,
                             f->dts_mode, f->defs, f->def_count, f->import_names, f->import_qns,
                             f->import_count, f->cached_tree, &out[i]);
    }
}
