/*
 * test_lsp_resolution_probe.c — Aggressive per-scenario LSP type-resolution probe.
 *
 * REPRODUCE-FIRST — green cases are permanent regression guards; red cases are
 * reproduction tests for bugs the call-graph-count check missed.  Do NOT
 * register this suite in test_main.c (a separate agent owns that file).
 *
 * ════════════════════════════════════════════════════════════════════════════
 * WHAT THIS FILE PROBES
 * ──────────────────────
 * The hybrid LSP TYPE-RESOLUTION PASS (pass_lsp_cross.c / cbm_run_X_lsp_cross)
 * is wired for: Go, C, C++, CUDA, Python, JavaScript, TypeScript, TSX, PHP.
 * It is NOT wired (cbm_pxc_has_cross_lsp returns false) for:
 *   - Rust   — cbm_run_rust_lsp_cross EXISTS in rust_lsp.c but is never called
 *   - C#     — cbm_run_cs_lsp_cross EXISTS in cs_lsp.c but is never called
 *   - Java   — cbm_run_java_lsp_cross EXISTS in java_lsp.h but is never called
 *   - Kotlin — NO cross-file LSP function; uses per-file cbm_run_kotlin_lsp only
 *
 * All four missing-wiring cases fall through to the generic name-based resolver
 * (pass_calls.c).  That resolver IS project-wide, so plain same-package function
 * calls still resolve.  What it CANNOT resolve are type-dispatch scenarios where
 * receiver-type knowledge is required (method dispatch, constructor, static call,
 * chained call, inherited method, generics, field-type-hint).
 *
 * The 8 probe scenarios (applied to each of the 9 hybrid-LSP languages where
 * applicable):
 *   S1 — cross-file plain function call   (already covered by test_edge_structural.c
 *          for CALLS presence; here we add more flavours and double as sanity guards)
 *   S2 — method dispatch via receiver type (obj.method() with known type)
 *   S3 — constructor / instantiation      (new T() / T{} / T() → CALLS/USAGE to type)
 *   S4 — static / class-method call       (T.staticM() / T::staticM())
 *   S5 — chained call                     (a.b().c() — second call resolved via first
 *          return type)
 *   S6 — inherited-method call            (subclass instance calls base-class method)
 *   S7 — generic/templated call           (call through parameterized type)
 *   S8 — field-type-hint                  (this.field.method() where field has declared type)
 *
 * ════════════════════════════════════════════════════════════════════════════
 * EXPECTED GREEN / RED REASONING
 * ──────────────────────────────
 * Languages with lsp_cross WIRED (Go, C, C++, Python, TypeScript, PHP):
 *   S1 (cross-file call): GREEN — generic resolver handles it; lsp_cross adds confidence.
 *   S2 (method dispatch): GREEN (Go/Python/TS/PHP have full type inference).
 *   S3 (constructor):     GREEN for most; PHP new T() GREEN, C malloc pattern different.
 *   S4 (static call):     GREEN for Go (pkg.Func), TS (Class.static), Python N/A.
 *   S5 (chained):         GREEN for Go/TS/Python where return-type inference works.
 *   S6 (inherited):       GREEN when inheritance chain is in same index.
 *   S7 (generic):         GREEN for Go generics (1.18+) / TS generics with known type arg.
 *   S8 (field type hint): GREEN for Go/TS/Python where field types are declared.
 *
 * Languages WITHOUT lsp_cross (Rust, Java, Kotlin, C#):
 *   S1 (plain cross-file): GREEN — the generic name-based resolver handles it.
 *   S2 (method dispatch):  RED  — receiver type unknown without lsp_cross; resolver
 *                                  falls through to name-based (may still find it if
 *                                  the method name is unique; in ambiguous cases: RED).
 *   S3 (constructor):      RED  — type-instantiation CALLS from new T() needs type
 *                                  awareness; name-based resolver misses it.
 *   S4 (static call):      RED  — qualified T.Method() — name resolver finds "Method"
 *                                  but can't verify it belongs to T without type info.
 *   S5 (chained):          RED  — intermediate return type unknown → second call lost.
 *   S6 (inherited):        RED  — base-method call from subclass needs lsp_cross to
 *                                  resolve upward through the inheritance chain.
 *   S7 (generic):          RED  — parameterized type erased without lsp_cross.
 *   S8 (field type hint):  RED  — field-declared type unknown → this.field.method() lost.
 *
 * CAVEAT: "RED" means the specific TYPE-RESOLVED CALLS edge that lsp_cross would
 * produce.  For scenarios where the callee name is unambiguous in the project and the
 * generic resolver finds it, the CALLS count may still be >=1 — we assert >= 1 for
 * GREEN and diagnose (but don't require 0) for RED scenarios that may be partially
 * covered by the name-based resolver.  Each RED test asserts the CORRECT outcome
 * (calls >= 1) and will fail / stay RED until lsp_cross is wired for that language.
 *
 * ════════════════════════════════════════════════════════════════════════════
 * HARNESS
 * ────────
 * Mirrors test_edge_structural.c — self-contained static helpers with a LRP_
 * prefix to avoid link conflicts.
 *
 * SUITE(lsp_resolution_probe) registers all RUN_TEST groups but is NOT wired
 * into test_main.c.  The harness infrastructure (tf_pass_count etc.) is
 * declared extern — they live in test_main.c when linked into the full runner.
 */

#include "../src/foundation/compat.h"
#include "test_framework.h"
#include "test_helpers.h"
#include "cbm.h"
#include "helpers.h" // cbm_ts_held_list_builds (S20j)
#include <mcp/mcp.h>
#include <store/store.h>
#include <pipeline/pipeline.h>
#include <foundation/log.h>

#include <string.h>
#include <stdlib.h>
#include <stdio.h>
#include <unistd.h>
#include <sys/stat.h>
#if !defined(_WIN32)
#include <sys/wait.h>
#endif

/* ══════════════════════════════════════════════════════════════════════
 * Harness helpers (LRP_ prefix — avoids collision with other suites).
 * ══════════════════════════════════════════════════════════════════════ */

typedef struct {
    char tmpdir[256];
    char dbpath[512];
    char *project;
    cbm_mcp_server_t *srv;
} LRP_Proj;

typedef struct {
    const char *name; /* relative filename, may include '/' for subdirs */
    const char *content;
} LRP_File;

static void lrp_to_fwd_slashes(char *p) {
    for (; *p; p++) {
        if (*p == '\\')
            *p = '/';
    }
}

static cbm_store_t *lrp_open_indexed(LRP_Proj *lp) {
    /* Freed before reassigning: a fixture that indexes more than once would
     * otherwise drop the previous heap name on the floor. Teardown frees the
     * last one. */
    free(lp->project);
    lp->project = cbm_project_name_from_path(lp->tmpdir);
    if (!lp->project)
        return NULL;
    const char *home = getenv("HOME");
    if (!home)
        home = "/tmp";
    char cache_dir[512];
    snprintf(cache_dir, sizeof(cache_dir), "%s/.cache/codebase-memory-mcp", home);
    cbm_mkdir(cache_dir);
    snprintf(lp->dbpath, sizeof(lp->dbpath), "%s/%s.db", cache_dir, lp->project);
    unlink(lp->dbpath);
    lp->srv = cbm_mcp_server_new(NULL);
    if (!lp->srv)
        return NULL;
    char args[700];
    snprintf(args, sizeof(args), "{\"repo_path\":\"%s\"}", lp->tmpdir);
    char *resp = cbm_mcp_handle_tool(lp->srv, "index_repository", args);
    if (resp)
        free(resp);
    return cbm_store_open_path(lp->dbpath);
}

static cbm_store_t *lrp_index(LRP_Proj *lp, const LRP_File *files, int nfiles) {
    memset(lp, 0, sizeof(*lp));
    snprintf(lp->tmpdir, sizeof(lp->tmpdir), "/tmp/cbm_lrp_XXXXXX");
    if (!cbm_mkdtemp(lp->tmpdir))
        return NULL;
    lrp_to_fwd_slashes(lp->tmpdir);
    for (int i = 0; i < nfiles; i++) {
        char path[700];
        snprintf(path, sizeof(path), "%s/%s", lp->tmpdir, files[i].name);
        char *slash = strrchr(path, '/');
        if (slash && slash > path + strlen(lp->tmpdir)) {
            *slash = '\0';
            cbm_mkdir_p(path, 0755);
            *slash = '/';
        }
        FILE *f = fopen(path, "wb");
        if (!f)
            return NULL;
        fputs(files[i].content, f);
        fclose(f);
    }
    return lrp_open_indexed(lp);
}

static void lrp_cleanup(LRP_Proj *lp, cbm_store_t *store) {
    if (store)
        cbm_store_close(store);
    if (lp->srv) {
        cbm_mcp_server_free(lp->srv);
        lp->srv = NULL;
    }
    free(lp->project);
    lp->project = NULL;
    th_rmtree(lp->tmpdir);
    unlink(lp->dbpath);
    char wal[600], shm[600];
    snprintf(wal, sizeof(wal), "%s-wal", lp->dbpath);
    snprintf(shm, sizeof(shm), "%s-shm", lp->dbpath);
    unlink(wal);
    unlink(shm);
}

/* Returns USAGE edge count (-1 on DB failure). */
static int lrp_usage(LRP_Proj *lp, const LRP_File *files, int nfiles) {
    cbm_store_t *store = lrp_index(lp, files, nfiles);
    int n = store ? cbm_store_count_edges_by_type(store, lp->project, "USAGE") : -1;
    lrp_cleanup(lp, store);
    return n;
}

/* Diagnostic: dump edge histogram to stderr on failure. */
static const char *LRP_ALL_EDGE_TYPES[] = {
    "CALLS",      "CALL_REFERENCE", "DEFINES",    "DEFINES_METHOD", "IMPORTS",    "INHERITS",
    "IMPLEMENTS", "USAGE",          "DECORATES",  "HANDLES",        "HTTP_CALLS", "ASYNC_CALLS",
    "OVERRIDE",   "TESTS",          "TESTS_FILE", "DATA_FLOWS",     NULL};

static void lrp_diag(cbm_store_t *store, const char *project, const char *scenario) {
    if (!store) {
        fprintf(stderr, "    [LRP] %s: no graph DB\n", scenario);
        return;
    }
    char line[512] = {0};
    for (int i = 0; LRP_ALL_EDGE_TYPES[i]; i++) {
        int c = cbm_store_count_edges_by_type(store, project, LRP_ALL_EDGE_TYPES[i]);
        if (c > 0 && strlen(line) < sizeof(line) - 40) {
            char one[48];
            snprintf(one, sizeof(one), "%s=%d ", LRP_ALL_EDGE_TYPES[i], c);
            strncat(line, one, sizeof(line) - strlen(line) - 1);
        }
    }
    fprintf(stderr, "    [LRP] %s edges=[%s]\n", scenario, line[0] ? line : "(none)");
}

/* Count CALLS edges whose resolution strategy starts with `prefix`.
 *
 * The S6 inheritance scenarios need more than "an edge exists": a fixture
 * small enough to have exactly one same-named method can be satisfied by a
 * weak short-name guess that happens to be right, which is precisely the
 * class of edge the receiver-aware guard (#592/#606) removes. Asserting an
 * `lsp_*` strategy is what distinguishes inheritance RESOLUTION from a lucky
 * coincidence. Returns -1 when the edges cannot be read at all. */
static int lrp_count_calls_with_strategy(cbm_store_t *store, const char *project,
                                         const char *prefix) {
    if (!store) {
        return -1;
    }
    cbm_edge_t *edges = NULL;
    int n = 0;
    if (cbm_store_find_edges_by_type(store, project, "CALLS", &edges, &n) != CBM_STORE_OK) {
        return -1;
    }
    char needle[64];
    snprintf(needle, sizeof(needle), "\"strategy\":\"%s", prefix);
    int hits = 0;
    for (int i = 0; i < n; i++) {
        if (edges[i].properties_json && strstr(edges[i].properties_json, needle)) {
            hits++;
        }
    }
    cbm_store_free_edges(edges, n);
    return hits;
}

/* Index + assert CALLS >= floor; on failure emit diagnostics.
 * expect_green=true: ASSERT_TRUE (green guard).
 * expect_green=false: still asserts CALLS>=1 (the correct outcome), so RED
 *   until the bug is fixed — same pattern as test_edge_structural.c. */
static int lrp_assert_calls(const LRP_File *files, int nfiles, int min_calls, const char *scenario,
                            int expect_green) {
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, files, nfiles);
    int got = store ? cbm_store_count_edges_by_type(store, lp.project, "CALLS") : -1;
    if (got < min_calls) {
        fprintf(stderr, "  [LRP] %s FAIL calls=%d expected>=%d %s\n", scenario, got, min_calls,
                expect_green ? "(GREEN regression)" : "(RED reproduction)");
        lrp_diag(store, lp.project, scenario);
    } else if (!expect_green) {
        /* Unexpectedly passing — the lsp_cross wiring may have been added. */
        fprintf(stderr,
                "  [LRP] %s UNEXPECTED PASS calls=%d "
                "(lsp_cross may now be wired — promote to GREEN)\n",
                scenario, got);
    }
    lrp_cleanup(&lp, store);
    return got >= min_calls;
}

/* Count one exact CALLS relationship by unique source/target node names.
 * Returning -1 distinguishes a malformed fixture or DB failure from a genuine
 * missing edge. This prevents broad CALLS totals (including macro/stdlib edges)
 * from masking a missing source-specific relationship. */
static int lrp_exact_edge_by_name(cbm_store_t *store, const char *project, const char *edge_type,
                                  const char *source_name, const char *target_name) {
    if (!store || !project || !edge_type || !source_name || !target_name) {
        return -1;
    }

    cbm_node_t *sources = NULL;
    cbm_node_t *targets = NULL;
    int source_count = 0;
    int target_count = 0;
    if (cbm_store_find_nodes_by_name(store, project, source_name, &sources, &source_count) !=
            CBM_STORE_OK ||
        cbm_store_find_nodes_by_name(store, project, target_name, &targets, &target_count) !=
            CBM_STORE_OK ||
        source_count != 1 || target_count != 1) {
        cbm_store_free_nodes(sources, source_count);
        cbm_store_free_nodes(targets, target_count);
        return -1;
    }

    int64_t source_id = sources[0].id;
    int64_t target_id = targets[0].id;
    cbm_store_free_nodes(sources, source_count);
    cbm_store_free_nodes(targets, target_count);

    cbm_edge_t *edges = NULL;
    int edge_count = 0;
    if (cbm_store_find_edges_by_source_type(store, source_id, edge_type, &edges, &edge_count) !=
        CBM_STORE_OK) {
        cbm_store_free_edges(edges, edge_count);
        return -1;
    }

    int matches = 0;
    for (int i = 0; i < edge_count; i++) {
        if (edges[i].target_id == target_id) {
            matches++;
        }
    }
    cbm_store_free_edges(edges, edge_count);
    return matches;
}

static int lrp_exact_calls_by_name(cbm_store_t *store, const char *project, const char *source_name,
                                   const char *target_name) {
    return lrp_exact_edge_by_name(store, project, "CALLS", source_name, target_name);
}

static int lrp_exact_edge_by_qn_suffix(cbm_store_t *store, const char *project,
                                       const char *edge_type, const char *source_suffix,
                                       const char *target_suffix) {
    cbm_node_t *sources = NULL;
    cbm_node_t *targets = NULL;
    int source_count = 0;
    int target_count = 0;
    if (!store ||
        cbm_store_find_nodes_by_qn_suffix(store, project, source_suffix, &sources, &source_count) !=
            CBM_STORE_OK ||
        cbm_store_find_nodes_by_qn_suffix(store, project, target_suffix, &targets, &target_count) !=
            CBM_STORE_OK ||
        source_count != 1 || target_count != 1) {
        cbm_store_free_nodes(sources, source_count);
        cbm_store_free_nodes(targets, target_count);
        return -1;
    }
    cbm_edge_t *edges = NULL;
    int edge_count = 0;
    int matches = -1;
    if (cbm_store_find_edges_by_source_type(store, sources[0].id, edge_type, &edges, &edge_count) ==
        CBM_STORE_OK) {
        matches = 0;
        for (int i = 0; i < edge_count; i++) {
            if (edges[i].target_id == targets[0].id) {
                matches++;
            }
        }
    }
    cbm_store_free_edges(edges, edge_count);
    cbm_store_free_nodes(sources, source_count);
    cbm_store_free_nodes(targets, target_count);
    return matches;
}

/* ══════════════════════════════════════════════════════════════════════
 * ─── GROUP 1: GO (lsp_cross WIRED) ──────────────────────────────────
 * ══════════════════════════════════════════════════════════════════════
 * Go has the most mature lsp_cross. All 8 scenarios are expected GREEN.
 * S1–S4 are same-package fixtures so the registry has full visibility.
 * S5–S8 use two files to exercise cross-file type propagation.
 */

/* S1 — Go cross-file plain function call. */
TEST(lrp_go_s1_crossfile_call) {
    static const LRP_File f[] = {
        {"util.go", "package app\n\nfunc Double(x int) int { return x * 2 }\n"},
        {"main.go", "package app\n\nfunc Run(n int) int { return Double(n) }\n"}};
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "go/S1/crossfile_call", 1));
    PASS();
}

/* S2 — Go method dispatch via receiver type (cross-file). */
TEST(lrp_go_s2_method_dispatch) {
    /* Counter is defined in counter.go; Run() in runner.go gets a Counter and
     * calls its Inc() method.  The lsp_cross pass sees Counter's type and
     * resolves the method call to Counter.Inc. */
    static const LRP_File f[] = {{"counter.go", "package app\n\ntype Counter struct{ n int }\n\n"
                                                "func (c *Counter) Inc() { c.n++ }\n\n"
                                                "func (c *Counter) Value() int { return c.n }\n"},
                                 {"runner.go", "package app\n\nfunc Run(c *Counter) int {\n"
                                               "    c.Inc()\n    return c.Value()\n}\n"}};
    /* GREEN: Go lsp_cross resolves *Counter receiver → Inc and Value methods. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "go/S2/method_dispatch", 1));
    PASS();
}

/* S3 — Go constructor / struct literal instantiation. */
TEST(lrp_go_s3_constructor) {
    /* NewCounter() is a constructor-style function.  The caller creates a Counter
     * literal and calls NewCounter.  Both the struct literal usage and the function
     * call should produce CALLS edges. */
    static const LRP_File f[] = {
        {"counter.go",
         "package app\n\ntype Counter struct{ start int }\n\n"
         "func NewCounter(start int) *Counter {\n    return &Counter{start: start}\n}\n"},
        {"main.go", "package app\n\nfunc Make(n int) *Counter {\n    return NewCounter(n)\n}\n"}};
    /* GREEN: NewCounter is a top-level function; generic + lsp_cross both see it. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "go/S3/constructor", 1));
    PASS();
}

/* S4 — Go package-qualified static call (pkg.Func). */
TEST(lrp_go_s4_static_call) {
    /* Go's equivalent of a static call: importing another package and calling
     * a top-level function via the package alias. */
    static const LRP_File f[] = {
        {"math/ops.go", "package math\n\nfunc Square(x int) int { return x * x }\n"},
        {"main.go", "package main\n\nimport \"math\"\n\n"
                    "func Run(n int) int { return math.Square(n) }\n"}};
    /* GREEN: lsp_cross maps import alias "math" → package QN, resolves math.Square. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "go/S4/static_call", 1));
    PASS();
}

/* S5 — Go chained call (a.b().c()). */
TEST(lrp_go_s5_chained_call) {
    /* builder.go defines a Builder with two chainable methods; main.go chains them.
     * The second call (.Build()) is resolved via the return type of .Add() → *Builder. */
    static const LRP_File f[] = {{"builder.go",
                                  "package app\n\ntype Builder struct{ items []string }\n\n"
                                  "func NewBuilder() *Builder { return &Builder{} }\n\n"
                                  "func (b *Builder) Add(s string) *Builder {\n    b.items = "
                                  "append(b.items, s)\n    return b\n}\n\n"
                                  "func (b *Builder) Build() []string { return b.items }\n"},
                                 {"main.go", "package app\n\nfunc Make() []string {\n"
                                             "    return NewBuilder().Add(\"x\").Build()\n}\n"}};
    /* GREEN: lsp_cross infers *Builder from NewBuilder() return type, then
     * resolves Add() → *Builder, then resolves Build(). */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "go/S5/chained_call", 1));
    PASS();
}

/* S6 — Go embedded-struct method call (Go's "inheritance"). */
TEST(lrp_go_s6_inherited_method) {
    /* Dog embeds Animal.  Calling dog.Speak() should resolve to Animal.Speak. */
    static const LRP_File f[] = {{"animal.go",
                                  "package zoo\n\ntype Animal struct{ Name string }\n\n"
                                  "func (a *Animal) Speak() string { return a.Name }\n"},
                                 {"dog.go", "package zoo\n\ntype Dog struct{ Animal }\n\n"
                                            "func Run(d *Dog) string { return d.Speak() }\n"}};
    /* GREEN: Go lsp_cross handles embedded-struct field promotion; Speak() is
     * resolved to Animal.Speak via the embedded Animal field. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "go/S6/inherited_method", 1));
    PASS();
}

/* S7 — Go generic function call (Go 1.18 generics). */
TEST(lrp_go_s7_generic_call) {
    /* Map is a generic function in util.go; called from main.go with a concrete type. */
    static const LRP_File f[] = {
        {"util.go",
         "package app\n\nfunc Map[T, U any](xs []T, fn func(T) U) []U {\n"
         "    out := make([]U, len(xs))\n"
         "    for i, x := range xs {\n        out[i] = fn(x)\n    }\n    return out\n}\n"},
        {"main.go", "package app\n\nfunc Double(xs []int) []int {\n"
                    "    return Map(xs, func(x int) int { return x * 2 })\n}\n"}};
    /* GREEN: Map is a top-level generic function; both generic + lsp_cross resolvers
     * find it by name regardless of the type parameter instantiation. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "go/S7/generic_call", 1));
    PASS();
}

/* S8 — Go field-type-hint (this.field.method()). */
TEST(lrp_go_s8_field_type_hint) {
    /* Service has a field `repo *Repo`; its methods call repo.Find(). */
    static const LRP_File f[] = {
        {"repo.go", "package app\n\ntype Repo struct{}\n\n"
                    "func (r *Repo) Find(id int) string { return \"\" }\n"},
        {"service.go", "package app\n\ntype Service struct{ repo *Repo }\n\n"
                       "func (s *Service) Get(id int) string { return s.repo.Find(id) }\n"}};
    /* GREEN: lsp_cross sees s.repo field of type *Repo, resolves repo.Find. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "go/S8/field_type_hint", 1));
    PASS();
}

/* ══════════════════════════════════════════════════════════════════════
 * ─── GROUP 2: C (lsp_cross WIRED) ───────────────────────────────────
 * ══════════════════════════════════════════════════════════════════════
 * C has lsp_cross via cbm_run_c_lsp_cross.  Function-pointer dispatch,
 * struct-field calls, and pointer-to-function calls are the risky paths.
 */

/* S1 — C cross-file plain function call. */
TEST(lrp_c_s1_crossfile_call) {
    static const LRP_File f[] = {
        {"util.c", "int add(int a, int b) { return a + b; }\n"},
        {"main.c", "int add(int a, int b);\n\nint run(int x) { return add(x, 1); }\n"}};
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "c/S1/crossfile_call", 1));
    PASS();
}

/* S2 — C method-like call via function pointer in struct. */
TEST(lrp_c_s2_funcptr_in_struct) {
    /* The C lsp_cross should detect obj.method() where method is a function
     * pointer field with a known type.  This is the C approximation of S2. */
    static const LRP_File f[] = {
        {"ops.c",
         "typedef struct { int (*compute)(int); } Ops;\n\n"
         "static int double_it(int x) { return x * 2; }\n\n"
         "Ops make_ops(void) {\n    Ops o;\n    o.compute = double_it;\n    return o;\n}\n"},
        {"main.c", "typedef struct { int (*compute)(int); } Ops;\n"
                   "Ops make_ops(void);\n\n"
                   "int run(int n) {\n    Ops o = make_ops();\n    return o.compute(n);\n}\n"}};
    /* Uncertain: C lsp_cross may not track function-pointer fields through a
     * cross-file struct.  Assert the CORRECT outcome; RED if unresolved. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "c/S2/funcptr_in_struct", 1));
    PASS();
}

/* S3 — C "constructor" pattern (factory function returns pointer). */
TEST(lrp_c_s3_constructor) {
    static const LRP_File f[] = {{"buf.c",
                                  "#include <stdlib.h>\n"
                                  "typedef struct { int cap; int *data; } Buf;\n\n"
                                  "Buf *buf_new(int cap) {\n    Buf *b = malloc(sizeof(Buf));\n"
                                  "    b->cap = cap;\n    return b;\n}\n"},
                                 {"main.c", "typedef struct { int cap; int *data; } Buf;\n"
                                            "Buf *buf_new(int cap);\n\n"
                                            "Buf *make_buf(int n) { return buf_new(n); }\n"}};
    /* GREEN: buf_new is a plain function; both resolvers find it. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "c/S3/constructor", 1));
    PASS();
}

/* S4 — C "static" pattern: file-scoped helper called across TUs. */
TEST(lrp_c_s4_static_local) {
    /* Note: `static` in C means file-scoped — a static helper in util.c
     * should NOT be resolvable from main.c.  This probes that the resolver
     * does NOT create a spurious cross-file CALLS edge for a static function.
     * Correct outcome: calls == 0 from main.c to helper (it's not exported). */
    static const LRP_File f[] = {
        {"util.c", "static int helper(int x) { return x + 1; }\n\n"
                   "int exported(int x) { return helper(x); }\n"},
        {"main.c", "int exported(int x);\n\nint run(int n) { return exported(n); }\n"}};
    /* The CALLS edge run -> exported should exist.
     * The CALLS edge anything -> helper (static) should NOT span files.
     * We check that at least 1 CALLS edge resolves (run -> exported). */
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 2);
    int calls = store ? cbm_store_count_edges_by_type(store, lp.project, "CALLS") : -1;
    lrp_cleanup(&lp, store);
    /* GREEN guard: exported() is a public function; run->exported resolves. */
    ASSERT_TRUE(calls >= 1);
    PASS();
}

/* S5 — C chained dereference call (ptr->field->method). */
TEST(lrp_c_s5_chained_deref) {
    static const LRP_File f[] = {
        {"node.c", "typedef struct Node { int val; struct Node *next; } Node;\n\n"
                   "int node_val(const Node *n) { return n->val; }\n"},
        {"main.c", "typedef struct Node { int val; struct Node *next; } Node;\n"
                   "int node_val(const Node *n);\n\n"
                   "int run(Node *head) { return node_val(head->next); }\n"}};
    /* GREEN: node_val is a plain function; run->node_val resolves regardless. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "c/S5/chained_deref", 1));
    PASS();
}

/* S6 — C "inheritance" pattern: base struct embedded at start. */
TEST(lrp_c_s6_base_method) {
    static const LRP_File f[] = {
        {"shape.c", "typedef struct { int color; } Shape;\n\n"
                    "int shape_color(const Shape *s) { return s->color; }\n"},
        {"circle.c", "typedef struct { int color; } Shape;\n"
                     "typedef struct { Shape base; float radius; } Circle;\n"
                     "int shape_color(const Shape *s);\n\n"
                     "int run(Circle *c) { return shape_color(&c->base); }\n"}};
    /* GREEN: shape_color is a plain function; run->shape_color resolves. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "c/S6/base_method", 1));
    PASS();
}

/* S7 — C generic callback dispatch.
 * FIXTURE FIX: the previous fixture only ASSIGNED int_cmp to a function pointer
 * and then `(void)fn;` — it never invoked the callback, so there was no call to
 * resolve (only a USAGE for the value reference).  We now (a) invoke the callback
 * through the pointer AND (b) call int_cmp directly cross-file (the same plain
 * cross-file call shape that c/S1 resolves), so a CALLS edge is genuinely
 * exercised. */
TEST(lrp_c_s7_generic_callback) {
    static const LRP_File f[] = {{"compare.c", "int int_cmp(const void *a, const void *b) {\n"
                                               "    return *(const int*)a - *(const int*)b;\n}\n"},
                                 {"sort.c", "typedef int (*CmpFn)(const void *, const void *);\n"
                                            "int int_cmp(const void *a, const void *b);\n\n"
                                            "int my_sort(int *arr, int n) {\n"
                                            "    CmpFn fn = int_cmp;\n"
                                            "    int direct = int_cmp(&arr[0], &arr[1]);\n"
                                            "    return direct + fn(&arr[0], &arr[1]);\n}\n"}};
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "c/S7/generic_callback", 1));
    PASS();
}

/* S8 — C field-type-hint: accessing a known struct member's address. */
TEST(lrp_c_s8_field_call) {
    static const LRP_File f[] = {
        {"logger.c", "typedef struct { int level; } Logger;\n\n"
                     "void log_msg(const Logger *l, const char *msg) { (void)l; (void)msg; }\n"},
        {"service.c", "typedef struct { int level; } Logger;\n"
                      "typedef struct { Logger logger; int id; } Service;\n"
                      "void log_msg(const Logger *l, const char *msg);\n\n"
                      "void run(Service *svc, const char *m) { log_msg(&svc->logger, m); }\n"}};
    /* GREEN: log_msg is a plain function; run->log_msg resolves. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "c/S8/field_call", 1));
    PASS();
}

/* ══════════════════════════════════════════════════════════════════════
 * ─── GROUP 3: C++ (lsp_cross WIRED) ──────────────────────────────────
 * ══════════════════════════════════════════════════════════════════════
 * C++ uses the same c_lsp_cross with cpp_mode=true.  Virtual dispatch,
 * templates, and namespace-qualified calls are the interesting paths.
 */

/* S1 — C++ cross-file plain function call. */
TEST(lrp_cpp_s1_crossfile_call) {
    static const LRP_File f[] = {
        {"util.cpp", "int square(int x) { return x * x; }\n"},
        {"main.cpp", "int square(int x);\n\nint run(int n) { return square(n); }\n"}};
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "cpp/S1/crossfile_call", 1));
    PASS();
}

/* S2 — C++ method dispatch on object (non-virtual). */
TEST(lrp_cpp_s2_method_dispatch) {
    static const LRP_File f[] = {
        {"counter.cpp", "class Counter {\npublic:\n"
                        "    int n;\n    Counter() : n(0) {}\n"
                        "    void inc() { n++; }\n    int val() const { return n; }\n};\n"},
        {"main.cpp", "class Counter;\n\n"
                     "int run() {\n    Counter c;\n    c.inc();\n    return c.val();\n}\n"}};
    /* Uncertain: forward-declaring a class without definition may limit lsp_cross
     * type inference.  Assert the correct outcome. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "cpp/S2/method_dispatch", 1));
    PASS();
}

/* S3 — C++ constructor call. */
TEST(lrp_cpp_s3_constructor) {
    static const LRP_File f[] = {
        {"widget.cpp", "class Widget {\npublic:\n    int id;\n"
                       "    Widget(int id) : id(id) {}\n"
                       "    int get_id() const { return id; }\n};\n"},
        {"main.cpp", "class Widget { public: Widget(int); int get_id() const; };\n\n"
                     "int run(int n) {\n    Widget w(n);\n    return w.get_id();\n}\n"}};
    /* GREEN: Widget(n) constructor call + get_id() method call. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "cpp/S3/constructor", 1));
    PASS();
}

/* S4 — C++ static method call (Class::method). */
TEST(lrp_cpp_s4_static_method) {
    static const LRP_File f[] = {{"registry.cpp", "class Registry {\npublic:\n"
                                                  "    static int count() { return 42; }\n};\n"},
                                 {"main.cpp", "class Registry { public: static int count(); };\n\n"
                                              "int run() { return Registry::count(); }\n"}};
    /* REAL BUG: a C++ static qualified call `Registry::count()` is not resolved to
     * a CALLS edge by the C/C++ lsp_cross (cpp_mode) — diagnostics show calls=0 with
     * the Registry method present (DEFINES_METHOD=1).  The `Class::method()` static
     * scope-resolution form is not handled by the C++ resolver in
     * internal/cbm/lsp (cbm_run_c_lsp_cross, cpp path). */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "cpp/S4/static_method", 1));
    PASS();
}

/* S5 — C++ chained method call. */
TEST(lrp_cpp_s5_chained) {
    static const LRP_File f[] = {
        {"builder.cpp", "class Builder {\npublic:\n"
                        "    Builder& add(int x) { (void)x; return *this; }\n"
                        "    int build() { return 1; }\n};\n"},
        {"main.cpp", "class Builder { public: Builder& add(int); int build(); };\n\n"
                     "int run() { return Builder().add(1).build(); }\n"}};
    /* GREEN: Builder() + add() + build() chain; lsp_cross resolves return types. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "cpp/S5/chained", 1));
    PASS();
}

/* S6 — C++ virtual inherited method call. */
TEST(lrp_cpp_s6_virtual_inherited) {
    static const LRP_File f[] = {
        {"shape.cpp", "class Shape {\npublic:\n    virtual int area() const { return 0; }\n};\n"},
        {"circle.cpp", "class Shape { public: virtual int area() const; };\n\n"
                       "class Circle : public Shape {\npublic:\n"
                       "    int r;\n    Circle(int r) : r(r) {}\n"
                       "    int area() const override { return r * r * 3; }\n"
                       "    int run() const { return Shape::area(); }\n};\n"}};
    /* REAL BUG: the explicit base call `Shape::area()` from Circle::run() is not
     * resolved to a CALLS edge (diagnostics: calls=0, INHERITS=1 present).  Same
     * class as cpp/S4 — the C++ lsp_cross does not resolve `Base::method()`
     * scope-qualified calls (internal/cbm/lsp, cbm_run_c_lsp_cross cpp path). */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "cpp/S6/virtual_inherited", 1));
    PASS();
}

/* S7 — C++ template function call. */
TEST(lrp_cpp_s7_template) {
    static const LRP_File f[] = {
        {"algo.cpp", "template<typename T>\nT clamp(T v, T lo, T hi) {\n"
                     "    if (v < lo) return lo;\n    if (v > hi) return hi;\n    return v;\n}\n"},
        {"main.cpp", "template<typename T> T clamp(T v, T lo, T hi);\n\n"
                     "int run(int n) { return clamp(n, 0, 100); }\n"}};
    /* Uncertain: template functions require instantiation to resolve precisely.
     * The name-based resolver may find clamp regardless; assert CALLS >= 1. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "cpp/S7/template", 1));
    PASS();
}

/* S8 — C++ member field method call. */
TEST(lrp_cpp_s8_field_call) {
    static const LRP_File f[] = {
        {"logger.cpp",
         "class Logger {\npublic:\n    void log(const char *msg) { (void)msg; }\n};\n"},
        {"service.cpp", "class Logger { public: void log(const char *); };\n\n"
                        "class Service {\n    Logger logger;\npublic:\n"
                        "    void run(const char *m) { logger.log(m); }\n};\n"}};
    /* Uncertain: logger.log() — lsp_cross must see logger's type (Logger) from
     * the Service class definition in the same file.  Assert CALLS >= 1. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "cpp/S8/field_call", 1));
    PASS();
}

/* ══════════════════════════════════════════════════════════════════════
 * ─── GROUP 4: RUST (lsp_cross NOT WIRED) ────────────────────────────
 * ══════════════════════════════════════════════════════════════════════
 * cbm_run_rust_lsp_cross EXISTS in rust_lsp.c but cbm_pxc_has_cross_lsp
 * returns false for CBM_LANG_RUST — the pass is NEVER called by the
 * pipeline.  The generic name-based resolver handles S1 (plain call).
 * S2–S8 require type information and are expected RED (assert the correct
 * outcome; they FAIL until cbm_pxc_has_cross_lsp is updated to include Rust).
 *
 * ROOT CAUSE: pass_lsp_cross.c cbm_pxc_has_cross_lsp() switch missing
 *   CBM_LANG_RUST case.
 * FIX LOCATION: src/pipeline/pass_lsp_cross.c line ~280.
 */

/* S1 — Rust cross-file plain function call.
 * REAL BUG (the known cross-LSP dispatch gap — keep RED): `lib::square(n)` does
 * NOT resolve → calls=0.  cbm_registry_resolve (src/pipeline/registry.c:638)
 * splits the callee name on '.', not Rust's '::', so the prefix is the whole
 * "lib::square" and never matches registered QN project.lib.square; and Rust
 * lsp_cross is not wired (pass_lsp_cross.c:cbm_pxc_has_cross_lsp lacks
 * CBM_LANG_RUST).  Fix either the '::' split or wire Rust lsp_cross. */
TEST(lrp_rust_s1_crossfile_call) {
    static const LRP_File f[] = {
        {"lib.rs", "pub fn square(x: i32) -> i32 { x * x }\n"},
        {"main.rs", "mod lib;\n\nfn run(n: i32) -> i32 { lib::square(n) }\n"}};
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "rust/S1/crossfile_call", 1));
    PASS();
}

/* S2 — Rust method dispatch via impl block (receiver type). */
TEST(lrp_rust_s2_method_dispatch) {
    /* Counter is in counter.rs; run() in runner.rs calls c.inc() and c.value().
     * Without lsp_cross, the receiver type Counter is unknown in runner.rs,
     * so the method calls may not resolve to the correct impl methods. */
    static const LRP_File f[] = {{"counter.rs", "pub struct Counter { n: i32 }\n\n"
                                                "impl Counter {\n"
                                                "    pub fn new(n: i32) -> Self { Counter { n } }\n"
                                                "    pub fn inc(&mut self) { self.n += 1; }\n"
                                                "    pub fn value(&self) -> i32 { self.n }\n}\n"},
                                 {"runner.rs",
                                  "mod counter;\n\nfn run(c: &mut counter::Counter) -> i32 {\n"
                                  "    c.inc();\n    c.value()\n}\n"}};
    /* RED (expected to fail): lsp_cross not wired for Rust → method dispatch
     * through typed receiver not resolved by the generic resolver.
     * Root cause: cbm_pxc_has_cross_lsp returns false for CBM_LANG_RUST.
     * This test asserts the CORRECT outcome: calls >= 1. FAILS until fixed. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "rust/S2/method_dispatch", 0));
    PASS();
}

/* S3 — Rust constructor (associated fn new). */
TEST(lrp_rust_s3_constructor) {
    static const LRP_File f[] = {
        {"point.rs",
         "pub struct Point { pub x: f64, pub y: f64 }\n\n"
         "impl Point {\n    pub fn new(x: f64, y: f64) -> Self { Point { x, y } }\n"
         "    pub fn dist(&self) -> f64 { (self.x * self.x + self.y * self.y).sqrt() }\n}\n"},
        {"main.rs", "mod point;\n\nfn run() -> f64 {\n"
                    "    let p = point::Point::new(3.0, 4.0);\n    p.dist()\n}\n"}};
    /* RED: Point::new is a qualified associated function; the name resolver may find
     * "new" generically, but Point::new in context requires lsp_cross.
     * p.dist() requires receiver type Point — lsp_cross needed.
     * Assert CALLS >= 1 (correct outcome). Fails until lsp_cross wired for Rust. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "rust/S3/constructor", 0));
    PASS();
}

/* S4 — Rust static / associated method call (Type::method). */
TEST(lrp_rust_s4_static_method) {
    static const LRP_File f[] = {
        {"config.rs", "pub struct Config { pub debug: bool }\n\n"
                      "impl Config {\n    pub fn default() -> Self { Config { debug: false } }\n"
                      "    pub fn is_debug(&self) -> bool { self.debug }\n}\n"},
        {"app.rs", "mod config;\n\nfn run() -> bool {\n"
                   "    let cfg = config::Config::default();\n    cfg.is_debug()\n}\n"}};
    /* RED: Config::default() is an associated (static-like) function.
     * Without lsp_cross the receiver of is_debug() is unknown. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "rust/S4/static_method", 0));
    PASS();
}

/* S5 — Rust chained method call. */
TEST(lrp_rust_s5_chained) {
    static const LRP_File f[] = {
        {"builder.rs", "pub struct Builder { items: Vec<i32> }\n\n"
                       "impl Builder {\n"
                       "    pub fn new() -> Self { Builder { items: vec![] } }\n"
                       "    pub fn add(mut self, x: i32) -> Self { self.items.push(x); self }\n"
                       "    pub fn build(self) -> Vec<i32> { self.items }\n}\n"},
        {"main.rs", "mod builder;\n\nfn run() -> Vec<i32> {\n"
                    "    builder::Builder::new().add(1).add(2).build()\n}\n"}};
    /* RED: the chain new() → add() → add() → build() requires lsp_cross to track
     * that each add() returns Self (Builder), which is needed to resolve build(). */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "rust/S5/chained", 0));
    PASS();
}

/* S6 — Rust trait method call on concrete type. */
TEST(lrp_rust_s6_trait_method) {
    /* Trait Display is defined in display.rs; Dog implements it in dog.rs.
     * run() in main.rs calls d.show() on a Dog where show() comes from the trait. */
    static const LRP_File f[] = {
        {"display.rs", "pub trait Display {\n    fn show(&self) -> String;\n}\n"},
        {"dog.rs", "mod display;\n\npub struct Dog { pub name: String }\n\n"
                   "impl display::Display for Dog {\n"
                   "    fn show(&self) -> String { self.name.clone() }\n}\n"},
        {"main.rs", "mod dog;\n\nfn run(d: &dog::Dog) -> String {\n    d.show()\n}\n"}};
    /* RED: d.show() on &Dog requires knowing Dog implements Display and that
     * show() maps to Dog's impl — needs lsp_cross + trait resolution. */
    ASSERT_TRUE(lrp_assert_calls(f, 3, 1, "rust/S6/trait_method", 0));
    PASS();
}

/* S7 — Rust generic function call. */
TEST(lrp_rust_s7_generic) {
    static const LRP_File f[] = {
        {"algo.rs", "pub fn max_of<T: PartialOrd>(a: T, b: T) -> T {\n"
                    "    if a > b { a } else { b }\n}\n"},
        {"main.rs", "mod algo;\n\nfn run(x: i32, y: i32) -> i32 {\n    algo::max_of(x, y)\n}\n"}};
    /* REAL BUG (same root cause as rust/S1): a Rust `::`-qualified cross-file path
     * `algo::max_of(...)` is not resolved → calls=0.  cbm_registry_resolve
     * (src/pipeline/registry.c:638) splits the callee on '.', not '::', so the
     * prefix becomes the whole "algo::max_of" and never matches the registered QN
     * (project.algo.max_of); Rust lsp_cross is also not wired
     * (pass_lsp_cross.c:cbm_pxc_has_cross_lsp lacks CBM_LANG_RUST). */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "rust/S7/generic", 0));
    PASS();
}

/* S8 — Rust field method call. */
TEST(lrp_rust_s8_field_call) {
    static const LRP_File f[] = {
        {"logger.rs", "pub struct Logger;\n\nimpl Logger {\n"
                      "    pub fn log(&self, msg: &str) { let _ = msg; }\n}\n"},
        {"service.rs", "mod logger;\n\npub struct Service { pub logger: logger::Logger }\n\n"
                       "impl Service {\n"
                       "    pub fn run(&self, msg: &str) { self.logger.log(msg); }\n}\n"}};
    /* RED: self.logger.log() — lsp_cross must see that self.logger is of type
     * logger::Logger and resolve log() to Logger::log.
     * Without lsp_cross the receiver type is unknown. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "rust/S8/field_call", 0));
    PASS();
}

/* Cross-file call hidden inside format!'s token tree. The visible() control
 * proves the target and ordinary cross-file resolution are present; hidden()
 * requires the Rust LSP's semantic result to be paired with a synthetic
 * CBMCall carrier before pass_calls can materialize the exact graph edge. */
TEST(lrp_rust_crossfile_macro_hidden_call_carrier) {
    static const LRP_File f[] = {
        {"lib.rs", "pub fn render() -> &'static str { \"ok\" }\n"},
        {"main.rs", "mod lib;\n\n"
                    "pub fn visible() -> &'static str { lib::render() }\n\n"
                    "pub fn hidden() -> String { format!(\"{}\", lib::render()) }\n"}};

    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 2);
    int visible_to_render = lrp_exact_calls_by_name(store, lp.project, "visible", "render");
    int hidden_to_render = lrp_exact_calls_by_name(store, lp.project, "hidden", "render");
    if (visible_to_render != 1 || hidden_to_render != 1) {
        fprintf(stderr,
                "  [LRP] rust/macro_hidden_carrier visible->render=%d "
                "hidden->render=%d (expected 1 each)\n",
                visible_to_render, hidden_to_render);
        lrp_diag(store, lp.project, "rust/macro_hidden_carrier");
    }
    lrp_cleanup(&lp, store);

    ASSERT_EQ(visible_to_render, 1); /* ordinary-call control */
    ASSERT_EQ(hidden_to_render, 1);  /* synthetic carrier regression guard */
    PASS();
}

/* ══════════════════════════════════════════════════════════════════════
 * ─── GROUP 5: PYTHON (lsp_cross WIRED) ──────────────────────────────
 * ══════════════════════════════════════════════════════════════════════
 * Python has cbm_run_py_lsp_cross.  Type inference is limited by duck
 * typing, but explicit type annotations (PEP 484) help the LSP.
 */

/* S1 — Python cross-file plain function call. */
TEST(lrp_python_s1_crossfile_call) {
    static const LRP_File f[] = {
        {"util.py", "def triple(x):\n    return x * 3\n"},
        {"main.py", "from .util import triple\n\n\ndef run(n):\n    return triple(n)\n"}};
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "python/S1/crossfile_call", 1));
    PASS();
}

/* S2 — Python method dispatch via known class. */
TEST(lrp_python_s2_method_dispatch) {
    static const LRP_File f[] = {
        {"counter.py", "class Counter:\n"
                       "    def __init__(self):\n        self.n = 0\n\n"
                       "    def inc(self):\n        self.n += 1\n\n"
                       "    def value(self):\n        return self.n\n"},
        {"main.py", "from .counter import Counter\n\n\n"
                    "def run():\n    c = Counter()\n    c.inc()\n    return c.value()\n"}};
    /* GREEN: py_lsp_cross tracks c = Counter() → type Counter; resolves c.inc()
     * and c.value() to Counter.inc / Counter.value. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "python/S2/method_dispatch", 1));
    PASS();
}

/* S3 — Python constructor call (class instantiation). */
TEST(lrp_python_s3_constructor) {
    static const LRP_File f[] = {
        {"widget.py", "class Widget:\n    def __init__(self, name):\n        self.name = name\n\n"
                      "    def label(self):\n        return self.name\n"},
        {"main.py", "from .widget import Widget\n\n\ndef make(name):\n    return Widget(name)\n"}};
    /* GREEN: Widget(name) is a constructor call; py_lsp_cross sees Widget type from
     * the import and creates a CALLS edge make -> Widget.__init__. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "python/S3/constructor", 1));
    PASS();
}

/* S4 — Python class method call (classmethod / staticmethod). */
TEST(lrp_python_s4_class_method) {
    static const LRP_File f[] = {
        {"factory.py", "class Factory:\n"
                       "    @classmethod\n    def create(cls, n):\n        return cls()\n\n"
                       "    @staticmethod\n    def version():\n        return '1.0'\n"},
        {"main.py", "from .factory import Factory\n\n\ndef run():\n"
                    "    v = Factory.version()\n    return v\n"}};
    /* GREEN: Factory.version() is a static method call; lsp_cross resolves it. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "python/S4/class_method", 1));
    PASS();
}

/* S5 — Python chained call. */
TEST(lrp_python_s5_chained) {
    static const LRP_File f[] = {
        {"builder.py",
         "class Builder:\n    def __init__(self):\n        self.items = []\n\n"
         "    def add(self, x):\n        self.items.append(x)\n        return self\n\n"
         "    def build(self):\n        return list(self.items)\n"},
        {"main.py", "from .builder import Builder\n\n\ndef make():\n"
                    "    return Builder().add(1).add(2).build()\n"}};
    /* GREEN: Builder() returns Builder; add() returns self (Builder); build()
     * resolves via return-type chain.  py_lsp_cross handles self-returning methods. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "python/S5/chained", 1));
    PASS();
}

/* S6 — Python inherited method call. */
TEST(lrp_python_s6_inherited_method) {
    static const LRP_File f[] = {
        {"base.py", "class Base:\n    def describe(self):\n        return 'base'\n"},
        {"child.py", "from .base import Base\n\n\nclass Child(Base):\n"
                     "    def extra(self):\n        return 'extra'\n\n\n"
                     "def run(c):\n    return c.describe()\n"}};
    /* MEASURED on main before the guard: strategy=unique_name, cands=1,
     * conf=0.7500. "describe" is the only symbol of that name in this 2-file
     * fixture, so a weak short-name guess happened to be right. In a real repo
     * the same guess binds an arbitrary same-named method (the false edges
     * #1276 targets: accelerator.print() -> MockAccelerator.print), so the
     * Python weak-member guard suppresses member calls whose receiver is
     * unresolved -- here `c`, a bare parameter. c.describe() is the ONLY call
     * in the fixture, so a correctly-suppressed run yields exactly zero CALLS.
     *
     * This is NOT an inheritance case, despite the name, and it has no
     * flip-back condition: `c` is un-annotated, so no receiver type exists to
     * inherit THROUGH. Resolving cross-file base classes cannot recover this
     * edge, because there is nothing to say `c` is a Child. Cross-file
     * inheritance resolution is covered by S6b below, which supplies the
     * receiver type this fixture deliberately withholds.
     *
     * The base_classes extraction bug this comment used to cite is FIXED --
     * extraction_inheritance is green for Python, and base_classes holds clean
     * names with parens, kwargs and generic subscripts already stripped.
     *
     * Tripwire: assert the store opened AND calls == 0 exactly, so an infra/DB
     * failure cannot pass vacuously. */
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 2);
    ASSERT_NOT_NULL(store);
    int calls = cbm_store_count_edges_by_type(store, lp.project, "CALLS");
    lrp_cleanup(&lp, store);
    ASSERT_EQ(calls, 0);
    PASS();
}

/* S6b — Python inherited method call through a receiver whose type IS known.
 *
 * S6 above is deliberately kept as-is, but it cannot demonstrate inheritance
 * resolution: its `def run(c)` parameter carries no annotation, so nothing in
 * the program says `c` is a Child. Whatever binds c.describe() there is a
 * guess about a name, not a fact about a type — which is why it resolves via
 * unique_name and why the Python weak-member guard (#1324) is expected to take
 * it to zero.
 *
 * This row supplies the receiver type three ways — annotated parameter, `self`
 * inside the subclass, and a constructor result — so `Base.describe` is
 * reachable ONLY by crossing the file boundary that `class Child(Base)`
 * declares. Before cbm_pxc_collect_all_defs resolved base spellings to project
 * QNs, py_lsp_cross received "Base" and looked it up as a qualified name, found
 * nothing (Base lives in base.py), and all three fell through to unique_name at
 * confidence 0.75. Asserting the lsp_* strategy is what separates the two
 * outcomes: a short-name guess and a resolved inherited member produce the same
 * edge COUNT here, and only the strategy tells them apart. */
TEST(lrp_python_s6b_inherited_method_typed_receiver) {
    static const LRP_File annotated[] = {
        {"base.py", "class Base:\n    def describe(self):\n        return 'base'\n"},
        {"child.py", "from .base import Base\n\n\nclass Child(Base):\n"
                     "    def extra(self):\n        return 'extra'\n\n\n"
                     "def run(c: Child):\n    return c.describe()\n"}};
    static const LRP_File self_attr[] = {
        {"base.py", "class Base:\n    def describe(self):\n        return 'base'\n"},
        {"child.py", "from .base import Base\n\n\nclass Child(Base):\n"
                     "    def go(self):\n        return self.describe()\n"}};
    static const LRP_File constructed[] = {
        {"base.py", "class Base:\n    def describe(self):\n        return 'base'\n"},
        {"child.py", "from .base import Base\n\n\nclass Child(Base):\n    pass\n\n\n"
                     "def run():\n    return Child().describe()\n"}};
    const LRP_File *shapes[3] = {annotated, self_attr, constructed};
    const char *names[3] = {"annotated_param", "self_attr", "constructor"};

    for (int k = 0; k < 3; k++) {
        LRP_Proj lp;
        cbm_store_t *store = lrp_index(&lp, shapes[k], 2);
        ASSERT_NOT_NULL(store);
        int inherits = cbm_store_count_edges_by_type(store, lp.project, "INHERITS");
        int lsp_calls = lrp_count_calls_with_strategy(store, lp.project, "lsp_");
        if (inherits < 1 || lsp_calls < 1) {
            fprintf(stderr, "  [LRP] python/S6b/%s FAIL inherits=%d lsp_calls=%d\n", names[k],
                    inherits, lsp_calls);
            lrp_diag(store, lp.project, names[k]);
        }
        lrp_cleanup(&lp, store);
        /* INHERITS proves the cross-file base really was resolved; the lsp_
         * strategy proves the CALL rode that relation instead of guessing. */
        ASSERT_TRUE(inherits >= 1);
        ASSERT_TRUE(lsp_calls >= 1);
    }
    PASS();
}

/* S7 — Python type-annotated call (PEP 484 type hint). */
TEST(lrp_python_s7_annotated_call) {
    static const LRP_File f[] = {
        {"repo.py", "class Repo:\n    def find(self, id: int) -> str:\n        return ''\n"},
        {"service.py", "from .repo import Repo\n\n\nclass Service:\n"
                       "    def __init__(self, repo: Repo):\n        self.repo = repo\n\n"
                       "    def get(self, id: int) -> str:\n        return self.repo.find(id)\n"}};
    /* GREEN: self.repo is annotated as Repo; py_lsp_cross reads the annotation
     * and resolves self.repo.find() to Repo.find. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "python/S7/annotated_call", 1));
    PASS();
}

/* S8 — Python field-type-hint (self.field.method()). */
TEST(lrp_python_s8_field_type_hint) {
    /* Service stores a logger field and calls logger.log() in methods. */
    static const LRP_File f[] = {
        {"logger.py", "class Logger:\n    def log(self, msg: str) -> None:\n        pass\n"},
        {"service.py", "from .logger import Logger\n\n\nclass Service:\n"
                       "    def __init__(self):\n        self.logger: Logger = Logger()\n\n"
                       "    def run(self, msg: str):\n        self.logger.log(msg)\n"}};
    /* GREEN: self.logger is annotated as Logger; py_lsp_cross resolves
     * self.logger.log() to Logger.log. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "python/S8/field_type_hint", 1));
    PASS();
}

/* A cross-file dunder can resolve semantically only after the project-wide
 * Python registry is available. Because `left + right` is not a parser call,
 * the cross resolver must return an exact synthetic carrier as well as the
 * semantic record or pass_calls has nothing to materialize. */
TEST(lrp_python_crossfile_dunder_carrier) {
    static const LRP_File f[] = {{"alpha.py", "class Alpha:\n"
                                              "    def __add__(self, other):\n"
                                              "        return self\n"},
                                 {"main.py", "from .alpha import Alpha\n\n"
                                             "def combine(left: Alpha, right: Alpha):\n"
                                             "    return left + right\n"}};

    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 2);
    int combine_to_add = lrp_exact_calls_by_name(store, lp.project, "combine", "__add__");
    if (combine_to_add != 1) {
        fprintf(stderr,
                "  [LRP] python/crossfile_dunder_carrier combine->__add__=%d "
                "(expected 1)\n",
                combine_to_add);
        lrp_diag(store, lp.project, "python/crossfile_dunder_carrier");
    }
    lrp_cleanup(&lp, store);

    ASSERT_EQ(combine_to_add, 1);
    PASS();
}

/* ══════════════════════════════════════════════════════════════════════
 * ─── GROUP 6: TYPESCRIPT (lsp_cross WIRED) ───────────────────────────
 * ══════════════════════════════════════════════════════════════════════
 * TypeScript has cbm_run_ts_lsp_cross.  Static types make S2–S8 more
 * tractable than Python.
 */

/* S1 — TypeScript cross-file plain function call. */
TEST(lrp_ts_s1_crossfile_call) {
    static const LRP_File f[] = {
        {"util.ts", "export function format(s: string): string { return s.trim(); }\n"},
        {"main.ts", "import { format } from './util';\n\n"
                    "export function run(s: string): string { return format(s); }\n"}};
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "ts/S1/crossfile_call", 1));
    PASS();
}

/* S2 — TypeScript method dispatch via typed variable. */
TEST(lrp_ts_s2_method_dispatch) {
    static const LRP_File f[] = {
        {"counter.ts",
         "export class Counter {\n    private n = 0;\n"
         "    inc(): void { this.n++; }\n    value(): number { return this.n; }\n}\n"},
        {"main.ts", "import { Counter } from './counter';\n\n"
                    "export function run(): number {\n"
                    "    const c = new Counter();\n    c.inc();\n    return c.value();\n}\n"}};
    /* GREEN: ts_lsp_cross resolves c: Counter → inc() and value(). */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "ts/S2/method_dispatch", 1));
    PASS();
}

/* S3 — TypeScript constructor call. */
TEST(lrp_ts_s3_constructor) {
    static const LRP_File f[] = {
        {"widget.ts", "export class Widget {\n    constructor(public name: string) {}\n"
                      "    label(): string { return this.name; }\n}\n"},
        {"main.ts",
         "import { Widget } from './widget';\n\n"
         "export function make(name: string): Widget {\n    return new Widget(name);\n}\n"}};
    /* REAL BUG: `new Widget(name)` is extracted (new_expression IS in js_call_types)
     * but produces NO CALLS edge — diagnostics show calls=0 with the Widget
     * constructor present (DEFINES_METHOD=2, IMPORTS=1).  The TS resolver does not
     * link a `new T()` instantiation to the class/constructor node (cf. Python S3,
     * which DOES route Widget(name) → __init__ and passes).  Compare the WIRED
     * Python constructor path in internal/cbm/lsp vs the TS new_expression path. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "ts/S3/constructor", 1));
    PASS();
}

/* S4 — TypeScript static method call. */
TEST(lrp_ts_s4_static_method) {
    static const LRP_File f[] = {
        {"factory.ts", "export class Factory {\n    static version(): string { return '1.0'; }\n"
                       "    static create(): Factory { return new Factory(); }\n}\n"},
        {"main.ts", "import { Factory } from './factory';\n\n"
                    "export function run(): string { return Factory.version(); }\n"}};
    /* GREEN: Factory.version() is a static method; ts_lsp_cross resolves it via
     * the imported Factory class. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "ts/S4/static_method", 1));
    PASS();
}

/* S5 — TypeScript chained method call. */
TEST(lrp_ts_s5_chained) {
    static const LRP_File f[] = {
        {"builder.ts", "export class Builder {\n    private items: number[] = [];\n"
                       "    add(x: number): Builder { this.items.push(x); return this; }\n"
                       "    build(): number[] { return this.items; }\n}\n"},
        {"main.ts", "import { Builder } from './builder';\n\n"
                    "export function run(): number[] {\n"
                    "    return new Builder().add(1).add(2).build();\n}\n"}};
    /* GREEN: ts_lsp_cross infers Builder from new Builder(), add() returns Builder,
     * build() resolves through the chain. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "ts/S5/chained", 1));
    PASS();
}

/* S6 — TypeScript inherited method call. */
TEST(lrp_ts_s6_inherited_method) {
    static const LRP_File f[] = {
        {"base.ts", "export class Base {\n    describe(): string { return 'base'; }\n}\n"},
        {"child.ts",
         "import { Base } from './base';\n\n"
         "export class Child extends Base {\n    extra(): string { return 'child'; }\n}\n\n"
         "export function run(c: Child): string { return c.describe(); }\n"}};
    /* GREEN: c.describe() resolves through `Child extends Base` across files.
     *
     * This scenario was RED for as long as ts_lsp_cross received the base class
     * as its SOURCE SPELLING ("Base") while ts_lookup_member fed embedded_types
     * straight into cbm_registry_lookup_type as a QN — so a base declared in
     * ANOTHER file never matched, the receiver stayed unresolved, and the only
     * call in the fixture died in the weak textual cascade. Its predecessor
     * "pass" came from a unique_name registry fallback ("describe" is unique
     * here, so a weak short-name guess happened to be right); the receiver-aware
     * guard (#592/#606) correctly suppressed that, which is why the tripwire
     * asserted exactly zero.
     *
     * cbm_pxc_collect_all_defs now resolves each base spelling to a project QN
     * through the import map + project registry — the same inputs pass_semantic
     * uses for its INHERITS edge — so `Child extends Base` is a cross-file fact
     * the TS LSP can walk. Asserting the lsp_ts_* strategy is the whole point:
     * it proves the edge came from inheritance RESOLUTION and not from another
     * lucky short-name guess. Keep BOTH assertions — calls>=1 alone would go
     * green again for the wrong reason if the guard ever regressed. */
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 2);
    ASSERT_NOT_NULL(store);
    int calls = cbm_store_count_edges_by_type(store, lp.project, "CALLS");
    int lsp_calls = lrp_count_calls_with_strategy(store, lp.project, "lsp_ts");
    if (calls < 1 || lsp_calls < 1) {
        fprintf(stderr, "  [LRP] ts/S6/inherited_method FAIL calls=%d lsp_ts_calls=%d\n", calls,
                lsp_calls);
        lrp_diag(store, lp.project, "ts/S6/inherited_method");
    }
    lrp_cleanup(&lp, store);
    ASSERT_TRUE(calls >= 1);
    ASSERT_TRUE(lsp_calls >= 1);
    PASS();
}

/* S7 — TypeScript generic function call. */
TEST(lrp_ts_s7_generic) {
    static const LRP_File f[] = {
        {"algo.ts", "export function maxOf<T>(a: T, b: T, cmp: (x: T, y: T) => number): T {\n"
                    "    return cmp(a, b) >= 0 ? a : b;\n}\n"},
        {"main.ts", "import { maxOf } from './algo';\n\n"
                    "export function run(a: number, b: number): number {\n"
                    "    return maxOf(a, b, (x, y) => x - y);\n}\n"}};
    /* GREEN: maxOf is a named import; ts_lsp_cross resolves it regardless of
     * type parameter instantiation. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "ts/S7/generic", 1));
    PASS();
}

/* S8 — TypeScript field-type-hint (this.field.method()). */
TEST(lrp_ts_s8_field_type_hint) {
    static const LRP_File f[] = {
        {"logger.ts",
         "export class Logger {\n    log(msg: string): void { console.log(msg); }\n}\n"},
        {"service.ts", "import { Logger } from './logger';\n\n"
                       "export class Service {\n    private logger: Logger;\n"
                       "    constructor() { this.logger = new Logger(); }\n"
                       "    run(msg: string): void { this.logger.log(msg); }\n}\n"}};
    /* GREEN: this.logger is typed as Logger; ts_lsp_cross sees the field type
     * and resolves this.logger.log() to Logger.log. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "ts/S8/field_type_hint", 1));
    PASS();
}

/* S9 — BARREL / INDEX RE-EXPORT receiver resolution.
 *
 * A barrel (`svc/index.ts` carrying `export * from './logger'`) is the
 * idiomatic way to expose a module group in TypeScript. The importing file
 * names the DIRECTORY, so the receiver's declared type resolves to a module
 * that does not define it — the symbol lives in the re-exporting target.
 *
 * S9a and S9b are byte-identical but for the import specifier, which is what
 * makes the pair a measurement rather than an anecdote:
 *   S9a  import { Logger } from './svc/logger'   — names the defining module
 *   S9b  import { Logger } from './svc'          — names the barrel
 *
 * NOTE this is independent of S8: it breaks a declared FIELD just as readily
 * as a constructor parameter property, so it also caps the S8 path that is
 * documented GREEN. */
TEST(lrp_ts_s9a_direct_module_import) {
    static const LRP_File f[] = {
        {"svc/logger.ts", "export class Logger {\n    log(msg: string): void { console.log(msg); }\n}\n"},
        {"svc/index.ts", "export * from './logger';\n"},
        {"direct.ts", "import { Logger } from './svc/logger';\n\n"
                      "export class DirectService {\n"
                      "    constructor(private readonly logger: Logger) {}\n"
                      "    run(msg: string): void { this.logger.log(msg); }\n}\n"}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 3);
    int exact = store ? lrp_exact_calls_by_name(store, lp.project, "run", "log") : -1;
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/S9a/direct_import   exact(run->log)=%d\n", exact);
    ASSERT_EQ(exact, 1);
    PASS();
}

TEST(lrp_ts_s9b_barrel_reexport) {
    static const LRP_File f[] = {
        {"svc/logger.ts", "export class Logger {\n    log(msg: string): void { console.log(msg); }\n}\n"},
        {"svc/index.ts", "export * from './logger';\n"},
        {"barrel.ts", "import { Logger } from './svc';\n\n"
                      "export class BarrelService {\n"
                      "    constructor(private readonly logger: Logger) {}\n"
                      "    run(msg: string): void { this.logger.log(msg); }\n}\n"}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 3);
    int exact = store ? lrp_exact_calls_by_name(store, lp.project, "run", "log") : -1;
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/S9b/barrel_reexport exact(run->log)=%d\n", exact);
    ASSERT_EQ(exact, 1);
    PASS();
}

/* NOT TESTED HERE, and deliberately so rather than by omission: the AMBIGUOUS
 * barrel — two modules under one directory exporting the same type name. The
 * resolver is written to decline (it requires a unique short-name match), and
 * the candidate sweep is directory-scoped rather than re-export-scoped, so it
 * is coarser than TypeScript's real semantics: a type under the directory but
 * NOT re-exported by index.ts is still a candidate.
 *
 * Two attempts at a test for this were green for the wrong reason — both node
 * lookups returned the harness's -1 "ambiguous or absent" sentinel, which
 * satisfied the assertion without exercising anything. A test that cannot fail
 * is worse than a named gap, so the gap is named. Closing it needs a fixture
 * whose node QNs stay unique while the TYPE name collides, which the current
 * helpers do not express. */

/* S10 — GENERIC calls under a PREFIX OPERATOR (tree-sitter-typescript#282).
 *
 * tree-sitter-typescript parses a call that spells out a type argument under a
 * prefix operator with the operator INSIDE the call:
 *
 *   await this.cache.get<T>(k)
 *   -> call_expression { function: await_expression { member_expression },
 *                        type_arguments, arguments }
 *
 * and `!` / `void` / `typeof` / `-` likewise yield a unary_expression callee.
 * The same calls WITHOUT the type argument, or without the operator, parse
 * correctly. A callee of either wrapper kind matched no branch of the resolver
 * or the extractor, so the call produced no edge at all: absent rather than
 * wrong, which reads as "nothing calls this".
 *
 *   S10a  this.cache.read(key)               control: no operator, no type arg
 *   S10b  this.cache.read<string>(key)       control: type arg, no operator --
 *                                            parses correctly, so S10b is NOT a
 *                                            reproduction and never was red
 *   S10c  await this.cache.get<string>(key)  the await shape (#2242 covers it)
 *   S10d  !this.cache.has<string>(key)       unary: `!`
 *   S10e  void this.cache.read<string>(key)  unary: `void`
 *   S10f  typeof this.cache.read<string>(k)  unary: `typeof`
 *   S10g  !ready<string>()                   unary on a FREE function
 *   S10h  const b = await this.cache.box<string>(k); b.open()
 *                                            the operator's type rule: await
 *                                            unwraps Promise<Box>, so b is a Box
 *   S10i  const t = !this.cache.make<string>(k); t.open()
 *                                            PRECISION: `!` yields a boolean, so
 *                                            open() must NOT resolve to Box.open
 *   S10j  const t = this.cache.make<string>(k); t.open()
 *                                            control for S10i: resolves */
static const char LRP_S10_CACHE[] =
    "export class Box {\n    open(): number { return 1; }\n}\n"
    "export class Cache {\n"
    "    read<T>(key: string): T | undefined { return undefined; }\n"
    "    has<T>(key: string): boolean { return false; }\n"
    "    async get<T>(key: string): Promise<T | undefined> { return undefined; }\n"
    "    async box<T>(key: string): Promise<Box> { return new Box(); }\n"
    "    make<T>(key: string): Box { return new Box(); }\n}\n"
    "export function ready<T>(): boolean { return true; }\n";

/* Index the shared cache module beside one consumer and count exact run->target
 * CALLS edges. -1 = a name was absent or ambiguous (the helper's sentinel). */
static int lrp_ts_s10_exact(const char *consumer, const char *target, const char *label) {
    LRP_File f[2] = {{"cache.ts", LRP_S10_CACHE}, {"consumer.ts", consumer}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 2);
    int exact = store ? lrp_exact_calls_by_name(store, lp.project, "run", target) : -1;
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-26s exact(run->%s)=%d\n", label, target, exact);
    return exact;
}

#define LRP_S10_CONSUMER(body)                                                                    \
    "import { Cache, ready } from './cache';\n\n"                                                 \
    "export class Consumer {\n"                                                                   \
    "    constructor(private readonly cache: Cache) {}\n"                                         \
    "    " body "\n}\n"

TEST(lrp_ts_s10a_plain_member_call) {
    static const LRP_File f[] = {
        {"cache.ts", "export class Cache {\n"
                     "    read<T>(key: string): T | undefined { return undefined; }\n}\n"},
        {"plain.ts", "import { Cache } from './cache';\n\n"
                     "export class PlainService {\n"
                     "    constructor(private readonly cache: Cache) {}\n"
                     "    run(key: string): void { this.cache.read(key); }\n}\n"}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 2);
    int exact = store ? lrp_exact_calls_by_name(store, lp.project, "run", "read") : -1;
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/S10a/plain_call     exact(run->read)=%d\n", exact);
    ASSERT_EQ(exact, 1);
    PASS();
}

TEST(lrp_ts_s10b_generic_member_call) {
    static const LRP_File f[] = {
        {"cache.ts", "export class Cache {\n"
                     "    read<T>(key: string): T | undefined { return undefined; }\n}\n"},
        {"generic.ts", "import { Cache } from './cache';\n\n"
                       "export class GenericService {\n"
                       "    constructor(private readonly cache: Cache) {}\n"
                       "    run(key: string): void { this.cache.read<string>(key); }\n}\n"}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 2);
    int exact = store ? lrp_exact_calls_by_name(store, lp.project, "run", "read") : -1;
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/S10b/generic_call   exact(run->read)=%d\n", exact);
    ASSERT_EQ(exact, 1);
    PASS();
}

TEST(lrp_ts_s10c_await_generic_call) {
    ASSERT_EQ(lrp_ts_s10_exact(
                  LRP_S10_CONSUMER("async run(k: string) { await this.cache.get<string>(k); }"),
                  "get", "S10c/await_generic"),
              1);
    PASS();
}

// mutation-checked 2026-10-16: removed unary_expression from ts_call_callee -> S10d/e/f red;
//   removed it from js_ts_prefix_misparsed_callee -> S10d/e/f/g red; messages name the operator
//   call
TEST(lrp_ts_s10d_not_generic_call) {
    ASSERT_EQ(lrp_ts_s10_exact(
                  LRP_S10_CONSUMER("run(k: string) { return !this.cache.has<string>(k); }"),
                  "has", "S10d/not_generic"),
              1);
    PASS();
}

// mutation-checked 2026-10-16: removed unary_expression from ts_call_callee -> S10d/e/f red;
//   removed it from js_ts_prefix_misparsed_callee -> S10d/e/f/g red; messages name the operator
//   call
TEST(lrp_ts_s10e_void_generic_call) {
    ASSERT_EQ(lrp_ts_s10_exact(
                  LRP_S10_CONSUMER("run(k: string) { void this.cache.read<string>(k); }"),
                  "read", "S10e/void_generic"),
              1);
    PASS();
}

// mutation-checked 2026-10-16: removed unary_expression from ts_call_callee -> S10d/e/f red;
//   removed it from js_ts_prefix_misparsed_callee -> S10d/e/f/g red; messages name the operator
//   call
TEST(lrp_ts_s10f_typeof_generic_call) {
    ASSERT_EQ(lrp_ts_s10_exact(
                  LRP_S10_CONSUMER("run(k: string) { return typeof this.cache.read<string>(k); }"),
                  "read", "S10f/typeof_generic"),
              1);
    PASS();
}

// mutation-checked 2026-10-16: removed unary_expression from js_ts_prefix_misparsed_callee ->
//   red, message names !ready<string>(); the ts_call_callee mutant leaves it green (bare calls
//   resolve by name)
TEST(lrp_ts_s10g_not_generic_free_function) {
    ASSERT_EQ(lrp_ts_s10_exact(LRP_S10_CONSUMER("run() { return !ready<string>(); }"), "ready",
                               "S10g/not_free_function"),
              1);
    PASS();
}

// mutation-checked 2026-10-16: made ts_apply_prefix_operator return its operand -> red, message
//   names b.open()
TEST(lrp_ts_s10h_await_generic_result_typed) {
    ASSERT_EQ(lrp_ts_s10_exact(LRP_S10_CONSUMER("async run(k: string) {\n"
                                                "        const b =\n"
                                                "            await this.cache.box<string>(k);\n"
                                                "        return b.open();\n    }"),
                               "open", "S10h/await_result_typed"),
              1);
    PASS();
}

// mutation-checked 2026-10-16: made ts_apply_prefix_operator return its operand -> exact=1, an
//   invented edge, message names t.open()
TEST(lrp_ts_s10i_not_generic_result_is_boolean) {
    ASSERT_EQ(lrp_ts_s10_exact(LRP_S10_CONSUMER("run(k: string) {\n"
                                                "        const t = !this.cache.make<string>(k);\n"
                                                "        return t.open();\n    }"),
                               "open", "S10i/not_result_boolean"),
              0);
    PASS();
}

TEST(lrp_ts_s10j_generic_result_typed_control) {
    ASSERT_EQ(lrp_ts_s10_exact(LRP_S10_CONSUMER("run(k: string) {\n"
                                                "        const t = this.cache.make<string>(k);\n"
                                                "        return t.open();\n    }"),
                               "open", "S10j/result_typed_control"),
              1);
    PASS();
}

/* ── S11: a name the file binds elsewhere is not a project symbol ─────────
 * In an ES module a name reaches another module's declaration ONLY through
 * an import. So a bare or dotted call whose root identifier is bound by an
 * import of a PACKAGE, or is not imported at all (a global like `describe`
 * or `URL`, a local, a parameter), cannot be a different project module's
 * symbol — whatever the registry's short-name strategies find by spelling.
 * Measured on a NestJS backend (2026-10-16): 618 of 4,020 production CALLS
 * edges were such guesses, 492 of them `throw new NotFoundException()` from
 * @nestjs/common bound to the project's own same-named class.
 *   S11a  describe(...) (jest global)               -> ClubRatesService.describe
 *   S11b  new URL(x) (JS global)                    -> enum member VideoSourceType.URL
 *   S11c  const withTimeout = ...; withTimeout()    -> another class's private method
 *   S11d  validate() from 'class-validator'         -> a project function validate
 *   S11e  new NotFoundException() from @nestjs/common -> a project class of that name
 *   S11f  console.log() (JS global)                 -> a project module console.ts's log
 *   S11g  @Req() from @nestjs/common                -> a project function Req
 *   S11h-k controls: an import of a project file, a same-module function, a
 *         namespace import, and a script file (no imports: its globals are
 *         other files' declarations) all keep their edge.
 *   S11l  S11e + S11h at 60 files, so the PARALLEL resolver is exercised too
 *         (MIN_FILES_FOR_PARALLEL); the small fixtures run sequentially.
 *   S11f is not a spelling guess: the TS resolver binds console.log to its
 *         builtin `console.log`, and the graph lookup's project-prefix retry
 *         found the root console.ts. The builtin gate (lsp_ts_stdlib) stops it:
 *   S11m  script file calling console.log, lib/console.ts plus a second `log`
 *         exist -> no qualified_suffix fallback (the binding guard keeps
 *         script guesses, so only the builtin gate stops it)
 *   S11n  S11f at 60 files, on the PARALLEL resolver.
 * Mutation (2026-10-17): S11c stays 0 with the binding clause disabled -- the
 *         local const is already caught upstream (local-binding guard), so it
 *         is a regression check here, not S11's evidence. Likewise S11l's
 *         parallel describe case: the parallel resolver does not bind it even
 *         unguarded, while the sequential one does (S11a). */
static const char LRP_S11_PROJECT[] =
    "export class ClubRatesService {\n    describe(): string { return ''; }\n}\n"
    "export enum VideoSourceType { URL = 'url', FILE = 'file' }\n"
    "export class NotFoundException extends Error {}\n"
    "export function validate(x: unknown): boolean { return true; }\n"
    "export function Req(): ParameterDecorator { return () => undefined; }\n"
    "export class CardScoringService {\n"
    "    private withTimeout(n: number): number { return n; }\n}\n"
    "export function helper(): number { return 1; }\n";

static const char LRP_S11_CONSOLE[] =
    "export function log(msg: string): void {}\nexport function info(msg: string): void {}\n";

/* `filler` > 0 pads the project with that many unrelated modules. */
static int lrp_ts_s11_exact_n(const char *consumer, const char *target, const char *label,
                              int filler) {
    enum { S11_MAX = 64 };
    LRP_File f[S11_MAX + 3];
    static char names[S11_MAX][32];
    static char bodies[S11_MAX][96];
    int n = 0;
    f[n++] = (LRP_File){"project.ts", LRP_S11_PROJECT};
    f[n++] = (LRP_File){"console.ts", LRP_S11_CONSOLE};
    f[n++] = (LRP_File){"consumer.ts", consumer};
    for (int i = 0; i < filler && i < S11_MAX; i++) {
        snprintf(names[i], sizeof(names[i]), "filler/f%02d.ts", i);
        snprintf(bodies[i], sizeof(bodies[i]), "export function filler%02d(): number { return %d; }\n",
                 i, i);
        f[n++] = (LRP_File){names[i], bodies[i]};
    }
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, n);
    int exact = store ? lrp_exact_calls_by_name(store, lp.project, "run", target) : -1;
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s exact(run->%s)=%d\n", label, target, exact);
    return exact;
}

static int lrp_ts_s11_exact(const char *consumer, const char *target, const char *label) {
    return lrp_ts_s11_exact_n(consumer, target, label, 0);
}

// mutation-checked 2026-10-17: disabled the binding clause in pass_calls.c -> exact=1, red, message names the case
TEST(lrp_ts_s11a_jest_global_describe) {
    ASSERT_EQ(lrp_ts_s11_exact("import { helper } from './project';\n\n"
                               "export function run(): void {\n"
                               "    describe('suite', () => { helper(); });\n}\n",
                               "describe", "S11a/jest_global"),
              0);
    PASS();
}

// mutation-checked 2026-10-17: disabled the binding clause in pass_calls.c -> exact=1, red, message names the case
TEST(lrp_ts_s11b_js_global_constructor) {
    ASSERT_EQ(lrp_ts_s11_exact("import { helper } from './project';\n\n"
                               "export function run(raw: string): string {\n"
                               "    helper();\n    return new URL(raw).host;\n}\n",
                               "URL", "S11b/new_global"),
              0);
    PASS();
}

TEST(lrp_ts_s11c_local_arrow) {
    /* The local arrow is a node named withTimeout too: address the method by
     * its qualified name. */
    LRP_File f[3] = {{"project.ts", LRP_S11_PROJECT},
                     {"console.ts", LRP_S11_CONSOLE},
                     {"consumer.ts", "import { helper } from './project';\n\n"
                                     "export function run(): number {\n"
                                     "    const withTimeout = (n: number): number => n + helper();\n"
                                     "    return withTimeout(5);\n}\n"}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 3);
    int exact = store ? lrp_exact_edge_by_qn_suffix(store, lp.project, "CALLS", "consumer.run",
                                                    "CardScoringService.withTimeout")
                      : -1;
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s exact(run->CardScoringService.withTimeout)=%d\n",
            "S11c/local_arrow", exact);
    ASSERT_EQ(exact, 0);
    PASS();
}

// mutation-checked 2026-10-17: disabled the binding clause in pass_calls.c -> exact=1, red, message names the case
TEST(lrp_ts_s11d_package_import_bare_call) {
    ASSERT_EQ(lrp_ts_s11_exact("import { validate } from 'class-validator';\n\n"
                               "export function run(dto: object): unknown {\n"
                               "    return validate(dto);\n}\n",
                               "validate", "S11d/package_bare"),
              0);
    PASS();
}

// mutation-checked 2026-10-17: disabled the binding clause in pass_calls.c -> exact=1, red, message names the case
TEST(lrp_ts_s11e_package_import_constructor) {
    ASSERT_EQ(lrp_ts_s11_exact("import { NotFoundException } from '@nestjs/common';\n\n"
                               "export function run(): never {\n"
                               "    throw new NotFoundException('missing');\n}\n",
                               "NotFoundException", "S11e/package_new"),
              0);
    PASS();
}

// mutation-checked 2026-10-17: disabled the builtin gate (and binding clause) in pass_calls.c -> exact=1, red, message names the case
TEST(lrp_ts_s11f_global_member_call) {
    ASSERT_EQ(lrp_ts_s11_exact("import { helper } from './project';\n\n"
                               "export function run(): void {\n"
                               "    console.log('n', helper());\n}\n",
                               "log", "S11f/global_member"),
              0);
    PASS();
}

/* S11m: the TS resolver proved `console.log` a builtin, so no name-only
 * fallback may bind it. In a script file (no import) the binding guard keeps
 * its guesses (S11k), so only the builtin gate stops qualified_suffix from
 * matching lib/console.ts's `log` -- an API server's cli/lib/console.ts shape.
 * qualified_suffix runs only among SEVERAL same-name candidates, so a second
 * `log` is required: with one, only unique_name fires and the member guard
 * already drops it (this probe stayed green with the gate disabled). */
// mutation-checked 2026-10-17: stopped the resolver reporting lsp_ts_stdlib -> exact=1, red ([LRP] line names the case)
TEST(lrp_ts_s11m_builtin_skips_name_fallback) {
    LRP_File f[3] = {{"lib/console.ts", LRP_S11_CONSOLE},
                     {"lib/audit.ts", "export function log(event: string): void {}\n"},
                     {"script.ts", "function run(): void {\n    console.log('x');\n}\n"}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 3);
    int exact = store ? lrp_exact_edge_by_qn_suffix(store, lp.project, "CALLS", "script.run",
                                                    "console.log")
                      : -1;
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s exact(run->console.log)=%d\n", "S11m/builtin_no_fallback",
            exact);
    ASSERT_EQ(exact, 0);
    PASS();
}

/* S11n: S11f on the PARALLEL resolver -- a root console.ts must not own the
 * builtin's bare QN through the project-prefix retry there either. */
// mutation-checked 2026-10-17: disabled the builtin gate (and binding clause) in pass_parallel.c -> exact=1, red, message names the case
TEST(lrp_ts_s11n_parallel_builtin) {
    ASSERT_EQ(lrp_ts_s11_exact_n("import { helper } from './project';\n\n"
                                 "export function run(): void {\n"
                                 "    console.log('n', helper());\n}\n",
                                 "log", "S11n/parallel_builtin", 60),
              0);
    PASS();
}

// mutation-checked 2026-10-17: disabled the binding clause in pass_calls.c -> exact=1, red, message names the case
/* S11o: a same-file call inside an index.ts. Its module QN keeps `index`
 * (lib.seed.index) while its functions drop it (lib.seed.printSummary), so
 * same_module never matches and the call only ever resolved by name guess.
 * The binding guard must still see the target as THIS file's declaration. */
// mutation-checked 2026-10-17: disabled the own-file check in cbm_js_ts_binding_excludes_target -> exact=0, red ([LRP] line names the case)
TEST(lrp_ts_s11o_index_file_same_file_call) {
    LRP_File f[2] = {
        {"lib/console.ts", LRP_S11_CONSOLE},
        {"lib/seed/index.ts", "import { info } from '../console';\n\n"
                              "export async function runSeed(): Promise<void> {\n"
                              "    info('start');\n    await printSummary(1);\n}\n\n"
                              "async function printSummary(n: number): Promise<void> {\n"
                              "    info(String(n));\n}\n"}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 2);
    int exact = store ? lrp_exact_edge_by_qn_suffix(store, lp.project, "CALLS", "seed.runSeed",
                                                    "seed.printSummary")
                      : -1;
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s exact(runSeed->printSummary)=%d\n", "S11o/index_same_file",
            exact);
    ASSERT_EQ(exact, 1);
    PASS();
}

/* S11p: a tsconfig path alias to a file whose basename is dotted
 * (`@/auth/roles.decorator`). The alias branch named the module with
 * cbm_pipeline_fqn_module, which strips `.decorator` as if it were an
 * extension, so the import never materialized and the binding guard then
 * dropped the call. The relative branch already uses the folder form. */
// mutation-checked 2026-10-17: alias branch back to cbm_pipeline_fqn_module -> exact=0, red ([LRP] line names the case)
TEST(lrp_ts_s11p_alias_dotted_basename) {
    LRP_File f[3] = {
        {"tsconfig.json", "{\n  \"compilerOptions\": {\n    \"baseUrl\": \".\",\n"
                          "    \"paths\": { \"@/*\": [\"src/*\"] }\n  }\n}\n"},
        {"src/auth/roles.decorator.ts", "export function RequireRoles(): MethodDecorator {\n"
                                        "    return () => undefined;\n}\n"},
        {"src/api/ctl.ts", "import { RequireRoles } from '@/auth/roles.decorator';\n\n"
                           "export class Ctl {\n    @RequireRoles()\n"
                           "    run(): number { return 1; }\n}\n"}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 3);
    /* A method decorator's call is attributed to the module, not the method. */
    int exact = store ? lrp_exact_edge_by_qn_suffix(store, lp.project, "CALLS", "api.ctl",
                                                    "RequireRoles")
                      : -1;
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s exact(api.ctl->RequireRoles)=%d\n", "S11p/alias_dotted",
            exact);
    ASSERT_EQ(exact, 1);
    PASS();
}

TEST(lrp_ts_s11g_package_import_decorator) {
    ASSERT_EQ(lrp_ts_s11_exact("import { Req } from '@nestjs/common';\n\n"
                               "export class Ctl {\n"
                               "    run(@Req() req: unknown): unknown { return req; }\n}\n",
                               "Req", "S11g/package_decorator"),
              0);
    PASS();
}

TEST(lrp_ts_s11h_project_import_control) {
    ASSERT_EQ(lrp_ts_s11_exact("import { helper } from './project';\n\n"
                               "export function run(): number { return helper(); }\n",
                               "helper", "S11h/project_import"),
              1);
    PASS();
}

TEST(lrp_ts_s11i_same_module_control) {
    ASSERT_EQ(lrp_ts_s11_exact("import { helper } from './project';\n\n"
                               "function sibling(): number { return helper(); }\n"
                               "export function run(): number { return sibling(); }\n",
                               "sibling", "S11i/same_module"),
              1);
    PASS();
}

TEST(lrp_ts_s11j_namespace_import_control) {
    ASSERT_EQ(lrp_ts_s11_exact("import * as out from './console';\n\n"
                               "export function run(): void { out.info('x'); }\n",
                               "info", "S11j/namespace_import"),
              1);
    PASS();
}

/* A file with no import is a script: its free names ARE other files'
 * global declarations, so the name guess stays. */
// mutation-checked 2026-10-17: dropped the no-import check in cbm_js_ts_binding_excludes_target -> exact=0, red, message names the case
TEST(lrp_ts_s11k_script_file_control) {
    ASSERT_EQ(lrp_ts_s11_exact("function run(): number { return helper(); }\n", "helper",
                               "S11k/script_file"),
              1);
    PASS();
}

// mutation-checked 2026-10-17: disabled the binding clause in pass_parallel.c -> package_new exact=1, red (the describe case stays 0 unguarded)
/* ── S12: module-level code is resolved too ───────────────────────────────
 * The TS resolver walked functions and classes and skipped every other
 * top-level statement, so no call in module-level code was type-resolved —
 * and a test file is almost entirely module-level code: `describe(() => {
 * let service: Svc; it(() => service.ping()) })`. The extractor already
 * credits those calls to the module, so the resolver only has to walk them
 * with the module as the caller. A top-level `const f = () => ...` is a
 * function the extractor names `module.f`; its body was skipped as well.
 * Measured on a NestJS backend (2026-10-16): 0 of 1,585 test-file calls into
 * project methods were in the graph.
 *   S12a  jest shape: let in describe, assigned in beforeEach, used in it
 *   S12b  a plain top-level statement on a typed module-level const
 *   S12c  a top-level arrow function's body
 *   S12d  control: an inner declaration shadows the outer one */
static const char LRP_S12_SVC[] = "export class Svc {\n    ping(): number { return 1; }\n}\n"
                                  "export class Decoy {\n    ping(): number { return 2; }\n}\n"
                                  "export function make(): Svc { return new Svc(); }\n";

/* CALLS edges into the one node whose QN ends in `target_suffix`, from any
 * source. -1 = the target was absent or ambiguous. */
static int lrp_calls_into_qn_suffix(cbm_store_t *store, const char *project,
                                    const char *target_suffix) {
    cbm_node_t *targets = NULL;
    int target_count = 0;
    if (!store ||
        cbm_store_find_nodes_by_qn_suffix(store, project, target_suffix, &targets, &target_count) !=
            CBM_STORE_OK ||
        target_count != 1) {
        cbm_store_free_nodes(targets, target_count);
        return -1;
    }
    cbm_edge_t *edges = NULL;
    int edge_count = 0;
    int n = -1;
    if (cbm_store_find_edges_by_target_type(store, targets[0].id, "CALLS", &edges, &edge_count) ==
        CBM_STORE_OK) {
        n = edge_count;
    }
    cbm_store_free_edges(edges, edge_count);
    cbm_store_free_nodes(targets, target_count);
    return n;
}

static int lrp_ts_s12_into(const char *name, const char *consumer, const char *target,
                           const char *label) {
    LRP_File f[2] = {{"svc.ts", LRP_S12_SVC}, {name, consumer}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 2);
    int n = store ? lrp_calls_into_qn_suffix(store, lp.project, target) : -1;
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s calls_into(%s)=%d\n", label, target, n);
    return n;
}

/* The caller of the one CALLS edge into `target`, as its QN without the
 * project prefix: `main.run` for a top-level arrow, `main` for the module.
 * Empty when there is not exactly one such edge. */
static void lrp_ts_s12_caller(const char *name, const char *consumer, const char *target,
                              const char *label, char *out, size_t out_len) {
    out[0] = '\0';
    LRP_File f[2] = {{"svc.ts", LRP_S12_SVC}, {name, consumer}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 2);
    cbm_node_t *targets = NULL;
    int target_count = 0;
    if (store &&
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, target, &targets, &target_count) ==
            CBM_STORE_OK &&
        target_count == 1) {
        cbm_edge_t *edges = NULL;
        int edge_count = 0;
        if (cbm_store_find_edges_by_target_type(store, targets[0].id, "CALLS", &edges,
                                                &edge_count) == CBM_STORE_OK &&
            edge_count == 1) {
            cbm_node_t src = {0};
            if (cbm_store_find_node_by_id(store, edges[0].source_id, &src) == CBM_STORE_OK &&
                src.qualified_name) {
                const char *qn = src.qualified_name;
                size_t plen = strlen(lp.project);
                if (strncmp(qn, lp.project, plen) == 0 && qn[plen] == '.')
                    qn += plen + 1;
                snprintf(out, out_len, "%s", qn);
            }
            cbm_node_free_fields(&src);
        }
        cbm_store_free_edges(edges, edge_count);
    }
    cbm_store_free_nodes(targets, target_count);
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s caller(%s)=%s\n", label, target, out[0] ? out : "-");
}

// mutation-checked 2026-10-17: module-level caller disabled -> calls_into=0, red
// (S12a, S12b and S12d inner all red; the [LRP] line names the case)
TEST(lrp_ts_s12a_jest_describe_scope) {
    static const char consumer[] = "import { Svc } from './svc';\n\n"
                                   "describe('svc', () => {\n"
                                   "    let service: Svc;\n"
                                   "    beforeEach(() => { service = new Svc(); });\n"
                                   "    it('pings', () => {\n"
                                   "        expect(service.ping()).toBe(1);\n"
                                   "    });\n});\n";
    ASSERT_EQ(lrp_ts_s12_into("svc.spec.ts", consumer, "Svc.ping", "S12a/jest_describe_scope"), 1);
    /* No function encloses a describe() callback, so the test file is the caller. */
    char caller[128];
    lrp_ts_s12_caller("svc.spec.ts", consumer, "Svc.ping", "S12a/caller", caller, sizeof(caller));
    ASSERT_STR_EQ(caller, "svc.spec");
    PASS();
}

// mutation-checked 2026-10-17: module-level caller disabled -> calls_into=0, red
TEST(lrp_ts_s12b_top_level_statement) {
    static const char consumer[] = "import { make, Svc } from './svc';\n\n"
                                   "const svc: Svc = make();\n"
                                   "svc.ping();\n";
    ASSERT_EQ(lrp_ts_s12_into("main.ts", consumer, "Svc.ping", "S12b/top_level_statement"), 1);
    char caller[128];
    lrp_ts_s12_caller("main.ts", consumer, "Svc.ping", "S12b/caller", caller, sizeof(caller));
    ASSERT_STR_EQ(caller, "main");
    PASS();
}

// mutation-checked 2026-10-17: top-level declarations not walked -> calls_into=0, red
// mutation-checked 2026-10-17: arrow credited to the file by both passes -> count 1,
// caller "main" != "main.run", red
TEST(lrp_ts_s12c_top_level_arrow_function) {
    static const char consumer[] = "import { Svc } from './svc';\n\n"
                                   "export const run = (s: Svc): number => s.ping();\n";
    ASSERT_EQ(lrp_ts_s12_into("main.ts", consumer, "Svc.ping", "S12c/top_level_arrow"), 1);
    /* Credited to the function, not the file: `main.run` names both. */
    char caller[128];
    lrp_ts_s12_caller("main.ts", consumer, "Svc.ping", "S12c/caller", caller, sizeof(caller));
    ASSERT_STR_EQ(caller, "main.run");
    PASS();
}

// mutation-checked 2026-10-17: module-level caller disabled -> inner=0, red
// (the outer=0 half is a control and stays 0 under both mutants)
TEST(lrp_ts_s12d_inner_declaration_shadows) {
    static const char consumer[] = "import { Decoy, Svc } from './svc';\n\n"
                                   "describe('svc', () => {\n"
                                   "    let service: Svc;\n"
                                   "    it('decoy', () => {\n"
                                   "        const service = new Decoy();\n"
                                   "        service.ping();\n"
                                   "    });\n});\n";
    ASSERT_EQ(lrp_ts_s12_into("svc.spec.ts", consumer, "Svc.ping", "S12d/shadow_outer"), 0);
    ASSERT_EQ(lrp_ts_s12_into("svc.spec.ts", consumer, "Decoy.ping", "S12d/shadow_inner"), 1);
    PASS();
}

/* ── S13: services a test obtains from a helper ─────────────────────────────
 * After S12, 243 of 1,585 test-file calls into project methods were still missing
 * on a NestJS backend (2026-10-17), in two shapes:
 *   - a factory that builds the service and returns it in an object literal,
 *     taken by destructuring (`const { service } = makeService()`) or by member
 *     access. The return type was inferred before the factory's locals were bound,
 *     so every field of the returned object was unknown.
 *   - a Nest testing-module lookup (`moduleRef.get(Svc)`), directly or through an
 *     async helper. The container's type lives in a package the index does not
 *     read, so the call had no type at all.
 *   S13a  destructured factory field
 *   S13b  factory result, member access
 *   S13c  control: the returned field keeps its OWN type, not the name's
 *   S13d  container lookup through an async helper
 *   S13e  direct container lookup, with and without a type argument
 *   S13f  controls: a variable argument and a typed Map receiver resolve nothing */
#define LRP_S13_FACTORY(field_init)                                                        \
    "import { Decoy, Svc } from './svc';\n\n"                                              \
    "function makeService(overrides?: { n?: number }) {\n"                                 \
    "    const prisma = { n: overrides?.n ?? 1 };\n"                                       \
    "    const service = " field_init ";\n"                                                \
    "    return {\n        service,\n        prisma,\n    };\n}\n\n"

// mutation-checked 2026-10-17: return inferred without locals -> S13a=0, red, names the case
TEST(lrp_ts_s13a_factory_destructured) {
    ASSERT_EQ(lrp_ts_s12_into("a.spec.ts",
                              LRP_S13_FACTORY("new Svc()") "describe('a', () => {\n"
                                                           "    it('x', () => {\n"
                                                           "        const { service } = "
                                                           "makeService();\n"
                                                           "        service.ping();\n"
                                                           "    });\n});\n",
                              "Svc.ping", "S13a/factory_destructured"),
              1);
    PASS();
}

// mutation-checked 2026-10-17: return inferred without locals -> S13b=0, red, names the case
TEST(lrp_ts_s13b_factory_member_access) {
    ASSERT_EQ(lrp_ts_s12_into("b.spec.ts",
                              LRP_S13_FACTORY("new Svc()") "describe('b', () => {\n"
                                                           "    it('x', () => {\n"
                                                           "        const h = makeService();\n"
                                                           "        h.service.ping();\n"
                                                           "    });\n});\n",
                              "Svc.ping", "S13b/factory_member_access"),
              1);
    PASS();
}

// mutation-checked 2026-10-17: return inferred without locals -> field_is_decoy=0, red
TEST(lrp_ts_s13c_factory_field_keeps_its_type) {
    static const char consumer[] = LRP_S13_FACTORY("new Decoy()") "describe('c', () => {\n"
                                                                  "    it('x', () => {\n"
                                                                  "        const { service } = "
                                                                  "makeService();\n"
                                                                  "        service.ping();\n"
                                                                  "    });\n});\n";
    ASSERT_EQ(lrp_ts_s12_into("c.spec.ts", consumer, "Svc.ping", "S13c/field_not_svc"), 0);
    ASSERT_EQ(lrp_ts_s12_into("c.spec.ts", consumer, "Decoy.ping", "S13c/field_is_decoy"), 1);
    PASS();
}

// mutation-checked 2026-10-17: container lookup disabled -> S13d=0, red, names the case
TEST(lrp_ts_s13d_container_through_async_helper) {
    ASSERT_EQ(lrp_ts_s12_into("d.spec.ts",
                              "import { Test } from '@nestjs/testing';\n"
                              "import { Svc } from './svc';\n\n"
                              "async function buildService() {\n"
                              "    const moduleRef = await Test.createTestingModule({\n"
                              "        providers: [Svc],\n    }).compile();\n"
                              "    return moduleRef.get(Svc);\n}\n\n"
                              "describe('d', () => {\n"
                              "    it('x', async () => {\n"
                              "        const service = await buildService();\n"
                              "        service.ping();\n"
                              "    });\n});\n",
                              "Svc.ping", "S13d/async_helper"),
              1);
    PASS();
}

/* One CALLS edge per caller/target pair, so each lookup shape gets its own file. */
#define LRP_S13E(get_call)                                                                 \
    "import { Test } from '@nestjs/testing';\n"                                            \
    "import { Svc } from './svc';\n\n"                                                     \
    "describe('e', () => {\n"                                                              \
    "    it('x', async () => {\n"                                                          \
    "        const moduleRef = await Test.createTestingModule({\n"                         \
    "            providers: [Svc],\n        }).compile();\n"                               \
    "        const a = " get_call ";\n"                                                    \
    "        a.ping();\n"                                                                  \
    "    });\n});\n"

// mutation-checked 2026-10-17: container lookup disabled -> direct_get=0, red (typed case
// not reached: the first assert stops the test)
TEST(lrp_ts_s13e_container_direct) {
    ASSERT_EQ(lrp_ts_s12_into("e.spec.ts", LRP_S13E("moduleRef.get(Svc)"), "Svc.ping",
                              "S13e/direct_get"),
              1);
    ASSERT_EQ(lrp_ts_s12_into("e2.spec.ts", LRP_S13E("moduleRef.get<Svc>(Svc)"), "Svc.ping",
                              "S13e/direct_get_typed"),
              1);
    PASS();
}

// mutation-checked 2026-10-17: scope-binding check dropped -> variable_argument=1, red
// mutation-checked 2026-10-17: typed-receiver check dropped -> typed_map_receiver=1, red
TEST(lrp_ts_s13f_container_controls) {
    /* `key` is a variable holding a Decoy, not a class: no lookup is inferred. */
    ASSERT_EQ(lrp_ts_s12_into("f.spec.ts",
                              "import { cache } from 'some-cache-lib';\n"
                              "import { Decoy } from './svc';\n\n"
                              "describe('f', () => {\n"
                              "    it('x', () => {\n"
                              "        const key = new Decoy();\n"
                              "        const v = cache.get(key);\n"
                              "        v.ping();\n"
                              "    });\n});\n",
                              "Decoy.ping", "S13f/variable_argument"),
              0);
    /* A typed receiver keeps its own signature: Map.get never means "an instance of
     * the key". */
    ASSERT_EQ(lrp_ts_s12_into("g.spec.ts",
                              "import { Decoy, Svc } from './svc';\n\n"
                              "describe('g', () => {\n"
                              "    it('x', () => {\n"
                              "        const reg = new Map<typeof Svc, Decoy>();\n"
                              "        reg.get(Svc)!.ping();\n"
                              "    });\n});\n",
                              "Svc.ping", "S13f/typed_map_receiver"),
              0);
    PASS();
}

/* ── S14: the last invented edges ─────────────────────────────────────────
 * After S11-S13, 14 CALLS edges on a NestJS backend (2026-10-17) still named a
 * target the call never reaches:
 *   - 5 `console.log()` inside `export const log = { info: (m) => ... }`. The
 *     extractor credits the call to the function `module.info`; the resolver
 *     walked the initializer as module-level code, so its builtin answer
 *     matched no call and a name guess bound the file's own `log` object.
 *   - 7 `moduleRef.get(Svc)` container lookups, name-guessed onto a test's
 *     `useValue: { get: ... }` stub.
 *   - a bare `describe()` onto a service method, and `new URL()` onto an enum
 *     member, both in files with no import.
 *   S14a  the console shape: no edge onto `log`
 *   S14b  control: `log.info()` keeps its edge onto `info`
 *   S14c  a container lookup is not name-guessed onto a same-file `get`
 *   S14d  a bare `describe()` in a script file onto a class's describe method
 *   S14e  `new URL()` in a script file onto an enum member named URL
 *   S14f  the same shapes on the parallel resolver
 *   S14g  control: an untyped loop variable's `f.from()` keeps its edge onto
 *         the object-literal function `from` (correct, and kept by design)
 *   S14h  a typed call inside an object-literal function is credited to it */
static const char LRP_S14_CLI[] = "export class Svc {\n    ping(): number { return 1; }\n}\n"
                                  "export const log = {\n"
                                  "    info: (msg: string) => console.log(msg),\n"
                                  "    dim: (msg: string) => console.log(msg),\n"
                                  "    pinger: (s: Svc) => s.ping(),\n"
                                  "};\n"
                                  "export function run(): void { log.info('x'); }\n";

/* `filler` > 0 pads the project with that many unrelated modules. */
static int lrp_ts_s14_edge_n(const char *consumer, const char *source_suffix,
                             const char *target_suffix, const char *label, int filler) {
    enum { S14_MAX = 64 };
    LRP_File f[S14_MAX + 2];
    static char names[S14_MAX][32];
    static char bodies[S14_MAX][96];
    int n = 0;
    f[n++] = (LRP_File){"cli.ts", LRP_S14_CLI};
    if (consumer) {
        f[n++] = (LRP_File){"consumer.ts", consumer};
    }
    for (int i = 0; i < filler && i < S14_MAX; i++) {
        snprintf(names[i], sizeof(names[i]), "filler/f%02d.ts", i);
        snprintf(bodies[i], sizeof(bodies[i]), "export function filler%02d(): number { return %d; }\n",
                 i, i);
        f[n++] = (LRP_File){names[i], bodies[i]};
    }
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, n);
    int exact = store ? lrp_exact_edge_by_qn_suffix(store, lp.project, "CALLS", source_suffix,
                                                    target_suffix)
                      : -1;
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s exact(%s->%s)=%d\n", label, source_suffix, target_suffix,
            exact);
    return exact;
}

static const char LRP_S14_DI[] = "import { Svc } from './cli';\n\n"
                                 "const stub = {\n    get: (k: string) => k,\n};\n"
                                 "export function build(moduleRef) { return moduleRef.get(Svc); }\n";

// Note: the 2026-10-18 markers in S14 and S15 name the QNs from before untyped file-level
// literals were named apart (`cli.info` is now `cli.log.info`); their rule mutants were not
// re-run against the renamed targets.
// mutation-checked 2026-10-18: object literal walked as module code -> cli.info->cli.log=1, red
TEST(lrp_ts_s14a_global_receiver_same_module) {
    ASSERT_EQ(lrp_ts_s14_edge_n(NULL, "cli.log.info", "cli.log", "S14a/global_receiver", 0), 0);
    PASS();
}

TEST(lrp_ts_s14b_module_receiver_control) {
    ASSERT_EQ(lrp_ts_s14_edge_n(NULL, "cli.run", "cli.log.info", "S14b/module_receiver", 0), 1);
    PASS();
}

// mutation-checked 2026-10-18: container call not reported as leaving -> build->get=1, red
TEST(lrp_ts_s14c_container_lookup_not_guessed) {
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S14_DI, "consumer.build", "consumer.stub.get",
                                "S14c/container_lookup", 0),
              0);
    PASS();
}

// mutation-checked 2026-10-18: bare-call-onto-Method rule disabled -> run->describe=1, red
TEST(lrp_ts_s14d_bare_call_onto_method) {
    ASSERT_EQ(lrp_ts_s11_exact("export function run(): void {\n"
                               "    describe('suite', () => undefined);\n}\n",
                               "describe", "S14d/bare_onto_method"),
              0);
    PASS();
}

// mutation-checked 2026-10-18: enum-member rule disabled -> run->URL=1, red
TEST(lrp_ts_s14e_new_onto_enum_member) {
    ASSERT_EQ(lrp_ts_s11_exact("export function run(raw: string): string {\n"
                               "    return new URL(raw).host;\n}\n",
                               "URL", "S14e/new_onto_enum_member"),
              0);
    PASS();
}

// mutation-checked 2026-10-18: shape rules off in the parallel pass only -> parallel_bare=1, red
// (also red under the object-walk, container, bare and enum mutants, each on its own case)
TEST(lrp_ts_s14f_parallel_resolver) {
    ASSERT_EQ(lrp_ts_s14_edge_n(NULL, "cli.log.info", "cli.log", "S14f/parallel_global_recv", 60), 0);
    ASSERT_EQ(lrp_ts_s14_edge_n(NULL, "cli.run", "cli.log.info", "S14f/parallel_module_recv", 60), 1);
    ASSERT_EQ(lrp_ts_s11_exact_n("export function run(): void {\n"
                                 "    describe('suite', () => undefined);\n}\n",
                                 "describe", "S14f/parallel_bare_method", 60),
              0);
    ASSERT_EQ(lrp_ts_s11_exact_n("export function run(raw: string): string {\n"
                                 "    return new URL(raw).host;\n}\n",
                                 "URL", "S14f/parallel_enum_member", 60),
              0);
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S14_DI, "consumer.build", "consumer.stub.get",
                                "S14f/parallel_container", 60),
              0);
    PASS();
}

/* A typed literal's function is named by its variable, `consumer.FIELDS.from` (S19b). */
TEST(lrp_ts_s14g_object_function_control) {
    ASSERT_EQ(lrp_ts_s14_edge_n("interface Field {\n    from: (r: string) => string;\n}\n"
                                "const FIELDS: Field[] = [{ from: (r: string) => r }];\n"
                                "export function run(): void {\n"
                                "    for (const f of FIELDS) f.from('x');\n}\n",
                                "consumer.run", "consumer.FIELDS._0.from", "S14g/object_function", 0),
              1);
    PASS();
}

// mutation-checked 2026-10-18: object literal walked as module code -> pinger->Svc.ping=0, red
TEST(lrp_ts_s14h_object_function_caller) {
    ASSERT_EQ(lrp_ts_s14_edge_n(NULL, "cli.log.pinger", "Svc.ping", "S14h/object_fn_caller", 0), 1);
    PASS();
}

/* ── S15: the five invented edges S14 left ────────────────────────────────
 * Each reproduced in a fixture first (2026-10-18), on a NestJS backend:
 *   - 3 container lookups whose receiver is TYPED by the package
 *     (`const module: TestingModule`, or a helper declared
 *     `Promise<TestingModule>`): S13b required an unknown receiver type.
 *   - 1 lookup inside a helper declared in a describe(): the extractor names
 *     it `module.buildService` and credits its calls to it, the resolver
 *     walked it as module-level code, so its answer matched nothing.
 *   - `chalk.dim()` under `import chalk from "chalk"`, matched same_module
 *     onto the file's own object-literal `log.dim`.
 *   S15a  typed container receiver: no edge onto a same-file `get`
 *   S15b  receiver typed by a helper's declared return
 *   S15c  control: a project-typed receiver keeps its real method
 *   S15d  a lookup inside a describe()-nested helper is not guessed
 *   S15e  a call inside a nested named function is credited to it
 *   S15f  a package-rooted member call is not matched onto a same-file name
 *   S15g  control: a free-rooted member call keeps its same-file target
 *   S15h  the same shapes on the parallel resolver */
static const char LRP_S15_TYPED[] =
    "import { Svc } from './cli';\n"
    "import { Test, type TestingModule } from '@nestjs/testing';\n\n"
    "const stub = {\n    get: (k: string) => k,\n};\n"
    "export async function build(): Promise<Svc> {\n"
    "    const module: TestingModule = await Test.createTestingModule({}).compile();\n"
    "    return module.get<Svc>(Svc);\n}\n";

static const char LRP_S15_HELPER[] =
    "import { Svc } from './cli';\n"
    "import { Test, type TestingModule } from '@nestjs/testing';\n\n"
    "const stub = {\n    get: (k: string) => k,\n};\n"
    "async function mk(): Promise<TestingModule> {\n"
    "    return Test.createTestingModule({}).compile();\n}\n"
    "export async function build(): Promise<Svc> {\n"
    "    const m = await mk();\n"
    "    return m.get(Svc);\n}\n";

static const char LRP_S15_NESTED[] =
    "import { Svc } from './cli';\n"
    "import { Test } from '@nestjs/testing';\n\n"
    "const stub = {\n    get: (k: string) => k,\n};\n"
    "describe('suite', () => {\n"
    "    const buildService = async (): Promise<Svc> => {\n"
    "        const moduleRef = await Test.createTestingModule({}).compile();\n"
    "        return moduleRef.get(Svc);\n"
    "    };\n"
    "    const pinger = (s: Svc) => s.ping();\n"
    "    function pingFn(s: Svc): number {\n        return s.ping();\n    }\n"
    "});\n"
    "export function outer(): (s: Svc) => number {\n"
    "    const inner = (s: Svc) => s.ping();\n"
    "    return inner;\n}\n";

static const char LRP_S15_CHALK[] = "import chalk from 'chalk';\n\n"
                                    "export const log = {\n"
                                    "    dim: (m: string) => console.log(chalk.dim(m)),\n"
                                    "};\n"
                                    "export function printTable(): void {\n"
                                    "    console.log(chalk.dim('-'));\n}\n";

// mutation-checked 2026-10-18: typed-receiver rule off -> build->get=1, red
// mutation-checked 2026-10-18: source import check off -> build->get=1, red
TEST(lrp_ts_s15a_typed_container_receiver) {
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S15_TYPED, "consumer.build", "consumer.stub.get",
                                "S15a/typed_receiver", 0),
              0);
    PASS();
}

// mutation-checked 2026-10-18: typed-receiver rule off -> build->get=1, red
// mutation-checked 2026-10-18: source import check off -> build->get=1, red
TEST(lrp_ts_s15b_helper_typed_receiver) {
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S15_HELPER, "consumer.build", "consumer.stub.get",
                                "S15b/helper_return_receiver", 0),
              0);
    PASS();
}

TEST(lrp_ts_s15c_project_typed_receiver_control) {
    ASSERT_EQ(lrp_ts_s14_edge_n("import { Svc } from './cli';\n\n"
                                "class Registry {\n    get(k: unknown): number { return 1; }\n}\n"
                                "export function build(r: Registry): number { return r.get(Svc); }\n",
                                "consumer.build", "consumer.Registry.get",
                                "S15c/project_receiver", 0),
              1);
    PASS();
}

// mutation-checked 2026-10-18: nested helpers not walked -> buildService->get=1, red
TEST(lrp_ts_s15d_nested_helper_lookup) {
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S15_NESTED, "consumer.buildService", "consumer.stub.get",
                                "S15d/nested_helper_lookup", 0),
              0);
    PASS();
}

// mutation-checked 2026-10-18: nested helpers not walked -> pinger->Svc.ping=0, red
TEST(lrp_ts_s15e_nested_function_caller) {
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S15_NESTED, "consumer.pinger", "Svc.ping",
                                "S15e/describe_arrow_caller", 0),
              1);
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S15_NESTED, "consumer.pingFn", "Svc.ping",
                                "S15e/describe_function_caller", 0),
              1);
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S15_NESTED, "consumer.inner", "Svc.ping",
                                "S15e/function_arrow_caller", 0),
              1);
    PASS();
}

// mutation-checked 2026-10-18: package-root rule off -> printTable->dim=1, red
TEST(lrp_ts_s15f_package_root_member_call) {
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S15_CHALK, "consumer.printTable", "consumer.log.dim",
                                "S15f/package_root", 0),
              0);
    PASS();
}

// mutation-checked 2026-10-18: package-root rule judges every root -> free_root=0, red
TEST(lrp_ts_s15g_free_root_member_call_control) {
    /* The package import is unrelated, so the file has imports and the rule is
     * reachable: a mutant that judges every root turns this red. */
    ASSERT_EQ(lrp_ts_s14_edge_n("import chalk from 'chalk';\n\n"
                                "export const log = {\n"
                                "    dim: (m: string) => chalk.bold(m),\n"
                                "};\n"
                                "export function printTable(): void {\n    log.dim('x');\n}\n",
                                "consumer.printTable", "consumer.log.dim", "S15g/free_root", 0),
              1);
    PASS();
}

// mutation-checked 2026-10-18: typed, nested and package-root rules each off -> parallel_typed,
// parallel_nested_lookup and parallel_package_root each =1, red
// mutation-checked 2026-10-18: package-root rule off in the parallel pass only ->
// parallel_package_root=1, red (the only probe that moved)
TEST(lrp_ts_s15h_parallel_resolver) {
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S15_TYPED, "consumer.build", "consumer.stub.get",
                                "S15h/parallel_typed", 60),
              0);
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S15_NESTED, "consumer.buildService", "consumer.stub.get",
                                "S15h/parallel_nested_lookup", 60),
              0);
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S15_NESTED, "consumer.pinger", "Svc.ping",
                                "S15h/parallel_nested_caller", 60),
              1);
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S15_CHALK, "consumer.printTable", "consumer.log.dim",
                                "S15h/parallel_package_root", 60),
              0);
    PASS();
}

/* ── S16: calls inside a class credited to the FILE ──────────────────────
 * Measured 2026-10-18 on a NestJS backend: 10 CALLS edges sourced at a
 * `<file>.ts.__file__` node and 3 lost outright. The extractor named a helper
 * declared inside a method (`const write = async (tx) => ...`) or a function in a
 * field's object literal (`key = { search: (q) => ... }`) `Class.name`, a QN no
 * node carries, so the edge fell back to the File; and the resolver never walked
 * class fields, so their calls were left to a name guess. The `Decoy` class shares
 * every short name, so no guess can produce an edge these probes count.
 *   S16a  an arrow helper in a method: its call is the method's
 *   S16b  a function declaration in a method: same
 *   S16c  a `this.` call in a method's helper resolves onto the class's own method
 *   S16d  an arrow-function field keeps its own node and resolves by type
 *   S16e  a function deeper in a field initializer is credited to the class (a
 *         direct member of the field's object is its own node since S17)
 *   S16f  nothing in the file is credited to the File
 *   S16g  the same shapes on the parallel resolver */
static const char LRP_S16_GHOST[] =
    "import { Svc, run } from './cli';\n\n"
    "export class Decoy {\n"
    "    ping(): number { return 2; }\n"
    "    stopTimer(): void {}\n"
    "    tag(q: string): string { return q; }\n}\n"
    "export class Ghost {\n"
    "    constructor(private readonly svc: Svc) {}\n"
    "    createRow(): Promise<number> {\n"
    "        const write = async (tx: unknown) => this.svc.ping();\n"
    "        return write('a');\n    }\n"
    "    merge(): number {\n"
    "        function inner(): void { run(); }\n"
    "        inner();\n        return 1;\n    }\n"
    "    private stopTimer(): void {}\n"
    "    register(): void {\n"
    "        const shutdown = async () => {\n            this.stopTimer();\n        };\n"
    "        void shutdown;\n    }\n"
    "    onEvent = (): void => {\n        this.stopTimer();\n    };\n"
    "    readonly key = {\n        search: (q: string): string => this.tag(q),\n    };\n"
    "    readonly opts = {\n        nested: { label: (q: string): string => this.tag(q) },\n    };\n"
    "    private tag(q: string): string { return q; }\n}\n";

/* CALLS edges whose source is the consumer's File node. */
static int lrp_ts_s16_file_calls(const char *consumer, const char *label) {
    LRP_File f[2] = {{"cli.ts", LRP_S14_CLI}, {"consumer.ts", consumer}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 2);
    cbm_node_t *files = NULL;
    int file_count = 0;
    int n = -1;
    if (store && cbm_store_find_nodes_by_qn_suffix(store, lp.project, "consumer.ts.__file__",
                                                   &files, &file_count) == CBM_STORE_OK &&
        file_count == 1) {
        cbm_edge_t *edges = NULL;
        int edge_count = 0;
        if (cbm_store_find_edges_by_source_type(store, files[0].id, "CALLS", &edges,
                                                &edge_count) == CBM_STORE_OK) {
            n = edge_count;
        }
        cbm_store_free_edges(edges, edge_count);
    }
    cbm_store_free_nodes(files, file_count);
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s file_calls=%d\n", label, n);
    return n;
}

// mutation-checked 2026-10-19: extractor class rule off -> createRow->Svc.ping=0, red
// mutation-checked 2026-10-18: outer-caller rule off -> createRow->Svc.ping=0, red
TEST(lrp_ts_s16a_method_arrow_helper) {
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S16_GHOST, "consumer.Ghost.createRow", "cli.Svc.ping",
                                "S16a/method_arrow_helper", 0),
              1);
    PASS();
}

// mutation-checked 2026-10-19: extractor class rule off -> merge->run=0, red
// mutation-checked 2026-10-18: outer-caller rule off -> merge->run=0, red
TEST(lrp_ts_s16b_method_function_helper) {
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S16_GHOST, "consumer.Ghost.merge", "cli.run",
                                "S16b/method_function_helper", 0),
              1);
    PASS();
}

// mutation-checked 2026-10-19: extractor class rule off -> register->stopTimer=0, red
// mutation-checked 2026-10-18: outer-caller rule off -> register->stopTimer=0, red
TEST(lrp_ts_s16c_helper_this_call) {
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S16_GHOST, "consumer.Ghost.register",
                                "consumer.Ghost.stopTimer", "S16c/helper_this_call", 0),
              1);
    PASS();
}

// mutation-checked 2026-10-18: class fields not walked -> onEvent->stopTimer=0, red
// mutation-checked 2026-10-18: field arrow not walked as a function -> onEvent->stopTimer=0, red
TEST(lrp_ts_s16d_arrow_field) {
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S16_GHOST, "consumer.Ghost.onEvent",
                                "consumer.Ghost.stopTimer", "S16d/arrow_field", 0),
              1);
    PASS();
}

// mutation-checked 2026-10-19: extractor class rule off -> Ghost->tag=0, red
// mutation-checked 2026-10-19: class fields not walked -> Ghost->tag=0, red
TEST(lrp_ts_s16e_field_object_function) {
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S16_GHOST, "consumer.Ghost", "consumer.Ghost.tag",
                                "S16e/field_object_function", 0),
              1);
    PASS();
}

// mutation-checked 2026-10-19: extractor class rule off -> file_calls=3, red
// mutation-checked 2026-10-18: object members not extracted as Methods -> file_calls=1, red
TEST(lrp_ts_s16f_nothing_credited_to_file) {
    ASSERT_EQ(lrp_ts_s16_file_calls(LRP_S16_GHOST, "S16f/file_calls"), 0);
    PASS();
}

// mutation-checked 2026-10-19: extractor class rule off -> parallel createRow->Svc.ping=0, red
// mutation-checked 2026-10-18: outer-caller rule off -> parallel createRow->Svc.ping=0, red
// mutation-checked 2026-10-18: class fields not walked -> parallel onEvent->stopTimer=0, red
// mutation-checked 2026-10-18: field arrow not walked as a function -> parallel onEvent->stopTimer=0, red
TEST(lrp_ts_s16g_parallel_resolver) {
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S16_GHOST, "consumer.Ghost.createRow", "cli.Svc.ping",
                                "S16g/parallel_method_helper", 60),
              1);
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S16_GHOST, "consumer.Ghost.onEvent",
                                "consumer.Ghost.stopTimer", "S16g/parallel_arrow_field", 60),
              1);
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S16_GHOST, "consumer.Ghost", "consumer.Ghost.tag",
                                "S16g/parallel_field_object", 60),
              1);
    PASS();
}

/* S16h: a TS namespace is a class-kind scope too, so the class rule above renamed
 * every function declared in one to the namespace itself, and `Geo.scale -> Geo.clamp`
 * lost its edge (upstream's matrix_new_constructs and parallel namespace tests went
 * red). A function in a namespace keeps its own name; a helper in a method of a class
 * inside the namespace is still the method's. `Decoy` shares every short name. */
static const char LRP_S16H_NAMESPACE[] =
    "export class Decoy {\n"
    "    clamp(v: number): number { return v; }\n"
    "    tick(): number { return 0; }\n}\n"
    "export namespace Geo {\n"
    "    export function clamp(v: number): number { return v < 0 ? 0 : v; }\n"
    "    export function scale(v: number): number { return clamp(v) * 2; }\n"
    "    export class Ruler {\n"
    "        measure(v: number): number {\n"
    "            const step = (x: number) => this.tick() + x;\n"
    "            return step(v);\n        }\n"
    "        private tick(): number { return 1; }\n    }\n}\n";

// mutation-checked 2026-10-23: namespace not exempt from the class rule -> scale->clamp=0, red
// mutation-checked 2026-10-23: class body ignored, any namespace skips the rule -> measure->tick=0, red
TEST(lrp_ts_s16h_namespace_function) {
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S16H_NAMESPACE, "consumer.Geo.scale", "consumer.Geo.clamp",
                                "S16h/namespace_sibling", 0),
              1);
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S16H_NAMESPACE, "consumer.Geo.Ruler.measure",
                                "consumer.Geo.Ruler.tick", "S16h/namespace_class_helper", 0),
              1);
    ASSERT_EQ(lrp_ts_s14_edge_n(LRP_S16H_NAMESPACE, "consumer.Geo.scale", "consumer.Geo.clamp",
                                "S16h/parallel_namespace_sibling", 60),
              1);
    PASS();
}

/* ── S17: calls to the functions a class field's object literal holds ──────
 * Measured 2026-10-18 on a NestJS backend: 6 production calls of the shape
 * `this.cache.key.partnerMember(id)` had no edge at all. `CacheService` declares
 * `key = { partnerMember: (id) => ..., setting: (k) => ... }`; no node existed for
 * the members, and the resolver had no type for `.key`, least of all from another
 * file, where a TS class carries no field list. Each member is now a Method
 * `Class.key.member` with receiver `Class.key`, and `.key` types as that receiver.
 * The `Decoy` class shares every short name, so no guess can produce an edge
 * these probes count.
 *   S17a  in its own class, `this.key.member()` lands on the member
 *   S17b  from another file, `this.cache.key.member()` does too
 *   S17c  and so does a second member
 *   S17d  a member is the caller of what it calls (`this.hash()`), and the
 *         resolver says so: a name-based fallback draws the same edge once the
 *         two extractors' caller names disagree, so the strategy is asserted
 *   S17e  a shorthand method member (`stamp(n) { ... }`) is a member too
 *   S17f  no edge lands on the decoy's same-named methods
 *   S17g  the same shapes on the parallel resolver
 *   S17h  an anonymous 'function' member is the caller of what it calls
 *   S17i  a shorthand member's 'this' is the object, so 'this.member()' lands on
 *         the sibling member, never on a same-named method elsewhere
 *   S17j  an object-literal method inside a class method (a Proxy handler's
 *         'get') credits its calls to that method, never to the class's own 'get'
 *   S17k  a generic class's field object, reached through 'Box<string>' in the
 *         same file (an imported generic class name is not import-resolved yet)
 *   S17l  a JavaScript class field ('field_definition') works the same way */
static const char LRP_S17_CACHE[] =
    "export function norm(q: string): string { return q; }\n"
    "export class Decoy {\n"
    "    find(q: string): string { return q; }\n"
    "    size(x: number): number { return x; }\n"
    "    member(id: string): string { return id; }\n"
    "    search(q: string): string { return q; }\n"
    "    stamp(n: number): number { return n; }\n"
    "    hash(q: string): string { return q; }\n}\n"
    "export class Cache {\n"
    "    readonly key = {\n"
    "        member: (id: string): string => `m:${id}`,\n"
    "        search: (q: string): string => `s:${this.hash(q)}`,\n"
    "        stamp(n: number): string { return this.member(String(n)); },\n"
    "        find: function (q: string): string { return norm(q); },\n"
    "    };\n"
    "    hash(q: string): string { return q; }\n"
    "    local(): string { return this.key.member('1'); }\n"
    "    get(id: string): string { return id; }\n"
    "    wrap(): object {\n"
    "        return new Proxy({}, { get(t: object, p: string | symbol): string { return norm(String(p)); } });\n"
    "    }\n}\n"
    "export class Box<T> {\n"
    "    readonly ops = { size: (x: T): number => 1 };\n}\n"
    "export class BoxUser {\n"
    "    constructor(private readonly box: Box<string>) {}\n"
    "    run(): number { return this.box.ops.size('a'); }\n}\n";

static const char LRP_S17_LEGACY[] =
    "function norm2(x) { return x; }\n"
    "export class Legacy {\n"
    "    key = { ping: (x) => norm2(x) };\n"
    "    use() { return this.key.ping(1); }\n}\n";

static const char LRP_S17_CONSUMER[] =
    "import { Cache } from './cache';\n\n"
    "export class Partner {\n"
    "    constructor(private readonly cache: Cache) {}\n"
    "    get(id: string): string {\n"
    "        return this.cache.key.member(id) + this.cache.key.search(id) + this.cache.key.stamp(1) +\n"
    "            this.cache.key.find(id);\n"
    "    }\n}\n";

/* `filler` > 0 pads the project with that many unrelated modules. `lsp_only`
 * counts only an edge the resolver produced: a member's `this.hash()` is also
 * reachable by a name-based fallback once the caller names disagree, and that
 * fallback must not be able to pass the probe. */
static int lrp_ts_s17_edge_strategy_n(const char *source_suffix, const char *target_suffix,
                                      const char *label, int filler, bool lsp_only);

static int lrp_ts_s17_edge_n(const char *source_suffix, const char *target_suffix,
                             const char *label, int filler) {
    return lrp_ts_s17_edge_strategy_n(source_suffix, target_suffix, label, filler, false);
}

static int lrp_ts_s17_edge_strategy_n(const char *source_suffix, const char *target_suffix,
                                      const char *label, int filler, bool lsp_only) {
    enum { S17_MAX = 64 };
    LRP_File f[S17_MAX + 3];
    static char names[S17_MAX][32];
    static char bodies[S17_MAX][96];
    int n = 0;
    f[n++] = (LRP_File){"cache.ts", LRP_S17_CACHE};
    f[n++] = (LRP_File){"consumer.ts", LRP_S17_CONSUMER};
    f[n++] = (LRP_File){"legacy.js", LRP_S17_LEGACY};
    for (int i = 0; i < filler && i < S17_MAX; i++) {
        snprintf(names[i], sizeof(names[i]), "filler/f%02d.ts", i);
        snprintf(bodies[i], sizeof(bodies[i]), "export function filler%02d(): number { return %d; }\n",
                 i, i);
        f[n++] = (LRP_File){names[i], bodies[i]};
    }
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, n);
    int exact = -1;
    if (store && !lsp_only) {
        exact = lrp_exact_edge_by_qn_suffix(store, lp.project, "CALLS", source_suffix, target_suffix);
    } else if (store) {
        cbm_node_t *src = NULL;
        cbm_node_t *dst = NULL;
        int sn = 0;
        int dn = 0;
        if (cbm_store_find_nodes_by_qn_suffix(store, lp.project, source_suffix, &src, &sn) ==
                CBM_STORE_OK &&
            cbm_store_find_nodes_by_qn_suffix(store, lp.project, target_suffix, &dst, &dn) ==
                CBM_STORE_OK &&
            sn == 1 && dn == 1) {
            cbm_edge_t *edges = NULL;
            int en = 0;
            if (cbm_store_find_edges_by_source_type(store, src[0].id, "CALLS", &edges, &en) ==
                CBM_STORE_OK) {
                exact = 0;
                for (int i = 0; i < en; i++) {
                    if (edges[i].target_id == dst[0].id && edges[i].properties_json &&
                        strstr(edges[i].properties_json, "\"strategy\":\"lsp_")) {
                        exact++;
                    }
                }
            }
            cbm_store_free_edges(edges, en);
        }
        cbm_store_free_nodes(src, sn);
        cbm_store_free_nodes(dst, dn);
    }
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s %s(%s->%s)=%d\n", label, lsp_only ? "lsp" : "exact",
            source_suffix, target_suffix, exact);
    return exact;
}

// mutation-checked 2026-10-18: object members not extracted as Methods -> node absent (-1), red
// mutation-checked 2026-10-18: function-object field left untyped -> local->key.member=0, red
TEST(lrp_ts_s17a_same_class_member) {
    ASSERT_EQ(lrp_ts_s17_edge_n("cache.Cache.local", "cache.Cache.key.member",
                                "S17a/same_class_member", 0),
              1);
    PASS();
}

// mutation-checked 2026-10-18: object members not extracted as Methods -> node absent (-1), red
// mutation-checked 2026-10-19: receiver types not registered -> get->key.member=0, red
// mutation-checked 2026-10-19: registered-type member fallback off -> get->key.member=0, red
TEST(lrp_ts_s17b_cross_file_member) {
    ASSERT_EQ(lrp_ts_s17_edge_n("consumer.Partner.get", "cache.Cache.key.member",
                                "S17b/cross_file_member", 0),
              1);
    PASS();
}

// mutation-checked 2026-10-18: object members not extracted as Methods -> node absent (-1), red
// mutation-checked 2026-10-19: receiver types not registered -> get->key.search=0, red
// mutation-checked 2026-10-19: registered-type member fallback off -> get->key.search=0, red
TEST(lrp_ts_s17c_second_member) {
    ASSERT_EQ(lrp_ts_s17_edge_n("consumer.Partner.get", "cache.Cache.key.search",
                                "S17c/second_member", 0),
              1);
    PASS();
}

// mutation-checked 2026-10-18: object members not extracted as Methods -> node absent (-1), red
// mutation-checked 2026-10-18: member not given its own call scope -> lsp key.search->hash=0, red
// mutation-checked 2026-10-19: member body not walked by the resolver -> lsp key.search->hash=0, red
// mutation-checked 2026-10-19: class fields not walked -> lsp key.search->hash=0, red
TEST(lrp_ts_s17d_member_is_caller) {
    ASSERT_EQ(lrp_ts_s17_edge_strategy_n("cache.Cache.key.search", "cache.Cache.hash",
                                         "S17d/member_is_caller", 0, true),
              1);
    PASS();
}

// mutation-checked 2026-10-18: object members not extracted as Methods -> node absent (-1), red
// mutation-checked 2026-10-19: receiver types not registered -> get->key.stamp=0, red
// mutation-checked 2026-10-19: registered-type member fallback off -> get->key.stamp=0, red
TEST(lrp_ts_s17e_shorthand_member) {
    ASSERT_EQ(lrp_ts_s17_edge_n("consumer.Partner.get", "cache.Cache.key.stamp",
                                "S17e/shorthand_member", 0),
              1);
    PASS();
}

TEST(lrp_ts_s17f_no_decoy_edges) {
    ASSERT_EQ(lrp_ts_s17_edge_n("consumer.Partner.get", "cache.Decoy.member",
                                "S17f/decoy_member", 0),
              0);
    ASSERT_EQ(lrp_ts_s17_edge_n("consumer.Partner.get", "cache.Decoy.search",
                                "S17f/decoy_search", 0),
              0);
    ASSERT_EQ(lrp_ts_s17_edge_n("cache.Cache.key.search", "cache.Decoy.hash",
                                "S17f/decoy_hash", 0),
              0);
    PASS();
}

// mutation-checked 2026-10-18: object members not extracted as Methods -> parallel_cross_file node absent (-1), red
// mutation-checked 2026-10-18: member not given its own call scope -> parallel_member_caller=0, red
// mutation-checked 2026-10-19: member body not walked by the resolver -> parallel_member_caller=0, red
// mutation-checked 2026-10-19: receiver types not registered -> parallel_cross_file=0, red
// mutation-checked 2026-10-19: registered-type member fallback off -> parallel_cross_file=0, red
// mutation-checked 2026-10-19: class fields not walked -> parallel_member_caller=0, red
TEST(lrp_ts_s17g_parallel_resolver) {
    ASSERT_EQ(lrp_ts_s17_edge_n("consumer.Partner.get", "cache.Cache.key.member",
                                "S17g/parallel_cross_file", 60),
              1);
    ASSERT_EQ(lrp_ts_s17_edge_strategy_n("cache.Cache.key.search", "cache.Cache.hash",
                                         "S17g/parallel_member_caller", 60, true),
              1);
    PASS();
}

// mutation-checked 2026-10-19: member not given its own call scope -> lsp key.find->norm=0, red
// mutation-checked 2026-10-19: receiver types not registered -> get->key.find=0, red
// mutation-checked 2026-10-19: registered-type member fallback off -> get->key.find=0, red
TEST(lrp_ts_s17h_function_member) {
    ASSERT_EQ(lrp_ts_s17_edge_strategy_n("cache.Cache.key.find", "cache.norm",
                                         "S17h/function_member_caller", 0, true),
              1);
    ASSERT_EQ(lrp_ts_s17_edge_n("consumer.Partner.get", "cache.Cache.key.find",
                                "S17h/function_member_callee", 0),
              1);
    PASS();
}

// mutation-checked 2026-10-19: shorthand member's this typed as the class -> lsp key.stamp->key.member=0, red
// mutation-checked 2026-10-19: member not given its own call scope -> lsp key.stamp->key.member=0, red
TEST(lrp_ts_s17i_member_this_is_object) {
    ASSERT_EQ(lrp_ts_s17_edge_strategy_n("cache.Cache.key.stamp", "cache.Cache.key.member",
                                         "S17i/this_is_object", 0, true),
              1);
    ASSERT_EQ(lrp_ts_s17_edge_n("cache.Cache.key.stamp", "cache.Decoy.member", "S17i/no_decoy", 0),
              0);
    PASS();
}

// mutation-checked 2026-10-19: object-literal method scoped as a class method -> Cache.get->norm=1, red
// mutation-checked 2026-10-19: extractor class rule off -> Cache.get->norm=1, red
TEST(lrp_ts_s17j_object_method_in_method) {
    ASSERT_EQ(lrp_ts_s17_edge_n("cache.Cache.get", "cache.norm", "S17j/not_class_get", 0), 0);
    ASSERT_EQ(lrp_ts_s17_edge_n("cache.Cache.wrap", "cache.norm", "S17j/outer_method", 0), 1);
    PASS();
}

TEST(lrp_ts_s17k_generic_class_field) {
    ASSERT_EQ(lrp_ts_s17_edge_n("cache.BoxUser.run", "cache.Box.ops.size",
                                "S17k/generic_class_field", 0),
              1);
    PASS();
}

TEST(lrp_ts_s17l_javascript_field) {
    ASSERT_EQ(lrp_ts_s17_edge_n("legacy.Legacy.use", "legacy.Legacy.key.ping",
                                "S17l/javascript_field", 0),
              1);
    PASS();
}

/* ── S18: calls through a type's member reach the typed object literals ───
 * Measured 2026-10-19 on a NestJS backend: the last 3 production field calls
 * with no edge were `check.sampleSql(n)` / `def.sampleSql(3)` on a `DriftCheck`
 * (a type alias) and `scenario.setup(ctx)` on a `ScenarioDefinition` (an
 * interface), each value taken from an imported annotated array
 * (`DRIFT_CHECKS: DriftCheck[] = [{ sampleSql: ... }]`). The member had no node,
 * the array's type did not cross files, and nothing tied a literal's function to
 * the type it implements.
 *   S18a  a type alias's function member is a Method; a same-file call lands on it
 *   S18b  `for (const check of DRIFT_CHECKS) check.sampleSql()` from another file
 *   S18c  `DRIFT_CHECKS.find(...)` then `def.sampleSql()`
 *   S18d  an interface's function-typed property and its method signature, the
 *         array imported from a directory's index
 *   S18e  each call also reaches every typed literal's function: in the array,
 *         in `const x: T = {...}`, and in `{...} satisfies T`
 *   S18f  never an untyped literal's same-named function, nor another member's,
 *         nor (from production code) a test double typed by the same type
 *   S18g  the same on the parallel resolver
 *   S18h  an imported value whose type is declared in a third file is not typed
 *         (cross-file type texts are qualified with the declaring module), so
 *         it keeps today's edge onto the literal's function */
static const char LRP_S18_CHECKS[] =
    "export type DriftCheck = {\n"
    "    key: string;\n"
    "    sampleSql: (n: number) => string;\n"
    "    run(): number;\n"
    "};\n"
    "export const DRIFT_CHECKS: DriftCheck[] = [\n"
    "    { key: 'a', sampleSql: (n: number) => `a${n}`, run() { return 1; } },\n"
    "];\n"
    "export function local(c: DriftCheck): number { return c.run(); }\n";

static const char LRP_S18_SCENARIOS[] =
    "export interface ScenarioDefinition {\n"
    "    name: string;\n"
    "    setup: (ctx: string) => Promise<void>;\n"
    "    teardown(ctx: string): void;\n"
    "}\n"
    "export const SCENARIOS: ScenarioDefinition[] = [\n"
    "    { name: 'a', setup: async (ctx: string) => {}, teardown(ctx: string) {} },\n"
    "];\n";

static const char LRP_S18_SINGLE[] =
    "import { DriftCheck } from './checks';\n\n"
    "export const SINGLE: DriftCheck = { key: 's', sampleSql: (n: number) => `s${n}`, run() { return 3; } };\n";

static const char LRP_S18_EXTRA[] =
    "import { DriftCheck } from './checks';\n\n"
    "export const EXTRA = { key: 'x', sampleSql: (n: number) => `x${n}`, run() { return 2; } } satisfies DriftCheck;\n";

static const char LRP_S18_STUB[] =
    "import { DriftCheck } from './checks';\n\n"
    "export const STUB: DriftCheck = { key: 'z', sampleSql: (n: number) => 'z', run() { return 0; } };\n";

static const char LRP_S18_DECOY[] = "export const PLAIN = [{ sampleSql: (n: number) => 'p' }];\n";

static const char LRP_S18_CONSUMER[] =
    "import { DRIFT_CHECKS } from './checks';\n"
    "import { SCENARIOS } from './scenarios';\n"
    "import { SINGLE } from './single';\n\n"
    "export function solo(): number { return SINGLE.run(); }\n"
    "export function audit(): void {\n"
    "    for (const check of DRIFT_CHECKS) {\n"
    "        check.sampleSql(1);\n"
    "    }\n}\n"
    "export function job(key: string): string {\n"
    "    const def = DRIFT_CHECKS.find((c) => c.key === key);\n"
    "    if (!def) return '';\n"
    "    return def.sampleSql(3);\n}\n"
    "export async function dev(name: string): Promise<void> {\n"
    "    const scenario = SCENARIOS.find((s) => s.name === name);\n"
    "    if (!scenario) return;\n"
    "    await scenario.setup('c');\n}\n"
    "export function done(name: string): void {\n"
    "    for (const s of SCENARIOS) s.teardown(name);\n}\n";

/* Counts CALLS source->target; with `strategy`, only edges whose strategy starts
 * with it. -1 when either end is not exactly one node. */
static int lrp_ts_s18_edge_n(const char *source_suffix, const char *target_suffix,
                             const char *label, int filler, const char *strategy) {
    enum { S18_MAX = 64 };
    LRP_File f[S18_MAX + 7];
    static char names[S18_MAX][32];
    static char bodies[S18_MAX][96];
    int n = 0;
    f[n++] = (LRP_File){"checks.ts", LRP_S18_CHECKS};
    f[n++] = (LRP_File){"scenarios/index.ts", LRP_S18_SCENARIOS};
    f[n++] = (LRP_File){"single.ts", LRP_S18_SINGLE};
    f[n++] = (LRP_File){"extra.ts", LRP_S18_EXTRA};
    f[n++] = (LRP_File){"decoy.ts", LRP_S18_DECOY};
    f[n++] = (LRP_File){"stub.spec.ts", LRP_S18_STUB};
    f[n++] = (LRP_File){"consumer.ts", LRP_S18_CONSUMER};
    for (int i = 0; i < filler && i < S18_MAX; i++) {
        snprintf(names[i], sizeof(names[i]), "filler/f%02d.ts", i);
        snprintf(bodies[i], sizeof(bodies[i]), "export function filler%02d(): number { return %d; }\n",
                 i, i);
        f[n++] = (LRP_File){names[i], bodies[i]};
    }
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, n);
    int exact = -1;
    cbm_node_t *src = NULL;
    cbm_node_t *dst = NULL;
    int sn = 0;
    int dn = 0;
    if (store &&
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, source_suffix, &src, &sn) ==
            CBM_STORE_OK &&
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, target_suffix, &dst, &dn) ==
            CBM_STORE_OK &&
        sn == 1 && dn == 1) {
        char want[64];
        snprintf(want, sizeof(want), "\"strategy\":\"%s", strategy ? strategy : "");
        cbm_edge_t *edges = NULL;
        int en = 0;
        if (cbm_store_find_edges_by_source_type(store, src[0].id, "CALLS", &edges, &en) ==
            CBM_STORE_OK) {
            exact = 0;
            for (int i = 0; i < en; i++) {
                if (edges[i].target_id == dst[0].id &&
                    (!strategy ||
                     (edges[i].properties_json && strstr(edges[i].properties_json, want)))) {
                    exact++;
                }
            }
        }
        cbm_store_free_edges(edges, en);
    }
    cbm_store_free_nodes(src, sn);
    cbm_store_free_nodes(dst, dn);
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s %s(%s->%s)=%d\n", label, strategy ? strategy : "exact",
            source_suffix, target_suffix, exact);
    return exact;
}

// mutation-checked 2026-10-19: type/interface members not extracted -> local->DriftCheck.run node absent (-1), red
TEST(lrp_ts_s18a_alias_member_same_file) {
    ASSERT_EQ(lrp_ts_s18_edge_n("checks.local", "checks.DriftCheck.run", "S18a/alias_member", 0,
                                "lsp_"),
              1);
    PASS();
}

// mutation-checked 2026-10-19: type/interface members not extracted -> audit->DriftCheck.sampleSql node absent (-1), red
// mutation-checked 2026-10-19: function-typed properties not extracted -> audit->DriftCheck.sampleSql node absent (-1), red
// mutation-checked 2026-10-19: imported typed value not used for its type -> audit->DriftCheck.sampleSql=0, red
TEST(lrp_ts_s18b_for_of_imported_array) {
    ASSERT_EQ(lrp_ts_s18_edge_n("consumer.audit", "checks.DriftCheck.sampleSql",
                                "S18b/for_of_imported", 0, "lsp_ts_method"),
              1);
    PASS();
}

// mutation-checked 2026-10-19: type/interface members not extracted -> job->DriftCheck.sampleSql node absent (-1), red
// mutation-checked 2026-10-19: function-typed properties not extracted -> job->DriftCheck.sampleSql node absent (-1), red
// mutation-checked 2026-10-19: imported typed value not used for its type -> job->DriftCheck.sampleSql=0, red
TEST(lrp_ts_s18c_find_imported_array) {
    ASSERT_EQ(lrp_ts_s18_edge_n("consumer.job", "checks.DriftCheck.sampleSql",
                                "S18c/find_imported", 0, "lsp_ts_method"),
              1);
    PASS();
}

// mutation-checked 2026-10-19: type/interface members not extracted -> dev->ScenarioDefinition.setup node absent (-1), red
// mutation-checked 2026-10-19: function-typed properties not extracted -> dev->ScenarioDefinition.setup node absent (-1), red
// mutation-checked 2026-10-19: imported typed value not used for its type -> dev->ScenarioDefinition.setup=0, red
TEST(lrp_ts_s18d_interface_members) {
    ASSERT_EQ(lrp_ts_s18_edge_n("consumer.dev", "ScenarioDefinition.setup",
                                "S18d/interface_property", 0, "lsp_ts_method"),
              1);
    ASSERT_EQ(lrp_ts_s18_edge_n("consumer.done", "ScenarioDefinition.teardown",
                                "S18d/interface_method", 0, "lsp_ts_method"),
              1);
    PASS();
}

// mutation-checked 2026-10-19: object literal not linked to its contract type -> audit->checks.sampleSql=0, red
// mutation-checked 2026-10-19: array element type not unwrapped -> audit->checks.sampleSql=0, red
// mutation-checked 2026-10-19: satisfies contract not read -> audit->extra.sampleSql=0, red
// mutation-checked 2026-10-19: implementation dispatch pass off (sequential) -> audit->checks.sampleSql=0, red
// mutation-checked 2026-10-19: type/interface members not extracted -> audit->checks.sampleSql=0, red
// mutation-checked 2026-10-19: imported typed value not used for its type -> audit->checks.sampleSql=0, red
TEST(lrp_ts_s18e_dispatch_to_implementations) {
    ASSERT_EQ(lrp_ts_s18_edge_n("consumer.audit", "checks.DRIFT_CHECKS.a.sampleSql", "S18e/array_literal", 0,
                                "lsp_ts_impl_dispatch"),
              1);
    ASSERT_EQ(lrp_ts_s18_edge_n("consumer.audit", "single.SINGLE.sampleSql", "S18e/typed_variable", 0,
                                "lsp_ts_impl_dispatch"),
              1);
    ASSERT_EQ(lrp_ts_s18_edge_n("consumer.audit", "extra.EXTRA.sampleSql", "S18e/satisfies", 0,
                                "lsp_ts_impl_dispatch"),
              1);
    ASSERT_EQ(lrp_ts_s18_edge_n("consumer.dev", "SCENARIOS.a.setup", "S18e/interface_impl", 0,
                                "lsp_ts_impl_dispatch"),
              1);
    /* a shorthand method in the literal (`teardown(ctx) {}`) implements too */
    ASSERT_EQ(lrp_ts_s18_edge_n("consumer.done", "SCENARIOS.a.teardown", "S18e/method_literal", 0,
                                "lsp_ts_impl_dispatch"),
              1);
    PASS();
}

// mutation-checked 2026-10-19: member-name match dropped from dispatch -> audit->checks.run=1, red
// mutation-checked 2026-10-19: test-double exclusion off -> audit->stub.spec.sampleSql=1, red
TEST(lrp_ts_s18f_no_untyped_dispatch) {
    ASSERT_EQ(lrp_ts_s18_edge_n("consumer.audit", "decoy.PLAIN._0.sampleSql", "S18f/untyped_literal", 0,
                                NULL),
              0);
    ASSERT_EQ(lrp_ts_s18_edge_n("consumer.audit", "DRIFT_CHECKS.a.run", "S18f/other_member", 0, NULL), 0);
    /* a test double is reached only from test code */
    ASSERT_EQ(lrp_ts_s18_edge_n("consumer.audit", "STUB.sampleSql", "S18f/test_double", 0, NULL),
              0);
    PASS();
}

// mutation-checked 2026-10-20: held-literal lookup skipped (`held` treated as absent) -> S18h
//   typed_elsewhere lsp_ts_namespace=0, plus S19g/S19j; holder taken as the bare import module
//   -> S18h, S19g, S19j red; messages name the literal's function solo -> single.SINGLE.run
TEST(lrp_ts_s18h_value_typed_elsewhere) {
    ASSERT_EQ(lrp_ts_s18_edge_n("consumer.solo", "single.SINGLE.run", "S18h/typed_elsewhere", 0,
                                "lsp_ts_namespace"),
              1);
    PASS();
}

// mutation-checked 2026-10-19: implementation dispatch pass off (parallel) -> parallel_dispatch=0, red
// mutation-checked 2026-10-19: object literal not linked to its contract type -> parallel_dispatch=0, red
// mutation-checked 2026-10-19: type/interface members not extracted -> parallel_member node absent (-1), red
// mutation-checked 2026-10-19: imported typed value not used for its type -> parallel_member=0, red
TEST(lrp_ts_s18g_parallel_resolver) {
    ASSERT_EQ(lrp_ts_s18_edge_n("consumer.audit", "checks.DriftCheck.sampleSql",
                                "S18g/parallel_member", 60, "lsp_ts_method"),
              1);
    ASSERT_EQ(lrp_ts_s18_edge_n("consumer.audit", "checks.DRIFT_CHECKS.a.sampleSql", "S18g/parallel_dispatch",
                                60, "lsp_ts_impl_dispatch"),
              1);
    ASSERT_EQ(lrp_ts_s18_edge_n("consumer.audit", "decoy.PLAIN._0.sampleSql", "S18g/parallel_untyped", 60,
                                NULL),
              0);
    PASS();
}

/* ── S19: no wrong links through a typed literal (S18 review) ───────────────
 *   S19a  a literal typed by a PACKAGE type (`Provider` from @nestjs/common) does
 *         not implement a same-named project interface, so that interface's callers
 *         never reach it; a literal typed by the project interface still does
 *   S19b  a typed literal's function is `module.VAR.key`: it never merges with a
 *         standalone function or an untyped literal's function of the same name in
 *         its file, so dispatch reaches only the literal, and a plain call to the
 *         standalone function still lands on it
 *   S19c  `import * as logger` beside the module's annotated `export const logger`
 *         is the module: `logger.flush()` reaches the module's own `flush`
 *   S19d  S19a on the parallel resolver
 *   S19e  an interface's member stub never takes a member call by name alone: an
 *         untyped `x.handle()` reaches neither the stub nor the one class method
 *         of that name (the JS/TS weak-member guard drops both guesses)
 *   S19f  a class field's object of functions is a Field node, and each function
 *         hangs off it by DEFINES_METHOD (`CacheService.cache` ->
 *         `CacheService.cache.get`), never off the class itself
 *   S19g  a typed literal imported under another name (`import { HELD2 as S }`)
 *         still reaches its function `single2.HELD2.run`, not the module's `run`
 *   (S19h is unassigned: a typed literal imported as a module's DEFAULT export
 *         needs the exporting file's default-export name, which no import fact
 *         carries yet, so it is not covered here.)
 *   S19i  a variable named like the type it holds (`const Reporter: Reporter`,
 *         beside `interface Reporter`) keeps its function apart from the
 *         interface's member: the stub stays `comp.Reporter.emit` and the
 *         literal's function is fenced `comp.Reporter.emit#impl`
 *   S19j  a module named like the typed literal it exports (`cfg.ts` exporting
 *         `cfg`, typed by an interface in a third file): `cfg.load()` still
 *         reaches `cfg.cfg.load`, type-proven */
static const char LRP_S19_PROVIDER[] =
    "export interface Provider {\n"
    "    useFactory(): number;\n"
    "}\n"
    "export function boot(p: Provider): number { return p.useFactory(); }\n";

static const char LRP_S19_WIRING[] =
    "import { Provider } from '@nestjs/common';\n\n"
    "export const providers: Provider[] = [{ useFactory: () => 1 }];\n";

static const char LRP_S19_LOCAL[] =
    "import { Provider } from './provider';\n\n"
    "export const mine: Provider[] = [{ useFactory: () => 2 }];\n";

/* `Job` is declared beside the literal on purpose: S19b tests the naming only. An
 * imported value typed by a type imported from a THIRD file is a separate gap
 * (the type text is read against the wrong module) and is not tested here.
 * `TASKS`, not `JOBS`: the probe's QN-suffix lookup is a case-insensitive LIKE,
 * so `jobs.JOBS.run` would also answer the `jobs.run` lookup. */
static const char LRP_S19_JOBS[] =
    "export type Job = { run: () => number };\n"
    "export function run(): number { return 0; }\n"
    "export const TASKS: Job[] = [{ run: () => 1 }];\n"
    "export const LOOSE = [{ run: () => 2 }];\n";

static const char LRP_S19_RUNNER[] =
    "import { TASKS, run } from './jobs';\n\n"
    "export function go(): void {\n"
    "    for (const j of TASKS) j.run();\n}\n"
    "export function plain(): number { return run(); }\n";

static const char LRP_S19_LOG[] =
    "export interface Logger {\n"
    "    info(m: string): void;\n"
    "}\n"
    "export const logger: Logger = { info: (m: string) => {} };\n"
    "export function flush(): number { return 1; }\n";

static const char LRP_S19_HANDLER[] =
    "export interface Handler {\n"
    "    handle(): void;\n"
    "}\n"
    "export class Only {\n"
    "    handle(): void {}\n"
    "}\n";

static const char LRP_S19_POKER[] = "export function poke(x: any): void {\n    x.handle();\n}\n";

static const char LRP_S19_CACHE[] =
    "export class CacheService {\n"
    "    cache = { get: (k: string) => k, put(k: string) { return k; } };\n"
    "}\n";

static const char LRP_S19_APP[] =
    "import * as logger from './log';\n\n"
    "export function shutdown(): number { return logger.flush(); }\n";

static const char LRP_S19_SINGLE2[] =
    "export type Job2 = { run: () => number };\n"
    "export function run(): number { return 0; }\n"
    "export const HELD2: Job2 = { run: () => 1 };\n";

static const char LRP_S19_ALIAS[] =
    "import { HELD2 as S } from './single2';\n\n"
    "export function viaAlias(): number { return S.run(); }\n";

static const char LRP_S19_COMP[] =
    "export interface Reporter {\n"
    "    emit(m: string): number;\n"
    "    users: { list(): number };\n"
    "}\n"
    "function countUsers(): number { return 2; }\n"
    "export const Reporter: Reporter = {\n"
    "    emit: (m: string) => 1,\n"
    "    users: { list: () => countUsers() },\n"
    "};\n";

static const char LRP_S19_CFGTYPES[] =
    "export interface AppCfg {\n"
    "    load(): number;\n"
    "}\n";

static const char LRP_S19_CFG[] =
    "import { AppCfg } from './cfgtypes';\n\n"
    "export const cfg: AppCfg = { load: () => 1 };\n";

static const char LRP_S19_USECFG[] =
    "import { cfg } from './cfg';\n\n"
    "export function viaCfg(): number { return cfg.load(); }\n";

/* As lrp_ts_s18_edge_n, over the S19 files, counting edges of `type`. */
static int lrp_ts_s19_edges(const char *type, const char *source_suffix,
                            const char *target_suffix, const char *label, int filler,
                            const char *strategy) {
    enum { S19_MAX = 64 };
    LRP_File f[S19_MAX + 16];
    static char names[S19_MAX][32];
    static char bodies[S19_MAX][96];
    int n = 0;
    f[n++] = (LRP_File){"provider.ts", LRP_S19_PROVIDER};
    f[n++] = (LRP_File){"wiring.ts", LRP_S19_WIRING};
    f[n++] = (LRP_File){"local.ts", LRP_S19_LOCAL};
    f[n++] = (LRP_File){"jobs.ts", LRP_S19_JOBS};
    f[n++] = (LRP_File){"runner.ts", LRP_S19_RUNNER};
    f[n++] = (LRP_File){"log.ts", LRP_S19_LOG};
    f[n++] = (LRP_File){"app.ts", LRP_S19_APP};
    f[n++] = (LRP_File){"handler.ts", LRP_S19_HANDLER};
    f[n++] = (LRP_File){"poker.ts", LRP_S19_POKER};
    f[n++] = (LRP_File){"cache.ts", LRP_S19_CACHE};
    f[n++] = (LRP_File){"single2.ts", LRP_S19_SINGLE2};
    f[n++] = (LRP_File){"alias.ts", LRP_S19_ALIAS};
    f[n++] = (LRP_File){"comp.ts", LRP_S19_COMP};
    f[n++] = (LRP_File){"cfgtypes.ts", LRP_S19_CFGTYPES};
    f[n++] = (LRP_File){"cfg.ts", LRP_S19_CFG};
    f[n++] = (LRP_File){"usecfg.ts", LRP_S19_USECFG};
    for (int i = 0; i < filler && i < S19_MAX; i++) {
        snprintf(names[i], sizeof(names[i]), "filler/f%02d.ts", i);
        snprintf(bodies[i], sizeof(bodies[i]), "export function filler%02d(): number { return %d; }\n",
                 i, i);
        f[n++] = (LRP_File){names[i], bodies[i]};
    }
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, n);
    int exact = -1;
    cbm_node_t *src = NULL;
    cbm_node_t *dst = NULL;
    int sn = 0;
    int dn = 0;
    if (store &&
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, source_suffix, &src, &sn) ==
            CBM_STORE_OK &&
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, target_suffix, &dst, &dn) ==
            CBM_STORE_OK &&
        sn == 1 && dn == 1) {
        char want[64];
        snprintf(want, sizeof(want), "\"strategy\":\"%s", strategy ? strategy : "");
        cbm_edge_t *edges = NULL;
        int en = 0;
        if (cbm_store_find_edges_by_source_type(store, src[0].id, type, &edges, &en) ==
            CBM_STORE_OK) {
            exact = 0;
            for (int i = 0; i < en; i++) {
                if (edges[i].target_id == dst[0].id &&
                    (!strategy ||
                     (edges[i].properties_json && strstr(edges[i].properties_json, want)))) {
                    exact++;
                }
            }
        }
        cbm_store_free_edges(edges, en);
    }
    cbm_store_free_nodes(src, sn);
    cbm_store_free_nodes(dst, dn);
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s %s %s(%s->%s)=%d\n", label, type,
            strategy ? strategy : "exact", source_suffix, target_suffix, exact);
    return exact;
}

static int lrp_ts_s19_edge_n(const char *source_suffix, const char *target_suffix,
                             const char *label, int filler, const char *strategy) {
    return lrp_ts_s19_edges("CALLS", source_suffix, target_suffix, label, filler, strategy);
}

/* How many nodes of a one-file project (`comp.ts`) have a QN ending in `suffix`. */
static int lrp_ts_s19_nodes(const char *suffix, const char *label) {
    LRP_File f[] = {{"comp.ts", LRP_S19_COMP}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 1);
    int count = -1;
    cbm_node_t *nodes = NULL;
    if (!store ||
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, suffix, &nodes, &count) !=
            CBM_STORE_OK) {
        count = -1;
    }
    for (int i = 0; i < count; i++) {
        fprintf(stderr, "  [LRP] ts/%-28s node %s (%s)\n", label, nodes[i].qualified_name,
                nodes[i].label);
    }
    cbm_store_free_nodes(nodes, count > 0 ? count : 0);
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s nodes(%s)=%d\n", label, suffix, count);
    return count;
}

// mutation-checked 2026-10-20: package-type base gate returns false -> S19a/package_type and
//   S19d/parallel_package_type 1 (link to the package type kept); materialized-import check
//   skipped -> S19a/project_type and S18e/typed_variable 0 (dispatch lost); messages name the edge
TEST(lrp_ts_s19a_package_typed_literal) {
    ASSERT_EQ(lrp_ts_s19_edge_n("provider.boot", "wiring.providers._0.useFactory",
                                "S19a/package_type", 0, NULL),
              0);
    ASSERT_EQ(lrp_ts_s19_edge_n("provider.boot", "local.mine._0.useFactory", "S19a/project_type", 0,
                                "lsp_ts_impl_dispatch"),
              1);
    PASS();
}

// mutation-checked 2026-10-20: typed-literal functions named module.key again in all three
//   producers -> 11 red: S19b/typed_literal -1 (no module.VAR.key node), S14g, S18e-h, S19a/d/g/i/j
TEST(lrp_ts_s19b_literal_never_merges) {
    ASSERT_EQ(lrp_ts_s19_edge_n("runner.go", "jobs.TASKS._0.run", "S19b/typed_literal", 0,
                                "lsp_ts_impl_dispatch"),
              1);
    ASSERT_EQ(lrp_ts_s19_edge_n("runner.go", "jobs.run", "S19b/standalone_decoy", 0, NULL), 0);
    ASSERT_EQ(lrp_ts_s19_edge_n("runner.plain", "jobs.run", "S19b/standalone_call", 0, "lsp_"),
              1);
    PASS();
}

// mutation-checked 2026-10-20: namespace-import check skipped in the value-type lookup -> only
//   S19c/namespace_alias red (0); message names logger.flush -> the module's own flush
TEST(lrp_ts_s19c_namespace_alias) {
    ASSERT_EQ(lrp_ts_s19_edge_n("app.shutdown", "log.flush", "S19c/namespace_alias", 0,
                                "lsp_ts_namespace"),
              1);
    PASS();
}

TEST(lrp_ts_s19e_interface_stub_no_name_guess) {
    ASSERT_EQ(lrp_ts_s19_edge_n("poker.poke", "handler.Only.handle", "S19e/class_method", 0, NULL),
              0);
    ASSERT_EQ(lrp_ts_s19_edge_n("poker.poke", "handler.Handler.handle", "S19e/interface_stub", 0,
                                NULL),
              0);
    PASS();
}

// mutation-checked 2026-10-20: Field node not pushed -> only S19f/field_owns_arrow red (-1: no
//   CacheService.cache node to own the method)
TEST(lrp_ts_s19f_field_object_owner) {
    ASSERT_EQ(lrp_ts_s19_edges("DEFINES_METHOD", "CacheService.cache", "CacheService.cache.get",
                               "S19f/field_owns_arrow", 0, NULL),
              1);
    ASSERT_EQ(lrp_ts_s19_edges("DEFINES_METHOD", "CacheService.cache", "CacheService.cache.put",
                               "S19f/field_owns_method", 0, NULL),
              1);
    ASSERT_EQ(lrp_ts_s19_edges("DEFINES_METHOD", "cache.CacheService", "CacheService.cache.get",
                               "S19f/class_not_owner", 0, NULL),
              0);
    PASS();
}

// mutation-checked 2026-10-20: holder built from the local alias instead of the exported name ->
//   only S19g/aliased_literal red (0); message names alias.viaAlias -> single2.HELD2.run
TEST(lrp_ts_s19g_aliased_literal_import) {
    ASSERT_EQ(lrp_ts_s19_edge_n("alias.viaAlias", "single2.HELD2.run", "S19g/aliased_literal", 0,
                                "lsp_"),
              1);
    ASSERT_EQ(lrp_ts_s19_edge_n("alias.viaAlias", "single2.run", "S19g/standalone_decoy", 0, NULL),
              0);
    PASS();
}

// mutation-checked 2026-10-20: companion fence returns "" -> only S19i/fenced_literal red (0);
//   the stub count stays 1 (the two merge), so only the fence assertion names the behaviour
TEST(lrp_ts_s19i_companion_literal) {
    ASSERT_EQ(lrp_ts_s19_nodes("comp.Reporter.emit", "S19i/interface_stub"), 1);
    ASSERT_EQ(lrp_ts_s19_nodes("comp.Reporter.emit#impl", "S19i/fenced_literal"), 1);
    PASS();
}

/* S19k: a NESTED key of the same companion object (`users: { list }`) is fenced
 * too, so it stays apart from the inline interface member `Reporter.users.list`
 * the extractor mints; and its own call keeps its source, which needs all three
 * namers (defs, call scope, TS resolver) to append the same fence. */
// mutation-checked 2026-10-31: fence for direct keys only (nested gets "") -> S19k/nested_fenced 0
//   (the literal and the interface member fuse into one node); S19k/nested_call 0 (no #impl source)
TEST(lrp_ts_s19k_companion_nested_key) {
    ASSERT_EQ(lrp_ts_s19_nodes("comp.Reporter.users.list", "S19k/nested_member"), 1);
    ASSERT_EQ(lrp_ts_s19_nodes("comp.Reporter.users.list#impl", "S19k/nested_fenced"), 1);
    ASSERT_EQ(lrp_ts_s19_edge_n("comp.Reporter.users.list#impl", "comp.countUsers",
                                "S19k/nested_call", 0, NULL),
              1);
    ASSERT_EQ(lrp_ts_s19_edge_n("comp.Reporter.users.list#impl", "comp.countUsers",
                                "S19k/nested_call_parallel", 60, NULL),
              1);
    PASS();
}

// mutation-checked 2026-10-20: holder taken as the bare import module (no registry check) ->
//   S19j/same_name_module 0, plus S18h and S19g; message names usecfg.viaCfg -> cfg.cfg.load
TEST(lrp_ts_s19j_module_named_like_literal) {
    ASSERT_EQ(lrp_ts_s19_edge_n("usecfg.viaCfg", "cfg.cfg.load", "S19j/same_name_module", 0, "lsp_"),
              1);
    PASS();
}

// mutation-checked 2026-10-20: package-type base gate returns false -> S19d/parallel_package_type
//   1 (and S19a); message names provider.boot -> wiring.providers.useFactory
TEST(lrp_ts_s19d_parallel_resolver) {
    ASSERT_EQ(lrp_ts_s19_edge_n("provider.boot", "wiring.providers._0.useFactory",
                                "S19d/parallel_package_type", 60, NULL),
              0);
    ASSERT_EQ(lrp_ts_s19_edge_n("provider.boot", "local.mine._0.useFactory",
                                "S19d/parallel_project_type", 60, "lsp_ts_impl_dispatch"),
              1);
    PASS();
}

/* ══════════════════════════════════════════════════════════════════════
 * S20: one naming rule for the functions a typed list holds. Each element's
 * functions are `module.VAR.<entry>.key`, the entry being the element's own
 * `key` / `name` / ... string (sanitized), else its position `_<i>`, so a
 * registry of nine checks is nine nodes, not one that pools their calls.
 *   S20a  entries named by key or name, sanitized ('second one' -> second-one),
 *         never merged with each other or with a plain `VAR.key`
 *   S20b  unnamed entries by position, `_0`, `_1`
 *   S20c  two entries sharing a name both go positional; a unique one keeps its own
 *   S20d  a call inside an element's function (arrow, shorthand method, under
 *         `satisfies`) is credited to that element, type-proven
 *   S20e  `for..of` and `.find()` + guard reach every element by dispatch, never
 *         the other member
 *   S20f  a function nested below an element is named under it, its calls are its
 *         own, and it takes no dispatch (it does not implement the element's type)
 *   S20g  an element named like a service (`dotenv`) keeps its CALLS edge
 *   S20h  JavaScript keeps `module.key` on both sides (the rule is TS-only)
 *   S20i  a bare call to a local arrow never lands on an element by name, so the
 *         typed call beside it reaches that element by dispatch
 *   S20j  a 2,000-element list: every element named, its element table built a
 *         bounded number of times (not once per function) */
static const char LRP_S20_LISTS[] =
    "export type Check = { key?: string; name?: string; label?: string;"
    " sampleSql: (n: number) => string;"
    " count(): number };\n"
    "export function helperA(n: number): string { return 'A'; }\n"
    "export function helperB(n: number): string { return 'B'; }\n"
    "export function helperC(): number { return 3; }\n"
    "export function helperD(n: number): string { return 'D'; }\n"
    "export function helperE(n: number): string { return 'E'; }\n"
    "export function helperF(n: number): string { return 'F'; }\n"
    "export function helperG(n: number): string { return 'G'; }\n"
    "export function helperQ(): number { return 9; }\n"
    "export const CHECKS: Check[] = [\n"
    "    // a comment is not an element\n"
    "    { key: 'first-one', sampleSql: (n: number) => helperA(n), count() { return helperC(); } },\n"
    "    { key: 'second one', sampleSql: (n: number) => helperB(n), count() { return 2; } },\n"
    "];\n"
    "export const ANON: Check[] = [\n"
    "    { sampleSql: (n: number) => 'a', count() { return 1; } },\n"
    "    { sampleSql: (n: number) => 'b', count() { return 2; } },\n"
    "];\n"
    "export const DUPS: Check[] = [\n"
    "    { key: 'same', sampleSql: (n: number) => 'a', count() { return 1; } },\n"
    "    { key: 'same', sampleSql: (n: number) => 'b', count() { return 2; } },\n"
    "    { key: 'other', sampleSql: (n: number) => 'c', count() { return 3; } },\n"
    "];\n"
    "export const NESTED: Check[] = [\n"
    "    { key: 'deep', sampleSql: (n: number) => 'n', count() { return 1; },\n"
    "      meta: { sampleSql: (n: number) => helperD(n) } },\n"
    "];\n"
    "export const SAT = [\n"
    "    { name: 'sat-one', sampleSql: (n: number) => helperE(n), count() { return 1; } },\n"
    "] satisfies Check[];\n"
    "export const SVC: Check[] = [{ key: 'dotenv', sampleSql: (n: number) => 'd',"
    " count() { return 1; } }];\n"
    "export const LABELS: Check[] = [\n"
    "    { label: 'by label', sampleSql: (n: number) => helperF(n), count() { return 1; } },\n"
    "];\n"
    "export const FROZEN = [\n"
    "    { key: 'frozen-one', sampleSql: (n: number) => helperG(n), count() { return 1; } },\n"
    "] as const satisfies readonly Check[];\n"
    "export type Handler = { 'on-click': () => number };\n"
    "export const QK: Handler[] = [{ 'on-click': () => helperQ() }];\n";

static const char LRP_S20_CONSUMER[] = "import { CHECKS, NESTED, SVC } from './lists';\n\n"
                                       "export function loopAll(): void {\n"
                                       "    for (const c of CHECKS) c.sampleSql(1);\n}\n"
                                       "export function findOne(k: string): string {\n"
                                       "    const def = CHECKS.find((c) => c.key === k);\n"
                                       "    if (!def) return '';\n"
                                       "    return def.sampleSql(2);\n}\n"
                                       "export function viaNested(): void {\n"
                                       "    for (const c of NESTED) c.sampleSql(1);\n}\n"
                                       "export function viaSvc(): void {\n"
                                       "    for (const c of SVC) c.sampleSql(1);\n}\n";

static const char LRP_S20_STORES[] =
    "export type Store = { key: string; persist: (x: number) => number };\n"
    "export const STORES: Store[] = [\n"
    "    { key: 'alpha', persist: (x: number) => x + 1 },\n"
    "    { key: 'beta', persist: (x: number) => x + 2 },\n"
    "];\n";

static const char LRP_S20_LOCAL[] = "import { STORES } from './stores';\n\n"
                                    "export function save(): number {\n"
                                    "    const persist = (x: number) => x;\n"
                                    "    return persist(1);\n}\n"
                                    "export function both(): number {\n"
                                    "    const persist = (x: number) => x;\n"
                                    "    for (const s of STORES) s.persist(0);\n"
                                    "    return persist(2);\n}\n";

/* An API server's shape: a method's own `const write` arrow, called bare,
 * beside a typed list holding `write` in the same file. A nested arrow inside a
 * class method gets no node of its own, so the bare call reaches the name guess,
 * which the held-function guard must stop. (local.ts above is the plain-function shape,
 * where the arrow's own node absorbs the call before any guess.) The list is
 * not exported, as in the API server: the resolver's first pass binds only bare
 * module-level declarations, so an `export const` list is never typed in its
 * own file and its loop draws no dispatch at all (pre-existing, not this case). */
static const char LRP_S20_FIELDSVC[] =
    "export type Field = { key: string; write: (x: number) => number };\n"
    "const FIELDS: Field[] = [\n"
    "    { key: 'one', write: (x: number) => x + 1 },\n"
    "    { key: 'two', write: (x: number) => x + 2 },\n"
    "];\n"
    "export class FieldService {\n"
    "    save(): number {\n"
    "        const write = (x: number) => x;\n"
    "        return write(1);\n"
    "    }\n"
    "    both(): number {\n"
    "        const write = (x: number) => x;\n"
    "        for (const f of FIELDS) f.write(0);\n"
    "        return write(2);\n"
    "    }\n"
    "}\n";

static const char LRP_S20_JS[] = "export function helperJ() { return 1; }\n"
                                 "export function helperK() { return 2; }\n"
                                 "export const JSL = [{ key: 'j', run: () => helperJ() }];\n"
                                 "export const JSO = ({ load() { return helperK(); } });\n";

static int lrp_s20_files(LRP_File *f, int filler, char (*names)[32], char (*bodies)[96]) {
    int n = 0;
    f[n++] = (LRP_File){"lists.ts", LRP_S20_LISTS};
    f[n++] = (LRP_File){"consumer.ts", LRP_S20_CONSUMER};
    f[n++] = (LRP_File){"stores.ts", LRP_S20_STORES};
    f[n++] = (LRP_File){"local.ts", LRP_S20_LOCAL};
    f[n++] = (LRP_File){"jsl.js", LRP_S20_JS};
    f[n++] = (LRP_File){"fieldsvc.ts", LRP_S20_FIELDSVC};
    for (int i = 0; i < filler; i++) {
        snprintf(names[i], sizeof(names[i]), "filler/f%02d.ts", i);
        snprintf(bodies[i], sizeof(bodies[i]), "export function filler%02d(): number { return %d; }\n",
                 i, i);
        f[n++] = (LRP_File){names[i], bodies[i]};
    }
    return n;
}

/* CALLS source->target over the S20 project; with `strategy`, only edges whose
 * strategy starts with it. -1 when either end is not exactly one node. */
static int lrp_ts_s20_edge_n(const char *source_suffix, const char *target_suffix,
                             const char *label, int filler, const char *strategy) {
    enum { S20_MAX = 64 };
    LRP_File f[S20_MAX + 8];
    static char names[S20_MAX][32];
    static char bodies[S20_MAX][96];
    int n = lrp_s20_files(f, filler < S20_MAX ? filler : S20_MAX, names, bodies);
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, n);
    int exact = -1;
    cbm_node_t *src = NULL;
    cbm_node_t *dst = NULL;
    int sn = 0;
    int dn = 0;
    if (store &&
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, source_suffix, &src, &sn) ==
            CBM_STORE_OK &&
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, target_suffix, &dst, &dn) ==
            CBM_STORE_OK &&
        sn == 1 && dn == 1) {
        char want[64];
        snprintf(want, sizeof(want), "\"strategy\":\"%s", strategy ? strategy : "");
        cbm_edge_t *edges = NULL;
        int en = 0;
        if (cbm_store_find_edges_by_source_type(store, src[0].id, "CALLS", &edges, &en) ==
            CBM_STORE_OK) {
            exact = 0;
            for (int i = 0; i < en; i++) {
                if (edges[i].target_id == dst[0].id &&
                    (!strategy ||
                     (edges[i].properties_json && strstr(edges[i].properties_json, want)))) {
                    exact++;
                }
            }
        }
        cbm_store_free_edges(edges, en);
    }
    cbm_store_free_nodes(src, sn);
    cbm_store_free_nodes(dst, dn);
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s CALLS %s(%s->%s)=%d\n", label,
            strategy ? strategy : "exact", source_suffix, target_suffix, exact);
    return exact;
}

/* How many nodes of the S20 project have a QN ending in `suffix`. */
static int lrp_ts_s20_nodes(const char *suffix, const char *label) {
    LRP_File f[8];
    int n = lrp_s20_files(f, 0, NULL, NULL);
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, n);
    int count = -1;
    cbm_node_t *nodes = NULL;
    if (!store ||
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, suffix, &nodes, &count) !=
            CBM_STORE_OK) {
        count = -1;
    }
    for (int i = 0; i < count; i++) {
        fprintf(stderr, "  [LRP] ts/%-28s node %s (%s)\n", label, nodes[i].qualified_name,
                nodes[i].label);
    }
    cbm_store_free_nodes(nodes, count > 0 ? count : 0);
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s nodes(%s)=%d\n", label, suffix, count);
    return count;
}

// mutation-checked 2026-10-20: dropped the element's own name segment -> S20a/key red; forced
//   every element positional -> S20a/key red; messages name the missing entry node
TEST(lrp_ts_s20a_named_entries) {
    ASSERT_EQ(lrp_ts_s20_nodes("lists.CHECKS.first-one.sampleSql", "S20a/key"), 1);
    ASSERT_EQ(lrp_ts_s20_nodes("lists.CHECKS.second-one.sampleSql", "S20a/sanitized_key"), 1);
    ASSERT_EQ(lrp_ts_s20_nodes("lists.SAT.sat-one.sampleSql", "S20a/name_under_satisfies"), 1);
    ASSERT_EQ(lrp_ts_s20_nodes("lists.CHECKS.sampleSql", "S20a/no_merged_node"), 0);
    PASS();
}

// mutation-checked 2026-10-20: dropped the element's own name segment -> S20b/first red, message
//   names the positional entry node
TEST(lrp_ts_s20b_positional_entries) {
    ASSERT_EQ(lrp_ts_s20_nodes("lists.ANON._0.sampleSql", "S20b/first"), 1);
    ASSERT_EQ(lrp_ts_s20_nodes("lists.ANON._1.sampleSql", "S20b/second"), 1);
    PASS();
}

// mutation-checked 2026-10-20: dropped the element's own name segment -> S20c/dup_first red;
//   forced every element positional -> S20c/unique_keeps_name red; messages name the entry node
TEST(lrp_ts_s20c_duplicate_names) {
    ASSERT_EQ(lrp_ts_s20_nodes("lists.DUPS._0.sampleSql", "S20c/dup_first"), 1);
    ASSERT_EQ(lrp_ts_s20_nodes("lists.DUPS._1.sampleSql", "S20c/dup_second"), 1);
    ASSERT_EQ(lrp_ts_s20_nodes("lists.DUPS.other.sampleSql", "S20c/unique_keeps_name"), 1);
    ASSERT_EQ(lrp_ts_s20_nodes("lists.DUPS.same.sampleSql", "S20c/shared_name_unused"), 0);
    PASS();
}

// mutation-checked 2026-10-20: resolver sent a top-level list to module-level code -> S20d/arrow
//   red; the name-segment and positional mutants also -> S20d/arrow red; messages name the caller
TEST(lrp_ts_s20d_calls_credited_to_element) {
    ASSERT_EQ(lrp_ts_s20_edge_n("lists.CHECKS.first-one.sampleSql", "lists.helperA",
                                "S20d/arrow", 0, "lsp_"),
              1);
    ASSERT_EQ(lrp_ts_s20_edge_n("lists.CHECKS.first-one.count", "lists.helperC",
                                "S20d/shorthand_method", 0, "lsp_"),
              1);
    ASSERT_EQ(lrp_ts_s20_edge_n("lists.SAT.sat-one.sampleSql", "lists.helperE", "S20d/satisfies",
                                0, "lsp_"),
              1);
    PASS();
}

// mutation-checked 2026-10-20: dropped the element's own name segment, and forced every element
//   positional -> S20e/loop_first red each time; messages name the dispatch target
TEST(lrp_ts_s20e_dispatch_reaches_every_element) {
    ASSERT_EQ(lrp_ts_s20_edge_n("consumer.loopAll", "lists.CHECKS.first-one.sampleSql",
                                "S20e/loop_first", 0, "lsp_ts_impl_dispatch"),
              1);
    ASSERT_EQ(lrp_ts_s20_edge_n("consumer.loopAll", "lists.CHECKS.second-one.sampleSql",
                                "S20e/loop_second", 0, "lsp_ts_impl_dispatch"),
              1);
    ASSERT_EQ(lrp_ts_s20_edge_n("consumer.findOne", "lists.CHECKS.first-one.sampleSql",
                                "S20e/find_first", 0, "lsp_ts_impl_dispatch"),
              1);
    ASSERT_EQ(lrp_ts_s20_edge_n("consumer.findOne", "lists.CHECKS.second-one.sampleSql",
                                "S20e/find_second", 0, "lsp_ts_impl_dispatch"),
              1);
    ASSERT_EQ(lrp_ts_s20_edge_n("consumer.loopAll", "lists.CHECKS.first-one.count",
                                "S20e/other_member", 0, NULL),
              0);
    PASS();
}

// mutation-checked 2026-10-20: granted the type contract below the element ->
//   S20f/nested_not_dispatched red; resolver sent the list to module-level code ->
//   S20f/nested_calls_own red; name-segment mutant -> S20f/nested_named red; messages name the edge
TEST(lrp_ts_s20f_nested_function_no_dispatch) {
    ASSERT_EQ(lrp_ts_s20_nodes("lists.NESTED.deep.meta.sampleSql", "S20f/nested_named"), 1);
    ASSERT_EQ(lrp_ts_s20_edge_n("consumer.viaNested", "lists.NESTED.deep.sampleSql",
                                "S20f/direct_dispatched", 0, "lsp_ts_impl_dispatch"),
              1);
    ASSERT_EQ(lrp_ts_s20_edge_n("consumer.viaNested", "lists.NESTED.deep.meta.sampleSql",
                                "S20f/nested_not_dispatched", 0, NULL),
              0);
    ASSERT_EQ(lrp_ts_s20_edge_n("lists.NESTED.deep.meta.sampleSql", "lists.helperD",
                                "S20f/nested_calls_own", 0, "lsp_"),
              1);
    PASS();
}

// mutation-checked 2026-10-20: dropped the element's own name segment, and forced every element
//   positional -> S20g/dotenv_entry red each time; message names the dispatch target
TEST(lrp_ts_s20g_service_named_entry) {
    ASSERT_EQ(lrp_ts_s20_edge_n("consumer.viaSvc", "lists.SVC.dotenv.sampleSql",
                                "S20g/dotenv_entry", 0, "lsp_ts_impl_dispatch"),
              1);
    PASS();
}

// mutation-checked 2026-10-21: list gate removed -> S20h/list_not_walked red (lsp_ edge 1);
//   shorthand and unwrap gates removed -> S20h/method_not_walked red; messages name the edge
TEST(lrp_ts_s20h_javascript_keeps_plain_names) {
    ASSERT_EQ(lrp_ts_s20_nodes("jsl.run", "S20h/plain_name"), 1);
    ASSERT_EQ(lrp_ts_s20_nodes("jsl.JSL.j.run", "S20h/no_held_name"), 0);
    ASSERT_EQ(lrp_ts_s20_edge_n("jsl.run", "jsl.helperJ", "S20h/caller_matches_def", 0, NULL),
              1);
    /* JavaScript keeps the edges it had before typed lists were walked: a list
     * element's function and a parenthesized object's shorthand method are module
     * code to the resolver, so their calls are found by name, never by lsp_. */
    ASSERT_EQ(lrp_ts_s20_edge_n("jsl.run", "jsl.helperJ", "S20h/list_not_walked", 0, "lsp_"), 0);
    ASSERT_EQ(lrp_ts_s20_edge_n("jsl.load", "jsl.helperK", "S20h/method_found", 0, NULL), 1);
    ASSERT_EQ(lrp_ts_s20_edge_n("jsl.load", "jsl.helperK", "S20h/method_not_walked", 0, "lsp_"),
              0);
    PASS();
}

// mutation-checked 2026-10-20: removed the bare-call guard on literal-held functions ->
//   S20i/method_save_one red, message names the guessed edge (an earlier run on the plain-function
//   shape alone stayed green, which is why the class-method fixture exists)
TEST(lrp_ts_s20i_local_arrow_never_guessed) {
    ASSERT_EQ(lrp_ts_s20_edge_n("local.save", "stores.STORES.alpha.persist", "S20i/save_alpha", 0,
                                NULL),
              0);
    ASSERT_EQ(lrp_ts_s20_edge_n("local.save", "stores.STORES.beta.persist", "S20i/save_beta", 0,
                                NULL),
              0);
    ASSERT_EQ(lrp_ts_s20_edge_n("local.both", "stores.STORES.alpha.persist", "S20i/both_alpha", 0,
                                "lsp_ts_impl_dispatch"),
              1);
    ASSERT_EQ(lrp_ts_s20_edge_n("local.both", "stores.STORES.beta.persist", "S20i/both_beta", 0,
                                "lsp_ts_impl_dispatch"),
              1);
    ASSERT_EQ(lrp_ts_s20_edge_n("local.save", "stores.STORES.alpha.persist",
                                "S20i/parallel_save_alpha", 60, NULL),
              0);
    ASSERT_EQ(lrp_ts_s20_edge_n("local.save", "stores.STORES.beta.persist",
                                "S20i/parallel_save_beta", 60, NULL),
              0);
    ASSERT_EQ(lrp_ts_s20_edge_n("fieldsvc.FieldService.save", "fieldsvc.FIELDS.one.write",
                                "S20i/method_save_one", 0, NULL),
              0);
    ASSERT_EQ(lrp_ts_s20_edge_n("fieldsvc.FieldService.save", "fieldsvc.FIELDS.two.write",
                                "S20i/method_save_two", 0, NULL),
              0);
    ASSERT_EQ(lrp_ts_s20_edge_n("fieldsvc.FieldService.both", "fieldsvc.FIELDS.one.write",
                                "S20i/method_both_one", 0, "lsp_ts_impl_dispatch"),
              1);
    ASSERT_EQ(lrp_ts_s20_edge_n("fieldsvc.FieldService.both", "fieldsvc.FIELDS.two.write",
                                "S20i/method_both_two", 0, "lsp_ts_impl_dispatch"),
              1);
    ASSERT_EQ(lrp_ts_s20_edge_n("fieldsvc.FieldService.save", "fieldsvc.FIELDS.one.write",
                                "S20i/parallel_method_one", 60, NULL),
              0);
    ASSERT_EQ(lrp_ts_s20_edge_n("fieldsvc.FieldService.save", "fieldsvc.FIELDS.two.write",
                                "S20i/parallel_method_two", 60, NULL),
              0);
    PASS();
}

/* S20k  an entry named by `label`
 * S20l  `[...] as const satisfies readonly T[]` counts as typed
 * S20m  a quoted key keeps today's name: no entry naming */
TEST(lrp_ts_s20k_label_named_entry) {
    ASSERT_EQ(lrp_ts_s20_nodes("lists.LABELS.by-label.sampleSql", "S20k/label"), 1);
    ASSERT_EQ(lrp_ts_s20_edge_n("lists.LABELS.by-label.sampleSql", "lists.helperF",
                                "S20k/label_calls", 0, "lsp_"),
              1);
    PASS();
}

// mutation-checked 2026-10-20: stopped stepping over `as const` -> S20l/as_const red, message
//   names the missing entry node
TEST(lrp_ts_s20l_as_const_satisfies) {
    ASSERT_EQ(lrp_ts_s20_nodes("lists.FROZEN.frozen-one.sampleSql", "S20l/as_const"), 1);
    ASSERT_EQ(lrp_ts_s20_edge_n("lists.FROZEN.frozen-one.sampleSql", "lists.helperG",
                                "S20l/as_const_calls", 0, "lsp_"),
              1);
    PASS();
}

TEST(lrp_ts_s20m_quoted_key_unchanged) {
    ASSERT_EQ(lrp_ts_s20_nodes("QK._0.on-click", "S20m/no_entry_name"), 0);
    /* Not asserted: today's name for the def, printed for the record. */
    (void)lrp_ts_s20_nodes("on-click'", "S20m/today");
    PASS();
}

// mutation-checked 2026-10-20: made the list-name cache never hit -> the build-count bound
//   (builds <= 16) red; the name-segment and positional mutants -> `first` red
TEST(lrp_ts_s20j_long_list_built_once) {
    enum { BIG_N = 2000 };
    size_t cap = (size_t)BIG_N * 48 + 256;
    char *src = malloc(cap);
    ASSERT_NOT_NULL(src);
    size_t len = (size_t)snprintf(src, cap, "export type Big = { key: string; run: () => number };\n"
                                            "export const BIG: Big[] = [\n");
    for (int i = 0; i < BIG_N; i++) {
        len += (size_t)snprintf(src + len, cap - len, "    { key: 'k%d', run: () => %d },\n", i, i);
    }
    len += (size_t)snprintf(src + len, cap - len, "];\n");
    LRP_File f[] = {{"big.ts", src}};
    long before = cbm_ts_held_list_builds();
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 1);
    long builds = cbm_ts_held_list_builds() - before;
    int first = -1;
    int last = -1;
    cbm_node_t *nodes = NULL;
    if (store &&
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, "big.BIG.k0.run", &nodes, &first) !=
            CBM_STORE_OK) {
        first = -1;
    }
    cbm_store_free_nodes(nodes, first > 0 ? first : 0);
    nodes = NULL;
    if (store && cbm_store_find_nodes_by_qn_suffix(store, lp.project, "big.BIG.k1999.run", &nodes,
                                                   &last) != CBM_STORE_OK) {
        last = -1;
    }
    cbm_store_free_nodes(nodes, last > 0 ? last : 0);
    lrp_cleanup(&lp, store);
    free(src);
    fprintf(stderr, "  [LRP] ts/S20j/long_list               builds=%ld first=%d last=%d\n",
            builds, first, last);
    ASSERT_EQ(first, 1);
    ASSERT_EQ(last, 1);
    ASSERT_TRUE(builds >= 1 && builds <= 16);
    PASS();
}

/* ── S21: untyped literals at file level ────────────────────────────────────
 *   S21a  an untyped list's function is `module.VAR.<entry>.key`, apart from the
 *         file's standalone function of the same name, and each keeps its own calls
 *   S21b  an untyped object's function is `module.VAR.key`, and a same-file
 *         `VAR.key()` reaches it; a type naming no contract counts as untyped
 *   S21c  an untyped object declared inside a `describe` callback keeps today's name
 *   S21d  an untyped variable named like a type in its file keeps today's name
 *   S21e  a default-exported untyped variable keeps today's name (both export
 *         forms), and a call through its default import still reaches it */
static const char LRP_S21_UTIL[] = "export function other(): number { return 0; }\n";

static const char LRP_S21_LOOSE[] =
    "import { other } from './util';\n"
    "export function run(): number { return other(); }\n"
    "export const LOOSE = [{ run: () => other() + 1 }];\n"
    "export const TOOLS = { tidy: () => other() };\n"
    "export function useTools(): number { return TOOLS.tidy(); }\n"
    "export const ANN: Record<string, () => number> = { grow: () => other() };\n";

static const char LRP_S21_INNER[] = "import { other } from './util';\n"
                                    "describe('x', () => {\n"
                                    "    const helpers = { mk: () => other() };\n"
                                    "    it('y', () => { helpers.mk(); });\n"
                                    "});\n";

static const char LRP_S21_COMPANION[] =
    "import { other } from './util';\n"
    "export interface Reporter { emit(m: string): void; }\n"
    "export const Reporter = { emit: (m: string) => {}, flushAll: () => other() };\n";

static const char LRP_S21_DEFEXP[] = "import { other } from './util';\n"
                                     "const tools = { sharpen: () => other() };\n"
                                     "export default tools;\n";

static const char LRP_S21_DEFEXP2[] = "import { other } from './util';\n"
                                      "const kit = { polish: () => other() };\n"
                                      "export { kit as default };\n";

static const char LRP_S21_DEFUSE[] =
    "import tools from './defexp';\n"
    "import kit from './defexp2';\n"
    "export function use(): number { return tools.sharpen() + kit.polish(); }\n";

/* `export = VAR` is a third default-export form. */
static const char LRP_S21_EXPEQ[] = "import { other } from './util';\n"
                                    "const log = { info: () => other() };\n"
                                    "export = log;\n";

/* An untyped literal under `as T` with no contract is admitted like a bare one: the
 * holder climb steps over `as`, so it is named apart too. */
static const char LRP_S21_AST[] = "import { other } from './util';\n"
                                  "type Handlers = Record<string, () => number>;\n"
                                  "export const H = { run: () => other() } as Handlers;\n";

/* Exported under another name: importers say `logger`, so the variable keeps today's name. */
static const char LRP_S21_REN[] = "import { other } from './util';\n"
                                  "const consoleLogger = { info: () => other() };\n"
                                  "export { consoleLogger as logger };\n";

/* A module named like the untyped object it exports, beside a same-named standalone:
 * a cross-file `cfg.load()` must reach the object's function, not the standalone. */
static const char LRP_S21_CFG[] = "import { other } from './util';\n"
                                  "export const cfg = { load: () => other() };\n"
                                  "export function load(): number { return 2; }\n";
static const char LRP_S21_USECFG[] = "import { cfg } from './cfg';\n"
                                     "export function useCfg(): number { return cfg.load(); }\n";

static int lrp_s21_files(LRP_File *f) {
    int n = 0;
    f[n++] = (LRP_File){"util.ts", LRP_S21_UTIL};
    f[n++] = (LRP_File){"loose.ts", LRP_S21_LOOSE};
    f[n++] = (LRP_File){"inner.spec.ts", LRP_S21_INNER};
    f[n++] = (LRP_File){"companion.ts", LRP_S21_COMPANION};
    f[n++] = (LRP_File){"defexp.ts", LRP_S21_DEFEXP};
    f[n++] = (LRP_File){"defexp2.ts", LRP_S21_DEFEXP2};
    f[n++] = (LRP_File){"defuse.ts", LRP_S21_DEFUSE};
    f[n++] = (LRP_File){"expeq.ts", LRP_S21_EXPEQ};
    f[n++] = (LRP_File){"ast.ts", LRP_S21_AST};
    f[n++] = (LRP_File){"ren.ts", LRP_S21_REN};
    f[n++] = (LRP_File){"cfg.ts", LRP_S21_CFG};
    f[n++] = (LRP_File){"usecfg.ts", LRP_S21_USECFG};
    return n;
}

/* How many nodes of the S21 project have a QN ending in `suffix`. */
static int lrp_ts_s21_nodes(const char *suffix, const char *label) {
    LRP_File f[14];
    int n = lrp_s21_files(f);
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, n);
    int count = -1;
    cbm_node_t *nodes = NULL;
    if (!store ||
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, suffix, &nodes, &count) !=
            CBM_STORE_OK) {
        count = -1;
    }
    for (int i = 0; i < count; i++) {
        fprintf(stderr, "  [LRP] ts/%-28s node %s (%s)\n", label, nodes[i].qualified_name,
                nodes[i].label);
    }
    cbm_store_free_nodes(nodes, count > 0 ? count : 0);
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s nodes(%s)=%d\n", label, suffix, count);
    return count;
}

/* CALLS source->target over the S21 project; with `strategy`, only edges whose
 * strategy starts with it. -1 when either end is not exactly one node. */
static int lrp_ts_s21_edge_n(const char *source_suffix, const char *target_suffix,
                             const char *label, const char *strategy) {
    LRP_File f[14];
    int n = lrp_s21_files(f);
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, n);
    int exact = -1;
    cbm_node_t *src = NULL;
    cbm_node_t *dst = NULL;
    int sn = 0;
    int dn = 0;
    if (store &&
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, source_suffix, &src, &sn) ==
            CBM_STORE_OK &&
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, target_suffix, &dst, &dn) ==
            CBM_STORE_OK &&
        sn == 1 && dn == 1) {
        char want[64];
        snprintf(want, sizeof(want), "\"strategy\":\"%s", strategy ? strategy : "");
        cbm_edge_t *edges = NULL;
        int en = 0;
        if (cbm_store_find_edges_by_source_type(store, src[0].id, "CALLS", &edges, &en) ==
            CBM_STORE_OK) {
            exact = 0;
            for (int i = 0; i < en; i++) {
                if (edges[i].target_id == dst[0].id &&
                    (!strategy ||
                     (edges[i].properties_json && strstr(edges[i].properties_json, want)))) {
                    exact++;
                }
            }
        }
        cbm_store_free_edges(edges, en);
    }
    cbm_store_free_nodes(src, sn);
    cbm_store_free_nodes(dst, dn);
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s CALLS %s(%s->%s)=%d\n", label,
            strategy ? strategy : "exact", source_suffix, target_suffix, exact);
    return exact;
}

// mutation-checked 2026-10-20: untyped holders refused again (typed only) -> S21a/entry_named
// red, message names the untyped list entry (0 nodes)
TEST(lrp_ts_s21a_untyped_list_apart_from_standalone) {
    ASSERT_EQ(lrp_ts_s21_nodes("loose.LOOSE._0.run", "S21a/entry_named"), 1);
    ASSERT_EQ(lrp_ts_s21_nodes("loose.run", "S21a/standalone_alone"), 1);
    ASSERT_EQ(lrp_ts_s21_edge_n("loose.LOOSE._0.run", "util.other", "S21a/entry_calls_own",
                                "lsp_"),
              1);
    ASSERT_EQ(lrp_ts_s21_edge_n("loose.run", "util.other", "S21a/standalone_calls_own", "lsp_"),
              1);
    PASS();
}

// mutation-checked 2026-10-20: untyped holders refused again (typed only) -> S21b/object_named
// red, message names the untyped object's function (0 nodes)
TEST(lrp_ts_s21b_untyped_object_named) {
    ASSERT_EQ(lrp_ts_s21_nodes("loose.TOOLS.tidy", "S21b/object_named"), 1);
    ASSERT_EQ(lrp_ts_s21_nodes("loose.tidy", "S21b/no_plain_name"), 0);
    ASSERT_EQ(lrp_ts_s21_edge_n("loose.useTools", "loose.TOOLS.tidy", "S21b/same_file_call", NULL),
              1);
    ASSERT_EQ(lrp_ts_s21_nodes("loose.ANN.grow", "S21b/no_contract_type"), 1);
    PASS();
}

// mutation-checked 2026-10-20: every declarator counted as file level -> S21c/no_held_name
// red, message names the literal declared inside describe() (1 node, want 0)
TEST(lrp_ts_s21c_inside_function_unchanged) {
    ASSERT_EQ(lrp_ts_s21_nodes("helpers.mk", "S21c/no_held_name"), 0);
    ASSERT_EQ(lrp_ts_s21_nodes("inner.spec.mk", "S21c/today"), 1);
    PASS();
}

// mutation-checked 2026-10-20: same-named type exclusion off -> S21d/no_held_name red,
// message names the companion variable's function (1 node, want 0)
TEST(lrp_ts_s21d_type_named_unchanged) {
    ASSERT_EQ(lrp_ts_s21_nodes("companion.Reporter.flushAll", "S21d/no_held_name"), 0);
    ASSERT_EQ(lrp_ts_s21_nodes("companion.flushAll", "S21d/today"), 1);
    PASS();
}

// mutation-checked 2026-10-20: both default-export exclusions off -> S21e/no_held_name red,
// message names the default-exported variable's function (1 node, want 0)
// mutation-checked 2026-10-21: only the `export { x as default }` exclusion off ->
// S21e/clause_no_held_name red, message names the clause-exported variable's function
TEST(lrp_ts_s21e_default_export_unchanged) {
    ASSERT_EQ(lrp_ts_s21_nodes("defexp.tools.sharpen", "S21e/no_held_name"), 0);
    ASSERT_EQ(lrp_ts_s21_nodes("defexp2.kit.polish", "S21e/clause_no_held_name"), 0);
    ASSERT_EQ(lrp_ts_s21_edge_n("defuse.use", "defexp.sharpen", "S21e/default_import", "lsp_"), 1);
    ASSERT_EQ(lrp_ts_s21_edge_n("defuse.use", "defexp2.polish", "S21e/clause_import", "lsp_"), 1);
    PASS();
}

/* ── S22: helpers declared inside a test block ─────────────────────────────
 * A test helper is usually declared inside describe(), with no return type:
 * `function makeService() { const service = new Svc(); return { service }; }` or
 * `const makeProcessor = () => new Processor()`. Only a top-level `function` had its
 * return inferred, so every call through a nested helper or an arrow resolved to
 * nothing. Measured on a NestJS backend (2026-10-20): 27 test calls into service
 * methods missing, in 5 spec files.
 *   S22a  a nested function, the result's field reached by member access
 *   S22b  a nested arrow, the field destructured
 *   S22c  an arrow returning `new X()`, block body and expression body
 *   S22d  a top-level arrow
 *   S22e  a nested helper returning a top-level helper's result
 *   S22f  sibling describe()s each declaring `buildDto`: each call gets its own
 *   S22g  a helper called above its declaration in the block
 *   S22h  the call to the helper itself still links to it */
#define LRP_S22_MAKE_SERVICE(kw_head, kw_tail)                                             \
    kw_head "    const service = new Svc();\n    return { service };\n" kw_tail

/* CALLS source->target in a project of svc.ts plus one consumer file; with
 * `strategy`, only edges whose strategy starts with it. -1 when either end is not
 * exactly one node. */
static int lrp_ts_s22_edge_n(const char *name, const char *consumer, const char *source_suffix,
                             const char *target_suffix, const char *strategy, const char *label) {
    LRP_File f[2] = {{"svc.ts", LRP_S12_SVC}, {name, consumer}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 2);
    int exact = -1;
    cbm_node_t *src = NULL;
    cbm_node_t *dst = NULL;
    int sn = 0;
    int dn = 0;
    if (store &&
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, source_suffix, &src, &sn) ==
            CBM_STORE_OK &&
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, target_suffix, &dst, &dn) ==
            CBM_STORE_OK &&
        sn == 1 && dn == 1) {
        char want[64];
        snprintf(want, sizeof(want), "\"strategy\":\"%s", strategy ? strategy : "");
        cbm_edge_t *edges = NULL;
        int en = 0;
        if (cbm_store_find_edges_by_source_type(store, src[0].id, "CALLS", &edges, &en) ==
            CBM_STORE_OK) {
            exact = 0;
            for (int i = 0; i < en; i++) {
                if (edges[i].target_id == dst[0].id &&
                    (!strategy ||
                     (edges[i].properties_json && strstr(edges[i].properties_json, want)))) {
                    exact++;
                }
            }
        }
        cbm_store_free_edges(edges, en);
    }
    cbm_store_free_nodes(src, sn);
    cbm_store_free_nodes(dst, dn);
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s CALLS %s(%s->%s)=%d\n", label,
            strategy ? strategy : "exact", source_suffix, target_suffix, exact);
    return exact;
}

// mutation-checked 2026-10-20: local helper lookup never answers -> S22a/nested_function red, message names
// the call through the helper (calls_into=0, want 1)
TEST(lrp_ts_s22a_nested_function_member_access) {
    ASSERT_EQ(lrp_ts_s12_into("a.spec.ts",
                              "import { Svc } from './svc';\n\n"
                              "describe('a', () => {\n" LRP_S22_MAKE_SERVICE(
                                  "    function makeService() {\n", "    }\n")
                              "    it('x', () => {\n"
                              "        const h = makeService();\n"
                              "        h.service.ping();\n"
                              "    });\n});\n",
                              "Svc.ping", "S22a/nested_function"),
              1);
    PASS();
}

// mutation-checked 2026-10-20: local helper lookup never answers -> S22b/nested_arrow red, message names
// the call through the helper (calls_into=0, want 1)
TEST(lrp_ts_s22b_nested_arrow_destructured) {
    ASSERT_EQ(lrp_ts_s12_into("b.spec.ts",
                              "import { Svc } from './svc';\n\n"
                              "describe('b', () => {\n" LRP_S22_MAKE_SERVICE(
                                  "    const makeService = () => {\n", "    };\n")
                              "    it('x', () => {\n"
                              "        const { service } = makeService();\n"
                              "        service.ping();\n"
                              "    });\n});\n",
                              "Svc.ping", "S22b/nested_arrow"),
              1);
    PASS();
}

// mutation-checked 2026-10-20: local helper lookup never answers -> S22c/block_body red, message names
// the call through the helper (calls_into=0, want 1)
TEST(lrp_ts_s22c_arrow_returns_new) {
    ASSERT_EQ(lrp_ts_s12_into("c.spec.ts",
                              "import { Svc } from './svc';\n\n"
                              "describe('c', () => {\n"
                              "    const makeProc = (n: number) => {\n"
                              "        const k = n;\n"
                              "        return new Svc();\n"
                              "    };\n"
                              "    it('x', () => {\n"
                              "        const proc = makeProc(1);\n"
                              "        proc.ping();\n"
                              "    });\n});\n",
                              "Svc.ping", "S22c/block_body"),
              1);
    ASSERT_EQ(lrp_ts_s12_into("c2.spec.ts",
                              "import { Decoy } from './svc';\n\n"
                              "describe('c', () => {\n"
                              "    const mk = () => new Decoy();\n"
                              "    it('x', () => { mk().ping(); });\n"
                              "});\n",
                              "Decoy.ping", "S22c/expression_body"),
              1);
    PASS();
}

// mutation-checked 2026-10-20: local helper lookup never answers -> S22d/top_level_arrow red, message names
// the call through the helper (calls_into=0, want 1)
TEST(lrp_ts_s22d_top_level_arrow) {
    ASSERT_EQ(lrp_ts_s12_into("d.spec.ts",
                              "import { Svc } from './svc';\n\n"
                              "const makeSvc = () => new Svc();\n\n"
                              "describe('d', () => {\n"
                              "    it('x', () => { makeSvc().ping(); });\n"
                              "});\n",
                              "Svc.ping", "S22d/top_level_arrow"),
              1);
    PASS();
}

// mutation-checked 2026-10-20: local helper lookup never answers -> S22e/helper_returns_helper red, message names
// the call through the helper (calls_into=0, want 1)
TEST(lrp_ts_s22e_helper_returns_helper) {
    ASSERT_EQ(lrp_ts_s12_into("e.spec.ts",
                              "import { Svc } from './svc';\n\n" LRP_S22_MAKE_SERVICE(
                                  "function makeService() {\n", "}\n\n")
                              "describe('e', () => {\n"
                              "    function twoBalances() {\n"
                              "        const h = makeService();\n"
                              "        return h;\n"
                              "    }\n"
                              "    it('x', () => {\n"
                              "        const h = twoBalances();\n"
                              "        h.service.ping();\n"
                              "    });\n});\n",
                              "Svc.ping", "S22e/helper_returns_helper"),
              1);
    PASS();
}

/* Each describe's buildDto returns a different class, and both are `f.spec.buildDto`
 * to the extractor: a lookup keyed by name would give both calls one class. */
static const char LRP_S22F[] = "import { Decoy, Svc } from './svc';\n\n"
                               "describe('one', () => {\n"
                               "    async function buildDto() { return new Svc(); }\n"
                               "    it('x', async () => {\n"
                               "        const dto = await buildDto();\n"
                               "        dto.ping();\n"
                               "    });\n});\n\n"
                               "describe('two', () => {\n"
                               "    async function buildDto() { return new Decoy(); }\n"
                               "    it('y', async () => {\n"
                               "        const dto = await buildDto();\n"
                               "        dto.ping();\n"
                               "    });\n});\n";

// mutation-checked 2026-10-20: local helper lookup never answers -> S22f/first_own_class red, message names
// the call through the helper (calls_into=0, want 1)
// mutation-checked 2026-10-20: one memo entry shared by every helper -> S22f/second_own_class
// red, message names the second describe's class (Decoy.ping=0, want 1)
TEST(lrp_ts_s22f_sibling_helpers_apart) {
    ASSERT_EQ(lrp_ts_s12_into("f.spec.ts", LRP_S22F, "Svc.ping", "S22f/first_own_class"), 1);
    ASSERT_EQ(lrp_ts_s12_into("f.spec.ts", LRP_S22F, "Decoy.ping", "S22f/second_own_class"), 1);
    PASS();
}

// mutation-checked 2026-10-20: local helper lookup never answers -> S22g/declared_below red, message names
// the call through the helper (calls_into=0, want 1)
TEST(lrp_ts_s22g_helper_declared_below) {
    ASSERT_EQ(lrp_ts_s12_into("g.spec.ts",
                              "import { Svc } from './svc';\n\n"
                              "describe('g', () => {\n"
                              "    it('x', () => {\n"
                              "        const h = makeService();\n"
                              "        h.service.ping();\n"
                              "    });\n" LRP_S22_MAKE_SERVICE("    function makeService() {\n",
                                                               "    }\n") "});\n",
                              "Svc.ping", "S22g/declared_below"),
              1);
    PASS();
}

TEST(lrp_ts_s22h_helper_call_still_linked) {
    ASSERT_EQ(lrp_ts_s22_edge_n("helper.spec.ts",
                                "import { Svc } from './svc';\n\n"
                                "describe('h', () => {\n" LRP_S22_MAKE_SERVICE(
                                    "    function makeService() {\n", "    }\n")
                                "    it('x', () => { makeService().service.ping(); });\n"
                                "});\n",
                                "helper.spec", "helper.spec.makeService", "lsp_ts_local",
                                "S22h/helper_call_local"),
              1);
    PASS();
}


/* ── S23: a member an intersection alias adds ──────────────────────────────
 * A test that reaches a private method declares a type for it:
 * `type WithGeo = Omit<Svc, "geo"> & { geo(zip: string): Promise<number> }`. The
 * object-type part of an intersection alias got no member node, unlike a plain
 * object-type alias, so `s.geo()` had nothing to land on whether `s` was declared
 * in the same block or an outer one. Measured on a NestJS backend (2026-10-20): 5
 * test calls missing, all through one outer `let` of such a type.
 *   S23a  the member has a node, and a same-block call links to it
 *   S23b  the API server's shape: an outer `let`, assigned in beforeEach, called in it()
 *   S23c  control: an outer `let` of the class type already resolved */
static const char LRP_S23_GEO[] =
    "export class ClubsService {\n"
    "    private geocodeZipCode(zip: string): Promise<number> { return Promise.resolve(1); }\n"
    "    search(): number { return 1; }\n}\n";

#define LRP_S23_ALIAS                                                                      \
    "import { ClubsService } from './geo';\n"                                              \
    "type WithGeo = Omit<ClubsService, \"geocodeZipCode\"> & {\n"                          \
    "    geocodeZipCode(zip: string): Promise<number>;\n};\n"

static const char LRP_S23_SAME[] = LRP_S23_ALIAS
    "describe('same', () => {\n"
    "    it('x', async () => {\n"
    "        const s = new ClubsService() as unknown as WithGeo;\n"
    "        await s.geocodeZipCode('1');\n"
    "    });\n});\n";

static const char LRP_S23_OUTER[] = LRP_S23_ALIAS
    "describe('outer', () => {\n"
    "    let s: WithGeo;\n"
    "    beforeEach(() => { s = new ClubsService() as unknown as WithGeo; });\n"
    "    it('x', async () => { await s.geocodeZipCode('1'); });\n"
    "});\n";

/* Nodes ending in `suffix` (target_suffix NULL), or CALLS source->target with a
 * strategy prefix: geo.ts plus one consumer. -1 unless each end is exactly one node. */
static int lrp_ts_s23_n(const char *name, const char *consumer, const char *source_suffix,
                        const char *target_suffix, const char *strategy, const char *label) {
    LRP_File f[2] = {{"geo.ts", LRP_S23_GEO}, {name, consumer}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 2);
    int out = -1;
    cbm_node_t *src = NULL;
    cbm_node_t *dst = NULL;
    int sn = 0;
    int dn = 0;
    if (store && cbm_store_find_nodes_by_qn_suffix(store, lp.project, source_suffix, &src, &sn) ==
                     CBM_STORE_OK) {
        if (!target_suffix) {
            out = sn;
        } else if (cbm_store_find_nodes_by_qn_suffix(store, lp.project, target_suffix, &dst,
                                                     &dn) == CBM_STORE_OK &&
                   sn == 1 && dn == 1) {
            char want[64];
            snprintf(want, sizeof(want), "\"strategy\":\"%s", strategy ? strategy : "");
            cbm_edge_t *edges = NULL;
            int en = 0;
            if (cbm_store_find_edges_by_source_type(store, src[0].id, "CALLS", &edges, &en) ==
                CBM_STORE_OK) {
                out = 0;
                for (int i = 0; i < en; i++) {
                    if (edges[i].target_id == dst[0].id &&
                        (!strategy || (edges[i].properties_json &&
                                       strstr(edges[i].properties_json, want)))) {
                        out++;
                    }
                }
            }
            cbm_store_free_edges(edges, en);
        }
    }
    cbm_store_free_nodes(src, sn);
    cbm_store_free_nodes(dst, dn);
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s %s(%s->%s)=%d\n", label, strategy ? strategy : "exact",
            source_suffix, target_suffix ? target_suffix : "nodes", out);
    return out;
}

// mutation-checked 2026-10-20: intersection alias members off -> S23a/member_node red,
// message names the alias member (0 nodes, want 1)
TEST(lrp_ts_s23a_intersection_member_same_block) {
    ASSERT_EQ(lrp_ts_s23_n("same.spec.ts", LRP_S23_SAME, "same.spec.WithGeo.geocodeZipCode",
                           NULL, NULL, "S23a/member_node"),
              1);
    ASSERT_EQ(lrp_ts_s23_n("same.spec.ts", LRP_S23_SAME, "same.spec",
                           "same.spec.WithGeo.geocodeZipCode", "lsp_", "S23a/call_to_member"),
              1);
    ASSERT_EQ(lrp_ts_s23_n("same.spec.ts", LRP_S23_SAME, "same.spec",
                           "geo.ClubsService.geocodeZipCode", NULL, "S23a/not_private_method"),
              0);
    PASS();
}

// mutation-checked 2026-10-20: intersection alias members off -> S23b/outer_let red, the
// alias member is absent (-1), so the outer let's call has nothing to land on
TEST(lrp_ts_s23b_intersection_member_outer_let) {
    ASSERT_EQ(lrp_ts_s23_n("outer.spec.ts", LRP_S23_OUTER, "outer.spec",
                           "outer.spec.WithGeo.geocodeZipCode", "lsp_", "S23b/outer_let"),
              1);
    ASSERT_EQ(lrp_ts_s23_n("outer.spec.ts", LRP_S23_OUTER, "outer.spec",
                           "geo.ClubsService.geocodeZipCode", NULL, "S23b/not_private_method"),
              0);
    PASS();
}

TEST(lrp_ts_s23c_outer_class_let_control) {
    ASSERT_EQ(lrp_ts_s23_n("klass.spec.ts",
                           "import { ClubsService } from './geo';\n"
                           "describe('k', () => {\n"
                           "    let s: ClubsService;\n"
                           "    beforeEach(() => { s = new ClubsService(); });\n"
                           "    it('x', () => { s.search(); });\n"
                           "});\n",
                           "klass.spec", "geo.ClubsService.search", "lsp_", "S23c/class_let"),
              1);
    PASS();
}


// mutation-checked 2026-10-21: `export = x` exclusion off -> S21f/no_held_name red,
// message names the variable's function (1 node, want 0)
TEST(lrp_ts_s21f_export_assign_unchanged) {
    ASSERT_EQ(lrp_ts_s21_nodes("expeq.log.info", "S21f/no_held_name"), 0);
    ASSERT_EQ(lrp_ts_s21_nodes("expeq.info", "S21f/today"), 1);
    PASS();
}

/* Every CALLS edge out of the one S21 node whose QN ends in `source_suffix`; -1 unless
 * exactly one node matches. */
static int lrp_ts_s21_out_n(const char *source_suffix, const char *label) {
    LRP_File f[14];
    int n = lrp_s21_files(f);
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, n);
    int out = -1;
    cbm_node_t *src = NULL;
    int sn = 0;
    if (store &&
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, source_suffix, &src, &sn) ==
            CBM_STORE_OK &&
        sn == 1) {
        cbm_edge_t *edges = NULL;
        int en = 0;
        if (cbm_store_find_edges_by_source_type(store, src[0].id, "CALLS", &edges, &en) ==
            CBM_STORE_OK) {
            out = en;
        }
        cbm_store_free_edges(edges, en);
    }
    cbm_store_free_nodes(src, sn);
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s CALLS out(%s)=%d\n", label, source_suffix, out);
    return out;
}

// mutation-checked 2026-10-21: `export { x as other }` exclusion off -> S21h/no_held_name red,
// message names the renamed-export variable's function (1 node, want 0)
TEST(lrp_ts_s21h_export_renamed_unchanged) {
    ASSERT_EQ(lrp_ts_s21_nodes("ren.consoleLogger.info", "S21h/no_held_name"), 0);
    ASSERT_EQ(lrp_ts_s21_nodes("ren.info", "S21h/today"), 1);
    PASS();
}

// mutation-checked 2026-10-21: exported holder name not tried first -> S21i/reaches_held red,
// message names the object's own function (0 edges, want 1)
TEST(lrp_ts_s21i_module_named_like_object) {
    ASSERT_EQ(lrp_ts_s21_edge_n("usecfg.useCfg", "cfg.cfg.load", "S21i/reaches_held", "lsp_"), 1);
    /* and nothing else: not the standalone `load` too */
    ASSERT_EQ(lrp_ts_s21_out_n("usecfg.useCfg", "S21i/one_call_only"), 1);
    PASS();
}

TEST(lrp_ts_s21g_as_cast_named) {
    ASSERT_EQ(lrp_ts_s21_nodes("ast.H.run", "S21g/as_cast_named"), 1);
    PASS();
}

/* ── S24: literals in a folder's index.ts ───────────────────────────────────
 * An index.ts's declarations drop `index` (`brl/index.ts`'s `config` is `brl.config`,
 * the QN of module `brl/config.ts`), so the functions its literals hold keep the
 * module's own QN, `brl.index.config.load`, and never merge with a sibling file's
 * `load` (`brl.config.load`). Typed and untyped alike.
 *   S24a  an untyped object's function is named under `index` and the sibling's
 *         same-named function stays its own node
 *   S24b  the same for a typed object, beside a sibling file named like its variable
 *   S24c  the held function's calls are its own
 *   S24d  a same-file `config.load()` reaches it
 *   S24e  an importer of the folder reaches it, and never the sibling's function
 *   S24f  the sibling's function keeps its own importer
 *   S24g  a bare call in the index never lands on a held function by name */
static const char LRP_S24_UTIL[] = "export function other(): number { return 0; }\n";
static const char LRP_S24_TYPES[] = "export interface Loader { load(): number; }\n";
static const char LRP_S24_SIB_CONFIG[] = "export function load(): number { return 1; }\n";
static const char LRP_S24_SIB_TCFG[] = "export function load(): number { return 3; }\n";
static const char LRP_S24_INDEX[] =
    "import { other } from '../util';\n"
    "import { Loader } from './types';\n"
    "export const config = { load: () => other(), reload: () => other() };\n"
    "export const tcfg: Loader = { load: () => other() };\n"
    "export function viaSame(): number { return config.load(); }\n"
    "export function stray(): number { return reload(); }\n";
static const char LRP_S24_USE[] = "import { config, tcfg } from './brl';\n"
                                  "import { load } from './brl/config';\n"
                                  "export function useHeld(): number { return config.load(); }\n"
                                  "export function useTyped(): number { return tcfg.load(); }\n"
                                  "export function useSibling(): number { return load(); }\n";

static int lrp_s24_files(LRP_File *f) {
    int n = 0;
    f[n++] = (LRP_File){"util.ts", LRP_S24_UTIL};
    f[n++] = (LRP_File){"brl/types.ts", LRP_S24_TYPES};
    f[n++] = (LRP_File){"brl/config.ts", LRP_S24_SIB_CONFIG};
    f[n++] = (LRP_File){"brl/tcfg.ts", LRP_S24_SIB_TCFG};
    f[n++] = (LRP_File){"brl/index.ts", LRP_S24_INDEX};
    f[n++] = (LRP_File){"usebrl.ts", LRP_S24_USE};
    return n;
}

/* How many nodes of the S24 project have a QN ending in `suffix`. */
static int lrp_ts_s24_nodes(const char *suffix, const char *label) {
    LRP_File f[8];
    int n = lrp_s24_files(f);
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, n);
    int count = -1;
    cbm_node_t *nodes = NULL;
    if (!store ||
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, suffix, &nodes, &count) !=
            CBM_STORE_OK) {
        count = -1;
    }
    for (int i = 0; i < count; i++) {
        fprintf(stderr, "  [LRP] ts/%-28s node %s (%s, %s)\n", label, nodes[i].qualified_name,
                nodes[i].label, nodes[i].file_path ? nodes[i].file_path : "-");
    }
    cbm_store_free_nodes(nodes, count > 0 ? count : 0);
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s nodes(%s)=%d\n", label, suffix, count);
    return count;
}

/* CALLS source->target over the S24 project; with `strategy`, only edges whose
 * strategy starts with it. With target NULL, every CALLS edge out of source.
 * -1 when an end is not exactly one node. */
static int lrp_ts_s24_edge_n(const char *source_suffix, const char *target_suffix,
                             const char *label, const char *strategy) {
    LRP_File f[8];
    int n = lrp_s24_files(f);
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, n);
    int exact = -1;
    cbm_node_t *src = NULL;
    cbm_node_t *dst = NULL;
    int sn = 0;
    int dn = 0;
    if (store &&
        cbm_store_find_nodes_by_qn_suffix(store, lp.project, source_suffix, &src, &sn) ==
            CBM_STORE_OK &&
        sn == 1 &&
        (!target_suffix ||
         (cbm_store_find_nodes_by_qn_suffix(store, lp.project, target_suffix, &dst, &dn) ==
              CBM_STORE_OK &&
          dn == 1))) {
        char want[64];
        snprintf(want, sizeof(want), "\"strategy\":\"%s", strategy ? strategy : "");
        cbm_edge_t *edges = NULL;
        int en = 0;
        if (cbm_store_find_edges_by_source_type(store, src[0].id, "CALLS", &edges, &en) ==
            CBM_STORE_OK) {
            exact = 0;
            for (int i = 0; i < en; i++) {
                if ((!target_suffix || edges[i].target_id == dst[0].id) &&
                    (!strategy ||
                     (edges[i].properties_json && strstr(edges[i].properties_json, want)))) {
                    exact++;
                }
            }
        }
        cbm_store_free_edges(edges, en);
    }
    cbm_store_free_nodes(src, sn);
    cbm_store_free_nodes(dst, dn);
    lrp_cleanup(&lp, store);
    fprintf(stderr, "  [LRP] ts/%-28s CALLS %s(%s->%s)=%d\n", label,
            strategy ? strategy : "exact", source_suffix, target_suffix ? target_suffix : "*",
            exact);
    return exact;
}

// mutation-checked 2026-10-21: held functions named from the declaration QN again ->
//   S24a/b/c/d/e/g red (6), messages name the missing index-held node
TEST(lrp_ts_s24a_index_untyped_apart_from_sibling) {
    ASSERT_EQ(lrp_ts_s24_nodes("brl.index.config.load", "S24a/held_named"), 1);
    ASSERT_EQ(lrp_ts_s24_nodes("brl.config.load", "S24a/sibling_alone"), 1);
    /* a merged node would carry the held function's call */
    ASSERT_EQ(lrp_ts_s24_edge_n("brl.config.load", NULL, "S24a/sibling_no_calls", NULL), 0);
    PASS();
}

TEST(lrp_ts_s24b_index_typed_apart_from_sibling) {
    ASSERT_EQ(lrp_ts_s24_nodes("brl.index.tcfg.load", "S24b/held_named"), 1);
    ASSERT_EQ(lrp_ts_s24_edge_n("brl.tcfg.load", NULL, "S24b/sibling_no_calls", NULL), 0);
    PASS();
}

TEST(lrp_ts_s24c_index_held_calls_own) {
    ASSERT_EQ(
        lrp_ts_s24_edge_n("brl.index.config.load", "util.other", "S24c/untyped_calls", "lsp_"), 1);
    ASSERT_EQ(lrp_ts_s24_edge_n("brl.index.tcfg.load", "util.other", "S24c/typed_calls", "lsp_"),
              1);
    PASS();
}

TEST(lrp_ts_s24d_index_same_file_call) {
    ASSERT_EQ(lrp_ts_s24_edge_n("brl.viaSame", "brl.index.config.load", "S24d/same_file", NULL),
              1);
    PASS();
}

// mutation-checked 2026-10-21: folder import's index lookup removed -> S24e/untyped red
//   (0 edges, want 1); message names the index-held target
TEST(lrp_ts_s24e_index_importer_reaches_held) {
    ASSERT_EQ(lrp_ts_s24_edge_n("usebrl.useHeld", "brl.index.config.load", "S24e/untyped", NULL),
              1);
    ASSERT_EQ(lrp_ts_s24_edge_n("usebrl.useHeld", NULL, "S24e/untyped_only", NULL), 1);
    ASSERT_EQ(lrp_ts_s24_edge_n("usebrl.useTyped", "brl.index.tcfg.load", "S24e/typed", NULL), 1);
    ASSERT_EQ(lrp_ts_s24_edge_n("usebrl.useTyped", NULL, "S24e/typed_only", NULL), 1);
    PASS();
}

TEST(lrp_ts_s24f_sibling_keeps_importer) {
    ASSERT_EQ(lrp_ts_s24_edge_n("usebrl.useSibling", "brl.config.load", "S24f/sibling", NULL), 1);
    PASS();
}

// mutation-checked 2026-10-21: guard's index-module case removed -> S24g red (guessed edge 1)
TEST(lrp_ts_s24g_index_bare_call_not_guessed) {
    ASSERT_EQ(lrp_ts_s24_edge_n("brl.stray", "brl.index.config.reload", "S24g/bare_not_guessed",
                                NULL),
              0);
    PASS();
}

/* S22j-l: any binding of the name between the call and the helper shadows it; the
 * helper reads no name from the caller's blocks; JavaScript keeps today's links. */
// mutation-checked 2026-10-21: no ancestor binding shadows a helper ->
// S22j/destructured_param red (Svc.ping=1, want 0); the for-of assertion is not reached
TEST(lrp_ts_s22j_pattern_bindings_shadow) {
    ASSERT_EQ(lrp_ts_s12_into("j.spec.ts",
                              "import { Svc } from './svc';\n\n"
                              "describe('j', () => {\n" LRP_S22_MAKE_SERVICE(
                                  "    function makeService() {\n", "    }\n")
                              "    const run = ({ makeService }: { makeService: any }) => {\n"
                              "        makeService().service.ping();\n"
                              "    };\n"
                              "});\n",
                              "Svc.ping", "S22j/destructured_param"),
              0);
    ASSERT_EQ(lrp_ts_s12_into("j2.spec.ts",
                              "import { Svc } from './svc';\n\n"
                              "describe('j', () => {\n" LRP_S22_MAKE_SERVICE(
                                  "    function makeService() {\n", "    }\n")
                              "    it('x', () => {\n"
                              "        for (const makeService of makers) {\n"
                              "            makeService().service.ping();\n"
                              "        }\n"
                              "    });\n});\n",
                              "Svc.ping", "S22j/for_of_variable"),
              0);
    PASS();
}

// mutation-checked 2026-10-21: inference over the call site's scope again ->
// S22k/not_callers_repo red, message names the caller's class (Decoy.ping=1, want 0)
TEST(lrp_ts_s22k_helper_reads_no_caller_name) {
    ASSERT_EQ(lrp_ts_s12_into("k.spec.ts",
                              "import { Decoy, Svc } from './svc';\n\n"
                              "describe('k', () => {\n"
                              "    let repo: Svc;\n"
                              "    const getRepo = () => repo;\n"
                              "    describe('inner', () => {\n"
                              "        let repo: Decoy;\n"
                              "        it('x', () => { getRepo().ping(); });\n"
                              "    });\n});\n",
                              "Decoy.ping", "S22k/not_callers_repo"),
              0);
    PASS();
}

// mutation-checked 2026-10-21: JavaScript gate dropped -> S22l/js_unchanged red
// (Svc.ping=1, want 0)
/* S22m: a file-level name never answers for one an enclosing describe() declares. */
// mutation-checked 2026-10-21: enclosing names not seeded as unknown -> S22m/not_file_repo red,
// message names the file-level class (Svc.ping=1, want 0)
TEST(lrp_ts_s22m_file_name_not_enclosing) {
    ASSERT_EQ(lrp_ts_s12_into("m.spec.ts",
                              "import { Decoy, Svc } from './svc';\n\n"
                              "let repo: Svc;\n"
                              "describe('m', () => {\n"
                              "    let repo: Decoy;\n"
                              "    const getRepo = () => repo;\n"
                              "    it('x', () => { getRepo().ping(); });\n"
                              "});\n",
                              "Svc.ping", "S22m/not_file_repo"),
              0);
    PASS();
}

TEST(lrp_ts_s22l_javascript_unchanged) {
    ASSERT_EQ(lrp_ts_s12_into("l.spec.js",
                              "import { Svc } from './svc';\n\n"
                              "describe('l', () => {\n"
                              "    function makeService() {\n"
                              "        const service = new Svc();\n"
                              "        return { service };\n"
                              "    }\n"
                              "    it('x', () => {\n"
                              "        const h = makeService();\n"
                              "        h.service.ping();\n"
                              "    });\n});\n",
                              "Svc.ping", "S22l/js_unchanged"),
              0);
    PASS();
}

TEST(lrp_ts_s11l_parallel_resolver) {
    ASSERT_EQ(lrp_ts_s11_exact_n("import { NotFoundException } from '@nestjs/common';\n\n"
                                 "export function run(): never {\n"
                                 "    throw new NotFoundException('missing');\n}\n",
                                 "NotFoundException", "S11l/parallel_package_new", 60),
              0);
    ASSERT_EQ(lrp_ts_s11_exact_n("import { helper } from './project';\n\n"
                                 "export function run(): number { return helper(); }\n",
                                 "helper", "S11l/parallel_project_import", 60),
              1);
    ASSERT_EQ(lrp_ts_s11_exact_n("import { helper } from './project';\n\n"
                                 "export function run(): void {\n"
                                 "    describe('suite', () => { helper(); });\n}\n",
                                 "describe", "S11l/parallel_jest_global", 60),
              0);
    PASS();
}



/* ══════════════════════════════════════════════════════════════════════
 * ─── GROUP 7: JAVA (lsp_cross NOT WIRED) ─────────────────────────────
 * ══════════════════════════════════════════════════════════════════════
 * cbm_run_java_lsp_cross EXISTS (java_lsp.h) but cbm_pxc_has_cross_lsp
 * returns false for CBM_LANG_JAVA.
 * S1 (plain call via Util.method()): GREEN via name-based resolver.
 * S2–S8: RED until cbm_pxc_has_cross_lsp is updated.
 *
 * ROOT CAUSE: pass_lsp_cross.c cbm_pxc_has_cross_lsp() missing CBM_LANG_JAVA.
 * FIX LOCATION: src/pipeline/pass_lsp_cross.c line ~280.
 */

/* S1 — Java cross-file plain method call (same package). */
TEST(lrp_java_s1_crossfile_call) {
    static const LRP_File f[] = {
        {"Util.java",
         "package app;\n\nclass Util {\n    static int square(int x) { return x * x; }\n}\n"},
        {"Main.java",
         "package app;\n\nclass Main {\n    int run(int n) { return Util.square(n); }\n}\n"}};
    /* GREEN: Util.square is resolved by the name-based resolver (class.method name match). */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "java/S1/crossfile_call", 1));
    PASS();
}

/* S2 — Java method dispatch on instance (receiver type from field). */
TEST(lrp_java_s2_method_dispatch) {
    static const LRP_File f[] = {
        {"Counter.java",
         "package app;\n\nclass Counter {\n    private int n = 0;\n"
         "    public void inc() { n++; }\n    public int value() { return n; }\n}\n"},
        {"Runner.java", "package app;\n\nclass Runner {\n"
                        "    public int run() {\n        Counter c = new Counter();\n"
                        "        c.inc();\n        return c.value();\n    }\n}\n"}};
    /* RED: c.inc() / c.value() on Counter — without java_lsp_cross the
     * receiver type (Counter) is not known; the name-based resolver may find
     * "inc" and "value" by name, but won't guarantee the correct attribution.
     * Assert the correct outcome (CALLS >= 1). Fails until lsp_cross wired. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "java/S2/method_dispatch", 0));
    PASS();
}

/* S3 — Java constructor call (new T()). */
TEST(lrp_java_s3_constructor) {
    static const LRP_File f[] = {
        {"Widget.java", "package app;\n\nclass Widget {\n    private String name;\n"
                        "    public Widget(String name) { this.name = name; }\n"
                        "    public String label() { return name; }\n}\n"},
        {"Factory.java", "package app;\n\nclass Factory {\n"
                         "    public Widget make(String name) { return new Widget(name); }\n}\n"}};
    /* REAL BUG: `new Widget(name)` yields NO CALLS edge (diagnostics: calls=0,
     * DEFINES_METHOD=3 present).  ROOT CAUSE: java_call_types (lang_specs.c) is
     * {"method_invocation"} only — it does NOT include
     * "object_creation_expression", so a Java `new T()` is never even extracted as
     * a call.  Add object_creation_expression to java_call_types (+ route to the
     * constructor) to fix. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "java/S3/constructor", 0));
    PASS();
}

/* S4 — Java static method call (Class.staticMethod). */
TEST(lrp_java_s4_static_method) {
    static const LRP_File f[] = {
        {"MathUtil.java", "package app;\n\nclass MathUtil {\n"
                          "    public static int clamp(int v, int lo, int hi) {\n"
                          "        return v < lo ? lo : v > hi ? hi : v;\n    }\n}\n"},
        {"App.java", "package app;\n\nclass App {\n"
                     "    public int run(int n) { return MathUtil.clamp(n, 0, 100); }\n}\n"}};
    /* Uncertain: MathUtil.clamp — the name resolver may find "clamp" via name match.
     * Assert CALLS >= 1; may be GREEN even without lsp_cross if name is unique. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "java/S4/static_method", 0));
    PASS();
}

/* S5 — Java chained method call. */
TEST(lrp_java_s5_chained) {
    static const LRP_File f[] = {
        {"Builder.java", "package app;\n\nimport java.util.ArrayList;\nimport java.util.List;\n\n"
                         "class Builder {\n    private List<Integer> items = new ArrayList<>();\n"
                         "    public Builder add(int x) { items.add(x); return this; }\n"
                         "    public List<Integer> build() { return items; }\n}\n"},
        {"Main.java", "package app;\n\nimport java.util.List;\n\n"
                      "class Main {\n    public List<Integer> run() {\n"
                      "        return new Builder().add(1).add(2).build();\n    }\n}\n"}};
    /* RED: chained calls new Builder().add(1).add(2).build() require type tracking.
     * Without lsp_cross the intermediate types are unknown. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "java/S5/chained", 0));
    PASS();
}

/* S6 — Java inherited method call (subclass calls base method). */
TEST(lrp_java_s6_inherited_method) {
    static const LRP_File f[] = {{"Animal.java", "package zoo;\n\nclass Animal {\n    public "
                                                 "String describe() { return \"animal\"; }\n}\n"},
                                 {"Dog.java",
                                  "package zoo;\n\nclass Dog extends Animal {\n"
                                  "    public String run() { return describe(); }\n}\n"}};
    /* Uncertain: describe() in Dog.run() — the name-based resolver may find it
     * if "describe" is unique in the project.  Assert CALLS >= 1. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "java/S6/inherited_method", 0));
    PASS();
}

/* S7 — Java generic method call. */
TEST(lrp_java_s7_generic) {
    static const LRP_File f[] = {
        {"Util.java", "package app;\n\nimport java.util.List;\n\n"
                      "class Util {\n    public static <T> T first(List<T> list) {\n"
                      "        return list.isEmpty() ? null : list.get(0);\n    }\n}\n"},
        {"App.java", "package app;\n\nimport java.util.List;\nimport java.util.ArrayList;\n\n"
                     "class App {\n    public String run() {\n"
                     "        List<String> xs = new ArrayList<>();\n"
                     "        xs.add(\"hello\");\n        return Util.first(xs);\n    }\n}\n"}};
    /* Uncertain: Util.first is a generic static; name resolver may find it. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "java/S7/generic", 0));
    PASS();
}

/* S8 — Java field-type-hint (this.field.method()). */
TEST(lrp_java_s8_field_type_hint) {
    static const LRP_File f[] = {
        {"Logger.java", "package app;\n\nclass Logger {\n"
                        "    public void log(String msg) { System.out.println(msg); }\n}\n"},
        {"Service.java",
         "package app;\n\nclass Service {\n    private Logger logger = new Logger();\n"
         "    public void run(String msg) { logger.log(msg); }\n}\n"}};
    /* RED: logger.log() — without lsp_cross the receiver type Logger is not
     * tracked from the field declaration across to the call site. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "java/S8/field_type_hint", 0));
    PASS();
}

/* ══════════════════════════════════════════════════════════════════════
 * ─── GROUP 8: KOTLIN (lsp_cross NOT IMPLEMENTED) ─────────────────────
 * ══════════════════════════════════════════════════════════════════════
 * Kotlin has cbm_run_kotlin_lsp (per-file) but NO cbm_run_kotlin_lsp_cross.
 * The generic name-based resolver covers S1.  S2–S8 are RED.
 *
 * ROOT CAUSE: No cross-file LSP function exists for Kotlin; the per-file
 * cbm_run_kotlin_lsp is never invoked with cross-file project-wide defs.
 * FIX LOCATION: internal/cbm/lsp/kotlin_lsp.c — add cbm_run_kotlin_lsp_cross,
 * then wire it in pass_lsp_cross.c.
 */

/* S1 — Kotlin cross-file plain function call.
 * REAL BUG (the known Kotlin cross-LSP gap — keep RED): even a bare top-level
 * `double(n)` does not resolve cross-file → calls=0 (diagnostics: only DEFINES=4).
 * Kotlin has no cbm_run_kotlin_lsp_cross and the generic name resolver does not
 * link this Kotlin cross-file call.  Fix = add Kotlin cross-file LSP
 * (internal/cbm/lsp/kotlin_lsp.c) and wire it in pass_lsp_cross.c. */
TEST(lrp_kotlin_s1_crossfile_call) {
    static const LRP_File f[] = {{"Util.kt", "fun double(x: Int): Int = x * 2\n"},
                                 {"Main.kt", "fun run(n: Int): Int = double(n)\n"}};
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "kotlin/S1/crossfile_call", 1));
    PASS();
}

/* S2 — Kotlin method dispatch on typed receiver. */
TEST(lrp_kotlin_s2_method_dispatch) {
    static const LRP_File f[] = {
        {"Counter.kt", "class Counter {\n    private var n = 0\n"
                       "    fun inc() { n++ }\n    fun value(): Int = n\n}\n"},
        {"Runner.kt", "fun run(c: Counter): Int {\n    c.inc()\n    return c.value()\n}\n"}};
    /* RED: c.inc() / c.value() require knowing c: Counter and resolving
     * methods through the class definition in Counter.kt. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "kotlin/S2/method_dispatch", 0));
    PASS();
}

/* S3 — Kotlin constructor call. */
TEST(lrp_kotlin_s3_constructor) {
    static const LRP_File f[] = {
        {"Widget.kt", "class Widget(val name: String) {\n    fun label(): String = name\n}\n"},
        {"Main.kt", "fun make(name: String): Widget = Widget(name)\n"}};
    /* RED: Widget(name) is a constructor call; without cross-file LSP the type
     * Widget from Widget.kt is not in the per-file resolver scope. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "kotlin/S3/constructor", 0));
    PASS();
}

/* S4 — Kotlin companion-object static call. */
TEST(lrp_kotlin_s4_companion_static) {
    static const LRP_File f[] = {
        {"Config.kt",
         "class Config(val debug: Boolean) {\n"
         "    companion object {\n        fun default(): Config = Config(false)\n    }\n}\n"},
        {"App.kt", "fun run(): Config = Config.default()\n"}};
    /* RED: Config.default() is a companion-object call; requires cross-file type
     * knowledge of Config and its companion object. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "kotlin/S4/companion_static", 0));
    PASS();
}

/* S5 — Kotlin chained method call. */
TEST(lrp_kotlin_s5_chained) {
    static const LRP_File f[] = {
        {"Builder.kt", "class Builder {\n    private val items = mutableListOf<Int>()\n"
                       "    fun add(x: Int): Builder { items.add(x); return this }\n"
                       "    fun build(): List<Int> = items.toList()\n}\n"},
        {"Main.kt", "fun run(): List<Int> = Builder().add(1).add(2).build()\n"}};
    /* RED: Builder() → add() → build() chain requires type tracking across files. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "kotlin/S5/chained", 0));
    PASS();
}

/* S6 — Kotlin inherited method call (open class). */
TEST(lrp_kotlin_s6_inherited_method) {
    static const LRP_File f[] = {
        {"Base.kt", "open class Base {\n    open fun describe(): String = \"base\"\n}\n"},
        {"Child.kt", "class Child : Base() {\n    fun run(): String = describe()\n}\n"}};
    /* RED: describe() in Child.run() requires knowing Child extends Base.
     * Kotlin extraction bug (`:` supertype not parsed) compounds this. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "kotlin/S6/inherited_method", 0));
    PASS();
}

/* S7 — Kotlin generic function call. */
TEST(lrp_kotlin_s7_generic) {
    static const LRP_File f[] = {
        {"Algo.kt", "fun <T : Comparable<T>> maxOf(a: T, b: T): T = if (a > b) a else b\n"},
        {"Main.kt", "fun run(a: Int, b: Int): Int = maxOf(a, b)\n"}};
    /* Uncertain: maxOf is a top-level generic function; name resolver may find
     * it.  Assert CALLS >= 1; may be GREEN via name resolver. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "kotlin/S7/generic", 0));
    PASS();
}

/* S8 — Kotlin field-type-hint (this.field.method()). */
TEST(lrp_kotlin_s8_field_type_hint) {
    static const LRP_File f[] = {
        {"Logger.kt", "class Logger {\n    fun log(msg: String): Unit { println(msg) }\n}\n"},
        {"Service.kt", "class Service {\n    private val logger = Logger()\n"
                       "    fun run(msg: String) { logger.log(msg) }\n}\n"}};
    /* RED: logger.log() — without cross-file LSP the type of logger (Logger)
     * is not known; name resolver may find "log" by name alone. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "kotlin/S8/field_type_hint", 0));
    PASS();
}

/* ══════════════════════════════════════════════════════════════════════
 * ─── GROUP 9: C# (lsp_cross NOT WIRED) ───────────────────────────────
 * ══════════════════════════════════════════════════════════════════════
 * cbm_run_cs_lsp_cross EXISTS (cs_lsp.c) and the CBMCrossLspRegistries
 * struct even has a `cs` field — but cbm_pxc_has_cross_lsp returns false
 * for CBM_LANG_CSHARP.  The cross-LSP pass is never invoked for C# files.
 *
 * ROOT CAUSE: pass_lsp_cross.c cbm_pxc_has_cross_lsp() missing CBM_LANG_CSHARP.
 * FIX LOCATION: src/pipeline/pass_lsp_cross.c line ~280.
 * NOTE: CBMCrossLspRegistries.cs is already defined and cbm_pxc_registry_for_lang
 * handles CSHARP — so the fix is a 1-line addition to cbm_pxc_has_cross_lsp().
 */

/* S1 — C# cross-file plain static call. */
TEST(lrp_csharp_s1_crossfile_call) {
    static const LRP_File f[] = {
        {"Util.cs", "namespace App {\n    class Util {\n"
                    "        public static int Square(int x) { return x * x; }\n    }\n}\n"},
        {"Main.cs", "namespace App {\n    class Main {\n"
                    "        public int Run(int n) { return Util.Square(n); }\n    }\n}\n"}};
    /* GREEN: Util.Square found by name-based resolver (class.method pattern). */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "csharp/S1/crossfile_call", 1));
    PASS();
}

/* S2 — C# method dispatch on typed instance. */
TEST(lrp_csharp_s2_method_dispatch) {
    static const LRP_File f[] = {
        {"Counter.cs", "namespace App {\n    class Counter {\n        private int n = 0;\n"
                       "        public void Inc() { n++; }\n        public int Value() { return n; "
                       "}\n    }\n}\n"},
        {"Runner.cs",
         "namespace App {\n    class Runner {\n"
         "        public int Run() {\n            var c = new Counter();\n"
         "            c.Inc();\n            return c.Value();\n        }\n    }\n}\n"}};
    /* RED: c.Inc() / c.Value() on Counter — without cs_lsp_cross the receiver
     * type Counter is not tracked from new Counter() to the call site. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "csharp/S2/method_dispatch", 0));
    PASS();
}

/* S3 — C# constructor call (new T()). */
TEST(lrp_csharp_s3_constructor) {
    static const LRP_File f[] = {
        {"Widget.cs", "namespace App {\n    class Widget {\n        public string Name;\n"
                      "        public Widget(string name) { Name = name; }\n"
                      "        public string Label() { return Name; }\n    }\n}\n"},
        {"Factory.cs",
         "namespace App {\n    class Factory {\n"
         "        public Widget Make(string name) { return new Widget(name); }\n    }\n}\n"}};
    /* REAL BUG: `new Widget(name)` yields NO CALLS edge (diagnostics: calls=0,
     * DEFINES_METHOD=3 present).  ROOT CAUSE: cs_call_types (lang_specs.c) is
     * {"invocation_expression"} only — it omits "object_creation_expression", so a
     * C# `new T()` is never extracted as a call.  (All other C# scenarios
     * S2/S4–S8 unexpectedly PASS, confirming C# resolution itself works; only the
     * constructor extraction is missing.) */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "csharp/S3/constructor", 0));
    PASS();
}

/* S4 — C# static method call. */
TEST(lrp_csharp_s4_static_method) {
    static const LRP_File f[] = {
        {"MathHelper.cs",
         "namespace App {\n    class MathHelper {\n"
         "        public static int Clamp(int v, int lo, int hi) {\n"
         "            return v < lo ? lo : v > hi ? hi : v;\n        }\n    }\n}\n"},
        {"App.cs",
         "namespace App {\n    class AppEntry {\n"
         "        public int Run(int n) { return MathHelper.Clamp(n, 0, 100); }\n    }\n}\n"}};
    /* Uncertain: MathHelper.Clamp — name resolver may find "Clamp" if unique. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "csharp/S4/static_method", 0));
    PASS();
}

/* S5 — C# chained method call. */
TEST(lrp_csharp_s5_chained) {
    static const LRP_File f[] = {
        {"Builder.cs", "namespace App {\n    using System.Collections.Generic;\n"
                       "    class Builder {\n        private List<int> items = new List<int>();\n"
                       "        public Builder Add(int x) { items.Add(x); return this; }\n"
                       "        public List<int> Build() { return items; }\n    }\n}\n"},
        {"Main.cs",
         "namespace App {\n    using System.Collections.Generic;\n"
         "    class Main {\n        public List<int> Run() {\n"
         "            return new Builder().Add(1).Add(2).Build();\n        }\n    }\n}\n"}};
    /* RED: chained calls new Builder().Add(1).Add(2).Build() — type tracking needed. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "csharp/S5/chained", 0));
    PASS();
}

/* S6 — C# inherited method call. */
TEST(lrp_csharp_s6_inherited_method) {
    static const LRP_File f[] = {
        {"Base.cs", "namespace App {\n    class Base {\n"
                    "        public virtual string Describe() { return \"base\"; }\n    }\n}\n"},
        {"Child.cs", "namespace App {\n    class Child : Base {\n"
                     "        public string Run() { return Describe(); }\n    }\n}\n"}};
    /* Uncertain: Describe() in Child.Run() — name resolver may find it if unique. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "csharp/S6/inherited_method", 0));
    PASS();
}

/* S7 — C# generic method call. */
TEST(lrp_csharp_s7_generic) {
    static const LRP_File f[] = {
        {"Container.cs",
         "namespace App {\n    using System.Collections.Generic;\n"
         "    class Container {\n"
         "        public static T First<T>(List<T> xs) {\n"
         "            return xs.Count > 0 ? xs[0] : default;\n        }\n    }\n}\n"},
        {"App.cs", "namespace App {\n    using System.Collections.Generic;\n"
                   "    class AppEntry {\n"
                   "        public string Run() {\n"
                   "            var xs = new List<string> { \"hello\" };\n"
                   "            return Container.First(xs);\n        }\n    }\n}\n"}};
    /* Uncertain: Container.First is a static generic method. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "csharp/S7/generic", 0));
    PASS();
}

/* S8 — C# field-type-hint (this.field.method()). */
TEST(lrp_csharp_s8_field_type_hint) {
    static const LRP_File f[] = {
        {"Logger.cs", "namespace App {\n    class Logger {\n"
                      "        public void Log(string msg) { }\n    }\n}\n"},
        {"Service.cs", "namespace App {\n    class Service {\n"
                       "        private Logger logger = new Logger();\n"
                       "        public void Run(string msg) { logger.Log(msg); }\n    }\n}\n"}};
    /* RED: logger.Log() — without cs_lsp_cross the receiver type Logger is not
     * tracked from the field declaration. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "csharp/S8/field_type_hint", 0));
    PASS();
}

/* ══════════════════════════════════════════════════════════════════════
 * ─── BONUS: PHP (lsp_cross WIRED) ────────────────────────────────────
 * ══════════════════════════════════════════════════════════════════════
 * PHP has cbm_run_php_lsp_cross.  Key scenarios: $this->method(),
 * new T(), static T::method(), chaining.
 */

/* S1 — PHP cross-file function call. */
TEST(lrp_php_s1_crossfile_call) {
    static const LRP_File f[] = {
        {"util.php", "<?php\nfunction triple($x) { return $x * 3; }\n"},
        {"main.php", "<?php\nrequire_once 'util.php';\nfunction run($n) { return triple($n); }\n"}};
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "php/S1/crossfile_call", 1));
    PASS();
}

/* S2 — PHP method dispatch via $this (cross-file). */
TEST(lrp_php_s2_method_dispatch) {
    static const LRP_File f[] = {{"Counter.php",
                                  "<?php\nclass Counter {\n    private $n = 0;\n"
                                  "    public function inc() { $this->n++; }\n"
                                  "    public function value() { return $this->n; }\n}\n"},
                                 {"main.php", "<?php\nrequire_once 'Counter.php';\n"
                                              "function run() {\n    $c = new Counter();\n"
                                              "    $c->inc();\n    return $c->value();\n}\n"}};
    /* GREEN: php_lsp_cross tracks $c = new Counter() → type Counter;
     * resolves $c->inc() / $c->value(). */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "php/S2/method_dispatch", 1));
    PASS();
}

/* S3 — PHP constructor (new T()). */
TEST(lrp_php_s3_constructor) {
    static const LRP_File f[] = {
        {"Widget.php", "<?php\nclass Widget {\n    public $name;\n"
                       "    public function __construct($name) { $this->name = $name; }\n"
                       "    public function label() { return $this->name; }\n}\n"},
        {"factory.php", "<?php\nrequire_once 'Widget.php';\n"
                        "function make($name) { return new Widget($name); }\n"}};
    /* REAL BUG: `new Widget($name)` yields NO CALLS edge (diagnostics: calls=0,
     * DEFINES_METHOD=2 present).  ROOT CAUSE: php_call_types (lang_specs.c) is
     * {member_call_expression, scoped_call_expression, function_call_expression,
     * nullsafe_member_call_expression} — it omits "object_creation_expression",
     * so a PHP `new T()` is never extracted as a call.  (php/S2 method-dispatch via
     * `new Counter()` + $c->inc() passes because the METHOD calls resolve; only the
     * constructor invocation itself is unmodeled.) */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "php/S3/constructor", 1));
    PASS();
}

/* S4 — PHP static method call (Class::method). */
TEST(lrp_php_s4_static_method) {
    static const LRP_File f[] = {
        {"Config.php",
         "<?php\nclass Config {\n    public static function version() { return '1.0'; }\n}\n"},
        {"app.php", "<?php\nrequire_once 'Config.php';\n"
                    "function run() { return Config::version(); }\n"}};
    /* GREEN: Config::version() — php_lsp_cross resolves static method call. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "php/S4/static_method", 1));
    PASS();
}

/* S5 — PHP chained method call. */
TEST(lrp_php_s5_chained) {
    static const LRP_File f[] = {
        {"Builder.php", "<?php\nclass Builder {\n    private $items = [];\n"
                        "    public function add($x) { $this->items[] = $x; return $this; }\n"
                        "    public function build() { return $this->items; }\n}\n"},
        {"main.php", "<?php\nrequire_once 'Builder.php';\n"
                     "function run() { return (new Builder())->add(1)->add(2)->build(); }\n"}};
    /* GREEN: (new Builder())->add()->add()->build() — php_lsp_cross tracks
     * self-returning methods (return $this). */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "php/S5/chained", 1));
    PASS();
}

/* S6 — PHP inherited method call. */
TEST(lrp_php_s6_inherited_method) {
    static const LRP_File f[] = {
        {"Base.php", "<?php\nclass Base {\n    public function describe() { return 'base'; }\n}\n"},
        {"Child.php", "<?php\nrequire_once 'Base.php';\nclass Child extends Base {\n"
                      "    public function run() { return $this->describe(); }\n}\n"}};
    /* Uncertain: $this->describe() in Child::run() — php_lsp_cross must see
     * Child extends Base.  PHP extraction bug (base_classes not populated)
     * may block this end-to-end.  Assert CALLS >= 1. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "php/S6/inherited_method", 0));
    PASS();
}

/* S7 — PHP interface method call (type-hinted parameter). */
TEST(lrp_php_s7_interface_call) {
    static const LRP_File f[] = {
        {"LoggerInterface.php",
         "<?php\ninterface LoggerInterface {\n    public function log($msg);\n}\n"},
        {"FileLogger.php",
         "<?php\nrequire_once 'LoggerInterface.php';\n"
         "class FileLogger implements LoggerInterface {\n"
         "    public function log($msg) { file_put_contents('/tmp/log', $msg); }\n}\n"},
        {"Service.php", "<?php\nrequire_once 'LoggerInterface.php';\n"
                        "class Service {\n    private $logger;\n"
                        "    public function __construct(LoggerInterface $logger) {\n"
                        "        $this->logger = $logger;\n    }\n"
                        "    public function run($msg) { $this->logger->log($msg); }\n}\n"}};
    /* GREEN: $this->logger is type-hinted as LoggerInterface; php_lsp_cross
     * resolves $this->logger->log() to LoggerInterface::log. */
    ASSERT_TRUE(lrp_assert_calls(f, 3, 1, "php/S7/interface_call", 1));
    PASS();
}

/* S8 — PHP field-type-hint (property with docblock type). */
TEST(lrp_php_s8_field_type_hint) {
    static const LRP_File f[] = {
        {"Mailer.php",
         "<?php\nclass Mailer {\n    public function send($to, $body) { return true; }\n}\n"},
        {"Notifier.php", "<?php\nrequire_once 'Mailer.php';\n"
                         "class Notifier {\n    /** @var Mailer */\n    private $mailer;\n"
                         "    public function __construct(Mailer $mailer) {\n"
                         "        $this->mailer = $mailer;\n    }\n"
                         "    public function notify($to, $msg) {\n"
                         "        $this->mailer->send($to, $msg);\n    }\n}\n"}};
    /* GREEN: $this->mailer is type-hinted as Mailer in constructor parameter;
     * php_lsp_cross resolves $this->mailer->send() to Mailer::send. */
    ASSERT_TRUE(lrp_assert_calls(f, 2, 1, "php/S8/field_type_hint", 1));
    PASS();
}

/* ══════════════════════════════════════════════════════════════════════
 * ─── BONUS: USAGE-EDGE PROBES (type references, not calls) ───────────
 * ══════════════════════════════════════════════════════════════════════
 * USAGE edges are created for non-call type references. Constructor syntax is
 * a CALLS relationship; typed-parameter scenarios remain USAGE.
 */

/* Go: struct literal usage of a cross-file type. */
TEST(lrp_go_usage_struct_literal) {
    static const LRP_File f[] = {
        {"types.go", "package app\n\ntype Config struct{ Port int }\n"},
        {"main.go", "package app\n\nfunc Make() Config { return Config{Port: 8080} }\n"}};
    LRP_Proj lp;
    int n = lrp_usage(&lp, f, 2);
    /* GREEN: USAGE edge from Make to Config type (struct literal). */
    if (n < 1) {
        fprintf(stderr, "  [LRP] go/USAGE/struct_literal n=%d expected>=1\n", n);
    }
    ASSERT_TRUE(n >= 1);
    PASS();
}

/* TypeScript: exact imported type reference as parameter annotation. */
TEST(lrp_ts_usage_type_param) {
    static const LRP_File f[] = {
        {"types.ts", "export interface Config { timeout: number; }\n"},
        {"main.ts", "import { Config } from './types';\n\n"
                    "export function run(cfg: Config): number { return cfg.timeout; }\n"}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 2);
    int exact = store ? lrp_exact_edge_by_name(store, lp.project, "USAGE", "run", "Config") : -1;
    lrp_cleanup(&lp, store);
    ASSERT_EQ(exact, 1);
    PASS();
}

static int lrp_ts_imported_type_with_decoy(const char *main_filename) {
    LRP_File files[] = {
        {"a/types.ts", "export interface Config { selected: number; }\n"},
        {"b/types.ts", "export interface Config { decoy: string; }\n"},
        {main_filename, "import type { Config } from './a/types';\n"
                        "export function choose(cfg: Config): number { return cfg.selected; }\n"},
    };
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, files, 3);
    int exact = store ? lrp_exact_edge_by_qn_suffix(store, lp.project, "USAGE", "main.choose",
                                                    "a.types.Config")
                      : -1;
    int decoy = store ? lrp_exact_edge_by_qn_suffix(store, lp.project, "USAGE", "main.choose",
                                                    "b.types.Config")
                      : -1;
    lrp_cleanup(&lp, store);
    return exact == 1 && decoy == 0;
}

/* A duplicate type name must not let unique-name fallback hide import identity. */
TEST(lrp_ts_usage_import_type_with_decoy) {
    ASSERT_TRUE(lrp_ts_imported_type_with_decoy("main.ts"));
    PASS();
}

TEST(lrp_tsx_usage_import_type_with_decoy) {
    ASSERT_TRUE(lrp_ts_imported_type_with_decoy("main.tsx"));
    PASS();
}

/* Python: ClassName() with a user __init__ is an exact CALLS edge to that
 * method. The Class node no longer receives the instantiation edge. */
TEST(lrp_python_usage_instantiation) {
    static const LRP_File f[] = {
        {"model.py", "class User:\n    def __init__(self, name):\n        self.name = name\n"},
        {"main.py", "from .model import User\n\n\ndef create(name):\n    return User(name)\n"}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 2);
    int exact = store ? lrp_exact_calls_by_name(store, lp.project, "create", "__init__") : -1;
    int class_edge = store ? lrp_exact_calls_by_name(store, lp.project, "create", "User") : -1;
    lrp_cleanup(&lp, store);
    ASSERT_EQ(exact, 1);
    ASSERT_EQ(class_edge, 0);
    PASS();
}

/* Python same-file subclasses in the graph: ClassName() binds only to an
 * __init__ the class declares itself. B(A) declares none, so make_b keeps
 * its CALLS edge on the class B and the inherited A.__init__ gets none.
 * C(A) declares its own __init__, so make_c calls C.__init__, not C and not
 * the inherited A.__init__. */
TEST(lrp_python_subclass_constructor_own_init_only) {
    static const LRP_File f[] = {{"main.py", "class A:\n"
                                             "    def __init__(self):\n"
                                             "        self.ready = True\n"
                                             "\n"
                                             "class B(A):\n"
                                             "    def go(self):\n"
                                             "        return 1\n"
                                             "\n"
                                             "class C(A):\n"
                                             "    def __init__(self):\n"
                                             "        self.ready = False\n"
                                             "\n"
                                             "def make_b():\n"
                                             "    return B()\n"
                                             "\n"
                                             "def make_c():\n"
                                             "    return C()\n"}};
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, f, 1);
    const char *p = store ? lp.project : NULL;
    int b_class = lrp_exact_edge_by_qn_suffix(store, p, "CALLS", "main.make_b", "main.B");
    int b_base_init =
        lrp_exact_edge_by_qn_suffix(store, p, "CALLS", "main.make_b", "main.A.__init__");
    int c_own_init =
        lrp_exact_edge_by_qn_suffix(store, p, "CALLS", "main.make_c", "main.C.__init__");
    int c_class = lrp_exact_edge_by_qn_suffix(store, p, "CALLS", "main.make_c", "main.C");
    int c_base_init =
        lrp_exact_edge_by_qn_suffix(store, p, "CALLS", "main.make_c", "main.A.__init__");
    lrp_cleanup(&lp, store);
    ASSERT_EQ(b_class, 1);
    ASSERT_EQ(b_base_init, 0);
    ASSERT_EQ(c_own_init, 1);
    ASSERT_EQ(c_class, 0);
    ASSERT_EQ(c_base_init, 0);
    PASS();
}

/* ── Ruby: cross-file through the prebuilt project registry ──────────
 * Rails/Zeitwerk code names classes in other files with no require, and a
 * class may be reopened in a third file. Both edges must come out of the
 * Ruby resolver (ruby_* strategy), not the name-based one. */
TEST(lrp_ruby_cross_file_zeitwerk) {
    const LRP_File files[] = {
        {"app/widget.rb", "class Widget\n"
                          "  def run\n"
                          "    h = Helper.new\n"
                          "    h.assist\n"
                          "    h.extra_step\n"
                          "  end\n"
                          "end\n"},
        {"app/helper.rb", "class Helper\n"
                          "  def assist\n"
                          "    1\n"
                          "  end\n"
                          "end\n"},
        {"lib/helper_ext.rb", "class Helper\n"
                              "  def extra_step\n"
                              "    2\n"
                              "  end\n"
                              "end\n"},
    };
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, files, 3);
    int assist = lrp_exact_calls_by_name(store, lp.project, "run", "assist");
    int extra = lrp_exact_calls_by_name(store, lp.project, "run", "extra_step");
    int typed = lrp_count_calls_with_strategy(store, lp.project, "ruby_method_typed");
    if (assist < 1 || extra < 1 || typed < 2) {
        fprintf(stderr, "  [LRP] ruby cross-file FAIL assist=%d extra_step=%d typed_edges=%d\n",
                assist, extra, typed);
        lrp_diag(store, lp.project, "ruby cross-file");
        cbm_edge_t *edges = NULL;
        int n = 0;
        if (store &&
            cbm_store_find_edges_by_type(store, lp.project, "CALLS", &edges, &n) == CBM_STORE_OK) {
            for (int i = 0; i < n; i++)
                fprintf(stderr, "    [LRP] CALLS %s\n",
                        edges[i].properties_json ? edges[i].properties_json : "(none)");
            cbm_store_free_edges(edges, n);
        }
    }
    lrp_cleanup(&lp, store);
    ASSERT_TRUE(assist >= 1);
    ASSERT_TRUE(extra >= 1);
    ASSERT_TRUE(typed >= 2);
    PASS();
}

/* ── Ruby: singleton side and cross-file mixins, through real extraction ──
 * The hand-built-def rows pass the singleton flag and mixin macros in
 * themselves; this one has the extractor produce them. `Child.run` is a
 * `def self.run`, `Child.new.run` is Base's instance `run`, and `Widget`
 * includes a module that overrides Base#greet, all from a caller in a fifth
 * file. */
TEST(lrp_ruby_cross_file_singleton_and_mixin) {
    const LRP_File files[] = {
        {"app/base.rb", "class Base\n  def run\n    1\n  end\n  def greet\n    2\n  end\nend\n"},
        {"app/overrides.rb", "module Overrides\n  def greet\n    3\n  end\nend\n"},
        {"app/child.rb", "class Child < Base\n  def self.run\n    4\n  end\nend\n"},
        {"app/widget.rb", "class Widget < Base\n  include Overrides\nend\n"},
        {"app/caller.rb", "class Caller\n"
                          "  def go\n"
                          "    Child.new.run\n"
                          "    Child.run\n"
                          "    Widget.new.greet\n"
                          "  end\n"
                          "end\n"},
    };
    LRP_Proj lp;
    cbm_store_t *store = lrp_index(&lp, files, 5);
    const char *p = store ? lp.project : NULL;
    int inst = lrp_exact_edge_by_qn_suffix(store, p, "CALLS", "caller.Caller.go", "base.Base.run");
    int klass =
        lrp_exact_edge_by_qn_suffix(store, p, "CALLS", "caller.Caller.go", "child.Child.run");
    int mixin = lrp_exact_edge_by_qn_suffix(store, p, "CALLS", "caller.Caller.go",
                                            "overrides.Overrides.greet");
    int base_greet =
        lrp_exact_edge_by_qn_suffix(store, p, "CALLS", "caller.Caller.go", "base.Base.greet");
    if (inst != 1 || klass != 1 || mixin != 1 || base_greet != 0)
        fprintf(stderr, "  [LRP] ruby singleton/mixin FAIL instance=%d class=%d mixin=%d base=%d\n",
                inst, klass, mixin, base_greet);
    lrp_cleanup(&lp, store);
    ASSERT_EQ(inst, 1);
    ASSERT_EQ(klass, 1);
    ASSERT_EQ(mixin, 1);
    ASSERT_EQ(base_greet, 0);
    PASS();
}

/* ══════════════════════════════════════════════════════════════════════
 * SUITE registration
 * ══════════════════════════════════════════════════════════════════════ */

SUITE(lsp_resolution_probe) {

    /* ── Go (lsp_cross WIRED) — all 8 scenarios GREEN ── */
    RUN_TEST(lrp_go_s1_crossfile_call);
    RUN_TEST(lrp_go_s2_method_dispatch);
    RUN_TEST(lrp_go_s3_constructor);
    RUN_TEST(lrp_go_s4_static_call);
    RUN_TEST(lrp_go_s5_chained_call);
    RUN_TEST(lrp_go_s6_inherited_method);
    RUN_TEST(lrp_go_s7_generic_call);
    RUN_TEST(lrp_go_s8_field_type_hint);

    /* ── C (lsp_cross WIRED) — S1/S3/S5–S8 GREEN, S2/S4/S7 uncertain ── */
    RUN_TEST(lrp_c_s1_crossfile_call);
    RUN_TEST(lrp_c_s2_funcptr_in_struct);
    RUN_TEST(lrp_c_s3_constructor);
    RUN_TEST(lrp_c_s4_static_local);
    RUN_TEST(lrp_c_s5_chained_deref);
    RUN_TEST(lrp_c_s6_base_method);
    RUN_TEST(lrp_c_s7_generic_callback);
    RUN_TEST(lrp_c_s8_field_call);

    /* ── C++ (lsp_cross WIRED) — GREEN expected; virtual/template uncertain ── */
    RUN_TEST(lrp_cpp_s1_crossfile_call);
    RUN_TEST(lrp_cpp_s2_method_dispatch);
    RUN_TEST(lrp_cpp_s3_constructor);
    RUN_TEST(lrp_cpp_s4_static_method);
    RUN_TEST(lrp_cpp_s5_chained);
    RUN_TEST(lrp_cpp_s6_virtual_inherited);
    RUN_TEST(lrp_cpp_s7_template);
    RUN_TEST(lrp_cpp_s8_field_call);

    /* ── Rust (lsp_cross NOT WIRED) — S1 GREEN, S2–S8 RED reproductions ── */
    RUN_TEST(lrp_rust_s1_crossfile_call);
    RUN_TEST(lrp_rust_s2_method_dispatch);
    RUN_TEST(lrp_rust_s3_constructor);
    RUN_TEST(lrp_rust_s4_static_method);
    RUN_TEST(lrp_rust_s5_chained);
    RUN_TEST(lrp_rust_s6_trait_method);
    RUN_TEST(lrp_rust_s7_generic);
    RUN_TEST(lrp_rust_s8_field_call);
    RUN_TEST(lrp_rust_crossfile_macro_hidden_call_carrier);

    /* ── Python (lsp_cross WIRED) — S1–S5,S7,S8 GREEN; S6 suppressed by the
     * weak-member guard (#1276), asserted == 0 until py_lsp_cross inherits ── */
    RUN_TEST(lrp_python_s1_crossfile_call);
    RUN_TEST(lrp_python_s2_method_dispatch);
    RUN_TEST(lrp_python_s3_constructor);
    RUN_TEST(lrp_python_s4_class_method);
    RUN_TEST(lrp_python_s5_chained);
    RUN_TEST(lrp_python_s6_inherited_method);
    RUN_TEST(lrp_python_s6b_inherited_method_typed_receiver);
    RUN_TEST(lrp_python_s7_annotated_call);
    RUN_TEST(lrp_python_s8_field_type_hint);
    RUN_TEST(lrp_python_crossfile_dunder_carrier);

    /* ── TypeScript (lsp_cross WIRED) — S1–S5,S7,S8 GREEN; S6 uncertain ── */
    RUN_TEST(lrp_ts_s1_crossfile_call);
    RUN_TEST(lrp_ts_s2_method_dispatch);
    RUN_TEST(lrp_ts_s3_constructor);
    RUN_TEST(lrp_ts_s4_static_method);
    RUN_TEST(lrp_ts_s5_chained);
    RUN_TEST(lrp_ts_s6_inherited_method);
    RUN_TEST(lrp_ts_s7_generic);
    RUN_TEST(lrp_ts_s8_field_type_hint);
    RUN_TEST(lrp_ts_s9a_direct_module_import);
    RUN_TEST(lrp_ts_s9b_barrel_reexport);
    RUN_TEST(lrp_ts_s10a_plain_member_call);
    RUN_TEST(lrp_ts_s10b_generic_member_call);
    RUN_TEST(lrp_ts_s10c_await_generic_call);
    RUN_TEST(lrp_ts_s10d_not_generic_call);
    RUN_TEST(lrp_ts_s10e_void_generic_call);
    RUN_TEST(lrp_ts_s10f_typeof_generic_call);
    RUN_TEST(lrp_ts_s10g_not_generic_free_function);
    RUN_TEST(lrp_ts_s10h_await_generic_result_typed);
    RUN_TEST(lrp_ts_s10i_not_generic_result_is_boolean);
    RUN_TEST(lrp_ts_s10j_generic_result_typed_control);
    RUN_TEST(lrp_ts_s11a_jest_global_describe);
    RUN_TEST(lrp_ts_s11b_js_global_constructor);
    RUN_TEST(lrp_ts_s11c_local_arrow);
    RUN_TEST(lrp_ts_s11d_package_import_bare_call);
    RUN_TEST(lrp_ts_s11e_package_import_constructor);
    RUN_TEST(lrp_ts_s11f_global_member_call);
    RUN_TEST(lrp_ts_s11g_package_import_decorator);
    RUN_TEST(lrp_ts_s11h_project_import_control);
    RUN_TEST(lrp_ts_s11i_same_module_control);
    RUN_TEST(lrp_ts_s11j_namespace_import_control);
    RUN_TEST(lrp_ts_s11k_script_file_control);
    RUN_TEST(lrp_ts_s11l_parallel_resolver);
    RUN_TEST(lrp_ts_s12a_jest_describe_scope);
    RUN_TEST(lrp_ts_s12b_top_level_statement);
    RUN_TEST(lrp_ts_s12c_top_level_arrow_function);
    RUN_TEST(lrp_ts_s12d_inner_declaration_shadows);
    RUN_TEST(lrp_ts_s13a_factory_destructured);
    RUN_TEST(lrp_ts_s13b_factory_member_access);
    RUN_TEST(lrp_ts_s13c_factory_field_keeps_its_type);
    RUN_TEST(lrp_ts_s13d_container_through_async_helper);
    RUN_TEST(lrp_ts_s13e_container_direct);
    RUN_TEST(lrp_ts_s13f_container_controls);
    RUN_TEST(lrp_ts_s14a_global_receiver_same_module);
    RUN_TEST(lrp_ts_s14b_module_receiver_control);
    RUN_TEST(lrp_ts_s14c_container_lookup_not_guessed);
    RUN_TEST(lrp_ts_s14d_bare_call_onto_method);
    RUN_TEST(lrp_ts_s14e_new_onto_enum_member);
    RUN_TEST(lrp_ts_s14f_parallel_resolver);
    RUN_TEST(lrp_ts_s14g_object_function_control);
    RUN_TEST(lrp_ts_s14h_object_function_caller);
    RUN_TEST(lrp_ts_s15a_typed_container_receiver);
    RUN_TEST(lrp_ts_s15b_helper_typed_receiver);
    RUN_TEST(lrp_ts_s15c_project_typed_receiver_control);
    RUN_TEST(lrp_ts_s15d_nested_helper_lookup);
    RUN_TEST(lrp_ts_s15e_nested_function_caller);
    RUN_TEST(lrp_ts_s15f_package_root_member_call);
    RUN_TEST(lrp_ts_s15g_free_root_member_call_control);
    RUN_TEST(lrp_ts_s15h_parallel_resolver);
    RUN_TEST(lrp_ts_s16a_method_arrow_helper);
    RUN_TEST(lrp_ts_s16b_method_function_helper);
    RUN_TEST(lrp_ts_s16c_helper_this_call);
    RUN_TEST(lrp_ts_s16d_arrow_field);
    RUN_TEST(lrp_ts_s16e_field_object_function);
    RUN_TEST(lrp_ts_s16f_nothing_credited_to_file);
    RUN_TEST(lrp_ts_s16g_parallel_resolver);
    RUN_TEST(lrp_ts_s16h_namespace_function);
    RUN_TEST(lrp_ts_s17a_same_class_member);
    RUN_TEST(lrp_ts_s17b_cross_file_member);
    RUN_TEST(lrp_ts_s17c_second_member);
    RUN_TEST(lrp_ts_s17d_member_is_caller);
    RUN_TEST(lrp_ts_s17e_shorthand_member);
    RUN_TEST(lrp_ts_s17f_no_decoy_edges);
    RUN_TEST(lrp_ts_s17g_parallel_resolver);
    RUN_TEST(lrp_ts_s17h_function_member);
    RUN_TEST(lrp_ts_s17i_member_this_is_object);
    RUN_TEST(lrp_ts_s17j_object_method_in_method);
    RUN_TEST(lrp_ts_s17k_generic_class_field);
    RUN_TEST(lrp_ts_s17l_javascript_field);
    RUN_TEST(lrp_ts_s18a_alias_member_same_file);
    RUN_TEST(lrp_ts_s18b_for_of_imported_array);
    RUN_TEST(lrp_ts_s18c_find_imported_array);
    RUN_TEST(lrp_ts_s18d_interface_members);
    RUN_TEST(lrp_ts_s18e_dispatch_to_implementations);
    RUN_TEST(lrp_ts_s18f_no_untyped_dispatch);
    RUN_TEST(lrp_ts_s18g_parallel_resolver);
    RUN_TEST(lrp_ts_s18h_value_typed_elsewhere);
    RUN_TEST(lrp_ts_s19a_package_typed_literal);
    RUN_TEST(lrp_ts_s19b_literal_never_merges);
    RUN_TEST(lrp_ts_s19c_namespace_alias);
    RUN_TEST(lrp_ts_s19d_parallel_resolver);
    RUN_TEST(lrp_ts_s19e_interface_stub_no_name_guess);
    RUN_TEST(lrp_ts_s19f_field_object_owner);
    RUN_TEST(lrp_ts_s19g_aliased_literal_import);
    RUN_TEST(lrp_ts_s19i_companion_literal);
    RUN_TEST(lrp_ts_s19k_companion_nested_key);
    RUN_TEST(lrp_ts_s19j_module_named_like_literal);
    RUN_TEST(lrp_ts_s20a_named_entries);
    RUN_TEST(lrp_ts_s20b_positional_entries);
    RUN_TEST(lrp_ts_s20c_duplicate_names);
    RUN_TEST(lrp_ts_s20d_calls_credited_to_element);
    RUN_TEST(lrp_ts_s20e_dispatch_reaches_every_element);
    RUN_TEST(lrp_ts_s20f_nested_function_no_dispatch);
    RUN_TEST(lrp_ts_s20g_service_named_entry);
    RUN_TEST(lrp_ts_s20h_javascript_keeps_plain_names);
    RUN_TEST(lrp_ts_s20i_local_arrow_never_guessed);
    RUN_TEST(lrp_ts_s20j_long_list_built_once);
    RUN_TEST(lrp_ts_s20k_label_named_entry);
    RUN_TEST(lrp_ts_s20l_as_const_satisfies);
    RUN_TEST(lrp_ts_s20m_quoted_key_unchanged);
    RUN_TEST(lrp_ts_s21a_untyped_list_apart_from_standalone);
    RUN_TEST(lrp_ts_s21b_untyped_object_named);
    RUN_TEST(lrp_ts_s21c_inside_function_unchanged);
    RUN_TEST(lrp_ts_s21d_type_named_unchanged);
    RUN_TEST(lrp_ts_s21e_default_export_unchanged);
    RUN_TEST(lrp_ts_s21f_export_assign_unchanged);
    RUN_TEST(lrp_ts_s21g_as_cast_named);
    RUN_TEST(lrp_ts_s21h_export_renamed_unchanged);
    RUN_TEST(lrp_ts_s21i_module_named_like_object);
    RUN_TEST(lrp_ts_s22a_nested_function_member_access);
    RUN_TEST(lrp_ts_s22b_nested_arrow_destructured);
    RUN_TEST(lrp_ts_s22c_arrow_returns_new);
    RUN_TEST(lrp_ts_s22d_top_level_arrow);
    RUN_TEST(lrp_ts_s22e_helper_returns_helper);
    RUN_TEST(lrp_ts_s22f_sibling_helpers_apart);
    RUN_TEST(lrp_ts_s22g_helper_declared_below);
    RUN_TEST(lrp_ts_s22h_helper_call_still_linked);
    RUN_TEST(lrp_ts_s22j_pattern_bindings_shadow);
    RUN_TEST(lrp_ts_s22k_helper_reads_no_caller_name);
    RUN_TEST(lrp_ts_s22l_javascript_unchanged);
    RUN_TEST(lrp_ts_s22m_file_name_not_enclosing);
    RUN_TEST(lrp_ts_s23a_intersection_member_same_block);
    RUN_TEST(lrp_ts_s23b_intersection_member_outer_let);
    RUN_TEST(lrp_ts_s23c_outer_class_let_control);
    RUN_TEST(lrp_ts_s24a_index_untyped_apart_from_sibling);
    RUN_TEST(lrp_ts_s24b_index_typed_apart_from_sibling);
    RUN_TEST(lrp_ts_s24c_index_held_calls_own);
    RUN_TEST(lrp_ts_s24d_index_same_file_call);
    RUN_TEST(lrp_ts_s24e_index_importer_reaches_held);
    RUN_TEST(lrp_ts_s24f_sibling_keeps_importer);
    RUN_TEST(lrp_ts_s24g_index_bare_call_not_guessed);
    RUN_TEST(lrp_ts_s11m_builtin_skips_name_fallback);
    RUN_TEST(lrp_ts_s11n_parallel_builtin);
    RUN_TEST(lrp_ts_s11o_index_file_same_file_call);
    RUN_TEST(lrp_ts_s11p_alias_dotted_basename);

    /* ── Java (lsp_cross NOT WIRED) — S1 GREEN, S2–S8 RED reproductions ── */
    RUN_TEST(lrp_java_s1_crossfile_call);
    RUN_TEST(lrp_java_s2_method_dispatch);
    RUN_TEST(lrp_java_s3_constructor);
    RUN_TEST(lrp_java_s4_static_method);
    RUN_TEST(lrp_java_s5_chained);
    RUN_TEST(lrp_java_s6_inherited_method);
    RUN_TEST(lrp_java_s7_generic);
    RUN_TEST(lrp_java_s8_field_type_hint);

    /* ── Kotlin (no cross-file LSP) — S1 GREEN, S2–S8 RED reproductions ── */
    RUN_TEST(lrp_kotlin_s1_crossfile_call);
    RUN_TEST(lrp_kotlin_s2_method_dispatch);
    RUN_TEST(lrp_kotlin_s3_constructor);
    RUN_TEST(lrp_kotlin_s4_companion_static);
    RUN_TEST(lrp_kotlin_s5_chained);
    RUN_TEST(lrp_kotlin_s6_inherited_method);
    RUN_TEST(lrp_kotlin_s7_generic);
    RUN_TEST(lrp_kotlin_s8_field_type_hint);

    /* ── C# (lsp_cross NOT WIRED — but cbm_run_cs_lsp_cross EXISTS) ── */
    /* S1 GREEN, S2–S8 RED reproductions */
    RUN_TEST(lrp_csharp_s1_crossfile_call);
    RUN_TEST(lrp_csharp_s2_method_dispatch);
    RUN_TEST(lrp_csharp_s3_constructor);
    RUN_TEST(lrp_csharp_s4_static_method);
    RUN_TEST(lrp_csharp_s5_chained);
    RUN_TEST(lrp_csharp_s6_inherited_method);
    RUN_TEST(lrp_csharp_s7_generic);
    RUN_TEST(lrp_csharp_s8_field_type_hint);

    /* ── PHP (lsp_cross WIRED) — S1–S5 GREEN; S6 uncertain; S7,S8 GREEN ── */
    RUN_TEST(lrp_php_s1_crossfile_call);
    RUN_TEST(lrp_php_s2_method_dispatch);
    RUN_TEST(lrp_php_s3_constructor);
    RUN_TEST(lrp_php_s4_static_method);
    RUN_TEST(lrp_php_s5_chained);
    RUN_TEST(lrp_php_s6_inherited_method);
    RUN_TEST(lrp_php_s7_interface_call);
    RUN_TEST(lrp_php_s8_field_type_hint);

    /* ── USAGE-edge bonus probes ── */
    RUN_TEST(lrp_go_usage_struct_literal);
    RUN_TEST(lrp_ts_usage_type_param);
    RUN_TEST(lrp_ts_usage_import_type_with_decoy);
    RUN_TEST(lrp_tsx_usage_import_type_with_decoy);
    RUN_TEST(lrp_python_usage_instantiation);
    RUN_TEST(lrp_python_subclass_constructor_own_init_only);

    /* ── Ruby (project registry built once) ── */
    RUN_TEST(lrp_ruby_cross_file_zeitwerk);
    RUN_TEST(lrp_ruby_cross_file_singleton_and_mixin);
}
