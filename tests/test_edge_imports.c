/*
 * test_edge_imports.c — Pipeline/edge-creation reproduction suite for IMPORTS
 * edges across all 9 hybrid-LSP languages.
 *
 * ── CONTEXT ─────────────────────────────────────────────────────────────────
 * This suite tests the GRAPH LEVEL (pipeline / edge-creation), NOT extraction.
 * A real-repo sanity check (2026-06) found IMPORTS edges ≈ 0 for several
 * languages even though CBMFileResult.imports IS populated at extraction time:
 *
 *   Language     import keyword   real-repo edges   status
 *   ----------   --------------   ---------------   --------
 *   Rust         use              2168 uses → 0      BUG (expected RED)
 *   Kotlin       import           6110 → ~0          BUG (expected RED)
 *   Java         import           many  → 0          BUG (expected RED)
 *   C#           using            many  → 0          BUG (expected RED)
 *   PHP          use              many  → ~0          BUG (expected RED)
 *   Python       import/from      working             OK  (expected GREEN)
 *   TypeScript   import           working             OK  (expected GREEN)
 *   Go           import           working             OK  (expected GREEN)
 *
 * ── WHAT THIS FILE TESTS ────────────────────────────────────────────────────
 * Each test indexes a small multi-file fixture through the FULL production
 * pipeline (index_repository → graph DB), then asserts:
 *   cbm_store_count_edges_by_type(store, project, "IMPORTS") >= N
 *
 * GREEN (guard) tests: Python, TypeScript, Go — these already produce IMPORTS
 * edges and MUST keep doing so. A RED here is a real regression.
 *
 * RED (bug reproduction) tests: Rust, Kotlin, Java, C#, PHP — the pipeline
 * does not yet turn extracted imports into resolved IMPORTS graph edges for
 * these languages. Each test should FAIL until the bug is fixed, at which
 * point it becomes a permanent regression guard.
 *
 * ── FIXTURE DESIGN ──────────────────────────────────────────────────────────
 * Every fixture uses two files in the same project: one defines a module/type,
 * the other imports it by the language's normal internal mechanism. Single-file
 * fixtures cannot produce inter-file IMPORTS edges; the import must cross files
 * so the resolver has a resolvable target in the same project graph.
 *
 * ── REGISTRATION ────────────────────────────────────────────────────────────
 * SUITE(edge_imports) is declared here. Do NOT register it in test_main.c
 * (another agent owns that file); the suite runs standalone via its own runner
 * when linked.
 */

#include "../src/foundation/compat.h"
#include "test_framework.h"
#include "test_helpers.h"
#include "cbm.h"
#include <mcp/mcp.h>
#include <store/store.h>
#include <pipeline/pipeline.h>
#include <pipeline/pipeline_internal.h>
#include <foundation/log.h>

#include <string.h>
#include <stdlib.h>
#include <stdio.h>
#include <unistd.h>
#include <sys/stat.h>

/* ── Harness (mirrors test_lang_contract.c) ─────────────────────────────── */

typedef struct {
    char tmpdir[256];
    char dbpath[512];
    char *project;
    cbm_mcp_server_t *srv;
} EILangProj;

typedef struct {
    const char *name; /* relative filename, may include '/' for subdirs */
    const char *content;
} EILangFile;

typedef struct {
    const char *name; /* fixture filename relative to a checked-in fixture root */
} EILangFixtureFile;

static void ei_to_fwd_slashes(char *p) {
    for (; *p; p++) {
        if (*p == '\\')
            *p = '/';
    }
}

/* Write files, run index_repository, open graph DB.  Returns NULL on failure. */
static cbm_store_t *ei_index_files(EILangProj *lp, const EILangFile *files, int nfiles) {
    memset(lp, 0, sizeof(*lp));
    snprintf(lp->tmpdir, sizeof(lp->tmpdir), "/tmp/cbm_ei_XXXXXX");
    if (!cbm_mkdtemp(lp->tmpdir))
        return NULL;
    ei_to_fwd_slashes(lp->tmpdir);

    for (int i = 0; i < nfiles; i++) {
        char path[700];
        snprintf(path, sizeof(path), "%s/%s", lp->tmpdir, files[i].name);
        /* Create intermediate directories for sub-path fixtures. */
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

/* Rewrite one already-indexed fixture file and index the same repository
 * again, closing `store` first. One changed file and nothing new keeps the
 * second run on an incremental route. Returns the reopened store. */
static cbm_store_t *ei_rewrite_and_reindex(EILangProj *lp, cbm_store_t *store,
                                           const EILangFile *file) {
    cbm_store_close(store);
    char path[700];
    snprintf(path, sizeof(path), "%s/%s", lp->tmpdir, file->name);
    FILE *f = fopen(path, "wb");
    if (!f)
        return NULL;
    fputs(file->content, f);
    fclose(f);

    char args[700];
    snprintf(args, sizeof(args), "{\"repo_path\":\"%s\"}", lp->tmpdir);
    char *resp = cbm_mcp_handle_tool(lp->srv, "index_repository", args);
    if (resp)
        free(resp);
    return cbm_store_open_path(lp->dbpath);
}

static char *ei_slurp_file(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) {
        return NULL;
    }
    if (fseek(f, 0, SEEK_END) != 0) {
        fclose(f);
        return NULL;
    }
    long size = ftell(f);
    if (size < 0) {
        fclose(f);
        return NULL;
    }
    if (fseek(f, 0, SEEK_SET) != 0) {
        fclose(f);
        return NULL;
    }
    char *buf = (char *)calloc((size_t)size + 1, 1);
    if (!buf) {
        fclose(f);
        return NULL;
    }
    size_t nread = fread(buf, 1, (size_t)size, f);
    fclose(f);
    buf[nread] = '\0';
    return buf;
}

static cbm_store_t *ei_index_fixture_files(EILangProj *lp, const char *fixture_root,
                                           const EILangFixtureFile *files, int nfiles) {
    EILangFile *loaded = (EILangFile *)calloc((size_t)nfiles, sizeof(EILangFile));
    char **contents = (char **)calloc((size_t)nfiles, sizeof(char *));
    if (!loaded || !contents) {
        free(loaded);
        free(contents);
        return NULL;
    }

    cbm_store_t *store = NULL;
    for (int i = 0; i < nfiles; i++) {
        char path[512];
        snprintf(path, sizeof(path), "%s/%s", fixture_root, files[i].name);
        contents[i] = ei_slurp_file(path);
        if (!contents[i]) {
            goto done;
        }
        loaded[i].name = files[i].name;
        loaded[i].content = contents[i];
    }

    store = ei_index_files(lp, loaded, nfiles);

done:
    for (int i = 0; i < nfiles; i++) {
        free(contents[i]);
    }
    free(contents);
    free(loaded);
    return store;
}

static int64_t ei_node_id_for_file_label(cbm_store_t *store, const char *project,
                                         const char *file_path, const char *label) {
    cbm_node_t *nodes = NULL;
    int count = 0;
    if (cbm_store_find_nodes_by_file(store, project, file_path, &nodes, &count) != CBM_STORE_OK) {
        return 0;
    }
    int64_t id = 0;
    for (int i = 0; i < count; i++) {
        if (nodes[i].label && strcmp(nodes[i].label, label) == 0) {
            id = nodes[i].id;
            break;
        }
    }
    if (id == 0 && count > 0) {
        id = nodes[0].id;
    }
    cbm_store_free_nodes(nodes, count);
    return id;
}

static void ei_cleanup(EILangProj *lp, cbm_store_t *store) {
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
    unlink(wal);
    snprintf(shm, sizeof(shm), "%s-shm", lp->dbpath);
    unlink(shm);
}

/* Index `files`, check IMPORTS count >= `floor`.  Dumps a diagnostic on
 * failure so failures are self-diagnosable without re-running manually. */
/* Exact-count variant of ei_edge_present: a fabricated EXTRA edge must fail
 * the probe, so a floor is not enough (#1932's negative-assertion gap). */
static int ei_edge_count_is(const EILangFile *files, int nfiles, const char *edge_type,
                            int expected) {
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, files, nfiles);
    int got = store ? cbm_store_count_edges_by_type(store, lp.project, edge_type) : -1;
    if (got != expected) {
        fprintf(stderr, "  [%s] FAIL count=%d expected==%d\n", edge_type, got, expected);
    }
    ei_cleanup(&lp, store);
    return got == expected;
}

static int ei_edge_present(const EILangFile *files, int nfiles, const char *edge_type, int floor) {
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, files, nfiles);
    int got = store ? cbm_store_count_edges_by_type(store, lp.project, edge_type) : -1;
    if (got < floor) {
        fprintf(stderr, "  [%s] FAIL count=%d expected>=%d\n", edge_type, got, floor);
    }
    ei_cleanup(&lp, store);
    return got >= floor;
}

typedef struct {
    const char *importer;
    const char *target;
} EIFileEdgeExpect;

static int ei_file_edges_match(const EILangFile *files, int nfiles, const EIFileEdgeExpect *want,
                               int nwant, int expected_count, const char *target_label) {
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, files, nfiles);
    int ok = store && cbm_store_count_edges_by_type(store, lp.project, "IMPORTS") == expected_count;
    if (store && !ok) {
        int got = cbm_store_count_edges_by_type(store, lp.project, "IMPORTS");
        fprintf(stderr, "  [IMPORTS] FAIL count=%d expected==%d\n", got, expected_count);
    }
    for (int i = 0; store && i < nwant; i++) {
        int64_t source_id = ei_node_id_for_file_label(store, lp.project, want[i].importer, "File");
        cbm_edge_t *edges = NULL;
        int edge_count = 0;
        int found = 0;
        if (source_id > 0 &&
            cbm_store_find_edges_by_source_type(store, source_id, "IMPORTS", &edges, &edge_count) ==
                CBM_STORE_OK) {
            for (int j = 0; j < edge_count; j++) {
                cbm_node_t target;
                memset(&target, 0, sizeof(target));
                if (cbm_store_find_node_by_id(store, edges[j].target_id, &target) == CBM_STORE_OK) {
                    found = target.file_path && strcmp(target.file_path, want[i].target) == 0 &&
                            (!target_label ||
                             (target.label && strcmp(target.label, target_label) == 0));
                    if (!found && target_label && edge_count == 1) {
                        fprintf(stderr, "  [IMPORTS] %s -> %s (%s), expected %s (%s)\n",
                                want[i].importer, target.file_path ? target.file_path : "",
                                target.label ? target.label : "", want[i].target, target_label);
                    }
                    cbm_node_free_fields(&target);
                }
                if (found) {
                    break;
                }
            }
        }
        cbm_store_free_edges(edges, edge_count);
        if (!found) {
            fprintf(stderr, "  [IMPORTS] FAIL %s -> %s\n", want[i].importer, want[i].target);
            ok = 0;
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_relative_astro_css_imports_issue2558) {
    static const EILangFile f[] = {
        {"Badge.astro", "<span>outside</span>\n"},
        {"src/components/shared/Button.astro",
         "---\nexport function buttonLabel(t: string): string { return t; }\n---\n<button />\n"},
        {"src/components/Badge.astro", "<span>badge</span>\n"},
        {"src/components/Card.astro",
         "---\nimport Badge from './Badge.astro';\n"
         "import Button from './shared/Button.astro';\n---\n<div><Badge /><Button /></div>\n"},
        {"src/layouts/local.css", "body { margin: 0; }\n"},
        {"src/styles/global.css", "body { color: black; }\n"},
        {"src/layouts/Layout.astro",
         "---\nimport '../styles/global.css';\nimport './local.css';\n---\n"
         "<html><body><slot /></body></html>\n"},
        {"src/lib/format.ts", "export function formatTitle(t: string): string { return t.trim(); }\n"},
        {"src/lib/registry.ts",
         "import Badge from '../components/Badge.astro';\n"
         "import '../styles/global.css';\n"
         "import { formatTitle } from './format';\n"
         "export function registry(): unknown[] { return [Badge, formatTitle]; }\n"},
        {"src/lib/sub/deep.ts",
         "import { formatTitle } from '../format';\n"
         "import { registry } from '../registry.ts';\n"
         "export function deep(): string { registry(); return formatTitle('x'); }\n"},
        {"src/pages/index.astro",
         "---\nimport Layout from '../layouts/Layout.astro';\n"
         "import Card from '../components/Card.astro';\n"
         "import Outside from '../../../Badge.astro';\n"
         "import { formatTitle } from '../lib/format';\n"
         "const title = formatTitle(' Home ');\n---\n"
         "<Layout><h1>{title}</h1><Card /></Layout>\n"},
    };
    static const EIFileEdgeExpect want[] = {
        {"src/components/Card.astro", "src/components/Badge.astro"},
        {"src/components/Card.astro", "src/components/shared/Button.astro"},
        {"src/layouts/Layout.astro", "src/styles/global.css"},
        {"src/layouts/Layout.astro", "src/layouts/local.css"},
        {"src/lib/registry.ts", "src/components/Badge.astro"},
        {"src/lib/registry.ts", "src/styles/global.css"},
        {"src/lib/registry.ts", "src/lib/format.ts"},
        {"src/lib/sub/deep.ts", "src/lib/format.ts"},
        {"src/lib/sub/deep.ts", "src/lib/registry.ts"},
        {"src/pages/index.astro", "src/layouts/Layout.astro"},
        {"src/pages/index.astro", "src/components/Card.astro"},
        {"src/pages/index.astro", "src/lib/format.ts"},
    };

    ASSERT_TRUE(ei_file_edges_match(f, (int)(sizeof(f) / sizeof(f[0])), want,
                                    (int)(sizeof(want) / sizeof(want[0])), 12, NULL));
    PASS();
}

/* #2797: an explicit `../` path names one file. A same-named file beside the
 * importer (checks/values.nix) must not stand in for it, whether the named
 * file exists (lib/values.nix) or not (gone/values.nix). */
TEST(ei_nix_parent_relative_import_issue2797) {
    static const EILangFile f[] = {
        {"lib/values.nix", "{ port = 1; }\n"},
        {"lib/helper.nix", "{ x }: { id = x; }\n"},
        {"checks/values.nix", "{ unrelated = true; }\n"},
        {"checks/user.nix", "let\n"
                            "  inherit (import ../lib/helper.nix { x = 1; }) id;\n"
                            "  port = (import ../lib/values.nix).port;\n"
                            "  gone = import ../gone/values.nix;\n"
                            "in\n"
                            "{ inherit id port; }\n"},
        {"top.nix", "{ v = (import ./lib/values.nix).port; }\n"},
    };
    static const EIFileEdgeExpect want[] = {
        {"checks/user.nix", "lib/helper.nix"},
        {"checks/user.nix", "lib/values.nix"},
        {"top.nix", "lib/values.nix"},
    };

    ASSERT_TRUE(ei_file_edges_match(f, (int)(sizeof(f) / sizeof(f[0])), want,
                                    (int)(sizeof(want) / sizeof(want[0])), 3, NULL));
    PASS();
}

/* #2797: the same basename guess applies to any grammar whose import is a
 * file path, not only Nix. */
TEST(ei_thrift_parent_relative_import_issue2797) {
    static const EILangFile f[] = {
        {"shared/base.thrift", "struct Base { 1: i32 id }\n"},
        {"service/base.thrift", "struct Unrelated { 1: bool flag }\n"},
        {"service/api.thrift", "include \"../shared/base.thrift\"\n"
                               "service Api { base.Base get() }\n"},
    };
    static const EIFileEdgeExpect want[] = {
        {"service/api.thrift", "shared/base.thrift"},
    };

    ASSERT_TRUE(ei_file_edges_match(f, (int)(sizeof(f) / sizeof(f[0])), want,
                                    (int)(sizeof(want) / sizeof(want[0])), 1, NULL));
    PASS();
}

/* ═══════════════════════════════════════════════════════════════════════════
 * GREEN GUARD — Python
 *
 * Python `from .mod import x` and `import mod` already resolve to IMPORTS
 * edges via the relative-import resolver.  These tests MUST stay GREEN.
 * ═══════════════════════════════════════════════════════════════════════════ */

/* Python: `from .util import helper` — canonical relative import. */
TEST(ei_python_relative_from_import) {
    static const EILangFile f[] = {
        {"util.py", "def helper(x):\n    return x + 1\n"},
        {"main.py", "from .util import helper\n\ndef run(y):\n    return helper(y)\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Python: bare `import util` (absolute, same directory). */
TEST(ei_python_absolute_import) {
    static const EILangFile f[] = {
        {"util.py", "def compute(x):\n    return x * 2\n"},
        {"main.py", "import util\n\ndef run(y):\n    return util.compute(y)\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Python: `from util import compute` — named absolute import. */
TEST(ei_python_from_absolute_import) {
    static const EILangFile f[] = {
        {"util.py", "def compute(x):\n    return x * 2\n"},
        {"main.py", "from util import compute\n\ndef run(y):\n    return compute(y)\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Python: multiple names in one `from` statement. */
TEST(ei_python_from_multi_names) {
    static const EILangFile f[] = {
        {"ops.py", "def add(a, b):\n    return a + b\n\ndef mul(a, b):\n    return a * b\n"},
        {"client.py",
         "from ops import add, mul\n\ndef run(x, y):\n    return add(x, mul(x, y))\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Python: aliased import `import util as u`. */
TEST(ei_python_aliased_import) {
    static const EILangFile f[] = {
        {"util.py", "def helper(x):\n    return x + 1\n"},
        {"main.py", "import util as u\n\ndef run(y):\n    return u.helper(y)\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Python: sub-package path `from pkg.util import fn`. */
TEST(ei_python_subpackage_import) {
    static const EILangFile f[] = {
        {"pkg/__init__.py", ""},
        {"pkg/util.py", "def fn(x):\n    return x\n"},
        {"main.py", "from pkg.util import fn\n\ndef run(y):\n    return fn(y)\n"}};
    ASSERT_TRUE(ei_edge_present(f, 3, "IMPORTS", 1));
    PASS();
}

/* Python: wildcard `from util import *`. */
TEST(ei_python_wildcard_import) {
    static const EILangFile f[] = {
        {"util.py", "X = 42\n\ndef helper():\n    return X\n"},
        {"main.py", "from util import *\n\ndef run():\n    return helper()\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Python: sibling relative `from .sibling import x` in a package. */
TEST(ei_python_package_sibling_import) {
    static const EILangFile f[] = {
        {"pkg/__init__.py", ""},
        {"pkg/a.py", "def alpha():\n    return 1\n"},
        {"pkg/b.py", "from .a import alpha\n\ndef beta():\n    return alpha() + 1\n"}};
    ASSERT_TRUE(ei_edge_present(f, 3, "IMPORTS", 1));
    PASS();
}

/* ═══════════════════════════════════════════════════════════════════════════
 * GREEN GUARD — TypeScript
 *
 * TypeScript `import { x } from './mod'` already resolves via the relative-
 * import resolver.  These tests MUST stay GREEN.
 * ═══════════════════════════════════════════════════════════════════════════ */

/* TypeScript: named relative import — the canonical GREEN guard. */
TEST(ei_typescript_named_relative_import) {
    static const EILangFile f[] = {
        {"util.ts", "export function helper(x: number): number { return x + 1; }\n"},
        {"main.ts", "import { helper } from './util';\n\n"
                    "export function run(y: number): number { return helper(y); }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* #1682: extensionless dotted basenames are part of the module name.  The
 * resolver used to strip `.engine`, miss the module, and bind both imports to
 * the same-named fixture Function in the sibling spec file. */
TEST(ei_typescript_dotted_relative_import_targets_source_module_issue1682) {
    static const char *engine_path = "packages/api/src/modules/featureX/featureX.engine.ts";
    static const char *consumer_path = "packages/api/src/modules/consumer/consumer.service.ts";
    static const EILangFile f[] = {
        {"packages/api/src/modules/featureX/featureX.engine.ts",
         "export interface SomeType { id: string; qty: number; }\n"
         "export interface Evaluation { rateByItem: Record<string, number>; }\n"
         "export function helperB(configs: SomeType[], lines: SomeType[]): Evaluation {\n"
         "  return { rateByItem: { [lines[0].id]: lines[0].qty + configs.length } };\n"
         "}\n"},
        {"packages/api/src/modules/featureX/featureX.service.ts",
         "import { SomeType, Evaluation, helperB } from './featureX.engine';\n"
         "export class FeatureXService {\n"
         "  evaluate(configs: SomeType[], lines: SomeType[]): Evaluation {\n"
         "    return helperB(configs, lines);\n"
         "  }\n"
         "}\n"},
        {"packages/api/src/modules/featureX/featureX.service.spec.ts",
         "import { SomeType, helperB } from './featureX.engine';\n"
         "function featureX(overrides: Partial<SomeType>): SomeType {\n"
         "  return { id: 'x', qty: 1, ...overrides };\n"
         "}\n"
         "export function exerciseFixture(): number {\n"
         "  return helperB([featureX({})], [featureX({ qty: 2 })]).rateByItem.x;\n"
         "}\n"},
        {"packages/api/src/modules/consumer/consumer.service.ts",
         "import { helperB, type SomeType } from '../featureX/featureX.engine';\n"
         "export class ConsumerService {\n"
         "  callerMethod(items: SomeType[]): number {\n"
         "    return helperB(items, [{ id: 'p1', qty: 1 }]).rateByItem.p1;\n"
         "  }\n"
         "}\n"},
        {"packages/mobile/src/api.ts",
         "export function helperB(token: string): Promise<unknown> {\n"
         "  return fetch('/api/x', { method: 'POST', body: token });\n"
         "}\n"},
    };

    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    ASSERT_NOT_NULL(store);

    int64_t consumer_id = ei_node_id_for_file_label(store, lp.project, consumer_path, "File");
    ASSERT_GT(consumer_id, 0);

    cbm_edge_t *edges = NULL;
    int edge_count = 0;
    ASSERT_EQ(
        cbm_store_find_edges_by_source_type(store, consumer_id, "IMPORTS", &edges, &edge_count),
        CBM_STORE_OK);

    bool saw_helper = false;
    bool saw_type = false;
    bool helper_target_ok = false;
    bool type_target_ok = false;
    for (int i = 0; i < edge_count; i++) {
        const char *props = edges[i].properties_json ? edges[i].properties_json : "";
        bool is_helper = strstr(props, "\"local_name\":\"helperB\"") != NULL;
        bool is_type = strstr(props, "\"local_name\":\"SomeType\"") != NULL;
        if (!is_helper && !is_type) {
            continue;
        }

        cbm_node_t *target = (cbm_node_t *)calloc(1, sizeof(cbm_node_t));
        ASSERT_NOT_NULL(target);
        ASSERT_EQ(cbm_store_find_node_by_id(store, edges[i].target_id, target), CBM_STORE_OK);
        bool target_ok = target->file_path && strcmp(target->file_path, engine_path) == 0;
        if (is_helper) {
            saw_helper = true;
            helper_target_ok = target_ok;
        }
        if (is_type) {
            saw_type = true;
            type_target_ok = target_ok;
        }
        cbm_store_free_nodes(target, 1);
    }
    cbm_store_free_edges(edges, edge_count);
    ei_cleanup(&lp, store);

    ASSERT_TRUE(saw_helper);
    ASSERT_TRUE(saw_type);
    ASSERT_TRUE(helper_target_ok);
    ASSERT_TRUE(type_target_ok);
    PASS();
}

/* #514 follow-up: the tsconfig `paths` branch must preserve dotted basenames
 * like the relative branch (#1682). It stripped `.service` from
 * `@app/cats/cat.service`, missed the module, and bound the import by last
 * segment to an unrelated node. */
TEST(ei_typescript_dotted_alias_import_targets_source_module) {
    static const char *service_path = "apps/api/src/cats/cat.service.ts";
    static const char *controller_path = "apps/api/src/cats/cat.controller.ts";
    static const EILangFile f[] = {
        {"apps/api/tsconfig.json",
         "{\"compilerOptions\":{\"baseUrl\":\"./\",\"paths\":{\"@app/*\":[\"src/*\"]}}}\n"},
        {"apps/api/src/cats/cat.service.ts", "export class CatService {\n"
                                             "  findAll(): string[] {\n"
                                             "    return [\"a\"];\n"
                                             "  }\n"
                                             "}\n"},
        {"apps/api/src/cats/cat.controller.ts",
         "import { CatService } from \"@app/cats/cat.service\";\n"
         "export class CatController {\n"
         "  constructor(private readonly catService: CatService) {}\n"
         "}\n"},
        {"apps/api/src/other/service.ts", "export function service(): number {\n"
                                          "  return 1;\n"
                                          "}\n"},
    };

    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    ASSERT_NOT_NULL(store);

    int64_t controller_id = ei_node_id_for_file_label(store, lp.project, controller_path, "File");
    ASSERT_GT(controller_id, 0);

    cbm_edge_t *edges = NULL;
    int edge_count = 0;
    ASSERT_EQ(
        cbm_store_find_edges_by_source_type(store, controller_id, "IMPORTS", &edges, &edge_count),
        CBM_STORE_OK);

    bool saw_import = false;
    bool target_ok = false;
    for (int i = 0; i < edge_count; i++) {
        const char *props = edges[i].properties_json ? edges[i].properties_json : "";
        if (!strstr(props, "\"local_name\":\"CatService\"")) {
            continue;
        }
        cbm_node_t *target = (cbm_node_t *)calloc(1, sizeof(cbm_node_t));
        ASSERT_NOT_NULL(target);
        ASSERT_EQ(cbm_store_find_node_by_id(store, edges[i].target_id, target), CBM_STORE_OK);
        saw_import = true;
        target_ok = target->file_path && strcmp(target->file_path, service_path) == 0 &&
                    target->label && strcmp(target->label, "Module") == 0;
        cbm_store_free_nodes(target, 1);
    }
    cbm_store_free_edges(edges, edge_count);
    ei_cleanup(&lp, store);

    ASSERT_TRUE(saw_import);
    ASSERT_TRUE(target_ok);
    PASS();
}

/* An import that spells the module extension of a dotted name gets that
 * file, not the shorter file beside it: ~/tokens.css.ts is tokens.css.ts
 * (never tokens.css), and ~/worker.task.mjs.ts is worker.task.mjs.ts (never
 * worker.task.mjs). */
TEST(ei_typescript_alias_import_spelled_ext_on_dotted_name) {
    static const EILangFile f[] = {
        {"tsconfig.json",
         "{\"compilerOptions\":{\"baseUrl\":\".\",\"paths\":{\"~/*\":[\"src/*\"]}}}\n"},
        {"src/tokens.css", ":root { --gap: 4px; }\n"},
        {"src/tokens.css.ts", "export const tokens = { gap: 4 };\n"},
        {"src/worker.task.mjs", "export function run() {}\n"},
        {"src/worker.task.mjs.ts", "export function typedRun(): void {}\n"},
        {"src/a.ts", "import { tokens } from '~/tokens.css.ts';\nexport const a = tokens;\n"},
        {"src/b.ts", "import { typedRun } from '~/worker.task.mjs.ts';\nexport const b = typedRun;\n"},
    };
    static const EIFileEdgeExpect want[] = {
        {"src/a.ts", "src/tokens.css.ts"},
        {"src/b.ts", "src/worker.task.mjs.ts"},
    };

    ASSERT_TRUE(ei_file_edges_match(f, (int)(sizeof(f) / sizeof(f[0])), want,
                                    (int)(sizeof(want) / sizeof(want[0])), 2, "Module"));
    PASS();
}

#ifndef _WIN32
/* A `?` in a folder name is part of the path, not a bundler query: the alias
 * import ~/dir?name/file names src/dir?name/file.ts, never src/dir.ts.
 * Windows file names cannot hold `?`. */
TEST(ei_typescript_alias_import_keeps_question_mark_folder) {
    static const EILangFile f[] = {
        {"tsconfig.json",
         "{\"compilerOptions\":{\"baseUrl\":\".\",\"paths\":{\"~/*\":[\"src/*\"]}}}\n"},
        {"src/dir?name/file.ts", "export const wanted = 1;\n"},
        {"src/dir.ts", "export const decoy = 2;\n"},
        {"src/user.ts", "import { wanted } from '~/dir?name/file';\n"
                        "export const u = wanted;\n"},
    };
    static const EIFileEdgeExpect want[] = {
        {"src/user.ts", "src/dir?name/file.ts"},
    };

    ASSERT_TRUE(ei_file_edges_match(f, (int)(sizeof(f) / sizeof(f[0])), want,
                                    (int)(sizeof(want) / sizeof(want[0])), 1, "Module"));
    PASS();
}
#endif

/* The alias branch keeps a dotted basename, but an alias import of a non-JS
 * file still names that file: `~/styles/globals.css` and the bundler query
 * form `~/styles.css?url` reach the CSS modules, not src/styles/css.ts or the
 * unrelated `css` function a last-segment guess finds. A dotted name that is
 * itself a module stays whole: theme.css.ts imported as `~/theme.css` or
 * `~/theme.css.ts`, and `~/cats/cat.service`. Explicit .mjs/.cjs/.mts/.cts/.json imports
 * drop their module extension even beside a dotted TypeScript module. The
 * reverse import ~/styles/css still names src/styles/css.ts, and ~/cat.service
 * must keep its basename even with src/cat/service.ts alongside it. A file
 * that exists under the imported name wins over a dotted module beside it
 * (tokens.css over tokens.css.ts), and a #fragment does not hide the
 * extension (~/tokens.css#frag from another folder, with unrelated functions
 * named like its segments). */
TEST(ei_typescript_alias_import_non_js_file_targets_its_module) {
    static const EILangFile f[] = {
        {"tsconfig.json",
         "{\"compilerOptions\":{\"baseUrl\":\".\",\"paths\":{\"~/*\":[\"src/*\"]}}}\n"},
        {"src/styles/globals.css", "body { margin: 0; }\n"},
        {"src/styles.css", "html { color: black; }\n"},
        {"src/styles/css.ts", "export const decoy = 1;\n"},
        {"src/cat.service.ts", "export const cat = 1;\n"},
        {"src/cat/service.ts", "export const decoy = 2;\n"},
        {"src/theme.css.ts", "export const vars = { gap: 4 };\n"},
        {"src/worker.task.mjs", "export function run() {}\n"},
        {"src/worker.task.mjs.ts", "export function other() {}\n"},
        {"src/helper.task.cjs", "exports.helper = function() {};\n"},
        {"src/typed.task.mts", "export function typed() {}\n"},
        {"src/compat.task.cts", "export function compat() {}\n"},
        {"src/config.task.json", "{\"gap\":4}\n"},
        {"src/cats/cat.service.ts", "export class CatService {\n"
                                    "  findAll(): string[] { return []; }\n"
                                    "}\n"},
        {"src/lib/highlighter.ts", "export function css(): number { return 1; }\n"
                                   "export function service(): number { return 2; }\n"},
        {"src/app.ts", "import '~/styles/globals.css';\n"
                       "import appCss from '~/styles.css?url';\n"
                       "import { run } from '~/worker.task.mjs';\n"
                       "import { helper } from '~/helper.task.cjs';\n"
                       "import { typed } from '~/typed.task.mts';\n"
                       "import { compat } from '~/compat.task.cts';\n"
                       "import config from '~/config.task.json';\n"
                       "import { CatService } from '~/cats/cat.service';\n"
                       "export function app(): unknown[] { return [appCss, CatService]; }\n"},
        {"src/panel.ts", "import { vars } from '~/theme.css';\n"
                         "export function panel(): number { return vars.gap; }\n"},
        {"src/card.ts", "import { vars } from '~/theme.css.ts';\n"
                        "export function card(): number { return vars.gap; }\n"},
        {"src/plain.ts", "import appCss from '~/styles.css';\n"},
        {"src/nested.ts", "import { decoy } from '~/styles/css';\n"},
        {"src/cat-user.ts", "import { cat } from '~/cat.service';\n"},
        {"src/tokens.css", "a { gap: 4px; }\n"},
        {"src/tokens.css.ts", "export const tokens = 4;\n"},
        {"src/tokens-plain.ts", "import tokensCss from '~/tokens.css';\n"},
        {"src/tokens-url.ts", "import tokensUrl from '~/tokens.css?url';\n"},
        {"aaa/decoy.ts", "export function tokens(): number { return 1; }\n"
                         "export function frag(): number { return 2; }\n"},
        {"apps/frag.ts", "import tokensFrag from '~/tokens.css#frag';\n"},
        {"src/lib/worker.ts", "export const w = 1;\n"},
        {"src/worker-user.ts", "import W from '~/lib/worker.ts?worker';\n"},
    };
    static const EIFileEdgeExpect want[] = {
        {"src/app.ts", "src/styles/globals.css"},    {"src/app.ts", "src/styles.css"},
        {"src/app.ts", "src/cats/cat.service.ts"},   {"src/app.ts", "src/worker.task.mjs"},
        {"src/app.ts", "src/helper.task.cjs"},       {"src/app.ts", "src/typed.task.mts"},
        {"src/app.ts", "src/compat.task.cts"},       {"src/app.ts", "src/config.task.json"},
        {"src/panel.ts", "src/theme.css.ts"},        {"src/card.ts", "src/theme.css.ts"},
        {"src/plain.ts", "src/styles.css"},          {"src/nested.ts", "src/styles/css.ts"},
        {"src/cat-user.ts", "src/cat.service.ts"},   {"src/tokens-plain.ts", "src/tokens.css"},
        {"src/tokens-url.ts", "src/tokens.css"},     {"apps/frag.ts", "src/tokens.css"},
        {"src/worker-user.ts", "src/lib/worker.ts"},
    };

    ASSERT_TRUE(ei_file_edges_match(f, (int)(sizeof(f) / sizeof(f[0])), want,
                                    (int)(sizeof(want) / sizeof(want[0])), 17, "Module"));
    PASS();
}

/* TypeScript: default import `import helper from './util'`. */
TEST(ei_typescript_default_import) {
    static const EILangFile f[] = {
        {"util.ts", "export default function helper(x: number): number { return x + 1; }\n"},
        {"main.ts", "import helper from './util';\n\n"
                    "export function run(y: number): number { return helper(y); }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* TypeScript: namespace import `import * as util from './util'`. */
TEST(ei_typescript_namespace_import) {
    static const EILangFile f[] = {
        {"util.ts", "export const VALUE = 42;\n"
                    "export function compute(x: number): number { return x * VALUE; }\n"},
        {"main.ts", "import * as util from './util';\n\n"
                    "export function run(): number { return util.compute(util.VALUE); }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* TypeScript: aliased named import `import { helper as h } from './util'`. */
TEST(ei_typescript_aliased_import) {
    static const EILangFile f[] = {
        {"util.ts", "export function helper(x: number): number { return x + 1; }\n"},
        {"main.ts", "import { helper as h } from './util';\n\n"
                    "export function run(y: number): number { return h(y); }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* TypeScript: multi-name import `import { a, b } from './ops'`. */
TEST(ei_typescript_multi_names_import) {
    static const EILangFile f[] = {
        {"ops.ts", "export function add(a: number, b: number): number { return a + b; }\n"
                   "export function mul(a: number, b: number): number { return a * b; }\n"},
        {"client.ts",
         "import { add, mul } from './ops';\n\n"
         "export function run(x: number, y: number): number { return add(x, mul(x, y)); }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* TypeScript: subdirectory import `import { fn } from './pkg/util'`. */
TEST(ei_typescript_subdir_import) {
    static const EILangFile f[] = {
        {"pkg/util.ts", "export function fn(x: number): number { return x; }\n"},
        {"main.ts", "import { fn } from './pkg/util';\n\n"
                    "export function run(y: number): number { return fn(y); }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* TypeScript: re-export `export { fn } from './util'`. */
TEST(ei_typescript_re_export) {
    static const EILangFile f[] = {
        {"util.ts", "export function fn(x: number): number { return x; }\n"},
        {"index.ts", "export { fn } from './util';\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* TypeScript: `import type { T } from './types'` (type-only import). */
TEST(ei_typescript_type_import) {
    static const EILangFile f[] = {
        {"types.ts", "export interface Config { value: number; }\n"},
        {"main.ts", "import type { Config } from './types';\n\n"
                    "export function run(c: Config): number { return c.value; }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Edges of `edge_type` from any node of `from_file` into any node of
 * `to_file`; -1 on a store error. */
static int ei_file_to_file_edges(cbm_store_t *store, const char *project, const char *from_file,
                                 const char *to_file, const char *edge_type) {
    cbm_node_t *targets = NULL;
    int target_count = 0;
    if (cbm_store_find_nodes_by_file(store, project, to_file, &targets, &target_count) !=
        CBM_STORE_OK) {
        return -1;
    }
    int n = 0;
    for (int i = 0; i < target_count; i++) {
        cbm_edge_t *edges = NULL;
        int edge_count = 0;
        if (cbm_store_find_edges_by_target_type(store, targets[i].id, edge_type, &edges,
                                                &edge_count) != CBM_STORE_OK) {
            continue;
        }
        for (int j = 0; j < edge_count; j++) {
            cbm_node_t source;
            memset(&source, 0, sizeof(source));
            if (cbm_store_find_node_by_id(store, edges[j].source_id, &source) == CBM_STORE_OK) {
                n += source.file_path && strcmp(source.file_path, from_file) == 0;
                cbm_node_free_fields(&source);
            }
        }
        cbm_store_free_edges(edges, edge_count);
    }
    cbm_store_free_nodes(targets, target_count);
    return n;
}

/* An ECMAScript import names one file (`./x`, `../x`, a tsconfig/jsconfig
 * alias) or a package outside the tree (a `node:` URL, a Node builtin, a
 * dependency a package.json declares from a registry). When that file has no
 * node, or the package is not in the tree, the import binds nothing. Main's
 * name fallbacks bound each of them to an unrelated project definition: the
 * symbol-name fallback took a trailing segment of the specifier (`./App.vue`
 * absent -> a test's App, `node:assert/strict` -> a spec's assert, `connect`
 * -> the project's own connect, a missing `@app/lib/helper.util` -> helper),
 * and the sibling-file fallback took the file beside the importer (`ws` ->
 * ws.ts, `fs` -> fs.ts). Each such IMPORTS edge then fed an import_map CALLS
 * edge. The controls must keep binding: a present dotted alias module (#2975),
 * a workspace package declared `workspace:*`, a relative module, a relative
 * `.vue` file, and a relative module in a dot-directory (`.theme`, as vite's
 * `.vitepress`), whose Module QN drops the dot so Strategy 1 cannot reach it.
 * `pad` above MIN_FILES_FOR_PARALLEL(50) runs the same fixture through the
 * parallel pipeline. */
static int ei_es_unbound_import_case(int pad) {
    enum { EI_ES_BASE = 16, EI_ES_MAX = EI_ES_BASE + 64 };
    static char names[EI_ES_MAX][32];
    static const char importer[] = "src/server/index.ts";
    EILangFile f[EI_ES_MAX];
    int n = 0;
    f[n++] =
        (EILangFile){"package.json", "{\"name\":\"fx-app\",\"private\":true,\"dependencies\":{"
                                     "\"ws\":\"^8.18.0\",\"connect\":\"^3.7.0\",\"@fx/shared\":"
                                     "\"workspace:*\"}}\n"};
    f[n++] = (EILangFile){"tsconfig.json",
                          "{\"compilerOptions\":{\"baseUrl\":\".\",\"paths\":{\"@app/*\":"
                          "[\"src/*\"]}}}\n"};
    f[n++] = (EILangFile){"packages/shared/package.json",
                          "{\"name\":\"@fx/shared\",\"main\":\"src/index.ts\"}\n"};
    f[n++] = (EILangFile){"packages/shared/src/index.ts",
                          "export function sharedHelper(): number {\n  return 1;\n}\n"};
    f[n++] = (EILangFile){"src/cats/cat.service.ts",
                          "export class CatService {\n  findAll(): string[] {\n"
                          "    return [];\n  }\n}\n"};
    f[n++] = (EILangFile){"src/server/ws.ts", "export class WebSocketServer {\n"
                                              "  close(): void {}\n}\n"};
    f[n++] = (EILangFile){"src/server/fs.ts",
                          "export function readFileSync(): string {\n  return \"\";\n}\n"};
    f[n++] = (EILangFile){"src/server/util.ts", "export function local(): number {\n"
                                                "  return 3;\n}\n"};
    f[n++] =
        (EILangFile){"src/server/Widget.vue", "<template><div /></template>\n<script>\n"
                                              "export default { name: \"Widget\" };\n</script>\n"};
    f[n++] = (EILangFile){"src/client/client.ts", "export function connect(): void {}\n"};
    f[n++] = (EILangFile){"src/tests/app.spec.ts", "export function App(): void {}\n"};
    f[n++] = (EILangFile){"src/tests/assert.spec.ts",
                          "export function assert(value: boolean): void {}\n"};
    f[n++] = (EILangFile){"src/other/misc.ts", "export function helper(): number {\n"
                                               "  return 2;\n}\n"};
    f[n++] = (EILangFile){importer, "import { WebSocketServer } from 'ws';\n"
                                    "import connect from 'connect';\n"
                                    "import { readFileSync } from 'fs';\n"
                                    "import assert from 'node:assert/strict';\n"
                                    "import { helper } from '@app/lib/helper.util';\n"
                                    "import App from './App.vue';\n"
                                    "import { CatService } from '@app/cats/cat.service';\n"
                                    "import { sharedHelper } from '@fx/shared';\n"
                                    "import { local } from './util';\n"
                                    "import Widget from './Widget.vue';\n\n"
                                    "export function start(): number {\n"
                                    "  assert(true);\n"
                                    "  connect();\n"
                                    "  readFileSync();\n"
                                    "  helper();\n"
                                    "  sharedHelper();\n"
                                    "  local();\n"
                                    "  new WebSocketServer();\n"
                                    "  new CatService();\n"
                                    "  return [App, Widget].length;\n"
                                    "}\n"};
    f[n++] = (EILangFile){"src/.theme/useTheme.ts", "export function useTheme(): number {\n"
                                                    "  return 4;\n}\n"};
    f[n++] = (EILangFile){"src/.theme/App.ts", "import { useTheme } from './useTheme';\n"
                                               "export const theme = useTheme();\n"};
    for (int i = 0; i < pad && n < EI_ES_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export const filler = 0;\n"};
        n++;
    }
    static const struct {
        const char *file;
        const char *why;
    } decoys[] = {
        {"src/tests/app.spec.ts", "missing relative file ./App.vue"},
        {"src/other/misc.ts", "missing alias file @app/lib/helper.util"},
        {"src/server/ws.ts", "declared npm dependency 'ws' beside ws.ts"},
        {"src/client/client.ts", "declared npm dependency 'connect'"},
        {"src/server/fs.ts", "Node builtin 'fs' beside fs.ts"},
        {"src/tests/assert.spec.ts", "'node:assert/strict'"},
    };
    static const struct {
        const char *importer;
        const char *file;
        const char *why;
    } controls[] = {
        {importer, "src/cats/cat.service.ts", "present dotted alias module @app/cats/cat.service"},
        {importer, "packages/shared/src/index.ts", "workspace package @fx/shared"},
        {importer, "src/server/util.ts", "relative module ./util"},
        {importer, "src/server/Widget.vue", "relative file ./Widget.vue"},
        {"src/.theme/App.ts", "src/.theme/useTheme.ts", "relative module in a dot-directory"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int ok = store != NULL;
    for (size_t i = 0; store && i < sizeof(decoys) / sizeof(decoys[0]); i++) {
        int imports = ei_file_to_file_edges(store, lp.project, importer, decoys[i].file, "IMPORTS");
        int calls = ei_file_to_file_edges(store, lp.project, importer, decoys[i].file, "CALLS");
        if (imports != 0 || calls != 0) {
            fprintf(stderr, "  [es-import pad=%d] %s: IMPORTS=%d CALLS=%d into %s (want 0/0)\n",
                    pad, decoys[i].why, imports, calls, decoys[i].file);
            ok = 0;
        }
    }
    for (size_t i = 0; store && i < sizeof(controls) / sizeof(controls[0]); i++) {
        int imports = ei_file_to_file_edges(store, lp.project, controls[i].importer,
                                            controls[i].file, "IMPORTS");
        if (imports != 1) {
            fprintf(stderr, "  [es-import pad=%d] control %s: IMPORTS=%d into %s (want 1)\n", pad,
                    controls[i].why, imports, controls[i].file);
            ok = 0;
        }
    }
    int shared_calls = store ? ei_file_to_file_edges(store, lp.project, importer,
                                                     "packages/shared/src/index.ts", "CALLS")
                             : -1;
    if (shared_calls < 1) {
        fprintf(stderr, "  [es-import pad=%d] control sharedHelper(): CALLS=%d (want >=1)\n", pad,
                shared_calls);
        ok = 0;
    }
    int total = store ? cbm_store_count_edges_by_type(store, lp.project, "IMPORTS") : -1;
    if (total != (int)(sizeof(controls) / sizeof(controls[0]))) {
        fprintf(stderr, "  [es-import pad=%d] IMPORTS total=%d (want %d)\n", pad, total,
                (int)(sizeof(controls) / sizeof(controls[0])));
        ok = 0;
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_es_import_of_missing_file_or_external_package_binds_nothing) {
    /* Both legs run before asserting so a failure diagnoses both drivers. */
    int sequential_ok = ei_es_unbound_import_case(0);
    int parallel_ok = ei_es_unbound_import_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* ═══════════════════════════════════════════════════════════════════════════
 * GREEN GUARD — Go
 *
 * Go `import "mod/pkg"` resolves via the Go module resolver.  These MUST
 * stay GREEN.
 * ═══════════════════════════════════════════════════════════════════════════ */

/* Go: simple same-module cross-package import. */
TEST(ei_go_same_module_import) {
    static const EILangFile f[] = {
        {"go.mod", "module example.com/demo\n\ngo 1.21\n"},
        {"util/util.go", "package util\n\nfunc Helper(x int) int { return x + 1 }\n"},
        {"main.go", "package main\n\nimport \"example.com/demo/util\"\n\n"
                    "func main() { _ = util.Helper(1) }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 3, "IMPORTS", 1));
    PASS();
}

/* Go: grouped import block `import ( "pkg1"; "pkg2" )`. */
TEST(ei_go_grouped_import_block) {
    static const EILangFile f[] = {
        {"go.mod", "module example.com/grp\n\ngo 1.21\n"},
        {"math/math.go", "package math\n\nfunc Add(a, b int) int { return a + b }\n"},
        {"strutil/str.go", "package strutil\n\nfunc Join(a, b string) string { return a + b }\n"},
        {"main.go", "package main\n\nimport (\n"
                    "\t\"example.com/grp/math\"\n"
                    "\t\"example.com/grp/strutil\"\n)\n\n"
                    "func main() {\n"
                    "\t_ = math.Add(1, 2)\n"
                    "\t_ = strutil.Join(\"a\", \"b\")\n}\n"}};
    ASSERT_TRUE(ei_edge_present(f, 4, "IMPORTS", 1));
    PASS();
}

/* Go: aliased import `import util "example.com/demo/util"`. */
TEST(ei_go_aliased_import) {
    static const EILangFile f[] = {
        {"go.mod", "module example.com/alias\n\ngo 1.21\n"},
        {"util/util.go", "package util\n\nfunc Helper(x int) int { return x + 1 }\n"},
        {"main.go", "package main\n\nimport u \"example.com/alias/util\"\n\n"
                    "func main() { _ = u.Helper(1) }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 3, "IMPORTS", 1));
    PASS();
}

/* Go: dot import `import . "example.com/demo/util"` (members into current ns). */
TEST(ei_go_dot_import) {
    static const EILangFile f[] = {
        {"go.mod", "module example.com/dot\n\ngo 1.21\n"},
        {"util/util.go", "package util\n\nfunc Helper(x int) int { return x + 1 }\n"},
        {"main.go", "package main\n\nimport . \"example.com/dot/util\"\n\n"
                    "func main() { _ = Helper(1) }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 3, "IMPORTS", 1));
    PASS();
}

/* Go: sub-package path import (multi-level directory). */
TEST(ei_go_subpackage_import) {
    static const EILangFile f[] = {
        {"go.mod", "module example.com/sub\n\ngo 1.21\n"},
        {"pkg/math/ops.go", "package math\n\nfunc Mul(a, b int) int { return a * b }\n"},
        {"main.go", "package main\n\nimport \"example.com/sub/pkg/math\"\n\n"
                    "func main() { _ = math.Mul(2, 3) }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 3, "IMPORTS", 1));
    PASS();
}

/* Go: blank import `import _ "example.com/demo/util"` (side-effects only). */
TEST(ei_go_blank_import) {
    static const EILangFile f[] = {
        {"go.mod", "module example.com/blank\n\ngo 1.21\n"},
        {"util/util.go", "package util\n\nfunc init() {}\n"},
        {"main.go", "package main\n\nimport _ \"example.com/blank/util\"\n\nfunc main() {}\n"}};
    ASSERT_TRUE(ei_edge_present(f, 3, "IMPORTS", 1));
    PASS();
}

/* Go: two files importing the same internal package (both should yield edges). */
TEST(ei_go_two_consumers_same_package) {
    static const EILangFile f[] = {
        {"go.mod", "module example.com/two\n\ngo 1.21\n"},
        {"util/util.go", "package util\n\nfunc Helper(x int) int { return x + 1 }\n"},
        {"a/a.go", "package a\n\nimport \"example.com/two/util\"\n\n"
                   "func Run() int { return util.Helper(1) }\n"},
        {"b/b.go", "package b\n\nimport \"example.com/two/util\"\n\n"
                   "func Run() int { return util.Helper(2) }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 4, "IMPORTS", 2));
    PASS();
}

TEST(ei_go_import_never_binds_symbol) {
    /* #1934: a Go import path names a package, never a symbol. `os/exec` is
     * external (not in the graph), so the ONLY correct outcome is no edge —
     * but Strategy 3's symbol-name fallback matched the path's last segment
     * against any project definition named `exec` and bound the import to a
     * test harness's method. Exact count: the internal `util` import (edge 1,
     * via Strategy 1 → the package Folder) must be the whole IMPORTS
     * relation; the fallback edge onto harness.exec (reproduce-first RED:
     * count 2) must not exist. */
    static const EILangFile f[] = {
        {"go.mod", "module example.com/fxi\n\ngo 1.22\n"},
        {"util/util.go", "package util\n\nfunc Tag() string { return \"t\" }\n"},
        {"helper/harness.go", "package helper\n\ntype harness struct{ n int }\n\n"
                              "func (h *harness) exec(cmd string) error { return nil }\n"},
        /* Same-package decoy: the field-measured survivor bound os/exec to a
         * method in the IMPORTER'S OWN package (Strategy 1b's sibling-file
         * resolution accepts symbol labels too), so the fixture needs the
         * collision both cross-package and same-package. */
        {"app/aux.go", "package app\n\ntype runner struct{ n int }\n\n"
                       "func (r *runner) exec(cmd string) error { return nil }\n"},
        {"app/run.go", "package app\n\nimport (\n\t\"os/exec\"\n\n"
                       "\t\"example.com/fxi/util\"\n)\n\n"
                       "func Run() error {\n\t_ = util.Tag()\n"
                       "\treturn exec.Command(\"true\").Run()\n}\n"}};
    ASSERT_TRUE(ei_edge_count_is(f, 5, "IMPORTS", 1));
    PASS();
}

/* #2127 helper: inbound edges of `edge_type` onto the (single) node named
 * `name` with label `label`; -1 when that node is missing. */
static int ei_inbound_edges_on(cbm_store_t *store, const char *project, const char *name,
                               const char *label, const char *edge_type) {
    cbm_node_t *nodes = NULL;
    int count = 0;
    if (cbm_store_find_nodes_by_name(store, project, name, &nodes, &count) != CBM_STORE_OK) {
        return -1;
    }
    int64_t id = 0;
    for (int i = 0; i < count; i++) {
        if (nodes[i].label && strcmp(nodes[i].label, label) == 0) {
            id = nodes[i].id;
        }
    }
    cbm_store_free_nodes(nodes, count);
    if (id == 0) {
        return -1;
    }
    cbm_edge_t *edges = NULL;
    int n = 0;
    if (cbm_store_find_edges_by_target_type(store, id, edge_type, &edges, &n) != CBM_STORE_OK) {
        return -1;
    }
    cbm_store_free_edges(edges, n);
    return n;
}

/* #2127: `from unittest.mock import patch` names an EXTERNAL module. Strategy
 * 1 cannot resolve it, and Strategy 3's symbol-name fallback bound the import
 * to the only project definition named `patch` — an unrelated REST view's
 * HTTP handler — so every patch(...) call became an import_map CALLS edge at
 * confidence 0.95 (and, once the import edge is gone, a unique_name edge; the
 * member form `mock.patch(...)` a suffix_match edge). A Python import path
 * names its module chain, so a symbol hit whose QN does not contain the chain
 * of an EXTERNAL import is not the imported thing. The true project import
 * (`from app.util import helper`) must keep both its IMPORTS and its CALLS
 * edge. `pad` > MIN_FILES_FOR_PARALLEL(50) runs the
 * same fixture through the parallel pipeline, so both drivers are covered. */
static int ei_py_external_import_case(int pad) {
    enum { EI_2127_BASE = 5, EI_2127_MAX = EI_2127_BASE + 64 };
    static char names[EI_2127_MAX][32];
    EILangFile f[EI_2127_MAX];
    int n = 0;
    f[n++] = (EILangFile){"app/views.py", "class PkgConfigView:\n"
                                          "    def get(self, request):\n        return 1\n\n"
                                          "    def patch(self, request):\n        return 2\n\n"
                                          "    def copy(self):\n        return 3\n"};
    f[n++] = (EILangFile){"app/util.py", "def helper():\n    return 1\n"};
    /* Recall pin: a PROJECT module re-exporting a name defined elsewhere
     * (`app.base` re-exports `app.errors.BoomError`) is an internal import;
     * its weak resolution is never judged by the #2127 guard. */
    f[n++] = (EILangFile){"app/errors.py", "class BoomError(Exception):\n    pass\n"};
    f[n++] = (EILangFile){"app/base.py", "from app.errors import BoomError\n"};
    f[n++] = (EILangFile){"tests/test_views.py", "import copy\n"
                                                 "from unittest import mock\n"
                                                 "from unittest.mock import patch\n"
                                                 "from app.base import BoomError\n"
                                                 "from app.util import helper\n\n\n"
                                                 "def test_something():\n"
                                                 "    mock.patch(\"app.views.other\")\n"
                                                 "    copy.copy(helper)\n"
                                                 "    if helper() > 1:\n"
                                                 "        raise BoomError()\n"
                                                 "    with patch(\"app.views.thing\"):\n"
                                                 "        return helper()\n"};
    for (int i = 0; i < pad && n < EI_2127_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.py", i);
        f[n] = (EILangFile){names[n], "def filler():\n    return 0\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int bad_imports =
        store ? ei_inbound_edges_on(store, lp.project, "patch", "Method", "IMPORTS") : -1;
    int bad_calls = store ? ei_inbound_edges_on(store, lp.project, "patch", "Method", "CALLS") : -1;
    /* `import copy` (a plain module import of stdlib `copy`) is no project
     * method: neither the import nor `copy.copy(...)` may bind it. */
    bad_imports += store ? ei_inbound_edges_on(store, lp.project, "copy", "Method", "IMPORTS") : 0;
    bad_calls += store ? ei_inbound_edges_on(store, lp.project, "copy", "Method", "CALLS") : 0;
    int good_imports =
        store ? ei_inbound_edges_on(store, lp.project, "helper", "Function", "IMPORTS") : -1;
    int good_calls =
        store ? ei_inbound_edges_on(store, lp.project, "helper", "Function", "CALLS") : -1;
    int reexport_calls =
        store ? ei_inbound_edges_on(store, lp.project, "BoomError", "Class", "CALLS") : -1;
    int ok = bad_imports == 0 && bad_calls == 0 && good_imports >= 1 && good_calls >= 1 &&
             reexport_calls >= 1;
    if (!ok) {
        fprintf(stderr,
                "  [#2127 pad=%d] PkgConfigView.patch+copy IMPORTS=%d CALLS=%d (want 0/0); "
                "helper IMPORTS=%d CALLS=%d (want >=1/>=1); BoomError CALLS=%d (want >=1)\n",
                pad, bad_imports, bad_calls, good_imports, good_calls, reexport_calls);
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_py_external_import_never_binds_project_symbol) {
    /* Both legs run before asserting so a failure diagnoses both drivers. */
    int sequential_ok = ei_py_external_import_case(0);
    int parallel_ok = ei_py_external_import_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* Inbound edges of `edge_type` onto any node named `name`, whatever its label,
 * that come from ANOTHER file than the target's; -1 when no node has that
 * name (the fixture no longer builds the decoy, so it proves nothing). */
static int ei_foreign_inbound_edges(cbm_store_t *store, const char *project, const char *name,
                                    const char *edge_type) {
    cbm_node_t *nodes = NULL;
    int count = 0;
    if (cbm_store_find_nodes_by_name(store, project, name, &nodes, &count) != CBM_STORE_OK ||
        count == 0) {
        cbm_store_free_nodes(nodes, count);
        return -1;
    }
    int total = 0;
    for (int i = 0; i < count; i++) {
        cbm_edge_t *edges = NULL;
        int n = 0;
        if (cbm_store_find_edges_by_target_type(store, nodes[i].id, edge_type, &edges, &n) !=
            CBM_STORE_OK) {
            continue;
        }
        for (int e = 0; e < n; e++) {
            cbm_node_t src = {0};
            if (cbm_store_find_node_by_id(store, edges[e].source_id, &src) == CBM_STORE_OK &&
                (!src.file_path || !nodes[i].file_path ||
                 strcmp(src.file_path, nodes[i].file_path) != 0)) {
                total++;
            }
            cbm_node_free_fields(&src);
        }
        cbm_store_free_edges(edges, n);
    }
    cbm_store_free_nodes(nodes, count);
    return total;
}

/* Inbound edges of `edge_type` onto every node of `file_path`; -1 when the
 * file has no node. */
static int ei_inbound_edges_into_file(cbm_store_t *store, const char *project,
                                      const char *file_path, const char *edge_type) {
    cbm_node_t *nodes = NULL;
    int count = 0;
    if (cbm_store_find_nodes_by_file(store, project, file_path, &nodes, &count) != CBM_STORE_OK ||
        count == 0) {
        cbm_store_free_nodes(nodes, count);
        return -1;
    }
    int total = 0;
    for (int i = 0; i < count; i++) {
        cbm_edge_t *edges = NULL;
        int n = 0;
        if (cbm_store_find_edges_by_target_type(store, nodes[i].id, edge_type, &edges, &n) ==
            CBM_STORE_OK) {
            total += n;
        }
        cbm_store_free_edges(edges, n);
    }
    cbm_store_free_nodes(nodes, count);
    return total;
}

/* A JS/TS bare specifier that no tsconfig `paths` entry and no manifest of the
 * tree claims names a package in node_modules. Strategy 3's symbol-name
 * fallback bound it to whatever project symbol shared a path segment's name:
 * `from "stripe"` onto a test's local `stripe()` helper, `from "next/headers"`
 * onto the `headers` a vi.mock factory returns, `from "next/link"` onto a
 * closure named `next`. Each bad IMPORTS edge then fed import_map and the TS
 * LSP, so every call and JSX use of the import became a confident CALLS edge
 * into that symbol. A `paths` alias stays a project import. `pad` >
 * MIN_FILES_FOR_PARALLEL(50) runs the parallel pipeline too. */
static int ei_ts_external_import_case(int pad) {
    enum { EI_TS_BASE = 7, EI_TS_MAX = EI_TS_BASE + 64 };
    static char names[EI_TS_MAX][32];
    EILangFile f[EI_TS_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\","
                                          "\"dependencies\":{\"next\":\"1\",\"stripe\":\"1\"}}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\","
                                           "\"paths\":{\"@/*\":[\"src/*\"]}}}\n"};
    f[n++] = (EILangFile){"src/lib/helper.ts", "export function helper(): number {\n"
                                               "  return 1;\n}\n"};
    f[n++] = (EILangFile){"src/lib/poll.ts", "export function poll(): number {\n"
                                             "  const next = () => 2;\n"
                                             "  return next();\n}\n"};
    f[n++] = (EILangFile){"src/pay/pay.test.ts",
                          "vi.mock(\"next/headers\", () => ({\n"
                          "  headers: async () => new Map(),\n}));\n\n"
                          "function stripe(): number {\n  return 3;\n}\n\n"
                          "export const used = stripe();\n"};
    f[n++] = (EILangFile){"src/pay/pay.ts", "import Stripe from \"stripe\";\n"
                                            "import { headers } from \"next/headers\";\n"
                                            "import Link from \"next/link\";\n"
                                            "import { helper } from \"@/lib/helper\";\n\n"
                                            "export async function charge(): Promise<number> {\n"
                                            "  const h = await headers();\n"
                                            "  const s = new Stripe(\"key\");\n"
                                            "  Link(h, s);\n"
                                            "  return helper();\n}\n"};
    f[n++] = (EILangFile){"src/pay/other.ts", "import type Stripe from \"stripe\";\n\n"
                                              "export function keep(s: Stripe): Stripe {\n"
                                              "  return s;\n}\n"};
    for (int i = 0; i < pad && n < EI_TS_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    /* Every decoy lives in another file than pay.ts and other.ts, and none of
     * them is reachable from there, so ANY cross-file edge onto one is wrong. */
    const char *bad[] = {"stripe", "headers", "next"};
    int bad_imports = 0;
    int bad_calls = 0;
    for (size_t i = 0; i < sizeof(bad) / sizeof(bad[0]); i++) {
        int imports = store ? ei_foreign_inbound_edges(store, lp.project, bad[i], "IMPORTS") : -1;
        int calls = store ? ei_foreign_inbound_edges(store, lp.project, bad[i], "CALLS") : -1;
        if (imports < 0 || calls < 0) {
            fprintf(stderr, "  [ts external pad=%d] decoy `%s` has no node\n", pad, bad[i]);
            bad_imports = bad_calls = -1;
            break;
        }
        bad_imports += imports;
        bad_calls += calls;
    }
    /* The alias import lands on helper.ts's module (its last segment is the
     * symbol's own name), so count IMPORTS into any node of that file. */
    int good_imports = store ? ei_inbound_edges_into_file(store, lp.project, "src/lib/helper.ts",
                                                          "IMPORTS")
                             : -1;
    int good_calls =
        store ? ei_inbound_edges_on(store, lp.project, "helper", "Function", "CALLS") : -1;
    int ok = bad_imports == 0 && bad_calls == 0 && good_imports >= 1 && good_calls >= 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts external pad=%d] stripe+headers+next foreign IMPORTS=%d CALLS=%d (want "
                "0/0); helper IMPORTS=%d CALLS=%d (want >=1/>=1)\n",
                pad, bad_imports, bad_calls, good_imports, good_calls);
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-25: disabled the package-import gate in resolve_import_strategies -> both legs red, 4 IMPORTS + 3 CALLS onto the decoys, alias edges kept
TEST(ei_ts_external_import_never_binds_project_symbol) {
    int sequential_ok = ei_ts_external_import_case(0);
    int parallel_ok = ei_ts_external_import_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* The call-side twin of the case above. A package value can reach a call
 * without the call's own file importing the package, and each shape left the
 * name-binding guard unable to rule out a same-named fake in a test file:
 *   - a project file holds the package object (`export const stripe = new
 *     Stripe()`) and the caller imports THAT, so the binding is a project one;
 *   - a project helper re-exports a package function (`import { randomUUID }
 *     from "crypto"; export { randomUUID }`) and the caller imports the helper;
 *   - a parameter named like the package object, in `param.ts`, whose sibling
 *     `param.test.ts` has a QN that `param.ts`'s module QN is a prefix of, so
 *     the fake read as the caller's own declaration;
 *   - a global (`fetch`) in a file with no import but an `export`, which is an
 *     ES module, not a script whose free names are other scripts' globals.
 * A barrel's genuine re-export (`export { shared } from "./shared"`) keeps its
 * caller. `pad` > MIN_FILES_FOR_PARALLEL(50) runs the parallel pipeline too. */
static int ei_ts_package_value_case(int pad) {
    enum { EI_TV_BASE = 20, EI_TV_MAX = EI_TV_BASE + 64 };
    static char names[EI_TV_MAX][32];
    EILangFile f[EI_TV_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\","
                                          "\"dependencies\":{\"next\":\"1\",\"stripe\":\"1\"}}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\","
                                           "\"paths\":{\"@/*\":[\"src/*\"]}}}\n"};
    f[n++] = (EILangFile){"src/lib/stripe.ts", "import Stripe from \"stripe\";\n\n"
                                               "export const stripe = new Stripe(\"key\");\n"};
    f[n++] = (EILangFile){"src/act/shared.ts", "export function shared(): number {\n"
                                               "  return 2;\n}\n"};
    f[n++] = (EILangFile){"src/act/helpers.ts", "import { randomUUID } from \"crypto\";\n"
                                                "import { revalidatePath } from \"next/cache\";\n\n"
                                                "export { shared } from \"./shared\";\n"
                                                "export { randomUUID, revalidatePath };\n"};
    /* A barrel that re-exports a DIRECTORY: the IMPORTS edge lands on the
     * Folder node, and the walk must continue into its index file. */
    f[n++] = (EILangFile){"src/feat/impl.ts", "export function featureThing(): number {\n"
                                              "  return 5;\n}\n"};
    f[n++] = (EILangFile){"src/feat/index.ts", "export * from \"./impl\";\n"};
    f[n++] = (EILangFile){"src/act/feat_Action.ts", "export * from \"../feat\";\n"};
    /* The SaaS app's shape: two names from one alias barrel, and the called one
     * also declared by test mocks, so the registry guesses by suffix. */
    f[n++] = (EILangFile){"src/cal/page.tsx",
                          "import { listThings, calData } from \"@/feat/cal_Action\";\n\n"
                          "export async function loadCal(): Promise<number> {\n"
                          "  return calData() + listThings();\n}\n"};
    f[n++] = (EILangFile){"src/cal/page.test.tsx", "function calData(): number {\n"
                                                   "  return 0;\n}\n\n"
                                                   "export const t = calData();\n"};
    f[n++] = (EILangFile){"src/other/cal.test.tsx", "function calData(): number {\n"
                                                    "  return 0;\n}\n\n"
                                                    "export const t = calData();\n"};
    f[n++] = (EILangFile){"src/feat/cal_Action.ts", "export * from \"./cal\";\n"};
    f[n++] = (EILangFile){"src/feat/cal/index.ts", "export * from \"./cal-data\";\n"
                                                   "export * from \"./cal-list\";\n"};
    f[n++] = (EILangFile){"src/feat/cal/cal-data.ts", "export function calData(): number {\n"
                                                      "  return 6;\n}\n"};
    f[n++] = (EILangFile){"src/feat/cal/cal-list.ts", "export function listThings(): number {\n"
                                                      "  return 7;\n}\n"};
    f[n++] = (EILangFile){"src/act/actions.ts",
                          "import { stripe } from \"@/lib/stripe\";\n"
                          "import { randomUUID, revalidatePath, shared } from \"./helpers\";\n"
                          "import { featureThing } from \"./feat_Action\";\n\n"
                          "export async function act(): Promise<number> {\n"
                          "  const c = await stripe.customers.create({});\n"
                          "  revalidatePath(\"/x\");\n"
                          "  return shared() + featureThing() + randomUUID().length + Number(c);\n"
                          "}\n"};
    f[n++] = (EILangFile){"src/act/param.ts", "import type Stripe from \"stripe\";\n\n"
                                              "export async function viaParam(stripe: Stripe): "
                                              "Promise<unknown> {\n"
                                              "  return stripe.customers.create({});\n}\n"};
    f[n++] = (EILangFile){"src/act/client.ts", "export async function get(u: string): "
                                               "Promise<unknown> {\n"
                                               "  return fetch(u);\n}\n"};
    /* A second `create`: qualified_suffix only arbitrates between several
     * same-name candidates, and a real tree always has more than one. */
    f[n++] = (EILangFile){"src/act/repo.ts", "export function create(): number {\n"
                                             "  return 4;\n}\n"};
    f[n++] = (EILangFile){"src/act/param.test.ts",
                          "const stripe = { customers: { create: async () => 1 } };\n\n"
                          "function randomUUID(): string {\n  return \"u\";\n}\n\n"
                          "function revalidatePath(p: string): void {\n  void p;\n}\n\n"
                          "async function fetch(u: string): Promise<string> {\n  return u;\n}\n\n"
                          "export const used = [stripe, randomUUID(), revalidatePath(\"/\"), "
                          "fetch(\"/\")];\n"};
    /* A call through a class field (`this.fetchImpl`, set from an option) is
     * guessed onto test fakes of the same name; inherited members (a method and
     * a property arrow on the base class) must keep their callers. */
    f[n++] = (EILangFile){"src/net/client.ts",
                          "type FetchLike = (u: string) => Promise<string>;\n\n"
                          "export class Client {\n"
                          "  private readonly fetchImpl: FetchLike;\n"
                          "  constructor(f?: FetchLike) {\n"
                          "    this.fetchImpl = f ?? (async (u: string) => u);\n  }\n"
                          "  async send(u: string): Promise<string> {\n"
                          "    return this.fetchImpl(u);\n  }\n}\n"};
    f[n++] = (EILangFile){"src/net/client.test.ts",
                          "import { Client } from \"./client\";\n\n"
                          "const fetchImpl = async (u: string): Promise<string> => u;\n\n"
                          "export const c = new Client(fetchImpl);\n"};
    f[n++] = (EILangFile){"src/other/saved.test.ts",
                          "async function fetchImpl(u: string): Promise<string> {\n"
                          "  return u;\n}\n\n"
                          "export const r = fetchImpl(\"/\");\n"};
    f[n++] = (EILangFile){"src/net/base.ts", "export class Base {\n"
                                             "  protected handler = (): number => 1;\n"
                                             "  protected step(): number {\n    return 2;\n  }\n}\n"};
    f[n++] = (EILangFile){"src/net/sub.ts", "import { Base } from \"./base\";\n\n"
                                            "export class Sub extends Base {\n"
                                            "  run(): number {\n"
                                            "    return this.handler() + this.step();\n  }\n}\n"};
    for (int i = 0; i < pad && n < EI_TV_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    /* Every fake lives in param.test.ts, which nothing imports, so ANY CALLS
     * edge onto one from another file is wrong. */
    const char *bad[] = {"create", "randomUUID", "revalidatePath", "fetch", "fetchImpl"};
    int bad_calls = 0;
    for (size_t i = 0; i < sizeof(bad) / sizeof(bad[0]); i++) {
        int calls = store ? ei_foreign_inbound_edges(store, lp.project, bad[i], "CALLS") : -1;
        if (calls < 0) {
            fprintf(stderr, "  [ts package value pad=%d] fake `%s` has no node\n", pad, bad[i]);
            bad_calls = -1;
            break;
        }
        if (calls > 0) {
            fprintf(stderr, "  [ts package value pad=%d] `%s` foreign CALLS=%d\n", pad, bad[i],
                    calls);
        }
        bad_calls += calls;
    }
    int good_calls =
        store ? ei_foreign_inbound_edges(store, lp.project, "shared", "CALLS") : -1;
    int dir_calls =
        store ? ei_foreign_inbound_edges(store, lp.project, "featureThing", "CALLS") : -1;
    /* calData: the real one in cal-data.ts must keep loadCal; foreign CALLS onto
     * any calData also count the two test mocks' own-file calls, so count only
     * the real declaration's inbound edges. */
    int cal_calls =
        store ? ei_inbound_edges_into_file(store, lp.project, "src/feat/cal/cal-data.ts", "CALLS")
              : -1;
    int base_calls =
        store ? ei_inbound_edges_into_file(store, lp.project, "src/net/base.ts", "CALLS") : -1;
    int ok = bad_calls == 0 && good_calls >= 1 && dir_calls >= 1 && cal_calls >= 1 &&
             base_calls >= 2;
    if (!ok) {
        fprintf(stderr,
                "  [ts package value pad=%d] fakes foreign CALLS=%d (want 0); shared CALLS=%d, "
                "featureThing CALLS=%d, calData CALLS=%d (want >=1 each); inherited CALLS=%d "
                "(want >=2)\n",
                pad, bad_calls, good_calls, dir_calls, cal_calls, base_calls);
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-25: reverted cbm_js_ts_binding_excludes_target to a08787ad -> both legs red, create 2 + randomUUID/revalidatePath/fetch/fetchImpl 1 each onto the fakes, shared/featureThing/calData/inherited kept
// mutation-checked 2026-10-25: disabled only the this./super. branch -> both legs red, fetchImpl 1 onto the fakes, inherited CALLS stay 2
TEST(ei_ts_package_value_never_binds_test_fake) {
    int sequential_ok = ei_ts_package_value_case(0);
    int parallel_ok = ei_ts_package_value_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* CALLS edges onto the Function `name` whose source is the node `from`; -1
 * when either is missing. */
static int ei_calls_between(cbm_store_t *store, const char *project, const char *from,
                            const char *name) {
    cbm_node_t *nodes = NULL;
    int count = 0;
    if (cbm_store_find_nodes_by_name(store, project, name, &nodes, &count) != CBM_STORE_OK) {
        return -1;
    }
    int64_t id = 0;
    for (int i = 0; i < count; i++) {
        if (nodes[i].label && strcmp(nodes[i].label, "Function") == 0) {
            id = nodes[i].id;
        }
    }
    cbm_store_free_nodes(nodes, count);
    if (id == 0) {
        return -1;
    }
    cbm_edge_t *edges = NULL;
    int n = 0;
    if (cbm_store_find_edges_by_target_type(store, id, "CALLS", &edges, &n) != CBM_STORE_OK) {
        return -1;
    }
    int hits = 0;
    for (int e = 0; e < n; e++) {
        cbm_node_t src = {0};
        if (cbm_store_find_node_by_id(store, edges[e].source_id, &src) == CBM_STORE_OK &&
            src.name && strcmp(src.name, from) == 0) {
            hits++;
        }
        cbm_node_free_fields(&src);
    }
    cbm_store_free_edges(edges, n);
    return hits;
}

/* A component made by a wrapper call (`const Button = React.forwardRef((p, ref)
 * => ...)`, `memo(...)`, `memo(forwardRef(...))`) had only a Variable node, so
 * `<Button/>` resolved to nothing: "who renders Button" answered nobody, and the
 * calls in its body sourced to the file. The arrow is now Function `Button`: JSX
 * uses from another file (alias and relative imports) and from its own file link
 * to it, its body's JSX sources to it, and no Variable of the same name remains.
 * `Glyph` is exported because a NON-exported top-level const is bound as a lexical
 * local in the TS resolver, which makes a same-file `<Glyph/>` fail closed for any
 * const component, wrapped or a plain arrow; that is a separate gap.
 * A call that is not a component wrapper (`makeThing(() => 1)`) stays a Variable.
 * `pad` > MIN_FILES_FOR_PARALLEL(50) runs the parallel pipeline too. */
static int ei_tsx_wrapped_component_case(int pad) {
    enum { EI_WC_BASE = 8, EI_WC_MAX = EI_WC_BASE + 64 };
    static char names[EI_WC_MAX][32];
    EILangFile f[EI_WC_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\","
                                          "\"dependencies\":{\"react\":\"18\"}}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\","
                                           "\"jsx\":\"react-jsx\","
                                           "\"paths\":{\"@/*\":[\"src/*\"]}}}\n"};
    f[n++] = (EILangFile){"src/ui/button.tsx",
                          "import * as React from \"react\";\n\n"
                          "type Props = { label: string };\n\n"
                          "export const Glyph = React.forwardRef<HTMLSpanElement, Props>(\n"
                          "  (p, ref) => (\n"
                          "  <span ref={ref}>{p.label}</span>\n));\n\n"
                          "export const Button = React.forwardRef<HTMLButtonElement, Props>(\n"
                          "  ({ label }, ref) => (\n"
                          "    <button ref={ref}>\n      <Glyph label={label} />\n    </button>\n"
                          "  ),\n);\n"
                          "Button.displayName = \"Button\";\n"};
    f[n++] = (EILangFile){"src/ui/card.tsx",
                          "import { forwardRef, memo } from \"react\";\n\n"
                          "export const Card = memo(\n"
                          "  forwardRef<HTMLDivElement, { title: string }>((p, ref) => (\n"
                          "    <div ref={ref}>{p.title}</div>\n  )),\n"
                          "  (a, b) => a.title === b.title,\n);\n"};
    f[n++] = (EILangFile){"src/ui/thing.ts", "function makeThing(f: () => number): number {\n"
                                             "  return f();\n}\n\n"
                                             "export const Thing = makeThing(() => 1);\n"};
    f[n++] = (EILangFile){"src/app/page.tsx",
                          "import { Button } from \"@/ui/button\";\n"
                          "import { Card } from \"../ui/card\";\n\n"
                          "export function Page() {\n"
                          "  return (\n    <main>\n      <Button label=\"go\" />\n"
                          "      <Card title=\"t\" />\n    </main>\n  );\n}\n"};
    for (int i = 0; i < pad && n < EI_WC_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int page_button = store ? ei_calls_between(store, lp.project, "Page", "Button") : -1;
    int page_card = store ? ei_calls_between(store, lp.project, "Page", "Card") : -1;
    int button_glyph = store ? ei_calls_between(store, lp.project, "Button", "Glyph") : -1;
    /* Only Function nodes may carry these names: a leftover Variable is a
     * second node for one component. */
    int dup_vars = 0;
    const char *comps[] = {"Button", "Card", "Glyph"};
    for (size_t i = 0; store && i < sizeof(comps) / sizeof(comps[0]); i++) {
        dup_vars += ei_inbound_edges_on(store, lp.project, comps[i], "Variable", "CALLS") >= 0;
    }
    int thing_fn = store ? ei_inbound_edges_on(store, lp.project, "Thing", "Function", "CALLS") : 0;
    int thing_var =
        store ? ei_inbound_edges_on(store, lp.project, "Thing", "Variable", "CALLS") : -1;
    int ok = page_button >= 1 && page_card >= 1 && button_glyph >= 1 && dup_vars == 0 &&
             thing_fn == -1 && thing_var >= 0;
    if (!ok) {
        fprintf(stderr,
                "  [tsx wrapped component pad=%d] Page->Button=%d Page->Card=%d "
                "Button->Glyph=%d (want >=1 each); Variable duplicates=%d (want 0); "
                "Thing Function=%d (want -1, none) Variable=%d (want >=0)\n",
                pad, page_button, page_card, button_glyph, dup_vars, thing_fn, thing_var);
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-25: wrapper callee never matches -> both legs red, no Function for Button/Card/Glyph and 3 Variables back
// mutation-checked 2026-10-25: TS resolver does not name the wrapped arrow -> both legs red, Button->Glyph 0, cross-file links kept
TEST(ei_tsx_wrapped_component_is_a_function) {
    int sequential_ok = ei_tsx_wrapped_component_case(0);
    int parallel_ok = ei_tsx_wrapped_component_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* CALLS edges from a node named `from` onto the Function named `name` whose QN
 * ends with `qn_suffix` (several Functions may share the name); -1 when that
 * Function is missing. */
static int ei_calls_to_qn(cbm_store_t *store, const char *project, const char *from,
                          const char *name, const char *qn_suffix) {
    cbm_node_t *nodes = NULL;
    int count = 0;
    if (cbm_store_find_nodes_by_name(store, project, name, &nodes, &count) != CBM_STORE_OK) {
        return -1;
    }
    int64_t id = 0;
    size_t sl = strlen(qn_suffix);
    for (int i = 0; i < count; i++) {
        const char *qn = nodes[i].qualified_name;
        size_t ql = qn ? strlen(qn) : 0;
        if (nodes[i].label && strcmp(nodes[i].label, "Function") == 0 && ql >= sl &&
            strcmp(qn + ql - sl, qn_suffix) == 0) {
            id = nodes[i].id;
        }
    }
    cbm_store_free_nodes(nodes, count);
    if (id == 0) {
        return -1;
    }
    cbm_edge_t *edges = NULL;
    int n = 0;
    if (cbm_store_find_edges_by_target_type(store, id, "CALLS", &edges, &n) != CBM_STORE_OK) {
        return -1;
    }
    int hits = 0;
    for (int e = 0; e < n; e++) {
        cbm_node_t src = {0};
        if (cbm_store_find_node_by_id(store, edges[e].source_id, &src) == CBM_STORE_OK &&
            src.name && strcmp(src.name, from) == 0) {
            hits++;
        }
        cbm_node_free_fields(&src);
    }
    cbm_store_free_edges(edges, n);
    return hits;
}

/* `import { X } from './barrel'` where the barrel only re-exports X named the
 * barrel's module, which defines nothing, so calls and `<X/>` through it linked
 * only when X's name happened to be unique in the project (and JSX never). The
 * import now resolves through the barrel's re-exports to the defining module:
 * a folder `index.ts` re-exporting by name and by `export *`, and a sibling file
 * re-exporting from elsewhere (a SaaS app's `*-helpers.ts`) while another
 * file defines a function of the same name, which must not get the call.
 * `pad` > MIN_FILES_FOR_PARALLEL(50) runs the parallel pipeline too. */
static int ei_ts_barrel_reexport_case(int pad) {
    enum { EI_BR_BASE = 12, EI_BR_MAX = EI_BR_BASE + 64 };
    static char names[EI_BR_MAX][32];
    EILangFile f[EI_BR_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\","
                                           "\"jsx\":\"react-jsx\","
                                           "\"paths\":{\"@/*\":[\"src/*\"]}}}\n"};
    f[n++] = (EILangFile){"src/lib/provider/merchant.ts",
                          "export function merchantContext(id: string): string {\n"
                          "  return id;\n}\n"};
    f[n++] = (EILangFile){"src/lib/provider/index.ts",
                          "export { merchantContext } from \"./merchant\";\n"
                          "export function ownFn(): number {\n  return 2;\n}\n"};
    f[n++] = (EILangFile){"src/ui/heart/button.tsx",
                          "export function HeartButton() {\n  return <button />;\n}\n"};
    f[n++] = (EILangFile){"src/ui/heart/icon.tsx", "export const HeartIcon = () => <svg />;\n"};
    f[n++] = (EILangFile){"src/ui/heart/index.ts", "export { HeartButton } from \"./button\";\n"
                                                   "export * from \"./icon\";\n"};
    f[n++] = (EILangFile){"src/actions/session/helpers.ts",
                          "export async function requireManager(id: string) {\n"
                          "  return id;\n}\n"};
    f[n++] = (EILangFile){"src/actions/ladder/helpers.ts",
                          "export { requireManager } from \"../session/helpers\";\n"};
    f[n++] = (EILangFile){"src/actions/config.ts",
                          "export async function requireManager(id: string) {\n"
                          "  return id + \"!\";\n}\n"};
    f[n++] = (EILangFile){"src/actions/ladder/rounds.ts",
                          "import { requireManager } from \"./helpers\";\n\n"
                          "export async function planRound() {\n"
                          "  return requireManager(\"x\");\n}\n"};
    f[n++] = (EILangFile){"src/app/page.tsx",
                          "import { merchantContext, ownFn } from \"@/lib/provider\";\n"
                          "import { HeartButton, HeartIcon } from \"../ui/heart\";\n\n"
                          "export function Page() {\n  merchantContext(\"a\");\n  ownFn();\n"
                          "  return (\n    <main>\n      <HeartButton />\n      <HeartIcon />\n"
                          "    </main>\n  );\n}\n"};
    for (int i = 0; i < pad && n < EI_BR_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int merchant = store ? ei_calls_to_qn(store, lp.project, "Page", "merchantContext",
                                          "provider.merchant.merchantContext")
                         : -1;
    int own = store ? ei_calls_to_qn(store, lp.project, "Page", "ownFn", "provider.ownFn") : -1;
    int button = store ? ei_calls_to_qn(store, lp.project, "Page", "HeartButton",
                                        "heart.button.HeartButton")
                       : -1;
    int icon = store ? ei_calls_to_qn(store, lp.project, "Page", "HeartIcon",
                                      "heart.icon.HeartIcon")
                     : -1;
    int manager = store ? ei_calls_to_qn(store, lp.project, "planRound", "requireManager",
                                         "session.helpers.requireManager")
                        : -1;
    int wrong_manager = store ? ei_calls_to_qn(store, lp.project, "planRound", "requireManager",
                                               "actions.config.requireManager")
                              : -1;
    int ok = merchant >= 1 && own >= 1 && button >= 1 && icon >= 1 && manager >= 1 &&
             wrong_manager == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts barrel re-export pad=%d] Page->merchantContext=%d Page->ownFn=%d "
                "Page->HeartButton=%d Page->HeartIcon=%d planRound->session requireManager=%d "
                "(want >=1 each); planRound->config requireManager=%d (want 0)\n",
                pad, merchant, own, button, icon, manager, wrong_manager);
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-26: import-map helper returns the barrel -> both legs red, HeartButton/HeartIcon/requireManager 0, direct imports kept
// mutation-checked 2026-10-26: re-exports not recorded -> both legs red, the same three links 0

/* CALLS edges from `from` onto the Function whose QN ends with `qn_suffix`
 * that the TS resolver itself emitted (strategy lsp_ts*), so a later name
 * guess cannot satisfy or mask the count; -1 when that Function is missing. */
static int ei_ts_resolved_calls_to_qn(cbm_store_t *store, const char *project, const char *from,
                                      const char *name, const char *qn_suffix) {
    cbm_node_t *nodes = NULL;
    int count = 0;
    if (cbm_store_find_nodes_by_name(store, project, name, &nodes, &count) != CBM_STORE_OK) {
        return -1;
    }
    int64_t id = 0;
    size_t sl = strlen(qn_suffix);
    for (int i = 0; i < count; i++) {
        const char *qn = nodes[i].qualified_name;
        size_t ql = qn ? strlen(qn) : 0;
        if (nodes[i].label && strcmp(nodes[i].label, "Function") == 0 && ql >= sl &&
            strcmp(qn + ql - sl, qn_suffix) == 0) {
            id = nodes[i].id;
        }
    }
    cbm_store_free_nodes(nodes, count);
    if (id == 0) {
        return -1;
    }
    cbm_edge_t *edges = NULL;
    int n = 0;
    if (cbm_store_find_edges_by_target_type(store, id, "CALLS", &edges, &n) != CBM_STORE_OK) {
        return -1;
    }
    int hits = 0;
    for (int e = 0; e < n; e++) {
        const char *props = edges[e].properties_json ? edges[e].properties_json : "";
        cbm_node_t src = {0};
        if (strstr(props, "\"lsp_ts") &&
            cbm_store_find_node_by_id(store, edges[e].source_id, &src) == CBM_STORE_OK &&
            src.name && strcmp(src.name, from) == 0) {
            hits++;
        }
        cbm_node_free_fields(&src);
    }
    cbm_store_free_edges(edges, n);
    return hits;
}

/* Two `export *` sources that both define `pick` leave the import undecided:
 * the resolver must not pick either one (a later name guess may still link,
 * which is a separate, known gap). And two barrels that `export *` each other
 * must not loop: a name defined in one still resolves through the other. */
static int ei_ts_barrel_ambiguous_and_cycle_case(void) {
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"},
        {"src/ui/a.ts", "export function pick(): number {\n  return 1;\n}\n"},
        {"src/ui/b.ts", "export function pick(): number {\n  return 2;\n}\n"},
        {"src/ui/index.ts", "export * from \"./a\";\nexport * from \"./b\";\n"},
        {"src/app.ts", "import { pick } from \"./ui\";\n\n"
                       "export function caller() {\n  return pick();\n}\n"},
        {"src/c/one.ts",
         "export * from \"./two\";\nexport function fromOne(): number {\n  return 1;\n}\n"},
        {"src/c/two.ts", "export * from \"./one\";\n"},
        {"src/use.ts", "import { fromOne } from \"./c/two\";\n\n"
                       "export function user() {\n  return fromOne();\n}\n"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    int to_a = store ? ei_ts_resolved_calls_to_qn(store, lp.project, "caller", "pick", "ui.a.pick")
                     : -1;
    int to_b = store ? ei_ts_resolved_calls_to_qn(store, lp.project, "caller", "pick", "ui.b.pick")
                     : -1;
    int cycle = store ? ei_ts_resolved_calls_to_qn(store, lp.project, "user", "fromOne",
                                                   "c.one.fromOne")
                      : -1;
    int ok = to_a == 0 && to_b == 0 && cycle >= 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts barrel ambiguous/cycle] resolver caller->a.pick=%d caller->b.pick=%d "
                "(want 0 each); user->one.fromOne=%d (want >=1)\n",
                to_a, to_b, cycle);
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-27: walk accepts two definers (keeps the last) -> red, caller->b.pick=1 names the guessed definer; the cycle half is not mutation-proven (the depth cap alone also terminates)
TEST(ei_ts_barrel_ambiguous_star_and_cycle) {
    ASSERT_TRUE(ei_ts_barrel_ambiguous_and_cycle_case());
    PASS();
}

/* A SaaS app's data layer: `lib/data/index.ts` re-exports each module as a
 * namespace (`export * as giftCard from './gift-card'`) and callers write
 * `import * as dal from '@/lib/data'; dal.giftCard.findUnique()`. The barrel
 * defines nothing, so these calls had no link at all. They now follow the
 * re-exports: through a namespace import (two segments, and one segment to a
 * named re-export), and through a named import of the namespace. A sibling
 * namespace defining the same name must not get the call, and a name two
 * `export *` sources both define gets no re-export link (an older name guess
 * may still link it; that gap is not this one). Namespaces are named unlike
 * their files and `isV2Enabled` is defined twice, so no suffix or unique-name
 * guess can pass the test in its place. A helper that passes the namespace
 * on (`import * as dal from '@/lib/data'; export { dal, dal as store }`, PB
 * Heart's `*-helpers.ts`) is followed the same way, under either name, and so
 * is a named or default import a helper passes on (`requireUser`, `notify as
 * ping`), each with a same-named decoy elsewhere. `pad` > 50 runs the parallel
 * pipeline too. */
static int ei_calls_by_strategy(cbm_store_t *store, const char *project, const char *from,
                                const char *name, const char *qn_suffix, const char *strategy) {
    cbm_node_t *nodes = NULL;
    int count = 0;
    if (cbm_store_find_nodes_by_name(store, project, name, &nodes, &count) != CBM_STORE_OK) {
        return -1;
    }
    int64_t id = 0;
    size_t sl = strlen(qn_suffix);
    for (int i = 0; i < count; i++) {
        const char *qn = nodes[i].qualified_name;
        size_t ql = qn ? strlen(qn) : 0;
        if (ql >= sl && strcmp(qn + ql - sl, qn_suffix) == 0) {
            id = nodes[i].id;
        }
    }
    cbm_store_free_nodes(nodes, count);
    if (id == 0) {
        return -1;
    }
    cbm_edge_t *edges = NULL;
    int n = 0;
    if (cbm_store_find_edges_by_target_type(store, id, "CALLS", &edges, &n) != CBM_STORE_OK) {
        return -1;
    }
    char want[128];
    snprintf(want, sizeof(want), "\"strategy\":\"%s\"", strategy);
    int hits = 0;
    for (int e = 0; e < n; e++) {
        const char *props = edges[e].properties_json ? edges[e].properties_json : "";
        cbm_node_t src = {0};
        if (strstr(props, want) &&
            cbm_store_find_node_by_id(store, edges[e].source_id, &src) == CBM_STORE_OK &&
            src.name && strcmp(src.name, from) == 0) {
            hits++;
        }
        cbm_node_free_fields(&src);
    }
    cbm_store_free_edges(edges, n);
    return hits;
}

static int ei_ts_namespace_barrel_case(int pad) {
    enum { EI_NB_BASE = 18, EI_NB_MAX = EI_NB_BASE + 64 };
    static char names[EI_NB_MAX][32];
    EILangFile f[EI_NB_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\","
                                           "\"paths\":{\"@/*\":[\"src/*\"]}}}\n"};
    f[n++] = (EILangFile){"src/lib/data/gift-card.ts",
                          "export async function findUnique(id: string): Promise<string> {\n"
                          "  return id;\n}\n"};
    f[n++] = (EILangFile){"src/lib/data/court.ts",
                          "export async function findUnique(id: string): Promise<string> {\n"
                          "  return id + \"c\";\n}\n"};
    f[n++] = (EILangFile){"src/lib/data/flags.ts",
                          "export function isV2Enabled(): boolean {\n  return true;\n}\n"};
    f[n++] = (EILangFile){"src/legacy/flags.ts",
                          "export function isV2Enabled(): boolean {\n  return false;\n}\n"};
    f[n++] = (EILangFile){"src/lib/data/index.ts", "export { isV2Enabled } from \"./flags\";\n"
                                                   "export * as giftCard from \"./gift-card\";\n"
                                                   "export * as courtDal from \"./court\";\n"};
    f[n++] = (EILangFile){"src/lib/pick/a.ts", "export function pick(): number {\n  return 1;\n}\n"};
    f[n++] = (EILangFile){"src/lib/pick/b.ts", "export function pick(): number {\n  return 2;\n}\n"};
    f[n++] = (EILangFile){"src/lib/pick/index.ts", "export * from \"./a\";\nexport * from \"./b\";\n"};
    f[n++] = (EILangFile){"src/app/handlers.ts",
                          "import * as dal from \"@/lib/data\";\n"
                          "import * as picks from \"@/lib/pick\";\n\n"
                          "export async function handleGift(id: string) {\n"
                          "  await dal.giftCard.findUnique(id);\n"
                          "  picks.pick();\n"
                          "  return dal.isV2Enabled();\n}\n"};
    f[n++] = (EILangFile){"src/app/named.ts", "import { courtDal } from \"@/lib/data\";\n\n"
                                              "export function readCourt(id: string) {\n"
                                              "  return courtDal.findUnique(id);\n}\n"};
    f[n++] = (EILangFile){"src/lib/auth/user.ts",
                          "export async function requireUser(): Promise<string> {\n"
                          "  return \"u\";\n}\n"};
    f[n++] = (EILangFile){"src/legacy/user.ts",
                          "export async function requireUser(): Promise<string> {\n"
                          "  return \"l\";\n}\n"};
    f[n++] = (EILangFile){"src/lib/notify.ts",
                          "export default function notify(): number {\n  return 1;\n}\n"};
    f[n++] = (EILangFile){"src/legacy/notify.ts",
                          "export default function notify(): number {\n  return 2;\n}\n"};
    f[n++] = (EILangFile){"src/app/helpers.ts",
                          "import * as dal from \"@/lib/data\";\n"
                          "import { requireUser } from \"@/lib/auth/user\";\n"
                          "import notify from \"@/lib/notify\";\n\n"
                          "export { dal, dal as store, requireUser, notify as ping };\n"};
    f[n++] = (EILangFile){"src/app/via-helper.ts",
                          "import { dal, store, requireUser, ping } from \"./helpers\";\n\n"
                          "export async function viaNamed() {\n"
                          "  await requireUser();\n"
                          "  return ping();\n}\n\n"
                          "export function viaHelper(id: string) {\n"
                          "  return dal.giftCard.findUnique(id);\n}\n\n"
                          "export function viaAlias(id: string) {\n"
                          "  return store.courtDal.findUnique(id);\n}\n"};
    for (int i = 0; i < pad && n < EI_NB_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int gift = store ? ei_calls_to_qn(store, lp.project, "handleGift", "findUnique",
                                      "gift-card.findUnique")
                     : -1;
    int gift_wrong = store ? ei_calls_to_qn(store, lp.project, "handleGift", "findUnique",
                                            "data.court.findUnique")
                           : -1;
    int flag = store ? ei_calls_to_qn(store, lp.project, "handleGift", "isV2Enabled",
                                      "data.flags.isV2Enabled")
                     : -1;
    int pick_a = store ? ei_calls_to_qn(store, lp.project, "handleGift", "pick", "pick.a.pick")
                       : -1;
    int pick_b = store ? ei_calls_to_qn(store, lp.project, "handleGift", "pick", "pick.b.pick")
                       : -1;
    int court = store ? ei_calls_to_qn(store, lp.project, "readCourt", "findUnique",
                                       "data.court.findUnique")
                      : -1;
    int court_wrong = store ? ei_calls_to_qn(store, lp.project, "readCourt", "findUnique",
                                             "gift-card.findUnique")
                            : -1;
    int helper = store ? ei_calls_to_qn(store, lp.project, "viaHelper", "findUnique",
                                        "gift-card.findUnique")
                       : -1;
    int helper_wrong = store ? ei_calls_to_qn(store, lp.project, "viaHelper", "findUnique",
                                              "data.court.findUnique")
                             : -1;
    int alias = store ? ei_calls_to_qn(store, lp.project, "viaAlias", "findUnique",
                                       "data.court.findUnique")
                      : -1;
    int alias_wrong = store ? ei_calls_to_qn(store, lp.project, "viaAlias", "findUnique",
                                             "gift-card.findUnique")
                            : -1;
    int named = store ? ei_calls_to_qn(store, lp.project, "viaNamed", "requireUser",
                                       "lib.auth.user.requireUser")
                      : -1;
    int named_wrong = store ? ei_calls_to_qn(store, lp.project, "viaNamed", "requireUser",
                                             "legacy.user.requireUser")
                            : -1;
    int dflt =
        store ? ei_calls_to_qn(store, lp.project, "viaNamed", "notify", "lib.notify.notify") : -1;
    int dflt_wrong =
        store ? ei_calls_to_qn(store, lp.project, "viaNamed", "notify", "legacy.notify.notify")
              : -1;
    int ok = gift >= 1 && gift_wrong == 0 && flag >= 1 && pick_a == 0 && pick_b == 0 &&
             court >= 1 && court_wrong == 0 && helper >= 1 && helper_wrong == 0 && alias >= 1 &&
             alias_wrong == 0 && named >= 1 && named_wrong == 0 && dflt >= 1 && dflt_wrong == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts namespace barrel pad=%d] handleGift->giftCard.findUnique=%d "
                "handleGift->isV2Enabled=%d readCourt->court.findUnique=%d (want >=1 each); "
                "handleGift->court.findUnique=%d readCourt->giftCard.findUnique=%d "
                "handleGift->a.pick=%d handleGift->b.pick=%d (want 0 each); "
                "viaHelper->giftCard=%d viaAlias->court=%d (want >=1 each); "
                "viaHelper->court=%d viaAlias->giftCard=%d (want 0 each); "
                "viaNamed->lib requireUser=%d viaNamed->lib notify=%d (want >=1 each); "
                "viaNamed->legacy requireUser=%d viaNamed->legacy notify=%d (want 0 each)\n",
                pad, gift, flag, court, gift_wrong, court_wrong, pick_a, pick_b, helper, alias,
                helper_wrong, alias_wrong, named, dflt, named_wrong, dflt_wrong);
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-30: `export * as` not recorded -> both legs red, giftCard and courtDal links 0
// mutation-checked 2026-10-30: walk does not take `*` as the module -> both legs red, the same two links 0
// mutation-checked 2026-10-30: sequential call pass skips the barrel walk -> sequential leg red, giftCard 0; parallel kept
// mutation-checked 2026-10-30: parallel call pass skips the barrel walk -> parallel leg red, giftCard 0; sequential kept
// mutation-checked 2026-10-30: named import of a namespace keeps the barrel -> both legs red, courtDal 0; giftCard kept
// (the isV2Enabled leg stays green under all five: an older import-map match resolves it)
// mutation-checked 2026-10-31 (index version 26): a pass that skips the walk for a pending namespace suffix -> that pass's leg red, isV2Enabled=0: the link now comes only through the exact walk
// mutation-checked 2026-10-31: ambiguous namespace suffix match kept (cbm_js_ts_named_import_suffix_mismatch) -> both legs red, handleGift->a.pick=1; isV2Enabled kept 1 (a refusal of every sibling-file match turned it 0, run star1)
// mutation-checked 2026-10-30: no import pass-through recorded -> both legs red, viaHelper, viaAlias, viaNamed links 0
// mutation-checked 2026-10-30: named import passed on not recorded -> both legs red, viaNamed->requireUser 0; notify kept
// mutation-checked 2026-10-30: default import passed on not recorded -> both legs red, viaNamed->notify 0; requireUser kept
// mutation-checked 2026-10-30: renamed pass-through recorded under the import's name -> both legs red, viaAlias and viaNamed->notify (ping) 0
TEST(ei_ts_namespace_barrel_member_calls) {
    int sequential_ok = ei_ts_namespace_barrel_case(0);
    int parallel_ok = ei_ts_namespace_barrel_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A SaaS app's e2e runner: `const m = await import('@/actions/events_Action');
 * m.deleteEvent()`, where events_Action only re-exports (`export * from
 * './events'` -> `export * from './crud'`). The resolver knows `m` is that
 * module but has no graph to follow re-exports, so these calls had no link.
 * `getAction` rebinds `m` to a DIFFERENT barrel in each case, both exporting a
 * `deleteEvent`, so each call must take its own module: joined by occurrence,
 * never by name. `pad` > 50 runs the parallel pipeline too. */
static int ei_ts_dynamic_import_barrel_case(int pad) {
    enum { EI_DB_BASE = 8, EI_DB_MAX = EI_DB_BASE + 64 };
    static char names[EI_DB_MAX][32];
    EILangFile f[EI_DB_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\","
                                           "\"paths\":{\"@/*\":[\"src/*\"]}}}\n"};
    f[n++] = (EILangFile){"src/actions/events/crud.ts",
                          "export async function deleteEvent(id: string): Promise<string> {\n"
                          "  return id;\n}\n"};
    f[n++] = (EILangFile){"src/actions/events/index.ts", "export * from \"./crud\";\n"};
    f[n++] = (EILangFile){"src/actions/events_Action.ts", "export * from \"./events\";\n"};
    f[n++] = (EILangFile){"src/actions/other.ts",
                          "export async function deleteEvent(id: string): Promise<string> {\n"
                          "  return id + \"o\";\n}\n"};
    f[n++] = (EILangFile){"src/actions/other_Action.ts", "export * from \"./other\";\n"};
    f[n++] = (EILangFile){"src/runner.ts",
                          "export async function getAction(name: string) {\n"
                          "  switch (name) {\n"
                          "    case \"a\": {\n"
                          "      const m = await import(\"@/actions/events_Action\");\n"
                          "      return (id: string) => m.deleteEvent(id);\n"
                          "    }\n"
                          "    case \"b\": {\n"
                          "      const m = await import(\"@/actions/other_Action\");\n"
                          "      return (id: string) => m.deleteEvent(id);\n"
                          "    }\n"
                          "  }\n"
                          "  return null;\n}\n\n"
                          "export async function teardown() {\n"
                          "  const events = await import(\"@/actions/events_Action\");\n"
                          "  await events.deleteEvent(\"x\");\n}\n"};
    for (int i = 0; i < pad && n < EI_DB_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int tear = store ? ei_calls_by_strategy(store, lp.project, "teardown", "deleteEvent",
                                            "events.crud.deleteEvent", "dynamic_import_reexport")
                     : -1;
    int tear_wrong = store ? ei_calls_to_qn(store, lp.project, "teardown", "deleteEvent",
                                            "actions.other.deleteEvent")
                           : -1;
    int get_a = store ? ei_calls_by_strategy(store, lp.project, "getAction", "deleteEvent",
                                             "events.crud.deleteEvent", "dynamic_import_reexport")
                      : -1;
    int get_b = store ? ei_calls_by_strategy(store, lp.project, "getAction", "deleteEvent",
                                             "actions.other.deleteEvent", "dynamic_import_reexport")
                      : -1;
    int ok = tear >= 1 && tear_wrong == 0 && get_a >= 1 && get_b >= 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts dynamic import barrel pad=%d] teardown->crud.deleteEvent=%d "
                "getAction->crud.deleteEvent=%d getAction->other.deleteEvent=%d (want >=1 each, "
                "strategy dynamic_import_reexport); teardown->other.deleteEvent=%d (want 0)\n",
                pad, tear, get_a, get_b, tear_wrong);
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-30: resolver leaves no module+name row -> both legs red, all three links 0
// mutation-checked 2026-10-30: sequential call pass ignores the row -> sequential leg red, all three 0; parallel kept
// mutation-checked 2026-10-30: parallel call pass ignores the row -> parallel leg red, all three 0; sequential kept
// mutation-checked 2026-10-30: row joined by name, not occurrence -> both legs red, getAction's two calls 0 (rows disagree); teardown kept
TEST(ei_ts_dynamic_import_through_barrel) {
    int sequential_ok = ei_ts_dynamic_import_barrel_case(0);
    int parallel_ok = ei_ts_dynamic_import_barrel_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

static void ei_put_file(const char *dir, const char *rel, const char *mode, const char *text) {
    char path[700];
    snprintf(path, sizeof(path), "%s/%s", dir, rel);
    FILE *fp = fopen(path, mode);
    if (fp) {
        fputs(text, fp);
        fclose(fp);
    }
}

enum { EI_INCR_PAGE = 0, EI_INCR_TOGETHER = 1, EI_INCR_REPOINT = 2 };

/* The barrel links must survive an INCREMENTAL refresh, not only a full
 * index. PAGE and TOGETHER take the closure-repair route, which loads the
 * unchanged files from the stored graph:
 *   PAGE      the importer alone is edited;
 *   TOGETHER  the importer AND the files behind both barrels are edited, so
 *             the purge drops the barrels' hops to them. `lib/helpers.ts` is
 *             a plain-import pass-through (`import { sendEmail } ...; export
 *             { sendEmail }`, a SaaS app's events-helpers shape), recorded as a
 *             re-export of the edited `email/send.ts`, so it is re-read with
 *             the barrels;
 *   REPOINT   the barrel is edited to re-export HeartButton from another
 *             file, so the importer must move to the new definer. A changed
 *             export line changes the TS doc-link scope, which is not
 *             repairable file by file (doc_links_ts.c tr_removable), so the
 *             refresh is a full rebuild and no stale link survives. If that
 *             rule ever becomes repairable, this route assertion fails: the
 *             importers then need the barrel's re-export list in its surface
 *             fingerprint, or they keep the old definer.
 * `export { HeartBadge } from "./HeartBadge"` (name = file stem) is the
 * SaaS app shape whose re-export record lost an edge-dedup tie. Untouched
 * filler files keep the closure under the repair budget (30% of the files):
 * without them TOGETHER's nine-file closure is most of a twelve-file project,
 * which no real repository edit resembles. */
static int ei_ts_barrel_incremental_case(int variant) {
    enum { EI_INCR_PAD = 24 };
    static char pad_names[EI_INCR_PAD][32];
    EILangFile base[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\",\"jsx\":\"react-jsx\","
                          "\"paths\":{\"@/*\":[\"src/*\"]}}}\n"},
        {"src/lib/provider/merchant.ts",
         "export function merchantContext(id: string): string {\n  return id;\n}\n"},
        {"src/lib/provider/index.ts", "export { merchantContext } from \"./merchant\";\n"
                                      "export function ownFn(): number {\n  return 2;\n}\n"},
        {"src/lib/email/send.ts",
         "export function sendEmail(to: string): string {\n  return to;\n}\n"},
        {"src/lib/helpers.ts",
         "import { sendEmail } from \"./email/send\";\n\nexport { sendEmail };\n"},
        {"src/ui/heart/button.tsx", "export function HeartButton() {\n  return <button />;\n}\n"},
        {"src/ui/heart/button2.tsx", "export function HeartButton() {\n  return <a />;\n}\n"},
        {"src/ui/heart/icon.tsx", "export const HeartIcon = () => <svg />;\n"},
        {"src/ui/heart/HeartBadge.tsx", "export function HeartBadge() {\n  return <b />;\n}\n"},
        {"src/ui/heart/index.ts",
         "export { HeartButton } from \"./button\";\nexport * from \"./icon\";\n"
         "export { HeartBadge } from \"./HeartBadge\";\n"},
        {"src/app/page.tsx",
         "import { merchantContext, ownFn } from \"@/lib/provider\";\n"
         "import { HeartButton, HeartIcon, HeartBadge } from \"../ui/heart\";\n"
         "import { sendEmail } from \"@/lib/helpers\";\n\n"
         "export function Page() {\n  merchantContext(\"a\");\n  ownFn();\n  sendEmail(\"b\");\n"
         "  return (\n    <main>\n      <HeartButton />\n      <HeartIcon />\n"
         "      <HeartBadge />\n    </main>\n  );\n}\n"},
    };
    enum { EI_INCR_BASE = (int)(sizeof(base) / sizeof(base[0])) };
    EILangFile f[EI_INCR_BASE + EI_INCR_PAD];
    int n = 0;
    for (; n < EI_INCR_BASE; n++) {
        f[n] = base[n];
    }
    for (int i = 0; i < EI_INCR_PAD; i++) {
        snprintf(pad_names[i], sizeof(pad_names[i]), "src/pad/mod_%02d.ts", i);
        f[n++] = (EILangFile){pad_names[i], "export function filler(): number {\n  return 0;\n}\n"};
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int full_merchant = store ? ei_calls_to_qn(store, lp.project, "Page", "merchantContext",
                                               "provider.merchant.merchantContext")
                              : -1;
    int full_badge = store ? ei_calls_to_qn(store, lp.project, "Page", "HeartBadge",
                                            "heart.HeartBadge.HeartBadge")
                           : -1;
    int full_email =
        store ? ei_calls_to_qn(store, lp.project, "Page", "sendEmail", "email.send.sendEmail") : -1;
    if (store) {
        cbm_store_close(store);
        store = NULL;
    }
    if (variant == EI_INCR_REPOINT) {
        ei_put_file(lp.tmpdir, "src/ui/heart/index.ts", "wb",
                    "export { HeartButton } from \"./button2\";\nexport * from \"./icon\";\n"
                    "export { HeartBadge } from \"./HeartBadge\";\n");
    } else {
        ei_put_file(lp.tmpdir, "src/app/page.tsx", "ab", "// edited\n");
    }
    if (variant == EI_INCR_TOGETHER) {
        ei_put_file(lp.tmpdir, "src/ui/heart/button.tsx", "ab", "// edited\n");
        ei_put_file(lp.tmpdir, "src/ui/heart/icon.tsx", "ab", "// edited\n");
        ei_put_file(lp.tmpdir, "src/ui/heart/HeartBadge.tsx", "ab", "// edited\n");
        ei_put_file(lp.tmpdir, "src/lib/provider/merchant.ts", "ab", "// edited\n");
        ei_put_file(lp.tmpdir, "src/lib/email/send.ts", "ab", "// edited\n");
    }
    cbm_pipeline_incremental_test_reset_faults();
    cbm_pipeline_t *p = cbm_pipeline_new(lp.tmpdir, lp.dbpath, CBM_MODE_FULL);
    int rc = p ? cbm_pipeline_run(p) : -1;
    if (p) {
        cbm_pipeline_free(p);
    }
    cbm_incremental_route_t route = cbm_pipeline_incremental_test_last_route();
    store = cbm_store_open_path(lp.dbpath);
    int merchant = store ? ei_calls_to_qn(store, lp.project, "Page", "merchantContext",
                                          "provider.merchant.merchantContext")
                         : -1;
    int own = store ? ei_calls_to_qn(store, lp.project, "Page", "ownFn", "provider.ownFn") : -1;
    const char *button_qn =
        variant == EI_INCR_REPOINT ? "heart.button2.HeartButton" : "heart.button.HeartButton";
    int button = store ? ei_ts_resolved_calls_to_qn(store, lp.project, "Page", "HeartButton",
                                                    button_qn)
                       : -1;
    int stale = variant == EI_INCR_REPOINT && store
                    ? ei_ts_resolved_calls_to_qn(store, lp.project, "Page", "HeartButton",
                                                 "heart.button.HeartButton")
                    : 0;
    int icon = store ? ei_calls_to_qn(store, lp.project, "Page", "HeartIcon",
                                      "heart.icon.HeartIcon")
                     : -1;
    int badge = store ? ei_calls_to_qn(store, lp.project, "Page", "HeartBadge",
                                       "heart.HeartBadge.HeartBadge")
                      : -1;
    int email =
        store ? ei_calls_to_qn(store, lp.project, "Page", "sendEmail", "email.send.sendEmail") : -1;
    cbm_incremental_route_t want_route = variant == EI_INCR_REPOINT
                                             ? CBM_INCREMENTAL_ROUTE_FORCED_FULL
                                             : CBM_INCREMENTAL_ROUTE_CLOSURE_REPAIR;
    int ok = full_merchant >= 1 && full_badge >= 1 && full_email >= 1 && rc == 0 &&
             route == want_route && merchant >= 1 && own >= 1 && button >= 1 && stale == 0 &&
             icon >= 1 && badge >= 1 && email >= 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts barrel incremental v%d] full Page->merchantContext=%d Page->HeartBadge=%d; "
                "after edit rc=%d route=%d (want %d) Page->merchantContext=%d Page->ownFn=%d "
                "Page->%s(resolver)=%d Page->HeartIcon=%d Page->HeartBadge=%d (want >=1 each); "
                "Page->old HeartButton(resolver)=%d (want 0); "
                "Page->sendEmail full=%d after=%d (want >=1 each)\n",
                variant, full_merchant, full_badge, rc, (int)route, (int)want_route, merchant,
                own, button_qn, button, icon,
                badge, stale, full_email, email);
    }
    ei_cleanup(&lp, store);
    return ok;
}

/* An explicit export shadows `export *` of the same name, as in TypeScript:
 * a re-export of a package the graph cannot follow, and a local rename. The
 * resolver must not bind either name to the star source's definition. */
static int ei_ts_explicit_export_shadows_star_case(void) {
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"},
        {"src/kit/button.ts", "export function Button(): number {\n  return 1;\n}\n"},
        {"src/kit/index.ts",
         "export * from \"./button\";\nexport { Button } from \"some-design-lib\";\n"},
        {"src/kit2/pick.ts", "export function Pick(): number {\n  return 1;\n}\n"},
        {"src/kit2/index.ts", "function localPick(): number {\n  return 2;\n}\n"
                              "export { localPick as Pick };\nexport * from \"./pick\";\n"},
        {"src/app.ts", "import { Button } from \"./kit\";\nimport { Pick } from \"./kit2\";\n\n"
                       "export function caller() {\n  Button();\n  return Pick();\n}\n"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    int button = store ? ei_ts_resolved_calls_to_qn(store, lp.project, "caller", "Button",
                                                    "kit.button.Button")
                       : -2;
    int pick = store ? ei_ts_resolved_calls_to_qn(store, lp.project, "caller", "Pick",
                                                  "kit2.pick.Pick")
                     : -2;
    int ok = button == 0 && pick == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts explicit export shadows star] resolver caller->kit.button.Button=%d "
                "caller->kit2.pick.Pick=%d (want 0 each)\n",
                button, pick);
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-27: skipped delta_preseed_js_imports -> v0 red, Page->merchantContext/HeartIcon/HeartBadge = 0 after the refresh
// mutation-checked 2026-10-27: skipped closure_add_reexporters -> v1 red, the same barrel links = 0 after the refresh
// mutation-checked 2026-10-27: dropped the reexport tie rule in edge_props_should_replace -> Page->HeartBadge = 0 in the full index and after every refresh
/* Every CALLS edge out of each Function named `from`, to stderr: what a failing
 * renamed-import case actually linked, and by which strategy. */
static void ei_dump_calls_from(cbm_store_t *store, const char *project, const char *from) {
    cbm_node_t *nodes = NULL;
    int count = 0;
    if (cbm_store_find_nodes_by_name(store, project, from, &nodes, &count) != CBM_STORE_OK) {
        return;
    }
    for (int i = 0; i < count; i++) {
        cbm_edge_t *edges = NULL;
        int n = 0;
        if (cbm_store_find_edges_by_source_type(store, nodes[i].id, "CALLS", &edges, &n) !=
            CBM_STORE_OK) {
            continue;
        }
        for (int e = 0; e < n; e++) {
            cbm_node_t dst = {0};
            if (cbm_store_find_node_by_id(store, edges[e].target_id, &dst) == CBM_STORE_OK) {
                fprintf(stderr, "    %s -> %s %s\n", from, dst.qualified_name ? dst.qualified_name : "?",
                        edges[e].properties_json ? edges[e].properties_json : "");
            }
            cbm_node_free_fields(&dst);
        }
        cbm_store_free_edges(edges, n);
    }
    cbm_store_free_nodes(nodes, count);
}

/* `import { A as B }` binds B to A: `B()` and `<B/>` link to A, through the
 * TS resolver, whether A is imported from its own module or through a barrel.
 * Before, the local name B was appended to the module QN, which names nothing,
 * so a web app's `NavLink` and a SaaS app's `getCurrentUser` uses were lost.
 * ShimPage: the BARREL renames (`export { Button as FancyButton } from`, PB
 * Heart's `TournamentConfigShell` shim) and the import keeps that name. */
static int ei_ts_renamed_import_case(void) {
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\",\"jsx\":\"react-jsx\"}}\n"},
        {"src/util.ts", "export function helper(x: number): number {\n  return x + 1;\n}\n"},
        {"src/ui/button.tsx", "export function Button() {\n  return <b />;\n}\n"},
        {"src/ui/index.ts", "export { Button } from \"./button\";\n"},
        {"src/ui/shim.ts", "export { Button as FancyButton } from \"./button\";\n"},
        {"src/lib/index.ts", "export { helper } from \"../util\";\n"},
        {"src/app.tsx",
         "import { helper as h } from \"./util\";\n"
         "import { helper as viaBarrel } from \"./lib\";\n"
         "import { Button as Btn } from \"./ui/button\";\n"
         "import { Button as BarrelBtn } from \"./ui\";\n"
         "import { FancyButton } from \"./ui/shim\";\n\n"
         "export function direct() {\n  return h(1);\n}\n"
         "export function barrel() {\n  return viaBarrel(2);\n}\n"
         "export function DirectPage() {\n  return <Btn />;\n}\n"
         "export function BarrelPage() {\n  return <BarrelBtn />;\n}\n"
         "export function ShimPage() {\n  return <FancyButton />;\n}\n"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    const char *from[] = {"direct", "barrel", "DirectPage", "BarrelPage", "ShimPage"};
    int got[5];
    for (int i = 0; i < 5; i++) {
        got[i] = !store  ? -2
                 : i < 2 ? ei_calls_to_qn(store, lp.project, from[i], "helper", "src.util.helper")
                         : ei_calls_to_qn(store, lp.project, from[i], "Button", "ui.button.Button");
    }
    int ok = got[0] >= 1 && got[1] >= 1 && got[2] >= 1 && got[3] >= 1 && got[4] >= 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts renamed import] direct->helper=%d barrel->helper=%d; "
                "DirectPage->Button=%d BarrelPage->Button=%d ShimPage->Button=%d "
                "(want >=1 each)\n",
                got[0], got[1], got[2], got[3], got[4]);
        for (int i = 0; store && i < 5; i++) {
            ei_dump_calls_from(store, lp.project, from[i]);
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-28: renamed import binds the module again (cbm_pipeline_ts_import_definer) -> red, all four links = 0
// mutation-checked 2026-10-28: renamed calls emitted without the lsp_import_alias row (ts_emit_import_call_at) -> red, DirectPage/BarrelPage->Button = 0
// mutation-checked 2026-10-28: ts_import_symbol_qn no longer accepts a symbol-valued import -> red, DirectPage/BarrelPage->Button = 0
// mutation-checked 2026-10-28: a barrel that renames (`export { A as B } from`) falls back to its own module -> red, ShimPage->Button = 0
/* A component declared as a NON-exported top-level const and used in its own
 * file links to itself: pass 1 binds the const in the root scope, and the JSX
 * resolver used to treat every binding as a local that shadows it. A
 * parameter of the same name still shadows (fails closed). */
static int ei_ts_own_file_const_component_case(void) {
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\",\"jsx\":\"react-jsx\"}}\n"},
        {"src/react.ts", "export function memo<T>(c: T): T {\n  return c;\n}\n"},
        {"src/page.tsx",
         "import { memo } from \"./react\";\n\n"
         "const Card = () => <div />;\n"
         "const Badge = memo(() => <b />);\n\n"
         "export function Page() {\n  return (\n    <div>\n      <Card />\n      <Badge />\n"
         "    </div>\n  );\n}\n"
         "export function Shadowed({ Card }: { Card: () => null }) {\n  return <Card />;\n}\n"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    int card = store ? ei_calls_to_qn(store, lp.project, "Page", "Card", "src.page.Card") : -2;
    int badge = store ? ei_calls_to_qn(store, lp.project, "Page", "Badge", "src.page.Badge") : -2;
    int shadow =
        store ? ei_calls_to_qn(store, lp.project, "Shadowed", "Card", "src.page.Card") : -2;
    int ok = card >= 1 && badge >= 1 && shadow == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts own-file const component] Page->Card=%d Page->Badge=%d (want >=1 each) "
                "Shadowed->Card=%d (want 0)\n",
                card, badge, shadow);
        if (store) {
            ei_dump_calls_from(store, lp.project, "Page");
            ei_dump_calls_from(store, lp.project, "Shadowed");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

/* `type` edges from Functions named `from` into the node named `name` whose QN
 * ends in `qn_suffix`, of ANY label (an alias component is a Variable). -1
 * when no such node exists. */
static int ei_edges_to_any_qn(cbm_store_t *store, const char *project, const char *type,
                              const char *from, const char *name, const char *qn_suffix) {
    cbm_node_t *nodes = NULL;
    int count = 0;
    if (cbm_store_find_nodes_by_name(store, project, name, &nodes, &count) != CBM_STORE_OK) {
        return -1;
    }
    int64_t id = 0;
    size_t sl = strlen(qn_suffix);
    for (int i = 0; i < count; i++) {
        const char *qn = nodes[i].qualified_name;
        size_t ql = qn ? strlen(qn) : 0;
        if (ql >= sl && strcmp(qn + ql - sl, qn_suffix) == 0) {
            id = nodes[i].id;
        }
    }
    cbm_store_free_nodes(nodes, count);
    if (id == 0) {
        return -1;
    }
    cbm_edge_t *edges = NULL;
    int n = 0;
    if (cbm_store_find_edges_by_target_type(store, id, type, &edges, &n) != CBM_STORE_OK) {
        return -1;
    }
    int hits = 0;
    for (int e = 0; e < n; e++) {
        cbm_node_t src = {0};
        if (cbm_store_find_node_by_id(store, edges[e].source_id, &src) == CBM_STORE_OK &&
            src.name && strcmp(src.name, from) == 0) {
            hits++;
        }
        cbm_node_free_fields(&src);
    }
    cbm_store_free_edges(edges, n);
    return hits;
}

/* Every CALLS edge out of the nodes named `from`, whatever the target. */
static int ei_calls_from_count(cbm_store_t *store, const char *project, const char *from) {
    cbm_node_t *nodes = NULL;
    int count = 0;
    if (cbm_store_find_nodes_by_name(store, project, from, &nodes, &count) != CBM_STORE_OK ||
        count == 0) {
        return -1;
    }
    int total = 0;
    for (int i = 0; i < count; i++) {
        cbm_edge_t *edges = NULL;
        int n = 0;
        if (cbm_store_find_edges_by_source_type(store, nodes[i].id, "CALLS", &edges, &n) ==
            CBM_STORE_OK) {
            total += n;
            cbm_store_free_edges(edges, n);
        }
    }
    cbm_store_free_nodes(nodes, count);
    return total;
}

static int ei_calls_to_any_qn(cbm_store_t *store, const char *project, const char *from,
                              const char *name, const char *qn_suffix) {
    return ei_edges_to_any_qn(store, project, "CALLS", from, name, qn_suffix);
}

/* A renamed import passed as a value (`ds.map(fmt)` under `import { format as
 * fmt }`) is a reference to `format`, as the unrenamed `xs.map(parse)` is to
 * `parse`. Neither is a call. */
static int ei_ts_renamed_value_reference_case(void) {
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"},
        {"src/date.ts", "export function format(d: number): string {\n  return String(d);\n}\n"
                        "export function parse(s: string): number {\n  return Number(s);\n}\n"},
        {"src/use.ts", "import { format as fmt, parse } from \"./date\";\n\n"
                       "export function show(ds: number[]): string[] {\n  return ds.map(fmt);\n}\n"
                       "export function load(xs: string[]): number[] {\n  return xs.map(parse);\n}\n"},
        {"src/fmtd.ts", "export default function formatDate(d: number): string {\n"
                        "  return String(d);\n}\n"},
        {"src/brl.ts", "export { format as shown } from \"./date\";\n"},
        {"src/use2.ts", "import fmt from \"./fmtd\";\n"
                        "import { shown } from \"./brl\";\n\n"
                        "export function showDefault(ds: number[]): string[] {\n"
                        "  return ds.map(fmt);\n}\n"
                        "export function showBarrel(ds: number[]): string[] {\n"
                        "  return ds.map(shown);\n}\n"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    int renamed = store ? ei_edges_to_any_qn(store, lp.project, "CALL_REFERENCE", "show", "format",
                                             "date.format")
                        : -2;
    int plain = store ? ei_edges_to_any_qn(store, lp.project, "CALL_REFERENCE", "load", "parse",
                                           "date.parse")
                      : -2;
    int fabricated =
        store ? ei_calls_to_any_qn(store, lp.project, "show", "format", "date.format") : -2;
    int dflt = store ? ei_edges_to_any_qn(store, lp.project, "CALL_REFERENCE", "showDefault",
                                          "formatDate", "fmtd.formatDate")
                     : -2;
    int barrel = store ? ei_edges_to_any_qn(store, lp.project, "CALL_REFERENCE", "showBarrel",
                                            "format", "date.format")
                       : -2;
    int ok = renamed == 1 && plain == 1 && fabricated == 0 && dflt == 1 && barrel == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts renamed value reference] show->format=%d load->parse=%d "
                "showDefault->formatDate=%d showBarrel->format=%d (want 1 each); "
                "show->format CALLS=%d (want 0)\n",
                renamed, plain, dflt, barrel, fabricated);
    }
    ei_cleanup(&lp, store);
    return ok;
}

/* A helper's local declared in a nested block past the 256th pending node still shadows
 * the file's name. The helper is an arrow: a top-level `function` is never inferred there. */
static int ei_ts_helper_shadow_long_case(void) {
    static char body[8192];
    int w = snprintf(body, sizeof(body),
                     "declare const lib: any;\n"
                     "class A { go() { return 1; } }\n"
                     "const repo = new A();\n"
                     "const mk = () => {\n");
    for (int i = 0; i < 300 && w < (int)sizeof(body) - 128; i++) {
        w += snprintf(body + w, sizeof(body) - (size_t)w, "  lib.a%d();\n", i);
    }
    snprintf(body + w, sizeof(body) - (size_t)w,
             "  if (lib.ok) {\n"
             "    const repo = lib.get();\n"
             "    return { repo };\n"
             "  }\n"
             "};\n"
             "const mkReach = () => {\n  return { repo };\n};\n"
             "export function shUse() { mk().repo.go(); }\n"
             "export function shReach() { mkReach().repo.go(); }\n"
             "export function shFile() { repo.go(); }\n");
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"src/sh.ts", body},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    int shadowed = store ? ei_calls_to_any_qn(store, lp.project, "shUse", "go", "sh.A.go") : -2;
    int file = store ? ei_calls_to_any_qn(store, lp.project, "shFile", "go", "sh.A.go") : -2;
    int reach = store ? ei_calls_to_any_qn(store, lp.project, "shReach", "go", "sh.A.go") : -2;
    int ok = shadowed == 0 && file == 1 && reach == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts helper shadow long] shUse->A.go=%d (want 0) shFile->A.go=%d "
                "shReach->A.go=%d (want 1 each)\n",
                shadowed, file, reach);
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_ts_helper_shadow_long_body) {
    ASSERT_TRUE(ei_ts_helper_shadow_long_case());
    PASS();
}

// mutation-checked 2026-10-28: renamed reference emitted without its written name, or the join refusing its strategy -> red, show->format=0 (load->parse stays 1)
TEST(ei_ts_renamed_value_reference_links) {
    ASSERT_TRUE(ei_ts_renamed_value_reference_case());
    PASS();
}

/* A bare call whose name the file imports is the import, never a same-named
 * function of the file: an object literal's `lookup:` option (a backend's
 * undici agent) or a mocked module's `expect` (a SaaS app's test). The module
 * cannot also declare the name, so a same-file match is always a property or a
 * nested function. A plain same-file helper still links. */
static int ei_ts_import_bound_bare_call_case(void) {
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"},
        {"src/net.ts",
         "import { lookup } from \"node:dns/promises\";\n\n"
         "export async function checkUrl(host: string): Promise<string> {\n"
         "  const r = await lookup(host);\n  return String(r);\n}\n\n"
         "export function pinned(addr: string): unknown {\n"
         "  return makeAgent({\n    connect: {\n"
         "      lookup: (h: string, cb: (a: string) => void) => {\n        cb(addr);\n      },\n"
         "    },\n  });\n}\n\n"
         "function makeAgent(o: unknown): unknown {\n  return o;\n}\n"},
        {"src/slot.test.ts",
         "import { expect } from \"vitest\";\n\n"
         "vi.mock(\"@playwright/test\", () => ({ expect: () => ({}) }));\n\n"
         "export function checks(n: number): void {\n  expect(n);\n}\n"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    int lookup_wrong =
        store ? ei_calls_to_any_qn(store, lp.project, "checkUrl", "lookup", "net.lookup") : -2;
    int expect_wrong =
        store ? ei_calls_to_any_qn(store, lp.project, "checks", "expect", "slot.test.expect")
              : -2;
    int helper =
        store ? ei_calls_to_any_qn(store, lp.project, "pinned", "makeAgent", "net.makeAgent")
              : -2;
    /* 0, not -1: the property nodes exist, so the zero is about the edge. */
    int ok = lookup_wrong == 0 && expect_wrong == 0 && helper == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts import-bound bare call] checkUrl->net.lookup=%d checks->expect=%d "
                "(want 0 each, -1 = property node missing); pinned->makeAgent=%d (want 1)\n",
                lookup_wrong, expect_wrong, helper);
        if (store) {
            ei_dump_calls_from(store, lp.project, "checkUrl");
            ei_dump_calls_from(store, lp.project, "checks");
            ei_dump_calls_from(store, lp.project, "pinned");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-29: LSP local lookup kept for an imported name -> red, checkUrl->net.lookup=1 checks->expect=1 via lsp_ts_local (want 0)
// mutation-checked 2026-10-29: pipeline same_module guard off -> red, checkUrl->net.lookup=1 checks->expect=1 via same_module (want 0)
TEST(ei_ts_import_bound_bare_call_never_same_file) {
    ASSERT_TRUE(ei_ts_import_bound_bare_call_case());
    PASS();
}

/* A member call on a named import is a call on THAT binding, not on any class
 * in the imported folder that owns a same-named method. A SaaS app's
 * `paymentProvider.refundPayment()` (an instance typed by an interface, built
 * from the routing class) was linked to the NMI adapter's `refundPayment`
 * because `provider/index.ts`'s module is a prefix of every file in the folder.
 * A barrel-exported class still links through its own name, and so does an
 * instance defined beside its class (a SaaS app's `userCache = new UserCache()`,
 * whose 16 links the first version of this guard dropped). The fixture makes
 * that instance in a way the resolver cannot type (`make(): any`), so the link
 * can only come through the suffix match this guard judges; a `new UserCache()`
 * initializer is typed across files now and would not test the guard. */
static int ei_ts_named_import_member_suffix_case(void) {
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"},
        {"src/provider/types.ts",
         "export interface PaymentProvider {\n  refund(id: string): string;\n}\n"},
        {"src/provider/nmi.ts",
         "export class Nmi {\n  refund(id: string): string {\n    return \"nmi:\" + id;\n  }\n}\n"},
        {"src/provider/registry.ts",
         "import { Nmi } from \"./nmi\";\n"
         "import type { PaymentProvider } from \"./types\";\n\n"
         "export class Router implements PaymentProvider {\n"
         "  refund(id: string): string {\n    return new Nmi().refund(id);\n  }\n}\n"},
        {"src/provider/index.ts",
         "import { Router } from \"./registry\";\n"
         "import type { PaymentProvider } from \"./types\";\n\n"
         "function pick(): PaymentProvider {\n  return new Router();\n}\n\n"
         "export const paymentProvider = pick();\n"},
        {"src/kit/foo.ts",
         "export class Foo {\n  static create(): Foo {\n    return new Foo();\n  }\n}\n"},
        {"src/kit/bar.ts",
         "export class Bar {\n  static create(): Bar {\n    return new Bar();\n  }\n}\n"},
        {"src/kit/index.ts", "export { Foo } from \"./foo\";\nexport { Bar } from \"./bar\";\n"},
        {"src/cache/userService.ts",
         "class UserCache {\n  getUserName(id: string): string {\n    return id;\n  }\n}\n\n"
         "function make(): any {\n  return new UserCache();\n}\n\n"
         "export const userCache = make();\n"},
        {"src/use.ts",
         "import { paymentProvider } from \"./provider\";\n"
         "import { Foo } from \"./kit\";\n"
         "import { userCache } from \"./cache/userService\";\n\n"
         "export function pay(id: string): string {\n  return paymentProvider.refund(id);\n}\n\n"
         "export function build(): Foo {\n  return Foo.create();\n}\n\n"
         "export function label(id: string): string {\n  return userCache.getUserName(id);\n}\n"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    /* The suffix scan takes the FIRST same-named method under the folder, and
     * which sibling is first follows file discovery order (Nmi on Windows,
     * Router on Linux), so neither may be linked. The binding is built by a
     * call the index does not follow, so only the suffix scan sees it; the
     * annotated `= new Router()` shape links to Router through the resolver
     * (ei_ts_interface_typed_receiver_case). */
    int nmi_wrong =
        store ? ei_calls_to_any_qn(store, lp.project, "pay", "refund", "nmi.Nmi.refund") : -2;
    int router_wrong =
        store ? ei_calls_to_any_qn(store, lp.project, "pay", "refund", "registry.Router.refund")
              : -2;
    int barrel =
        store ? ei_calls_to_any_qn(store, lp.project, "build", "create", "foo.Foo.create") : -2;
    int own_file = store ? ei_calls_to_any_qn(store, lp.project, "label", "getUserName",
                                              "userService.UserCache.getUserName")
                         : -2;
    int ok = nmi_wrong == 0 && router_wrong == 0 && barrel == 1 && own_file == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts named import member suffix] pay->Nmi.refund=%d pay->Router.refund=%d "
                "(want 0 each, -1 = node missing); build->Foo.create=%d "
                "label->UserCache.getUserName=%d (want 1 each)\n",
                nmi_wrong, router_wrong, barrel, own_file);
        if (store) {
            ei_dump_calls_from(store, lp.project, "pay");
            ei_dump_calls_from(store, lp.project, "build");
            ei_dump_calls_from(store, lp.project, "label");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-30: named-import suffix guard off (cbm_js_ts_named_import_suffix_mismatch) -> red, pay->Router.refund=1 via import_map_suffix (want 0), build->Foo.create stays 1
// mutation-checked 2026-10-30: own-file binding keep off (js_ts_binding_in_target_file) -> red, label->UserCache.getUserName=0 (want 1), pay stays 0; re-proven with the untyped `make(): any` instance
TEST(ei_ts_named_import_member_never_sibling_by_suffix) {
    ASSERT_TRUE(ei_ts_named_import_member_suffix_case());
    PASS();
}

/* `ns.name()` on a namespace import (`import * as ns from './dir'`) is decided
 * by the exact re-export walk, as TypeScript decides what `ns` exports. The
 * folder-sibling guess it replaced got four shapes wrong: a PRIVATE same-name
 * function in a sibling file (number.ts's own `formatDate`) dropped the link to
 * the one the barrel exports; a name two `export *` chains both define, one
 * through a sub-folder barrel, kept a guessed link (TypeScript exports
 * neither); a class method of the same name (`kk.pick()` onto `a.K.pick`) kept
 * a link though the barrel exports no `pick`; and an `export * from
 * "./userCache"` line (a member-less path record named `userCache`) was taken
 * for a namespace import, so a named import of the same name lost the
 * own-file link the named-import check keeps; the sequential pass also put
 * that record in its import map, so `userCache` had two values and no link
 * there (the parallel pass, built from IMPORTS edges, kept it). A barrel's named re-export
 * (`dal.isV2Enabled()`) keeping its link is ei_ts_namespace_barrel_member_calls.
 * `pad` > 50 runs the parallel pipeline too. */
static int ei_ts_namespace_star_exact_case(int pad) {
    enum { EI_NS_BASE = 16, EI_NS_MAX = EI_NS_BASE + 64 };
    static char names[EI_NS_MAX][32];
    EILangFile f[EI_NS_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\","
                                           "\"paths\":{\"@/*\":[\"src/*\"]}}}\n"};
    f[n++] = (EILangFile){"src/lib/fmt/date.ts",
                          "export function formatDate(d: string): string {\n  return d;\n}\n"};
    f[n++] = (EILangFile){"src/lib/fmt/number.ts",
                          "function formatDate(n: number): string {\n  return String(n);\n}\n\n"
                          "export function formatNumber(n: number): string {\n"
                          "  return formatDate(n);\n}\n"};
    f[n++] = (EILangFile){"src/lib/fmt/index.ts",
                          "export * from \"./date\";\nexport { formatNumber } from \"./number\";\n"};
    f[n++] = (EILangFile){"src/lib/sel/top.ts", "export function choose(): number {\n  return 1;\n}\n"};
    f[n++] = (EILangFile){"src/lib/sel/sub/deep.ts",
                          "export function choose(): number {\n  return 2;\n}\n"};
    f[n++] = (EILangFile){"src/lib/sel/sub/index.ts", "export * from \"./deep\";\n"};
    f[n++] = (EILangFile){"src/lib/sel/index.ts", "export * from \"./top\";\nexport * from \"./sub\";\n"};
    f[n++] = (EILangFile){"src/lib/kk/a.ts",
                          "export class K {\n  pick(): number {\n    return 1;\n  }\n}\n\n"
                          "export function other(): number {\n  return 0;\n}\n"};
    f[n++] = (EILangFile){"src/lib/kk/index.ts", "export * from \"./a\";\n"};
    f[n++] = (EILangFile){"src/cache/userService.ts",
                          "class UserCache {\n  getUserName(id: string): string {\n"
                          "    return id;\n  }\n}\n\n"
                          "function make(): any {\n  return new UserCache();\n}\n\n"
                          "export const userCache = make();\n"};
    f[n++] = (EILangFile){"src/app/userCache.ts", "export const CACHE_TTL = 5;\n"};
    f[n++] = (EILangFile){"src/app/views.ts",
                          "export * from \"./userCache\";\n"
                          "import { userCache } from \"@/cache/userService\";\n"
                          "import * as fmt from \"@/lib/fmt\";\n"
                          "import * as sel from \"@/lib/sel\";\n"
                          "import * as kk from \"@/lib/kk\";\n\n"
                          "export function showDate(d: string): string {\n"
                          "  return fmt.formatDate(d);\n}\n\n"
                          "export function chooseOne(): number {\n  return sel.choose();\n}\n\n"
                          "export function pickOne(): number {\n  return kk.pick();\n}\n\n"
                          "export function label(id: string): string {\n"
                          "  return userCache.getUserName(id);\n}\n"};
    for (int i = 0; i < pad && n < EI_NS_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int date = store ? ei_calls_to_any_qn(store, lp.project, "showDate", "formatDate",
                                          "fmt.date.formatDate")
                     : -2;
    int date_private = store ? ei_calls_to_any_qn(store, lp.project, "showDate", "formatDate",
                                                  "fmt.number.formatDate")
                             : -2;
    int top = store ? ei_calls_to_any_qn(store, lp.project, "chooseOne", "choose", "sel.top.choose")
                    : -2;
    int deep = store ? ei_calls_to_any_qn(store, lp.project, "chooseOne", "choose",
                                          "sel.sub.deep.choose")
                     : -2;
    int method =
        store ? ei_calls_to_any_qn(store, lp.project, "pickOne", "pick", "kk.a.K.pick") : -2;
    int own_file = store ? ei_calls_to_any_qn(store, lp.project, "label", "getUserName",
                                              "userService.UserCache.getUserName")
                         : -2;
    int ok = date == 1 && date_private == 0 && top == 0 && deep == 0 && method == 0 &&
             own_file == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts namespace star exact pad=%d] showDate->date.formatDate=%d (want 1); "
                "showDate->number.formatDate=%d chooseOne->top.choose=%d "
                "chooseOne->sub.deep.choose=%d pickOne->a.K.pick=%d (want 0 each, -1 = node "
                "missing); label->UserCache.getUserName=%d (want 1)\n",
                pad, date, date_private, top, deep, method, own_file);
        if (store) {
            ei_dump_calls_from(store, lp.project, "showDate");
            ei_dump_calls_from(store, lp.project, "chooseOne");
            ei_dump_calls_from(store, lp.project, "pickOne");
            ei_dump_calls_from(store, lp.project, "label");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-31: sequential pass skips the walk for a pending namespace suffix -> sequential leg red, showDate->date.formatDate=0; parallel kept
// mutation-checked 2026-10-31: parallel pass skips it -> parallel leg red, the same link 0; sequential kept
// mutation-checked 2026-10-31: unconfirmed namespace suffix match kept -> both legs red, chooseOne->top.choose=1 pickOne->a.K.pick=1
// mutation-checked 2026-10-31: `export ... from` path record counted as a namespace import -> both legs red, label->UserCache.getUserName=0
// mutation-checked 2026-10-31: `export ... from` path record binds its name again -> sequential leg red, label->UserCache.getUserName=0 (the parallel map is built from IMPORTS edges)
TEST(ei_ts_namespace_member_by_exact_walk) {
    int sequential_ok = ei_ts_namespace_star_exact_case(0);
    int parallel_ok = ei_ts_namespace_star_exact_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A field the resolver cannot type from another file (`status = new Status()`:
 * the cross-file registry carries no field list) falls through to the field's
 * minted member-object type `Order.status`. A class merged under the same name
 * (`namespace Order { export class status }`) sits at that QN too and is not the
 * field's type: `o.status.label()` must not link to its `label`. */
static int ei_ts_merged_namespace_field_case(void) {
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"},
        {"src/order.ts",
         "export class Status {\n  label(): string {\n    return \"s\";\n  }\n}\n\n"
         "export class Order {\n  status = new Status();\n}\n\n"
         "export namespace Order {\n  export class status {\n"
         "    label(): string {\n      return \"n\";\n    }\n  }\n}\n"},
        {"src/show.ts", "import { Order } from \"./order\";\n\n"
                        "export function show(o: Order): string {\n"
                        "  return o.status.label();\n}\n"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    int merged = store ? ei_calls_to_any_qn(store, lp.project, "show", "label",
                                            "order.Order.status.label")
                       : -2;
    int field = store ? ei_calls_to_any_qn(store, lp.project, "show", "label", "order.Status.label")
                      : -2;
    int ok = merged == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts merged namespace field] show->Order.status.label=%d (want 0, -1 = node "
                "missing); show->Status.label=%d (not judged)\n",
                merged, field);
        if (store) {
            ei_dump_calls_from(store, lp.project, "show");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-31: any non-interface type at Owner.field accepted -> red, show->Order.status.label=1
TEST(ei_ts_field_never_typed_by_merged_namespace_class) {
    ASSERT_TRUE(ei_ts_merged_namespace_field_case());
    PASS();
}

/* A call on an exported instance from its own file (a SaaS app's courtService:
 * `export const courtCache = new CourtCache()`, then `courtCache.getCourtName()`
 * further down) links to the class it was built from, as an unexported one
 * already did. Two decoys own a same-named method, one beside it and one in
 * another file, so a name guess cannot pass; the link must come through the
 * resolver's method typing. */
static int ei_ts_same_file_exported_instance_case(void) {
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"},
        {"src/courtService.ts",
         "class CourtCache {\n  getCourtName(id: number): string {\n    return String(id);\n  }\n}\n\n"
         "class Spare {\n  getCourtName(id: number): string {\n    return \"spare\";\n  }\n}\n\n"
         "export const courtCache = new CourtCache();\n"
         "const spare = new Spare();\n\n"
         "export function useCourtName(id: number): string {\n"
         "  return courtCache.getCourtName(id);\n}\n\n"
         "export function spareName(id: number): string {\n  return spare.getCourtName(id);\n}\n"},
        {"src/other.ts",
         "export class Other {\n  getCourtName(id: number): string {\n    return \"other\";\n  }\n}\n"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    int exported = store ? ei_calls_by_strategy(store, lp.project, "useCourtName", "getCourtName",
                                                "courtService.CourtCache.getCourtName",
                                                "lsp_ts_method")
                         : -2;
    int spare_wrong = store ? ei_calls_to_any_qn(store, lp.project, "useCourtName", "getCourtName",
                                                 "courtService.Spare.getCourtName")
                            : -2;
    int other_wrong = store ? ei_calls_to_any_qn(store, lp.project, "useCourtName", "getCourtName",
                                                 "other.Other.getCourtName")
                            : -2;
    int unexported = store ? ei_calls_to_any_qn(store, lp.project, "spareName", "getCourtName",
                                                "courtService.Spare.getCourtName")
                           : -2;
    int ok = exported == 1 && spare_wrong == 0 && other_wrong == 0 && unexported == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts same-file exported instance] useCourtName->CourtCache via lsp_ts_method=%d "
                "(want 1); ->Spare=%d ->Other=%d (want 0 each, -1 = node missing); "
                "spareName->Spare=%d (want 1)\n",
                exported, spare_wrong, other_wrong, unexported);
        if (store) {
            ei_dump_calls_from(store, lp.project, "useCourtName");
            ei_dump_calls_from(store, lp.project, "spareName");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-31: module-local value-type branch off (type_of_identifier) -> red, useCourtName->CourtCache via lsp_ts_method=0 (want 1), decoys stay 0, unexported control stays 1
TEST(ei_ts_same_file_exported_instance_links) {
    ASSERT_TRUE(ei_ts_same_file_exported_instance_case());
    PASS();
}

/* An arrow an object literal holds inside a function (a SaaS app's
 * usePerformanceMonitor: `return { startMonitoring: () => monitor.startMonitoring() }`)
 * is its own function, named by its key, and the calls in it are its own. They
 * were credited to the outer hook, matched nothing the extractor emitted, and were
 * dropped. Decoys own a same-named method beside it and in another file, and the
 * arrow must not link to itself. */
static int ei_ts_object_literal_arrow_case(void) {
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"},
        {"src/perf.ts",
         "class Monitor {\n  start(): number {\n    return 1;\n  }\n"
         "  stop(): number {\n    return 2;\n  }\n}\n\n"
         "class Decoy {\n  start(): number {\n    return 3;\n  }\n}\n\n"
         "export function useMonitor() {\n  const monitor = new Monitor();\n  return {\n"
         "    start: () => monitor.start(),\n"
         "    stop: () => {\n      monitor.stop();\n    },\n  };\n}\n"},
        {"src/other.ts", "export class Other {\n  start(): number {\n    return 4;\n  }\n}\n"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    int start = store ? ei_calls_by_strategy(store, lp.project, "start", "start",
                                             "perf.Monitor.start", "lsp_ts_method")
                      : -2;
    int stop = store ? ei_calls_by_strategy(store, lp.project, "stop", "stop", "perf.Monitor.stop",
                                            "lsp_ts_method")
                     : -2;
    int decoy = store ? ei_calls_to_any_qn(store, lp.project, "start", "start", "perf.Decoy.start")
                      : -2;
    int other = store ? ei_calls_to_any_qn(store, lp.project, "start", "start", "other.Other.start")
                      : -2;
    int self = store ? ei_calls_to_any_qn(store, lp.project, "start", "start", "src.perf.start")
                     : -2;
    int outer = store ? ei_calls_to_any_qn(store, lp.project, "useMonitor", "start",
                                           "perf.Monitor.start")
                      : -2;
    int ok = start == 1 && stop == 1 && decoy == 0 && other == 0 && self == 0 && outer == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts object-literal arrow] start->Monitor.start=%d stop->Monitor.stop=%d via "
                "lsp_ts_method (want 1 each); start->Decoy=%d ->Other=%d ->itself=%d "
                "useMonitor->Monitor.start=%d (want 0 each, -1 = node missing)\n",
                start, stop, decoy, other, self, outer);
        if (store) {
            ei_dump_calls_from(store, lp.project, "start");
            ei_dump_calls_from(store, lp.project, "stop");
            ei_dump_calls_from(store, lp.project, "useMonitor");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-31: object-literal arrow caller off (process_node pair branch) -> red, start->Monitor.start=0 stop->Monitor.stop=0 via lsp_ts_method (want 1 each), decoys and outer hook stay 0
TEST(ei_ts_object_literal_arrow_links) {
    ASSERT_TRUE(ei_ts_object_literal_arrow_case());
    PASS();
}

/* A module that takes a slice of a client so tests can hand in a fake (a SaaS app's
 * `interface CronStateDb { cronJobState: { findUnique(args): ... } }`, then
 * `db.cronJobState.findUnique()`) calls a member of an inline object type. That
 * member is a Method `CronStateDb.cronJobState.findUnique`, and the call links to
 * it, through an interface or an object-type alias, in the file and from another
 * file. Decoys: the same method name under a sibling property, and in a class
 * elsewhere. */
static int ei_ts_inline_type_member_case(void) {
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"},
        {"src/cron.ts",
         "export interface CronStateDb {\n  cronJobState: {\n"
         "    findUnique(args: { job: string }): Promise<number>;\n"
         "    upsert(args: { job: string }): Promise<void>;\n  };\n"
         "  readonly auditLog: {\n    findUnique: (id: string) => number;\n  };\n}\n\n"
         "type TierReader = {\n  tournament: {\n    findFirst(id: string): number;\n  };\n};\n\n"
         "export async function isEnabled(db: CronStateDb): Promise<number> {\n"
         "  return db.cronJobState.findUnique({ job: \"x\" });\n}\n\n"
         "export async function record(db: CronStateDb): Promise<void> {\n"
         "  await db.cronJobState.upsert({ job: \"x\" });\n}\n\n"
         "export function audit(db: CronStateDb): number {\n"
         "  return db.auditLog.findUnique(\"a\");\n}\n\n"
         "export function tier(db: TierReader): number {\n"
         "  return db.tournament.findFirst(\"t\");\n}\n\n"
         "interface Repo<T> {\n  ops: {\n    get(id: string): T;\n  };\n}\n\n"
         "export function load(r: Repo<number>): number {\n  return r.ops.get(\"1\");\n}\n"},
        {"src/use.ts",
         "import type { CronStateDb } from \"./cron\";\n\n"
         "export async function check(db: CronStateDb): Promise<number> {\n"
         "  return db.cronJobState.findUnique({ job: \"y\" });\n}\n"},
        {"src/other.ts",
         "export class Other {\n  findUnique(id: string): number {\n    return 1;\n  }\n}\n"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    const char *job_find = "cron.CronStateDb.cronJobState.findUnique";
    const char *audit_find = "cron.CronStateDb.auditLog.findUnique";
    int enabled = store ? ei_calls_by_strategy(store, lp.project, "isEnabled", "findUnique",
                                               job_find, "lsp_ts_method")
                        : -2;
    int upsert = store ? ei_calls_by_strategy(store, lp.project, "record", "upsert",
                                              "cron.CronStateDb.cronJobState.upsert",
                                              "lsp_ts_method")
                       : -2;
    int audit = store ? ei_calls_by_strategy(store, lp.project, "audit", "findUnique", audit_find,
                                             "lsp_ts_method")
                      : -2;
    int tier = store ? ei_calls_by_strategy(store, lp.project, "tier", "findFirst",
                                            "cron.TierReader.tournament.findFirst", "lsp_ts_method")
                     : -2;
    int cross = store ? ei_calls_by_strategy(store, lp.project, "check", "findUnique", job_find,
                                             "lsp_ts_method")
                      : -2;
    int enabled_sibling =
        store ? ei_calls_to_any_qn(store, lp.project, "isEnabled", "findUnique", audit_find) : -2;
    int audit_sibling =
        store ? ei_calls_to_any_qn(store, lp.project, "audit", "findUnique", job_find) : -2;
    int enabled_other = store ? ei_calls_to_any_qn(store, lp.project, "isEnabled", "findUnique",
                                                   "other.Other.findUnique")
                              : -2;
    int cross_other = store ? ei_calls_to_any_qn(store, lp.project, "check", "findUnique",
                                                 "other.Other.findUnique")
                            : -2;
    int generic = store ? ei_calls_by_strategy(store, lp.project, "load", "get", "cron.Repo.ops.get",
                                               "lsp_ts_method")
                        : -2;
    int ok = enabled == 1 && upsert == 1 && audit == 1 && tier == 1 && cross == 1 &&
             generic == 1 && enabled_sibling == 0 && audit_sibling == 0 && enabled_other == 0 &&
             cross_other == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts inline type member] isEnabled=%d record=%d audit=%d tier=%d check=%d "
                "load(generic)=%d via lsp_ts_method (want 1 each); isEnabled->auditLog=%d "
                "audit->cronJobState=%d isEnabled->Other=%d check->Other=%d (want 0 each, -1 = "
                "node missing)\n",
                enabled, upsert, audit, tier, cross, generic, enabled_sibling, audit_sibling,
                enabled_other, cross_other);
        if (store) {
            ei_dump_calls_from(store, lp.project, "isEnabled");
            ei_dump_calls_from(store, lp.project, "audit");
            ei_dump_calls_from(store, lp.project, "tier");
            ei_dump_calls_from(store, lp.project, "check");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-31: inline object-type members not minted (extract_ts_object_type_members) -> red, every link -1 (node missing)
// mutation-checked 2026-10-31: unknown field type does not fall through to the member-object type (lookup_member_type_at) -> red, isEnabled/record/audit/tier 0; check (another file) stays 1, covered by the first
// mutation-checked 2026-10-31: generic-interface fallthrough off (lookup_member_type_at TEMPLATE branch) -> red, load(generic)=0; every other leg kept
TEST(ei_ts_inline_type_member_links) {
    ASSERT_TRUE(ei_ts_inline_type_member_case());
    PASS();
}

/* A member call on an object whose type the resolver knows, and which is not a
 * project type, is a call into that package -- never onto a same-named function
 * of the file. An API server's `client.start()` on `new ApplicationInsights()`; a
 * `Widget` declared only in a global .d.ts the index does not read. A bare call
 * to the file's own `start` still links. */
static int ei_ts_typed_unindexed_receiver_case(void) {
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"},
        {"src/telemetry.ts",
         "import { ApplicationInsights } from \"@microsoft/applicationinsights-web\";\n\n"
         "const client = new ApplicationInsights({ config: {} });\n"
         "const panel = new Widget();\n\n"
         "export function boot(): void {\n  client.start();\n}\n\n"
         "export function show(): void {\n  panel.render();\n}\n\n"
         "export function start(): number {\n  return 1;\n}\n\n"
         "export function render(): number {\n  return 2;\n}\n\n"
         "export function again(): number {\n  return start();\n}\n"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    int pkg_wrong =
        store ? ei_calls_to_any_qn(store, lp.project, "boot", "start", "telemetry.start") : -2;
    int global_wrong =
        store ? ei_calls_to_any_qn(store, lp.project, "show", "render", "telemetry.render") : -2;
    int bare = store ? ei_calls_to_any_qn(store, lp.project, "again", "start", "telemetry.start")
                     : -2;
    int ok = pkg_wrong == 0 && global_wrong == 0 && bare == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts typed unindexed receiver] boot->start=%d show->render=%d (want 0 each, "
                "-1 = node missing); again->start=%d (want 1)\n",
                pkg_wrong, global_wrong, bare);
        if (store) {
            ei_dump_calls_from(store, lp.project, "boot");
            ei_dump_calls_from(store, lp.project, "show");
            ei_dump_calls_from(store, lp.project, "again");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

/* Calls through a type the code names but does not implement. A field read
 * through an object-type alias (a SaaS app's `deps.applied.mark()`, `deps` typed by
 * `type Deps = { applied: Store }`) links like the interface version already
 * did, both to an interface method and to an alias's function member. A local
 * `const r: Provider = new Router()` links to the class the code builds, not to
 * the interface (the agreed rule: the built class when the code shows it, else
 * the interface's own member, never every implementation). */
static int ei_ts_interface_typed_receiver_case(void) {
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"},
        {"src/pay/types.ts",
         "export interface Provider {\n  refund(id: string): string;\n}\n"},
        {"src/pay/router.ts",
         "import type { Provider } from \"./types\";\n\n"
         "export class Router implements Provider {\n"
         "  refund(id: string): string {\n    return id;\n  }\n}\n"},
        {"src/pay/index.ts",
         "import type { Provider } from \"./types\";\n"
         "import { Router } from \"./router\";\n\n"
         "function make(): Provider {\n  return new Router();\n}\n\n"
         "export const provider: Provider = new Router();\n"
         "export const plain: Provider = make();\n"},
        {"src/cache.ts",
         "class Cache {\n  name(id: string): string {\n    return id;\n  }\n}\n\n"
         "export const cache = new Cache();\n"},
        {"src/store.ts",
         "export type Store = {\n  readonly mark: (key: string) => void;\n};\n\n"
         "export const store: Store = {\n  mark: (key) => {\n    void key;\n  },\n};\n"},
        {"src/use.ts",
         "import type { Provider } from \"./pay/types\";\n"
         "import { Router } from \"./pay/router\";\n"
         "import type { Store } from \"./store\";\n"
         "import { provider, plain } from \"./pay\";\n"
         "import { cache } from \"./cache\";\n\n"
         "export function imported(): string {\n  return provider.refund(\"d\");\n}\n\n"
         "export function declaredOnly(): string {\n  return plain.refund(\"e\");\n}\n\n"
         "export function unannotated(): string {\n  return cache.name(\"f\");\n}\n\n"
         "type Deps = { readonly provider: Provider; readonly applied: Store; readonly n: number };\n\n"
         "export function viaAlias(deps: Deps): string {\n  return deps.provider.refund(\"a\");\n}\n\n"
         "export function viaAliasMember(deps: Deps): void {\n  deps.applied.mark(\"k\");\n}\n\n"
         "export function built(): string {\n"
         "  const r: Provider = new Router();\n  return r.refund(\"b\");\n}\n\n"
         "export function param(p: Provider): string {\n  return p.refund(\"c\");\n}\n"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    int alias_iface = store ? ei_calls_to_any_qn(store, lp.project, "viaAlias", "refund",
                                                 "types.Provider.refund")
                            : -2;
    int alias_member = store ? ei_calls_to_any_qn(store, lp.project, "viaAliasMember", "mark",
                                                  "store.Store.mark")
                             : -2;
    int built_class = store ? ei_calls_to_any_qn(store, lp.project, "built", "refund",
                                                 "router.Router.refund")
                            : -2;
    int built_iface = store ? ei_calls_to_any_qn(store, lp.project, "built", "refund",
                                                 "types.Provider.refund")
                            : -2;
    int param_iface = store ? ei_calls_to_any_qn(store, lp.project, "param", "refund",
                                                 "types.Provider.refund")
                            : -2;
    int imp_class = store ? ei_calls_to_any_qn(store, lp.project, "imported", "refund",
                                               "router.Router.refund")
                          : -2;
    int imp_iface = store ? ei_calls_to_any_qn(store, lp.project, "imported", "refund",
                                               "types.Provider.refund")
                          : -2;
    int decl_iface = store ? ei_calls_to_any_qn(store, lp.project, "declaredOnly", "refund",
                                                "types.Provider.refund")
                           : -2;
    int unann = store ? ei_calls_to_any_qn(store, lp.project, "unannotated", "name",
                                           "cache.Cache.name")
                      : -2;
    int ok = alias_iface == 1 && alias_member == 1 && built_class == 1 && built_iface == 0 &&
             param_iface == 1 && imp_class == 1 && imp_iface == 0 && decl_iface == 1 &&
             unann == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts interface typed receiver] viaAlias->Provider.refund=%d "
                "viaAliasMember->Store.mark=%d built->Router.refund=%d (want 1 each); "
                "built->Provider.refund=%d (want 0); param->Provider.refund=%d (want 1); "
                "imported->Router.refund=%d (want 1) imported->Provider.refund=%d (want 0); "
                "declaredOnly->Provider.refund=%d unannotated->Cache.name=%d (want 1 each)\n",
                alias_iface, alias_member, built_class, built_iface, param_iface, imp_class,
                imp_iface, decl_iface, unann);
        if (store) {
            ei_dump_calls_from(store, lp.project, "imported");
            ei_dump_calls_from(store, lp.project, "declaredOnly");
            ei_dump_calls_from(store, lp.project, "unannotated");
            ei_dump_calls_from(store, lp.project, "viaAlias");
            ei_dump_calls_from(store, lp.project, "viaAliasMember");
            ei_dump_calls_from(store, lp.project, "built");
            ei_dump_calls_from(store, lp.project, "param");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-30: object-type alias body not swept -> red, viaAlias->Provider.refund=0 viaAliasMember->Store.mark=0 (want 1)
// mutation-checked 2026-10-30: local built class not preferred over the interface annotation -> red, built->Router.refund=0 built->Provider.refund=1
// mutation-checked 2026-10-30: module Variable gets no cross-file type -> red, imported->Router.refund=0 declaredOnly->Provider.refund=0 (want 1)
// mutation-checked 2026-10-30: cross-file built class not preferred over an Interface annotation -> red, imported->Router.refund=0 imported->Provider.refund=1
TEST(ei_ts_interface_typed_receiver_links_what_the_code_shows) {
    ASSERT_TRUE(ei_ts_interface_typed_receiver_case());
    PASS();
}

/* Calls through an alias of a utility type. a SaaS app's payment cores take
 * `deps: NmiReservationCoreDeps` with `type NmiReservationCoreDeps =
 * Omit<NmiReservationDeps, "readTicket">`, and every `deps.x()` there was a
 * miss: the alias had no target, so `deps` had no members. For call resolution
 * Omit, Pick, Partial, Required, Readonly and NonNullable keep the wrapped
 * type's members, so the alias now names that type: `deps.take()` links to
 * `Deps.take` as it would through `Deps` itself. Covered: an alias in the same
 * file as the type (the SaaS app's own shape), aliases of an imported type (Omit,
 * Pick, Readonly, Required), and a parameter typed `Pick<...>` directly (it
 * already linked). NOT covered: an alias IMPORTED from another file still has no
 * target there, since cross-file types carry no alias (filed). A second type
 * with a same-named member (`Other.take`) makes a name-only guess ambiguous, so
 * only the type can decide, and the call never reaches the other type. `pad` >
 * MIN_FILES_FOR_PARALLEL(50) runs the parallel pipeline too. */
static int ei_ts_utility_alias_receiver_case(int pad) {
    enum { EI_TA_BASE = 6, EI_TA_MAX = EI_TA_BASE + 64 };
    static char names[EI_TA_MAX][32];
    EILangFile f[EI_TA_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"};
    f[n++] = (EILangFile){"src/deps.ts",
                          "export type Deps = {\n"
                          "  readonly take: (n: number) => number;\n"
                          "  readonly readTicket: (t: string) => string;\n};\n"};
    f[n++] = (EILangFile){"src/other.ts", "export type Other = {\n"
                                          "  readonly take: (n: number) => number;\n};\n"};
    f[n++] = (EILangFile){"src/same.ts",
                          "export type SDeps = {\n"
                          "  readonly lock: (k: string) => number;\n"
                          "  readonly readTicket: (t: string) => string;\n};\n\n"
                          "export type SCore = Omit<SDeps, \"readTicket\">;\n\n"
                          "export function viaSame(deps: SCore): number {\n"
                          "  return deps.lock(\"k\");\n}\n"};
    f[n++] = (EILangFile){"src/use.ts",
                          "import type { Deps } from \"./deps\";\n"
                          "import type { Other } from \"./other\";\n\n"
                          "type CoreDeps = Omit<Deps, \"readTicket\">;\n"
                          "type PickDeps = Pick<Deps, \"take\">;\n"
                          "type RoDeps = Readonly<Deps>;\n"
                          "type ReqDeps = Required<Deps>;\n\n"
                          "export function viaOmit(deps: CoreDeps): number {\n"
                          "  return deps.take(1);\n}\n\n"
                          "export function viaPick(deps: PickDeps): number {\n"
                          "  return deps.take(2);\n}\n\n"
                          "export function viaReadonly(deps: RoDeps): number {\n"
                          "  return deps.take(3);\n}\n\n"
                          "export function viaRequired(deps: ReqDeps): number {\n"
                          "  return deps.take(4);\n}\n\n"
                          "export function viaPickParam(deps: Pick<Deps, \"take\">): number {\n"
                          "  return deps.take(5);\n}\n\n"
                          "export function viaOther(o: Other): number {\n"
                          "  return o.take(6);\n}\n"};
    for (int i = 0; i < pad && n < EI_TA_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    const char *callers[] = {"viaOmit", "viaPick", "viaReadonly", "viaRequired", "viaPickParam"};
    int right[5];
    int wrong[5];
    int ok = store != NULL;
    for (int i = 0; i < 5; i++) {
        right[i] = store ? ei_calls_to_any_qn(store, lp.project, callers[i], "take",
                                              "deps.Deps.take")
                         : -2;
        wrong[i] = store ? ei_calls_to_any_qn(store, lp.project, callers[i], "take",
                                              "other.Other.take")
                         : -2;
        ok = ok && right[i] == 1 && wrong[i] == 0;
    }
    int same = store ? ei_calls_to_any_qn(store, lp.project, "viaSame", "lock", "same.SDeps.lock")
                     : -2;
    int other_right = store ? ei_calls_to_any_qn(store, lp.project, "viaOther", "take",
                                                 "other.Other.take")
                            : -2;
    int other_wrong = store ? ei_calls_to_any_qn(store, lp.project, "viaOther", "take",
                                                 "deps.Deps.take")
                            : -2;
    ok = ok && same == 1 && other_right == 1 && other_wrong == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts utility alias pad=%d] ->Deps.take (want 1 each): omit=%d pick=%d "
                "readonly=%d required=%d pickParam=%d; ->Other.take (want 0 each): omit=%d "
                "pick=%d readonly=%d required=%d pickParam=%d; viaSame->SDeps.lock=%d (want 1); "
                "viaOther->Other.take=%d (want 1) ->Deps.take=%d (want 0)\n",
                pad, right[0], right[1], right[2], right[3], right[4], wrong[0], wrong[1],
                wrong[2], wrong[3], wrong[4], same, other_right, other_wrong);
        if (store) {
            for (int i = 0; i < 5; i++) {
                ei_dump_calls_from(store, lp.project, callers[i]);
            }
            ei_dump_calls_from(store, lp.project, "viaSame");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-31: utility alias gets no target -> red both legs, omit/pick/readonly/required=0 viaSame->SDeps.lock=0 (want 1), pickParam stays 1, Other.take never linked
TEST(ei_ts_utility_alias_receiver_links_wrapped_type) {
    int sequential_ok = ei_ts_utility_alias_receiver_case(0);
    int parallel_ok = ei_ts_utility_alias_receiver_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* Nodes named `name` whose QN ends in `qn_suffix` and whose label is `label`. */
static int ei_nodes_with_label(cbm_store_t *store, const char *project, const char *name,
                               const char *qn_suffix, const char *label) {
    cbm_node_t *nodes = NULL;
    int count = 0;
    if (cbm_store_find_nodes_by_name(store, project, name, &nodes, &count) != CBM_STORE_OK) {
        return -1;
    }
    int hits = 0;
    size_t sl = strlen(qn_suffix);
    for (int i = 0; i < count; i++) {
        const char *qn = nodes[i].qualified_name;
        size_t ql = qn ? strlen(qn) : 0;
        if (ql >= sl && strcmp(qn + ql - sl, qn_suffix) == 0 && nodes[i].label &&
            strcmp(nodes[i].label, label) == 0) {
            hits++;
        }
    }
    cbm_store_free_nodes(nodes, count);
    return hits;
}

/* A module that takes a nested slice of a client (`deps.db.cronJobState.findUnique()`,
 * `db: { cronJobState: { findUnique(): T } }`) calls a member two inline levels down,
 * through a level (`db`) that holds no function of its own. Each grouped level is a
 * Field node with the members' DEFINES_METHOD edges, so the middle level registers
 * as a type and the call links, in the file, from another file, and four levels down
 * through an object-type alias. A level with no function at any depth (`other`) gets
 * no node. Decoy: the same method name in a class elsewhere. */
static int ei_ts_nested_level_member_case(int pad) {
    enum { EI_NL_BASE = 5, EI_NL_MAX = EI_NL_BASE + 64 };
    static char names[EI_NL_MAX][32];
    EILangFile f[EI_NL_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"};
    f[n++] = (EILangFile){"src/jobs.ts",
                          "export interface JobsDeps {\n  db: {\n    cronJobState: {\n"
                          "      findUnique(args: { job: string }): Promise<number>;\n    };\n"
                          "    other: {\n      count: number;\n    };\n  };\n}\n\n"
                          "type Nest = {\n  outer: {\n    mid: {\n      inner: {\n"
                          "        ping(): number;\n      };\n    };\n  };\n};\n\n"
                          "export async function isEnabled(deps: JobsDeps): Promise<number> {\n"
                          "  return deps.db.cronJobState.findUnique({ job: \"x\" });\n}\n\n"
                          "export function deep(n: Nest): number {\n"
                          "  return n.outer.mid.inner.ping();\n}\n"};
    f[n++] = (EILangFile){"src/use.ts",
                          "import type { JobsDeps } from \"./jobs\";\n\n"
                          "export async function check(deps: JobsDeps): Promise<number> {\n"
                          "  return deps.db.cronJobState.findUnique({ job: \"y\" });\n}\n"};
    f[n++] = (EILangFile){"src/other.ts", "export class Other {\n  findUnique(id: string): number {\n"
                                          "    return 1;\n  }\n  ping(): number {\n"
                                          "    return 2;\n  }\n}\n"};
    for (int i = 0; i < pad && n < EI_NL_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    const char *find_qn = "jobs.JobsDeps.db.cronJobState.findUnique";
    const char *ping_qn = "jobs.Nest.outer.mid.inner.ping";
    int enabled = store ? ei_calls_to_any_qn(store, lp.project, "isEnabled", "findUnique", find_qn)
                        : -2;
    int cross = store ? ei_calls_to_any_qn(store, lp.project, "check", "findUnique", find_qn) : -2;
    int deep = store ? ei_calls_to_any_qn(store, lp.project, "deep", "ping", ping_qn) : -2;
    int enabled_other = store ? ei_calls_to_any_qn(store, lp.project, "isEnabled", "findUnique",
                                                   "other.Other.findUnique")
                              : -2;
    int deep_other =
        store ? ei_calls_to_any_qn(store, lp.project, "deep", "ping", "other.Other.ping") : -2;
    int db_field =
        store ? ei_nodes_with_label(store, lp.project, "db", "jobs.JobsDeps.db", "Field") : -2;
    int state_field = store ? ei_nodes_with_label(store, lp.project, "cronJobState",
                                                  "jobs.JobsDeps.db.cronJobState", "Field")
                            : -2;
    int mid_field =
        store ? ei_nodes_with_label(store, lp.project, "mid", "jobs.Nest.outer.mid", "Field") : -2;
    int other_field = store ? ei_nodes_with_label(store, lp.project, "other",
                                                  "jobs.JobsDeps.db.other", "Field")
                            : -2;
    int owns_find = store ? ei_edges_to_any_qn(store, lp.project, "DEFINES_METHOD", "cronJobState",
                                               "findUnique", find_qn)
                          : -2;
    int owns_ping = store ? ei_edges_to_any_qn(store, lp.project, "DEFINES_METHOD", "inner", "ping",
                                               ping_qn)
                          : -2;
    int ok = enabled == 1 && cross == 1 && deep == 1 && enabled_other == 0 && deep_other == 0 &&
             db_field == 1 && state_field == 1 && mid_field == 1 && other_field == 0 &&
             owns_find == 1 && owns_ping == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts nested level pad=%d] isEnabled=%d check=%d deep=%d (want 1 each); "
                "->Other: isEnabled=%d deep=%d (want 0); Field nodes db=%d cronJobState=%d mid=%d "
                "(want 1) other=%d (want 0); DEFINES_METHOD cronJobState->findUnique=%d "
                "inner->ping=%d (want 1)\n",
                pad, enabled, cross, deep, enabled_other, deep_other, db_field, state_field,
                mid_field, other_field, owns_find, owns_ping);
        if (store) {
            ei_dump_calls_from(store, lp.project, "isEnabled");
            ei_dump_calls_from(store, lp.project, "check");
            ei_dump_calls_from(store, lp.project, "deep");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-01: level walked only with a direct function (ts_object_type_has_function_member) -> red both legs, every link and node -1/0
// mutation-checked 2026-11-01: no Field owner per level -> red, Field nodes and DEFINES_METHOD 0, links kept
// mutation-checked 2026-11-01: resolver registers no level (ts_register_member_object_levels) -> red, isEnabled/check/deep 0, nodes kept
TEST(ei_ts_nested_level_member_links_through_level) {
    int sequential_ok = ei_ts_nested_level_member_case(0);
    int parallel_ok = ei_ts_nested_level_member_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A value read by subscript has the type its declaration states (a SaaS app's
 * `const say = MESSAGES[voice]` with `MESSAGES: Record<MoveVoice, MoveMessages>`, then
 * `say.moved(name)`): a Record's value type, through `Readonly<...>` too, a direct
 * Record member (`MESSAGES.admin.moved()`), a string-literal key (`MESSAGES["player"]`)
 * and an array's element (`hs[0].run()`, `Handler[]`). Decoys: the same method names
 * in a class elsewhere, and an index into a value of unknown type. */
static int ei_ts_subscript_type_case(int pad) {
    enum { EI_SX_BASE = 5, EI_SX_MAX = EI_SX_BASE + 64 };
    static char names[EI_SX_MAX][32];
    EILangFile f[EI_SX_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"};
    f[n++] = (EILangFile){
        "src/swap.ts",
        "type Voice = \"player\" | \"admin\";\n\n"
        "interface MoveMessages {\n  sameDivision: string;\n"
        "  moved: (name: string) => string;\n  full: (name: string) => string;\n}\n\n"
        "interface Handler {\n  run(): number;\n}\n\n"
        "const MESSAGES: Record<Voice, MoveMessages> = {\n"
        "  player: { sameDivision: \"a\", moved: (n) => n, full: (n) => n },\n"
        "  admin: { sameDivision: \"b\", moved: (n) => n, full: (n) => n },\n};\n\n"
        "const FROZEN: Readonly<Record<string, MoveMessages>> = MESSAGES;\n\n"
        "export function viaIndex(voice: Voice): string {\n"
        "  const say = MESSAGES[voice];\n  return say.moved(\"x\");\n}\n\n"
        "export function viaFrozen(key: string): string {\n"
        "  return FROZEN[key].full(\"y\");\n}\n\n"
        "export function viaMember(): string {\n  return MESSAGES.admin.moved(\"z\");\n}\n\n"
        "export function viaLiteral(): string {\n  return MESSAGES[\"player\"].full(\"w\");\n}\n\n"
        "export function viaArray(hs: Handler[]): number {\n  return hs[0].run();\n}\n\n"
        "export function viaUnknown(bag: any): number {\n  return bag[0].run();\n}\n"};
    f[n++] = (EILangFile){"src/other.ts",
                          "export class Other {\n  moved(n: string): string {\n    return n;\n  }\n"
                          "  full(n: string): string {\n    return n;\n  }\n"
                          "  run(): number {\n    return 1;\n  }\n}\n"};
    for (int i = 0; i < pad && n < EI_SX_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    const char *moved_qn = "swap.MoveMessages.moved";
    const char *full_qn = "swap.MoveMessages.full";
    int index = store ? ei_calls_to_any_qn(store, lp.project, "viaIndex", "moved", moved_qn) : -2;
    int frozen = store ? ei_calls_to_any_qn(store, lp.project, "viaFrozen", "full", full_qn) : -2;
    int member = store ? ei_calls_to_any_qn(store, lp.project, "viaMember", "moved", moved_qn) : -2;
    int literal = store ? ei_calls_to_any_qn(store, lp.project, "viaLiteral", "full", full_qn) : -2;
    int array =
        store ? ei_calls_to_any_qn(store, lp.project, "viaArray", "run", "swap.Handler.run") : -2;
    int index_other = store ? ei_calls_to_any_qn(store, lp.project, "viaIndex", "moved",
                                                 "other.Other.moved")
                            : -2;
    int array_other =
        store ? ei_calls_to_any_qn(store, lp.project, "viaArray", "run", "other.Other.run") : -2;
    int unknown_other =
        store ? ei_calls_to_any_qn(store, lp.project, "viaUnknown", "run", "other.Other.run") : -2;
    int unknown_handler =
        store ? ei_calls_to_any_qn(store, lp.project, "viaUnknown", "run", "swap.Handler.run")
              : -2;
    int ok = index == 1 && frozen == 1 && member == 1 && literal == 1 && array == 1 &&
             index_other == 0 && array_other == 0 && unknown_other == 0 && unknown_handler == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts subscript pad=%d] index=%d frozen=%d member=%d literal=%d array=%d "
                "(want 1 each); ->Other: index=%d array=%d unknown=%d, unknown->Handler=%d "
                "(want 0 each)\n",
                pad, index, frozen, member, literal, array, index_other, array_other,
                unknown_other, unknown_handler);
        if (store) {
            const char *callers[] = {"viaIndex", "viaFrozen", "viaMember",
                                     "viaLiteral", "viaArray",  "viaUnknown"};
            for (int i = 0; i < 6; i++) {
                ei_dump_calls_from(store, lp.project, callers[i]);
            }
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-01: subscript branch off (ts_eval_expr_type) -> red both legs, index/frozen/literal/array 0, member stays 1
// mutation-checked 2026-11-01: Record member read off (lookup_member_type_at TEMPLATE) -> red, member and literal 0
// mutation-checked 2026-11-01: array element off (ts_subscript_type) -> red, array 0, the rest kept
TEST(ei_ts_subscript_reads_declared_type) {
    int sequential_ok = ei_ts_subscript_type_case(0);
    int parallel_ok = ei_ts_subscript_type_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A deps object typed by the functions it is built from (a SaaS app's
 * `alert: typeof alertNmiPaymentNeedsPerson`, then `deps.alert(...)`, also inside the
 * arrow a factory returns) calls a member typed by a value's type. That member is a
 * Method `Deps.alert`, as an inline function-typed member is, and the call links to it:
 * through an object-type alias, an interface, a returned closure and from another
 * file. Decoys: the same member name in a class elsewhere, and the function the type
 * names (the call reaches the member, which a test may fill with a fake). */
static int ei_ts_typeof_member_case(int pad) {
    enum { EI_TQ_BASE = 6, EI_TQ_MAX = EI_TQ_BASE + 64 };
    static char names[EI_TQ_MAX][32];
    EILangFile f[EI_TQ_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"};
    f[n++] = (EILangFile){"src/alerts.ts",
                          "export async function alertPerson(id: string): Promise<void> {\n"
                          "  return;\n}\n\n"
                          "export function recordEvent(e: string): number {\n  return 1;\n}\n"};
    f[n++] = (EILangFile){"src/follow.ts",
                          "import { alertPerson, recordEvent } from \"./alerts\";\n\n"
                          "export type FollowDeps = {\n  readonly alert: typeof alertPerson;\n"
                          "  readonly now: () => number;\n};\n\n"
                          "export interface Recorder {\n  record: typeof recordEvent;\n}\n\n"
                          "export function direct(deps: FollowDeps): Promise<void> {\n"
                          "  return deps.alert(\"a\");\n}\n\n"
                          "export function followUp(deps: FollowDeps): () => Promise<number> {\n"
                          "  return async () => {\n    await deps.alert(\"b\");\n"
                          "    return deps.now();\n  };\n}\n\n"
                          "export function viaIface(r: Recorder): number {\n"
                          "  return r.record(\"c\");\n}\n"};
    f[n++] = (EILangFile){"src/use.ts",
                          "import type { FollowDeps } from \"./follow\";\n\n"
                          "export function check(d: FollowDeps): Promise<void> {\n"
                          "  return d.alert(\"d\");\n}\n"};
    f[n++] = (EILangFile){"src/other.ts",
                          "export class Other {\n  alert(id: string): number {\n    return 1;\n  }\n"
                          "  record(e: string): number {\n    return 2;\n  }\n}\n"};
    for (int i = 0; i < pad && n < EI_TQ_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    const char *alert_qn = "follow.FollowDeps.alert";
    int direct = store ? ei_calls_to_any_qn(store, lp.project, "direct", "alert", alert_qn) : -2;
    int closure = store ? ei_calls_to_any_qn(store, lp.project, "followUp", "alert", alert_qn) : -2;
    int iface = store ? ei_calls_to_any_qn(store, lp.project, "viaIface", "record",
                                           "follow.Recorder.record")
                      : -2;
    int cross = store ? ei_calls_to_any_qn(store, lp.project, "check", "alert", alert_qn) : -2;
    int direct_other =
        store ? ei_calls_to_any_qn(store, lp.project, "direct", "alert", "other.Other.alert") : -2;
    int cross_other =
        store ? ei_calls_to_any_qn(store, lp.project, "check", "alert", "other.Other.alert") : -2;
    int iface_other = store ? ei_calls_to_any_qn(store, lp.project, "viaIface", "record",
                                                 "other.Other.record")
                            : -2;
    int direct_fn = store ? ei_calls_to_any_qn(store, lp.project, "direct", "alertPerson",
                                               "alerts.alertPerson")
                          : -2;
    int ok = direct == 1 && closure == 1 && iface == 1 && cross == 1 && direct_other == 0 &&
             cross_other == 0 && iface_other == 0 && direct_fn <= 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts typeof member pad=%d] direct=%d followUp(closure)=%d viaIface=%d check=%d "
                "(want 1 each); ->Other: direct=%d check=%d viaIface=%d (want 0); "
                "direct->alertPerson=%d (want 0 or -1)\n",
                pad, direct, closure, iface, cross, direct_other, cross_other, iface_other,
                direct_fn);
        if (store) {
            ei_dump_calls_from(store, lp.project, "direct");
            ei_dump_calls_from(store, lp.project, "followUp");
            ei_dump_calls_from(store, lp.project, "viaIface");
            ei_dump_calls_from(store, lp.project, "check");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-01: `typeof` member not a Method (ts_type_member_is_function) -> red both legs, direct/closure/iface/check -1 (node missing), decoys 0
TEST(ei_ts_typeof_member_links) {
    int sequential_ok = ei_ts_typeof_member_case(0);
    int parallel_ok = ei_ts_typeof_member_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* Two calls that cannot reach this module's same-named declaration, both SaaS app
 * wrong links: a bare call to a parameter (`organiserOrg()` in `mayPlaceAt(...,
 * organiserOrg)`), beside a same-named const nested in another function, which the
 * extractor names at module level; and a member call on a runtime global the file
 * never declares (`Notification.requestPermission()`), beside an object literal's
 * `requestPermission`. Neither links by same_module any more. Kept: the nested const
 * called in its own function, and a member call on a local object that holds it, and
 * `window.gtag()` in a file whose `declare global` gives `Window` that member and that
 * assigns it (`window.gtag = function gtag() {}`), the function the call runs, and
 * `global.trace()` beside `declare global { var trace }` (Node's spelling). Decoys in the
 * augmenting file: members its block does not declare (`localStorage.getItem()` beside a
 * local `getItem`, `window.close()` beside a local `close`) stay refused. */
static int ei_ts_not_module_decl_case(int pad) {
    enum { EI_NP_BASE = 6, EI_NP_MAX = EI_NP_BASE + 64 };
    static char names[EI_NP_MAX][32];
    EILangFile f[EI_NP_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"};
    f[n++] = (EILangFile){
        "src/guard.ts",
        "async function eventOrgId(id: string): Promise<string | null> {\n  return id;\n}\n\n"
        "async function mayPlaceAt(user: string, organiserOrg: () => Promise<string | null>):"
        " Promise<boolean> {\n"
        "  const orgId = await organiserOrg();\n  return orgId !== null && user !== \"\";\n}\n\n"
        "export async function place(user: string, eventId: string): Promise<boolean> {\n"
        "  const organiserOrg = () => eventOrgId(eventId);\n"
        "  const first = await organiserOrg();\n"
        "  return first !== null && (await mayPlaceAt(user, organiserOrg));\n}\n"};
    f[n++] = (EILangFile){
        "src/push.ts",
        "export async function usePush(): Promise<{ requestPermission: () => Promise<string> }> {\n"
        "  await Notification.requestPermission();\n"
        "  return { requestPermission: () => Notification.requestPermission() };\n}\n"};
    f[n++] = (EILangFile){
        "src/gtm.ts",
        "declare global {\n  interface Window {\n    gtag: (...args: unknown[]) => void;\n  }\n}\n\n"
        "export function initGtm(): void {\n"
        "  window.gtag = function gtag(...args: unknown[]) {\n    void args;\n  };\n}\n\n"
        "export function track(name: string): void {\n  window.gtag(\"event\", name);\n}\n\n"
        "export function getItem(k: string): string {\n  return k;\n}\n\n"
        "export function load(k: string): string | null {\n  return localStorage.getItem(k);\n}\n\n"
        "export function close(): void {}\n\n"
        "export function shut(): void {\n  window.close();\n}\n"};
    f[n++] = (EILangFile){
        "src/trace.ts",
        "declare global {\n  var trace: (m: string) => void;\n}\n\n"
        "export function initTrace(): void {\n"
        "  global.trace = function trace(m: string) {\n    void m;\n  };\n}\n\n"
        "export function logIt(): void {\n  global.trace(\"x\");\n}\n"};
    for (int i = 0; i < pad && n < EI_NP_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int param = store ? ei_calls_to_any_qn(store, lp.project, "mayPlaceAt", "organiserOrg",
                                           "guard.organiserOrg")
                      : -2;
    int own = store ? ei_calls_to_any_qn(store, lp.project, "place", "organiserOrg",
                                         "guard.organiserOrg")
                    : -2;
    int global = store ? ei_calls_to_any_qn(store, lp.project, "usePush", "requestPermission",
                                            "push.requestPermission")
                       : -2;
    int augmented = store ? ei_calls_between(store, lp.project, "track", "gtag") : -2;
    int node_global = store ? ei_calls_between(store, lp.project, "logIt", "trace") : -2;
    int storage = store ? ei_calls_between(store, lp.project, "load", "getItem") : -2;
    int undeclared = store ? ei_calls_between(store, lp.project, "shut", "close") : -2;
    int ok = param == 0 && own == 1 && global <= 0 && augmented == 1 && node_global == 1 &&
             storage == 0 && undeclared == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts not module decl pad=%d] mayPlaceAt->guard.organiserOrg=%d (want 0); "
                "place->guard.organiserOrg=%d (want 1); usePush->push.requestPermission=%d "
                "(want 0 or -1); track->gtag=%d (want 1); logIt->trace=%d (want 1); "
                "load->getItem=%d (want 0); shut->close=%d (want 0)\n",
                pad, param, own, global, augmented, node_global, storage, undeclared);
        if (store) {
            ei_dump_calls_from(store, lp.project, "mayPlaceAt");
            ei_dump_calls_from(store, lp.project, "place");
            ei_dump_calls_from(store, lp.project, "usePush");
            ei_dump_calls_from(store, lp.project, "track");
            ei_dump_calls_from(store, lp.project, "logIt");
            ei_dump_calls_from(store, lp.project, "load");
            ei_dump_calls_from(store, lp.project, "shut");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-01: parameter call not marked (lsp_ts_not_module_decl) -> red both passes, mayPlaceAt->guard.organiserOrg=1, the rest kept
// mutation-checked 2026-11-01: runtime-global member call not marked -> red both passes, usePush->push.requestPermission=1, the rest kept
// mutation-checked 2026-11-01: gate off (cbm_pipeline_ts_not_module_decl) -> red both legs, both wrong links 1
// mutation-checked 2026-11-01: global row also in a `declare global` file (ts_source_augments_global) -> red, track->gtag=0, the rest kept
// mutation-checked 2026-11-14: augmented-global exemption off (cbm_pipeline_ts_augmented_global) -> upstream's builtin-global receiver gate drops it, red both legs, track->gtag=0, the rest kept
// mutation-checked 2026-11-14: any `declare global` block exempts every member (ts_global_block_declares bypassed) -> red both legs, load->getItem=1, shut->close=1, the rest kept
// mutation-checked 2026-11-14: `global` not a runtime global (ts_runtime_global_name) -> red both legs, logIt->trace=0, the rest kept
TEST(ei_ts_param_and_global_calls_not_module_decl) {
    int sequential_ok = ei_ts_not_module_decl_case(0);
    int parallel_ok = ei_ts_not_module_decl_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A member whose declared type is a named type from another file (`lock: KeyLock`,
 * `private readonly keyLock: KeyLock`) is a Method when its own file calls it
 * (`deps.lock(...)`, `this.keyLock(...)`): TypeScript compiles that call only when the
 * member is callable. So is a class field typed by a same-file alias or an inline
 * function type (`fetchImpl: FetchLike`, `cb: (x) => string`). Decoys: data members never
 * called (`store: Store`, `label: Label`) get no Method, and a call through one
 * (`deps.store.get()`) still reaches the store's own method. */
static int ei_ts_call_proven_member_case(int pad) {
    enum { EI_CP_BASE = 5, EI_CP_MAX = EI_CP_BASE + 64 };
    static char names[EI_CP_MAX][32];
    EILangFile f[EI_CP_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"};
    f[n++] = (EILangFile){
        "src/locks.ts",
        "export type KeyLock = <T>(key: string, work: () => Promise<T>) => Promise<T>;\n"
        "export const withKeyLock: KeyLock = async (key, work) => work();\n"
        "export interface Store {\n  get(k: string): string;\n}\n"
        "export type Label = { text: string };\n"};
    f[n++] = (EILangFile){
        "src/charge.ts",
        "import { type KeyLock, type Store, type Label } from \"./locks\";\n\n"
        "export interface ChargeDeps {\n  readonly lock: KeyLock;\n  readonly store: Store;\n"
        "  readonly label: Label;\n}\n\n"
        "export async function charge(deps: ChargeDeps): Promise<string> {\n"
        "  const v = deps.store.get(deps.label.text);\n"
        "  return deps.lock(\"k\", async () => v);\n}\n"};
    f[n++] = (EILangFile){
        "src/provider.ts",
        "import { type KeyLock, withKeyLock } from \"./locks\";\n\n"
        "type FetchLike = (url: string) => Promise<string>;\n\n"
        "export class Provider {\n"
        "  private readonly keyLock: KeyLock;\n"
        "  private readonly fetchImpl: FetchLike;\n"
        "  private readonly cb: (x: string) => string;\n"
        "  constructor(lock?: KeyLock, f?: FetchLike) {\n"
        "    this.keyLock = lock ?? withKeyLock;\n"
        "    this.fetchImpl = f ?? (async (u: string) => u);\n"
        "    this.cb = (x: string) => x;\n  }\n"
        "  async run(): Promise<string> {\n"
        "    const body = await this.fetchImpl(\"u\");\n"
        "    const out = this.cb(body);\n"
        "    return this.keyLock(\"k\", async () => out);\n  }\n}\n"};
    for (int i = 0; i < pad && n < EI_CP_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int lock = store ? ei_calls_to_any_qn(store, lp.project, "charge", "lock", "ChargeDeps.lock")
                     : -2;
    int get = store ? ei_calls_to_any_qn(store, lp.project, "charge", "get", "Store.get") : -2;
    int label = store ? ei_nodes_with_label(store, lp.project, "label", "ChargeDeps.label", "Method")
                      : -2;
    int data = store ? ei_nodes_with_label(store, lp.project, "store", "ChargeDeps.store", "Method")
                     : -2;
    int key = store ? ei_calls_to_any_qn(store, lp.project, "run", "keyLock", "Provider.keyLock")
                    : -2;
    int fetch = store ? ei_calls_to_any_qn(store, lp.project, "run", "fetchImpl",
                                           "Provider.fetchImpl")
                      : -2;
    int cb = store ? ei_calls_to_any_qn(store, lp.project, "run", "cb", "Provider.cb") : -2;
    int ok = lock == 1 && get == 1 && label == 0 && data == 0 && key == 1 && fetch == 1 &&
             cb == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts call-proven member pad=%d] charge->ChargeDeps.lock=%d (want 1); "
                "charge->Store.get=%d (want 1); Method ChargeDeps.label=%d store=%d (want 0 0); "
                "run->Provider.keyLock=%d fetchImpl=%d cb=%d (want 1 1 1)\n",
                pad, lock, get, label, data, key, fetch, cb);
        if (store) {
            ei_dump_calls_from(store, lp.project, "charge");
            ei_dump_calls_from(store, lp.project, "run");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-01: interface member typed by a named type not a Method -> red both legs, charge->ChargeDeps.lock=-1 (node missing), the rest kept
// mutation-checked 2026-11-01: class field with no function value not a Method -> red both legs, keyLock/fetchImpl/cb -1, the rest kept
// mutation-checked 2026-11-01: call proof always true (ts_member_called_here, since index version 34 ts_member_called_on) -> red both legs, Method ChargeDeps.label=1 store=1
TEST(ei_ts_call_proven_member_links) {
    int sequential_ok = ei_ts_call_proven_member_case(0);
    int parallel_ok = ei_ts_call_proven_member_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* The call that proves a member callable must go through that member's own owner.
 * `console.log(...)` beside a `log: Logger` member, or `this.log.info(...)` through a
 * `log: Logger` field, proves nothing about `log`: neither becomes a Method. A
 * `deps.lock(...)` with `deps: LogDeps` does, and so does a call one level down,
 * `deps.db.lock(...)` with `deps: Deps` and `Deps = { db: { lock: KeyLock } }`, whose
 * level holds no function of its own and was not walked before. */
static int ei_ts_owner_proven_member_case(int pad) {
    enum { EI_OP_BASE = 4, EI_OP_MAX = EI_OP_BASE + 64 };
    static char names[EI_OP_MAX][32];
    EILangFile f[EI_OP_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"};
    f[n++] = (EILangFile){
        "src/locks.ts",
        "export type KeyLock = <T>(key: string, work: () => Promise<T>) => Promise<T>;\n"
        "export interface Logger {\n  info(m: string): void;\n  log(m: string): void;\n"
        "  name: string;\n}\n"};
    f[n++] = (EILangFile){
        "src/owner.ts",
        "import { type KeyLock, type Logger } from \"./locks\";\n\n"
        "export interface LogDeps {\n  readonly log: Logger;\n  readonly lock: KeyLock;\n}\n\n"
        "export async function viaConsole(deps: LogDeps): Promise<string> {\n"
        "  console.log(deps.log.name);\n  return deps.lock(\"k\", async () => \"v\");\n}\n\n"
        "export class Svc {\n  private readonly log: Logger;\n"
        "  constructor(l: Logger) {\n    this.log = l;\n  }\n"
        "  run(): void {\n    console.log(\"x\");\n    this.log.info(\"y\");\n"
        "    this.log.log(\"z\");\n  }\n}\n\n"
        "export type Deps = { db: { lock: KeyLock } };\n\n"
        "export async function nested(deps: Deps): Promise<string> {\n"
        "  return deps.db.lock(\"k\", async () => \"v\");\n}\n\n"
        "export interface WideDeps {\n  readonly gate: KeyLock;\n}\n\n"
        "export interface PickDeps {\n  readonly hold: KeyLock;\n  readonly tag: string;\n}\n\n"
        "export async function widened(deps: WideDeps & { extra: number }): Promise<string> {\n"
        "  return deps.gate(\"k\", async () => \"v\");\n}\n\n"
        "export async function picked(deps: Pick<PickDeps, \"hold\">): Promise<string> {\n"
        "  return deps.hold(\"k\", async () => \"v\");\n}\n"};
    for (int i = 0; i < pad && n < EI_OP_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int iface_log = store ? ei_nodes_with_label(store, lp.project, "log", "LogDeps.log", "Method")
                          : -2;
    int class_log = store ? ei_nodes_with_label(store, lp.project, "log", "Svc.log", "Method") : -2;
    int lock = store ? ei_calls_to_any_qn(store, lp.project, "viaConsole", "lock", "LogDeps.lock")
                     : -2;
    int info = store ? ei_calls_to_any_qn(store, lp.project, "run", "info", "Logger.info") : -2;
    int level = store ? ei_calls_to_any_qn(store, lp.project, "nested", "lock", "Deps.db.lock")
                      : -2;
    int gate = store ? ei_nodes_with_label(store, lp.project, "gate", "WideDeps.gate", "Method")
                     : -2;
    int hold = store ? ei_nodes_with_label(store, lp.project, "hold", "PickDeps.hold", "Method")
                     : -2;
    int ok = iface_log == 0 && class_log == 0 && lock == 1 && info == 1 && level == 1 &&
             gate == 1 && hold == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts owner-proven member pad=%d] Method LogDeps.log=%d Svc.log=%d (want 0 0); "
                "viaConsole->LogDeps.lock=%d run->Logger.info=%d nested->Deps.db.lock=%d "
                "(want 1 1 1); Method WideDeps.gate=%d PickDeps.hold=%d (want 1 1)\n",
                pad, iface_log, class_log, lock, info, level, gate, hold);
        if (store) {
            ei_dump_calls_from(store, lp.project, "viaConsole");
            ei_dump_calls_from(store, lp.project, "nested");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-01: a level holding only a call-proven member not walked -> red both legs, nested->Deps.db.lock=-1 (node missing), the rest kept
// mutation-checked 2026-11-01 (index version 35): owner check off, any key ending `.log` proves it -> red both legs, Method LogDeps.log=1 Svc.log=1 through `this.log.log()`, the rest kept (it stayed green before that call was added)
// mutation-checked 2026-11-01: intersections and Pick/Omit not unwrapped (ts_owner_type_rows) -> red both legs, Method WideDeps.gate=0 PickDeps.hold=0, the rest kept
TEST(ei_ts_member_proven_only_through_its_owner) {
    int sequential_ok = ei_ts_owner_proven_member_case(0);
    int parallel_ok = ei_ts_owner_proven_member_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* The parameter gate, judged by the nearest binding. A `const organiserOrg` declared
 * in an inner function shadows the outer function's `organiserOrg` parameter, so its
 * call links to that const. A parameter that shadows an import (`function step(log =
 * noop) { log() }` beside `import { log }`) never links to the import. In JS a plain
 * or default parameter (`run(cb = noop) { cb() }`) is a parameter too, never the
 * module's `function cb()`. A namespace import named like a runtime global whose
 * target does not resolve (`import * as crypto from "@/lib/crypto"`, no such path) is
 * judged alike by both call passes (`*digest` is the count, compared across them). */
static int ei_ts_param_gate_nearest_case(int pad, int *digest) {
    enum { EI_PG_BASE = 9, EI_PG_MAX = EI_PG_BASE + 64 };
    static char names[EI_PG_MAX][32];
    EILangFile f[EI_PG_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"};
    f[n++] = (EILangFile){
        "src/shadow.ts",
        "async function eventOrgId(id: string): Promise<string | null> {\n  return id;\n}\n\n"
        "export function makeGuards(organiserOrg: () => Promise<string | null>) {\n"
        "  const place = async (id: string) => {\n"
        "    const organiserOrg = () => eventOrgId(id);\n"
        "    return organiserOrg();\n  };\n"
        "  return { place, outer: () => organiserOrg() };\n}\n"};
    f[n++] = (EILangFile){"src/logger.ts", "export function log(m: string): void {\n  void m;\n}\n"};
    f[n++] = (EILangFile){
        "src/step.ts",
        "import { log } from \"./logger\";\n\n"
        "const noop = (m: string): void => {\n  void m;\n};\n\n"
        "export function step(log = noop): void {\n  log(\"x\");\n}\n\n"
        "export function direct(): void {\n  log(\"y\");\n}\n"};
    f[n++] = (EILangFile){
        "src/run.js",
        "function cb() {\n  return 1;\n}\n\nfunction noop() {\n  return 0;\n}\n\n"
        "export function run(cb = noop) {\n  return cb();\n}\n\n"
        "export function runPlain(cb) {\n  return cb();\n}\n\n"
        "export function own() {\n  return cb();\n}\n\n"
        "function work() {\n  return 2;\n}\n\n"
        "export const withLock = work => work();\n"};
    f[n++] = (EILangFile){"src/lib/crypto.ts",
                          "export function hash(s: string): string {\n  return s;\n}\n"};
    f[n++] = (EILangFile){
        "src/usecrypto.ts",
        "import * as crypto from \"@/lib/crypto\";\n\n"
        "export function digest(s: string): string {\n  return crypto.hash(s);\n}\n"};
    for (int i = 0; i < pad && n < EI_PG_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int shadowed = store ? ei_calls_to_any_qn(store, lp.project, "place", "organiserOrg",
                                              "shadow.organiserOrg")
                         : -2;
    int outer = store ? ei_calls_to_any_qn(store, lp.project, "outer", "organiserOrg",
                                           "shadow.organiserOrg")
                      : -2;
    int imported = store ? ei_calls_to_any_qn(store, lp.project, "step", "log", "logger.log")
                         : -2;
    int direct = store ? ei_calls_to_any_qn(store, lp.project, "direct", "log", "logger.log")
                       : -2;
    int js_default = store ? ei_calls_to_any_qn(store, lp.project, "run", "cb", "run.cb") : -2;
    int js_plain = store ? ei_calls_to_any_qn(store, lp.project, "runPlain", "cb", "run.cb") : -2;
    int js_own = store ? ei_calls_to_any_qn(store, lp.project, "own", "cb", "run.cb") : -2;
    int js_lone = store ? ei_calls_to_any_qn(store, lp.project, "withLock", "work", "run.work")
                        : -2;
    *digest = store ? ei_calls_to_any_qn(store, lp.project, "digest", "hash", "crypto.hash") : -2;
    int ok = shadowed == 1 && outer <= 0 && imported <= 0 && direct == 1 && js_default <= 0 &&
             js_plain <= 0 && js_own == 1 && js_lone <= 0 && *digest != -2;
    if (!ok) {
        fprintf(stderr,
                "  [ts param gate nearest pad=%d] place->shadow.organiserOrg=%d (want 1); "
                "outer->shadow.organiserOrg=%d step->logger.log=%d (want 0 or -1); "
                "direct->logger.log=%d (want 1); run->run.cb=%d runPlain->run.cb=%d "
                "(want 0 or -1); own->run.cb=%d (want 1); withLock->run.work=%d (want 0 or -1); "
                "digest->crypto.hash=%d\n",
                pad, shadowed, outer, imported, direct, js_default, js_plain, js_own, js_lone,
                *digest);
        if (store) {
            ei_dump_calls_from(store, lp.project, "place");
            ei_dump_calls_from(store, lp.project, "step");
            ei_dump_calls_from(store, lp.project, "run");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-01: a nearer local never shadows a parameter (ts_block_declares) -> red both legs, place->shadow.organiserOrg=0, the rest kept
// mutation-checked 2026-11-01: parameter row does not refuse import_map (cbm_pipeline_ts_not_module_decl) -> red both legs, step->logger.log=1, the rest kept
// mutation-checked 2026-11-01: JS plain and default parameters not bound (bind_parameter) -> red both legs, run->run.cb=1 runPlain->run.cb=1, own kept 1
// mutation-checked 2026-11-01: JS default parameter not judged a parameter -> red both legs, run->run.cb=1, runPlain kept 0
// mutation-checked 2026-11-01 (index version 35): lone arrow parameter not bound (ts_bind_lone_parameter) -> red both legs, withLock->run.work=1, the rest kept
// not mutation-proven 2026-11-01: the runtime-global check ignoring the file's own imports stays green: digest->crypto.hash=0 in both passes either way, and a same-file `hash` beside it did not split them (Windows probe, 60 pad files)
TEST(ei_ts_param_gate_judged_by_nearest_binding) {
    int seq_digest = -3;
    int par_digest = -4;
    int sequential_ok = ei_ts_param_gate_nearest_case(0, &seq_digest);
    int parallel_ok = ei_ts_param_gate_nearest_case(60, &par_digest);
    if (seq_digest != par_digest) {
        fprintf(stderr, "  [ts param gate nearest] digest->crypto.hash seq=%d parallel=%d "
                        "(want equal)\n",
                seq_digest, par_digest);
    }
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    ASSERT_TRUE(seq_digest == par_digest);
    PASS();
}

/* A function expression is the caller of its own typed calls under the name the
 * extractor gives it: its own name (`return function inner() {}`, `const holder =
 * function named2() {}`, `{ k1: function namedInObj() {} }`, a named callback
 * `forEach(function visit() {})`), never the outer function, the declarator or the
 * key. An anonymous one at file level (`k2: function () {}`, `const anonConst =
 * function () {}`) has no node, so its calls are module code. Each shape calls its
 * own method of an imported class, so a lost call shows as a missing edge. */
static int ei_ts_fn_expr_own_name_case(int pad) {
    enum { EI_FX_BASE = 4, EI_FX_MAX = EI_FX_BASE + 64 };
    static char names[EI_FX_MAX][32];
    EILangFile f[EI_FX_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"};
    f[n++] = (EILangFile){"src/cl.ts",
                          "export class Cl {\n"
                          "  viaInner(): number {\n    return 1;\n  }\n"
                          "  viaNamed(): number {\n    return 2;\n  }\n"
                          "  viaObjNamed(): number {\n    return 3;\n  }\n"
                          "  viaObjAnon(): number {\n    return 4;\n  }\n"
                          "  viaAnonConst(): number {\n    return 5;\n  }\n"
                          "  viaCallback(): number {\n    return 6;\n  }\n"
                          "}\n"};
    f[n++] = (EILangFile){
        "src/fx.ts",
        "import { Cl } from \"./cl\";\n\n"
        "export function makeInner(c: Cl) {\n"
        "  return function inner(x: Cl) {\n    return x.viaInner();\n  };\n}\n\n"
        "export const holder = function named2(x: Cl) {\n  return x.viaNamed();\n};\n\n"
        "export const objKey = {\n"
        "  k1: function namedInObj(x: Cl) {\n    return x.viaObjNamed();\n  },\n"
        "  k2: function (x: Cl) {\n    return x.viaObjAnon();\n  },\n};\n\n"
        "export const anonConst = function (x: Cl) {\n  return x.viaAnonConst();\n};\n\n"
        "export function walk(c: Cl) {\n"
        "  [1].forEach(function visit(k: number) {\n    c.viaCallback();\n  });\n}\n"};
    for (int i = 0; i < pad && n < EI_FX_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int inner = store ? ei_calls_to_any_qn(store, lp.project, "inner", "viaInner", "Cl.viaInner")
                      : -2;
    int outer = store ? ei_calls_to_any_qn(store, lp.project, "makeInner", "viaInner",
                                           "Cl.viaInner")
                      : -2;
    int named = store ? ei_calls_to_any_qn(store, lp.project, "named2", "viaNamed", "Cl.viaNamed")
                      : -2;
    int obj_named = store ? ei_calls_to_any_qn(store, lp.project, "namedInObj", "viaObjNamed",
                                               "Cl.viaObjNamed")
                          : -2;
    int obj_anon = store ? ei_inbound_edges_on(store, lp.project, "viaObjAnon", "Method", "CALLS")
                         : -2;
    int anon_const =
        store ? ei_inbound_edges_on(store, lp.project, "viaAnonConst", "Method", "CALLS") : -2;
    int callback = store ? ei_calls_to_any_qn(store, lp.project, "visit", "viaCallback",
                                              "Cl.viaCallback")
                         : -2;
    int ok = inner == 1 && outer <= 0 && named == 1 && obj_named == 1 && obj_anon >= 1 &&
             anon_const >= 1 && callback == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts fn expr own name pad=%d] inner->viaInner=%d (want 1) "
                "makeInner->viaInner=%d (want 0 or -1) named2->viaNamed=%d namedInObj->"
                "viaObjNamed=%d (want 1 each) viaObjAnon in=%d viaAnonConst in=%d (want >=1) "
                "visit->viaCallback=%d (want 1)\n",
                pad, inner, outer, named, obj_named, obj_anon, anon_const, callback);
        if (store) {
            ei_dump_calls_from(store, lp.project, "inner");
            ei_dump_calls_from(store, lp.project, "makeInner");
            ei_dump_calls_from(store, lp.project, "walk");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-01 (index version 36): the helper names nothing (ts_fn_expr_caller_qn) -> red both legs, inner/named2/namedInObj/visit=0, the anonymous two kept 1
// mutation-checked 2026-11-01 (index version 36): file-level branches skipped (declarator / key naming) -> red both legs, named2/namedInObj=0 and viaObjAnon/viaAnonConst in=0, inner and visit kept 1
TEST(ei_ts_fn_expr_calls_under_own_name) {
    int sequential_ok = ei_ts_fn_expr_own_name_case(0);
    int parallel_ok = ei_ts_fn_expr_own_name_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A static method called on an imported class (`import { Lk } from "./lk"`,
 * `Lk.load()`, async and sync) is the class's method, so its return type types the
 * result: `const a = await Lk.load(1); a.get()` reaches `Lk.get`. A same-named
 * module function (`lk.ts` also exporting `load`) is not what `Lk.load()` calls. */
static int ei_ts_imported_static_case(int pad) {
    enum { EI_ST_BASE = 4, EI_ST_MAX = EI_ST_BASE + 64 };
    static char names[EI_ST_MAX][32];
    EILangFile f[EI_ST_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"};
    f[n++] = (EILangFile){"src/lk.ts",
                          "export class Lk {\n"
                          "  static async load(n: number): Promise<Lk> {\n    return new Lk();\n  }\n"
                          "  static make(n: number): Lk {\n    return new Lk();\n  }\n"
                          "  get(id: string): number {\n    return 1;\n  }\n"
                          "  size(): number {\n    return 2;\n  }\n"
                          "}\n\n"
                          "export function load(n: number): number {\n  return n;\n}\n"};
    f[n++] = (EILangFile){
        "src/use.ts",
        "import { Lk } from \"./lk\";\n\n"
        "export async function viaAsync(): Promise<number> {\n"
        "  const a = await Lk.load(1);\n  return a.get(\"1\");\n}\n\n"
        "export function viaSync(): number {\n  const b = Lk.make(1);\n  return b.size();\n}\n"};
    for (int i = 0; i < pad && n < EI_ST_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int load = store ? ei_calls_to_any_qn(store, lp.project, "viaAsync", "load", "Lk.load") : -2;
    int wrong_load =
        store ? ei_calls_to_any_qn(store, lp.project, "viaAsync", "load", "lk.load") : -2;
    int get = store ? ei_calls_to_any_qn(store, lp.project, "viaAsync", "get", "Lk.get") : -2;
    int make = store ? ei_calls_to_any_qn(store, lp.project, "viaSync", "make", "Lk.make") : -2;
    int size = store ? ei_calls_to_any_qn(store, lp.project, "viaSync", "size", "Lk.size") : -2;
    int ok = load == 1 && wrong_load <= 0 && get == 1 && make == 1 && size == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts imported static pad=%d] viaAsync->Lk.load=%d (want 1) viaAsync->lk.load=%d "
                "(want 0 or -1) viaAsync->Lk.get=%d viaSync->Lk.make=%d viaSync->Lk.size=%d "
                "(want 1 each)\n",
                pad, load, wrong_load, get, make, size);
        if (store) {
            ei_dump_calls_from(store, lp.project, "viaAsync");
            ei_dump_calls_from(store, lp.project, "viaSync");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-01 (index version 37): an imported class's method refused again (ts_lookup_namespace_call) -> red both legs, viaAsync->Lk.load=0 and lk.load=1 (the wrong module function), Lk.get=0, Lk.size=0
TEST(ei_ts_imported_class_static_types_result) {
    int sequential_ok = ei_ts_imported_static_case(0);
    int parallel_ok = ei_ts_imported_static_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* An inline object type inside an intersection or a union is a type: a call through
 * its member reaches the member's type, an imported class. `Base & { audit:
 * Pick<AuditService, "info" | "error"> }` (the NestJS deps shape), `{ audit:
 * AuditService } | null`, and a union INSIDE the braces (`Base & { audit: AuditService
 * | null }`), which must not split the outer intersection. Not covered: a type alias
 * of an intersection (`type A = Base & {...}`); an alias is registered as one QN
 * (alias_of), not as a type, so its members are not read. */
static int ei_ts_inline_object_member_case(int pad) {
    enum { EI_IO_BASE = 4, EI_IO_MAX = EI_IO_BASE + 64 };
    static char names[EI_IO_MAX][32];
    EILangFile f[EI_IO_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"};
    f[n++] = (EILangFile){"src/audit.ts",
                          "export class AuditService {\n"
                          "  info(m: string): void {\n    void m;\n  }\n"
                          "  error(m: string): void {\n    void m;\n  }\n"
                          "  warn(m: string): void {\n    void m;\n  }\n"
                          "  debug(m: string): void {\n    void m;\n  }\n"
                          "}\n"};
    f[n++] = (EILangFile){
        "src/use.ts",
        "import { AuditService } from \"./audit\";\n\n"
        "interface Base {\n  x: number;\n}\n\n"
        "export function viaInter(deps: Base & { audit: Pick<AuditService, \"info\" | \"error\"> }) "
        "{\n  deps.audit.error(\"a\");\n}\n\n"
        "export function viaUnion(d: { audit: AuditService } | null) {\n  d?.audit.info(\"b\");\n}\n\n"
        "export function viaNested(d: Base & { audit: AuditService | null }) {\n"
        "  d.audit?.debug(\"d\");\n}\n"};
    for (int i = 0; i < pad && n < EI_IO_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int inter = store ? ei_calls_to_any_qn(store, lp.project, "viaInter", "error",
                                           "AuditService.error")
                      : -2;
    int uni = store ? ei_calls_to_any_qn(store, lp.project, "viaUnion", "info", "AuditService.info")
                    : -2;
    int nested = store ? ei_calls_to_any_qn(store, lp.project, "viaNested", "debug",
                                            "AuditService.debug")
                       : -2;
    int ok = inter == 1 && uni == 1 && nested == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts inline object member pad=%d] viaInter->error=%d viaUnion->info=%d "
                "viaNested->debug=%d (want 1 each)\n",
                pad, inter, uni, nested);
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-01 (index version 38): an object type text parsed as unknown again (parse_ts_type_text) -> red both legs, viaInter/viaUnion/viaNested 0
// mutation-checked 2026-11-01 (index version 38): the union/intersection split blind to braces again -> red, 4 edge_imports failures where the unmutated run had 3 (since cured by the member-object fallback); this case is the 4th, inferred from the count, its line not read
TEST(ei_ts_inline_object_member_in_intersection_or_union) {
    int sequential_ok = ei_ts_inline_object_member_case(0);
    int parallel_ok = ei_ts_inline_object_member_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A class or interface declared in one file keeps its fields' types in another: a
 * subclass's `this.security.recordIpFailure()` where `protected security: Sec` is a
 * parameter property of a base class in another file (a NestJS guard hierarchy), a
 * plain annotated field (`protected sec2!: Sec`), an interface used by another file
 * (`d.sec.x()`, `d.local.ping()` with Local declared beside the interface, and
 * `d.maybe?.x()` through `Sec | null`), and the return type of an inherited method
 * whose file IMPORTS that type (`this.helper().isBlocked()`, `helper(): Sec`). Decoy:
 * the same method names on a class in another file, never linked. */
static int ei_ts_cross_file_member_types_case(int pad) {
    enum { EI_CF_BASE = 8, EI_CF_MAX = EI_CF_BASE + 64 };
    static char names[EI_CF_MAX][32];
    EILangFile f[EI_CF_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"};
    f[n++] = (EILangFile){"src/sec.ts",
                          "export class Sec {\n"
                          "  recordIpFailure(ip: string): void {\n    void ip;\n  }\n"
                          "  isBlocked(ip: string): boolean {\n    return ip === \"\";\n  }\n}\n"};
    f[n++] = (EILangFile){"src/other.ts",
                          "export class Other {\n"
                          "  recordIpFailure(ip: string): void {\n    void ip;\n  }\n"
                          "  isBlocked(ip: string): boolean {\n    return ip === \"x\";\n  }\n"
                          "  ping(): void {}\n}\n"};
    f[n++] = (EILangFile){"src/base.ts",
                          "import { Sec } from \"./sec\";\n\n"
                          "export abstract class BaseGuard {\n  protected sec2!: Sec;\n"
                          "  constructor(protected security: Sec) {}\n"
                          "  helper(): Sec {\n    return this.security;\n  }\n}\n"};
    f[n++] = (EILangFile){"src/derived.ts",
                          "import { BaseGuard } from \"./base\";\nimport { Sec } from \"./sec\";\n\n"
                          "export class Derived extends BaseGuard {\n"
                          "  constructor(security: Sec) {\n    super(security);\n  }\n"
                          "  check(ip: string): void {\n    this.security.recordIpFailure(ip);\n  }\n"
                          "  check2(ip: string): void {\n    this.sec2.recordIpFailure(ip);\n  }\n"
                          "  check3(ip: string): boolean {\n    return this.helper().isBlocked(ip);\n  }\n}\n"};
    f[n++] = (EILangFile){"src/deps.ts",
                          "import { Sec } from \"./sec\";\n\n"
                          "export class Local {\n  ping(): void {}\n}\n\n"
                          "export interface Deps {\n  sec: Sec;\n  local: Local;\n"
                          "  maybe?: Sec | null;\n}\n"};
    f[n++] = (EILangFile){"src/usedeps.ts",
                          "import type { Deps } from \"./deps\";\n\n"
                          "export function viaIface(d: Deps): void {\n"
                          "  d.sec.recordIpFailure(\"a\");\n  d.local.ping();\n"
                          "  d.maybe?.isBlocked(\"b\");\n}\n"};
    for (int i = 0; i < pad && n < EI_CF_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
#define EI_CF(from, name, qn) (store ? ei_calls_to_any_qn(store, lp.project, from, name, qn) : -2)
    int param_prop = EI_CF("check", "recordIpFailure", "sec.Sec.recordIpFailure");
    int field = EI_CF("check2", "recordIpFailure", "sec.Sec.recordIpFailure");
    int ret = EI_CF("check3", "isBlocked", "sec.Sec.isBlocked");
    int iface = EI_CF("viaIface", "recordIpFailure", "sec.Sec.recordIpFailure");
    int beside = EI_CF("viaIface", "ping", "deps.Local.ping");
    int nullable = EI_CF("viaIface", "isBlocked", "sec.Sec.isBlocked");
    int wrong = 0;
    const char *const from[] = {"check", "check2", "check3", "viaIface"};
    const char *const meth[] = {"recordIpFailure", "isBlocked", "ping"};
    for (int a = 0; a < 4; a++) {
        for (int b = 0; b < 3; b++) {
            char qn[64];
            snprintf(qn, sizeof(qn), "other.Other.%s", meth[b]);
            int w = EI_CF(from[a], meth[b], qn);
            wrong += w > 0 ? w : 0;
        }
    }
#undef EI_CF
    int ok = param_prop == 1 && field == 1 && ret == 1 && iface == 1 && beside == 1 &&
             nullable == 1 && wrong == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts cross-file member types pad=%d] check(param property)=%d check2(field)=%d "
                "check3(inherited return)=%d viaIface sec=%d local=%d maybe=%d (want 1 each); "
                "links to Other=%d (want 0)\n",
                pad, param_prop, field, ret, iface, beside, nullable, wrong);
        if (store) {
            ei_dump_calls_from(store, lp.project, "check");
            ei_dump_calls_from(store, lp.project, "viaIface");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-01 (index version 39): TS field_defs not folded (pxc_fold_ts_field_types) -> red both legs, check/check2/viaIface sec/local/maybe 0, check3 kept
// mutation-checked 2026-11-01 (index version 39): a return type crosses as written (pxc_ts_qualify_imported_names) -> red both legs, check3 (inherited return) 0, the field legs kept
TEST(ei_ts_cross_file_member_types) {
    int sequential_ok = ei_ts_cross_file_member_types_case(0);
    int parallel_ok = ei_ts_cross_file_member_types_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A field typed by a union holding one inline object type (`expectedTotal: {
 * toString(): string } | null`, a SaaS app's Prisma-Decimal slice; `mixed?: number | {
 * toNumber(): number } | null`) has that object's methods as nodes, and a call through
 * the field lands on them, in the file and from another file. Two object types in one
 * union mint nothing (which one a call means is not known). Decoy: the same method
 * names on a class elsewhere. */
static int ei_ts_union_field_object_member_case(int pad) {
    enum { EI_UF_BASE = 5, EI_UF_MAX = EI_UF_BASE + 64 };
    static char names[EI_UF_MAX][32];
    EILangFile f[EI_UF_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"};
    f[n++] = (EILangFile){"src/row.ts",
                          "export type PlaceRow = {\n  id: number;\n"
                          "  expectedTotal: { toString(): string } | null;\n"
                          "  mixed?: number | { toNumber(): number } | null;\n"
                          "  two: { a(): void } | { b(): void };\n};\n\n"
                          "export function assess(place: PlaceRow): string | null {\n"
                          "  return place.expectedTotal?.toString() ?? null;\n}\n\n"
                          "export interface Src {\n"
                          "  latitude?: number | { toNumber(): number } | null;\n}\n\n"
                          "const num = (v: Src[\"latitude\"]): number | null =>\n"
                          "  v == null ? null : typeof v === \"number\" ? v : v.toNumber();\n\n"
                          "export function lat(s: Src): number | null {\n"
                          "  return num(s.latitude);\n}\n\n"
                          "export interface PlaceRowI {\n"
                          "  expectedTotal: { toString(): string } | null;\n"
                          "  mixed?: number | { toNumber(): number } | null;\n}\n"};
    /* The other file goes through an INTERFACE: a type alias's fields do not cross files
     * at all (not even a plain inline object, `p.plain.ping()`), a separate gap. */
    f[n++] = (EILangFile){"src/use.ts",
                          "import type { PlaceRowI } from \"./row\";\n\n"
                          "export function total(p: PlaceRowI): string | undefined {\n"
                          "  return p.expectedTotal?.toString();\n}\n\n"
                          "export function mixedNum(p: PlaceRowI): number | undefined {\n"
                          "  const m = p.mixed;\n"
                          "  return m != null && typeof m !== \"number\" ? m.toNumber() : undefined;\n}\n"};
    f[n++] = (EILangFile){"src/other.ts",
                          "export class Other {\n  toString(): string {\n    return \"\";\n  }\n"
                          "  toNumber(): number {\n    return 1;\n  }\n}\n"};
    for (int i = 0; i < pad && n < EI_UF_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    const char *ts_qn = "row.PlaceRow.expectedTotal.toString";
    int minted = store ? ei_nodes_with_label(store, lp.project, "toString", ts_qn, "Method") : -2;
    int minted_mixed = store ? ei_nodes_with_label(store, lp.project, "toNumber",
                                                   "row.PlaceRow.mixed.toNumber", "Method")
                             : -2;
    int minted_two = store ? ei_nodes_with_label(store, lp.project, "a", "row.PlaceRow.two.a",
                                                 "Method")
                           : -2;
    int same = store ? ei_calls_to_any_qn(store, lp.project, "assess", "toString", ts_qn) : -2;
    int cross = store ? ei_calls_to_any_qn(store, lp.project, "total", "toString",
                                           "row.PlaceRowI.expectedTotal.toString")
                      : -2;
    int mixed = store ? ei_calls_to_any_qn(store, lp.project, "mixedNum", "toNumber",
                                           "row.PlaceRowI.mixed.toNumber")
                      : -2;
    int indexed = store ? ei_calls_to_any_qn(store, lp.project, "num", "toNumber",
                                             "row.Src.latitude.toNumber")
                        : -2;
    int wrong_same = store ? ei_calls_to_any_qn(store, lp.project, "assess", "toString",
                                                "other.Other.toString")
                           : -2;
    int wrong_cross = store ? ei_calls_to_any_qn(store, lp.project, "total", "toString",
                                                 "other.Other.toString")
                            : -2;
    int ok = minted == 1 && minted_mixed == 1 && minted_two == 0 && same == 1 && cross == 1 &&
             mixed == 1 && indexed == 1 && wrong_same <= 0 && wrong_cross <= 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts union field object member pad=%d] Method expectedTotal.toString=%d "
                "mixed.toNumber=%d (want 1 1) two.a=%d (want 0); assess->toString=%d "
                "total->toString=%d mixedNum->toNumber=%d num(indexed access)->toNumber=%d "
                "(want 1 each); ->Other.toString assess=%d total=%d (want 0)\n",
                pad, minted, minted_mixed, minted_two, same, cross, mixed, indexed, wrong_same,
                wrong_cross);
        if (store) {
            ei_dump_calls_from(store, lp.project, "assess");
            ei_dump_calls_from(store, lp.project, "total");
            ei_dump_calls_from(store, lp.project, "mixedNum");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-01: a union field's one object type not minted -> both legs red, Method nodes 0 and every link with them
// mutation-checked 2026-11-01: the resolver does not swap a union's object member for the minted one -> both legs red, assess->toString 0 and num->toNumber 0; the cross-file interface legs kept (they reach the minted member through the folded field type)
// mutation-checked 2026-11-01: indexed access `T["k"]` not read -> both legs red, num(indexed access)->toNumber 0; all else kept
TEST(ei_ts_union_field_object_member_links) {
    int sequential_ok = ei_ts_union_field_object_member_case(0);
    int parallel_ok = ei_ts_union_field_object_member_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A SaaS app's court data module renames on the way out with no `from`
 * (`export { deleteCourt as delete }`, `delete` being a reserved word), and callers
 * reach it through the data barrel's namespace (`dal.court.delete()`). The walk found
 * no `court.delete`, saw the name exported explicitly and stopped, so the call had no
 * link. It now follows the rename to the declaration: through the barrel namespace,
 * through a direct namespace import, and through a named import of the exported name.
 * Decoys: the same names (`deleteCourt`, `remove`) declared in another module. `pad`
 * > 50 runs the parallel pipeline too. */
static int ei_ts_local_rename_export_case(int pad) {
    enum { EI_LR_BASE = 9, EI_LR_MAX = EI_LR_BASE + 64 };
    static char names[EI_LR_MAX][32];
    EILangFile f[EI_LR_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\","
                                           "\"paths\":{\"@/*\":[\"src/*\"]}}}\n"};
    f[n++] = (EILangFile){"src/lib/data/court.ts",
                          "export async function deleteCourt(id: string): Promise<string> {\n"
                          "  return id;\n}\n\n"
                          "async function removeCourt(id: string): Promise<string> {\n"
                          "  return id + \"r\";\n}\n\n"
                          "export { deleteCourt as delete, removeCourt as remove };\n"};
    f[n++] = (EILangFile){"src/legacy/court.ts",
                          "export async function deleteCourt(id: string): Promise<string> {\n"
                          "  return \"l\" + id;\n}\n\n"
                          "export async function remove(id: string): Promise<string> {\n"
                          "  return \"l\" + id;\n}\n"};
    f[n++] = (EILangFile){"src/lib/data/index.ts", "export * as court from \"./court\";\n"};
    f[n++] = (EILangFile){"src/app/handlers.ts",
                          "import * as dal from \"@/lib/data\";\n\n"
                          "export async function del(id: string) {\n"
                          "  await dal.court.delete(id);\n}\n\n"
                          "export async function rem(id: string) {\n"
                          "  await dal.court.remove(id);\n}\n"};
    f[n++] = (EILangFile){"src/app/direct.ts", "import * as court from \"@/lib/data/court\";\n\n"
                                               "export function viaNs(id: string) {\n"
                                               "  return court.remove(id);\n}\n"};
    f[n++] = (EILangFile){"src/app/named.ts", "import { remove } from \"@/lib/data/court\";\n\n"
                                              "export function viaNamed(id: string) {\n"
                                              "  return remove(id);\n}\n"};
    for (int i = 0; i < pad && n < EI_LR_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    const char *dc = "lib.data.court.deleteCourt";
    const char *rc = "lib.data.court.removeCourt";
    int del = store ? ei_calls_to_any_qn(store, lp.project, "del", "deleteCourt", dc) : -2;
    int del_wrong = store ? ei_calls_to_any_qn(store, lp.project, "del", "deleteCourt",
                                               "legacy.court.deleteCourt")
                          : -2;
    int rem = store ? ei_calls_to_any_qn(store, lp.project, "rem", "removeCourt", rc) : -2;
    int rem_wrong = store ? ei_calls_to_any_qn(store, lp.project, "rem", "remove",
                                               "legacy.court.remove")
                          : -2;
    int ns = store ? ei_calls_to_any_qn(store, lp.project, "viaNs", "removeCourt", rc) : -2;
    int ns_wrong = store ? ei_calls_to_any_qn(store, lp.project, "viaNs", "remove",
                                              "legacy.court.remove")
                         : -2;
    int named = store ? ei_calls_to_any_qn(store, lp.project, "viaNamed", "removeCourt", rc) : -2;
    int named_wrong = store ? ei_calls_to_any_qn(store, lp.project, "viaNamed", "remove",
                                                 "legacy.court.remove")
                            : -2;
    int ok = del == 1 && rem == 1 && ns == 1 && named == 1 && del_wrong <= 0 && rem_wrong <= 0 &&
             ns_wrong <= 0 && named_wrong <= 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts local rename export pad=%d] del->deleteCourt=%d rem->removeCourt=%d "
                "viaNs->removeCourt=%d viaNamed->removeCourt=%d (want 1 each); legacy decoys "
                "del=%d rem=%d viaNs=%d viaNamed=%d (want 0 each)\n",
                pad, del, rem, ns, named, del_wrong, rem_wrong, ns_wrong, named_wrong);
        if (store) {
            ei_dump_calls_from(store, lp.project, "del");
            ei_dump_calls_from(store, lp.project, "viaNs");
            ei_dump_calls_from(store, lp.project, "viaNamed");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-01: the re-export walk ignores "ts_export_locals" -> both legs red, all four links 0; no decoy link
// mutation-checked 2026-11-01: the extractor records no local name for `export { x as X }` -> both legs red, all four links 0; no decoy link
TEST(ei_ts_local_rename_export_links) {
    int sequential_ok = ei_ts_local_rename_export_case(0);
    int parallel_ok = ei_ts_local_rename_export_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* An API server's optional collaborator with a fallback (`const disputes =
 * this.matchDisputes ?? new MatchDisputeService(...); disputes.dispute()`): a `??` or
 * `||` expression was typed as a number (the arithmetic default), so the call had no
 * link. It now has the type of either side, as a ternary does: through a const, inside
 * parentheses, and with `||`. Decoy: another class with the same method name. `pad`
 * > 50 runs the parallel pipeline too. */
static int ei_ts_nullish_fallback_case(int pad) {
    enum { EI_NC_BASE = 5, EI_NC_MAX = EI_NC_BASE + 64 };
    static char names[EI_NC_MAX][32];
    EILangFile f[EI_NC_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/svc.ts",
                          "export class Svc {\n  dispute(id: string): string {\n    return id;\n  }\n}\n"};
    f[n++] = (EILangFile){"src/other.ts", "export class Other {\n  dispute(id: string): string {\n"
                                          "    return \"o\" + id;\n  }\n}\n"};
    f[n++] = (EILangFile){"src/host.ts",
                          "import { Svc } from \"./svc\";\n\n"
                          "export class Host {\n"
                          "  constructor(private readonly opt?: Svc) {}\n\n"
                          "  viaConst(id: string) {\n"
                          "    const d = this.opt ?? new Svc();\n"
                          "    return d.dispute(id);\n  }\n\n"
                          "  viaParen(id: string) {\n"
                          "    return (this.opt ?? new Svc()).dispute(id);\n  }\n\n"
                          "  viaOr(id: string) {\n"
                          "    const d = this.opt || new Svc();\n"
                          "    return d.dispute(id);\n  }\n}\n"};
    for (int i = 0; i < pad && n < EI_NC_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    const char *sd = "svc.Svc.dispute";
    const char *od = "other.Other.dispute";
    int vc = store ? ei_calls_to_any_qn(store, lp.project, "viaConst", "dispute", sd) : -2;
    int vp = store ? ei_calls_to_any_qn(store, lp.project, "viaParen", "dispute", sd) : -2;
    int vo = store ? ei_calls_to_any_qn(store, lp.project, "viaOr", "dispute", sd) : -2;
    int wc = store ? ei_calls_to_any_qn(store, lp.project, "viaConst", "dispute", od) : -2;
    int wp = store ? ei_calls_to_any_qn(store, lp.project, "viaParen", "dispute", od) : -2;
    int wo = store ? ei_calls_to_any_qn(store, lp.project, "viaOr", "dispute", od) : -2;
    int ok = vc == 1 && vp == 1 && vo == 1 && wc <= 0 && wp <= 0 && wo <= 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts nullish fallback pad=%d] ->Svc.dispute const=%d paren=%d or=%d (want 1 "
                "each); ->Other.dispute const=%d paren=%d or=%d (want 0 each)\n",
                pad, vc, vp, vo, wc, wp, wo);
        if (store) {
            ei_dump_calls_from(store, lp.project, "viaConst");
            ei_dump_calls_from(store, lp.project, "viaOr");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-01: `a ?? b` / `a || b` typed as a number again -> both legs red, all three Svc.dispute links 0; no decoy link
TEST(ei_ts_nullish_fallback_types_result) {
    int sequential_ok = ei_ts_nullish_fallback_case(0);
    int parallel_ok = ei_ts_nullish_fallback_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A NestJS module's provider factory lives in the class decorator's arguments
 * (`@Module({ providers: [{ useFactory: (impact: ImpactCountService): Port => ({
 * forMatchChange: (c) => impact.forMatchChange(c) }) }] }) export class MatchesModule
 * {}`). The resolver never walked a decorator, so the typed call inside had no link.
 * Now it does, on an exported class (the decorators sit on the export statement): a
 * typed factory returning a literal, and a factory that calls directly. Decoy: another
 * class with the same method name. Not covered: a NON-exported decorated class, whose
 * factory arrows the extractor does not mint, so their calls name no node (a separate
 * extractor gap). `pad` > 50 runs the parallel pipeline too. */
static int ei_ts_decorator_arguments_case(int pad) {
    enum { EI_DC_BASE = 6, EI_DC_MAX = EI_DC_BASE + 64 };
    static char names[EI_DC_MAX][32];
    EILangFile f[EI_DC_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/impact.ts",
                          "export class ImpactCountService {\n"
                          "  forMatchChange(c: string): number {\n    return c.length;\n  }\n}\n\n"
                          "export class Other {\n"
                          "  forMatchChange(c: string): number {\n    return 0;\n  }\n}\n"};
    f[n++] = (EILangFile){"src/port.ts",
                          "export interface ImpactPort {\n  forMatchChange(c: string): number;\n}\n"};
    f[n++] = (EILangFile){"src/a.module.ts",
                          "import { ImpactCountService } from \"./impact\";\n"
                          "import type { ImpactPort } from \"./port\";\n\n"
                          "function Module(meta: unknown): ClassDecorator {\n"
                          "  return () => undefined;\n}\n\n"
                          "@Module({\n  providers: [\n    {\n      provide: \"X\",\n"
                          "      inject: [ImpactCountService],\n"
                          "      useFactory: (impact: ImpactCountService): ImpactPort => ({\n"
                          "        forMatchChange: (change) => impact.forMatchChange(change),\n"
                          "      }),\n    },\n  ],\n})\n"
                          "export class AModule {}\n"};
    f[n++] = (EILangFile){"src/b.module.ts",
                          "import { ImpactCountService } from \"./impact\";\n\n"
                          "function Module(meta: unknown): ClassDecorator {\n"
                          "  return () => undefined;\n}\n\n"
                          "@Module({\n  providers: [\n    {\n      provide: \"Z\",\n"
                          "      useFactory: (impact: ImpactCountService) => impact.forMatchChange(\"z\"),\n"
                          "    },\n  ],\n})\n"
                          "export class BModule {}\n"};
    for (int i = 0; i < pad && n < EI_DC_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    const char *im = "impact.ImpactCountService.forMatchChange";
    const char *om = "impact.Other.forMatchChange";
    int typed = store ? ei_calls_to_any_qn(store, lp.project, "forMatchChange", "forMatchChange", im)
                      : -2;
    int direct = store ? ei_calls_to_any_qn(store, lp.project, "useFactory", "forMatchChange", im)
                       : -2;
    int typed_wrong =
        store ? ei_calls_to_any_qn(store, lp.project, "forMatchChange", "forMatchChange", om) : -2;
    int direct_wrong =
        store ? ei_calls_to_any_qn(store, lp.project, "useFactory", "forMatchChange", om) : -2;
    int ok = typed == 1 && direct == 1 && typed_wrong <= 0 && direct_wrong <= 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts decorator arguments pad=%d] ->ImpactCountService.forMatchChange typed "
                "factory=%d direct factory=%d (want 1 each); ->Other typed=%d direct=%d (want 0 "
                "each)\n",
                pad, typed, direct, typed_wrong, direct_wrong);
        if (store) {
            ei_dump_calls_from(store, lp.project, "forMatchChange");
            ei_dump_calls_from(store, lp.project, "useFactory");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-01: the resolver skips every class decorator again -> both legs red, typed and direct factory links 0; no decoy link
TEST(ei_ts_decorator_arguments_resolve_calls) {
    int sequential_ok = ei_ts_decorator_arguments_case(0);
    int parallel_ok = ei_ts_decorator_arguments_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A top-level object literal whose keys name module functions (`export const tx = {
 * findMany: findManyTx, countTx }`, a SaaS app's `giftCardTransaction` data object):
 * `tx.findMany()` is findManyTx, never the module's own same-named `findMany`. Before,
 * the same file linked the decoy by name (same_module), a named import through the
 * TS resolver's module fallback, and `dal.tx.findMany()` through a namespace barrel
 * not at all. Every route: the same file, a named import, a renamed import through
 * the barrel, the namespace path, and a shorthand key. An inline arrow value is still
 * its held function (`court.tx.inline`). `pad` > 50 runs the parallel pipeline too. */
static int ei_ts_object_literal_refs_case(int pad) {
    enum { EI_OB_BASE = 5, EI_OB_MAX = EI_OB_BASE + 64 };
    static char names[EI_OB_MAX][32];
    EILangFile f[EI_OB_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){
        "src/data/court.ts",
        "export async function findMany(a: number): Promise<number> {\n  return a;\n}\n"
        "async function findManyTx(a: number): Promise<number> {\n  return a + 1;\n}\n"
        "async function countTx(a: number): Promise<number> {\n  return a + 2;\n}\n"
        "export const tx = {\n  findMany: findManyTx,\n  countTx,\n"
        "  inline: async (a: number) => a,\n};\n"
        "export async function sameFile(): Promise<number> {\n  return tx.findMany(1);\n}\n"};
    f[n++] = (EILangFile){"src/data/index.ts",
                          "export * as court from \"./court\";\nexport { tx } from \"./court\";\n"};
    f[n++] = (EILangFile){
        "src/use.ts",
        "import * as dal from \"./data\";\n"
        "import { tx } from \"./data/court\";\n"
        "import { tx as viaBarrel } from \"./data\";\n\n"
        "export async function nsPath(): Promise<number> {\n  return dal.tx.findMany(1);\n}\n"
        "export async function named(): Promise<number> {\n  return tx.findMany(2);\n}\n"
        "export async function renamedBarrel(): Promise<number> {\n"
        "  return viaBarrel.findMany(3);\n}\n"
        "export async function shorthand(): Promise<number> {\n  return dal.tx.countTx(4);\n}\n"
        "export async function inlineValue(): Promise<number> {\n  return tx.inline(5);\n}\n"};
    for (int i = 0; i < pad && n < EI_OB_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    const char *fm = "court.findManyTx";
    const char *decoy = "court.findMany";
    static const char *const callers[] = {"sameFile", "nsPath", "named", "renamedBarrel"};
    int right[4];
    int wrong[4];
    int ok = store != NULL;
    for (int i = 0; i < 4; i++) {
        right[i] = store ? ei_calls_to_any_qn(store, lp.project, callers[i], "findManyTx", fm) : -2;
        wrong[i] = store ? ei_calls_to_any_qn(store, lp.project, callers[i], "findMany", decoy) : -2;
        ok = ok && right[i] == 1 && wrong[i] <= 0;
    }
    int shorthand =
        store ? ei_calls_to_any_qn(store, lp.project, "shorthand", "countTx", "court.countTx") : -2;
    int inline_value =
        store ? ei_calls_to_any_qn(store, lp.project, "inlineValue", "inline", "court.tx.inline")
              : -2;
    ok = ok && shorthand == 1 && inline_value == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts object refs pad=%d] ->findManyTx sameFile=%d nsPath=%d named=%d "
                "renamedBarrel=%d (want 1 each); ->decoy findMany %d %d %d %d (want 0 each); "
                "shorthand->countTx=%d inline->tx.inline=%d (want 1 each)\n",
                pad, right[0], right[1], right[2], right[3], wrong[0], wrong[1], wrong[2],
                wrong[3], shorthand, inline_value);
        if (store) {
            for (int i = 0; i < 4; i++) {
                ei_dump_calls_from(store, lp.project, callers[i]);
            }
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-02: no triples recorded -> every route 0 (three on the decoy); each
// route switched off alone (same file, named import, namespace path) -> that route red; the LSP's
// same-named answer kept -> the named import back on the decoy
TEST(ei_ts_object_literal_refs_link_functions) {
    int sequential_ok = ei_ts_object_literal_refs_case(0);
    int parallel_ok = ei_ts_object_literal_refs_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A read-only array and a generic interface from another file (a SaaS app's `EVENT_TABS:
 * readonly EventTab[]`, `ORGANIZER_SETUP_STEPS: ReadonlyArray<...>`, and
 * `requirement: Requirement<TDraft>` imported from `./types`). Before, `readonly T[]` and
 * `ReadonlyArray<T>` lost their element type, so `RO.filter((t) => t.ping(n))` had no
 * link; and `Req<T>` written in another file was qualified as this file's own `Req`, so
 * `r.isMet(d)` had none either. Every shape, including both at once (`readonly Req<T>[]`).
 * Decoy: an interface in the types file with the same member names. `pad` > 50 runs the
 * parallel pipeline too. */
static int ei_ts_readonly_and_imported_generic_case(int pad) {
    enum { EI_RO_BASE = 4, EI_RO_MAX = EI_RO_BASE + 64 };
    static char names[EI_RO_MAX][32];
    EILangFile f[EI_RO_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/types.ts",
                          "export interface Req<T> {\n  isMet: (d: T) => boolean;\n}\n\n"
                          "export interface Other {\n  isMet: (d: number) => boolean;\n"
                          "  ping: (n: number) => boolean;\n}\n"};
    f[n++] = (EILangFile){"src/rules.ts",
                          "import type { Req } from \"./types\";\n\n"
                          "export interface Tab {\n  ping: (n: number) => boolean;\n}\n\n"
                          "const RO: readonly Tab[] = [];\n"
                          "const ROA: ReadonlyArray<Tab> = [];\n\n"
                          "export function roFilter(n: number): Tab[] {\n"
                          "  return RO.filter((t) => t.ping(n));\n}\n\n"
                          "export function roaMap(n: number): boolean[] {\n"
                          "  return ROA.map((t) => t.ping(n));\n}\n\n"
                          "export function genReq<T>(r: Req<T>, d: T): boolean {\n"
                          "  return r.isMet(d);\n}\n\n"
                          "export function genArr<T>(rs: readonly Req<T>[], d: T): Req<T>[] {\n"
                          "  return rs.filter((r) => r.isMet(d));\n}\n"};
    for (int i = 0; i < pad && n < EI_RO_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    const char *tp = "rules.Tab.ping";
    const char *rm = "types.Req.isMet";
    int ro = store ? ei_calls_to_any_qn(store, lp.project, "roFilter", "ping", tp) : -2;
    int roa = store ? ei_calls_to_any_qn(store, lp.project, "roaMap", "ping", tp) : -2;
    int gen = store ? ei_calls_to_any_qn(store, lp.project, "genReq", "isMet", rm) : -2;
    int both = store ? ei_calls_to_any_qn(store, lp.project, "genArr", "isMet", rm) : -2;
    int w1 = store ? ei_calls_to_any_qn(store, lp.project, "roFilter", "ping", "types.Other.ping")
                   : -2;
    int w2 = store ? ei_calls_to_any_qn(store, lp.project, "roaMap", "ping", "types.Other.ping")
                   : -2;
    int w3 = store ? ei_calls_to_any_qn(store, lp.project, "genReq", "isMet", "types.Other.isMet")
                   : -2;
    int w4 = store ? ei_calls_to_any_qn(store, lp.project, "genArr", "isMet", "types.Other.isMet")
                   : -2;
    int ok = ro == 1 && roa == 1 && gen == 1 && both == 1 && w1 <= 0 && w2 <= 0 && w3 <= 0 &&
             w4 <= 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts readonly + imported generic pad=%d] readonly[]=%d ReadonlyArray=%d "
                "Req<T>=%d readonly Req<T>[]=%d (want 1 each); ->Other %d %d %d %d (want 0 "
                "each)\n",
                pad, ro, roa, gen, both, w1, w2, w3, w4);
        if (store) {
            ei_dump_calls_from(store, lp.project, "roFilter");
            ei_dump_calls_from(store, lp.project, "roaMap");
            ei_dump_calls_from(store, lp.project, "genReq");
            ei_dump_calls_from(store, lp.project, "genArr");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-02: RO (readonly kept) -> readonly[] and readonly Req<T>[] 0; RA (ReadonlyArray kept) -> ReadonlyArray 0; RG (template name not resolved through imports) -> Req<T> and readonly Req<T>[] 0; no decoy link
TEST(ei_ts_readonly_arrays_and_imported_generics_resolve) {
    int sequential_ok = ei_ts_readonly_and_imported_generic_case(0);
    int parallel_ok = ei_ts_readonly_and_imported_generic_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* The companion pattern: `export interface Money { format(): string }` beside
 * `export const Money = { format: formatMoney }`. `Money.format(m)` calls the VALUE's key,
 * formatMoney, never the interface's signature `money.Money.format` (a registered type's
 * member was returned as though it were a static method). Through a named import and in
 * the companion's own file. `pad` > 50 runs the parallel pipeline too. */
static int ei_ts_interface_companion_case(int pad) {
    enum { EI_CO_BASE = 4, EI_CO_MAX = EI_CO_BASE + 64 };
    static char names[EI_CO_MAX][32];
    EILangFile f[EI_CO_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/money.ts",
                          "export interface Money {\n  amount: number;\n  format(): string;\n}\n\n"
                          "function formatMoney(m: Money): string {\n  return String(m.amount);\n}\n\n"
                          "export const Money = { format: formatMoney };\n\n"
                          "export function local(m: Money): string {\n  return Money.format(m);\n}\n"};
    f[n++] = (EILangFile){"src/use.ts",
                          "import { Money } from \"./money\";\n\n"
                          "export function show(m: Money): string {\n  return Money.format(m);\n}\n"};
    for (int i = 0; i < pad && n < EI_CO_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    const char *fm = "money.formatMoney";
    const char *sig = "money.Money.format";
    int imp = store ? ei_calls_to_any_qn(store, lp.project, "show", "formatMoney", fm) : -2;
    int same = store ? ei_calls_to_any_qn(store, lp.project, "local", "formatMoney", fm) : -2;
    int imp_sig = store ? ei_calls_to_any_qn(store, lp.project, "show", "format", sig) : -2;
    int same_sig = store ? ei_calls_to_any_qn(store, lp.project, "local", "format", sig) : -2;
    int ok = imp == 1 && same == 1 && imp_sig <= 0 && same_sig <= 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts interface companion pad=%d] ->formatMoney import=%d same file=%d (want 1 "
                "each); ->Money.format signature import=%d same file=%d (want 0 each)\n",
                pad, imp, same, imp_sig, same_sig);
        if (store) {
            ei_dump_calls_from(store, lp.project, "show");
            ei_dump_calls_from(store, lp.project, "local");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-02: RI (a registered interface answers `Name.m()`) -> both routes link the interface signature, formatMoney 0
TEST(ei_ts_interface_companion_calls_the_value) {
    int sequential_ok = ei_ts_interface_companion_case(0);
    int parallel_ok = ei_ts_interface_companion_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* React refs (a SaaS app's `const pending = useRef<Pending | null>(null)` then
 * `pending.current?.resolve(null)`; a web app's `useRef(options)` then
 * `optionsRef.current.onSettled?.()`, and `React.useRef<Handle>(null)`). React's types are
 * a package the index does not read, so `.current` had no type and these calls no link.
 * Now `useRef<T>()` / `createRef<T>()` hold a T in `current`; without a type argument,
 * useRef's initial value. Decoy: an interface elsewhere with the same member names.
 * `pad` > 50 runs the
 * parallel pipeline too. */
static int ei_ts_react_ref_case(int pad) {
    enum { EI_RF_BASE = 4, EI_RF_MAX = EI_RF_BASE + 64 };
    static char names[EI_RF_MAX][32];
    EILangFile f[EI_RF_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/other.ts",
                          "export interface Other {\n  resolve: (v: number | null) => void;\n"
                          "  seekTo: (s: number) => void;\n  onSettled?: (o: string) => void;\n}\n"};
    f[n++] = (EILangFile){"src/hooks.tsx",
                          "import React, { useRef } from \"react\";\n\n"
                          "export interface Pending {\n  resolve: (v: number | null) => void;\n}\n"
                          "export interface Handle {\n  seekTo: (s: number) => void;\n}\n"
                          "export interface Opts {\n  onSettled?: (o: string) => void;\n}\n\n"
                          "export function typedRef(): void {\n"
                          "  const pending = useRef<Pending | null>(null);\n"
                          "  pending.current?.resolve(null);\n}\n\n"
                          "export function nsRef(): void {\n"
                          "  const video = React.useRef<Handle>(null);\n"
                          "  video.current?.seekTo(3);\n}\n\n"
                          "export function initRef(options: Opts): void {\n"
                          "  const optionsRef = useRef(options);\n"
                          "  optionsRef.current.onSettled?.(\"done\");\n}\n"};
    for (int i = 0; i < pad && n < EI_RF_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int typed = store ? ei_calls_to_any_qn(store, lp.project, "typedRef", "resolve",
                                           "hooks.Pending.resolve")
                      : -2;
    int ns = store ? ei_calls_to_any_qn(store, lp.project, "nsRef", "seekTo", "hooks.Handle.seekTo")
                   : -2;
    int init = store ? ei_calls_to_any_qn(store, lp.project, "initRef", "onSettled",
                                          "hooks.Opts.onSettled")
                     : -2;
    int w1 = store ? ei_calls_to_any_qn(store, lp.project, "typedRef", "resolve",
                                        "other.Other.resolve")
                   : -2;
    int w2 = store ? ei_calls_to_any_qn(store, lp.project, "nsRef", "seekTo", "other.Other.seekTo")
                   : -2;
    int w3 = store ? ei_calls_to_any_qn(store, lp.project, "initRef", "onSettled",
                                        "other.Other.onSettled")
                   : -2;
    int ok = typed == 1 && ns == 1 && init == 1 && w1 <= 0 && w2 <= 0 && w3 <= 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts react refs pad=%d] useRef<T>=%d React.useRef<T>=%d useRef(init)=%d "
                "(want 1 each); ->Other %d %d %d (want 0 each)\n",
                pad, typed, ns, init, w1, w2, w3);
        if (store) {
            ei_dump_calls_from(store, lp.project, "typedRef");
            ei_dump_calls_from(store, lp.project, "nsRef");
            ei_dump_calls_from(store, lp.project, "initRef");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-02: RR (a React ref call has no type) -> all three ref calls 0; no decoy link
TEST(ei_ts_react_refs_type_current) {
    int sequential_ok = ei_ts_react_ref_case(0);
    int parallel_ok = ei_ts_react_ref_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A property typed by a union that holds a function type (`data: Row | ((locked: Row) =>
 * Row)`: a value, or a function that builds it) is a Method of its interface when this
 * file calls it through its owner (`args.data(before)` after a `typeof` check), optional
 * properties included: the call links there, not to a same-named function member of
 * another interface. A union member the file never calls mints no node. */
static int ei_ts_union_function_member_case(int pad) {
    enum { EI_UN_BASE = 3, EI_UN_MAX = EI_UN_BASE + 64 };
    static char names[EI_UN_MAX][32];
    EILangFile f[EI_UN_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/other.ts",
                          "export interface Other {\n  data: (r: unknown) => unknown;\n"
                          "  payload: (s: string) => unknown;\n}\n"};
    f[n++] = (EILangFile){
        "src/change.ts",
        "export interface Row {\n  id: string;\n}\n"
        "export interface ChangeArgs {\n  id: string;\n  data: Row | ((locked: Row) => Row);\n}\n"
        "export interface CmdInput {\n"
        "  payload?: Record<string, unknown> | ((sportId: string) => Record<string, unknown>);\n}\n"
        "export interface Quiet {\n  cb: string | ((x: number) => void);\n}\n\n"
        "export function applyChange(args: ChangeArgs, before: Row): Row {\n"
        "  const data = typeof args.data === \"function\" ? args.data(before) : args.data;\n"
        "  return data;\n}\n\n"
        "export function emit(cmd: CmdInput): unknown {\n"
        "  return typeof cmd.payload === \"function\" ? cmd.payload(\"s1\") : cmd.payload;\n}\n\n"
        "export function quiet(q: Quiet): string {\n  return typeof q.cb === \"string\" ? q.cb : \"\";\n}\n"};
    for (int i = 0; i < pad && n < EI_UN_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int data = store ? ei_calls_to_any_qn(store, lp.project, "applyChange", "data",
                                          "change.ChangeArgs.data")
                     : -2;
    int payload = store ? ei_calls_to_any_qn(store, lp.project, "emit", "payload",
                                             "change.CmdInput.payload")
                        : -2;
    int w1 = store ? ei_calls_to_any_qn(store, lp.project, "applyChange", "data", "other.Other.data")
                   : -2;
    int w2 = store ? ei_calls_to_any_qn(store, lp.project, "emit", "payload", "other.Other.payload")
                   : -2;
    int quiet = store ? ei_calls_to_any_qn(store, lp.project, "quiet", "cb", "change.Quiet.cb") : -2;
    int ok = data == 1 && payload == 1 && w1 <= 0 && w2 <= 0 && quiet == -1;
    if (!ok) {
        fprintf(stderr,
                "  [ts union function member pad=%d] args.data()=%d cmd.payload()=%d (want 1 1); "
                "->Other %d %d (want 0 each); Quiet.cb node=%d (want -1, no node)\n",
                pad, data, payload, w1, w2, quiet);
        if (store) {
            ei_dump_calls_from(store, lp.project, "applyChange");
            ei_dump_calls_from(store, lp.project, "emit");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-02: UN (a union member holding a function mints no Method) -> both calls 0 or -1; no link to Other
TEST(ei_ts_union_function_member_is_a_method) {
    int sequential_ok = ei_ts_union_function_member_case(0);
    int parallel_ok = ei_ts_union_function_member_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* An exported test fixture written as a value (`export const fixture = async () => {
 * const owner = rosterOwner(db); return { owner }; }`, or a plain arrow) returns an object
 * another file reads: `(await fixture()).owner.signUp()` there links to the class method,
 * as it already did for a `function` factory, not to a same-named method of another
 * class. */
static int ei_ts_arrow_factory_case(int pad) {
    enum { EI_FX_BASE = 4, EI_FX_MAX = EI_FX_BASE + 64 };
    static char names[EI_FX_MAX][32];
    EILangFile f[EI_FX_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/svc.ts",
                          "export class RosterService {\n  constructor(private readonly db: unknown) {}\n"
                          "  signUp(a: string): string {\n    return a;\n  }\n}\n"
                          "export class Other {\n  signUp(a: string): string {\n    return a;\n  }\n}\n"};
    f[n++] = (EILangFile){"src/fixtures.ts",
                          "import { RosterService } from \"./svc\";\n\n"
                          "export const rosterOwner = (db: unknown) => new RosterService(db);\n"
                          "export const fixture = async () => {\n"
                          "  const owner = rosterOwner(null);\n  return { owner };\n};\n"
                          "export const make = () => {\n"
                          "  const direct = new RosterService(null);\n  return { direct };\n};\n"};
    f[n++] = (EILangFile){"src/use.spec.ts",
                          "import { fixture, make } from \"./fixtures\";\n\n"
                          "export async function viaAsync(): Promise<void> {\n"
                          "  const f = await fixture();\n  f.owner.signUp(\"a\");\n}\n\n"
                          "export function viaSync(): void {\n"
                          "  const m = make();\n  m.direct.signUp(\"b\");\n}\n"};
    for (int i = 0; i < pad && n < EI_FX_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int async_ok = store ? ei_calls_to_any_qn(store, lp.project, "viaAsync", "signUp",
                                              "svc.RosterService.signUp")
                         : -2;
    int sync_ok = store ? ei_calls_to_any_qn(store, lp.project, "viaSync", "signUp",
                                             "svc.RosterService.signUp")
                        : -2;
    int w1 = store ? ei_calls_to_any_qn(store, lp.project, "viaAsync", "signUp", "svc.Other.signUp")
                   : -2;
    int w2 = store ? ei_calls_to_any_qn(store, lp.project, "viaSync", "signUp", "svc.Other.signUp")
                   : -2;
    int ok = async_ok == 1 && sync_ok == 1 && w1 <= 0 && w2 <= 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts arrow factory pad=%d] (await fixture()).owner=%d make().direct=%d "
                "(want 1 1); ->Other %d %d (want 0 each)\n",
                pad, async_ok, sync_ok, w1, w2);
        if (store) {
            ei_dump_calls_from(store, lp.project, "viaAsync");
            ei_dump_calls_from(store, lp.project, "viaSync");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-02: FX (a top-level arrow factory infers no return) -> both factory calls 0; no link to Other
TEST(ei_ts_arrow_factory_return_crosses_files) {
    int sequential_ok = ei_ts_arrow_factory_case(0);
    int parallel_ok = ei_ts_arrow_factory_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A Vitest partial mock types its original with an import() type in a call's type
 * arguments (`await importOriginal<typeof import('./h')>()`). The grammar reads that as
 * a comparison whose `()` is an error, and the recovery swallowed the next
 * `import { reg } from './reg'`, so `reg(1)` below it linked to nothing. It links now.
 * (`io<import('./h').T>()` misparses too and is NOT repaired: cbm.c says why.) */
static int ei_ts_type_import_in_type_args_case(int pad) {
    enum { EI_TI_BASE = 4, EI_TI_MAX = EI_TI_BASE + 64 };
    static char names[EI_TI_MAX][32];
    EILangFile f[EI_TI_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/h.ts", "export interface T {\n  x: number;\n}\nexport const x = 1;\n"};
    f[n++] = (EILangFile){"src/reg.ts",
                          "export async function reg(a: number): Promise<number> {\n  return a;\n}\n"};
    /* No semicolons, as the measured repo writes it: with them the error stays on its
     * own line and the import survives. */
    f[n++] = (EILangFile){"src/a.test.ts",
                          "import { vi } from \"vitest\"\n"
                          "vi.mock(\"./h\", async (io) => {\n"
                          "  const a = await io<typeof import(\"./h\")>()\n  return {}\n})\n"
                          "import { reg } from \"./reg\"\n"
                          "export function viaTypeof() {\n  return reg(1)\n}\n"};
    for (int i = 0; i < pad && n < EI_TI_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int ty = store ? ei_calls_to_any_qn(store, lp.project, "viaTypeof", "reg", "reg.reg") : -2;
    int ok = ty == 1;
    if (!ok) {
        fprintf(stderr, "  [ts import() type in type args pad=%d] viaTypeof->reg=%d (want 1)\n",
                pad, ty);
        if (store)
            ei_dump_calls_from(store, lp.project, "viaTypeof");
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-02: TI (no re-parse of a misread import() type) -> viaTypeof->reg=0 (Docker cbm-dy1)
TEST(ei_ts_type_import_in_type_args_keeps_the_file) {
    int sequential_ok = ei_ts_type_import_in_type_args_case(0);
    int parallel_ok = ei_ts_type_import_in_type_args_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A class loaded with `await import()` (the Vitest way to import after the mocks):
 * destructured at the top (`const { Svc } = await import("./svc")`), renamed inside a
 * function (`const { Svc: S } = ...`), or read off the module (`new m.Svc()`). The
 * instance it builds is a Svc, so `.run()` links to Svc.run, never to a same-named
 * method of another class. */
static int ei_ts_dynamic_import_class_case(int pad) {
    enum { EI_DY_BASE = 3, EI_DY_MAX = EI_DY_BASE + 64 };
    static char names[EI_DY_MAX][32];
    EILangFile f[EI_DY_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/svc.ts", "export class Svc {\n  run(): number {\n    return 1\n  }\n}\n"
                                        "export class Other {\n  run(): number {\n    return 2\n  }\n}\n"};
    f[n++] = (EILangFile){"src/a.test.ts",
                          "const { Svc } = await import(\"./svc\")\n"
                          "const s = new Svc()\n"
                          "export function top() {\n  return s.run()\n}\n"
                          "export async function renamed() {\n"
                          "  const { Svc: S } = await import(\"./svc\")\n  return new S().run()\n}\n"
                          "export async function viaModule() {\n"
                          "  const m = await import(\"./svc\")\n  const y = new m.Svc()\n  return y.run()\n}\n"};
    for (int i = 0; i < pad && n < EI_DY_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int top = store ? ei_calls_to_any_qn(store, lp.project, "top", "run", "svc.Svc.run") : -2;
    int ren = store ? ei_calls_to_any_qn(store, lp.project, "renamed", "run", "svc.Svc.run") : -2;
    int mod = store ? ei_calls_to_any_qn(store, lp.project, "viaModule", "run", "svc.Svc.run") : -2;
    int w1 = store ? ei_calls_to_any_qn(store, lp.project, "top", "run", "svc.Other.run") : -2;
    int w2 = store ? ei_calls_to_any_qn(store, lp.project, "renamed", "run", "svc.Other.run") : -2;
    int w3 = store ? ei_calls_to_any_qn(store, lp.project, "viaModule", "run", "svc.Other.run") : -2;
    int ok = top == 1 && ren == 1 && mod == 1 && w1 <= 0 && w2 <= 0 && w3 <= 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts dynamic import class pad=%d] top=%d renamed=%d viaModule=%d (want 1 each); "
                "->Other %d %d %d (want 0 each)\n",
                pad, top, ren, mod, w1, w2, w3);
        if (store) {
            ei_dump_calls_from(store, lp.project, "top");
            ei_dump_calls_from(store, lp.project, "renamed");
            ei_dump_calls_from(store, lp.project, "viaModule");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-02: DY (a loaded module's member is never its class) -> all three run() calls 0; no link to Other
TEST(ei_ts_dynamic_import_class_builds_typed_instance) {
    int sequential_ok = ei_ts_dynamic_import_class_case(0);
    int parallel_ok = ei_ts_dynamic_import_class_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* Three typed-field shapes from two web apps' production code:
 * - another file's `useFilters(): Filters | null` keeps its union return, so
 *   `useFilters()?.hue(1)` links to Filters.hue (the return text was split on `|`
 *   into a tuple);
 * - an unexported file-level `const make = (): Ns => ...` is typed by its declared
 *   return in its own file, so `make().importLibrary()` links;
 * - a member called through an unannotated alias of an annotated binding (`const
 *   point = place.geometry?.location; point.lat()`, `const deps = given ?? x;
 *   deps.lock()`) is a Method, so the call has a node to land on.
 * None of them may land on the same-named methods of `Other`. */
static int ei_ts_typed_field_shapes_case(int pad) {
    enum { EI_TF_BASE = 10, EI_TF_MAX = EI_TF_BASE + 64 };
    static char names[EI_TF_MAX][32];
    EILangFile f[EI_TF_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"tf-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/other.ts",
                          "export class Other {\n  hue(i: number): string {\n    return \"\";\n  }\n"
                          "  importLibrary(n: string): number {\n    return 0;\n  }\n"
                          "  lat(): number {\n    return 0;\n  }\n"
                          "  lock(k: string): number {\n    return 0;\n  }\n"
                          "  listFiles(p: string): string[] {\n    return [];\n  }\n}\n"};
    f[n++] = (EILangFile){"src/filters.ts",
                          "export interface Filters {\n  hue(i: number): string;\n}\n"
                          "export function useFilters(): Filters | null {\n  return null;\n}\n"};
    f[n++] = (EILangFile){"src/report.ts",
                          "import { useFilters } from \"./filters\";\n\n"
                          "export function viaNullable(): string | undefined {\n"
                          "  const filters = useFilters();\n  return filters?.hue(1);\n}\n"};
    f[n++] = (EILangFile){"src/geo.ts",
                          "export interface Ns {\n  importLibrary(n: string): Promise<unknown>;\n}\n"
                          "const make = (): Ns => ({} as Ns);\n\n"
                          "export function viaLocalArrow(): Promise<unknown> {\n"
                          "  const maps = make();\n  return maps.importLibrary(\"geocoding\");\n}\n"};
    f[n++] = (EILangFile){"src/place.ts",
                          "export interface Pd {\n"
                          "  geometry?: { location?: { lat: (() => number) | number } };\n}\n"
                          "type Locker = (k: string) => number;\n"
                          "export interface Deps {\n  lock: Locker;\n}\n"
                          "function defaults(): Deps {\n  return { lock: (k: string) => 0 };\n}\n\n"
                          "export function viaAlias(place: Pd): number {\n"
                          "  const point = place.geometry?.location;\n"
                          "  if (!point) return 0;\n"
                          "  return typeof point.lat === \"function\" ? point.lat() : point.lat;\n}\n\n"
                          "export function viaFallback(given?: Deps): number {\n"
                          "  const deps = given ?? defaults();\n  return deps.lock(\"k\");\n}\n\n"
                          "export interface Ports {\n"
                          "  listFiles?: (p: string) => Promise<string[]>;\n}\n"
                          "export async function viaCast(ports: Ports): Promise<number> {\n"
                          "  const list = await (ports.listFiles as (p: string) => "
                          "Promise<string[]>)(\"x\");\n"
                          "  return list.length;\n}\n"};
    f[n++] = (EILangFile){"src/auto.tsx",
                          "export interface Place {\n"
                          "  geometry: { location: { lat: () => number } };\n}\n"
                          "interface AutoProps {\n"
                          "  onPick: (value: string, place?: Place) => void;\n}\n"
                          "export function Auto({ onPick }: AutoProps) {\n"
                          "  return <input onInput={() => onPick(\"\", undefined)} />;\n}\n"
                          "export function viaJsxLocal() {\n"
                          "  return <Auto onPick={(v, p) => { if (p) p.geometry.location.lat(); }} />;\n}\n"};
    f[n++] = (EILangFile){"src/http.ts",
                          "export function get(url: string): string {\n  return url;\n}\n"};
    f[n++] = (EILangFile){"src/kw.ts",
                          "import { get } from \"./http\";\n\n"
                          "const as = (who: string): string => who;\n"
                          "const of = (n: number): number => n;\n\n"
                          "export function viaKeywordNames(): number {\n"
                          "  const c = as(\"owner\");\n"
                          "  return of(1) + c.length + get(\"/x\").length;\n}\n"};
    f[n++] = (EILangFile){"src/form.tsx",
                          "import { Auto } from \"./auto\";\n\n"
                          "export function viaJsxProp() {\n"
                          "  return (\n"
                          "    <Auto\n"
                          "      onPick={(value, place) => {\n"
                          "        if (place) place.geometry.location.lat();\n"
                          "      }}\n"
                          "    />\n"
                          "  );\n}\n"};
    for (int i = 0; i < pad && n < EI_TF_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int nullable = store ? ei_calls_to_any_qn(store, lp.project, "viaNullable", "hue",
                                              "filters.Filters.hue")
                         : -2;
    int local_arrow = store ? ei_calls_to_any_qn(store, lp.project, "viaLocalArrow",
                                                 "importLibrary", "geo.Ns.importLibrary")
                            : -2;
    int alias = store ? ei_calls_to_any_qn(store, lp.project, "viaAlias", "lat",
                                           "place.Pd.geometry.location.lat")
                      : -2;
    int fallback = store ? ei_calls_to_any_qn(store, lp.project, "viaFallback", "lock",
                                              "place.Deps.lock")
                         : -2;
    int w1 = store ? ei_calls_to_any_qn(store, lp.project, "viaNullable", "hue", "other.Other.hue")
                   : -2;
    int w2 = store ? ei_calls_to_any_qn(store, lp.project, "viaLocalArrow", "importLibrary",
                                        "other.Other.importLibrary")
                   : -2;
    int w3 = store ? ei_calls_to_any_qn(store, lp.project, "viaAlias", "lat", "other.Other.lat")
                   : -2;
    int w4 = store ? ei_calls_to_any_qn(store, lp.project, "viaFallback", "lock",
                                        "other.Other.lock")
                   : -2;
    int cast = store ? ei_calls_to_any_qn(store, lp.project, "viaCast", "listFiles",
                                          "place.Ports.listFiles")
                     : -2;
    int w5 = store ? ei_calls_to_any_qn(store, lp.project, "viaCast", "listFiles",
                                        "other.Other.listFiles")
                   : -2;
    int jsx = store ? ei_calls_to_any_qn(store, lp.project, "viaJsxProp", "lat",
                                         "auto.Place.geometry.location.lat")
                    : -2;
    int w6 = store ? ei_calls_to_any_qn(store, lp.project, "viaJsxProp", "lat", "other.Other.lat")
                   : -2;
    int jsx_local = store ? ei_calls_to_any_qn(store, lp.project, "viaJsxLocal", "lat",
                                               "auto.Place.geometry.location.lat")
                          : -2;
    int kw_as = store ? ei_calls_to_any_qn(store, lp.project, "viaKeywordNames", "as", "kw.as")
                      : -2;
    int kw_of = store ? ei_calls_to_any_qn(store, lp.project, "viaKeywordNames", "of", "kw.of")
                      : -2;
    int kw_get = store ? ei_calls_to_any_qn(store, lp.project, "viaKeywordNames", "get",
                                            "http.get")
                       : -2;
    int ok = nullable == 1 && local_arrow == 1 && alias == 1 && fallback == 1 && cast == 1 &&
             jsx == 1 && jsx_local == 1 && kw_as == 1 && kw_of == 1 && kw_get == 1 && w1 <= 0 &&
             w2 <= 0 && w3 <= 0 && w4 <= 0 && w5 <= 0 && w6 <= 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts typed field shapes pad=%d] nullable=%d localArrow=%d alias=%d "
                "fallback=%d cast=%d jsx=%d jsxLocal=%d as=%d of=%d get=%d (want 1 each); "
                "->Other %d %d %d %d %d %d (want 0 each)\n",
                pad, nullable, local_arrow, alias, fallback, cast, jsx, jsx_local, kw_as, kw_of,
                kw_get, w1, w2, w3, w4, w5, w6);
        if (store) {
            ei_dump_calls_from(store, lp.project, "viaNullable");
            ei_dump_calls_from(store, lp.project, "viaLocalArrow");
            ei_dump_calls_from(store, lp.project, "viaAlias");
            ei_dump_calls_from(store, lp.project, "viaFallback");
            ei_dump_calls_from(store, lp.project, "viaCast");
            ei_dump_calls_from(store, lp.project, "viaJsxProp");
            ei_dump_calls_from(store, lp.project, "viaJsxLocal");
            ei_dump_calls_from(store, lp.project, "viaKeywordNames");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_ts_typed_field_shapes_resolve) {
    int sequential_ok = ei_ts_typed_field_shapes_case(0);
    int parallel_ok = ei_ts_typed_field_shapes_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* Two shapes a test harness types its values with:
 * - a variable annotated `ReturnType<typeof useLoc>` has useLoc's declared return, in
 *   its own file (`latest.setScope()`, and a parameter of that type) and in a file
 *   that imports the variable (`latest.clear()`);
 * - an unannotated function returning a class instance (`const executorWith = (a) =>
 *   new Executor()`, `function execFn() { return new Executor(); }`) has that class as
 *   its return in another file, so `executorWith(1).execute(2)` links;
 * - `Object.assign(s, { waiter })` has s's type, also returned from a local async factory;
 * - Testing Library's `renderHook(() => useMaps(1))` holds the hook's return in
 *   `result.current`, so `result.current.retry()` links;
 * - an arrow bound inside a function with a declared return (`const build = (): Outbox
 *   => new Outbox()`) types its calls, so `build().claimBatch()` links.
 * None of them may land on the same-named methods of `Other`. */
static int ei_ts_return_query_case(int pad) {
    enum { EI_RT_BASE = 14, EI_RT_MAX = EI_RT_BASE + 64 };
    static char names[EI_RT_MAX][32];
    EILangFile f[EI_RT_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"rt-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/other.ts",
                          "export class Other {\n  setScope(s: string): void {}\n"
                          "  clear(): void {}\n"
                          "  edit(x: number): number {\n    return x;\n  }\n"
                          "  retry(): void {}\n"
                          "  claimBatch(n: number): number {\n    return n;\n  }\n"
                          "  execute(x: number): number {\n    return x;\n  }\n}\n"};
    f[n++] = (EILangFile){"src/hook.ts",
                          "export interface Loc {\n  setScope: (s: string) => void;\n"
                          "  clear: () => void;\n}\n"
                          "export const useLoc = (n: number): Loc => ({\n"
                          "  setScope: (s: string) => {},\n  clear: () => {},\n});\n"};
    f[n++] = (EILangFile){"src/harness.ts",
                          "import { useLoc } from \"./hook\";\n\n"
                          "export let latest: ReturnType<typeof useLoc>;\n\n"
                          "export function viaOwnFile(): void {\n  latest.setScope(\"a\");\n}\n\n"
                          "export function viaParam(loc: ReturnType<typeof useLoc>): void {\n"
                          "  loc.clear();\n}\n"};
    f[n++] = (EILangFile){"src/user.ts",
                          "import { latest } from \"./harness\";\n\n"
                          "export function viaImportedVar(): void {\n  latest.clear();\n}\n"};
    f[n++] = (EILangFile){"src/exec.ts",
                          "export class Executor {\n"
                          "  execute(x: number): number {\n    return x;\n  }\n}\n"};
    f[n++] = (EILangFile){"src/fixtures.ts",
                          "import { Executor } from \"./exec\";\n\n"
                          "export const executorWith = (a: number) =>\n  new Executor();\n\n"
                          "export function execFn() {\n  return new Executor();\n}\n"};
    f[n++] = (EILangFile){"src/run.ts",
                          "import { executorWith, execFn } from \"./fixtures\";\n\n"
                          "export function viaFactoryArrow(): number {\n"
                          "  return executorWith(1).execute(2);\n}\n\n"
                          "export function viaFactoryFn(): number {\n"
                          "  return execFn().execute(3);\n}\n"};
    f[n++] = (EILangFile){"src/svc.ts",
                          "export class Svc {\n  edit(x: number): number {\n    return x;\n  }\n}\n"};
    f[n++] = (EILangFile){"src/svc.spec.ts",
                          "import { Svc } from \"./svc\";\n\n"
                          "const makeService = async (s: Svc) => {\n"
                          "  return Object.assign(s, { waiter: 1 });\n};\n\n"
                          "export function viaAssign(s: Svc): number {\n"
                          "  const t = Object.assign(s, { a: 1 });\n  return t.edit(4);\n}\n\n"
                          "export async function viaAssignFactory(s: Svc): Promise<number> {\n"
                          "  const service = await makeService(s);\n  return service.edit(2);\n}\n"};
    f[n++] = (EILangFile){"src/useMaps.ts",
                          "export interface MapsResult {\n  retry: () => void;\n}\n"
                          "export function useMaps(n: number): MapsResult {\n"
                          "  return { retry: () => {} };\n}\n"};
    f[n++] = (EILangFile){"src/useMaps.test.ts",
                          "import { renderHook } from \"@testing-library/react\";\n"
                          "import { useMaps } from \"./useMaps\";\n\n"
                          "export function viaRenderHook(): void {\n"
                          "  const { result } = renderHook(() => useMaps(1));\n"
                          "  result.current.retry();\n}\n"};
    f[n++] = (EILangFile){"src/outbox.ts",
                          "export class Outbox {\n"
                          "  claimBatch(n: number): number {\n    return n;\n  }\n}\n"};
    f[n++] = (EILangFile){"src/outbox.spec.ts",
                          "import { Outbox } from \"./outbox\";\n\n"
                          "export function viaInnerArrow(): number {\n"
                          "  const buildService = (): Outbox => new Outbox();\n"
                          "  return buildService().claimBatch(1);\n}\n\n"
                          "export async function viaInnerAsync(): Promise<number> {\n"
                          "  const build = async (): Promise<Outbox> => {\n"
                          "    return new Outbox();\n  };\n"
                          "  const svc = await build();\n  return svc.claimBatch(2);\n}\n"};
    for (int i = 0; i < pad && n < EI_RT_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int own = store ? ei_calls_to_any_qn(store, lp.project, "viaOwnFile", "setScope",
                                         "hook.Loc.setScope")
                    : -2;
    int param = store ? ei_calls_to_any_qn(store, lp.project, "viaParam", "clear",
                                           "hook.Loc.clear")
                      : -2;
    int imported = store ? ei_calls_to_any_qn(store, lp.project, "viaImportedVar", "clear",
                                              "hook.Loc.clear")
                         : -2;
    int arrow = store ? ei_calls_to_any_qn(store, lp.project, "viaFactoryArrow", "execute",
                                           "exec.Executor.execute")
                      : -2;
    int fn = store ? ei_calls_to_any_qn(store, lp.project, "viaFactoryFn", "execute",
                                        "exec.Executor.execute")
                   : -2;
    int assign = store ? ei_calls_to_any_qn(store, lp.project, "viaAssign", "edit", "svc.Svc.edit")
                       : -2;
    int assign_f = store ? ei_calls_to_any_qn(store, lp.project, "viaAssignFactory", "edit",
                                              "svc.Svc.edit")
                         : -2;
    int w6 = store ? ei_calls_to_any_qn(store, lp.project, "viaAssign", "edit", "other.Other.edit")
                   : -2;
    int hook = store ? ei_calls_to_any_qn(store, lp.project, "viaRenderHook", "retry",
                                          "useMaps.MapsResult.retry")
                     : -2;
    int w7 = store ? ei_calls_to_any_qn(store, lp.project, "viaRenderHook", "retry",
                                        "other.Other.retry")
                   : -2;
    int inner = store ? ei_calls_to_any_qn(store, lp.project, "viaInnerArrow", "claimBatch",
                                           "outbox.Outbox.claimBatch")
                      : -2;
    int inner_a = store ? ei_calls_to_any_qn(store, lp.project, "viaInnerAsync", "claimBatch",
                                             "outbox.Outbox.claimBatch")
                        : -2;
    int w8 = store ? ei_calls_to_any_qn(store, lp.project, "viaInnerArrow", "claimBatch",
                                        "other.Other.claimBatch")
                   : -2;
    int w1 = store ? ei_calls_to_any_qn(store, lp.project, "viaOwnFile", "setScope",
                                        "other.Other.setScope")
                   : -2;
    int w2 = store ? ei_calls_to_any_qn(store, lp.project, "viaParam", "clear", "other.Other.clear")
                   : -2;
    int w3 = store ? ei_calls_to_any_qn(store, lp.project, "viaImportedVar", "clear",
                                        "other.Other.clear")
                   : -2;
    int w4 = store ? ei_calls_to_any_qn(store, lp.project, "viaFactoryArrow", "execute",
                                        "other.Other.execute")
                   : -2;
    int w5 = store ? ei_calls_to_any_qn(store, lp.project, "viaFactoryFn", "execute",
                                        "other.Other.execute")
                   : -2;
    int ok = own == 1 && param == 1 && imported == 1 && arrow == 1 && fn == 1 && assign == 1 &&
             assign_f == 1 && hook == 1 && inner == 1 && inner_a == 1 && w1 <= 0 && w2 <= 0 &&
             w3 <= 0 && w4 <= 0 && w5 <= 0 && w6 <= 0 && w7 <= 0 && w8 <= 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts return query pad=%d] own=%d param=%d imported=%d arrow=%d fn=%d "
                "assign=%d assignFactory=%d renderHook=%d inner=%d innerAsync=%d (want 1 "
                "each); ->Other %d %d %d %d %d %d %d %d (want 0 each)\n",
                pad, own, param, imported, arrow, fn, assign, assign_f, hook, inner, inner_a, w1,
                w2, w3, w4, w5, w6, w7, w8);
        if (store) {
            ei_dump_calls_from(store, lp.project, "viaOwnFile");
            ei_dump_calls_from(store, lp.project, "viaParam");
            ei_dump_calls_from(store, lp.project, "viaImportedVar");
            ei_dump_calls_from(store, lp.project, "viaFactoryArrow");
            ei_dump_calls_from(store, lp.project, "viaFactoryFn");
            ei_dump_calls_from(store, lp.project, "viaAssign");
            ei_dump_calls_from(store, lp.project, "viaAssignFactory");
            ei_dump_calls_from(store, lp.project, "viaRenderHook");
            ei_dump_calls_from(store, lp.project, "viaInnerArrow");
            ei_dump_calls_from(store, lp.project, "viaInnerAsync");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-02: RQ imported=0 · RL own=param=imported=0 · NC arrow=fn=0 · OA assign=assignFactory=0 · RH renderHook=0 · IA inner=innerAsync=0 (Docker cbm-v50)
TEST(ei_ts_return_query_resolve) {
    int sequential_ok = ei_ts_return_query_case(0);
    int parallel_ok = ei_ts_return_query_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A SaaS app's Vitest files load the module under test after the mocks through a
 * loader: `const load = async () => await import("./action")`, then
 * `(await load()).getRosterGaps()`; or `const loadPlain = () => import("./action")`,
 * then `const m = await loadPlain(); m.acceptRosterGap()`. Each call links to the
 * loaded module's function, never to a same-named function of another module. */
static int ei_ts_dynamic_loader_case(int pad) {
    enum { EI_DL_BASE = 4, EI_DL_MAX = EI_DL_BASE + 64 };
    static char names[EI_DL_MAX][32];
    EILangFile f[EI_DL_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/action.ts",
                          "export async function getRosterGaps(id: string): Promise<number> {\n"
                          "  return id.length\n}\n"
                          "export async function acceptRosterGap(id: string): Promise<number> {\n"
                          "  return id.length\n}\n"};
    f[n++] = (EILangFile){"src/other.ts",
                          "export async function getRosterGaps(id: string): Promise<number> {\n"
                          "  return 0\n}\n"
                          "export async function acceptRosterGap(id: string): Promise<number> {\n"
                          "  return 0\n}\n"};
    f[n++] = (EILangFile){"src/action.test.ts",
                          "const load = async () => await import(\"./action\")\n"
                          "const loadPlain = () => import(\"./action\")\n"
                          "export async function viaLoad(): Promise<number> {\n"
                          "  return (await load()).getRosterGaps(\"t\")\n}\n"
                          "export async function viaLoadGeneric(): Promise<number> {\n"
                          "  return await (await load()).getRosterGaps<number>(\"g\")\n}\n"
                          "export async function viaPlain(): Promise<number> {\n"
                          "  const mod = await loadPlain()\n  return mod.acceptRosterGap(\"p\")\n}\n"};
    for (int i = 0; i < pad && n < EI_DL_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int ld = store ? ei_calls_to_any_qn(store, lp.project, "viaLoad", "getRosterGaps",
                                        "action.getRosterGaps")
                   : -2;
    int lg = store ? ei_calls_to_any_qn(store, lp.project, "viaLoadGeneric", "getRosterGaps",
                                        "action.getRosterGaps")
                   : -2;
    int pl = store ? ei_calls_to_any_qn(store, lp.project, "viaPlain", "acceptRosterGap",
                                        "action.acceptRosterGap")
                   : -2;
    int w1 = store ? ei_calls_to_any_qn(store, lp.project, "viaLoad", "getRosterGaps",
                                        "other.getRosterGaps")
                   : -2;
    int w2 = store ? ei_calls_to_any_qn(store, lp.project, "viaLoadGeneric", "getRosterGaps",
                                        "other.getRosterGaps")
                   : -2;
    int w3 = store ? ei_calls_to_any_qn(store, lp.project, "viaPlain", "acceptRosterGap",
                                        "other.acceptRosterGap")
                   : -2;
    int ok = ld == 1 && lg == 1 && pl == 1 && w1 <= 0 && w2 <= 0 && w3 <= 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts dynamic loader pad=%d] load=%d loadGeneric=%d plain=%d (want 1 each); "
                "->other %d %d %d (want 0 each)\n",
                pad, ld, lg, pl, w1, w2, w3);
        if (store) {
            ei_dump_calls_from(store, lp.project, "viaLoad");
            ei_dump_calls_from(store, lp.project, "viaLoadGeneric");
            ei_dump_calls_from(store, lp.project, "viaPlain");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-02: DP (bare import() untyped) -> plain=0 · DM (module receiver not a name) -> load=loadGeneric=0 (Docker cbm-v51)
TEST(ei_ts_dynamic_import_loader) {
    int sequential_ok = ei_ts_dynamic_loader_case(0);
    int parallel_ok = ei_ts_dynamic_loader_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A SaaS app's zustand stores: `export const useAuthStore = create<AuthState>()(...)`,
 * then `useAuthStore.getState().checkAuthStatus()` in another file, through a static
 * import or `const { useAuthStore } = await import(...)`. Each links to
 * AuthState.checkAuthStatus, never to another interface's member of that name. A
 * `create` from another package records nothing. */
static int ei_ts_zustand_store_case(int pad) {
    enum { EI_ZS_BASE = 6, EI_ZS_MAX = EI_ZS_BASE + 64 };
    static char names[EI_ZS_MAX][32];
    EILangFile f[EI_ZS_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/authStore.ts",
                          "import { create } from \"zustand\"\n"
                          "import { devtools } from \"zustand/middleware\"\n"
                          "interface AuthState {\n  user: string | null\n"
                          "  checkAuthStatus: () => Promise<boolean>\n}\n"
                          "export const useAuthStore = create<AuthState>()(\n"
                          "  devtools((set) => ({\n    user: null,\n"
                          "    checkAuthStatus: async () => true,\n  }))\n)\n"};
    f[n++] = (EILangFile){"src/otherStore.ts",
                          "import { create } from \"./factory\"\n"
                          "export interface OtherState {\n"
                          "  checkAuthStatus: () => Promise<boolean>\n}\n"
                          "export const useOther = create<OtherState>()({})\n"};
    f[n++] = (EILangFile){"src/factory.ts",
                          "export function create<T>(): (x: unknown) => T {\n"
                          "  return (x) => x as T\n}\n"};
    f[n++] = (EILangFile){"src/cache.ts",
                          "class UserCache {\n  clear(): void {}\n}\n"
                          "export const userCache = new UserCache()\n"};
    f[n++] = (EILangFile){"src/guard.ts",
                          "import { useAuthStore } from \"./authStore\"\n"
                          "export async function viaStatic(): Promise<boolean> {\n"
                          "  return useAuthStore.getState().checkAuthStatus()\n}\n"
                          "export async function viaDynamic(): Promise<boolean> {\n"
                          "  const { useAuthStore: s } = await import(\"./authStore\")\n"
                          "  return s.getState().checkAuthStatus()\n}\n"
                          "export async function viaCache(): Promise<void> {\n"
                          "  const { userCache: c } = await import(\"./cache\")\n"
                          "  c.clear()\n}\n"};
    for (int i = 0; i < pad && n < EI_ZS_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int st = store ? ei_calls_to_any_qn(store, lp.project, "viaStatic", "checkAuthStatus",
                                        "authStore.AuthState.checkAuthStatus")
                   : -2;
    int dy = store ? ei_calls_to_any_qn(store, lp.project, "viaDynamic", "checkAuthStatus",
                                        "authStore.AuthState.checkAuthStatus")
                   : -2;
    int w1 = store ? ei_calls_to_any_qn(store, lp.project, "viaStatic", "checkAuthStatus",
                                        "otherStore.OtherState.checkAuthStatus")
                   : -2;
    int w2 = store ? ei_calls_to_any_qn(store, lp.project, "viaDynamic", "checkAuthStatus",
                                        "otherStore.OtherState.checkAuthStatus")
                   : -2;
    int ca = store ? ei_calls_to_any_qn(store, lp.project, "viaCache", "clear",
                                        "cache.UserCache.clear")
                   : -2;
    int ok = st == 1 && dy == 1 && ca == 1 && w1 <= 0 && w2 <= 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts zustand store pad=%d] static=%d dynamic=%d cache=%d (want 1 each); "
                "->OtherState %d %d (want 0 each)\n",
                pad, st, dy, ca, w1, w2);
        if (store) {
            ei_dump_calls_from(store, lp.project, "viaStatic");
            ei_dump_calls_from(store, lp.project, "viaDynamic");
            ei_dump_calls_from(store, lp.project, "viaCache");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-02: store type dropped -> static=dynamic=0; loaded-module variable untyped -> dynamic=cache=0; object type not kept on import -> static=0 (Docker cbm-v52)
TEST(ei_ts_zustand_store_get_state) {
    int sequential_ok = ei_ts_zustand_store_case(0);
    int parallel_ok = ei_ts_zustand_store_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A SaaS app's Vitest mock factories forward to a module-level mock:
 * `const joinFacility = vi.fn(); vi.mock('./facility', () => ({ joinFacility:
 * (...a) => joinFacility(...a) }))`. A key binds no name, so the inner call is the
 * module's `joinFacility`. Named by its key, the arrow took that variable's QN and
 * the call became a dropped self-call; now the arrow has no node and the call links
 * to the variable. A key no top-level declaration shares is still its own function. */
static int ei_ts_mock_factory_forward_case(int pad) {
    enum { EI_MF_BASE = 3, EI_MF_MAX = EI_MF_BASE + 64 };
    static char names[EI_MF_MAX][32];
    EILangFile f[EI_MF_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/facility.ts",
                          "export async function joinFacility(): Promise<number> {\n"
                          "  return 1\n}\n"
                          "export async function leaveFacility(): Promise<number> {\n"
                          "  return 2\n}\n"};
    f[n++] = (EILangFile){"src/a.test.ts",
                          "import { vi } from \"vitest\"\n"
                          "const joinFacility = vi.fn(async () => 1)\n"
                          "function helperLeave(): number {\n  return 0\n}\n"
                          "export function setup(): void {\n"
                          "  vi.mock(\"./facility\", () => ({\n"
                          "    joinFacility: (...args: unknown[]) => joinFacility(...(args as [])),\n"
                          "    leaveFacility: () => helperLeave(),\n"
                          "  }))\n}\n"
                          "const get = vi.fn()\n"
                          "const findMany = vi.fn()\n"
                          "const otherFindMany = vi.fn()\n"
                          "export function setupApi(): void {\n"
                          "  vi.mock(\"./api\", () => {\n"
                          "    const Api = { get: (...a: unknown[]) => get(...(a as [])) }\n"
                          "    return { default: () => ({ Api }) }\n"
                          "  })\n}\n"
                          "export function setupDb(): void {\n"
                          "  vi.mock(\"./db\", () => ({\n"
                          "    default: {\n"
                          "      coach: { findMany: (...a: unknown[]) => findMany(...(a as [])) },\n"
                          "      other: { findMany: (...a: unknown[]) => otherFindMany(...(a as [])) },\n"
                          "    },\n"
                          "  }))\n}\n"
                          "export const held = { helperLeave: () => helperLeave() }\n"};
    for (int i = 0; i < pad && n < EI_MF_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int fwd = store ? ei_calls_to_any_qn(store, lp.project, "setup", "joinFacility",
                                         "a.test.joinFacility")
                    : -2;
    int own = store ? ei_calls_to_any_qn(store, lp.project, "leaveFacility", "helperLeave",
                                         "a.test.helperLeave")
                    : -2;
    /* A local holder (`const Api = {...}` inside the factory) and a nested literal
     * (`default: { coach: {...} }`) name their arrows `module.key` too; a literal a
     * top-level variable holds names its arrow `module.held.helperLeave`, which keeps
     * its node and its own call. */
    int local = store ? ei_calls_to_any_qn(store, lp.project, "setupApi", "get", "a.test.get")
                      : -2;
    int nested = store ? ei_calls_to_any_qn(store, lp.project, "setupDb", "findMany",
                                            "a.test.findMany")
                       : -2;
    int nested2 = store ? ei_calls_to_any_qn(store, lp.project, "setupDb", "otherFindMany",
                                             "a.test.otherFindMany")
                        : -2;
    int held = store ? ei_calls_to_any_qn(store, lp.project, "helperLeave", "helperLeave",
                                          "a.test.helperLeave")
                     : -2;
    int ok = fwd == 1 && own == 1 && local == 1 && nested == 1 && nested2 == 1 && held == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts mock factory forward pad=%d] setup->joinFacility var=%d "
                "leaveFacility->helperLeave=%d setupApi->get local=%d setupDb->findMany "
                "nested=%d ->otherFindMany nested2=%d held.helperLeave->helperLeave held=%d "
                "(want 1 each)\n",
                pad, fwd, own, local, nested, nested2, held);
        if (store) {
            ei_dump_calls_from(store, lp.project, "setup");
            ei_dump_calls_from(store, lp.project, "joinFacility");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-02: forwarding arrow keeps its own node -> setup->joinFacility var=0, leaveFacility->helperLeave stays 1 (Docker cbm-v52)
// mutation-checked 2026-11-02: v52's call-arguments-only rule -> local=nested=nested2=0, var/own/held stay 1 (Docker cbm-v53)
TEST(ei_ts_mock_factory_forward_links_variable) {
    int sequential_ok = ei_ts_mock_factory_forward_case(0);
    int parallel_ok = ei_ts_mock_factory_forward_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A test harness's class (`static instances: Marker[]`, a listener field typed
 * `(() => void) | null` the class sets and never calls) read from another file:
 * `m.clickListener?.()` links to the field's Method, `Marker.instances[0].ping()` and
 * `m.items[0].ping()` reach Marker through the list fields' published type, and
 * `markers()[0]` through the unannotated `const markers = () => Marker.instances`'s
 * published list return. A field typed `string | null` stays a plain field. */
static int ei_ts_class_list_listener_case(int pad) {
    enum { EI_CL_BASE = 3, EI_CL_MAX = EI_CL_BASE + 64 };
    static char names[EI_CL_MAX][32];
    EILangFile f[EI_CL_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/harness.ts",
                          "export class Marker {\n"
                          "  static instances: Marker[] = []\n"
                          "  items: readonly Marker[] = []\n"
                          "  label: string | null = null\n"
                          "  clickListener: (() => void) | null = null\n"
                          "  constructor() {\n    Marker.instances.push(this)\n  }\n"
                          "  ping(): number {\n    return 1\n  }\n"
                          "  addListener(cb: () => void): void {\n    this.clickListener = cb\n  }\n"
                          "}\n"
                          "export const markers = () => Marker.instances\n"};
    f[n++] = (EILangFile){"src/use.test.ts",
                          "import { Marker, markers } from \"./harness\"\n"
                          "export function clickOne(m: Marker): void {\n  m.clickListener?.()\n}\n"
                          "export function pingStatic(): number {\n"
                          "  return Marker.instances[0].ping()\n}\n"
                          "export function pingItems(m: Marker): number {\n"
                          "  return m.items[0].ping()\n}\n"
                          "export function pingListed(): number {\n  return markers()[0].ping()\n}\n"
                          "export function clickListed(): void {\n"
                          "  markers()[0].clickListener?.()\n}\n"
                          "export function trimLabel(m: Marker): string | undefined {\n"
                          "  return m.label?.trim()\n}\n"};
    for (int i = 0; i < pad && n < EI_CL_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int click = store ? ei_calls_to_any_qn(store, lp.project, "clickOne", "clickListener",
                                           "harness.Marker.clickListener")
                      : -2;
    int stat = store ? ei_calls_to_any_qn(store, lp.project, "pingStatic", "ping",
                                          "harness.Marker.ping")
                     : -2;
    int items = store ? ei_calls_to_any_qn(store, lp.project, "pingItems", "ping",
                                           "harness.Marker.ping")
                      : -2;
    int listed = store ? ei_calls_to_any_qn(store, lp.project, "pingListed", "ping",
                                            "harness.Marker.ping")
                       : -2;
    int both = store ? ei_calls_to_any_qn(store, lp.project, "clickListed", "clickListener",
                                          "harness.Marker.clickListener")
                     : -2;
    int label = store ? ei_calls_to_any_qn(store, lp.project, "trimLabel", "label",
                                           "harness.Marker.label")
                      : -2;
    int ok = click == 1 && stat == 1 && items == 1 && listed == 1 && both == 1 && label == -1;
    if (!ok) {
        fprintf(stderr,
                "  [ts class list listener pad=%d] click=%d static=%d items=%d listed=%d "
                "both=%d (want 1 each); label=%d (want -1, no node)\n",
                pad, click, stat, items, listed, both, label);
        if (store) {
            ei_dump_calls_from(store, lp.project, "pingListed");
            ei_dump_calls_from(store, lp.project, "clickOne");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-02: nullable-function field no Method -> click=both=-1; list field unpublished -> static=items=0; list return unpublished -> listed=both=0 (Docker cbm-v54)
TEST(ei_ts_class_list_listener_links) {
    int sequential_ok = ei_ts_class_list_listener_case(0);
    int parallel_ok = ei_ts_class_list_listener_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A file-level variable declared with an inline object type owns its function
 * members: `for (const action of WRITES) action.call()` over `WRITES: Array<{ call:
 * () => T }>` (and `{...}[]`) links to `WRITES.call`, `nextConfig.redirects()` over
 * `x as { redirects: () => T }` to `nextConfig.redirects`. A typed literal's own
 * function (`DIRECT: { go(): number } = { go: () => 2 }`) keeps its node and link,
 * and an element's function keeps its own call. */
static int ei_ts_var_object_type_case(int pad) {
    enum { EI_VO_BASE = 4, EI_VO_MAX = EI_VO_BASE + 64 };
    static char names[EI_VO_MAX][32];
    EILangFile f[EI_VO_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/cfg.ts", "export default { redirects: async () => [\"a\"] }\n"};
    f[n++] = (EILangFile){"src/w.test.ts",
                          "async function doA(): Promise<number> {\n  return 1\n}\n"
                          "const WRITES: Array<{ name: string; call: () => Promise<unknown> }> = [\n"
                          "  { name: \"a\", call: () => doA() },\n]\n"
                          "const PAGES: { name: string; render: () => Promise<unknown> }[] = [\n"
                          "  { name: \"p\", render: () => doA() },\n]\n"
                          "const nextConfig = (await import(\"./cfg\")).default as {\n"
                          "  redirects: () => Promise<string[]>\n}\n"
                          "const DIRECT: { go: () => number } = { go: () => 2 }\n"
                          "export async function runAll(): Promise<void> {\n"
                          "  for (const action of WRITES) {\n    await action.call()\n  }\n}\n"
                          "export async function renderAll(): Promise<void> {\n"
                          "  for (const page of PAGES) {\n    await page.render()\n  }\n}\n"
                          "export async function redirectFor(): Promise<number> {\n"
                          "  return (await nextConfig.redirects()).length\n}\n"
                          "export function goDirect(): number {\n  return DIRECT.go()\n}\n"
                          "export const ROUTES: { path: string; load: () => Promise<number> }[] = [\n"
                          "  { path: \"/\", load: () => doA() },\n]\n"
                          "export async function loadAll(): Promise<void> {\n"
                          "  for (const route of ROUTES) {\n    await route.load()\n  }\n}\n"};
    f[n++] = (EILangFile){"src/use.ts",
                          "import { ROUTES } from './w.test'\n"
                          "export async function loadElsewhere(): Promise<void> {\n"
                          "  for (const entry of ROUTES) {\n    await entry.load()\n  }\n}\n"};
    for (int i = 0; i < pad && n < EI_VO_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int call = store ? ei_calls_to_any_qn(store, lp.project, "runAll", "call", "w.test.WRITES.call")
                     : -2;
    int render = store ? ei_calls_to_any_qn(store, lp.project, "renderAll", "render",
                                            "w.test.PAGES.render")
                       : -2;
    int redir = store ? ei_calls_to_any_qn(store, lp.project, "redirectFor", "redirects",
                                           "w.test.nextConfig.redirects")
                      : -2;
    int direct = store ? ei_calls_to_any_qn(store, lp.project, "goDirect", "go", "w.test.DIRECT.go")
                       : -2;
    int elem = store ? ei_calls_to_any_qn(store, lp.project, "call", "doA", "w.test.doA") : -2;
    int own = store ? ei_calls_to_any_qn(store, lp.project, "loadAll", "load", "w.test.ROUTES.load")
                    : -2;
    int away = store ? ei_calls_to_any_qn(store, lp.project, "loadElsewhere", "load",
                                          "w.test.ROUTES.load")
                     : -2;
    int ok = call == 1 && render == 1 && redir == 1 && direct == 1 && elem == 1 && own == 1 &&
             away == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts var object type pad=%d] runAll->WRITES.call=%d renderAll->PAGES.render=%d "
                "redirectFor->nextConfig.redirects=%d goDirect->DIRECT.go=%d "
                "WRITES.a.call->doA=%d exported loadAll->ROUTES.load=%d "
                "loadElsewhere->ROUTES.load=%d (want 1 each)\n",
                pad, call, render, redir, direct, elem, own, away);
        if (store) {
            ei_dump_calls_from(store, lp.project, "runAll");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-02: no Methods for a variable's inline type -> call=render=redir=-1; variable not typed as its owner -> call=render=0 (a cast is typed by its own text) (Docker cbm-v55/cbm-v55b)
// mutation-checked 2026-11-02: an exported inline-typed list keeps its raw list type -> loadAll=loadElsewhere=0, every other link 1 (Docker cbm-v57)
TEST(ei_ts_var_object_type_links) {
    int sequential_ok = ei_ts_var_object_type_case(0);
    int parallel_ok = ei_ts_var_object_type_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A renamed import of a Variable binds the Variable: `import { calcRR as uiRR }` of
 * `export const calcRR = tryRR` makes `uiRR(4)` link to `utils.calcRR`, the binding
 * the call names. The same import under its own name keeps its link, and a member
 * call through a renamed object (`cfg.isOn()` of `CONFIG as cfg`) keeps its held
 * function. */
static int ei_ts_renamed_variable_import_case(int pad) {
    enum { EI_RV_BASE = 4, EI_RV_MAX = EI_RV_BASE + 64 };
    static char names[EI_RV_MAX][32];
    EILangFile f[EI_RV_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/lib.ts",
                          "export function tryRR(n: number): number[] | null {\n"
                          "  return n > 3 ? [n] : null\n}\n"};
    f[n++] = (EILangFile){"src/utils.ts",
                          "import { tryRR } from './lib'\n"
                          "export const calcRR = tryRR\n"
                          "export const CONFIG = { isOn(): boolean { return true } }\n"};
    f[n++] = (EILangFile){"src/u.test.ts",
                          "import { calcRR as uiRR, CONFIG as cfg } from './utils'\n"
                          "import { calcRR } from './utils'\n"
                          "export function runA(): void {\n  uiRR(4)\n}\n"
                          "export function runB(): void {\n  calcRR(5)\n}\n"
                          "export function runC(): boolean {\n  return cfg.isOn()\n}\n"};
    for (int i = 0; i < pad && n < EI_RV_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int renamed = store ? ei_calls_to_any_qn(store, lp.project, "runA", "calcRR", "utils.calcRR")
                        : -2;
    int same = store ? ei_calls_to_any_qn(store, lp.project, "runB", "calcRR", "utils.calcRR")
                     : -2;
    int member = store ? ei_calls_to_any_qn(store, lp.project, "runC", "isOn", "utils.CONFIG.isOn")
                       : -2;
    int ok = renamed == 1 && same == 1 && member == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts renamed variable import pad=%d] runA->calcRR=%d runB->calcRR=%d "
                "runC->CONFIG.isOn=%d (want 1 each)\n",
                pad, renamed, same, member);
        if (store) {
            ei_dump_calls_from(store, lp.project, "runA");
            ei_dump_calls_from(store, lp.project, "runC");
        }
    }
    /* The quick refresh: only the importer is edited, so utils.calcRR is a
     * proxy and must still carry its "ts_alias" mark (cbm_delta_preseed). */
    if (pad == 0 && store) {
        cbm_store_close(store);
        store = NULL;
        ei_put_file(lp.tmpdir, "src/u.test.ts", "ab", "// edited\n");
        cbm_pipeline_incremental_test_reset_faults();
        cbm_pipeline_t *p = cbm_pipeline_new(lp.tmpdir, lp.dbpath, CBM_MODE_FULL);
        int rc = p ? cbm_pipeline_run(p) : -1;
        if (p) {
            cbm_pipeline_free(p);
        }
        cbm_incremental_route_t route = cbm_pipeline_incremental_test_last_route();
        store = cbm_store_open_path(lp.dbpath);
        int again = store ? ei_calls_to_any_qn(store, lp.project, "runA", "calcRR", "utils.calcRR")
                          : -2;
        int inc_ok = rc == 0 && route == CBM_INCREMENTAL_ROUTE_CLOSURE_REPAIR && again == 1;
        if (!inc_ok) {
            fprintf(stderr,
                    "  [ts renamed variable import, after refresh] rc=%d route=%d (want %d) "
                    "runA->calcRR=%d (want 1)\n",
                    rc, (int)route, (int)CBM_INCREMENTAL_ROUTE_CLOSURE_REPAIR, again);
        }
        ok = ok && inc_ok;
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-02: a renamed alias Variable keeps the module binding -> runA=0; the extractor never marks the alias -> runA=0; same-name and member links stay 1 (Docker cbm-v56b)
// mutation-checked 2026-11-02: the quick refresh's proxy rows drop the ts_alias mark -> after refresh runA=0, the full index stays 1 (Docker cbm-v57)
TEST(ei_ts_renamed_variable_import_links) {
    int sequential_ok = ei_ts_renamed_variable_import_case(0);
    int parallel_ok = ei_ts_renamed_variable_import_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A declared type read as TEXT whose generic argument holds an arrow:
 * `export const JOBS: Array<{ id: string; go: () => number }>`. The `>` of `=>`
 * closes no bracket, so the text parses as a list of the inline type, and
 * `job.go()` over it links to `JOBS.go` in its own file and in an importer. */
static int ei_ts_arrow_in_generic_case(int pad) {
    enum { EI_AG_BASE = 3, EI_AG_MAX = EI_AG_BASE + 64 };
    static char names[EI_AG_MAX][32];
    EILangFile f[EI_AG_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/jobs.ts",
                          "export const JOBS: Array<{ id: string; go: () => number }> = [\n"
                          "  { id: \"a\", go: () => 1 },\n]\n"
                          "export function runJobs(): void {\n"
                          "  for (const job of JOBS) {\n    job.go()\n  }\n}\n"};
    f[n++] = (EILangFile){"src/use.ts",
                          "import { JOBS } from './jobs'\n"
                          "export function runElsewhere(): void {\n"
                          "  for (const task of JOBS) {\n    task.go()\n  }\n}\n"};
    for (int i = 0; i < pad && n < EI_AG_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int own = store ? ei_calls_to_any_qn(store, lp.project, "runJobs", "go", "jobs.JOBS.go") : -2;
    int away =
        store ? ei_calls_to_any_qn(store, lp.project, "runElsewhere", "go", "jobs.JOBS.go") : -2;
    int ok = own == 1 && away == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts arrow in generic pad=%d] runJobs->JOBS.go=%d runElsewhere->JOBS.go=%d "
                "(want 1 each)\n",
                pad, own, away);
        if (store) {
            ei_dump_calls_from(store, lp.project, "runJobs");
            ei_dump_calls_from(store, lp.project, "runElsewhere");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-02: the generic <...> match counts the > of => again -> runJobs=runElsewhere=0 (Docker cbm-v58)
TEST(ei_ts_arrow_in_generic_links) {
    int sequential_ok = ei_ts_arrow_in_generic_case(0);
    int parallel_ok = ei_ts_arrow_in_generic_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A named import of a module VALUE whose type does not cross files
 * (`export const made = createLogger()`, `export const alias = base`) is not the
 * module: `made.info()` must not link to the module's own `function info()`. A
 * typed instance (`new Logger()`) still links to `Logger.info`, and a namespace
 * import (`import * as L`) still reaches the module's `info`. */
static int ei_ts_imported_value_not_module_case(int pad) {
    enum { EI_IV_BASE = 3, EI_IV_MAX = EI_IV_BASE + 64 };
    static char names[EI_IV_MAX][32];
    EILangFile f[EI_IV_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/log.ts",
                          "export class Logger {\n  info(m: string): string {\n    return m\n  }\n}\n"
                          "export function createLogger(): Logger {\n  return new Logger()\n}\n"
                          "export const typed = new Logger()\n"
                          "export const made = createLogger()\n"
                          "const base = new Logger()\n"
                          "export const alias = base\n"
                          "export function info(m: string): string {\n  return typed.info(m)\n}\n"};
    f[n++] = (EILangFile){"src/use.ts",
                          "import { typed, made, alias, made as again } from './log'\n"
                          "import * as L from './log'\n"
                          "export function useTyped(): void {\n  typed.info('a')\n}\n"
                          "export function useMade(): void {\n  made.info('b')\n}\n"
                          "export function useAlias(): void {\n  alias.info('c')\n}\n"
                          "export function useNs(): void {\n  L.info('d')\n}\n"
                          "export function useAgain(): void {\n  again.info('e')\n}\n"};
    for (int i = 0; i < pad && n < EI_IV_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int typed = store ? ei_calls_to_any_qn(store, lp.project, "useTyped", "info", "log.Logger.info")
                      : -2;
    int made = store ? ei_calls_to_any_qn(store, lp.project, "useMade", "info", "log.info") : -2;
    int alias = store ? ei_calls_to_any_qn(store, lp.project, "useAlias", "info", "log.info") : -2;
    int ns = store ? ei_calls_to_any_qn(store, lp.project, "useNs", "info", "log.info") : -2;
    int again =
        store ? ei_calls_to_any_qn(store, lp.project, "useAgain", "info", "log.info") : -2;
    int ok = typed == 1 && made == 0 && alias == 0 && ns == 1 && again == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts imported value not module pad=%d] useTyped->Logger.info=%d (want 1) "
                "useMade->log.info=%d useAlias->log.info=%d (want 0 each) useNs->log.info=%d "
                "(want 1) useAgain->log.info=%d (want 0)\n",
                pad, typed, made, alias, ns, again);
        if (store) {
            ei_dump_calls_from(store, lp.project, "useMade");
            ei_dump_calls_from(store, lp.project, "useAlias");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_ts_imported_value_not_module) {
    int sequential_ok = ei_ts_imported_value_not_module_case(0);
    int parallel_ok = ei_ts_imported_value_not_module_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A type alias's value reaches the members it names (index v60): `cp: CoreDeps` with
 * `type CoreDeps = Omit<Deps, "readTicket">` declared in ANOTHER file reaches
 * `Deps.merchantFor`; so does an intersection alias over it (`CoreDeps & {...}`), and
 * an intersection alias over a plain object alias in the caller's own file. A class
 * with a same-named method (`Other.merchantFor`) is never the target. */
static int ei_ts_alias_value_links_case(int pad) {
    enum { EI_AV_BASE = 3, EI_AV_MAX = EI_AV_BASE + 64 };
    static char names[EI_AV_MAX][32];
    EILangFile f[EI_AV_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/deps.ts",
                          "export type Deps = {\n"
                          "  readonly merchantFor: (id: string) => number;\n"
                          "  readonly readTicket: (id: string) => number;\n"
                          "};\n"
                          "export type CoreDeps = Omit<Deps, \"readTicket\">;\n"
                          "export class Other {\n  merchantFor(id: string): number {\n"
                          "    return id.length\n  }\n}\n"
                          "export class Svc {\n  private geo(z: string): number {\n"
                          "    return z.length\n  }\n}\n"
                          "export type WithGeo = Omit<Svc, \"geo\"> & { geo(z: string): number }\n"};
    f[n++] = (EILangFile){"src/use.ts",
                          "import { type Deps, type CoreDeps, type WithGeo } from './deps'\n"
                          "export function useGeo(w: WithGeo): number {\n  return w.geo('z')\n}\n"
                          "type QuickDeps = CoreDeps & { readonly own: (x: string) => number }\n"
                          "type LocalQ = Deps & { readonly own2: (x: string) => number }\n"
                          "export function useCore(cp: CoreDeps): number {\n"
                          "  return cp.merchantFor('a')\n}\n"
                          "export function useQuick(qp: QuickDeps): number {\n"
                          "  return qp.merchantFor('b')\n}\n"
                          "export function useLocal(lq: LocalQ): number {\n"
                          "  return lq.merchantFor('c')\n}\n"};
    for (int i = 0; i < pad && n < EI_AV_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    const char *want = "deps.Deps.merchantFor";
    int core = store ? ei_calls_to_any_qn(store, lp.project, "useCore", "merchantFor", want) : -2;
    int quick = store ? ei_calls_to_any_qn(store, lp.project, "useQuick", "merchantFor", want) : -2;
    int local = store ? ei_calls_to_any_qn(store, lp.project, "useLocal", "merchantFor", want) : -2;
    int wrong = 0;
    const char *callers[] = {"useCore", "useQuick", "useLocal"};
    for (int i = 0; store && i < 3; i++) {
        wrong += ei_calls_to_any_qn(store, lp.project, callers[i], "merchantFor",
                                    "deps.Other.merchantFor");
    }
    /* A one-part intersection is an embedding, not an alias: its own `geo` wins. */
    int geo = store ? ei_calls_to_any_qn(store, lp.project, "useGeo", "geo", "deps.WithGeo.geo") : -2;
    int priv = store ? ei_calls_to_any_qn(store, lp.project, "useGeo", "geo", "deps.Svc.geo") : -2;
    int ok = core == 1 && quick == 1 && local == 1 && wrong == 0 && geo == 1 && priv == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts alias value pad=%d] useCore=%d useQuick=%d useLocal=%d (want 1 each, "
                "->Deps.merchantFor) ->Other.merchantFor=%d (want 0) useGeo->WithGeo.geo=%d "
                "(want 1) ->Svc.geo=%d (want 0)\n",
                pad, core, quick, local, wrong, geo, priv);
        if (store) {
            ei_dump_calls_from(store, lp.project, "useGeo");
            ei_dump_calls_from(store, lp.project, "useCore");
            ei_dump_calls_from(store, lp.project, "useQuick");
            ei_dump_calls_from(store, lp.project, "useLocal");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-03: importer alias registration off -> useCore=0, useQuick=0;
// the one-part intersection read as an alias -> probe S23a/S23b (lsp_resolution_probe) unlinked
TEST(ei_ts_alias_value_links) {
    int sequential_ok = ei_ts_alias_value_links_case(0);
    int parallel_ok = ei_ts_alias_value_links_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A destructured name has its member's type (index v61): `for (const { guard } of
 * rows)` over a typed list, `rows.forEach(({ guard }) => ...)`, and a module list
 * written `[...] as const` (a SaaS app's guard table), read whole or destructured. A
 * class with a same-named method (`Other.verify`) is never the target. */
static int ei_ts_destructured_member_links_case(int pad) {
    enum { EI_DS_BASE = 3, EI_DS_MAX = EI_DS_BASE + 64 };
    static char names[EI_DS_MAX][32];
    EILangFile f[EI_DS_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/guard.ts",
                          "export interface Guard {\n  verify(s: string): number\n}\n"
                          "export interface Row {\n  guard: Guard\n  label: string\n}\n"
                          "export function makeGuard(): Guard {\n"
                          "  return { verify: (s: string) => s.length }\n}\n"
                          "export class Other {\n  verify(s: string): number {\n"
                          "    return s.length\n  }\n}\n"};
    f[n++] = (EILangFile){"src/use.ts",
                          "import { makeGuard, type Row } from './guard'\n"
                          "const ga = makeGuard()\n"
                          "const LIST = [{ flow: 'a', guard: ga }] as const\n"
                          "export function useForOf(rows: Row[]): void {\n"
                          "  for (const { guard } of rows) {\n    guard.verify('a')\n  }\n}\n"
                          "export function useEach(rows: Row[]): void {\n"
                          "  rows.forEach(({ guard }) => guard.verify('b'))\n}\n"
                          "export function useConst(): void {\n"
                          "  for (const e of LIST) {\n    e.guard.verify('c')\n  }\n}\n"
                          "export function useTable(): void {\n"
                          "  for (const { flow, guard: g } of LIST) {\n    g.verify(flow)\n  }\n}\n"};
    for (int i = 0; i < pad && n < EI_DS_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    const char *want = "guard.Guard.verify";
    const char *callers[] = {"useForOf", "useEach", "useConst", "useTable"};
    int got[4];
    int wrong = 0;
    for (int i = 0; i < 4; i++) {
        got[i] = store ? ei_calls_to_any_qn(store, lp.project, callers[i], "verify", want) : -2;
        if (store)
            wrong += ei_calls_to_any_qn(store, lp.project, callers[i], "verify", "guard.Other.verify");
    }
    int ok = got[0] == 1 && got[1] == 1 && got[2] == 1 && got[3] == 1 && wrong == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts destructured member pad=%d] useForOf=%d useEach=%d useConst=%d "
                "useTable=%d (want 1 each, ->Guard.verify) ->Other.verify=%d (want 0)\n",
                pad, got[0], got[1], got[2], got[3], wrong);
        for (int i = 0; store && i < 4; i++)
            ei_dump_calls_from(store, lp.project, callers[i]);
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-03: destructured for...of / callback param / as-const switched off -> red, useForOf=useTable=0, useEach=0, useConst=useTable=0 (each alone)
TEST(ei_ts_destructured_member_links) {
    int sequential_ok = ei_ts_destructured_member_links_case(0);
    int parallel_ok = ei_ts_destructured_member_links_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* An object-literal key whose value is a mock factory (`listen: jest.fn()`,
 * `close: vi.fn().mockReturnValue(1)`) is a node a call through the object reaches
 * (index v62), from another file and from its own; a key holding any other call
 * (`count: makeThing()`) has no node. */
static int ei_ts_mock_member_links_case(int pad) {
    enum { EI_MK_BASE = 3, EI_MK_MAX = EI_MK_BASE + 64 };
    static char names[EI_MK_MAX][32];
    EILangFile f[EI_MK_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/mock.ts",
                          "declare const jest: any\ndeclare const vi: any\n"
                          "function makeThing(): number {\n  return 1\n}\n"
                          "export const srv = {\n  listen: jest.fn(),\n"
                          "  close: vi.fn().mockReturnValue(1),\n  count: makeThing(),\n}\n"
                          "const local = {\n  ping: jest.fn(),\n}\n"
                          "export function runLocal(): void {\n  local.ping()\n}\n"};
    f[n++] = (EILangFile){"src/use.ts",
                          "import { srv } from './mock'\n"
                          "export function boot(): void {\n  srv.listen({ a: 1 })\n  srv.close()\n"
                          "  srv.count()\n}\n"};
    for (int i = 0; i < pad && n < EI_MK_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int listen =
        store ? ei_calls_to_any_qn(store, lp.project, "boot", "listen", "mock.srv.listen") : -2;
    int close = store ? ei_calls_to_any_qn(store, lp.project, "boot", "close", "mock.srv.close") : -2;
    int count = store ? ei_calls_to_any_qn(store, lp.project, "boot", "count", "mock.srv.count") : -2;
    int ping =
        store ? ei_calls_to_any_qn(store, lp.project, "runLocal", "ping", "mock.local.ping") : -2;
    int ok = listen == 1 && close == 1 && count == -1 && ping == 1;
    if (!ok) {
        fprintf(stderr,
                "  [ts mock member pad=%d] listen=%d close=%d ping=%d (want 1 each) "
                "count=%d (want -1, no node)\n",
                pad, listen, close, ping, count);
        if (store) {
            ei_dump_calls_from(store, lp.project, "boot");
            ei_dump_calls_from(store, lp.project, "runLocal");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-03: mock-key minting switched off -> red, listen=close=ping=-1; .mockX chain not a mock -> red, close=-1 only
TEST(ei_ts_mock_member_links) {
    int sequential_ok = ei_ts_mock_member_links_case(0);
    int parallel_ok = ei_ts_mock_member_links_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A cast to an IMPORTED class types its receiver (index v63): `(w as Waiter).waitFor()`
 * and `(u as unknown as Waiter).waitFor()` reach `Waiter.waitFor`, never a same-named
 * method of another class. */
static int ei_ts_cast_imported_type_case(int pad) {
    enum { EI_CA_BASE = 3, EI_CA_MAX = EI_CA_BASE + 64 };
    static char names[EI_CA_MAX][32];
    EILangFile f[EI_CA_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/lib.ts",
                          "export class Waiter {\n  waitFor(ids: string[]): number {\n"
                          "    return ids.length\n  }\n}\n"
                          "export class Other {\n  waitFor(ids: string[]): number {\n"
                          "    return 0\n  }\n}\n"};
    f[n++] = (EILangFile){"src/use.ts",
                          "import { Waiter } from './lib'\n"
                          "let w: Waiter | null = null\nlet u: unknown = null\n"
                          "export function castNull(): number {\n"
                          "  return (w as Waiter).waitFor(['a'])\n}\n"
                          "export function castTwice(): number {\n"
                          "  return (u as unknown as Waiter).waitFor(['b'])\n}\n"};
    for (int i = 0; i < pad && n < EI_CA_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    const char *callers[] = {"castNull", "castTwice"};
    int got[2];
    int wrong = 0;
    for (int i = 0; i < 2; i++) {
        got[i] = store ? ei_calls_to_any_qn(store, lp.project, callers[i], "waitFor",
                                            "lib.Waiter.waitFor")
                       : -2;
        if (store)
            wrong += ei_calls_to_any_qn(store, lp.project, callers[i], "waitFor",
                                        "lib.Other.waitFor");
    }
    int ok = got[0] == 1 && got[1] == 1 && wrong == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts cast imported type pad=%d] castNull=%d castTwice=%d (want 1 each) "
                "->Other.waitFor=%d (want 0)\n",
                pad, got[0], got[1], wrong);
        for (int i = 0; store && i < 2; i++)
            ei_dump_calls_from(store, lp.project, callers[i]);
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-03: cast type text-parsed to the current module again -> red, castNull=castTwice=0
TEST(ei_ts_cast_imported_type_links) {
    int sequential_ok = ei_ts_cast_imported_type_case(0);
    int parallel_ok = ei_ts_cast_imported_type_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* What a cast, a pattern or an alias says about a call, and what an opaque value does not:
 * `{...} satisfies T` keeps the literal's own type, `<T>x` reads T, `ns.T` is not a named
 * import's `T`, Omit/Pick keep only what they keep (in the file and across), an inline
 * override crosses files, every object part of an intersection counts, parentheses say
 * nothing, a loop's name ends with the loop, a nested pattern shadows the outer variable,
 * and a value that holds no object of functions (`mk() as any`, renamed, default) is never
 * the module's own same-named function, while `Object.freeze({ go() {} })` is that object.
 * A cast around a bare callee calls that name, and a parameter's name stays the parameter.
 * What the call returns and what its callback gets are the cast's, when the cast states it. */
typedef struct {
    const char *from, *name, *qn;
    int want;
} EITsLink;

static int ei_ts_shape_links_case(int pad) {
    enum { EI_TSS_BASE = 60, EI_TSS_MAX = EI_TSS_BASE + 64 };
    static char names[EI_TSS_MAX][32];
    EILangFile f[EI_TSS_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"};
    f[n++] = (EILangFile){"src/sf/h.ts",
        "export interface Handler {\n"
        "  run(): void;\n"
        "}\n"};
    f[n++] = (EILangFile){"src/sf/own.ts",
        "import { Handler } from \"./h\";\n"
        "const lit = { run() { return 1; } } satisfies Handler;\n"
        "const oth = { run() { return 2; } } satisfies Handler;\n"
        "export function sfOwn() { lit.run(); }\n"};
    f[n++] = (EILangFile){"src/aa/w.ts",
        "export class Waiter { waitFor() { return 1; } }\n"
        "export class Other { waitFor() { return 2; } }\n"};
    f[n++] = (EILangFile){"src/aa/t.ts",
        "import { Waiter, Other } from \"./w\";\n"
        "export function aaUnknown(u: unknown) { (<Waiter>u).waitFor(); }\n"
        "export function aaOther(o: Other) { (<Waiter>o).waitFor(); }\n"};
    f[n++] = (EILangFile){"src/ns/v1.ts",
        "export class Client { send() { return 1; } }\n"};
    f[n++] = (EILangFile){"src/ns/v2.ts",
        "export class Client { send() { return 2; } }\n"};
    f[n++] = (EILangFile){"src/ns/use.ts",
        "import * as v1 from \"./v1\";\n"
        "import { Client } from \"./v2\";\n"
        "export function nsCast(c: unknown) { (c as v1.Client).send(); }\n"
        "export function nsAnn(c: v1.Client) { c.send(); }\n"
        "export function nsBare(c: Client) { c.send(); }\n"};
    f[n++] = (EILangFile){"src/kf/t.ts",
        "export class A { run() { return 1; } keep() { return 1; } }\n"
        "export class B { run() { return 2; } }\n"
        "export class C { a() { return 1; } b() { return 1; } }\n"
        "export class D { b() { return 2; } }\n"
        "export type Mix = Omit<A, \"run\"> & B;\n"
        "export type Pk = Pick<C, \"a\"> & Pick<D, \"b\">;\n"
        "export function kfOwn(m: Mix, n: Pk) { m.run(); m.keep(); n.a(); n.b(); }\n"};
    f[n++] = (EILangFile){"src/kf/u.ts",
        "import { Mix, Pk } from \"./t\";\n"
        "export function kfCross(m: Mix, n: Pk) { m.run(); n.b(); }\n"};
    f[n++] = (EILangFile){"src/fc/a.ts",
        "export class Old { go() { return 1; } }\n"
        "export class New { go() { return 2; } }\n"
        "export interface Base { svc: Old; name: string }\n"
        "export type Deps = Omit<Base, \"svc\"> & { svc: New };\n"};
    f[n++] = (EILangFile){"src/fc/b.ts",
        "import { Deps } from \"./a\";\n"
        "export function fcCross(dc: Deps) { dc.svc.go(); }\n"};
    f[n++] = (EILangFile){"src/op/a.ts",
        "export class Old { go() { return 1; } }\n"
        "export class New { go() { return 2; } }\n"
        "export interface Base { svc: Old; name: string }\n"
        "export type Deps = Omit<Base, \"svc\"> & { extra: string } & { svc: New };\n"
        "export function opOwn(dx: Deps) { dx.svc.go(); }\n"};
    f[n++] = (EILangFile){"src/op/b.ts",
        "import { Deps } from \"./a\";\n"
        "export function opCross(dy: Deps) { dy.svc.go(); }\n"};
    f[n++] = (EILangFile){"src/pa/a.ts",
        "export class S { g() { return 1; } h() { return 1; } }\n"
        "export class T2 { g() { return 2; } }\n"
        "export type P = (Omit<S, \"g\"> & { g(): T2 });\n"};
    f[n++] = (EILangFile){"src/pa/b.ts",
        "import { P } from \"./a\";\n"
        "export function paCross(pp: P) { pp.g(); pp.h(); }\n"};
    f[n++] = (EILangFile){"src/cc/a.ts",
        "export function helper(n: number) { return n; }\n"
        "export function arg() { return 0; }\n"
        "export function post() { return 2; }\n"};
    f[n++] = (EILangFile){"src/cc/b.ts",
        "import { helper, arg } from \"./a\";\n"
        "const real = globalThis.setInterval;\n"
        "function local() { return 1; }\n"
        "export function ccName() { return (local as () => number)(); }\n"
        "export function ccSat() { return (local satisfies () => number)(); }\n"
        "export function ccImport() { return (helper as (n: number) => number)(1); }\n"
        "export function ccHeld() { return (real as (...a: unknown[]) => unknown)(1); }\n"
        "export async function ccDyn() {\n"
        "  const { post } = await import(\"./a\");\n"
        "  return (post as () => number)();\n"
        "}\n"
        "export function ccParam(arg: unknown) { return (arg as () => number)(); }\n"
        "export function ccShadow() { return arg(); }\n"
        "export function ccAngle() { return (<() => number>local)(); }\n"
        "export function ccBang() { return (local!)(); }\n"
        "export function ccDeep() { return ((((local as unknown) as () => number)!))(); }\n"
        "export async function ccDynAngle() {\n"
        "  const { post } = await import(\"./a\");\n"
        "  return (<() => number>post)();\n"
        "}\n"
        "export function ccParamBang(arg: () => number) { return (arg!)(); }\n"};
    f[n++] = (EILangFile){"src/cr/c.ts",
        "class A { go() { return 1; } }\n"
        "class B { go() { return 2; } }\n"
        "class Prov { pay() { return 1; } }\n"
        "class Other { pay() { return 2; } }\n"
        "type Named = () => B;\n"
        "function mk(): A { return new A(); }\n"
        "function run(cb: (o: Other) => void) { cb(new Other()); }\n"
        "const ports = { mk };\n"
        "export function crName() { return (mk as unknown as () => B)().go(); }\n"
        "export function crAngle() { return (<() => B><unknown>mk)().go(); }\n"
        "export function crMember() { return (ports.mk as unknown as () => B)().go(); }\n"
        "export function crParam(fn: any) { return (fn as () => B)().go(); }\n"
        "export function crAlias() { return (mk as unknown as Named)().go(); }\n"
        "export function crAny() { return (mk as any)().go(); }\n"
        "export function crSat() { return (mk satisfies () => A)().go(); }\n"
        "export function crCb() { (run as unknown as (cb: (p: Prov) => void) => void)((p) => p.pay()); }\n"};
    f[n++] = (EILangFile){"src/bi/m.ts",
        "export function fn() { return 1; }\n"
        "export function dynFn() { return 2; }\n"};
    f[n++] = (EILangFile){"src/bi/t.ts",
        "function first() { return 1; }\n"
        "function second() { return 2; }\n"
        "function helper() { return 3; }\n"
        "const rows = [{ run: first }, { run: second }];\n"
        "const held = { go: first };\n"
        "const list = [first, second];\n"
        "let cfg = { h: { go: first } };\n"
        "export function biSet() { cfg = { h: { go: second } }; }\n"
        "export function biOuter() { cfg.h.go(); }\n"
        "export function biIdx() { const f1 = rows[1].run; f1(); }\n"
        "export function biIdxPat() { const { run } = rows[1]; run(); }\n"
        "export function biIdxFn() { const f2 = list[1]; f2(); }\n"
        "export function biLet() { let f3 = held.go; f3 = second; f3(); }\n"
        "export function biWhole() { let o4 = { go: first }; o4 = { go: second }; const g4 = o4.go; g4(); }\n"
        "export function biPat() { let o5 = { go: first }; o5 = { go: second }; const { go } = o5; go(); }\n"
        "export async function biDyn() { let { dynFn: f6 } = await import(\"./m\"); f6 = second; f6(); }\n"
        "export function biAlias() { const r7 = rows[1]; r7.run(); }\n"
        "export function biHole() { const [, s8] = rows; s8.run(); }\n"
        "export function biRight() { const f9 = held.go; f9(); }\n"
        "export function biFirst() { const r10 = rows[0]; r10.run(); }\n"
        "export function biZeroPat() { const [s11] = rows; s11.run(); }\n"
        "export function biShadow() { const helper = second; helper(); }\n"
        "export function biShadowCast() { const helper = second; (helper as any)(); }\n"
        "export function biOwn() { return helper(); }\n"
        "const top = () => 1;\n"
        "export function biRoot() { return top(); }\n"
        "export function biNearConst() { const near = () => 1; return near(); }\n"
        "const pool = [1, 2];\n"
        "export function biLocalArrow() { const pool = (k: number) => k; return pool(2); }\n"};
    f[n++] = (EILangFile){"src/bi/s.ts",
        "export async function biLoader() {\n"
        "  const { fn } = await import(\"./m\");\n"
        "  function biInner() { function fn() { return 9; } return fn(); }\n"
        "  function biSees() { return fn(); }\n"
        "  return biInner() + biSees();\n"
        "}\n"};
    f[n++] = (EILangFile){"src/ga/p.ts",
        "import { call, useMutation, userApi, useRef } from \"some-pkg\";\n"
        "const t = {};\n"
        "export const prox = new Proxy(t, { get() { return 1; } });\n"
        "export const lazy = new Proxy({}, { set() { return true; } });\n"
        "export const kept = new Proxy({ stay() { return 1; } }, {});\n"
        "export async function gaOpaque() { const r = await call(); return r.get(); }\n"
        "export function gaMut() { const m = useMutation<string>({ reset() { return 1; } }); return m.reset(); }\n"
        "export function gaUser() { const u = userApi<string>({ list() { return 1; } }); return u.list(); }\n"
        "export function gaRef() { const v = useRef<string>({ tick() { return 1; } }); return v.tick(); }\n"};
    f[n++] = (EILangFile){"src/ga/u.ts",
        "import { lazy, kept } from \"./p\";\n"
        "export function gaLazy() { lazy.set(); }\n"
        "export function gaKept() { kept.stay(); }\n"};
    f[n++] = (EILangFile){"src/bp/r.ts",
        "function first() { return 1; }\n"
        "function second() { return 2; }\n"
        "const dot = { go1: first };\n"
        "dot.go1 = second;\n"
        "export function bpDot() { return dot.go1(); }\n"
        "const sub = { go2: first };\n"
        "sub[\"go2\"] = second;\n"
        "export function bpSub() { return sub.go2(); }\n"
        "const asg = { go3: first };\n"
        "Object.assign(asg, { go3: second });\n"
        "export function bpAsg() { return asg.go3(); }\n"
        "const cmp = { go4: first };\n"
        "declare const nm: \"go4\";\n"
        "cmp[nm] = second;\n"
        "export function bpCmp() { return cmp.go4(); }\n"
        "const cst = { go5: first };\n"
        "(cst as any).go5 = second;\n"
        "export function bpCast() { return cst.go5(); }\n"
        "const keep = { go6: first, go7: second };\n"
        "keep.go7 = first;\n"
        "export function bpKeep() { return keep.go6(); }\n"
        "const nested = { h: { go8: first } };\n"
        "Object.assign(nested, { h: { go8: second } });\n"
        "export function bpNest() { return nested.h.go8(); }\n"
        "export function bpLocal() { const o2 = { go9: first }; o2[\"go9\"] = second; return o2.go9(); }\n"
        "export function bpBare() { Object.assign(first, { tag: 1 }); return first(); }\n"
        "const bang = { go10: first };\n"
        "bang!.go10 = second;\n"
        "export function bpBang() { return bang.go10(); }\n"
        "const bang2 = { go11: first };\n"
        "Object.assign(bang2!, { go11: second });\n"
        "export function bpBangAsg() { return bang2.go11(); }\n"
        "const bang3 = { go12: first };\n"
        "bang3![\"go12\"] = second;\n"
        "export function bpBangSub() { return bang3.go12(); }\n"
        "const mix1 = { hs: { go13: first } };\n"
        "export function bpMixA() { mix1.hs.go13 = second; return mix1[\"hs\"].go13(); }\n"
        "const mix2 = { hs: { go14: first } };\n"
        "export function bpMixB() { mix2[\"hs\"].go14 = second; return mix2.hs.go14(); }\n"
        "const mix3 = { hs: { go15: first } };\n"
        "mix3[\"hs\"][\"go15\"] = second;\n"
        "export function bpMixC() { return mix3.hs.go15(); }\n"
        "const mix4 = { hs: { go16: first } };\n"
        "export function bpMixKeep() { return mix4[\"hs\"].go16(); }\n"};
    f[n++] = (EILangFile){"src/sm/r.ts",
        "function smStart() { return 0; }\n"
        "function smOther() { return 1; }\n"
        "export function smMake() { return { smStart() { smOther(); return smStart(); } }; }\n"
        "function smOther2() { return 2; }\n"
        "export function smMake2() { return { smOwn() { smOther2(); } }; }\n"};
    f[n++] = (EILangFile){"src/sm/j.js",
        "function smJHelp() { return 1; }\n"
        "export function smJMake(smJHelp) { return { smJGo() { smJHelp(); } }; }\n"
        "function smJStart() { return 0; }\n"
        "function smJOther() { return 1; }\n"
        "export function smJMake2() { return { smJStart() { smJOther(); return smJStart(); } }; }\n"
        "function smJOwnCallee() { return 3; }\n"
        "export function smJMake3() { return { smJOwn() { smJOwnCallee(); } }; }\n"};
    f[n++] = (EILangFile){"src/sk/s.ts", "export class Svc14 { hRun() { return 1; } }\n"};
    f[n++] = (EILangFile){"src/sk/h.ts",
        "import { Svc14 } from \"./s\";\n"
        "function hStart() { return 0; }\n"
        "const svc = new Svc14();\n"
        "const hapi = { hStart() { return svc.hRun(); }, hGo() { return svc.hRun(); } };\n"
        "export default hapi;\n"};
    f[n++] = (EILangFile){"src/sk/q.ts",
        "import { Svc14 } from \"./s\";\n"
        "function qStart() { return 0; }\n"
        "const qsvc = new Svc14();\n"
        "interface qapi { x: number }\n"
        "const qapi = { qStart() { return qsvc.hRun(); } };\n"
        "export function qUse() { return qapi; }\n"};
    f[n++] = (EILangFile){"src/sk/o.ts",
        "import { Svc14 } from \"./s\";\n"
        "function oStart() { return 0; }\n"
        "const osvc = new Svc14();\n"
        "const oapi = { oStart: () => osvc.hRun() };\n"
        "export default oapi;\n"};
    f[n++] = (EILangFile){"src/sk/d.ts",
        "function dFirst() { return 1; }\n"
        "function dSecond() { return 2; }\n"
        "const dcfg = { hs: { go: dFirst } };\n"
        "dcfg!.hs.go = dSecond;\n"
        "export function dBang() { return dcfg.hs.go(); }\n"
        "const ecfg = { hs: { go: dFirst } };\n"
        "(ecfg as any).hs.go = dSecond;\n"
        "export function dCast() { return ecfg.hs.go(); }\n"
        "const gcfg = { hs: { go: dFirst } };\n"
        "export function dKeep() { return gcfg.hs.go(); }\n"
        "const nrows = [{ run: dFirst }];\n"
        "for (let i = 0; i < nrows.length; i++) nrows[i].run = dSecond;\n"
        "export function nRows() { return nrows[0].run(); }\n"
        "const kk: string = \"hs\";\n"
        "const kcfg = { hs: { go: dFirst } };\n"
        "kcfg[kk].go = dSecond;\n"
        "export function nComputed() { return kcfg.hs.go(); }\n"
        "const scfg = { hs: { go: dFirst } };\n"
        "scfg[kk][\"go\"] = dSecond;\n"
        "export function nComputedSub() { return scfg.hs.go(); }\n"
        "const krows = [{ run: dFirst }];\n"
        "export function nKeep() { return krows[0].run(); }\n"};
    f[n++] = (EILangFile){"src/bp/real.ts",
        "export function fn() { return 1; }\n"};
    f[n++] = (EILangFile){"src/bp/bar.ts",
        "export { fn } from \"./real\";\n"};
    f[n++] = (EILangFile){"src/bp/st.ts",
        "export function fn() { return 2; }\n"
        "export function nope() { return 3; }\n"};
    f[n++] = (EILangFile){"src/bp/d.ts",
        "import * as m from \"./st\";\n"
        "export async function bpDyn() { const m = await import(\"./bar\"); return m.fn(); }\n"
        "export async function bpMiss() { const m = await import(\"./bar\"); return m.nope(); }\n"
        "export function bpStatic() { return m.fn(); }\n"};
    f[n++] = (EILangFile){"src/cr/C.cs",
        "using System;\n"
        "class CsT {\n"
        "  void csF() {}\n"
        "  void csG(object csF) { (csF as Action)(); }\n"
        "}\n"};
    f[n++] = (EILangFile){"src/fs/m.ts",
        "export class A { verify() { return 1; } }\n"
        "export class C { verify() { return 3; } }\n"
        "export interface Row { guard: A }\n"
        "const guard = new C();\n"
        "export function fsAfter(rows: Row[]) { for (const { guard } of rows) { } guard.verify(); }\n"
        "export function fsInside(rows: Row[]) { for (const { guard } of rows) { guard.verify(); } }\n"};
    f[n++] = (EILangFile){"src/np/m.ts",
        "export class A { verify() { return 1; } }\n"
        "export class C { verify() { return 3; } }\n"
        "export interface Row { guard: A }\n"
        "export interface Wrap { inner: Row }\n"
        "const guard = new C();\n"
        "declare const lib: any;\n"
        "export function npCb(rows: Wrap[]) { rows.forEach(({ inner: { guard } }) => { guard.verify(); }); }\n"
        "export function npFor(rows: Wrap[]) { for (const { inner: { guard } } of rows) { guard.verify(); } }\n"
        "export function npParam({ ctx: { guard } }) { guard.verify(); }\n"
        "export function npDecl() { const { ctx: { guard } } = lib.get(); guard.verify(); }\n"
        "export function npArrParam([{ guard }]) { guard.verify(); }\n"
        "export function npArrDecl() { const [{ guard }] = lib.get(); guard.verify(); }\n"
        "export function npForArr() { for (const [k, guard] of lib.rows()) { guard.verify(); } }\n"};
    f[n++] = (EILangFile){"src/mr/db.ts",
        "export class Pri { query() { return 1; } }\n"
        "export class Rep { query() { return 2; } }\n"
        "export class Only { run() { return 3; } }\n"
        "export const primary: Pri = new Pri();\n"
        "export const replica: Rep = new Rep();\n"
        "export const solo: Only = new Only();\n"
        "export function mk(): Pri { return new Pri(); }\n"
        "export function made(): Rep { return new Rep(); }\n"};
    f[n++] = (EILangFile){"src/mr/u.ts",
        "import { primary as replica, solo as alone } from \"./db\";\n"
        "export function mrWrong() { replica.query(); }\n"
        "export function mrMiss() { alone.run(); }\n"};
    f[n++] = (EILangFile){"src/mr/own.ts",
        "import { mk as made } from \"./db\";\n"
        "export const inst: ReturnType<typeof made> = made();\n"
        "export function mrRet() { inst.query(); }\n"};
    f[n++] = (EILangFile){"src/ov/log.ts",
        "class Logger { info() { return 1; } }\n"
        "function createLogger() { return new Logger(); }\n"
        "export function info() { return 2; }\n"
        "export const a1 = createLogger() as any;\n"
        "export const a2 = (createLogger());\n"
        "export const a3 = createLogger()!;\n"
        "export const a4 = true ? createLogger() : createLogger();\n"};
    f[n++] = (EILangFile){"src/ov/m.ts",
        "export const Frozen = Object.freeze({ go() { return 1; } });\n"
        "export const Assigned = Object.assign({}, { walk() { return 3; } });\n"};
    f[n++] = (EILangFile){"src/ov/use.ts",
        "import { a1, a2, a3, a4 } from \"./log\";\n"
        "import { Frozen, Assigned } from \"./m\";\n"
        "export function ovCast() { a1.info(); }\n"
        "export function ovParen() { a2.info(); }\n"
        "export function ovBang() { a3.info(); }\n"
        "export function ovTern() { a4.info(); }\n"
        "export function ovFrozen() { Frozen.go(); }\n"
        "export function ovAssigned() { Assigned.walk(); }\n"};
    f[n++] = (EILangFile){"src/on/log.ts",
        "class Logger { info() { return 1; } }\n"
        "function createLogger() { return new Logger(); }\n"
        "export function info() { return 2; }\n"
        "const inner = createLogger();\n"
        "export { inner as a5 };\n"};
    f[n++] = (EILangFile){"src/on/dflt.ts",
        "class L2 { info() { return 1; } }\n"
        "function make() { return new L2(); }\n"
        "const lg = make();\n"
        "export function info() { return 3; }\n"
        "export default lg;\n"};
    f[n++] = (EILangFile){"src/on/use.ts",
        "import { a5 } from \"./log\";\n"
        "import d from \"./dflt\";\n"
        "export function onRenamed() { a5.info(); }\n"
        "export function onDefault() { d.info(); }\n"};
    f[n++] = (EILangFile){"src/sx/m.ts",
        "class Formatter { format() { return 1; } }\n"
        "export const fm = new Formatter();\n"};
    f[n++] = (EILangFile){"src/sx/a.ts",
        "const base = { run() { return 2; } };\n"
        "export const Alias = base;\n"};
    f[n++] = (EILangFile){"src/sx/u.ts",
        "import { fm } from \"./m\";\n"
        "import { Alias } from \"./a\";\n"
        "export function sxClass() { fm.format(); }\n"
        "export function sxAlias() { Alias.run(); }\n"};
    f[n++] = (EILangFile){"src/qn/a.ts",
        "export class Response { send() { return 1; } }\n"
        "export type Res = Response;\n"};
    f[n++] = (EILangFile){"src/qn/b.ts",
        "import { Res } from \"./a\";\n"
        "export function qnCross(rr: Res) { rr.send(); }\n"};
    for (int i = 0; i < pad && n < EI_TSS_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    static const EITsLink rows[] = {
        {"sfOwn", "run", "sf.own.lit.run", 1},
        {"sfOwn", "run", "sf.own.oth.run", 0},
        {"sfOwn", "run", "sf.h.Handler.run", 0},
        {"aaUnknown", "waitFor", "aa.w.Waiter.waitFor", 1},
        {"aaOther", "waitFor", "aa.w.Waiter.waitFor", 1},
        {"aaOther", "waitFor", "aa.w.Other.waitFor", 0},
        {"nsCast", "send", "ns.v1.Client.send", 1},
        {"nsCast", "send", "ns.v2.Client.send", 0},
        {"nsAnn", "send", "ns.v1.Client.send", 1},
        {"nsAnn", "send", "ns.v2.Client.send", 0},
        {"nsBare", "send", "ns.v2.Client.send", 1},
        {"nsBare", "send", "ns.v1.Client.send", 0},
        {"kfOwn", "run", "kf.t.B.run", 1},
        {"kfOwn", "run", "kf.t.A.run", 0},
        {"kfOwn", "keep", "kf.t.A.keep", 1},
        {"kfOwn", "a", "kf.t.C.a", 1},
        {"kfOwn", "b", "kf.t.D.b", 1},
        {"kfOwn", "b", "kf.t.C.b", 0},
        {"kfCross", "run", "kf.t.B.run", 1},
        {"kfCross", "run", "kf.t.A.run", 0},
        {"kfCross", "b", "kf.t.D.b", 1},
        {"kfCross", "b", "kf.t.C.b", 0},
        {"fcCross", "go", "fc.a.New.go", 1},
        {"fcCross", "go", "fc.a.Old.go", 0},
        {"opOwn", "go", "op.a.New.go", 1},
        {"opOwn", "go", "op.a.Old.go", 0},
        {"opCross", "go", "op.a.New.go", 1},
        {"opCross", "go", "op.a.Old.go", 0},
        {"paCross", "g", "pa.a.P.g", 1},
        {"paCross", "g", "pa.a.S.g", 0},
        {"paCross", "h", "pa.a.S.h", 1},
        {"mrWrong", "query", "mr.db.Pri.query", 1},
        {"mrWrong", "query", "mr.db.Rep.query", 0},
        {"mrMiss", "run", "mr.db.Only.run", 1},
        {"mrRet", "query", "mr.db.Pri.query", 1},
        {"mrRet", "query", "mr.db.Rep.query", 0},
        {"fsAfter", "verify", "fs.m.C.verify", 1},
        {"fsAfter", "verify", "fs.m.A.verify", 0},
        {"fsInside", "verify", "fs.m.A.verify", 1},
        {"fsInside", "verify", "fs.m.C.verify", 0},
        {"npCb", "verify", "np.m.A.verify", 1},
        {"npCb", "verify", "np.m.C.verify", 0},
        {"npFor", "verify", "np.m.A.verify", 1},
        {"npFor", "verify", "np.m.C.verify", 0},
        {"npParam", "verify", "np.m.C.verify", 0},
        {"npDecl", "verify", "np.m.C.verify", 0},
        {"npArrParam", "verify", "np.m.C.verify", 0},
        {"npArrDecl", "verify", "np.m.C.verify", 0},
        {"npForArr", "verify", "np.m.C.verify", 0},
        {"ovCast", "info", "ov.log.info", 0},
        {"ovParen", "info", "ov.log.info", 0},
        {"ovBang", "info", "ov.log.info", 0},
        {"ovTern", "info", "ov.log.info", 0},
        {"ovFrozen", "go", "ov.m.go", 1},
        {"ovAssigned", "walk", "ov.m.walk", 1},
        {"onRenamed", "info", "on.log.info", 0},
        {"onDefault", "info", "on.dflt.info", 0},
        {"sxClass", "format", "sx.m.Formatter.format", 1},
        {"sxAlias", "run", "sx.a.base.run", 1},
        {"qnCross", "send", "qn.a.Response.send", 1},
        {"ccName", "local", "cc.b.local", 1},
        {"ccSat", "local", "cc.b.local", 1},
        {"ccImport", "helper", "cc.a.helper", 1},
        {"ccHeld", "real", "cc.b.real", 1},
        {"ccDyn", "post", "cc.a.post", 1},
        {"ccParam", "arg", "cc.a.arg", 0},
        {"ccShadow", "arg", "cc.a.arg", 1},
        {"ccAngle", "local", "cc.b.local", 1},
        {"ccBang", "local", "cc.b.local", 1},
        {"ccDeep", "local", "cc.b.local", 1},
        {"ccDynAngle", "post", "cc.a.post", 1},
        {"ccParamBang", "arg", "cc.a.arg", 0},
        {"crName", "mk", "cr.c.mk", 1},
        {"crName", "go", "cr.c.B.go", 1},
        {"crName", "go", "cr.c.A.go", 0},
        {"crAngle", "go", "cr.c.B.go", 1},
        {"crAngle", "go", "cr.c.A.go", 0},
        {"crMember", "go", "cr.c.B.go", 1},
        {"crMember", "go", "cr.c.A.go", 0},
        {"crParam", "go", "cr.c.B.go", 1},
        {"crAlias", "go", "cr.c.A.go", 0},
        {"crAny", "go", "cr.c.A.go", 1},
        {"crSat", "go", "cr.c.A.go", 1},
        {"crCb", "pay", "cr.c.Prov.pay", 1},
        {"crCb", "pay", "cr.c.Other.pay", 0},
        {"csG", "csF", "CsT.csF", 0},
        {"biOuter", "first", "bi.t.first", 0},
        {"biIdx", "first", "bi.t.first", 0},
        {"biIdxPat", "first", "bi.t.first", 0},
        {"biIdxFn", "first", "bi.t.first", 0},
        {"biLet", "first", "bi.t.first", 0},
        {"biWhole", "first", "bi.t.first", 0},
        {"biPat", "first", "bi.t.first", 0},
        {"biDyn", "dynFn", "bi.m.dynFn", 0},
        {"biAlias", "first", "bi.t.first", 0},
        {"biHole", "first", "bi.t.first", 0},
        {"biRight", "first", "bi.t.first", 1},
        {"biFirst", "first", "bi.t.first", 1},
        {"biZeroPat", "first", "bi.t.first", 1},
        {"biShadow", "helper", "bi.t.helper", 0},
        {"biShadowCast", "helper", "bi.t.helper", 0},
        {"biOwn", "helper", "bi.t.helper", 1},
        {"biRoot", "top", "bi.t.top", 1},
        {"biNearConst", "near", "bi.t.near", 1},
        {"biLocalArrow", "pool", "bi.t.pool", 1},
        {"gaOpaque", "get", "ga.p.get", 0},
        {"gaMut", "reset", "ga.p.reset", 0},
        {"gaUser", "list", "ga.p.list", 0},
        {"gaRef", "tick", "ga.p.tick", 1},
        {"gaLazy", "set", "ga.p.set", 0},
        {"gaKept", "stay", "ga.p.stay", 1},
        {"bpDot", "first", "bp.r.first", 0},
        {"bpSub", "first", "bp.r.first", 0},
        {"bpAsg", "first", "bp.r.first", 0},
        {"bpCmp", "first", "bp.r.first", 0},
        {"bpCast", "first", "bp.r.first", 0},
        {"bpKeep", "first", "bp.r.first", 1},
        {"bpNest", "first", "bp.r.first", 0},
        {"bpLocal", "first", "bp.r.first", 0},
        {"bpBare", "first", "bp.r.first", 1},
        {"bpBang", "first", "bp.r.first", 0},
        {"bpBangAsg", "first", "bp.r.first", 0},
        {"bpBangSub", "first", "bp.r.first", 0},
        {"bpMixA", "first", "bp.r.first", 0},
        {"bpMixB", "first", "bp.r.first", 0},
        {"bpMixC", "first", "bp.r.first", 0},
        {"bpMixKeep", "first", "bp.r.first", 1},
        {"smMake", "smOther", "sm.r.smOther", 1},
        {"smStart", "smOther", "sm.r.smOther", 0},
        {"smOwn", "smOther2", "sm.r.smOther2", 1},
        {"smJGo", "smJHelp", "sm.j.smJHelp", 0},
        {"smJMake", "smJHelp", "sm.j.smJHelp", 0},
        {"smJMake2", "smJOther", "sm.j.smJOther", 1},
        {"smJStart", "smJOther", "sm.j.smJOther", 0},
        {"smJOwn", "smJOwnCallee", "sm.j.smJOwnCallee", 1},
        {"hGo", "hRun", "sk.s.Svc14.hRun", 1},
        {"src/sk/h.ts", "hRun", "sk.s.Svc14.hRun", 1},
        {"hStart", "hRun", "sk.s.Svc14.hRun", 0},
        {"src/sk/q.ts", "hRun", "sk.s.Svc14.hRun", 1},
        {"src/sk/o.ts", "hRun", "sk.s.Svc14.hRun", 1},
        {"dBang", "dFirst", "sk.d.dFirst", 0},
        {"dCast", "dFirst", "sk.d.dFirst", 0},
        {"dKeep", "dFirst", "sk.d.dFirst", 1},
        {"nRows", "dFirst", "sk.d.dFirst", 0},
        {"nComputed", "dFirst", "sk.d.dFirst", 0},
        {"nComputedSub", "dFirst", "sk.d.dFirst", 0},
        {"nKeep", "dFirst", "sk.d.dFirst", 1},
        {"bpDyn", "fn", "bp.real.fn", 1},
        {"bpDyn", "fn", "bp.st.fn", 0},
        {"bpMiss", "nope", "bp.st.nope", 0},
        {"bpStatic", "fn", "bp.st.fn", 1},
        {"biInner", "fn", "bi.s.fn", 1},
        {"biInner", "fn", "bi.m.fn", 0},
        {"biSees", "fn", "bi.m.fn", 1},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int ok = store != NULL;
    for (size_t i = 0; store && i < sizeof(rows) / sizeof(rows[0]); i++) {
        int got = ei_calls_to_any_qn(store, lp.project, rows[i].from, rows[i].name, rows[i].qn);
        if (rows[i].want ? got < 1 : got > 0) {
            fprintf(stderr, "  [ts shape links pad=%d] %s->%s=%d (want %d)\n", pad, rows[i].from,
                    rows[i].qn, got, rows[i].want);
            ok = 0;
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_ts_shape_links) {
    int sequential_ok = ei_ts_shape_links_case(0);
    int parallel_ok = ei_ts_shape_links_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}
/* A replaced holder read by another spelling: an alias, a destructure, a list
 * element, a string key and `?.` each refuse the function the literal held, like the dotted
 * chain; an unreplaced holder keeps it. A nested function or class nearer than an
 * `await import` name wins at a JSX tag and `new` as at a bare call, at the top
 * level too; a reassigned name names nothing at `new`; a for-of binding beats a nested
 * function. */
static int ei_ts_held_shadow_case(int pad) {
    enum { EI_HS_BASE = 6, EI_HS_MAX = EI_HS_BASE + 64 };
    static char names[EI_HS_MAX][32];
    EILangFile f[EI_HS_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/bh/r.ts",
        "function first() { return 1; }\n"
        "function second() { return 2; }\n"
        "let cfg2 = { hs: { go: first } };\n"
        "export function bhSet() { cfg2 = { hs: { go: second } }; }\n"
        "export function bhDestr() { const { hs } = cfg2; hs.go(); }\n"
        "export function bhAlias() { const h1 = cfg2.hs; h1.go(); }\n"
        "export function bhOpt() { cfg2?.hs.go(); }\n"
        "let rows2 = [{ run: first }];\n"
        "export function bhSetRows() { rows2 = [{ run: second }]; }\n"
        "export function bhRow() { rows2[0].run(); }\n"
        "export function bhRowAlias() { const r1 = rows2[0]; r1.run(); }\n"
        "const rows3 = [{ run: first }];\n"
        "rows3[0] = { run: second };\n"
        "export function bhRowW() { rows3[0].run(); }\n"
        "const so = { go: first };\n"
        "so.go = second;\n"
        "export function bhStr() { const f1 = so[\"go\"]; f1(); }\n"
        "const keep2 = { go: first, hs: { go: first } };\n"
        "export function bhKeep() { const { go } = keep2; go(); }\n"
        "export function bhKeepStr() { const f2 = keep2[\"go\"]; f2(); }\n"
        "export function bhKeepAlias() { const h2 = keep2.hs; h2.go(); }\n"
        "const rows4 = [{ run: first }];\n"
        "export function bhKeepRow() { rows4[0].run(); }\n"};
    f[n++] = (EILangFile){"src/nj/m.tsx",
        "export function Chart() { return null; }\n"
        "export class Svc { ping() { return 1; } }\n"};
    f[n++] = (EILangFile){"src/nj/x.ts",
        "export class Other { ping() { return 3; } }\n"};
    f[n++] = (EILangFile){"src/nj/u.tsx",
        "import { Other } from \"./x\";\n"
        "export async function njPage() {\n"
        "  const { Chart, Svc } = await import(\"./m\");\n"
        "  function njInner() {\n"
        "    function Chart() { return null; }\n"
        "    return <Chart />;\n"
        "  }\n"
        "  function njMk() {\n"
        "    class Svc { ping() { return 4; } }\n"
        "    return new Svc();\n"
        "  }\n"
        "  function njSees() { return <Chart />; }\n"
        "  function njNew() { return new Svc(); }\n"
        "  return [njInner, njMk, njSees, njNew];\n"
        "}\n"
        "export async function njRe() {\n"
        "  let { Svc: S2 } = await import(\"./m\");\n"
        "  S2 = Other;\n"
        "  return new S2();\n"
        "}\n"
        "export function njFor(list: Array<() => void>) {\n"
        "  function run() { return 1; }\n"
        "  for (const run of list) run();\n"
        "}\n"
        "export function njOwn() {\n"
        "  function run2() { return 1; }\n"
        "  return run2();\n"
        "}\n"};
    f[n++] = (EILangFile){"src/nk/top.tsx",
        "const { Chart: Ch, Svc: Sv } = await import(\"../nj/m\");\n"
        "export function nkInner() {\n"
        "  function Ch() { return null; }\n"
        "  return <Ch />;\n"
        "}\n"
        "export function nkSees() { return <Ch />; }\n"
        "export function nkCall() { function Ch() { return 2; } return Ch(); }\n"};
    for (int i = 0; i < pad && n < EI_HS_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    static const EITsLink rows[] = {
        {"bhDestr", "first", "bh.r.first", 0},
        {"bhAlias", "first", "bh.r.first", 0},
        {"bhOpt", "first", "bh.r.first", 0},
        {"bhRow", "first", "bh.r.first", 0},
        {"bhRowAlias", "first", "bh.r.first", 0},
        {"bhRowW", "first", "bh.r.first", 0},
        {"bhStr", "first", "bh.r.first", 0},
        {"bhKeep", "first", "bh.r.first", 1},
        {"bhKeepStr", "first", "bh.r.first", 1},
        {"bhKeepAlias", "first", "bh.r.first", 1},
        {"bhKeepRow", "first", "bh.r.first", 1},
        {"njInner", "Chart", "nj.m.Chart", 0},
        {"njSees", "Chart", "nj.m.Chart", 1},
        {"njMk", "Svc", "nj.m.Svc", 0},
        {"njNew", "Svc", "nj.m.Svc", 1},
        {"njRe", "Svc", "nj.m.Svc", 0},
        {"njFor", "run", "nj.u.run", 0},
        {"njOwn", "run2", "nj.u.run2", 1},
        {"nkCall", "Chart", "nj.m.Chart", 0},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int ok = store != NULL;
    for (size_t i = 0; store && i < sizeof(rows) / sizeof(rows[0]); i++) {
        int got = ei_calls_to_any_qn(store, lp.project, rows[i].from, rows[i].name, rows[i].qn);
        if (rows[i].want ? got < 1 : got > 0) {
            fprintf(stderr, "  [ts held shadow pad=%d] %s->%s=%d (want %d)\n", pad, rows[i].from,
                    rows[i].qn, got, rows[i].want);
            ok = 0;
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_ts_held_shadow) {
    int sequential_ok = ei_ts_held_shadow_case(0);
    int parallel_ok = ei_ts_held_shadow_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}
/* An anonymous default export that is an opaque value: an importer's member call
 * is not the module's same-named top-level function. A default object literal and a default
 * class keep their links. */
static int ei_ts_opaque_default_case(int pad) {
    enum { EI_OD_BASE = 6, EI_OD_MAX = EI_OD_BASE + 64 };
    static char names[EI_OD_MAX][32];
    EILangFile f[EI_OD_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/od/svc.ts",
        "export function list() { return 1; }\n"
        "class UserService { list() { return 2; } }\n"
        "export default new UserService();\n"};
    f[n++] = (EILangFile){"src/od/log.ts",
        "export function info() { return 1; }\n"
        "function createLogger() { return {}; }\n"
        "export default createLogger();\n"};
    f[n++] = (EILangFile){"src/od/obj.ts",
        "export default { go() { return 1; } };\n"};
    f[n++] = (EILangFile){"src/od/cls.ts",
        "export default class Maker { static make() { return 1; } }\n"};
    f[n++] = (EILangFile){"src/od/use.ts",
        "import svc from \"./svc\";\n"
        "import lg from \"./log\";\n"
        "import o from \"./obj\";\n"
        "import M from \"./cls\";\n"
        "export function odSvc() { svc.list(); }\n"
        "export function odLog() { lg.info(); }\n"
        "export function odObj() { o.go(); }\n"
        "export function odCls() { M.make(); }\n"};
    for (int i = 0; i < pad && n < EI_OD_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    static const EITsLink rows[] = {
        {"odSvc", "list", "od.svc.list", 0},
        {"odLog", "info", "od.log.info", 0},
        {"odObj", "go", "od.obj.go", 1},
        {"odCls", "make", "od.cls.Maker.make", 1},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int ok = store != NULL;
    for (size_t i = 0; store && i < sizeof(rows) / sizeof(rows[0]); i++) {
        int got = ei_calls_to_any_qn(store, lp.project, rows[i].from, rows[i].name, rows[i].qn);
        if (rows[i].want ? got < 1 : got > 0) {
            fprintf(stderr, "  [ts opaque default pad=%d] %s->%s=%d (want %d)\n", pad,
                    rows[i].from, rows[i].qn, got, rows[i].want);
            ok = 0;
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_ts_opaque_default) {
    int sequential_ok = ei_ts_opaque_default_case(0);
    int parallel_ok = ei_ts_opaque_default_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}
/* An import that spells a folder's index file (`./prov/index`, `./index`, `@/ix/prov/index`,
 * `await import("./index")`) reaches what the folder import `./prov` reaches. */
static int ei_ts_index_import_case(int pad) {
    enum { EI_IX_BASE = 9, EI_IX_MAX = EI_IX_BASE + 64 };
    static char names[EI_IX_MAX][32];
    EILangFile f[EI_IX_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json",
                          "{\"compilerOptions\":{\"baseUrl\":\".\",\"paths\":{\"@/*\":[\"src/*\"]}}}\n"};
    f[n++] = (EILangFile){"src/ix/prov/types.ts",
                          "export interface Prov { charge(a: number): number; }\n"};
    f[n++] = (EILangFile){"src/ix/prov/registry.ts",
                          "import type { Prov } from \"./types\";\n"
                          "export class Router implements Prov {\n"
                          "  charge(a: number) { return a; }\n"
                          "}\n"};
    f[n++] = (EILangFile){"src/ix/prov/index.ts",
                          "import { Router } from \"./registry\";\n"
                          "import type { Prov } from \"./types\";\n"
                          "export const prov: Prov = new Router();\n"};
    f[n++] = (EILangFile){"src/ix/a.ts",
                          "import { prov } from \"./prov/index\";\n"
                          "export function viaIndex() { prov.charge(1); }\n"};
    f[n++] = (EILangFile){"src/ix/prov/c.ts",
                          "import { prov } from \"./index\";\n"
                          "export function sibIndex() { prov.charge(2); }\n"};
    f[n++] = (EILangFile){"src/ix/prov/e.ts",
                          "const { prov } = await import(\"./index\");\n"
                          "export function dynIndex() { prov.charge(3); }\n"};
    f[n++] = (EILangFile){"src/ix/g.ts",
                          "import { prov } from \"@/ix/prov/index\";\n"
                          "export function aliasIndex() { prov.charge(4); }\n"};
    for (int i = 0; i < pad && n < EI_IX_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    static const char *const callers[] = {"viaIndex", "sibIndex", "dynIndex", "aliasIndex"};
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int ok = store != NULL;
    for (size_t i = 0; store && i < sizeof(callers) / sizeof(callers[0]); i++) {
        int got = ei_calls_to_any_qn(store, lp.project, callers[i], "charge",
                                     "ix.prov.registry.Router.charge");
        if (got < 1) {
            fprintf(stderr, "  [ts index import pad=%d] %s->Router.charge=%d (want >=1)\n", pad,
                    callers[i], got);
            ok = 0;
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_ts_index_import) {
    int sequential_ok = ei_ts_index_import_case(0);
    int parallel_ok = ei_ts_index_import_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* An object key holding a function by name: `s.predicate()` over a list of literals,
 * `svc.pendingFor()` on a shorthand, a renamed import, a function of the same file. A
 * parameter that shadows the import is another value, and links nothing. */
static int ei_ts_held_function_case(int pad) {
    enum { EI_HF_BASE = 8, EI_HF_MAX = EI_HF_BASE + 64 };
    static char names[EI_HF_MAX][32];
    EILangFile f[EI_HF_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/hf/s.ts",
                          "export function hasA(t: string): boolean { return t === \"a\"; }\n"
                          "export function hasB(t: string): boolean { return t === \"b\"; }\n"
                          "export function pendingFor(a: number): number { return a; }\n"};
    f[n++] = (EILangFile){"src/hf/list.ts",
                          "import { hasA, hasB } from \"./s\";\n"
                          "const SECTIONS = [\n"
                          "  { name: \"A\", predicate: hasA },\n"
                          "  { name: \"B\", predicate: hasB },\n"
                          "] as const;\n"
                          "export function viaLoop() {\n"
                          "  for (const s of SECTIONS) { s.predicate(\"x\"); }\n"
                          "}\n"};
    f[n++] = (EILangFile){"src/hf/short.ts",
                          "import { pendingFor } from \"./s\";\n"
                          "export function viaShorthand() {\n"
                          "  const svc = { pendingFor };\n"
                          "  return svc.pendingFor(1);\n"
                          "}\n"};
    f[n++] = (EILangFile){"src/hf/renamed.ts",
                          "import { pendingFor as pf } from \"./s\";\n"
                          "export function viaRenamed() {\n"
                          "  const o = { go: pf };\n"
                          "  return o.go(2);\n"
                          "}\n"};
    f[n++] = (EILangFile){"src/hf/own.ts",
                          "function ownFn(a: number): number { return a; }\n"
                          "export function viaOwn() {\n"
                          "  const o = { run: ownFn };\n"
                          "  return o.run(3);\n"
                          "}\n"};
    f[n++] = (EILangFile){"src/hf/shadow.ts",
                          "import { hasA } from \"./s\";\n"
                          "export function viaShadow(hasA: (t: string) => boolean) {\n"
                          "  const o = { p: hasA };\n"
                          "  return o.p(\"x\");\n"
                          "}\n"};
    for (int i = 0; i < pad && n < EI_HF_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    static const struct {
        const char *caller;
        const char *name;
        const char *qn;
        int want;
    } rows[] = {
        {"viaLoop", "hasA", "hf.s.hasA", 1},
        {"viaShorthand", "pendingFor", "hf.s.pendingFor", 1},
        {"viaRenamed", "pendingFor", "hf.s.pendingFor", 1},
        {"viaOwn", "ownFn", "hf.own.ownFn", 1},
        {"viaShadow", "hasA", "hf.s.hasA", 0},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int ok = store != NULL;
    for (size_t i = 0; store && i < sizeof(rows) / sizeof(rows[0]); i++) {
        int got = ei_calls_to_any_qn(store, lp.project, rows[i].caller, rows[i].name, rows[i].qn);
        if ((rows[i].want && got < 1) || (!rows[i].want && got != 0)) {
            fprintf(stderr, "  [ts held function pad=%d] %s->%s=%d (want %s)\n", pad, rows[i].caller,
                    rows[i].name, got, rows[i].want ? ">=1" : "0");
            ok = 0;
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_ts_held_function) {
    int sequential_ok = ei_ts_held_function_case(0);
    int parallel_ok = ei_ts_held_function_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* The real module a test's mock wraps, named by a type argument:
 * `await importOriginal<typeof import("./x")>()`, the same through `vi.importActual`. Only
 * these names: another generic call with that argument returns something else. */
static int ei_ts_actual_module_case(int pad) {
    enum { EI_AM_BASE = 3, EI_AM_MAX = EI_AM_BASE + 64 };
    static char names[EI_AM_MAX][32];
    EILangFile f[EI_AM_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/am/x.ts",
                          "export function realFn(a: number): number { return a; }\n"
                          "export function other(): number { return 1; }\n"
                          "export function third(): number { return 3; }\n"};
    f[n++] = (EILangFile){"src/am/a.test.ts",
                          "import { vi } from \"vitest\";\n"
                          "declare function load<T>(): T;\n"
                          "export async function viaOriginal(importOriginal: any) {\n"
                          "  const real = await importOriginal<typeof import(\"./x\")>();\n"
                          "  return real.realFn(1);\n"
                          "}\n"
                          "export async function viaActual() {\n"
                          "  const act = await vi.importActual<typeof import(\"./x\")>(\"./x\");\n"
                          "  return act.other();\n"
                          "}\n"
                          "export async function viaOtherName() {\n"
                          "  const got = await load<typeof import(\"./x\")>();\n"
                          "  return got.third();\n"
                          "}\n"};
    for (int i = 0; i < pad && n < EI_AM_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    static const struct {
        const char *caller;
        const char *name;
        const char *qn;
        int want;
    } rows[] = {
        {"viaOriginal", "realFn", "am.x.realFn", 1},
        {"viaActual", "other", "am.x.other", 1},
        {"viaOtherName", "third", "am.x.third", 0},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int ok = store != NULL;
    for (size_t i = 0; store && i < sizeof(rows) / sizeof(rows[0]); i++) {
        int got = ei_calls_to_any_qn(store, lp.project, rows[i].caller, rows[i].name, rows[i].qn);
        if ((rows[i].want && got < 1) || (!rows[i].want && got != 0)) {
            fprintf(stderr, "  [ts actual module pad=%d] %s->%s=%d (want %s)\n", pad, rows[i].caller,
                    rows[i].name, got, rows[i].want ? ">=1" : "0");
            ok = 0;
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_ts_actual_module) {
    int sequential_ok = ei_ts_actual_module_case(0);
    int parallel_ok = ei_ts_actual_module_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A file named after what it exports (`Live.tsx` exporting `Live`): its module QN ends in the
 * symbol, which is not a symbol QN to strip. Through a namespace import, `await import()` and
 * a partial mock's real module, here spelled `original`. */
static int ei_ts_same_name_module_case(int pad) {
    enum { EI_SN_BASE = 5, EI_SN_MAX = EI_SN_BASE + 64 };
    static char names[EI_SN_MAX][32];
    EILangFile f[EI_SN_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/sn/Live.ts", "export function Live(a: number): number { return a; }\n"};
    f[n++] = (EILangFile){"src/sn/plain.ts",
                          "export function plainFn(a: number): number { return a; }\n"};
    f[n++] = (EILangFile){"src/sn/a.test.ts",
                          "import * as ns from \"./Live\";\n"
                          "export function viaNamespace() {\n"
                          "  return ns.Live(1);\n"
                          "}\n"
                          "export async function viaDynamic() {\n"
                          "  const m = await import(\"./Live\");\n"
                          "  return m.Live(1);\n"
                          "}\n"
                          "export async function viaMock(importOriginal: any) {\n"
                          "  const real = await importOriginal<typeof import(\"./Live\")>();\n"
                          "  return real.Live(1);\n"
                          "}\n"
                          "export async function viaShortName(original: any) {\n"
                          "  const orig = await original<typeof import(\"./plain\")>();\n"
                          "  return orig.plainFn(1);\n"
                          "}\n"};
    f[n++] = (EILangFile){"src/sn/k.test.ts",
                          "import { vi } from \"vitest\";\n"
                          "vi.mock(\"./Live\", async (importOriginal) => {\n"
                          "  const kept = await importOriginal<typeof import(\"./Live\")>();\n"
                          "  return { Live: (a: number) => kept.Live(a) };\n"
                          "});\n"};
    for (int i = 0; i < pad && n < EI_SN_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    static const struct {
        const char *caller;
        const char *name;
        const char *qn;
    } rows[] = {
        {"viaNamespace", "Live", "sn.Live.Live"},
        {"viaDynamic", "Live", "sn.Live.Live"},
        {"viaMock", "Live", "sn.Live.Live"},
        {"viaShortName", "plainFn", "sn.plain.plainFn"},
        {"Live", "Live", "sn.Live.Live"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int ok = store != NULL;
    for (size_t i = 0; store && i < sizeof(rows) / sizeof(rows[0]); i++) {
        int got = ei_calls_to_any_qn(store, lp.project, rows[i].caller, rows[i].name, rows[i].qn);
        if (got < 1) {
            fprintf(stderr, "  [ts same name pad=%d] %s->%s=%d (want >=1)\n", pad, rows[i].caller,
                    rows[i].name, got);
            ok = 0;
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_ts_same_name_module) {
    int sequential_ok = ei_ts_same_name_module_case(0);
    int parallel_ok = ei_ts_same_name_module_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* `describe.each(TABLE)("name", (label, mod) => ...)`: the callback's parameters are one row's
 * cells, the first row standing for the rest. A table in a constant, inline, of objects, a
 * namespace import as a cell. A parameter is its own cell: the label's is a string. */
static int ei_ts_each_table_case(int pad) {
    enum { EI_EA_BASE = 5, EI_EA_MAX = EI_EA_BASE + 64 };
    static char names[EI_EA_MAX][32];
    EILangFile f[EI_EA_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/ea/h1.ts",
                          "export function peak(a: number): boolean { return a > 1; }\n"
                          "export function only1(): number { return 1; }\n"};
    f[n++] = (EILangFile){"src/ea/h2.ts",
                          "export function peak(a: number): boolean { return a > 2; }\n"
                          "export function only2(): number { return 2; }\n"};
    f[n++] = (EILangFile){"src/ea/svc.ts",
                          "export class Svc { run(): number { return 1; } }\n"};
    f[n++] = (EILangFile){"src/ea/e.test.ts",
                          "import { describe, it } from \"vitest\";\n"
                          "import * as h1 from \"./h1\";\n"
                          "import * as h2 from \"./h2\";\n"
                          "import { Svc } from \"./svc\";\n"
                          "const COPIES = [[\"a\", h1], [\"b\", h2]] as const;\n"
                          "export function viaConst() {\n"
                          "  describe.each(COPIES)(\"x %s\", (_l, copy) => { copy.peak(1); });\n"
                          "}\n"
                          "export function viaInline() {\n"
                          "  describe.skip.each([[\"b\", h2]])(\"y\", (_l, c2) => { c2.only2(); });\n"
                          "}\n"
                          "export function viaObject() {\n"
                          "  it.each([{ svc: new Svc() }])(\"z\", (row) => { row.svc.run(); });\n"
                          "}\n"
                          "export function viaWrongCell() {\n"
                          "  describe.each(COPIES)(\"w\", (l3) => { l3.only1(); });\n"
                          "}\n"};
    for (int i = 0; i < pad && n < EI_EA_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    static const struct {
        const char *caller;
        const char *name;
        const char *qn;
        int want;
    } rows[] = {
        {"viaConst", "peak", "ea.h1.peak", 1},
        {"viaInline", "only2", "ea.h2.only2", 1},
        {"viaObject", "run", "ea.svc.Svc.run", 1},
        {"viaWrongCell", "only1", "ea.h1.only1", 0},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int ok = store != NULL;
    for (size_t i = 0; store && i < sizeof(rows) / sizeof(rows[0]); i++) {
        int got = ei_calls_to_any_qn(store, lp.project, rows[i].caller, rows[i].name, rows[i].qn);
        if ((rows[i].want && got < 1) || (!rows[i].want && got != 0)) {
            fprintf(stderr, "  [ts each table pad=%d] %s->%s=%d (want %s)\n", pad, rows[i].caller,
                    rows[i].name, got, rows[i].want ? ">=1" : "0");
            ok = 0;
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_ts_each_table) {
    int sequential_ok = ei_ts_each_table_case(0);
    int parallel_ok = ei_ts_each_table_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* What an unknown call returned is no literal of this file: `res.json()` after
 * `const res = await post(1)` never reaches the `json` key of the literal handed to a
 * call. A key of a literal a call gives back stays (`h.kept()` on a hoisted holder, a
 * store's `store().tick()`), and so does a call whose return is known. */
static int ei_ts_opaque_receiver_case(int pad) {
    enum { EI_OR_BASE = 2, EI_OR_MAX = EI_OR_BASE + 64 };
    static char names[EI_OR_MAX][32];
    EILangFile f[EI_OR_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/or/a.test.ts",
                          "import { vi } from \"vitest\";\n"
                          "import { readFileSync } from \"node:fs\";\n"
                          "import { POST, create, useCtx, useRef } from \"some-pkg\";\n"
                          "interface Scope { held: () => number }\n"
                          "const ref = useRef<Scope>({ held: () => 1 });\n"
                          "const h = vi.hoisted(() => ({ kept: () => 1 }));\n"
                          "const store = create(() => ({ tick(): number { return 1; } }));\n"
                          "function post(body: unknown) {\n"
                          "  return POST({ json: async () => body, swap: () => 1 } as never);\n"
                          "}\n"
                          "function mk() {\n"
                          "  return { ping(): number { return 1; } };\n"
                          "}\n"
                          "export async function viaBound() {\n"
                          "  const res = await post(1);\n"
                          "  return res.json();\n"
                          "}\n"
                          "export async function viaInline() {\n"
                          "  return (await post(1)).json();\n"
                          "}\n"
                          "export function viaPackage() {\n"
                          "  return readFileSync(\"f\").swap();\n"
                          "}\n"
                          "export function viaHoisted() {\n"
                          "  return h.kept();\n"
                          "}\n"
                          "export function viaKnown() {\n"
                          "  const made = mk();\n"
                          "  return made.ping();\n"
                          "}\n"
                          "export function viaStore() {\n"
                          "  return store().tick();\n"
                          "}\n"
                          "export function viaGeneric() {\n"
                          "  const scope = useCtx();\n"
                          "  return scope.held();\n"
                          "}\n"};
    for (int i = 0; i < pad && n < EI_OR_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    static const struct {
        const char *caller;
        const char *name;
        const char *qn;
        int want;
    } rows[] = {
        {"viaBound", "json", "or.a.test.json", 0},
        {"viaInline", "json", "or.a.test.json", 0},
        {"viaPackage", "swap", "or.a.test.swap", 0},
        {"viaHoisted", "kept", "or.a.test.kept", 1},
        {"viaKnown", "ping", "or.a.test.ping", 1},
        {"viaStore", "tick", "or.a.test.tick", 1},
        {"viaGeneric", "held", "or.a.test.held", 1},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int ok = store != NULL;
    for (size_t i = 0; store && i < sizeof(rows) / sizeof(rows[0]); i++) {
        int got = ei_calls_to_any_qn(store, lp.project, rows[i].caller, rows[i].name, rows[i].qn);
        if ((rows[i].want && got < 1) || (!rows[i].want && got != 0)) {
            fprintf(stderr, "  [ts opaque receiver pad=%d] %s->%s=%d (want %s)\n", pad,
                    rows[i].caller, rows[i].name, got, rows[i].want ? ">=1" : "0");
            ok = 0;
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_ts_opaque_receiver) {
    int sequential_ok = ei_ts_opaque_receiver_case(0);
    int parallel_ok = ei_ts_opaque_receiver_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* What a review of the literal, index and each-table rules found. An option handed to a
 * constructor holds no functions; `Object.freeze` does. `./x/index` is a folder only with no
 * file beside it. A module named after its opaque export is not that value. A `.each` cell
 * is counted past comments and not past a spread or hole. A key's function stands only if
 * nothing can replace it, and an imported or nested name is not this module's. What a call
 * gave back stays opaque through `any`, and `satisfies` fills what a literal does not say. */
static int ei_ts_review_links_case(int pad) {
    enum { EI_TRV_BASE = 22, EI_TRV_MAX = EI_TRV_BASE + 64 };
    static char names[EI_TRV_MAX][32];
    EILangFile f[EI_TRV_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"};
    f[n++] = (EILangFile){"src/qa/lib.ts",
        "import { Queue } from \"bull\";\n"
        "function fn() { return 1; }\n"
        "const connection = {};\n"
        "export function add() { return 2; }\n"
        "export function drain() { return 3; }\n"
        "export const queue = new Queue(\"mail\", { connection });\n"
        "export const pool = new Queue(\"p\", { drain: fn });\n"
        "export const frozen = Object.freeze({ fn });\n"
        "export const direct = { fn };\n"};
    f[n++] = (EILangFile){"src/qa/use.ts",
        "import { queue, pool, frozen, direct } from \"./lib\";\n"
        "export function qaShort() { queue.add(); }\n"
        "export function qaPair() { pool.drain(); }\n"
        "export function qaFrozen() { frozen.fn(); }\n"
        "export function qaDirect() { direct.fn(); }\n"};
    f[n++] = (EILangFile){"src/ix/pages/index/index.ts",
        "export function Page() { return 1; }\n"};
    f[n++] = (EILangFile){"src/ix/pages/about/index.ts",
        "export function Page() { return 2; }\n"};
    f[n++] = (EILangFile){"src/ix/use.ts",
        "import { Page } from \"./pages/index\";\n"
        "export function ixFolder() { Page(); }\n"};
    f[n++] = (EILangFile){"src/iy/pages/index.ts",
        "export function Card() { return 1; }\n"};
    f[n++] = (EILangFile){"src/iy/pages/index/index.ts",
        "export function Card() { return 2; }\n"};
    f[n++] = (EILangFile){"src/iy/use.ts",
        "import { Card } from \"./pages/index\";\n"
        "export function iyFile() { Card(); }\n"};
    f[n++] = (EILangFile){"src/iz/x/index.ts",
        "export function plain() { return 1; }\n"};
    f[n++] = (EILangFile){"src/iz/use.ts",
        "import { plain } from \"./x/index\";\n"
        "export function izPlain() { plain(); }\n"};
    f[n++] = (EILangFile){"src/lg/logger.ts",
        "import { createLogger } from \"pkg\";\n"
        "export const logger = createLogger();\n"
        "export function info() { return 1; }\n"};
    f[n++] = (EILangFile){"src/lg/api.ts",
        "function get() { return 1; }\n"
        "export const api = { get };\n"};
    f[n++] = (EILangFile){"src/lg/use.ts",
        "import { logger } from \"./logger\";\n"
        "import { api } from \"./api\";\n"
        "export function lgValue() { logger.info(); }\n"
        "export function lgLiteral() { api.get(); }\n"};
    f[n++] = (EILangFile){"src/ec/s.ts",
        "export class SvcA { run() { return 1; } }\n"
        "export class SvcB { run() { return 2; } }\n"};
    f[n++] = (EILangFile){"src/ec/e.test.ts",
        "import { it } from \"vitest\";\n"
        "import { SvcA, SvcB } from \"./s\";\n"
        "const svcA = new SvcA();\n"
        "const svcB = new SvcB();\n"
        "const base = [\"x\", \"y\"];\n"
        "export function ecCell() {\n"
        "  it.each([[/* the first */ svcA, svcB]])(\"a\", (one, two) => { two.run(); });\n"
        "}\n"
        "export function ecRow() {\n"
        "  it.each([\n"
        "    // the first row\n"
        "    [svcA, svcB],\n"
        "  ])(\"b\", (three, four) => { four.run(); });\n"
        "}\n"
        "export function ecSpread() {\n"
        "  it.each([[...base, svcA, svcB]])(\"c\", (b1, b2) => { b2.run(); });\n"
        "}\n"
        "export function ecHole() {\n"
        "  it.each([[, svcA, svcB]])(\"d\", (c1, c2) => { c2.run(); });\n"
        "}\n"};
    f[n++] = (EILangFile){"src/hk/k.ts",
        "export function hasA() { return true; }\n"
        "export function hasB() { return true; }\n"
        "export function hkSecond() {\n"
        "  const s2 = [{ pick: hasA }, { pick: hasB }];\n"
        "  return s2[1].pick();\n"
        "}\n"
        "export function hkFirst() {\n"
        "  const s0 = [{ first: hasA }];\n"
        "  return s0[0].first();\n"
        "}\n"
        "export function hkAssigned() {\n"
        "  const s4 = { swap: hasA };\n"
        "  s4.swap = hasB;\n"
        "  return s4.swap();\n"
        "}\n"
        "export function hkSpread() {\n"
        "  const over = { spr: hasB };\n"
        "  const s5 = { spr: hasA, ...over };\n"
        "  return s5.spr();\n"
        "}\n"
        "export function hkAfterSpread() {\n"
        "  const base = {};\n"
        "  const s6 = { ...base, aft: hasA };\n"
        "  return s6.aft();\n"
        "}\n"
        "export function hkRebound() {\n"
        "  let s8 = { re: hasA };\n"
        "  s8 = { re: hasB };\n"
        "  return s8.re();\n"
        "}\n"};
    f[n++] = (EILangFile){"src/hn/p.ts",
        "export function parse() { return 1; }\n"};
    f[n++] = (EILangFile){"src/hn/l.ts",
        "import { parse } from \"./p\";\n"
        "function other() { const parse = () => 2; return parse; }\n"
        "function another() { const fetch = () => 3; return fetch; }\n"
        "function own() { return 4; }\n"
        "export function hnShort() { const b1 = { parse }; return b1.parse(); }\n"
        "export function hnGlobal() { const b2 = { fetch }; return b2.fetch(); }\n"
        "export function hnKey() { const b3 = { go: parse }; return b3.go(); }\n"
        "export function hnKeyGlobal() { const b4 = { go2: fetch }; return b4.go2(); }\n"
        "export function hnOwn() { const b5 = { own }; return b5.own(); }\n"};
    f[n++] = (EILangFile){"src/ob/o.test.ts",
        "import { POST } from \"pkg\";\n"
        "export function obFrozen() {\n"
        "  const lf = Object.freeze({ doF() { return 1; } });\n"
        "  lf.doF();\n"
        "}\n"
        "export async function obAny() {\n"
        "  POST({ alpha: async () => 1 });\n"
        "  const r1 = (await POST({})) as any;\n"
        "  return r1.alpha();\n"
        "}\n"
        "export async function obTyped() {\n"
        "  POST({ beta: async () => 1 });\n"
        "  const r2: any = await POST({});\n"
        "  return r2.beta();\n"
        "}\n"
        "export async function obGeneric() {\n"
        "  POST<Req>({ gamma: async () => 1 });\n"
        "  const r3 = await POST({});\n"
        "  return r3.gamma();\n"
        "}\n"
        "export async function obAssertion() {\n"
        "  POST(<any>{ delta() { return 1; } });\n"
        "  const r4 = await POST({});\n"
        "  return r4.delta();\n"
        "}\n"
        "export async function obList() {\n"
        "  POST([{ eps() { return 1; } }]);\n"
        "  const r5 = await POST({});\n"
        "  return r5.eps();\n"
        "}\n"};
    f[n++] = (EILangFile){"src/sa/d.ts",
        "import { get } from \"pkg\";\n"
        "export class Store { save() { return 1; } }\n"
        "export class Clock { now() { return 1; } }\n"
        "export interface Deps { store: Store; clock: Clock; }\n"
        "export function saUnknown() {\n"
        "  const c1 = { store: get<Store>(Store), clock: new Clock() } satisfies Deps;\n"
        "  c1.store.save();\n"
        "}\n"
        "export function saKnown() {\n"
        "  const c2 = { store: get<Store>(Store), clock: new Clock() } satisfies Deps;\n"
        "  c2.clock.now();\n"
        "}\n"};
    for (int i = 0; i < pad && n < EI_TRV_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    static const EITsLink rows[] = {
        {"qaShort", "add", "qa.lib.add", 0},
        {"qaPair", "drain", "qa.lib.drain", 0},
        {"qaFrozen", "fn", "qa.lib.fn", 1},
        {"qaDirect", "fn", "qa.lib.fn", 1},
        {"ixFolder", "Page", "ix.pages.index.Page", 1},
        {"ixFolder", "Page", "ix.pages.about.Page", 0},
        {"iyFile", "Card", "iy.pages.Card", 1},
        {"iyFile", "Card", "iy.pages.index.Card", 0},
        {"izPlain", "plain", "iz.x.plain", 1},
        {"lgValue", "info", "lg.logger.info", 0},
        {"lgLiteral", "get", "lg.api.get", 1},
        {"ecCell", "run", "ec.s.SvcB.run", 1},
        {"ecCell", "run", "ec.s.SvcA.run", 0},
        {"ecRow", "run", "ec.s.SvcB.run", 1},
        {"ecRow", "run", "ec.s.SvcA.run", 0},
        {"ecSpread", "run", "ec.s.SvcA.run", 0},
        {"ecHole", "run", "ec.s.SvcB.run", 0},
        {"hkSecond", "hasA", "hk.k.hasA", 0},
        {"hkFirst", "hasA", "hk.k.hasA", 1},
        {"hkAssigned", "hasA", "hk.k.hasA", 0},
        {"hkSpread", "hasA", "hk.k.hasA", 0},
        {"hkAfterSpread", "hasA", "hk.k.hasA", 1},
        {"hkRebound", "hasA", "hk.k.hasA", 0},
        {"hnShort", "parse", "hn.p.parse", 1},
        {"hnShort", "parse", "hn.l.parse", 0},
        {"hnKey", "parse", "hn.p.parse", 1},
        {"hnKey", "parse", "hn.l.parse", 0},
        {"hnKeyGlobal", "fetch", "hn.l.fetch", 0},
        {"hnOwn", "own", "hn.l.own", 1},
        {"obFrozen", "doF", "ob.o.test.doF", 1},
        {"obAny", "alpha", "ob.o.test.alpha", 0},
        {"obTyped", "beta", "ob.o.test.beta", 0},
        {"obGeneric", "gamma", "ob.o.test.gamma", 0},
        {"obAssertion", "delta", "ob.o.test.delta", 0},
        {"obList", "eps", "ob.o.test.eps", 0},
        {"saUnknown", "save", "sa.d.Store.save", 1},
        {"saKnown", "now", "sa.d.Clock.now", 1},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int ok = store != NULL;
    for (size_t i = 0; store && i < sizeof(rows) / sizeof(rows[0]); i++) {
        int got = ei_calls_to_any_qn(store, lp.project, rows[i].from, rows[i].name, rows[i].qn);
        if (rows[i].want ? got < 1 : got > 0) {
            fprintf(stderr, "  [ts review links pad=%d] %s->%s=%d (want %d)\n", pad, rows[i].from,
                    rows[i].qn, got, rows[i].want);
            ok = 0;
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_ts_review_links) {
    int sequential_ok = ei_ts_review_links_case(0);
    int parallel_ok = ei_ts_review_links_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A function in a declared value takes its parameters from the declaration: a plain
 * function type, a list, a tuple list, a keyed object, an alias, `satisfies`, a method
 * shorthand, a nested key, a Record, `| null`, inside a function too. A parameter's own
 * annotation wins, and a parameter past the declared ones stays unknown. */
static int ei_ts_declared_params_case(int pad) {
    enum { EI_DP_BASE = 3, EI_DP_MAX = EI_DP_BASE + 64 };
    static char names[EI_DP_MAX][32];
    EILangFile f[EI_DP_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/dp/a.ts",
                          "export interface Prov {\n"
                          "  plain(): void; listed(): void; tupled(): void; keyed(): void;\n"
                          "  aliased(): void; satisfied(): void; short(): void; deep(): void;\n"
                          "  recorded(): void; nullable(): void; local(): void; lone(): void;\n"
                          "  bare(): void; pairs(): void;\n"
                          "}\n"
                          "export interface Other { own(): void; }\n"
                          "export interface Handlers { run: (p: Prov) => void; }\n"
                          "export function noop() { return 1; }\n"};
    f[n++] =
        (EILangFile){"src/dp/b.ts",
                     "import { type Prov, type Other, type Handlers } from \"./a\";\n"
                     "export function own() { return 1; }\n"
                     "const PLAIN: (p: Prov) => void = (p1) => p1.plain();\n"
                     "const LISTED: Array<(p: Prov) => void> = [(p2) => p2.listed()];\n"
                     "const TUPLED: ReadonlyArray<readonly [string, (p: Prov) => void]> = [\n"
                     "  [\"x\", (p3) => p3.tupled()],\n"
                     "];\n"
                     "const KEYED: { run: (p: Prov) => void } = { run: (p4) => p4.keyed() };\n"
                     "const BARE: ((p: Prov) => void)[] = [(p5) => p5.bare()];\n"
                     "const PAIRS: [string, (p: Prov) => void][] = [\n"
                     "  [\"z\", (p16) => p16.pairs()],\n"
                     "];\n"
                     "const SATISFIED = { run: (p6) => p6.satisfied() } satisfies Handlers;\n"
                     "const SHORT: Handlers = { run(p7) { p7.short(); } };\n"
                     "const DEEP: { a: { b: Handlers } } = {\n"
                     "  a: { b: { run: (p8) => p8.deep() } },\n"
                     "};\n"
                     "const RECORDED: Record<string, (p: Prov) => void> = {\n"
                     "  one: (p9) => p9.recorded(),\n"
                     "};\n"
                     "const NULLABLE: ((p: Prov) => void) | null = (p10) => p10.nullable();\n"
                     "const LONE: (p: Prov) => void = p11 => p11.lone();\n"
                     "const OWN: (p: Prov) => void = (p12: Other) => p12.own();\n"
                     "const EXTRA: (p: Prov) => void = (p13, p14) => p14.plain();\n"
                     "export function inFn() {\n"
                     "  const INNER: Array<(p: Prov) => void> = [(p15) => p15.local()];\n"
                     "  return INNER;\n"
                     "}\n"};
    for (int i = 0; i < pad && n < EI_DP_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    static const struct {
        const char *caller;
        const char *name;
        const char *qn;
        int want;
    } rows[] = {
        {"PLAIN", "plain", "dp.a.Prov.plain", 1},
        {"src/dp/b.ts", "listed", "dp.a.Prov.listed", 1},
        {"src/dp/b.ts", "tupled", "dp.a.Prov.tupled", 1},
        {"run", "keyed", "dp.a.Prov.keyed", 1},
        {"src/dp/b.ts", "bare", "dp.a.Prov.bare", 1},
        {"src/dp/b.ts", "pairs", "dp.a.Prov.pairs", 1},
        {"run", "satisfied", "dp.a.Prov.satisfied", 1},
        {"run", "short", "dp.a.Prov.short", 1},
        {"run", "deep", "dp.a.Prov.deep", 1},
        {"one", "recorded", "dp.a.Prov.recorded", 1},
        {"NULLABLE", "nullable", "dp.a.Prov.nullable", 1},
        {"LONE", "lone", "dp.a.Prov.lone", 1},
        {"OWN", "own", "dp.a.Other.own", 1},
        {"OWN", "own", "dp.b.own", 0},
        {"inFn", "local", "dp.a.Prov.local", 1},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int ok = store != NULL;
    for (size_t i = 0; store && i < sizeof(rows) / sizeof(rows[0]); i++) {
        int got = ei_calls_to_any_qn(store, lp.project, rows[i].caller, rows[i].name, rows[i].qn);
        if ((rows[i].want && got < 1) || (!rows[i].want && got != 0)) {
            fprintf(stderr, "  [ts declared params pad=%d] %s->%s=%d (want %s)\n", pad,
                    rows[i].caller, rows[i].qn, got, rows[i].want ? ">=1" : "0");
            ok = 0;
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

/* What a declared value says about the functions in it, and what it does not: a union's key
 * types them only where every arm agrees, `this:` takes no argument, a generic takes its
 * arguments, another file's global stays a global, a parenthesized type no rule splits
 * leaves the inferred type standing, and an exported declaration counts as an unexported
 * one does, as does a shorthand method inside a function. */
static int ei_ts_declared_values_case(int pad) {
    enum { EI_DV_BASE = 8, EI_DV_MAX = EI_DV_BASE + 64 };
    static char names[EI_DV_MAX][32];
    EILangFile f[EI_DV_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/dv/a.ts",
        "export class Prov { pay() { return 1; } }\n"
        "export class Ctx { pay() { return 2; } }\n"
        "export class Item { pay() { return 3; } }\n"
        "export interface AA { kind: \"a\"; ua: (p: Ctx) => void; ub: (p: Ctx) => void; uc: (p: Prov) => void }\n"
        "export interface BB { kind: \"b\"; ua: (p: Prov) => void; ub: (p: Prov) => void; uc: (p: Prov) => void }\n"};
    f[n++] = (EILangFile){"src/dv/o.ts",
        "export interface Op { net: (r: Response) => void; when: (d: Date) => void }\n"};
    f[n++] = (EILangFile){"src/dv/v/o2.ts",
        "export interface Op2 { net2: (r: Response) => void }\n"};
    f[n++] = (EILangFile){"src/dv/v.ts",
        "import type { Op } from \"./o\";\n"
        "import type { Op2 } from \"./v/o2\";\n"
        "interface In { inner: { nin: (r: Response) => void } }\n"
        "const h2: Op2 = { net2: (r) => r.json() };\n"
        "const inn: In[\"inner\"] = { nin: (r) => r.json() };\n"
        "class Response { json() { return 1; } }\n"
        "class Date { getTime() { return 1; } }\n"
        "const h: Op = { net: (r) => r.json(), when: (d) => d.getTime() };\n"
        "const own: { onet: (r: Response) => void } = { onet: (r) => r.json() };\n"};
    f[n++] = (EILangFile){"src/dv/u.ts",
        "import { Prov, Ctx, Item, AA, BB } from \"./a\";\n"
        "const u1: (AA | BB)[] = [{ kind: \"b\", ua: (p) => p.pay() }];\n"
        "const u2: AA | BB = { kind: \"b\", ub: (p) => p.pay() };\n"
        "const u3: (AA | BB)[] = [{ kind: \"b\", uc: (p) => p.pay() }];\n"
        "const t1: { tk: (this: Ctx, p: Prov) => void } = { tk: function tnamed(p) { p.pay(); } };\n"
        "const t2: (this: Ctx, p: Prov) => void = function tnamed2(p) { p.pay(); };\n"
        "const t3: (this: Ctx, p: Prov) => void = function tnamed3(this: Ctx, p) { p.pay(); };\n"
        "interface Handlers<Item> { gk: (p: Item) => void }\n"
        "const g1: Handlers<Prov> = { gk: (p) => p.pay() };\n"
        "type Al<Item> = { gl: (p: Item) => void };\n"
        "interface HD<Item = Prov> { gd: (p: Item) => void }\n"
        "const d1: HD = { gd: (p) => p.pay() };\n"
        "interface HO<T, Item = Ctx> { go2: (p: Item, t: T) => void }\n"
        "const d2: HO<Prov> = { go2: (p) => p.pay() };\n"
        "interface HF<Item, Fn = (p: Item) => void> { gf: Fn }\n"
        "const f1: HF<Prov> = { gf: (p) => p.pay() };\n"
        "interface HA<Item, Ar = Item[]> { ga: (xs: Ar) => void }\n"
        "const f2: HA<Prov> = { ga: (xs) => xs[0].pay() };\n"
        "interface HP<Item, Pa = Partial<Item>> { gp: (x: Pa) => void }\n"
        "const f3: HP<Prov> = { gp: (x) => x.pay() };\n"
        "const g2: Al<Prov> = { gl: (p) => p.pay() };\n"
        "const rowsA = [new Ctx()];\n"
        "export function pIdx() { const v: (typeof rowsA)[number] = rowsA[0]; return v.pay(); }\n"
        "export const e1: { ek: (p: Prov) => void } = { ek: (p) => p.pay() };\n"
        "export const e2: (p: Prov) => void = (p) => p.pay();\n"
        "export function nmF() {\n"
        "  const a: { nm: (p: Prov) => void } = { nm(p) { p.pay(); } };\n"
        "  return a;\n"
        "}\n"
        "export function nmG() { return { nh() { return pIdx(); } }; }\n"};
    for (int i = 0; i < pad && n < EI_DV_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    static const EITsLink rows[] = {
        {"ua", "pay", "dv.a.Ctx.pay", 0},
        {"ub", "pay", "dv.a.Ctx.pay", 0},
        {"uc", "pay", "dv.a.Prov.pay", 1},
        {"tnamed", "pay", "dv.a.Prov.pay", 1},
        {"tnamed", "pay", "dv.a.Ctx.pay", 0},
        {"tnamed2", "pay", "dv.a.Prov.pay", 1},
        {"tnamed2", "pay", "dv.a.Ctx.pay", 0},
        {"tnamed3", "pay", "dv.a.Prov.pay", 1},
        {"tnamed3", "pay", "dv.a.Ctx.pay", 0},
        {"gk", "pay", "dv.a.Prov.pay", 1},
        {"gk", "pay", "dv.a.Item.pay", 0},
        {"gl", "pay", "dv.a.Prov.pay", 1},
        {"gl", "pay", "dv.a.Item.pay", 0},
        {"gd", "pay", "dv.a.Prov.pay", 1},
        {"gd", "pay", "dv.a.Item.pay", 0},
        {"go2", "pay", "dv.a.Ctx.pay", 1},
        {"go2", "pay", "dv.a.Item.pay", 0},
        {"gf", "pay", "dv.a.Item.pay", 0},
        {"ga", "pay", "dv.a.Item.pay", 0},
        {"gp", "pay", "dv.a.Item.pay", 0},
        {"net", "json", "dv.v.Response.json", 0},
        {"when", "getTime", "dv.v.Date.getTime", 0},
        {"onet", "json", "dv.v.Response.json", 1},
        {"net2", "json", "dv.v.Response.json", 0},
        {"nin", "json", "dv.v.Response.json", 1},
        {"pIdx", "pay", "dv.a.Ctx.pay", 1},
        {"ek", "pay", "dv.a.Prov.pay", 1},
        {"e2", "pay", "dv.a.Prov.pay", 1},
        {"nm", "pay", "dv.a.Prov.pay", 1},
        {"nh", "pIdx", "dv.u.pIdx", 1},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int ok = store != NULL;
    for (size_t i = 0; store && i < sizeof(rows) / sizeof(rows[0]); i++) {
        int got = ei_calls_to_any_qn(store, lp.project, rows[i].from, rows[i].name, rows[i].qn);
        if (rows[i].want ? got < 1 : got > 0) {
            fprintf(stderr, "  [ts declared values pad=%d] %s->%s=%d (want %d)\n", pad,
                    rows[i].from, rows[i].qn, got, rows[i].want);
            ok = 0;
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_ts_declared_values) {
    int sequential_ok = ei_ts_declared_values_case(0);
    int parallel_ok = ei_ts_declared_values_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

TEST(ei_ts_declared_params) {
    int sequential_ok = ei_ts_declared_params_case(0);
    int parallel_ok = ei_ts_declared_params_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A name taken from `await import()` that only the graph can follow: the module's default
 * export, a barrel's re-export (named, renamed, `export *`) and a class, used as a bare
 * call, a JSX tag and `new`, at module level, inside a function and inside a test's
 * callback. None may fall to the file's own same-named variable. A parameter keeps its
 * own name; a package's name links nothing. */
static int ei_ts_dynamic_member_case(int pad) {
    enum { EI_DM_BASE = 8, EI_DM_MAX = EI_DM_BASE + 64 };
    static char names[EI_DM_MAX][32];
    EILangFile f[EI_DM_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/dy/page.tsx",
                          "export default function PageDefault(p: { id: string }) {\n"
                          "  return <div>{p.id}</div>;\n"
                          "}\n"
                          "export function Named(p: { id: string }) {\n"
                          "  return <div>{p.id}</div>;\n"
                          "}\n"
                          "export class Boom extends Error {\n"
                          "  run() { return 1; }\n"
                          "}\n"};
    f[n++] = (EILangFile){"src/dy/deep.ts",
                          "export class Deep extends Error {\n"
                          "  go() { return 1; }\n"
                          "}\n"
                          "export function deepFn(a: string) { return a; }\n"};
    f[n++] = (EILangFile){"src/dy/barrel.ts",
                          "export { Deep, deepFn } from \"./deep\";\n"
                          "export { deepFn as renamedFn } from \"./deep\";\n"};
    f[n++] = (EILangFile){"src/dy/star.ts", "export * from \"./deep\";\n"};
    f[n++] = (EILangFile){"src/dy/a.test.tsx",
                          "const { default: Page } = await import(\"./page\");\n"
                          "const { Named, Boom } = await import(\"./page\");\n"
                          "const { Deep, deepFn, renamedFn } = await import(\"./barrel\");\n"
                          "const { deepFn: starFn, Deep: StarDeep } = await import(\"./star\");\n"
                          "const { missing } = await import(\"./page\");\n"
                          "export function viaJsxDefault() { return <Page id=\"1\" />; }\n"
                          "export function viaJsxNamed() { return <Named id=\"1\" />; }\n"
                          "export function viaBareDefault() { return Page({ id: \"1\" }); }\n"
                          "export function viaNewClass() { return new Boom(); }\n"
                          "export function viaNewBarrel() { return new Deep(); }\n"
                          "export function viaBareBarrel() { return deepFn(\"a\"); }\n"
                          "export function viaBareRenamed() { return renamedFn(\"a\"); }\n"
                          "export function viaBareStar() { return starFn(\"a\"); }\n"
                          "export function viaNewStar() { return new StarDeep(); }\n"
                          "export function viaMissing() { return missing(); }\n"
                          "export async function viaInner() {\n"
                          "  const { default: P2 } = await import(\"./page\");\n"
                          "  P2({ id: \"2\" });\n"
                          "  const { Deep: D2 } = await import(\"./barrel\");\n"
                          "  new D2();\n"
                          "  return <P2 id=\"2\" />;\n"
                          "}\n"
                          "export function viaParam(Page: (p: unknown) => void) {\n"
                          "  Page({});\n"
                          "}\n"
                          "export function viaShadow() {\n"
                          "  const deepFn = (a: string) => a;\n"
                          "  return deepFn(\"a\");\n"
                          "}\n"
                          "type Answer = (a: string) => string;\n"
                          "const fresh: Answer = (a) => a;\n"
                          "export function viaTyped() { return fresh(\"a\"); }\n"
                          "function LocalIcon() { return null; }\n"
                          "const HELD = [{ icon: LocalIcon }];\n"
                          "export function viaHeldTag() {\n"
                          "  return HELD.map((item) => {\n"
                          "    const Icon = item.icon;\n"
                          "    return <Icon />;\n"
                          "  });\n"
                          "}\n"
                          "export const viaCallback = async () => {\n"
                          "  [1].map(() => Page({ id: \"3\" }));\n"
                          "};\n"};
    for (int i = 0; i < pad && n < EI_DM_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    static const struct {
        const char *caller;
        const char *name;
        const char *qn;
        int want;
    } rows[] = {
        {"viaJsxDefault", "PageDefault", "dy.page.PageDefault", 1},
        {"viaJsxDefault", "Page", "dy.a.test.Page", 0},
        {"viaJsxNamed", "Named", "dy.page.Named", 1},
        {"viaJsxNamed", "Named", "dy.a.test.Named", 0},
        {"viaBareDefault", "PageDefault", "dy.page.PageDefault", 1},
        {"viaBareDefault", "Page", "dy.a.test.Page", 0},
        {"viaNewClass", "Boom", "dy.page.Boom", 1},
        {"viaNewClass", "Boom", "dy.a.test.Boom", 0},
        {"viaNewBarrel", "Deep", "dy.deep.Deep", 1},
        {"viaNewBarrel", "Deep", "dy.a.test.Deep", 0},
        {"viaBareBarrel", "deepFn", "dy.deep.deepFn", 1},
        {"viaBareBarrel", "deepFn", "dy.a.test.deepFn", 0},
        {"viaBareRenamed", "deepFn", "dy.deep.deepFn", 1},
        {"viaBareRenamed", "renamedFn", "dy.a.test.renamedFn", 0},
        {"viaBareStar", "deepFn", "dy.deep.deepFn", 1},
        {"viaBareStar", "starFn", "dy.a.test.starFn", 0},
        {"viaNewStar", "Deep", "dy.deep.Deep", 1},
        {"viaMissing", "missing", "dy.a.test.missing", 0},
        {"viaInner", "PageDefault", "dy.page.PageDefault", 1},
        {"viaInner", "Deep", "dy.deep.Deep", 1},
        {"viaParam", "PageDefault", "dy.page.PageDefault", 0},
        {"viaParam", "Page", "dy.a.test.Page", 0},
        {"viaShadow", "deepFn", "dy.deep.deepFn", 0},
        {"viaCallback", "PageDefault", "dy.page.PageDefault", 1},
        {"viaTyped", "fresh", "dy.a.test.fresh", 1},
        {"viaHeldTag", "LocalIcon", "dy.a.test.LocalIcon", 0},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int ok = store != NULL;
    for (size_t i = 0; store && i < sizeof(rows) / sizeof(rows[0]); i++) {
        int got = ei_calls_to_any_qn(store, lp.project, rows[i].caller, rows[i].name, rows[i].qn);
        if ((rows[i].want && got < 1) || (!rows[i].want && got != 0)) {
            fprintf(stderr, "  [ts dynamic member pad=%d] %s->%s=%d (want %s)\n", pad,
                    rows[i].caller, rows[i].qn, got, rows[i].want ? ">=1" : "0");
            ok = 0;
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_ts_dynamic_member) {
    int sequential_ok = ei_ts_dynamic_member_case(0);
    int parallel_ok = ei_ts_dynamic_member_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* Three ways a test reaches production code: a function pulled out of `await import()`, at
 * module level and inside a function, bare and with a member call on its result; a
 * `T | null` member of an unannotated hook's returned object, through a binding and through
 * renderHook; a list of a generic the defining file imports. */
static int ei_ts_test_reach_case(int pad) {
    enum { EI_TR_BASE = 9, EI_TR_MAX = EI_TR_BASE + 64 };
    static char names[EI_TR_MAX][32];
    EILangFile f[EI_TR_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"src/tr/types.ts",
                          "export interface Guard {\n"
                          "  onDiscard: () => void;\n"
                          "  onKeep: () => void;\n"
                          "}\n"
                          "export interface Req<D> { id: string; isMet: (d: D) => boolean; }\n"};
    f[n++] = (EILangFile){"src/tr/handle.ts",
                          "export interface Deps {\n"
                          "  facilities: () => Promise<number[]>;\n"
                          "  rooms: () => number;\n"
                          "}\n"
                          "export const defaultDeps = (): Deps => ({\n"
                          "  facilities: () => Promise.resolve([]),\n"
                          "  rooms: () => 1,\n"
                          "});\n"
                          "export function makeDeps(): Deps { return defaultDeps(); }\n"
                          "export function plain() { return 1; }\n"};
    f[n++] = (EILangFile){"src/tr/handle.test.ts",
                          "const { defaultDeps, makeDeps } = await import(\"./handle\");\n"
                          "export async function viaArrow() { await defaultDeps().facilities(); }\n"
                          "export async function viaFn() { await makeDeps().facilities(); }\n"
                          "export function viaBound() { const b = defaultDeps(); b.rooms(); }\n"
                          "export async function viaInner() {\n"
                          "  const { plain } = await import(\"./handle\");\n"
                          "  plain();\n"
                          "}\n"
                          "export async function viaWhole() {\n"
                          "  const m = await import(\"./handle\");\n"
                          "  m.makeDeps().rooms();\n"
                          "}\n"};
    f[n++] = (EILangFile){"src/tr/guard.ts",
                          "import type { Guard } from \"./types\";\n"
                          "export function useGuard(open: boolean) {\n"
                          "  const unsavedGuard: Guard | null = open\n"
                          "    ? { onDiscard: () => {}, onKeep: () => {} }\n"
                          "    : null;\n"
                          "  return { unsavedGuard };\n"
                          "}\n"};
    f[n++] = (EILangFile){"src/tr/guard.test.tsx",
                          "import { renderHook } from \"@testing-library/react\";\n"
                          "import { useGuard } from \"./guard\";\n"
                          "export function viaHook() {\n"
                          "  const { result } = renderHook(() => useGuard(true));\n"
                          "  result.current.unsavedGuard!.onKeep();\n"
                          "}\n"
                          "export function viaPlain() {\n"
                          "  const g = useGuard(true);\n"
                          "  g.unsavedGuard!.onDiscard();\n"
                          "}\n"};
    f[n++] = (EILangFile){"src/tr/reqs.ts",
                          "import type { Req } from \"./types\";\n"
                          "export interface Draft { n: number }\n"
                          "export const REQS: readonly Req<Draft>[] = [\n"
                          "  { id: \"a\", isMet: (d) => d.n > 0 },\n"
                          "];\n"};
    f[n++] = (EILangFile){"src/tr/reqs.test.ts",
                          "import { REQS } from \"./reqs\";\n"
                          "export function viaList() {\n"
                          "  const found = REQS.find((r) => r.id === \"x\");\n"
                          "  found?.isMet({ n: 1 });\n"
                          "}\n"};
    for (int i = 0; i < pad && n < EI_TR_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    static const struct {
        const char *caller;
        const char *name;
        const char *qn;
        int want;
    } rows[] = {
        {"viaArrow", "defaultDeps", "tr.handle.defaultDeps", 1},
        {"viaArrow", "defaultDeps", "tr.handle.test.defaultDeps", 0},
        {"viaArrow", "facilities", "tr.handle.Deps.facilities", 1},
        {"viaFn", "makeDeps", "tr.handle.makeDeps", 1},
        {"viaFn", "facilities", "tr.handle.Deps.facilities", 1},
        {"viaBound", "rooms", "tr.handle.Deps.rooms", 1},
        {"viaInner", "plain", "tr.handle.plain", 1},
        {"viaWhole", "makeDeps", "tr.handle.makeDeps", 1},
        {"viaWhole", "rooms", "tr.handle.Deps.rooms", 1},
        {"viaHook", "onKeep", "tr.types.Guard.onKeep", 1},
        {"viaPlain", "onDiscard", "tr.types.Guard.onDiscard", 1},
        {"viaList", "isMet", "tr.types.Req.isMet", 1},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int ok = store != NULL;
    for (size_t i = 0; store && i < sizeof(rows) / sizeof(rows[0]); i++) {
        int got = ei_calls_to_any_qn(store, lp.project, rows[i].caller, rows[i].name, rows[i].qn);
        if ((rows[i].want && got < 1) || (!rows[i].want && got != 0)) {
            fprintf(stderr, "  [ts test reach pad=%d] %s->%s=%d (want %s)\n", pad, rows[i].caller,
                    rows[i].qn, got, rows[i].want ? ">=1" : "0");
            ok = 0;
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_ts_test_reach) {
    int sequential_ok = ei_ts_test_reach_case(0);
    int parallel_ok = ei_ts_test_reach_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* A CommonJS whole-module binding (`const h = require("./helpers")`) whose `h.format()`
 * matches by suffix a `format` that the folder defines twice (`helpers/a.js`,
 * `helpers/b.js`) links to neither; a unique one (`u.parseIt()`) keeps its link. And a
 * barrel that default-imports a module and star-re-exports it (`import Button from
 * "./Button"; export * from "./Button"`) still binds its own import: `Button()` there
 * links to the default-exported function. */
static int ei_js_require_ambiguous_case(int pad) {
    enum { EI_RQ_BASE = 11, EI_RQ_MAX = EI_RQ_BASE + 64 };
    static char names[EI_RQ_MAX][32];
    EILangFile f[EI_RQ_MAX];
    int n = 0;
    f[n++] = (EILangFile){"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"};
    f[n++] = (EILangFile){"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\"}}\n"};
    f[n++] = (EILangFile){"src/helpers/a.js", "function format(x) {\n  return String(x);\n}\n"
                                              "module.exports = { format };\n"};
    f[n++] = (EILangFile){"src/helpers/b.js", "function format(x) {\n  return \"b\" + x;\n}\n"
                                              "module.exports = { format };\n"};
    f[n++] = (EILangFile){"src/helpers/index.js",
                          "module.exports = { ...require(\"./a\"), ...require(\"./b\") };\n"};
    f[n++] = (EILangFile){"src/uniq/p.js", "function parseIt(x) {\n  return Number(x);\n}\n"
                                           "module.exports = { parseIt };\n"};
    f[n++] = (EILangFile){"src/uniq/index.js", "module.exports = { ...require(\"./p\") };\n"};
    f[n++] = (EILangFile){"src/svc.js",
                          "const h = require(\"./helpers\");\nconst u = require(\"./uniq\");\n\n"
                          "function runFmt() {\n  return h.format(1);\n}\n\n"
                          "function runParse() {\n  return u.parseIt(\"1\");\n}\n\n"
                          "module.exports = { runFmt, runParse };\n"};
    f[n++] = (EILangFile){"src/ui/Button.ts",
                          "export default function Button(): string {\n  return \"b\";\n}\n"};
    f[n++] = (EILangFile){"src/ui/index.ts",
                          "import Button from \"./Button\";\nexport * from \"./Button\";\n\n"
                          "export function wrap(): string {\n  return Button();\n}\n"};
    for (int i = 0; i < pad && n < EI_RQ_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.ts", i);
        f[n] = (EILangFile){names[n], "export function filler(): number {\n  return 0;\n}\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int fmt_a = store ? ei_calls_to_any_qn(store, lp.project, "runFmt", "format", "helpers.a.format")
                      : -2;
    int fmt_b = store ? ei_calls_to_any_qn(store, lp.project, "runFmt", "format", "helpers.b.format")
                      : -2;
    int parse = store ? ei_calls_to_any_qn(store, lp.project, "runParse", "parseIt",
                                           "uniq.p.parseIt")
                      : -2;
    int button = store ? ei_calls_to_any_qn(store, lp.project, "wrap", "Button", "ui.Button.Button")
                       : -2;
    int ok = fmt_a <= 0 && fmt_b <= 0 && parse == 1 && button == 1;
    if (!ok) {
        fprintf(stderr,
                "  [js require ambiguous pad=%d] runFmt->helpers.a.format=%d b.format=%d "
                "(want 0 or -1); runParse->uniq.p.parseIt=%d wrap->ui.Button.Button=%d "
                "(want 1 1)\n",
                pad, fmt_a, fmt_b, parse, button);
        if (store) {
            ei_dump_calls_from(store, lp.project, "runFmt");
            ei_dump_calls_from(store, lp.project, "wrap");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-11-01: CommonJS whole-module binding keeps an ambiguous suffix match -> red both legs, runFmt->helpers.a.format=1, runParse and wrap kept
// not mutation-proven 2026-11-01: the import definer skipping only re-exports again stays green: wrap->ui.Button.Button=1 either way (the old build already links it)
TEST(ei_js_require_ambiguous_suffix_refused) {
    int sequential_ok = ei_js_require_ambiguous_case(0);
    int parallel_ok = ei_js_require_ambiguous_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

// mutation-checked 2026-10-30: resolver's typed-unindexed row not emitted -> red, boot->start=1 show->render=1 (want 0), again->start stays 1
// mutation-checked 2026-10-30: pipeline gate on that row off -> red, boot->start=1 show->render=1 (want 0), again->start stays 1
TEST(ei_ts_typed_unindexed_receiver_never_same_file) {
    ASSERT_TRUE(ei_ts_typed_unindexed_receiver_case());
    PASS();
}

/* A test gets its service from a factory in another file
 * (`const { service } = makeService(); service.detail()`), an API server's
 * fixtures shape. The factory is unannotated and returns an object literal, so
 * its return type is inferred in its own file and published for others. Two
 * factories: a sibling (`./svc`) and one in a subfolder (`../svc`). The
 * published form keeps only project-class members, so in its OWN file the full
 * inference must still win: `makeLocal` returns `mem`, typed by an
 * intersection (a SaaS app's `memoryApplied(): Store & { rows }`), and
 * `testLocal` calls through it. The factory's class is named through its
 * file's own imports, as a call's would be, so four more spellings link: an
 * ESM `.js` specifier, a barrel, a `@/` path alias and a renamed import. The
 * shape is never saved as a factory's declared return type. */
static int ei_ts_factory_return_case(void) {
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json",
         "{\"compilerOptions\":{\"baseUrl\":\".\",\"paths\":{\"@/*\":[\"src/*\"]}}}\n"},
        {"src/kit/index.ts", "export { Svc } from \"../svc\";\n"},
        {"src/test/more.ts",
         "import { Svc } from \"../svc.js\";\n"
         "import { Svc as Barreled } from \"../kit\";\n"
         "import { Svc as Aliased } from \"@/svc\";\n\n"
         "export function makeEsm() {\n  const esm = new Svc();\n  return { esm };\n}\n"
         "export function makeKit() {\n  const kit = new Barreled();\n  return { kit };\n}\n"
         "export function makeAlias() {\n  const al = new Aliased();\n  return { al };\n}\n"},
        {"src/svc.ts", "export class Svc {\n  detail(): number {\n    return 1;\n  }\n"
                       "  other(): number {\n    return 2;\n  }\n}\n"},
        {"src/svc.fixtures.ts",
         "import { Svc } from \"./svc\";\n\n"
         "export function makeService() {\n  const service = new Svc();\n"
         "  const prisma = { x: 1 };\n  return { service, prisma };\n}\n"
         "function memSvc(): Svc & { rows: number } {\n"
         "  return Object.assign(new Svc(), { rows: 1 });\n}\n"
         "function makeLocal() {\n  const service = new Svc();\n  const mem = memSvc();\n"
         "  return { service, mem };\n}\n"
         "export function testLocal() {\n  const { mem } = makeLocal();\n  return mem.other();\n}\n"},
        {"src/test/make.ts",
         "import { Svc } from \"../svc\";\n\n"
         "export function makeOther() {\n  const svc = new Svc();\n  return { svc };\n}\n"},
        /* A member declared as a project interface (a fake typed by its port). */
        {"src/repo.ts", "export interface UserRepo {\n  save(): number;\n}\n"
                        "export class FakeRepo implements UserRepo {\n"
                        "  save(): number {\n    return 1;\n  }\n}\n"},
        {"src/test/repo.ts",
         "import { UserRepo, FakeRepo } from \"../repo\";\n\n"
         "export function makeRepo() {\n  const repo: UserRepo = new FakeRepo();\n"
         "  return { repo };\n}\n"},
        {"src/repo.spec.ts",
         "import { makeRepo } from \"./test/repo\";\n\n"
         "export function testRepo() {\n  const { repo } = makeRepo();\n  return repo.save();\n}\n"},
        {"src/svc.spec.ts",
         "import { makeService } from \"./svc.fixtures\";\n"
         "import { makeOther } from \"./test/make\";\n"
         "import { makeEsm, makeKit, makeAlias } from \"./test/more\";\n\n"
         "export function testDetail() {\n  const { service } = makeService();\n"
         "  return service.detail();\n}\n"
         "export function testOther() {\n  const { svc } = makeOther();\n"
         "  return svc.other();\n}\n"
         "export function testEsm() {\n  const { esm } = makeEsm();\n  return esm.detail();\n}\n"
         "export function testKit() {\n  const { kit } = makeKit();\n  return kit.detail();\n}\n"
         "export function testAlias() {\n  const { al } = makeAlias();\n"
         "  return al.detail();\n}\n"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    int detail =
        store ? ei_calls_to_any_qn(store, lp.project, "testDetail", "detail", "svc.Svc.detail") : -2;
    int other =
        store ? ei_calls_to_any_qn(store, lp.project, "testOther", "other", "svc.Svc.other") : -2;
    int local =
        store ? ei_calls_to_any_qn(store, lp.project, "testLocal", "other", "svc.Svc.other") : -2;
    int esm =
        store ? ei_calls_to_any_qn(store, lp.project, "testEsm", "detail", "svc.Svc.detail") : -2;
    int kit =
        store ? ei_calls_to_any_qn(store, lp.project, "testKit", "detail", "svc.Svc.detail") : -2;
    int alias =
        store ? ei_calls_to_any_qn(store, lp.project, "testAlias", "detail", "svc.Svc.detail") : -2;
    int iface =
        store ? ei_calls_to_any_qn(store, lp.project, "testRepo", "save", "repo.UserRepo.save") : -2;
    /* The private shape text must not reach any node's properties (it was
     * shown to users as the factory's declared return type). */
    int leaked = 0;
    const char *factories[] = {"makeService", "makeOther", "makeEsm", "makeKit", "makeAlias"};
    for (int k = 0; store && k < 5; k++) {
        cbm_node_t *nodes = NULL;
        int count = 0;
        if (cbm_store_find_nodes_by_name(store, lp.project, factories[k], &nodes, &count) ==
            CBM_STORE_OK) {
            for (int i = 0; i < count; i++) {
                if (nodes[i].properties_json && strstr(nodes[i].properties_json, "{=")) {
                    leaked++;
                    fprintf(stderr, "    %s props: %s\n", factories[k], nodes[i].properties_json);
                }
            }
            cbm_store_free_nodes(nodes, count);
        }
    }
    int ok = detail >= 1 && other >= 1 && local >= 1 && esm >= 1 && kit >= 1 && alias >= 1 &&
             iface >= 1 && leaked == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts factory return] testDetail->Svc.detail=%d testOther->Svc.other=%d "
                "testLocal->Svc.other=%d testEsm=%d testKit=%d testAlias=%d "
                "testRepo->UserRepo.save=%d (want >=1 each); shape in props=%d (want 0)\n",
                detail, other, local, esm, kit, alias, iface, leaked);
        if (store) {
            ei_dump_calls_from(store, lp.project, "testRepo");
        }
        const char *from[] = {"testDetail", "testOther", "testEsm", "testKit", "testAlias"};
        for (int i = 0; store && i < 5; i++) {
            ei_dump_calls_from(store, lp.project, from[i]);
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-28: publisher off / `{=` reader off -> red, detail=0 other=0
// mutation-checked 2026-10-28: object-literal return blocks same-file inference -> red, testLocal=0 only
// mutation-checked 2026-10-29: collector never resolves the shape -> red, detail/other/esm/kit/alias=0 (testLocal stays 1)
// mutation-checked 2026-10-29: shape saved as the declared return type again -> red, shape in props=5 and the cross-file links 0
// mutation-checked 2026-10-29: shape keeps Class members only -> red, testRepo->UserRepo.save=0 only
TEST(ei_ts_factory_return_links) {
    ASSERT_TRUE(ei_ts_factory_return_case());
    PASS();
}

/* `const m = await import('./x'); m.fn()` links to x.fn, with the local `m`
 * reused for a different module in each function (a SaaS app's e2e test
 * runner). A call on the wrong module (`m.seedB()` where m is ./lib/a) must
 * not land on b's seedB. */
static int ei_ts_dynamic_import_case(void) {
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json",
         "{\"compilerOptions\":{\"baseUrl\":\".\",\"paths\":{\"@/*\":[\"src/*\"]}}}\n"},
        {"src/lib/a.ts", "export function seedA(): number {\n  return 1;\n}\n"},
        {"src/lib/b.ts", "export function seedB(): number {\n  return 2;\n}\n"
                         "export function shared(): number {\n  return 3;\n}\n"},
        {"src/route.ts",
         "export async function one() {\n  const m = await import(\"./lib/a\");\n"
         "  return m.seedA();\n}\n"
         "export async function two() {\n  const m = await import(\"./lib/b\");\n"
         "  return m.seedB();\n}\n"
         "export async function three() {\n  const m = await import(\"@/lib/b\");\n"
         "  return m.shared();\n}\n"
         "export async function four() {\n  const m = await import(\"./lib/a\");\n"
         "  return m.seedB();\n}\n"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    int one = store ? ei_calls_to_qn(store, lp.project, "one", "seedA", "lib.a.seedA") : -2;
    int two = store ? ei_calls_to_qn(store, lp.project, "two", "seedB", "lib.b.seedB") : -2;
    int three = store ? ei_calls_to_qn(store, lp.project, "three", "shared", "lib.b.shared") : -2;
    int four = store ? ei_calls_to_qn(store, lp.project, "four", "seedB", "lib.b.seedB") : -2;
    int ok = one >= 1 && two >= 1 && three >= 1 && four == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts dynamic import] one->a.seedA=%d two->b.seedB=%d three->b.shared=%d "
                "(want >=1 each) four->b.seedB=%d (want 0)\n",
                one, two, three, four);
        const char *from[] = {"one", "two", "three", "four"};
        for (int i = 0; store && i < 4; i++) {
            ei_dump_calls_from(store, lp.project, from[i]);
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-28: `await import()` evaluates to no module type -> red, one/two/three = 0 (four stays 0)
// mutation-checked 2026-10-28: member calls on a module-typed binding not resolved -> red, one/two/three = 0
TEST(ei_ts_dynamic_import_links) {
    ASSERT_TRUE(ei_ts_dynamic_import_case());
    PASS();
}

/* A component that is only another name for a library part
 * (`export const Dialog = DialogPrimitive.Root`) is rendered by the pages that
 * use OUR Dialog: imported directly, through a barrel, and inside its own
 * file (`<DialogPortal/>`). A package component stays unlinked, and does not
 * land on a same-named project function. */
static int ei_ts_component_alias_case(void) {
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\",\"jsx\":\"react-jsx\"}}\n"},
        {"src/ui/dialog.tsx",
         "import * as DialogPrimitive from \"some-dialog-lib\";\n\n"
         "export const Dialog = DialogPrimitive.Root;\n"
         "export const DialogPortal = DialogPrimitive.Portal;\n\n"
         "export function DialogContent() {\n  return <DialogPortal />;\n}\n"},
        {"src/ui/index.ts", "export { Dialog } from \"./dialog\";\n"},
        {"src/other/Toaster.tsx", "export function Toaster() {\n  return <i />;\n}\n"},
        {"src/app.tsx",
         "import { Dialog } from \"./ui/dialog\";\n"
         "import { Toaster } from \"some-toast-lib\";\n\n"
         "export function Page() {\n  return <Dialog />;\n}\n"
         "export function ToastPage() {\n  return <Toaster />;\n}\n"},
        {"src/app2.tsx",
         "import { Dialog } from \"./ui\";\n\n"
         "export function BarrelPage() {\n  return <Dialog />;\n}\n"},
        /* Renamed and default imports of an alias, where the module also
         * exports the importer's LOCAL name: never that other export. */
        {"src/ui/sheet.tsx",
         "import * as P from \"some-dialog-lib\";\n\n"
         "export const Drawer = P.Root;\nexport const Sheet = P.Portal;\n"
         "export default Drawer;\n"},
        {"src/app3.tsx",
         "import { Drawer as Sheet } from \"./ui/sheet\";\n\n"
         "export function RenamedPage() {\n  return <Sheet />;\n}\n"},
        {"src/app4.tsx",
         "import Sheet from \"./ui/sheet\";\n\n"
         "export function DefaultPage() {\n  return <Sheet />;\n}\n"},
        /* A default-exported CLASS component (WebFrontend's ErrorBoundary):
         * the import binds the class. A default-exported Variable named like
         * its file stays unlinked, and never lands on the module node. (A
         * default import of a class under ANOTHER name is not linked, and
         * was not before either.) */
        {"src/ui/guard.tsx",
         "import * as React from \"react\";\n\n"
         "class Guard extends React.Component {\n  render() {\n    return <i />;\n  }\n}\n"
         "export default Guard;\n"},
        {"src/app5.tsx",
         "import Guard from \"./ui/guard\";\n\n"
         "export function GuardPage() {\n  return <Guard />;\n}\n"},
        {"src/ui/Panel.tsx",
         "import * as P from \"some-dialog-lib\";\n\n"
         "const Panel = P.Root;\nexport default Panel;\n"},
        {"src/app7.tsx",
         "import Panel from \"./ui/Panel\";\n\n"
         "export function PanelPage() {\n  return <Panel />;\n}\n"},
        /* A named import of an alias whose FILE is named like it (`Card.tsx`
         * exporting `Card`), directly and through `export *`: the alias, never
         * the module. */
        {"src/ui/Card.tsx",
         "import * as P from \"some-dialog-lib\";\n\nexport const Card = P.Root;\n"},
        {"src/kit2/index.ts", "export * from \"../ui/Card\";\n"},
        {"src/app8.tsx",
         "import { Card } from \"./ui/Card\";\n\n"
         "export function CardPage() {\n  return <Card />;\n}\n"},
        {"src/app9.tsx",
         "import { Card } from \"./kit2\";\n\n"
         "export function CardBarrelPage() {\n  return <Card />;\n}\n"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    int renamed_wrong =
        store ? ei_calls_to_any_qn(store, lp.project, "RenamedPage", "Sheet", "ui.sheet.Sheet")
              : -2;
    int default_wrong =
        store ? ei_calls_to_any_qn(store, lp.project, "DefaultPage", "Sheet", "ui.sheet.Sheet")
              : -2;
    int direct = store ? ei_calls_to_any_qn(store, lp.project, "Page", "Dialog", "ui.dialog.Dialog")
                       : -2;
    int barrel = store ? ei_calls_to_any_qn(store, lp.project, "BarrelPage", "Dialog",
                                            "ui.dialog.Dialog")
                       : -2;
    int own = store ? ei_calls_to_any_qn(store, lp.project, "DialogContent", "DialogPortal",
                                         "ui.dialog.DialogPortal")
                    : -2;
    int pkg = store ? ei_calls_to_any_qn(store, lp.project, "ToastPage", "Toaster",
                                         "other.Toaster.Toaster")
                    : -2;
    int cls = store ? ei_calls_to_any_qn(store, lp.project, "GuardPage", "Guard", "ui.guard.Guard")
                    : -2;
    int panel_wrong = store ? ei_calls_from_count(store, lp.project, "PanelPage") : -2;
    int card = store ? ei_calls_to_any_qn(store, lp.project, "CardPage", "Card", "ui.Card.Card")
                     : -2;
    int card_all = store ? ei_calls_from_count(store, lp.project, "CardPage") : -2;
    int card_kit = store ? ei_calls_to_any_qn(store, lp.project, "CardBarrelPage", "Card",
                                              "ui.Card.Card")
                         : -2;
    int card_kit_all = store ? ei_calls_from_count(store, lp.project, "CardBarrelPage") : -2;
    int ok = direct >= 1 && barrel >= 1 && own >= 1 && pkg == 0 && renamed_wrong == 0 &&
             default_wrong == 0 && cls >= 1 && panel_wrong == 0 && card >= 1 &&
             card_all == card && card_kit >= 1 && card_kit_all == card_kit;
    if (!ok) {
        fprintf(stderr,
                "  [ts component alias] Page->Dialog=%d BarrelPage->Dialog=%d "
                "DialogContent->DialogPortal=%d GuardPage->Guard=%d (want >=1 each) "
                "ToastPage->project Toaster=%d RenamedPage->Sheet=%d DefaultPage->Sheet=%d "
                "PanelPage calls=%d (want 0 each) CardPage->Card=%d of %d calls, "
                "CardBarrelPage->Card=%d of %d calls (want >=1, all of them)\n",
                direct, barrel, own, cls, pkg, renamed_wrong, default_wrong, panel_wrong, card,
                card_all, card_kit, card_kit_all);
        if (store) {
            ei_dump_calls_from(store, lp.project, "CardPage");
            ei_dump_calls_from(store, lp.project, "CardBarrelPage");
            ei_dump_calls_from(store, lp.project, "GuardPage");
            ei_dump_calls_from(store, lp.project, "PanelPage");
            ei_dump_calls_from(store, lp.project, "Page");
            ei_dump_calls_from(store, lp.project, "BarrelPage");
            ei_dump_calls_from(store, lp.project, "DialogContent");
            ei_dump_calls_from(store, lp.project, "ToastPage");
            ei_dump_calls_from(store, lp.project, "RenamedPage");
            ei_dump_calls_from(store, lp.project, "DefaultPage");
        }
    }
    ei_cleanup(&lp, store);
    return ok;
}

// mutation-checked 2026-10-28: no alias row for an imported tag -> red, Page->Dialog = 0 and BarrelPage->Dialog = 0
// mutation-checked 2026-10-28: no alias row for an own-file tag -> red, DialogContent->DialogPortal = 0
// mutation-checked 2026-10-29: alias row ignores how the tag was imported -> red, RenamedPage->Sheet=1 and DefaultPage->Sheet=1
// mutation-checked 2026-10-29: default imports not told apart -> red, DefaultPage->Sheet=1 only
// mutation-checked 2026-10-29: value-is-the-class clause off -> red, GuardPage->Guard=0 only
// mutation-checked 2026-10-29: whole alias gate off (pre-R3) -> red, PanelPage calls=1 (the module node), RenamedPage/DefaultPage->Sheet=1
// mutation-checked 2026-10-29: module-named-like-the-alias not renamed to its export -> red, CardPage/CardBarrelPage->Card=0 of 1 (both on module src.ui.Card)
TEST(ei_ts_component_alias_links) {
    ASSERT_TRUE(ei_ts_component_alias_case());
    PASS();
}

/* A default import, and a barrel's `export { default as Y } from`, reach the
 * declaration the module default-exports, in each of the three spellings
 * (`export default function X`, `export default X;`, `export { X as default }`).
 * The barrel case is WebFrontend's icons index. */
static int ei_ts_default_export_case(void) {
    EILangFile f[] = {
        {"package.json", "{\"name\":\"fx-app\",\"version\":\"1.0.0\"}\n"},
        {"tsconfig.json", "{\"compilerOptions\":{\"baseUrl\":\".\",\"jsx\":\"react-jsx\"}}\n"},
        {"src/ui/Logo.tsx", "export default function Logo() {\n  return <svg />;\n}\n"},
        {"src/ui/Mark.tsx", "function Mark() {\n  return <i />;\n}\nexport default Mark;\n"},
        {"src/ui/Pin.tsx", "function Pin() {\n  return <b />;\n}\nexport { Pin as default };\n"},
        {"src/lib/fmt.ts", "export default function formatIt(x: number): string {\n"
                           "  return String(x);\n}\n"},
        {"src/icons/index.ts", "export { default as PinIcon } from \"../ui/Pin\";\n"},
        {"src/lib/cfg.ts", "export const CFG = {\n  isOn(): boolean {\n    return true;\n  },\n};\n"
                           "export default CFG;\n"},
        /* A barrel default-exporting an IMPORTED name beside `export *` from a
         * module that declares the same name: never the star's one. */
        {"src/dlg/Root.tsx", "export default function Root() {\n  return <i />;\n}\n"},
        {"src/dlg/parts.tsx", "export function Root() {\n  return <b />;\n}\n"},
        {"src/dlg/index.ts",
         "import Root from \"./Root\";\nexport * from \"./parts\";\nexport default Root;\n"},
        {"src/app2.tsx",
         "import { default as Dlg } from \"./dlg\";\n\n"
         "export function DlgPage() {\n  return <Dlg />;\n}\n"},
        {"src/app.tsx",
         "import Logo from \"./ui/Logo\";\n"
         "import TheMark from \"./ui/Mark\";\n"
         "import { PinIcon } from \"./icons\";\n"
         "import fmt from \"./lib/fmt\";\n"
         "import CFG from \"./lib/cfg\";\n\n"
         "export function LogoPage() {\n  return <Logo />;\n}\n"
         "export function MarkPage() {\n  return <TheMark />;\n}\n"
         "export function IconPage() {\n  return <PinIcon />;\n}\n"
         "export function show() {\n  return fmt(1);\n}\n"
         "export function useCfg() {\n  return CFG.isOn();\n}\n"},
    };
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, (int)(sizeof(f) / sizeof(f[0])));
    /* useCfg: a default-exported OBJECT keeps the module binding, so its held
     * method (an untyped literal's, named `module.isOn`) still resolves
     * (WebFrontend google-maps.ts). */
    const char *from[] = {"LogoPage", "MarkPage", "IconPage", "show", "useCfg"};
    const char *name[] = {"Logo", "Mark", "Pin", "formatIt", "isOn"};
    const char *qn[] = {"ui.Logo.Logo", "ui.Mark.Mark", "ui.Pin.Pin", "lib.fmt.formatIt",
                        "lib.cfg.isOn"};
    int got[5];
    int ok = 1;
    for (int i = 0; i < 5; i++) {
        got[i] = store ? ei_calls_to_qn(store, lp.project, from[i], name[i], qn[i]) : -2;
        ok = ok && got[i] >= 1;
    }
    int star_wrong =
        store ? ei_calls_to_any_qn(store, lp.project, "DlgPage", "Root", "dlg.parts.Root") : -2;
    ok = ok && star_wrong == 0;
    if (!ok) {
        fprintf(stderr,
                "  [ts default export] LogoPage->Logo=%d MarkPage->Mark=%d IconPage->Pin=%d "
                "show->formatIt=%d useCfg->isOn=%d (want >=1 each) DlgPage->parts.Root=%d "
                "(want 0)\n",
                got[0], got[1], got[2], got[3], got[4], star_wrong);
        if (store) {
            ei_dump_calls_from(store, lp.project, "DlgPage");
        }
        for (int i = 0; store && i < 5; i++) {
            ei_dump_calls_from(store, lp.project, from[i]);
        }
    }
    /* The quick refresh: only the importer is edited, so the default-exporting
     * files are File proxies and must carry "ts_default" (cbm_delta_preseed). */
    if (store) {
        cbm_store_close(store);
        store = NULL;
    }
    ei_put_file(lp.tmpdir, "src/app.tsx", "ab", "// edited\n");
    cbm_pipeline_incremental_test_reset_faults();
    cbm_pipeline_t *p = cbm_pipeline_new(lp.tmpdir, lp.dbpath, CBM_MODE_FULL);
    int rc = p ? cbm_pipeline_run(p) : -1;
    if (p) {
        cbm_pipeline_free(p);
    }
    cbm_incremental_route_t route = cbm_pipeline_incremental_test_last_route();
    store = cbm_store_open_path(lp.dbpath);
    int again[5];
    int inc_ok = rc == 0 && route == CBM_INCREMENTAL_ROUTE_CLOSURE_REPAIR;
    for (int i = 0; i < 5; i++) {
        again[i] = store ? ei_calls_to_qn(store, lp.project, from[i], name[i], qn[i]) : -2;
        inc_ok = inc_ok && again[i] >= 1;
    }
    if (!inc_ok) {
        fprintf(stderr,
                "  [ts default export, after refresh] rc=%d route=%d (want %d) LogoPage->Logo=%d "
                "MarkPage->Mark=%d IconPage->Pin=%d show->formatIt=%d useCfg->isOn=%d "
                "(want >=1 each)\n",
                rc, (int)route, (int)CBM_INCREMENTAL_ROUTE_CLOSURE_REPAIR, again[0], again[1],
                again[2], again[3], again[4]);
    }
    ei_cleanup(&lp, store);
    return ok && inc_ok;
}

// mutation-checked 2026-10-28: ts_default never stored -> red, Mark/Pin/formatIt = 0 (full and after refresh)
// mutation-checked 2026-10-28: re-export walk does not map `default` -> red, IconPage->Pin = 0
// mutation-checked 2026-10-28: a default import binds the module again -> red, MarkPage->Mark = 0 and show->formatIt = 0
// mutation-checked 2026-10-28: quick-refresh File proxies drop ts_default -> red after the refresh only, Mark/Pin/formatIt = 0
// mutation-checked 2026-10-28: import binds a non-callable definition (Variable) too -> red, useCfg->isOn = 0 (full and after refresh)
// mutation-checked 2026-10-29: a default-export name searched through `export *` again -> red, DlgPage->parts.Root=1
TEST(ei_ts_default_export_links_to_declaration) {
    ASSERT_TRUE(ei_ts_default_export_case());
    PASS();
}

// mutation-checked 2026-10-28: JSX resolver fails closed on a root-scope binding again -> red, Page->Card = 0 and Page->Badge = 0
TEST(ei_ts_own_file_const_component_links) {
    ASSERT_TRUE(ei_ts_own_file_const_component_case());
    PASS();
}

TEST(ei_ts_renamed_import_links_to_definition) {
    ASSERT_TRUE(ei_ts_renamed_import_case());
    PASS();
}

// mutation-checked 2026-10-28: saved imports not restored before calls resolve -> red, TOGETHER Page->sendEmail after=0 (all else holds)
TEST(ei_ts_barrel_survives_incremental_refresh) {
    int page_ok = ei_ts_barrel_incremental_case(EI_INCR_PAGE);
    int together_ok = ei_ts_barrel_incremental_case(EI_INCR_TOGETHER);
    int repoint_ok = ei_ts_barrel_incremental_case(EI_INCR_REPOINT);
    ASSERT_TRUE(page_ok);
    ASSERT_TRUE(together_ok);
    ASSERT_TRUE(repoint_ok);
    PASS();
}

// mutation-checked 2026-10-27: dropped the ts_exports check in ts_reexport_walk -> red, caller->kit.button.Button = 1 and caller->kit2.pick.Pick = 1 (want 0)
TEST(ei_ts_explicit_export_shadows_star) {
    ASSERT_TRUE(ei_ts_explicit_export_shadows_star_case());
    PASS();
}
TEST(ei_ts_barrel_reexport_resolves_to_definer) {
    int sequential_ok = ei_ts_barrel_reexport_case(0);
    int parallel_ok = ei_ts_barrel_reexport_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* Base-class helper: INHERITS edges out of the (single) Class named `src`
 * (return value), and how many land on a node whose QN ends with
 * `want_qn_suffix` (*to_want); -1 when the class is missing. */
static int ei_inherits_out(cbm_store_t *store, const char *project, const char *src,
                           const char *want_qn_suffix, int *to_want) {
    *to_want = 0;
    cbm_node_t *nodes = NULL;
    int count = 0;
    if (cbm_store_find_nodes_by_name(store, project, src, &nodes, &count) != CBM_STORE_OK) {
        return -1;
    }
    int64_t id = 0;
    for (int i = 0; i < count; i++) {
        if (nodes[i].label && strcmp(nodes[i].label, "Class") == 0) {
            id = nodes[i].id;
        }
    }
    cbm_store_free_nodes(nodes, count);
    if (id == 0) {
        return -1;
    }
    cbm_edge_t *edges = NULL;
    int n = 0;
    if (cbm_store_find_edges_by_source_type(store, id, "INHERITS", &edges, &n) != CBM_STORE_OK) {
        return -1;
    }
    size_t wl = strlen(want_qn_suffix);
    for (int i = 0; i < n; i++) {
        cbm_node_t tgt = {0};
        if (cbm_store_find_node_by_id(store, edges[i].target_id, &tgt) == CBM_STORE_OK &&
            tgt.qualified_name) {
            size_t ql = strlen(tgt.qualified_name);
            if (ql >= wl && strcmp(tgt.qualified_name + ql - wl, want_qn_suffix) == 0) {
                (*to_want)++;
            }
        }
        cbm_node_free_fields(&tgt);
    }
    cbm_store_free_edges(edges, n);
    return n;
}

/* Count one exact method-to-method OVERRIDE in this fixture's testcases.py.
 * Missing endpoints or a failed edge query are fixture failures, not zero. */
static int ei_testcases_override(cbm_store_t *store, const char *project, const char *source,
                                 const char *target) {
    char source_qn[512];
    char target_qn[512];
    snprintf(source_qn, sizeof(source_qn), "%s.pkg.test.testcases.%s", project, source);
    snprintf(target_qn, sizeof(target_qn), "%s.pkg.test.testcases.%s", project, target);
    cbm_node_t src = {0};
    cbm_node_t tgt = {0};
    int found_src = cbm_store_find_node_by_qn(store, project, source_qn, &src);
    int found_tgt = cbm_store_find_node_by_qn(store, project, target_qn, &tgt);
    int matches = -1;
    if (found_src == CBM_STORE_OK && found_tgt == CBM_STORE_OK) {
        cbm_edge_t *edges = NULL;
        int count = 0;
        if (cbm_store_find_edges_by_source_type(store, src.id, "OVERRIDE", &edges, &count) ==
            CBM_STORE_OK) {
            matches = 0;
            for (int i = 0; i < count; i++) {
                matches += edges[i].target_id == tgt.id;
            }
        }
        cbm_store_free_edges(edges, count);
    }
    cbm_node_free_fields(&src);
    cbm_node_free_fields(&tgt);
    return matches;
}

/* The django shape (django/test/testcases.py): `class SimpleTestCase(
 * unittest.TestCase)` names the STDLIB base through `import unittest`, an
 * external module. The registry fell through to a short-name strategy and
 * bound it to the project's own `TestCase` -- which itself descends from
 * SimpleTestCase, so the graph grew an inheritance CYCLE
 * (SimpleTestCase -> TestCase -> TransactionTestCase -> SimpleTestCase) and a
 * fabricated OVERRIDE (SimpleTestCase.setUp -> TestCase.setUp). Same family
 * as #2127: a name bound by an external import can never denote a same-named
 * project symbol. Controls: the project bases (same-module, relative
 * `from .testcases import TestCase`, dotted `pkg.test.models.Base` through a
 * project `import`) keep their edge. `pad` > MIN_FILES_FOR_PARALLEL(50) runs
 * the parallel resolver; 0 the sequential one. */
static int ei_py_external_base_case(int pad) {
    enum { EI_BASE_FIXED = 7, EI_BASE_MAX = EI_BASE_FIXED + 64 };
    static char names[EI_BASE_MAX][32];
    EILangFile f[EI_BASE_MAX];
    int n = 0;
    f[n++] = (EILangFile){"pkg/__init__.py", ""};
    f[n++] = (EILangFile){"pkg/test/__init__.py", ""};
    f[n++] = (EILangFile){"pkg/test/testcases.py", "import unittest\n\n\n"
                                                   "class SimpleTestCase(unittest.TestCase):\n"
                                                   "    def setUp(self):\n        pass\n\n\n"
                                                   "class TransactionTestCase(SimpleTestCase):\n"
                                                   "    pass\n\n\n"
                                                   "class TestCase(TransactionTestCase):\n"
                                                   "    def setUp(self):\n        pass\n"};
    f[n++] = (EILangFile){"pkg/test/models.py", "class Base:\n    pass\n"};
    f[n++] = (EILangFile){"pkg/test/suite.py", "import pkg.test.models\n"
                                               "from .testcases import TestCase\n\n\n"
                                               "class RelativeUser(TestCase):\n    pass\n\n\n"
                                               "class DottedLocal(pkg.test.models.Base):\n"
                                               "    pass\n"};
    f[n++] = (EILangFile){"pkg/test/stdbare.py", "from unittest import TestCase\n\n\n"
                                                 "class BareStd(TestCase):\n    pass\n"};
    f[n++] = (EILangFile){"pkg/test/stdalias.py", "import unittest as ut\n\n\n"
                                                  "class AliasStd(ut.TestCase):\n    pass\n"};
    for (int i = 0; i < pad && n < EI_BASE_MAX; i++) {
        snprintf(names[n], sizeof(names[n]), "pad/mod_%02d.py", i);
        f[n] = (EILangFile){names[n], "def filler():\n    return 0\n"};
        n++;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, n);
    int w = 0;
    int simple = store ? ei_inherits_out(store, lp.project, "SimpleTestCase", ".TestCase", &w) : -1;
    int bare = store ? ei_inherits_out(store, lp.project, "BareStd", ".TestCase", &w) : -1;
    int alias = store ? ei_inherits_out(store, lp.project, "AliasStd", ".TestCase", &w) : -1;
    int w_tx = 0;
    int w_tc = 0;
    int w_rel = 0;
    int w_dot = 0;
    int tx = store ? ei_inherits_out(store, lp.project, "TransactionTestCase",
                                     "testcases.SimpleTestCase", &w_tx)
                   : -1;
    int tc = store ? ei_inherits_out(store, lp.project, "TestCase", "testcases.TransactionTestCase",
                                     &w_tc)
                   : -1;
    int rel = store
                  ? ei_inherits_out(store, lp.project, "RelativeUser", "testcases.TestCase", &w_rel)
                  : -1;
    int dot = store ? ei_inherits_out(store, lp.project, "DottedLocal", "models.Base", &w_dot) : -1;
    int overrides = store ? cbm_store_count_edges_by_type(store, lp.project, "OVERRIDE") : -1;
    /* #1278: TransactionTestCase declares no setUp. The nearest declaring
     * project ancestor of TestCase.setUp is SimpleTestCase.setUp. The missing
     * external INHERITS edge must still forbid the reverse override. */
    int forward = store ? ei_testcases_override(store, lp.project, "TestCase.setUp",
                                                "SimpleTestCase.setUp")
                        : -1;
    int reverse = store ? ei_testcases_override(store, lp.project, "SimpleTestCase.setUp",
                                                "TestCase.setUp")
                        : -1;
    int ok = simple == 0 && bare == 0 && alias == 0 && tx == 1 && w_tx == 1 && tc == 1 &&
             w_tc == 1 && rel == 1 && w_rel == 1 && dot == 1 && w_dot == 1 && overrides == 1 &&
             forward == 1 && reverse == 0;
    if (!ok) {
        fprintf(stderr,
                "  [py-ext-base pad=%d] external bases SimpleTestCase=%d BareStd=%d AliasStd=%d "
                "(want 0/0/0); project bases Transaction=%d/%d TestCase=%d/%d Relative=%d/%d "
                "Dotted=%d/%d (want 1/1 each); OVERRIDE=%d (want 1); "
                "forward=%d reverse=%d (want 1/0)\n",
                pad, simple, bare, alias, tx, w_tx, tc, w_tc, rel, w_rel, dot, w_dot, overrides,
                forward, reverse);
    }
    ei_cleanup(&lp, store);
    return ok;
}

TEST(ei_py_external_base_never_inherits_project_class) {
    /* Both legs run before asserting so a failure diagnoses both drivers. */
    int sequential_ok = ei_py_external_base_case(0);
    int parallel_ok = ei_py_external_base_case(60);
    ASSERT_TRUE(sequential_ok);
    ASSERT_TRUE(parallel_ok);
    PASS();
}

/* C++: header include should resolve to the header file node, not the same-stem
 * source node. Also exercises angle-bracket include resolution. */
TEST(ei_cpp_header_include_targets_header_file) {
    static const EILangFixtureFile fixture_files[] = {
        {"main.cpp"},           {"NodeController.h"},     {"NodeController.cpp"},
        {"SystemController.h"}, {"SystemController.cpp"},
    };

    EILangProj lp;
    cbm_store_t *store =
        ei_index_fixture_files(&lp, "tests/fixtures/cpp_include", fixture_files,
                               (int)(sizeof(fixture_files) / sizeof(fixture_files[0])));
    ASSERT_NOT_NULL(store);

    int64_t main_id = ei_node_id_for_file_label(store, lp.project, "main.cpp", "File");
    int64_t node_source_id =
        ei_node_id_for_file_label(store, lp.project, "NodeController.cpp", "File");
    int64_t system_source_id =
        ei_node_id_for_file_label(store, lp.project, "SystemController.cpp", "File");

    ASSERT_GT(main_id, 0);
    ASSERT_GT(node_source_id, 0);
    ASSERT_GT(system_source_id, 0);

    cbm_edge_t *edges = NULL;
    int edge_count = 0;
    int rc = cbm_store_find_edges_by_source_type(store, main_id, "IMPORTS", &edges, &edge_count);
    ASSERT_EQ(rc, CBM_STORE_OK);
    ASSERT_TRUE(edge_count >= 2);

    bool saw_node_header = false;
    bool saw_system_header = false;
    for (int i = 0; i < edge_count; i++) {
        cbm_node_t *target = (cbm_node_t *)calloc(1, sizeof(cbm_node_t));

        /* Pass target directly (no &) because it is already a pointer */
        ASSERT_EQ(cbm_store_find_node_by_id(store, edges[i].target_id, target), CBM_STORE_OK);
        ASSERT_EQ(edges[i].source_id, main_id);
        ASSERT_NEQ(edges[i].target_id, node_source_id);
        ASSERT_NEQ(edges[i].target_id, system_source_id);

        /* Use -> instead of . to access fields on a pointer */
        if (target->file_path && strcmp(target->file_path, "NodeController.h") == 0) {
            saw_node_header = true;
        }
        if (target->file_path && strcmp(target->file_path, "SystemController.h") == 0) {
            saw_system_header = true;
        }

        /* Free the node inside the loop */
        cbm_store_free_nodes(target, 1);
    }
    cbm_store_free_edges(edges, edge_count);

    ASSERT_TRUE(saw_node_header);
    ASSERT_TRUE(saw_system_header);

    ei_cleanup(&lp, store);
    PASS();
}

/* Scala packages do not have to mirror the repository path. Concrete imports
 * must resolve to the symbol declared in the source package, while package
 * wildcards may only resolve inside that exact package. External wildcards
 * must fail closed instead of selecting an unrelated same-name node. */
TEST(ei_scala_package_imports_ignore_physical_layout) {
    static const EILangFile f[] = {
        {"modules/model/src/odd/layout/Target.scala",
         "package com.example.model\nobject Target { def build(): Int = 1 }\n"},
        {"modules/model/src/another/layout/Aux.scala",
         "package com.example.model\nobject Aux { def value: Int = 2 }\n"},
        {"modules/decoy/src/App.scala", "package unrelated\nobject App\n"},
        {"modules/client/src/Consumer.scala",
         "package com.example.client\n"
         "import com.example.model.Target\n"
         "import com.example.model._\n"
         "import outside.library._\n"
         "object Consumer { def run(): Int = Target.build() }\n"}};

    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, 4);
    ASSERT_NOT_NULL(store);
    int64_t source_id =
        ei_node_id_for_file_label(store, lp.project, "modules/client/src/Consumer.scala", "File");
    ASSERT_GT(source_id, 0);

    cbm_edge_t *edges = NULL;
    int edge_count = 0;
    ASSERT_EQ(cbm_store_find_edges_by_source_type(store, source_id, "IMPORTS", &edges, &edge_count),
              CBM_STORE_OK);
    ASSERT_EQ(edge_count, 2);

    bool saw_target_symbol = false;
    for (int i = 0; i < edge_count; i++) {
        cbm_node_t *target = (cbm_node_t *)calloc(1, sizeof(cbm_node_t));
        ASSERT_NOT_NULL(target);
        ASSERT_EQ(cbm_store_find_node_by_id(store, edges[i].target_id, target), CBM_STORE_OK);
        ASSERT_NOT_NULL(target->file_path);
        ASSERT_TRUE(strstr(target->file_path, "modules/model/src/") == target->file_path);
        if (target->name && strcmp(target->name, "Target") == 0 &&
            strstr(target->file_path, "Target.scala") != NULL) {
            saw_target_symbol = true;
        }
        cbm_store_free_nodes(target, 1);
    }
    cbm_store_free_edges(edges, edge_count);
    ASSERT_TRUE(saw_target_symbol);
    ei_cleanup(&lp, store);
    PASS();
}

/* Scala package clauses feed only the Scala resolver. A Java import whose
 * package is external must not bind to a Scala file that merely declares a
 * shared prefix of that package. */
TEST(ei_java_import_ignores_scala_package_prefix) {
    static const EILangFile f[] = {
        {"core/src/main/scala/com/acme/package.scala",
         "package com.acme\npackage object core { val marker: Int = 1 }\n"},
        {"client/src/main/java/com/acme/client/Consumer.java",
         "package com.acme.client;\n"
         "import com.acme.util.Future;\n"
         "public class Consumer { Future pending; }\n"}};

    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, 2);
    ASSERT_NOT_NULL(store);
    int64_t source_id = ei_node_id_for_file_label(
        store, lp.project, "client/src/main/java/com/acme/client/Consumer.java", "File");
    ASSERT_GT(source_id, 0);

    cbm_edge_t *edges = NULL;
    int edge_count = 0;
    ASSERT_EQ(cbm_store_find_edges_by_source_type(store, source_id, "IMPORTS", &edges, &edge_count),
              CBM_STORE_OK);
    ASSERT_EQ(edge_count, 0);
    cbm_store_free_edges(edges, edge_count);
    ei_cleanup(&lp, store);
    PASS();
}

/* Index `files`, return the IMPORTS edges leaving `source_file` and, when
 * exactly one is expected, the name and file of its target. */
static int ei_scala_single_import_target(const EILangFile *files, int nfiles,
                                         const char *source_file, char *target_name, size_t name_sz,
                                         char *target_file, size_t file_sz) {
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, files, nfiles);
    if (!store) {
        return -1;
    }
    int64_t source_id = ei_node_id_for_file_label(store, lp.project, source_file, "File");
    cbm_edge_t *edges = NULL;
    int edge_count = 0;
    if (source_id <= 0 || cbm_store_find_edges_by_source_type(store, source_id, "IMPORTS", &edges,
                                                              &edge_count) != CBM_STORE_OK) {
        ei_cleanup(&lp, store);
        return -1;
    }
    if (edge_count == 1) {
        cbm_node_t *target = (cbm_node_t *)calloc(1, sizeof(cbm_node_t));
        if (target &&
            cbm_store_find_node_by_id(store, edges[0].target_id, target) == CBM_STORE_OK) {
            snprintf(target_name, name_sz, "%s", target->name ? target->name : "");
            snprintf(target_file, file_sz, "%s", target->file_path ? target->file_path : "");
        }
        cbm_store_free_nodes(target, 1);
    }
    cbm_store_free_edges(edges, edge_count);
    ei_cleanup(&lp, store);
    return edge_count;
}

/* The most common mixed-package case: a Scala file imports a Java class that
 * lives in the same source package but a different source root. */
TEST(ei_scala_imports_java_class_from_mixed_package) {
    static const EILangFile f[] = {
        {"core/src/main/java/com/acme/core/Codec.java",
         "package com.acme.core;\npublic class Codec { public static int size() { return 1; } }\n"},
        {"core/src/main/scala/com/acme/core/Util.scala", "package com.acme.core\nobject Util\n"},
        {"client/src/main/scala/com/acme/client/Consumer.scala",
         "package com.acme.client\n"
         "import com.acme.core.Codec\n"
         "object Consumer { def run(): Int = Codec.size() }\n"}};
    char name[64] = "";
    char file[256] = "";
    ASSERT_EQ(ei_scala_single_import_target(f, 3,
                                            "client/src/main/scala/com/acme/client/Consumer.scala",
                                            name, sizeof(name), file, sizeof(file)),
              1);
    ASSERT_STR_EQ(name, "Codec");
    ASSERT_TRUE(strstr(file, "Codec.java") != NULL);
    PASS();
}

/* A package declared by both Java and Scala files: a Java import still binds
 * the Java declaring file exactly as on main, never a Scala sibling. */
TEST(ei_java_import_of_mixed_package_binds_java_file) {
    static const EILangFile f[] = {{"a/src/main/scala/com/acme/shared/Helper.scala",
                                    "package com.acme.shared\nobject Helper\n"},
                                   {"b/src/main/java/com/acme/shared/Shared.java",
                                    "package com.acme.shared;\npublic class Shared {}\n"},
                                   {"c/src/main/java/com/acme/app/App.java",
                                    "package com.acme.app;\nimport com.acme.shared.Shared;\npublic "
                                    "class App { Shared s; }\n"}};
    char name[64] = "";
    char file[256] = "";
    ASSERT_EQ(ei_scala_single_import_target(f, 3, "c/src/main/java/com/acme/app/App.java", name,
                                            sizeof(name), file, sizeof(file)),
              1);
    ASSERT_TRUE(strstr(file, "Shared.java") != NULL);
    PASS();
}

/* Two files of a split package both declare a top-level `Codec`: the import is
 * ambiguous and must produce no edge rather than pick one. */
TEST(ei_scala_split_package_same_name_top_level_is_ambiguous) {
    static const EILangFile f[] = {{"main/src/com/acme/model/Codec.scala",
                                    "package com.acme.model\nobject Codec { def a(): Int = 1 }\n"},
                                   {"bench/src/com/acme/model/Codec.scala",
                                    "package com.acme.model\nobject Codec { def b(): Int = 2 }\n"},
                                   {"client/src/Consumer.scala",
                                    "package com.acme.client\n"
                                    "import com.acme.model.Codec\n"
                                    "object Consumer { def run(): Int = Codec.a() }\n"}};
    char name[64] = "";
    char file[256] = "";
    ASSERT_EQ(ei_scala_single_import_target(f, 3, "client/src/Consumer.scala", name, sizeof(name),
                                            file, sizeof(file)),
              0);
    PASS();
}

/* `import pkg.Name` matches only a top-level Name. A nested object of the same
 * name neither becomes the target nor makes the real top-level one ambiguous. */
TEST(ei_scala_import_ignores_nested_same_name) {
    static const EILangFile f[] = {
        {"model/src/Codec.scala", "package com.acme.model\nobject Codec { def a(): Int = 1 }\n"},
        {"model/src/Outer.scala",
         "package com.acme.model\nobject Outer { object Codec { def b(): Int = 2 } }\n"},
        {"client/src/Consumer.scala", "package com.acme.client\n"
                                      "import com.acme.model.Codec\n"
                                      "object Consumer { def run(): Int = Codec.a() }\n"}};
    char name[64] = "";
    char file[256] = "";
    ASSERT_EQ(ei_scala_single_import_target(f, 3, "client/src/Consumer.scala", name, sizeof(name),
                                            file, sizeof(file)),
              1);
    ASSERT_STR_EQ(name, "Codec");
    ASSERT_TRUE(strstr(file, "model/src/Codec.scala") != NULL);
    PASS();
}

/* `import pkg.Owner.member` binds the member under the owner's QN. When the
 * member does not exist the import fails closed: no IMPORTS edge, and the bare
 * `missing()` call must not become a CALLS edge to the `Config` class. */
TEST(ei_scala_unresolvable_member_import_yields_no_owner_edge) {
    static const EILangFile f[] = {
        {"model/src/Config.scala",
         "package com.acme.model\nobject Config { def load(): Int = 1 }\n"},
        {"client/src/Loader.scala", "package com.acme.client\n"
                                    "import com.acme.model.Config.load\n"
                                    "object Loader { def run(): Int = load() }\n"},
        {"client/src/Consumer.scala", "package com.acme.client\n"
                                      "import com.acme.model.Config.missing\n"
                                      "object Consumer { def run(): Int = missing() }\n"}};

    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, 3);
    ASSERT_NOT_NULL(store);

    int64_t loader_id =
        ei_node_id_for_file_label(store, lp.project, "client/src/Loader.scala", "File");
    ASSERT_GT(loader_id, 0);
    cbm_edge_t *edges = NULL;
    int edge_count = 0;
    ASSERT_EQ(cbm_store_find_edges_by_source_type(store, loader_id, "IMPORTS", &edges, &edge_count),
              CBM_STORE_OK);
    ASSERT_EQ(edge_count, 1);
    cbm_node_t *target = (cbm_node_t *)calloc(1, sizeof(cbm_node_t));
    ASSERT_NOT_NULL(target);
    ASSERT_EQ(cbm_store_find_node_by_id(store, edges[0].target_id, target), CBM_STORE_OK);
    ASSERT_STR_EQ(target->name, "load");
    cbm_store_free_nodes(target, 1);
    cbm_store_free_edges(edges, edge_count);

    int64_t consumer_id =
        ei_node_id_for_file_label(store, lp.project, "client/src/Consumer.scala", "File");
    ASSERT_GT(consumer_id, 0);
    edges = NULL;
    edge_count = 0;
    ASSERT_EQ(
        cbm_store_find_edges_by_source_type(store, consumer_id, "IMPORTS", &edges, &edge_count),
        CBM_STORE_OK);
    ASSERT_EQ(edge_count, 0);
    cbm_store_free_edges(edges, edge_count);

    cbm_node_t *configs = NULL;
    int config_count = 0;
    ASSERT_EQ(cbm_store_find_nodes_by_name(store, lp.project, "Config", &configs, &config_count),
              CBM_STORE_OK);
    ASSERT_GT(config_count, 0);
    for (int i = 0; i < config_count; i++) {
        cbm_edge_t *calls = NULL;
        int call_count = 0;
        ASSERT_EQ(
            cbm_store_find_edges_by_target_type(store, configs[i].id, "CALLS", &calls, &call_count),
            CBM_STORE_OK);
        ASSERT_EQ(call_count, 0);
        cbm_store_free_edges(calls, call_count);
    }
    cbm_store_free_nodes(configs, config_count);
    ei_cleanup(&lp, store);
    PASS();
}

/* Consecutive `package a` / `package b` clauses declare a.b. */
TEST(ei_scala_chained_package_clauses_resolve) {
    static const EILangFile f[] = {
        {"model/src/Target.scala",
         "package com.acme\npackage model\nobject Target { def build(): Int = 1 }\n"},
        {"client/src/Consumer.scala", "package com.acme.client\n"
                                      "import com.acme.model.Target\n"
                                      "object Consumer { def run(): Int = Target.build() }\n"}};
    char name[64] = "";
    char file[256] = "";
    ASSERT_EQ(ei_scala_single_import_target(f, 2, "client/src/Consumer.scala", name, sizeof(name),
                                            file, sizeof(file)),
              1);
    ASSERT_STR_EQ(name, "Target");
    ASSERT_TRUE(strstr(file, "Target.scala") != NULL);
    PASS();
}

/* Java class QNs are directory-based (`Request` in Request.java is
 * <dir>.Request), so its nested `Builder` sits one segment below the stem
 * module QN. It is not a top-level symbol of the package and must neither
 * bind `import pkg.Builder` nor make the real top-level Scala `Builder`
 * ambiguous. */
TEST(ei_scala_import_ignores_java_nested_type_of_same_name) {
    static const EILangFile f[] = {
        {"core/src/main/java/com/acme/core/Request.java",
         "package com.acme.core;\n"
         "public class Request {\n"
         "  public static class Builder { public Request build() { return null; } }\n"
         "}\n"},
        {"core/src/main/scala/com/acme/core/Builder.scala",
         "package com.acme.core\nobject Builder { def make(): Int = 1 }\n"},
        {"client/src/Consumer.scala", "package com.acme.client\n"
                                      "import com.acme.core.Builder\n"
                                      "object Consumer { def run(): Int = Builder.make() }\n"}};
    char name[64] = "";
    char file[256] = "";
    ASSERT_EQ(ei_scala_single_import_target(f, 3, "client/src/Consumer.scala", name, sizeof(name),
                                            file, sizeof(file)),
              1);
    ASSERT_STR_EQ(name, "Builder");
    ASSERT_TRUE(strstr(file, "Builder.scala") != NULL);
    PASS();
}

/* The Scala IMPORTS of client/src/Consumer.scala in the incremental fixture
 * below: exactly the symbol import of `Target` and the wildcard bound to the
 * package's smallest declaring file, plus the `run() -> build()` CALLS edge
 * the import map yields. */
static int ei_scala_incr_consumer_edges_ok(cbm_store_t *store, const char *project) {
    int64_t source_id =
        ei_node_id_for_file_label(store, project, "client/src/Consumer.scala", "File");
    if (source_id <= 0) {
        fprintf(stderr, "  no File node for Consumer.scala\n");
        return 0;
    }
    cbm_edge_t *edges = NULL;
    int edge_count = 0;
    if (cbm_store_find_edges_by_source_type(store, source_id, "IMPORTS", &edges, &edge_count) !=
        CBM_STORE_OK) {
        return 0;
    }
    bool saw_target = false;
    bool saw_wildcard = false;
    for (int i = 0; i < edge_count; i++) {
        cbm_node_t *target = (cbm_node_t *)calloc(1, sizeof(cbm_node_t));
        if (!target ||
            cbm_store_find_node_by_id(store, edges[i].target_id, target) != CBM_STORE_OK) {
            free(target);
            continue;
        }
        if (target->name && strcmp(target->name, "Target") == 0 && target->file_path &&
            strstr(target->file_path, "model/src/Target.scala")) {
            saw_target = true;
        } else if (target->label && strcmp(target->label, "File") == 0 && target->file_path &&
                   strcmp(target->file_path, "model/src/Aux.scala") == 0) {
            saw_wildcard = true;
        }
        cbm_store_free_nodes(target, 1);
    }
    cbm_store_free_edges(edges, edge_count);
    if (edge_count != 2 || !saw_target || !saw_wildcard) {
        fprintf(stderr, "  Consumer IMPORTS: count=%d target=%d wildcard=%d\n", edge_count,
                saw_target, saw_wildcard);
        return 0;
    }

    cbm_node_t *runs = NULL;
    int run_count = 0;
    if (cbm_store_find_nodes_by_name(store, project, "run", &runs, &run_count) != CBM_STORE_OK) {
        return 0;
    }
    bool saw_call = false;
    for (int i = 0; i < run_count && !saw_call; i++) {
        cbm_edge_t *calls = NULL;
        int call_count = 0;
        if (cbm_store_find_edges_by_source_type(store, runs[i].id, "CALLS", &calls, &call_count) !=
            CBM_STORE_OK) {
            continue;
        }
        for (int j = 0; j < call_count && !saw_call; j++) {
            cbm_node_t *callee = (cbm_node_t *)calloc(1, sizeof(cbm_node_t));
            if (callee &&
                cbm_store_find_node_by_id(store, calls[j].target_id, callee) == CBM_STORE_OK &&
                callee->name && strcmp(callee->name, "build") == 0) {
                saw_call = true;
            }
            if (callee) {
                cbm_store_free_nodes(callee, 1);
            }
        }
        cbm_store_free_edges(calls, call_count);
    }
    cbm_store_free_nodes(runs, run_count);
    if (!saw_call) {
        fprintf(stderr, "  no CALLS run -> build\n");
    }
    return saw_call;
}

/* Graph content must not depend on whether the last index was full or
 * incremental. An incremental run hands the passes only the changed file, so
 * the namespace map and the Scala index must be completed from the package
 * clauses persisted for the unchanged files; otherwise the fail-closed Scala
 * resolver drops every import into an unchanged package, and the CALLS built
 * on them, until the next full index. Exercised on both incremental routes
 * (closure repair, then the legacy partial fallback), each proven by the
 * route probe so a silent fall-back to a full reindex cannot pass this. */
TEST(ei_scala_incremental_reindex_keeps_imports_into_unchanged_packages) {
    static const EILangFile f[] = {
        {"model/src/Target.scala",
         "package com.acme.model\nobject Target { def build(): Int = 1 }\n"},
        {"model/src/Aux.scala", "package com.acme.model\nobject Aux { def value: Int = 2 }\n"},
        {"client/src/Consumer.scala", "package com.acme.client\n"
                                      "import com.acme.model.Target\n"
                                      "import com.acme.model._\n"
                                      "object Consumer { def run(): Int = Target.build() }\n"}};
    /* Body-only edits: a new definition name makes the closure route decline
     * (another file might reference it), which would fall back to a full
     * reindex and void the route proof below. */
    static const EILangFile edit1 = {"client/src/Consumer.scala",
                                     "package com.acme.client\n"
                                     "import com.acme.model.Target\n"
                                     "import com.acme.model._\n"
                                     "object Consumer { def run(): Int = Target.build() + 1 }\n"};
    static const EILangFile edit2 = {"client/src/Consumer.scala",
                                     "package com.acme.client\n"
                                     "import com.acme.model.Target\n"
                                     "import com.acme.model._\n"
                                     "object Consumer { def run(): Int = Target.build() + 2 }\n"};

    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, 3);
    ASSERT_NOT_NULL(store);
    ASSERT_TRUE(ei_scala_incr_consumer_edges_ok(store, lp.project));

    store = ei_rewrite_and_reindex(&lp, store, &edit1);
    ASSERT_NOT_NULL(store);
    ASSERT_EQ((int)cbm_pipeline_incremental_test_last_route(),
              (int)CBM_INCREMENTAL_ROUTE_CLOSURE_REPAIR);
    ASSERT_TRUE(ei_scala_incr_consumer_edges_ok(store, lp.project));

    cbm_pipeline_incremental_test_force_legacy_partial_once();
    store = ei_rewrite_and_reindex(&lp, store, &edit2);
    ASSERT_NOT_NULL(store);
    ASSERT_EQ((int)cbm_pipeline_incremental_test_last_route(),
              (int)CBM_INCREMENTAL_ROUTE_LEGACY_PARTIAL);
    ASSERT_TRUE(ei_scala_incr_consumer_edges_ok(store, lp.project));

    ei_cleanup(&lp, store);
    PASS();
}

/* ═══════════════════════════════════════════════════════════════════════════
 * RED REPRODUCTION — Rust
 *
 * The pipeline does NOT create IMPORTS graph edges for Rust `use` declarations
 * even though extraction captures them.  Each test below should FAIL (count=0)
 * until the edge-creation pipeline is fixed.
 * ═══════════════════════════════════════════════════════════════════════════ */

/* Rust: `mod a;` file inclusion + `use crate::a::f` cross-module use. */
TEST(ei_rust_mod_plus_use) {
    static const EILangFile f[] = {
        {"a.rs", "pub fn f(x: i32) -> i32 { x + 1 }\n"},
        {"main.rs", "mod a;\nuse crate::a::f;\n\nfn main() { let _ = f(1); }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Rust: `use crate::util::helper` — top-level function in a sibling module. */
TEST(ei_rust_use_crate_path) {
    static const EILangFile f[] = {
        {"util.rs", "pub fn helper(x: i32) -> i32 { x * 2 }\n"},
        {"main.rs", "mod util;\nuse crate::util::helper;\n\nfn main() { let _ = helper(3); }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Rust: grouped use `use crate::ops::{add, mul}`. */
TEST(ei_rust_grouped_use) {
    static const EILangFile f[] = {{"ops.rs", "pub fn add(a: i32, b: i32) -> i32 { a + b }\n"
                                              "pub fn mul(a: i32, b: i32) -> i32 { a * b }\n"},
                                   {"main.rs", "mod ops;\nuse crate::ops::{add, mul};\n\n"
                                               "fn main() { let _ = add(mul(2, 3), 1); }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Rust: aliased use `use crate::util::helper as h`. */
TEST(ei_rust_aliased_use) {
    static const EILangFile f[] = {
        {"util.rs", "pub fn helper(x: i32) -> i32 { x + 1 }\n"},
        {"main.rs", "mod util;\nuse crate::util::helper as h;\n\nfn run() -> i32 { h(5) }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Rust: pub re-export `pub use crate::util::helper`. */
TEST(ei_rust_pub_re_export) {
    static const EILangFile f[] = {{"util.rs", "pub fn helper(x: i32) -> i32 { x + 1 }\n"},
                                   {"lib.rs", "mod util;\npub use crate::util::helper;\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Rust: struct import `use crate::models::Config`. */
TEST(ei_rust_struct_use) {
    static const EILangFile f[] = {{"models.rs", "pub struct Config { pub value: i32 }\n"},
                                   {"main.rs", "mod models;\nuse crate::models::Config;\n\n"
                                               "fn make() -> Config { Config { value: 1 } }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Rust: glob use `use crate::ops::*`. */
TEST(ei_rust_glob_use) {
    static const EILangFile f[] = {
        {"ops.rs", "pub fn add(a: i32, b: i32) -> i32 { a + b }\n"
                   "pub fn sub(a: i32, b: i32) -> i32 { a - b }\n"},
        {"main.rs", "mod ops;\nuse crate::ops::*;\n\nfn run() -> i32 { add(sub(5, 1), 2) }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Rust: trait import `use crate::traits::Compute`. */
TEST(ei_rust_trait_use) {
    static const EILangFile f[] = {
        {"traits.rs", "pub trait Compute { fn run(&self) -> i32; }\n"},
        {"main.rs", "mod traits;\nuse crate::traits::Compute;\n\n"
                    "struct Impl;\nimpl Compute for Impl { fn run(&self) -> i32 { 42 } }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* ═══════════════════════════════════════════════════════════════════════════
 * RED REPRODUCTION — Kotlin
 *
 * The pipeline does NOT create IMPORTS graph edges for Kotlin `import`
 * statements even though extraction captures them.  Expected RED.
 * ═══════════════════════════════════════════════════════════════════════════ */

/* Kotlin: `import com.example.Util` — basic cross-file class import. */
TEST(ei_kotlin_basic_class_import) {
    static const EILangFile f[] = {
        {"Util.kt", "package com.example\n\nclass Util {\n    fun greet() = \"hello\"\n}\n"},
        {"Main.kt", "package com.example\n\nimport com.example.Util\n\n"
                    "fun main() { val u = Util(); println(u.greet()) }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Kotlin: `import com.example.fn` — top-level function import. */
TEST(ei_kotlin_toplevel_function_import) {
    static const EILangFile f[] = {
        {"ops.kt", "package com.example\n\nfun add(a: Int, b: Int): Int = a + b\n"},
        {"main.kt", "package com.example\n\nimport com.example.add\n\n"
                    "fun run(): Int = add(1, 2)\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Kotlin: aliased import `import com.example.Util as U`. */
TEST(ei_kotlin_aliased_import) {
    static const EILangFile f[] = {
        {"Util.kt", "package com.example\n\nclass Util {\n    fun compute(x: Int) = x + 1\n}\n"},
        {"Main.kt", "package com.example\n\nimport com.example.Util as U\n\n"
                    "fun run(): Int { val u = U(); return u.compute(5) }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Kotlin: wildcard import `import com.example.*`. */
TEST(ei_kotlin_wildcard_import) {
    static const EILangFile f[] = {{"ops.kt",
                                    "package com.example\n\nfun add(a: Int, b: Int) = a + b\n"
                                    "fun mul(a: Int, b: Int) = a * b\n"},
                                   {"main.kt", "package com.example\n\nimport com.example.*\n\n"
                                               "fun run() = add(1, mul(2, 3))\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Kotlin: multiple imports in one file. */
TEST(ei_kotlin_multiple_imports) {
    static const EILangFile f[] = {{"A.kt", "package com.x\n\nclass A { fun a() = 1 }\n"},
                                   {"B.kt", "package com.x\n\nclass B { fun b() = 2 }\n"},
                                   {"Main.kt", "package com.x\n\nimport com.x.A\nimport com.x.B\n\n"
                                               "fun run(): Int { return A().a() + B().b() }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 3, "IMPORTS", 1));
    PASS();
}

/* Kotlin: object/companion import `import com.example.Config.DEFAULT`. */
TEST(ei_kotlin_object_member_import) {
    static const EILangFile f[] = {
        {"Config.kt", "package com.example\n\nobject Config {\n    const val DEFAULT = 42\n}\n"},
        {"Main.kt", "package com.example\n\nimport com.example.Config.DEFAULT\n\n"
                    "fun run() = DEFAULT\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Kotlin: data class import across packages. */
TEST(ei_kotlin_data_class_import) {
    static const EILangFile f[] = {
        {"model/User.kt", "package com.example.model\n\ndata class User(val name: String)\n"},
        {"service/Svc.kt", "package com.example.service\n\nimport com.example.model.User\n\n"
                           "fun greet(u: User) = \"Hello \" + u.name\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* ═══════════════════════════════════════════════════════════════════════════
 * RED REPRODUCTION — Java
 *
 * The pipeline does NOT create IMPORTS graph edges for Java `import`
 * statements.  Expected RED.
 * ═══════════════════════════════════════════════════════════════════════════ */

/* Java: `import com.example.Util` — basic class import. */
TEST(ei_java_basic_class_import) {
    static const EILangFile f[] = {
        {"Util.java", "package com.example;\npublic class Util {\n"
                      "    public int compute(int x) { return x + 1; }\n}\n"},
        {"Main.java", "package com.example;\nimport com.example.Util;\n"
                      "public class Main {\n"
                      "    public static void main(String[] args) {\n"
                      "        Util u = new Util();\n        System.out.println(u.compute(1));\n"
                      "    }\n}\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Java: `import com.example.util.MathOps` — utility class in sub-package. */
TEST(ei_java_subpackage_import) {
    static const EILangFile f[] = {
        {"util/MathOps.java", "package com.example.util;\n"
                              "public class MathOps {\n"
                              "    public static int add(int a, int b) { return a + b; }\n}\n"},
        {"Main.java", "package com.example;\nimport com.example.util.MathOps;\n"
                      "public class Main {\n"
                      "    void run() { int x = MathOps.add(1, 2); }\n}\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Java: wildcard import `import com.example.util.*`. */
TEST(ei_java_wildcard_import) {
    static const EILangFile f[] = {
        {"util/Ops.java", "package com.example.util;\n"
                          "public class Ops { public static int add(int a,int b){return a+b;} }\n"},
        {"Main.java", "package com.example;\nimport com.example.util.*;\n"
                      "public class Main { void run() { int x = Ops.add(1, 2); } }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Java: static import `import static com.example.MathOps.add`. */
TEST(ei_java_static_import) {
    static const EILangFile f[] = {
        {"MathOps.java",
         "package com.example;\n"
         "public class MathOps { public static int add(int a,int b){return a+b;} }\n"},
        {"Main.java", "package com.example;\nimport static com.example.MathOps.add;\n"
                      "public class Main { void run() { int x = add(1, 2); } }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Java: multiple imports in one file. */
TEST(ei_java_multiple_imports) {
    static const EILangFile f[] = {
        {"A.java", "package com.x;\npublic class A { public int a() { return 1; } }\n"},
        {"B.java", "package com.x;\npublic class B { public int b() { return 2; } }\n"},
        {"Main.java", "package com.x;\nimport com.x.A;\nimport com.x.B;\n"
                      "public class Main { void run() { new A().a(); new B().b(); } }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 3, "IMPORTS", 1));
    PASS();
}

/* Java: interface import across files. */
TEST(ei_java_interface_import) {
    static const EILangFile f[] = {
        {"Compute.java", "package com.example;\npublic interface Compute { int run(int x); }\n"},
        {"Impl.java", "package com.example;\nimport com.example.Compute;\n"
                      "public class Impl implements Compute {\n"
                      "    public int run(int x) { return x + 1; }\n}\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* Java: static wildcard import `import static com.example.Constants.*`. */
TEST(ei_java_static_wildcard_import) {
    static const EILangFile f[] = {
        {"Constants.java", "package com.example;\n"
                           "public class Constants { public static final int MAX = 100; }\n"},
        {"Main.java", "package com.example;\nimport static com.example.Constants.*;\n"
                      "public class Main { void check() { int x = MAX; } }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* ═══════════════════════════════════════════════════════════════════════════
 * RED REPRODUCTION — C#
 *
 * The pipeline does NOT create IMPORTS graph edges for C# `using` directives.
 * Expected RED.
 * ═══════════════════════════════════════════════════════════════════════════ */

/* C#: `using App.Utils` — basic namespace import. */
TEST(ei_csharp_basic_using) {
    static const EILangFile f[] = {
        {"Utils.cs", "namespace App.Utils {\n"
                     "    public class Helper {\n"
                     "        public int Compute(int x) { return x + 1; }\n    }\n}\n"},
        {"Main.cs", "using App.Utils;\nnamespace App {\n"
                    "    class Main {\n"
                    "        void Run() { var h = new Helper(); _ = h.Compute(1); }\n    }\n}\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* C#: aliased using `using H = App.Utils.Helper`. */
TEST(ei_csharp_aliased_using) {
    static const EILangFile f[] = {
        {"Utils.cs",
         "namespace App.Utils {\n"
         "    public class Helper { public int Compute(int x) { return x + 1; } }\n}\n"},
        {"Main.cs", "using H = App.Utils.Helper;\nnamespace App {\n"
                    "    class Main { void Run() { var h = new H(); } }\n}\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* C#: `using static App.MathOps` — static member access. */
TEST(ei_csharp_using_static) {
    static const EILangFile f[] = {
        {"MathOps.cs", "namespace App {\n"
                       "    public static class MathOps {\n"
                       "        public static int Add(int a, int b) { return a + b; }\n    }\n}\n"},
        {"Main.cs", "using static App.MathOps;\nnamespace App {\n"
                    "    class Main { void Run() { int x = Add(1, 2); } }\n}\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* C#: multiple using directives in one file. */
TEST(ei_csharp_multiple_usings) {
    static const EILangFile f[] = {
        {"A.cs", "namespace Com.X { public class A { public int a() { return 1; } } }\n"},
        {"B.cs", "namespace Com.X { public class B { public int b() { return 2; } } }\n"},
        {"Main.cs", "using Com.X;\nnamespace Com.X {\n"
                    "    class Main { void Run() { new A().a(); new B().b(); } }\n}\n"}};
    ASSERT_TRUE(ei_edge_present(f, 3, "IMPORTS", 1));
    PASS();
}

/* C#: interface in a separate namespace imported via using. */
TEST(ei_csharp_interface_using) {
    static const EILangFile f[] = {
        {"Interfaces.cs", "namespace App.Contracts {\n"
                          "    public interface ICompute { int Run(int x); }\n}\n"},
        {"Impl.cs", "using App.Contracts;\nnamespace App {\n"
                    "    public class Impl : ICompute {\n"
                    "        public int Run(int x) { return x + 1; }\n    }\n}\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* C#: sub-namespace import `using App.Models.Domain`. */
TEST(ei_csharp_subnamespace_using) {
    static const EILangFile f[] = {
        {"models/User.cs", "namespace App.Models.Domain {\n"
                           "    public class User { public string Name { get; set; } }\n}\n"},
        {"service/Svc.cs", "using App.Models.Domain;\nnamespace App.Service {\n"
                           "    public class UserService {\n"
                           "        public string Greet(User u) { return \"Hello \" + u.Name; }\n"
                           "    }\n}\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* C#: file-scoped namespace + using (C# 10 style). */
TEST(ei_csharp_file_scoped_namespace) {
    static const EILangFile f[] = {
        {"Ops.cs", "namespace App.Ops;\npublic static class Ops {\n"
                   "    public static int Add(int a, int b) => a + b;\n}\n"},
        {"Main.cs", "using App.Ops;\nnamespace App.Main;\npublic class Main {\n"
                    "    public void Run() { int x = Ops.Add(1, 2); }\n}\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* ═══════════════════════════════════════════════════════════════════════════
 * RED REPRODUCTION — PHP
 *
 * The pipeline does NOT create IMPORTS graph edges for PHP `use` statements.
 * Expected RED.
 * ═══════════════════════════════════════════════════════════════════════════ */

/* PHP: `use App\Utils\Helper` — basic namespace import. */
TEST(ei_php_basic_use) {
    static const EILangFile f[] = {
        {"Utils/Helper.php", "<?php\nnamespace App\\Utils;\nclass Helper {\n"
                             "    public function compute(int $x): int { return $x + 1; }\n}\n"},
        {"main.php", "<?php\nuse App\\Utils\\Helper;\n"
                     "function run(): int { $h = new Helper(); return $h->compute(1); }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* PHP: aliased use `use App\Utils\Helper as H`. */
TEST(ei_php_aliased_use) {
    static const EILangFile f[] = {
        {"Utils/Helper.php", "<?php\nnamespace App\\Utils;\nclass Helper {\n"
                             "    public function compute(int $x): int { return $x + 1; }\n}\n"},
        {"main.php", "<?php\nuse App\\Utils\\Helper as H;\n"
                     "function run(): int { $h = new H(); return $h->compute(1); }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* PHP: grouped use `use App\Utils\{A, B}`. */
TEST(ei_php_grouped_use) {
    static const EILangFile f[] = {
        {"Utils/A.php",
         "<?php\nnamespace App\\Utils;\nclass A { public function a(): int { return 1; } }\n"},
        {"Utils/B.php",
         "<?php\nnamespace App\\Utils;\nclass B { public function b(): int { return 2; } }\n"},
        {"main.php",
         "<?php\nuse App\\Utils\\{A, B};\n"
         "function run(): int { $a = new A(); $b = new B(); return $a->a() + $b->b(); }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 3, "IMPORTS", 1));
    PASS();
}

/* PHP: `use function App\Utils\compute` — function import. */
TEST(ei_php_function_use) {
    static const EILangFile f[] = {
        {"Utils/funcs.php",
         "<?php\nnamespace App\\Utils;\nfunction compute(int $x): int { return $x * 2; }\n"},
        {"main.php", "<?php\nuse function App\\Utils\\compute;\n"
                     "function run(): int { return compute(5); }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* PHP: `use const App\Utils\MAX_VALUE` — constant import. */
TEST(ei_php_const_use) {
    static const EILangFile f[] = {
        {"Utils/consts.php", "<?php\nnamespace App\\Utils;\nconst MAX_VALUE = 100;\n"},
        {"main.php", "<?php\nuse const App\\Utils\\MAX_VALUE;\n"
                     "function check(int $x): bool { return $x < MAX_VALUE; }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* PHP: multiple use statements in one file. */
TEST(ei_php_multiple_use_statements) {
    static const EILangFile f[] = {
        {"A.php", "<?php\nnamespace Com\\X;\nclass A { public function a(): int { return 1; } }\n"},
        {"B.php", "<?php\nnamespace Com\\X;\nclass B { public function b(): int { return 2; } }\n"},
        {"main.php",
         "<?php\nuse Com\\X\\A;\nuse Com\\X\\B;\n"
         "function run(): int { $a = new A(); $b = new B(); return $a->a() + $b->b(); }\n"}};
    ASSERT_TRUE(ei_edge_present(f, 3, "IMPORTS", 1));
    PASS();
}

/* PHP: interface use across files. */
TEST(ei_php_interface_use) {
    static const EILangFile f[] = {
        {"Contracts/Computable.php",
         "<?php\nnamespace App\\Contracts;\n"
         "interface Computable { public function run(int $x): int; }\n"},
        {"Impl.php", "<?php\nuse App\\Contracts\\Computable;\n"
                     "class Impl implements Computable {\n"
                     "    public function run(int $x): int { return $x + 1; }\n}\n"}};
    ASSERT_TRUE(ei_edge_present(f, 2, "IMPORTS", 1));
    PASS();
}

/* ═══════════════════════════════════════════════════════════════════════════
 * PHP PSR-4 — #1186
 *
 * With composer.json `autoload.psr-4`, `use App\Models\Agency;` names exactly
 * one file: <mapped-dir>/Models/Agency.php. The resolver instead fell through
 * to the namespace bucket and bound every class import of App\Models to the
 * FIRST file declaring that namespace (User.php), fabricating a hub. These
 * tests pin the exact target file per local name; a missing class file must
 * leave the import unresolved rather than land on a sibling.
 * ═══════════════════════════════════════════════════════════════════════════ */

typedef struct {
    const char *local_name; /* IMPORTS edge local_name */
    const char *want_path;  /* expected target file_path; NULL = no edge */
} EIPhpImportExpect;

/* Return the number of matching IMPORTS edges, or -1 on a setup/query error.
 * A failed query or missing importer must never look like a valid no-edge result. */
static int ei_import_target_path(cbm_store_t *store, const char *project, const char *importer,
                                 const char *local, char *out, size_t outsz) {
    out[0] = '\0';
    cbm_node_t *sources = NULL;
    int source_count = 0;
    if (cbm_store_find_nodes_by_file(store, project, importer, &sources, &source_count) !=
        CBM_STORE_OK) {
        return -1;
    }
    int64_t src_id = 0;
    for (int i = 0; i < source_count; i++) {
        if (sources[i].label && strcmp(sources[i].label, "File") == 0) {
            src_id = sources[i].id;
            break;
        }
    }
    cbm_store_free_nodes(sources, source_count);
    cbm_edge_t *edges = NULL;
    int n = 0;
    if (src_id <= 0 ||
        cbm_store_find_edges_by_source_type(store, src_id, "IMPORTS", &edges, &n) != CBM_STORE_OK) {
        return -1;
    }
    int matches = 0;
    char needle[256];
    snprintf(needle, sizeof(needle), "\"local_name\":\"%s\"", local);
    for (int i = 0; i < n; i++) {
        if (!edges[i].properties_json || !strstr(edges[i].properties_json, needle)) {
            continue;
        }
        cbm_node_t target;
        memset(&target, 0, sizeof(target));
        if (cbm_store_find_node_by_id(store, edges[i].target_id, &target) != CBM_STORE_OK) {
            matches = -1;
            break;
        }
        snprintf(out, outsz, "%s", target.file_path ? target.file_path : "?");
        cbm_node_free_fields(&target);
        matches++;
    }
    cbm_store_free_edges(edges, n);
    return matches;
}

/* Index `files` and check every expectation for `importer`. Returns 1 when
 * all hold; prints each mismatch so a RED names the fabricated target. */
static int ei_php_imports_match(const EILangFile *files, int nfiles, const char *importer,
                                const EIPhpImportExpect *want, int nwant) {
    const char *source = NULL;
    for (int i = 0; i < nfiles; i++) {
        if (strcmp(files[i].name, importer) == 0) {
            source = files[i].content;
            break;
        }
    }
    CBMFileResult *extracted = source ? cbm_extract_file(source, (int)strlen(source), CBM_LANG_PHP,
                                                         "php_import_test", importer, 0, NULL, NULL)
                                      : NULL;
    if (!extracted) {
        return 0;
    }
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, files, nfiles);
    if (!store) {
        cbm_free_result(extracted);
        ei_cleanup(&lp, store);
        return 0;
    }
    int ok = 1;
    for (int i = 0; i < nwant; i++) {
        int import_count = 0;
        for (int j = 0; j < extracted->imports.count; j++) {
            const CBMImport *imp = &extracted->imports.items[j];
            if (imp->local_name && strcmp(imp->local_name, want[i].local_name) == 0 &&
                imp->module_path && imp->module_path[0] && !imp->is_default) {
                import_count++;
            }
        }
        char got[512];
        int edge_count = ei_import_target_path(store, lp.project, importer, want[i].local_name, got,
                                               sizeof(got));
        const char *expect = want[i].want_path ? want[i].want_path : "";
        if (import_count != 1 || edge_count != (want[i].want_path ? 1 : 0) ||
            strcmp(got, expect) != 0) {
            fprintf(stderr, "  [IMPORTS %s] %s -> got \"%s\", want \"%s\"\n", importer,
                    want[i].local_name, got, expect);
            fprintf(stderr, "  extracted=%d, matching edges=%d\n", import_count, edge_count);
            ok = 0;
        }
    }
    cbm_free_result(extracted);
    ei_cleanup(&lp, store);
    return ok;
}

#define EI_PHP_CLASS(ns, cls) "<?php\nnamespace " ns ";\n\nclass " cls " {\n}\n"

/* Several classes in one namespace directory: each import binds its own file,
 * not the first file of App\Models. */
TEST(ei_php_psr4_class_per_file_issue1186) {
    static const EILangFile f[] = {
        {"composer.json",
         "{\"name\":\"acme/app\",\"autoload\":{\"psr-4\":{\"App\\\\\":\"app/\"}}}\n"},
        {"app/Models/Agency.php", EI_PHP_CLASS("App\\Models", "Agency")},
        {"app/Models/Client.php", EI_PHP_CLASS("App\\Models", "Client")},
        {"app/Models/Property.php", EI_PHP_CLASS("App\\Models", "Property")},
        {"app/Models/User.php", EI_PHP_CLASS("App\\Models", "User")},
        {"app/Http/Controller.php", "<?php\nnamespace App\\Http;\n\n"
                                    "use App\\Models\\Property;\nuse App\\Models\\User;\n"
                                    "use App\\Models\\Client as C;\n\n"
                                    "class Controller {\n}\n"}};
    static const EIPhpImportExpect want[] = {
        {"Property", "app/Models/Property.php"},
        {"User", "app/Models/User.php"},
        {"C", "app/Models/Client.php"},
    };
    ASSERT_TRUE(ei_php_imports_match(f, 6, "app/Http/Controller.php", want, 3));
    PASS();
}

/* Sub-namespaces map to subdirectories of the PSR-4 root, at any depth. */
TEST(ei_php_psr4_nested_subnamespace_issue1186) {
    static const EILangFile f[] = {
        {"composer.json", "{\"autoload\":{\"psr-4\":{\"App\\\\\":\"app/\"}}}\n"},
        {"app/Models/Billing/Account.php", EI_PHP_CLASS("App\\Models\\Billing", "Account")},
        {"app/Models/Billing/Invoice.php", EI_PHP_CLASS("App\\Models\\Billing", "Invoice")},
        {"app/Models/Billing/Tax/Exempt.php", EI_PHP_CLASS("App\\Models\\Billing\\Tax", "Exempt")},
        {"app/Models/Billing/Tax/Rate.php", EI_PHP_CLASS("App\\Models\\Billing\\Tax", "Rate")},
        {"app/Jobs/Bill.php", "<?php\nnamespace App\\Jobs;\n\n"
                              "use App\\Models\\Billing\\Invoice;\n"
                              "use App\\Models\\Billing\\Tax\\Rate;\n\n"
                              "class Bill {\n}\n"}};
    static const EIPhpImportExpect want[] = {
        {"Invoice", "app/Models/Billing/Invoice.php"},
        {"Rate", "app/Models/Billing/Tax/Rate.php"},
    };
    ASSERT_TRUE(ei_php_imports_match(f, 6, "app/Jobs/Bill.php", want, 2));
    PASS();
}

/* Several psr-4 roots, across two composer.json files and both autoload
 * sections: the longest matching prefix wins (App\Domain\ -> src/Domain/ over
 * App\ -> app/), a package's own root maps its namespace, and autoload-dev
 * maps Tests\. The decoy app/Domain/Order.php declares the same namespace and
 * sorts first. */
TEST(ei_php_psr4_multiple_roots_longest_prefix_issue1186) {
    static const EILangFile f[] = {
        {"composer.json", "{\"autoload\":{\"psr-4\":{\"App\\\\\":\"app/\","
                          "\"App\\\\Domain\\\\\":\"src/Domain/\"}},"
                          "\"autoload-dev\":{\"psr-4\":{\"Tests\\\\\":\"tests/\"}}}\n"},
        {"tests/Support/Assert.php", EI_PHP_CLASS("Tests\\Support", "Assert")},
        {"tests/Support/Factory.php", EI_PHP_CLASS("Tests\\Support", "Factory")},
        {"packages/billing/composer.json",
         "{\"name\":\"acme/billing\",\"autoload\":{\"psr-4\":{\"Billing\\\\\":\"src/\"}}}\n"},
        {"app/Domain/Order.php", EI_PHP_CLASS("App\\Domain", "Order")},
        {"src/Domain/Customer.php", EI_PHP_CLASS("App\\Domain", "Customer")},
        {"src/Domain/Order.php", EI_PHP_CLASS("App\\Domain", "Order")},
        {"packages/billing/src/Account.php", EI_PHP_CLASS("Billing", "Account")},
        {"packages/billing/src/Ledger.php", EI_PHP_CLASS("Billing", "Ledger")},
        {"app/Http/Checkout.php", "<?php\nnamespace App\\Http;\n\n"
                                  "use App\\Domain\\Order;\nuse Billing\\Ledger;\n"
                                  "use Tests\\Support\\Assert;\n\n"
                                  "class Checkout {\n}\n"}};
    static const EIPhpImportExpect want[] = {
        {"Order", "src/Domain/Order.php"},
        {"Ledger", "packages/billing/src/Ledger.php"},
        {"Assert", "tests/Support/Assert.php"},
    };
    ASSERT_TRUE(ei_php_imports_match(f, 10, "app/Http/Checkout.php", want, 3));
    PASS();
}

/* Control: `use function` / `use const` name a namespace member, not a class
 * file, so they must not go through PSR-4 class-file mapping (there is no
 * app/Helpers/format_money.php); they keep resolving to the declaring file. */
TEST(ei_php_psr4_use_function_not_class_mapped_issue1186) {
    static const EILangFile f[] = {
        {"composer.json", "{\"autoload\":{\"psr-4\":{\"App\\\\\":\"app/\"}}}\n"},
        {"app/Helpers/money.php", "<?php\nnamespace App\\Helpers;\n\n"
                                  "const CURRENCY = 'EUR';\n\n"
                                  "function format_money($x) { return $x; }\n"},
        {"app/Http/Shop.php", "<?php\nnamespace App\\Http;\n\n"
                              "use function App\\Helpers\\format_money;\n"
                              "use const App\\Helpers\\CURRENCY;\n\n"
                              "class Shop {\n"
                              "    public function show() { return format_money(CURRENCY); }\n"
                              "}\n"}};
    static const EIPhpImportExpect want[] = {
        {"format_money", "app/Helpers/money.php"},
        {"CURRENCY", "app/Helpers/money.php"},
    };
    ASSERT_TRUE(ei_php_imports_match(f, 3, "app/Http/Shop.php", want, 2));
    PASS();
}

/* Control: a PSR-4 class whose file does not exist stays unresolved — it must
 * never fall back to the first file of the namespace directory. The present
 * sibling import still resolves. */
TEST(ei_php_psr4_missing_class_file_unresolved_issue1186) {
    static const EILangFile f[] = {
        {"composer.json", "{\"autoload\":{\"psr-4\":{\"App\\\\\":\"app/\"}}}\n"},
        {"app/Models/User.php", EI_PHP_CLASS("App\\Models", "User")},
        {"app/Http/Guard.php", "<?php\nnamespace App\\Http;\n\n"
                               "use App\\Models\\Ghost;\nuse App\\Models\\User;\n\n"
                               "class Guard {\n}\n"}};
    static const EIPhpImportExpect want[] = {
        {"Ghost", NULL},
        {"User", "app/Models/User.php"},
    };
    ASSERT_TRUE(ei_php_imports_match(f, 3, "app/Http/Guard.php", want, 2));
    PASS();
}

/* ═══════════════════════════════════════════════════════════════════════════
 * PHP vendor / unmapped namespaces — #1186 follow-up
 *
 * A `use` of a namespace that no composer psr-4 prefix covers and no project
 * file declares (Illuminate\, Spatie\, ...) names a class outside the project.
 * The name-guess fallbacks bound it to any same-named project symbol, even in
 * another language (`use Illuminate\Http\JsonResponse` -> a TypeScript class
 * Http). Such an import must produce no edge. Namespaces that project files
 * do declare keep resolving, to the file that declares the imported class.
 * ═══════════════════════════════════════════════════════════════════════════ */

/* A vendor class import whose short name matches a project class binds to
 * nothing; the project's own PSR-4 import of that class still resolves. */
TEST(ei_php_vendor_use_same_name_no_edge_issue1186) {
    static const EILangFile f[] = {
        {"composer.json", "{\"autoload\":{\"psr-4\":{\"App\\\\\":\"app/\"}}}\n"},
        {"app/Enums/Acl/Role.php", "<?php\nnamespace App\\Enums\\Acl;\n\nenum Role: string {\n"
                                   "    case ADMIN = 'admin';\n}\n"},
        {"app/Models/Permission.php", EI_PHP_CLASS("App\\Models", "Permission")},
        {"app/Models/User.php", "<?php\nnamespace App\\Models;\n\n"
                                "use Spatie\\Permission\\Models\\Role;\n"
                                "use Spatie\\Permission\\Models\\Permission as SpatiePermission;\n"
                                "use App\\Enums\\Acl\\Role as AclRole;\n\n"
                                "class User {\n}\n"}};
    static const EIPhpImportExpect want[] = {
        {"Role", NULL},
        {"SpatiePermission", NULL},
        {"AclRole", "app/Enums/Acl/Role.php"},
    };
    ASSERT_TRUE(ei_php_imports_match(f, 4, "app/Models/User.php", want, 3));
    PASS();
}

/* A vendor class import never binds to a non-PHP file: neither through a
 * namespace segment (`Http` -> a TS class Http) nor through the class name
 * (`Request` -> a TS class Request). Nor does a global-namespace `use Closure;`
 * (-> a TS type Closure). */
TEST(ei_php_vendor_use_cross_language_no_edge_issue1186) {
    static const EILangFile f[] = {
        {"composer.json", "{\"autoload\":{\"psr-4\":{\"App\\\\\":\"app/\"}}}\n"},
        {"resources/js/services/http.ts", "export class Http {\n  get(url: string) {}\n}\n"},
        {"resources/js/services/request.ts", "export class Request {\n  send() {}\n}\n"},
        {"resources/js/types.d.ts", "type Closure = () => void\n"},
        {"app/Http/Controllers/SongController.php",
         "<?php\nnamespace App\\Http\\Controllers;\n\n"
         "use Closure;\nuse Illuminate\\Http\\JsonResponse;\nuse Illuminate\\Http\\Request;\n\n"
         "class SongController {\n}\n"}};
    static const EIPhpImportExpect want[] = {
        {"JsonResponse", NULL},
        {"Request", NULL},
        {"Closure", NULL},
    };
    ASSERT_TRUE(ei_php_imports_match(f, 5, "app/Http/Controllers/SongController.php", want, 3));
    PASS();
}

/* Without composer.json the rule is the same: a namespace no project file
 * declares binds to nothing, while a declared one still resolves. */
TEST(ei_php_undeclared_namespace_no_composer_no_edge_issue1186) {
    static const EILangFile f[] = {
        {"lib/Util/Helper.php", EI_PHP_CLASS("Lib\\Util", "Helper")},
        {"main.php", "<?php\nnamespace Main;\n\n"
                     "use Vendor\\Pkg\\Helper as VendorHelper;\nuse Lib\\Util\\Helper;\n\n"
                     "class Main {\n}\n"}};
    static const EIPhpImportExpect want[] = {
        {"VendorHelper", NULL},
        {"Helper", "lib/Util/Helper.php"},
    };
    ASSERT_TRUE(ei_php_imports_match(f, 2, "main.php", want, 2));
    PASS();
}

/* Control (no composer.json): a namespace declared by several project files
 * resolves each class import to the file that declares that class, not to the
 * first file of the namespace. */
TEST(ei_php_declared_namespace_per_class_file_issue1186) {
    static const EILangFile f[] = {
        {"lib/Util/Aaa.php", EI_PHP_CLASS("Lib\\Util", "Aaa")},
        {"lib/Util/Helper.php", EI_PHP_CLASS("Lib\\Util", "Helper")},
        {"lib/Util/Zed.php", EI_PHP_CLASS("Lib\\Util", "Zed")},
        {"main.php", "<?php\nnamespace Main;\n\n"
                     "use Lib\\Util\\Helper;\nuse Lib\\Util\\Zed as Z;\nuse Lib\\Util\\Aaa;\n\n"
                     "class Main {\n}\n"}};
    static const EIPhpImportExpect want[] = {
        {"Helper", "lib/Util/Helper.php"},
        {"Z", "lib/Util/Zed.php"},
        {"Aaa", "lib/Util/Aaa.php"},
    };
    ASSERT_TRUE(ei_php_imports_match(f, 4, "main.php", want, 3));
    PASS();
}

/* No namespace declarations anywhere: an empty map must still block vendor
 * name guessing, while an imported global project class remains valid. */
TEST(ei_php_vendor_use_empty_namespace_map_issue1186) {
    static const EILangFile f[] = {{"Helper.php", "<?php\nclass Helper {\n}\n"},
                                   {"Legacy.php", "<?php\nclass LocalHelper {\n}\n"},
                                   {"main.php",
                                    "<?php\nuse Vendor\\Pkg\\Helper;\nuse LocalHelper as Local;\n"
                                    "function run() {}\n"}};
    static const EIPhpImportExpect want[] = {
        {"Helper", NULL},
        {"Local", "Legacy.php"},
    };
    ASSERT_TRUE(ei_php_imports_match(f, 3, "main.php", want, 2));
    PASS();
}

/* Filtering one generic winner would discard Helper when a.ts sorts first.
 * Filtering candidates must instead preserve the valid global PHP class. */
TEST(ei_php_global_use_keeps_php_candidate_issue1186) {
    static const EILangFile f[] = {
        {"a.ts", "export class Helper {\n}\n"},
        {"z.php", "<?php\nclass Helper {\n}\n"},
        {"main.php", "<?php\nnamespace Client;\nuse Helper;\nclass Main {\n}\n"}};
    static const EIPhpImportExpect want[] = {{"Helper", "z.php"}};
    ASSERT_TRUE(ei_php_imports_match(f, 3, "main.php", want, 1));
    PASS();
}

/* Unmapped project namespaces retain exact member-file targets, mixed grouped
 * use kinds, aliases, fully qualified names, and imports of a namespace itself. */
TEST(ei_php_declared_functions_and_alias_issue1186) {
    static const EILangFile f[] = {
        {"lib/Util/Aaa.php", EI_PHP_CLASS("Lib\\Util", "Aaa")},
        {"lib/Util/render.php", "<?php\nnamespace Lib\\Util;\nfunction render() {}\n"},
        {"lib/Util/encode.php", "<?php\nnamespace Lib\\Util;\nfunction encode() {}\n"},
        {"lib/Util/Helper.php", EI_PHP_CLASS("Lib\\Util", "Helper")},
        {"lib/Extra/Extra.php", EI_PHP_CLASS("Lib\\Extra", "Extra")},
        {"lib/Other/Other.php", EI_PHP_CLASS("Lib\\Other", "Other")},
        {"main.php",
         "<?php\nnamespace Main;\n"
         "use Lib\\Util\\{function render as fmt, function encode as enc, Helper as H};\n"
         "use Lib\\Extra as Tools;\nuse \\Lib\\Other\\Other as FullyQualified;\n"
         "class Main {\n}\n"}};
    static const EIPhpImportExpect want[] = {
        {"fmt", "lib/Util/render.php"},
        {"enc", "lib/Util/encode.php"},
        {"H", "lib/Util/Helper.php"},
        {"Tools", "lib/Extra/Extra.php"},
        {"FullyQualified", "lib/Other/Other.php"},
    };
    CBMFileResult *r = cbm_extract_file(f[6].content, (int)strlen(f[6].content), CBM_LANG_PHP,
                                        "php_import_test", "main.php", 0, NULL, NULL);
    ASSERT_NOT_NULL(r);
    int kinds_ok = 0;
    for (int i = 0; i < r->imports.count; i++) {
        const CBMImport *imp = &r->imports.items[i];
        if (!imp->local_name || !imp->module_path || imp->is_default) {
            continue;
        }
        if ((strcmp(imp->local_name, "fmt") == 0 &&
             strcmp(imp->module_path, "Lib\\Util\\render") == 0 &&
             imp->kind == CBM_IMPORT_KIND_FUNCTION) ||
            (strcmp(imp->local_name, "enc") == 0 &&
             strcmp(imp->module_path, "Lib\\Util\\encode") == 0 &&
             imp->kind == CBM_IMPORT_KIND_FUNCTION) ||
            (strcmp(imp->local_name, "H") == 0 &&
             strcmp(imp->module_path, "Lib\\Util\\Helper") == 0 &&
             imp->kind == CBM_IMPORT_KIND_DEFAULT)) {
            kinds_ok++;
        }
    }
    cbm_free_result(r);
    ASSERT_EQ(kinds_ok, 3);
    ASSERT_TRUE(ei_php_imports_match(f, 7, "main.php", want, 5));
    PASS();
}

/* Exercise the NULL namespace-map contract used by CALLS directly. Try both
 * a direct module-path collision and an earlier-sorting symbol-name collision. */
static int ei_php_null_map_candidate(bool direct_collision) {
    cbm_gbuf_t *gbuf = cbm_gbuf_new("phpimports", "/tmp");
    if (!gbuf) {
        return 0;
    }
    int64_t decoy = cbm_gbuf_upsert_node(
        gbuf, "Function", "render",
        direct_collision ? "phpimports.Lib.render" : "phpimports.a.render", "a.ts", 1, 1, "{}");
    int64_t valid = cbm_gbuf_upsert_node(gbuf, "Function", "render", "phpimports.z.render", "z.php",
                                         1, 1, "{}");
    cbm_pipeline_ctx_t ctx = {.project_name = "phpimports", .gbuf = gbuf};
    CBMImport imp = {
        .local_name = "fmt", .module_path = "Lib\\render", .kind = CBM_IMPORT_KIND_FUNCTION};
    CBMHashTable *saved_pkgmap = cbm_pipeline_get_pkgmap();
    cbm_pipeline_set_pkgmap(NULL);
    const cbm_gbuf_node_t *target = cbm_pipeline_resolve_import_node(
        &ctx, "main.php", "phpimports.main.__file__", CBM_LANG_PHP, &imp, NULL, NULL);
    int ok = decoy > 0 && valid > 0 && target && target->id == valid;
    cbm_pipeline_set_pkgmap(saved_pkgmap);
    cbm_gbuf_free(gbuf);
    return ok;
}

TEST(ei_php_null_namespace_map_keeps_php_candidate_issue1186) {
    ASSERT_TRUE(ei_php_null_map_candidate(false));
    ASSERT_TRUE(ei_php_null_map_candidate(true));
    PASS();
}

/* A require/include path is not a namespace use. Even with an empty namespace
 * map it retains generic path resolution to the named file. */
TEST(ei_php_require_path_keeps_generic_resolution_issue1186) {
    cbm_gbuf_t *gbuf = cbm_gbuf_new("phpimports", "/tmp");
    ASSERT_NOT_NULL(gbuf);
    int64_t valid = cbm_gbuf_upsert_node(gbuf, "File", "helper.php", "phpimports.lib.helper",
                                         "lib/helper.php", 1, 1, "{}");
    cbm_pipeline_ctx_t ctx = {.project_name = "phpimports", .gbuf = gbuf};
    CBMImport imp = {.local_name = "helper", .module_path = "lib/helper.php"};
    CBMHashTable *map = cbm_pipeline_namespace_map_build_names("phpimports", NULL, NULL, 0);
    CBMHashTable *saved_pkgmap = cbm_pipeline_get_pkgmap();
    cbm_pipeline_set_pkgmap(NULL);
    const cbm_gbuf_node_t *target = cbm_pipeline_resolve_import_node(
        &ctx, "main.php", "phpimports.main.__file__", CBM_LANG_PHP, &imp, map, NULL);
    int ok = map && valid > 0 && target && target->id == valid;
    cbm_pipeline_set_pkgmap(saved_pkgmap);
    cbm_pipeline_namespace_map_free(map);
    cbm_gbuf_free(gbuf);
    ASSERT_TRUE(ok);
    PASS();
}

/* ═══════════════════════════════════════════════════════════════════════════
 * PHP vendor-imported types — #1186 follow-up (CALLS / INHERITS / USAGE)
 *
 * With the vendor `use` unresolved, the edges that NAME the imported type fell
 * back to name guessing: `extends Request` bound to the project's own Request
 * class, calls on a Request-typed receiver to its same-named methods (or to a
 * TypeScript function), and the type references to that class. A name bound
 * by a vendor `use` must take the LSP result or nothing.
 * ═══════════════════════════════════════════════════════════════════════════ */

/* Missing source/target nodes or any failed query are fixture failures, not
 * evidence that a forbidden edge is absent. */
static int ei_php_checked_file_edges(cbm_store_t *store, const char *project, const char *source,
                                     const char *type, const char *target) {
    cbm_node_t *src = NULL, *dst = NULL;
    int nsrc = 0, ndst = 0;
    if (cbm_store_find_nodes_by_file(store, project, source, &src, &nsrc) != CBM_STORE_OK ||
        cbm_store_find_nodes_by_file(store, project, target, &dst, &ndst) != CBM_STORE_OK) {
        cbm_store_free_nodes(src, nsrc);
        cbm_store_free_nodes(dst, ndst);
        return -1;
    }
    int source_files = 0, target_files = 0, source_defs = 0, target_defs = 0;
    for (int i = 0; i < nsrc; i++) {
        source_files += src[i].label && strcmp(src[i].label, "File") == 0;
        source_defs += src[i].label &&
                       (strcmp(src[i].label, "Class") == 0 || strcmp(src[i].label, "Method") == 0);
    }
    for (int i = 0; i < ndst; i++) {
        target_files += dst[i].label && strcmp(dst[i].label, "File") == 0;
        target_defs += dst[i].label && (strcmp(dst[i].label, "Class") == 0 ||
                                        strcmp(dst[i].label, "Function") == 0 ||
                                        strcmp(dst[i].label, "Method") == 0);
    }
    int hits =
        source_files == 1 && target_files == 1 && source_defs > 0 && target_defs > 0 ? 0 : -1;
    for (int i = 0; hits >= 0 && i < nsrc; i++) {
        cbm_edge_t *edges = NULL;
        int count = 0;
        if (cbm_store_find_edges_by_source_type(store, src[i].id, type, &edges, &count) !=
            CBM_STORE_OK) {
            hits = -1;
        }
        for (int j = 0; hits >= 0 && j < count; j++) {
            cbm_node_t node = {0};
            if (cbm_store_find_node_by_id(store, edges[j].target_id, &node) != CBM_STORE_OK) {
                hits = -1;
            } else {
                hits += node.file_path && strcmp(node.file_path, target) == 0;
                cbm_node_free_fields(&node);
            }
        }
        cbm_store_free_edges(edges, count);
    }
    cbm_store_free_nodes(src, nsrc);
    cbm_store_free_nodes(dst, ndst);
    return hits;
}

static bool ei_php_vendor_sites_present(const char *source, const char *path) {
    CBMFileResult *r = cbm_extract_file(source, (int)strlen(source), CBM_LANG_PHP, "vendor_types",
                                        path, 0, NULL, NULL);
    if (!r)
        return false;
    const char *names[] = {"validated", "makeIt", "go", "build", "get", "sendAsync"};
    bool ok = r->defs.count > 0 && r->imports.count == 2;
    for (size_t i = 0; i < sizeof(names) / sizeof(names[0]); i++) {
        int found = 0;
        for (int j = 0; j < r->calls.count; j++) {
            const CBMCall *call = &r->calls.items[j];
            if (call->callee_name && strstr(call->callee_name, names[i]) &&
                call->enclosing_func_qn && strstr(call->enclosing_func_qn, "Foo.run") &&
                call->site_end_byte > call->site_start_byte &&
                call->site_end_byte <= strlen(source))
                found++;
        }
        ok = found == 1 && ok;
    }
    int request_uses = 0;
    for (int i = 0; i < r->usages.count; i++) {
        request_uses +=
            r->usages.items[i].ref_name && strcmp(r->usages.items[i].ref_name, "Request") == 0;
    }
    ok = request_uses > 0 && ok;
    cbm_free_result(r);
    return ok;
}

TEST(ei_php_vendor_types_never_bind_by_name_issue1186) {
    static const EILangFile f[] = {
        {"composer.json", "{\"autoload\":{\"psr-4\":{\"App\\\\\":\"app/\"}}}\n"},
        {"app/Http/Requests/Request.php",
         "<?php\nnamespace App\\Http\\Requests;\n\nclass Request {\n"
         "    public function validated() { return 1; }\n"
         "    public static function makeIt() { return 2; }\n"
         "    public function get($k) { return $k; }\n}\n"},
        {"app/Services/Svc.php", "<?php\nnamespace App\\Services;\n\nclass Svc {\n"
                                 "    public function go() { return 3; }\n"
                                 "    public static function build() { return 4; }\n}\n"},
        {"resources/js/api.ts", "export function sendAsync(x: number) { return x; }\n"},
        {"app/Http/Integrations/Foo.php", "<?php\nnamespace App\\Http\\Integrations;\n\n"
                                          "use Saloon\\Http\\Request;\nuse App\\Services\\Svc;\n\n"
                                          "class Foo extends Request {\n"
                                          "    public function run(Request $r, Svc $s) {\n"
                                          "        $r->validated();\n"
                                          "        Request::makeIt();\n"
                                          "        $made = new Request();\n"
                                          "        $s->go();\n"
                                          "        Svc::build();\n"
                                          "        $r->get('id');\n"
                                          "        return $r->sendAsync(1);\n"
                                          "    }\n}\n\n"
                                          "class Bar extends Svc {\n}\n"}};
    static const char *const foo = "app/Http/Integrations/Foo.php";
    static const char *const req = "app/Http/Requests/Request.php";
    static const char *const svc = "app/Services/Svc.php";
    static const struct {
        const char *type;
        const char *tgt;
        int want_min;
        int want_max;
    } checks[] = {
        {"INHERITS", req, 0, 0}, {"CALLS", req, 0, 0},
        {"USAGE", req, 0, 0},    {"CALLS", "resources/js/api.ts", 0, 0},
        {"INHERITS", svc, 1, 1}, {"CALLS", svc, 2, 2},
        {"CALLS", foo, 0, 0},    {"USAGE", svc, 1, 1 << 20},
    };
    ASSERT_TRUE(ei_php_vendor_sites_present(f[4].content, foo));
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, 5);
    int ok = store != NULL;
    for (size_t i = 0; store && i < sizeof(checks) / sizeof(checks[0]); i++) {
        int got = ei_php_checked_file_edges(store, lp.project, foo, checks[i].type, checks[i].tgt);
        if (got < checks[i].want_min || got > checks[i].want_max) {
            fprintf(stderr, "  [%s] Foo.php -> %s: got %d, want %d..%d\n", checks[i].type,
                    checks[i].tgt, got, checks[i].want_min, checks[i].want_max);
            ok = 0;
        }
    }
    ei_cleanup(&lp, store);
    ASSERT_TRUE(ok);
    PASS();
}

/* A vendor `use function` import shares its local name with a project class the
 * file also imports. `new Thing()`, a `Thing $t` parameter and `extends Thing`
 * name the class, so the function import must not veto their edges. The check
 * reads each site's syntax from the parse tree, which the sequential
 * definitions pass (a repo of 50 files or fewer) keeps for PHP results. */
TEST(ei_php_vendor_function_import_keeps_same_named_class_sites) {
    static const EILangFile f[] = {
        {"composer.json", "{\"autoload\":{\"psr-4\":{\"App\\\\\":\"app/\"}}}\n"},
        {"app/Models/Thing.php", "<?php\nnamespace App\\Models;\n\nclass Thing {\n"
                                 "    public function __construct() {}\n"
                                 "    public function go() { return 1; }\n}\n"},
        {"app/Http/UsesThing.php", "<?php\nnamespace App\\Http;\n\n"
                                   "use App\\Models\\Thing;\nuse function Vendor\\Lib\\Thing;\n\n"
                                   "class UsesThing extends Thing {\n"
                                   "    public function run(Thing $t) {\n"
                                   "        $made = new Thing();\n"
                                   "        return $made->go();\n"
                                   "    }\n}\n"}};
    static const char *const uses = "app/Http/UsesThing.php";
    static const char *const thing = "app/Models/Thing.php";
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, 3);
    int calls = store ? ei_php_checked_file_edges(store, lp.project, uses, "CALLS", thing) : -1;
    int usages = store ? ei_php_checked_file_edges(store, lp.project, uses, "USAGE", thing) : -1;
    int inherits =
        store ? ei_php_checked_file_edges(store, lp.project, uses, "INHERITS", thing) : -1;
    ei_cleanup(&lp, store);
    if (calls != 2 || usages != 2 || inherits != 1) {
        fprintf(stderr,
                "  UsesThing.php -> Thing.php: CALLS %d (want 2), USAGE %d (want 2), "
                "INHERITS %d (want 1)\n",
                calls, usages, inherits);
    }
    ASSERT_EQ(calls, 2);    /* new Thing() and $made->go() */
    ASSERT_EQ(usages, 2);   /* extends Thing and the Thing $t parameter */
    ASSERT_EQ(inherits, 1); /* never vetoed: control */
    PASS();
}

/* Build the metadata through the production writer, then challenge its
 * readback. A File node or an empty edge query alone is never completeness. */
static bool ei_php_seed_result(cbm_gbuf_t *gb, const char *project, const char *rel,
                               const CBMFileResult *r) {
    char *qn = cbm_pipeline_fqn_compute(project, rel, "__file__");
    if (!qn)
        return false;
    int64_t id = cbm_gbuf_upsert_node(gb, "File", rel, qn, rel, 0, 0, "{}");
    free(qn);
    if (id <= 0 || !r || r->defs.count == 0)
        return false;
    for (int i = 0; i < r->defs.count; i++) {
        const CBMDefinition *d = &r->defs.items[i];
        if (!d->label || !d->name || !d->qualified_name ||
            cbm_gbuf_upsert_node(gb, d->label, d->name, d->qualified_name, rel, d->start_line,
                                 d->end_line, "{}") <= 0)
            return false;
    }
    return true;
}

TEST(ei_php_binding_snapshot_requires_current_complete_evidence) {
    const char *source = "<?php\nnamespace Local;\nuse Vendor\\Http\\Request;\n"
                         "class Main { function run(Request $r) { $r->send(); } }\n";
    CBMFileResult *r =
        cbm_extract_file(source, (int)strlen(source), CBM_LANG_PHP, "p", "main.php", 0, NULL, NULL);
    ASSERT_NOT_NULL(r);
    ASSERT_EQ(r->imports.count, 1);
    ASSERT_GT(r->calls.count, 0);
    cbm_gbuf_t *gb = cbm_gbuf_new("p", "/tmp");
    ASSERT_NOT_NULL(gb);
    cbm_php_vendor_names_t names = {0};
    cbm_pipeline_php_vendor_names_build(NULL, "p", "main.php", r, &names);
    ASSERT_NULL(names.targets);
    cbm_pipeline_php_vendor_names_build(gb, "p", "main.php", r, &names);
    ASSERT_NULL(names.targets); /* no File node */
    ASSERT_TRUE(ei_php_seed_result(gb, "p", "main.php", r));
    char *file_qn = cbm_pipeline_fqn_compute("p", "main.php", "__file__");
    ASSERT_NOT_NULL(file_qn);
    const cbm_gbuf_node_t *file = cbm_gbuf_find_by_qn(gb, file_qn);
    ASSERT_NOT_NULL(file);
    cbm_pipeline_php_vendor_names_build(gb, "p", "main.php", r, &names);
    ASSERT_NULL(names.targets); /* legacy File properties */
    const char *rels[] = {"main.php"};
    CBMFileResult *results[] = {r};
    CBMHashTable *ns = cbm_pipeline_namespace_map_build("p", results, rels, 1);
    ASSERT_NOT_NULL(ns);
    cbm_pipeline_ctx_t ctx = {.project_name = "p", .gbuf = gb};
    CBMHashTable *saved = cbm_pipeline_get_pkgmap();
    cbm_pipeline_set_pkgmap(NULL);
    cbm_pipeline_php_create_import_edges(&ctx, r, "main.php", file_qn, file, ns);
    cbm_pipeline_set_pkgmap(saved);
    const cbm_gbuf_edge_t **edges = NULL;
    int edge_count = -1;
    ASSERT_EQ(cbm_gbuf_find_edges_by_source_type(gb, file->id, "IMPORTS", &edges, &edge_count), 0);
    ASSERT_EQ(edge_count, 0);
    cbm_pipeline_php_vendor_names_build(gb, "p", "main.php", r, &names);
    ASSERT_NOT_NULL(names.targets);
    ASSERT_NULL(names.targets[0]);
    ASSERT_TRUE(cbm_pipeline_php_vendor_bound(&names, "Request"));
    cbm_pipeline_php_vendor_names_free(&names);

    /* A failed/unknown resolver state cannot reuse the preceding proof. */
    cbm_pipeline_set_pkgmap(NULL);
    cbm_pipeline_php_create_import_edges(&ctx, r, "main.php", file_qn, file, NULL);
    cbm_pipeline_set_pkgmap(saved);
    cbm_pipeline_php_vendor_names_build(gb, "p", "main.php", r, &names);
    ASSERT_NULL(names.targets);
    char overlong[4096];
    memset(overlong, 'X', sizeof(overlong));
    memcpy(overlong + sizeof(overlong) - 9, "\\Request", 9);
    CBMImport oversized = r->imports.items[0];
    oversized.module_path = overlong;
    CBMFileResult oversized_result = *r;
    oversized_result.imports.items = &oversized;
    cbm_pipeline_set_pkgmap(NULL);
    cbm_pipeline_php_create_import_edges(&ctx, &oversized_result, "main.php", file_qn, file, ns);
    cbm_pipeline_set_pkgmap(saved);
    cbm_pipeline_php_vendor_names_build(gb, "p", "main.php", &oversized_result, &names);
    ASSERT_NULL(names.targets);
    cbm_pipeline_set_pkgmap(NULL);
    cbm_pipeline_php_create_import_edges(&ctx, r, "main.php", file_qn, file, ns);
    cbm_pipeline_set_pkgmap(saved);
    cbm_pipeline_php_vendor_names_build(gb, "p", "main.php", r, &names);
    ASSERT_NOT_NULL(names.targets);
    cbm_pipeline_php_vendor_names_free(&names);

    CBMImport changed = r->imports.items[0];
    changed.module_path = "Different\\Http\\Request";
    CBMFileResult stale = *r;
    stale.imports.items = &changed;
    cbm_pipeline_php_vendor_names_build(gb, "p", "main.php", &stale, &names);
    ASSERT_NULL(names.targets); /* old marker does not cover new extraction */
    stale.imports.count = 0;
    cbm_pipeline_php_vendor_names_build(gb, "p", "main.php", &stale, &names);
    ASSERT_NULL(names.targets); /* even removal invalidates the full manifest */

    ASSERT_EQ(
        cbm_gbuf_node_set_properties_json((cbm_gbuf_node_t *)file, "{\"php_imports_complete\":1}"),
        0);
    cbm_pipeline_php_vendor_names_build(gb, "p", "main.php", r, &names);
    ASSERT_NULL(names.targets);
    ASSERT_EQ(cbm_gbuf_node_set_properties_json((cbm_gbuf_node_t *)file, "{invalid"), 0);
    cbm_pipeline_php_vendor_names_build(gb, "p", "main.php", r, &names);
    ASSERT_NULL(names.targets);
    cbm_pipeline_namespace_map_free(ns);
    free(file_qn);
    cbm_gbuf_free(gb);
    cbm_free_result(r);
    PASS();
}

TEST(ei_php_binding_snapshot_groups_kinds_and_invalidates_failed_rebuild) {
    const char *source =
        "<?php\nnamespace Local;\n"
        "use Lib\\Pkg\\{Thing as Same, function render as Same, const VALUE as Same};\n"
        "class Main { function run(Same $x) { $x->go(); } }\n";
    const char *library =
        "<?php\nnamespace Lib\\Pkg;\n"
        "class Thing { function go() {} }\nfunction render() {}\nconst VALUE = 1;\n";
    CBMFileResult *r =
        cbm_extract_file(source, (int)strlen(source), CBM_LANG_PHP, "p", "main.php", 0, NULL, NULL);
    CBMFileResult *lib = cbm_extract_file(library, (int)strlen(library), CBM_LANG_PHP, "p",
                                          "lib/Thing.php", 0, NULL, NULL);
    ASSERT_NOT_NULL(r);
    ASSERT_NOT_NULL(lib);
    ASSERT_EQ(r->imports.count, 3);
    int class_kind = 0, function_kind = 0, const_kind = 0;
    for (int i = 0; i < r->imports.count; i++) {
        ASSERT_STR_EQ(r->imports.items[i].local_name, "Same");
        class_kind += r->imports.items[i].kind == CBM_IMPORT_KIND_DEFAULT;
        function_kind += r->imports.items[i].kind == CBM_IMPORT_KIND_FUNCTION;
        const_kind += r->imports.items[i].kind == CBM_IMPORT_KIND_CONST;
    }
    ASSERT_EQ(class_kind, 1);
    ASSERT_EQ(function_kind, 1);
    ASSERT_EQ(const_kind, 1);
    cbm_gbuf_t *gb = cbm_gbuf_new("p", "/tmp");
    ASSERT_NOT_NULL(gb);
    ASSERT_TRUE(ei_php_seed_result(gb, "p", "main.php", r));
    ASSERT_TRUE(ei_php_seed_result(gb, "p", "lib/Thing.php", lib));
    char *file_qn = cbm_pipeline_fqn_compute("p", "main.php", "__file__");
    char *target_qn = cbm_pipeline_fqn_compute("p", "lib/Thing.php", "__file__");
    ASSERT_NOT_NULL(file_qn);
    ASSERT_NOT_NULL(target_qn);
    const cbm_gbuf_node_t *file = cbm_gbuf_find_by_qn(gb, file_qn);
    ASSERT_NOT_NULL(file);
    CBMFileResult *results[] = {r, lib};
    const char *rels[] = {"main.php", "lib/Thing.php"};
    CBMHashTable *ns = cbm_pipeline_namespace_map_build("p", results, rels, 2);
    ASSERT_NOT_NULL(ns);
    cbm_pipeline_ctx_t ctx = {.project_name = "p", .gbuf = gb};
    CBMHashTable *saved = cbm_pipeline_get_pkgmap();
    cbm_pipeline_set_pkgmap(NULL);
    cbm_pipeline_php_create_import_edges(&ctx, r, "main.php", file_qn, file, ns);
    cbm_pipeline_set_pkgmap(saved);
    cbm_php_vendor_names_t names = {0};
    cbm_pipeline_php_vendor_names_build(gb, "p", "main.php", r, &names);
    ASSERT_NOT_NULL(names.targets);
    for (int i = 0; i < r->imports.count; i++)
        ASSERT_STR_EQ(names.targets[i], target_qn);
    ASSERT_TRUE(!cbm_pipeline_php_vendor_bound(&names, "Same"));
    cbm_pipeline_php_vendor_names_free(&names);
    const cbm_gbuf_edge_t **edges = NULL;
    int edge_count = -1;
    ASSERT_EQ(cbm_gbuf_find_edges_by_source_type(gb, file->id, "IMPORTS", &edges, &edge_count), 0);
    ASSERT_EQ(edge_count, 1); /* same target and alias, three represented kinds */
    ASSERT_NOT_NULL(strstr(edges[0]->properties_json, "php_import_bindings"));

    /* A copied File marker cannot certify legacy, malformed or dangling
     * IMPORTS rows. The query succeeds and returns the deliberately bad row. */
    const char *bad_properties[] = {
        "{\"local_name\":\"Same\"}",
        "{\"local_name\":\"Same\",\"php_import_bindings\":[{\"kind\":0}]}",
        edges[0]->properties_json,
    };
    for (int bad = 0; bad < 3; bad++) {
        cbm_gbuf_t *legacy = cbm_gbuf_new("p", "/tmp");
        ASSERT_NOT_NULL(legacy);
        ASSERT_TRUE(ei_php_seed_result(legacy, "p", "main.php", r));
        ASSERT_TRUE(ei_php_seed_result(legacy, "p", "lib/Thing.php", lib));
        const cbm_gbuf_node_t *legacy_file = cbm_gbuf_find_by_qn(legacy, file_qn);
        const cbm_gbuf_node_t *legacy_target = cbm_gbuf_find_by_qn(legacy, target_qn);
        ASSERT_NOT_NULL(legacy_file);
        ASSERT_NOT_NULL(legacy_target);
        ASSERT_EQ(cbm_gbuf_node_set_properties_json((cbm_gbuf_node_t *)legacy_file,
                                                    file->properties_json),
                  0);
        cbm_gbuf_insert_edge(legacy, legacy_file->id,
                             bad == 2 ? legacy_target->id + 10000 : legacy_target->id, "IMPORTS",
                             bad_properties[bad]);
        const cbm_gbuf_edge_t **bad_edges = NULL;
        int bad_count = 0;
        ASSERT_EQ(cbm_gbuf_find_edges_by_source_type(legacy, legacy_file->id, "IMPORTS", &bad_edges,
                                                     &bad_count),
                  0);
        ASSERT_EQ(bad_count, 1);
        cbm_pipeline_php_vendor_names_build(legacy, "p", "main.php", r, &names);
        ASSERT_NULL(names.targets);
        cbm_gbuf_free(legacy);
    }

    CBMImport duplicates[] = {r->imports.items[0], r->imports.items[0]};
    CBMFileResult malformed = *r;
    malformed.imports.items = duplicates;
    malformed.imports.count = 2;
    cbm_pipeline_set_pkgmap(NULL);
    cbm_pipeline_php_create_import_edges(&ctx, &malformed, "main.php", file_qn, file, ns);
    cbm_pipeline_set_pkgmap(saved);
    ASSERT_NOT_NULL(strstr(file->properties_json, "\"php_imports_complete\":0"));
    cbm_pipeline_php_vendor_names_build(gb, "p", "main.php", &malformed, &names);
    ASSERT_NULL(names.targets);
    cbm_pipeline_php_vendor_names_build(gb, "p", "main.php", r, &names);
    ASSERT_NULL(names.targets); /* failed rebuild cannot revive old proof */
    cbm_pipeline_namespace_map_free(ns);
    free(file_qn);
    free(target_qn);
    cbm_gbuf_free(gb);
    cbm_free_result(r);
    cbm_free_result(lib);
    PASS();
}

TEST(ei_php_psr4_missing_class_leaves_type_evidence_unknown) {
    EILangFile files[] = {
        {"composer.json",
         "{\"autoload\":{\"psr-4\":{\"App\\\\\":\"app/\",\"Vendor\\\\\":\"missing/\"}}}\n"},
        {"app/Svc.php", "<?php\nnamespace App;\nclass Svc { function go() {} }\n"},
        {"app/Main.php", "<?php\nnamespace App;\nuse Vendor\\Request;\nuse App\\Svc;\n"
                         "class Main { function run(Request $r, Svc $s) { $s->go(); } }\n"},
    };
    CBMFileResult *r = cbm_extract_file(files[2].content, (int)strlen(files[2].content),
                                        CBM_LANG_PHP, "p", files[2].name, 0, NULL, NULL);
    ASSERT_NOT_NULL(r);
    ASSERT_EQ(r->imports.count, 2);
    int sites = 0;
    for (int i = 0; i < r->calls.count; i++) {
        const CBMCall *c = &r->calls.items[i];
        sites += c->callee_name && strstr(c->callee_name, "go") && c->enclosing_func_qn &&
                 strstr(c->enclosing_func_qn, "Main.run") && c->site_end_byte > c->site_start_byte;
    }
    cbm_free_result(r);
    ASSERT_EQ(sites, 1);
    const char *covered_missing = files[0].content;
    const char *empty_prefix =
        "{\"autoload\":{\"psr-4\":{\"App\\\\\":\"app/\",\"\":\"missing/\"}}}\n";
    /* The baseline resolver also cannot certify a Composer fallback prefix. */
    for (int scenario = 0; scenario < 2; scenario++) {
        files[0].content = scenario == 0 ? covered_missing : empty_prefix;
        EILangProj lp;
        cbm_store_t *store = ei_index_files(&lp, files, 3);
        bool ok = store != NULL;
        cbm_node_t *nodes = NULL;
        int count = 0, file_count = 0;
        if (!store || cbm_store_find_nodes_by_file(store, lp.project, "app/Main.php", &nodes,
                                                   &count) != CBM_STORE_OK) {
            ok = false;
        }
        for (int i = 0; i < count; i++) {
            if (nodes[i].label && strcmp(nodes[i].label, "File") == 0) {
                file_count++;
                ok = nodes[i].properties_json &&
                     !strstr(nodes[i].properties_json, "\"php_imports_complete\":1") && ok;
            }
        }
        cbm_store_free_nodes(nodes, count);
        char target[512];
        if (store) {
            ok = ei_import_target_path(store, lp.project, "app/Main.php", "Request", target,
                                       sizeof(target)) == 0 &&
                 ok;
            ok = ei_import_target_path(store, lp.project, "app/Main.php", "Svc", target,
                                       sizeof(target)) == 1 &&
                 strcmp(target, "app/Svc.php") == 0 && ok;
            ok = ei_php_checked_file_edges(store, lp.project, "app/Main.php", "CALLS",
                                           "app/Svc.php") == 1 &&
                 ok;
        }
        ei_cleanup(&lp, store);
        ASSERT_EQ(file_count, 1);
        ASSERT_TRUE(ok);
    }
    PASS();
}

/* Two manifests can declare the same package name: a repository's own go.mod
 * and a test fixture's copy of it. Which extraction worker parses which manifest
 * is thread scheduling, so the package map must not depend on it. The manifest
 * nearest the repository root wins, and an equal depth is settled by path.
 * Found on cli/cli, where the fixture won in about one index run in thirty and
 * the IMPORTS edges fell from 3,869 to 690. */
static char *ei_pkgmap_winner(const char *first_worker_manifest,
                              const char *second_worker_manifest) {
    static const char go_mod[] = "module github.com/acme/tool/v2\n\ngo 1.22\n";
    cbm_pkg_entries_t workers[2];
    cbm_pkg_entries_init(&workers[0]);
    cbm_pkg_entries_init(&workers[1]);
    bool parsed = cbm_pkgmap_try_parse("go.mod", first_worker_manifest, go_mod, (int)strlen(go_mod),
                                       &workers[0]) &&
                  cbm_pkgmap_try_parse("go.mod", second_worker_manifest, go_mod,
                                       (int)strlen(go_mod), &workers[1]);
    CBMHashTable *map = parsed ? cbm_pkgmap_build(workers, 2, "proj") : NULL;
    const char *qn = map ? (const char *)cbm_ht_get(map, "github.com/acme/tool/v2") : NULL;
    char *winner = qn ? strdup(qn) : NULL;
    if (map) {
        cbm_pkgmap_free(map);
    }
    cbm_pkg_entries_free(&workers[0]);
    cbm_pkg_entries_free(&workers[1]);
    return winner;
}

TEST(ei_pkgmap_duplicate_package_name_prefers_root_manifest_in_any_worker_order) {
    char *want = cbm_pipeline_fqn_module("proj", "");
    char *root_first = ei_pkgmap_winner("go.mod", ".github/codeql/tests/fixture/go.mod");
    char *fixture_first = ei_pkgmap_winner(".github/codeql/tests/fixture/go.mod", "go.mod");
    bool root_first_ok = want && root_first && strcmp(root_first, want) == 0;
    bool fixture_first_ok = want && fixture_first && strcmp(fixture_first, want) == 0;
    free(want);
    free(root_first);
    free(fixture_first);
    ASSERT_TRUE(root_first_ok);
    ASSERT_TRUE(fixture_first_ok);
    PASS();
}

TEST(ei_pkgmap_duplicate_package_name_at_equal_depth_is_settled_by_path) {
    char *want = cbm_pipeline_fqn_module("proj", "examples/alpha");
    char *alpha_first = ei_pkgmap_winner("examples/alpha/go.mod", "examples/beta/go.mod");
    char *beta_first = ei_pkgmap_winner("examples/beta/go.mod", "examples/alpha/go.mod");
    bool alpha_first_ok = want && alpha_first && strcmp(alpha_first, want) == 0;
    bool beta_first_ok = want && beta_first && strcmp(beta_first, want) == 0;
    free(want);
    free(alpha_first);
    free(beta_first);
    ASSERT_TRUE(alpha_first_ok);
    ASSERT_TRUE(beta_first_ok);
    PASS();
}

/* One manifest can yield two candidates for its own package name: a
 * pyproject.toml registers src/<name> first and <name> second, and the first
 * has always won. Ordering the manifests of a repository (above) must not
 * reorder the candidates of one manifest. When the nearest-the-root rule was
 * applied to every candidate of a name, the second one won for every Python
 * package, and flask's `from flaskr import create_app` in examples/tutorial
 * bound to the celery example's create_app. */
static char *ei_pkgmap_pyproject_winner(bool tutorial_parsed_by_first_worker) {
    static const char tutorial[] = "[project]\nname = \"flaskr\"\n";
    static const char celery[] = "[project]\nname = \"flask-example-celery\"\n";
    cbm_pkg_entries_t workers[2];
    cbm_pkg_entries_init(&workers[0]);
    cbm_pkg_entries_init(&workers[1]);
    int tutorial_worker = tutorial_parsed_by_first_worker ? 0 : 1;
    bool parsed =
        cbm_pkgmap_try_parse("pyproject.toml", "examples/tutorial/pyproject.toml", tutorial,
                             (int)strlen(tutorial), &workers[tutorial_worker]) &&
        cbm_pkgmap_try_parse("pyproject.toml", "examples/celery/pyproject.toml", celery,
                             (int)strlen(celery), &workers[1 - tutorial_worker]);
    CBMHashTable *map = parsed ? cbm_pkgmap_build(workers, 2, "proj") : NULL;
    const char *qn = map ? (const char *)cbm_ht_get(map, "flaskr") : NULL;
    char *winner = qn ? strdup(qn) : NULL;
    if (map) {
        cbm_pkgmap_free(map);
    }
    cbm_pkg_entries_free(&workers[0]);
    cbm_pkg_entries_free(&workers[1]);
    return winner;
}

TEST(ei_pkgmap_one_manifest_keeps_its_candidate_order) {
    char *want = cbm_pipeline_fqn_module("proj", "examples/tutorial/src/flaskr/__init__");
    char *tutorial_first = ei_pkgmap_pyproject_winner(true);
    char *celery_first = ei_pkgmap_pyproject_winner(false);
    bool tutorial_first_ok = want && tutorial_first && strcmp(tutorial_first, want) == 0;
    bool celery_first_ok = want && celery_first && strcmp(celery_first, want) == 0;
    free(want);
    free(tutorial_first);
    free(celery_first);
    ASSERT_TRUE(tutorial_first_ok);
    ASSERT_TRUE(celery_first_ok);
    PASS();
}

/* The same defect seen from the graph: an example project's test imports its
 * own package by name, and a sibling example defines a function of the same
 * name. The import must bind the importing project's own package. */
TEST(ei_python_example_project_import_binds_its_own_package) {
    static const EILangFile f[] = {
        {"examples/celery/pyproject.toml", "[project]\nname = \"flask-example-celery\"\n"},
        {"examples/celery/src/task_app/__init__.py", "def create_app():\n    return 1\n"},
        {"examples/tutorial/pyproject.toml", "[project]\nname = \"flaskr\"\n"},
        {"examples/tutorial/flaskr/__init__.py", "def create_app(config=None):\n    return 2\n"},
        {"examples/tutorial/tests/conftest.py",
         "from flaskr import create_app\n\ndef app():\n    return create_app()\n"}};
    EILangProj lp;
    cbm_store_t *store = ei_index_files(&lp, f, 5);
    char target[512] = "";
    int edges =
        store ? ei_import_target_path(store, lp.project, "examples/tutorial/tests/conftest.py",
                                      "create_app", target, sizeof(target))
              : -1;
    bool own_package = strcmp(target, "examples/tutorial/flaskr/__init__.py") == 0;
    ei_cleanup(&lp, store);
    ASSERT_EQ(edges, 1);
    ASSERT_TRUE(own_package);
    PASS();
}

/* ═══════════════════════════════════════════════════════════════════════════
 * SUITE registration
 * ═══════════════════════════════════════════════════════════════════════════ */

SUITE(edge_imports) {
    RUN_TEST(ei_relative_astro_css_imports_issue2558);
    RUN_TEST(ei_nix_parent_relative_import_issue2797);
    RUN_TEST(ei_thrift_parent_relative_import_issue2797);

    /* ── GREEN GUARDS — Python (must stay passing) ── */
    RUN_TEST(ei_python_relative_from_import);
    RUN_TEST(ei_python_absolute_import);
    RUN_TEST(ei_python_from_absolute_import);
    RUN_TEST(ei_python_from_multi_names);
    RUN_TEST(ei_python_aliased_import);
    RUN_TEST(ei_python_subpackage_import);
    RUN_TEST(ei_python_wildcard_import);
    RUN_TEST(ei_python_package_sibling_import);

    /* ── GREEN GUARDS — TypeScript (must stay passing) ── */
    RUN_TEST(ei_typescript_named_relative_import);
    RUN_TEST(ei_typescript_dotted_relative_import_targets_source_module_issue1682);
    RUN_TEST(ei_typescript_dotted_alias_import_targets_source_module);
    RUN_TEST(ei_typescript_alias_import_non_js_file_targets_its_module);
    RUN_TEST(ei_typescript_alias_import_spelled_ext_on_dotted_name);
#ifndef _WIN32
    RUN_TEST(ei_typescript_alias_import_keeps_question_mark_folder);
#endif
    RUN_TEST(ei_typescript_default_import);
    RUN_TEST(ei_typescript_namespace_import);
    RUN_TEST(ei_typescript_aliased_import);
    RUN_TEST(ei_typescript_multi_names_import);
    RUN_TEST(ei_typescript_subdir_import);
    RUN_TEST(ei_typescript_re_export);
    RUN_TEST(ei_typescript_type_import);
    RUN_TEST(ei_es_import_of_missing_file_or_external_package_binds_nothing);

    /* ── GREEN GUARDS — Go (must stay passing) ── */
    RUN_TEST(ei_go_same_module_import);
    RUN_TEST(ei_go_grouped_import_block);
    RUN_TEST(ei_go_aliased_import);
    RUN_TEST(ei_go_dot_import);
    RUN_TEST(ei_go_subpackage_import);
    RUN_TEST(ei_go_blank_import);
    RUN_TEST(ei_go_two_consumers_same_package);
    RUN_TEST(ei_go_import_never_binds_symbol);
    RUN_TEST(ei_py_external_import_never_binds_project_symbol);
    RUN_TEST(ei_ts_external_import_never_binds_project_symbol);
    RUN_TEST(ei_ts_package_value_never_binds_test_fake);
    RUN_TEST(ei_tsx_wrapped_component_is_a_function);
    RUN_TEST(ei_ts_barrel_reexport_resolves_to_definer);
    RUN_TEST(ei_ts_barrel_ambiguous_star_and_cycle);
    RUN_TEST(ei_ts_namespace_barrel_member_calls);
    RUN_TEST(ei_ts_dynamic_import_through_barrel);
    RUN_TEST(ei_ts_barrel_survives_incremental_refresh);
    RUN_TEST(ei_ts_explicit_export_shadows_star);
    RUN_TEST(ei_ts_renamed_import_links_to_definition);
    RUN_TEST(ei_ts_own_file_const_component_links);
    RUN_TEST(ei_ts_default_export_links_to_declaration);
    RUN_TEST(ei_ts_component_alias_links);
    RUN_TEST(ei_ts_dynamic_import_links);
    RUN_TEST(ei_ts_factory_return_links);
    RUN_TEST(ei_ts_renamed_value_reference_links);
    RUN_TEST(ei_ts_helper_shadow_long_body);
    RUN_TEST(ei_ts_import_bound_bare_call_never_same_file);
    RUN_TEST(ei_ts_named_import_member_never_sibling_by_suffix);
    RUN_TEST(ei_ts_namespace_member_by_exact_walk);
    RUN_TEST(ei_ts_field_never_typed_by_merged_namespace_class);
    RUN_TEST(ei_ts_same_file_exported_instance_links);
    RUN_TEST(ei_ts_object_literal_arrow_links);
    RUN_TEST(ei_ts_inline_type_member_links);
    RUN_TEST(ei_ts_interface_typed_receiver_links_what_the_code_shows);
    RUN_TEST(ei_ts_utility_alias_receiver_links_wrapped_type);
    RUN_TEST(ei_ts_nested_level_member_links_through_level);
    RUN_TEST(ei_ts_subscript_reads_declared_type);
    RUN_TEST(ei_ts_typeof_member_links);
    RUN_TEST(ei_ts_param_and_global_calls_not_module_decl);
    RUN_TEST(ei_ts_call_proven_member_links);
    RUN_TEST(ei_ts_member_proven_only_through_its_owner);
    RUN_TEST(ei_ts_param_gate_judged_by_nearest_binding);
    RUN_TEST(ei_ts_fn_expr_calls_under_own_name);
    RUN_TEST(ei_ts_imported_class_static_types_result);
    RUN_TEST(ei_ts_inline_object_member_in_intersection_or_union);
    RUN_TEST(ei_ts_cross_file_member_types);
    RUN_TEST(ei_ts_union_field_object_member_links);
    RUN_TEST(ei_ts_local_rename_export_links);
    RUN_TEST(ei_ts_nullish_fallback_types_result);
    RUN_TEST(ei_ts_decorator_arguments_resolve_calls);
    RUN_TEST(ei_ts_object_literal_refs_link_functions);
    RUN_TEST(ei_ts_readonly_arrays_and_imported_generics_resolve);
    RUN_TEST(ei_ts_interface_companion_calls_the_value);
    RUN_TEST(ei_ts_react_refs_type_current);
    RUN_TEST(ei_ts_union_function_member_is_a_method);
    RUN_TEST(ei_ts_arrow_factory_return_crosses_files);
    RUN_TEST(ei_ts_type_import_in_type_args_keeps_the_file);
    RUN_TEST(ei_ts_dynamic_import_class_builds_typed_instance);
    RUN_TEST(ei_ts_typed_field_shapes_resolve);
    RUN_TEST(ei_ts_return_query_resolve);
    RUN_TEST(ei_ts_dynamic_import_loader);
    RUN_TEST(ei_ts_zustand_store_get_state);
    RUN_TEST(ei_ts_mock_factory_forward_links_variable);
    RUN_TEST(ei_ts_class_list_listener_links);
    RUN_TEST(ei_ts_var_object_type_links);
    RUN_TEST(ei_ts_renamed_variable_import_links);
    RUN_TEST(ei_ts_arrow_in_generic_links);
    RUN_TEST(ei_ts_imported_value_not_module);
    RUN_TEST(ei_ts_alias_value_links);
    RUN_TEST(ei_ts_destructured_member_links);
    RUN_TEST(ei_ts_mock_member_links);
    RUN_TEST(ei_ts_cast_imported_type_links);
    RUN_TEST(ei_ts_shape_links);
    RUN_TEST(ei_ts_held_shadow);
    RUN_TEST(ei_ts_opaque_default);
    RUN_TEST(ei_ts_index_import);
    RUN_TEST(ei_ts_held_function);
    RUN_TEST(ei_ts_actual_module);
    RUN_TEST(ei_ts_each_table);
    RUN_TEST(ei_ts_opaque_receiver);
    RUN_TEST(ei_ts_review_links);
    RUN_TEST(ei_ts_same_name_module);
    RUN_TEST(ei_ts_declared_params);
    RUN_TEST(ei_ts_declared_values);
    RUN_TEST(ei_ts_test_reach);
    RUN_TEST(ei_ts_dynamic_member);
    RUN_TEST(ei_js_require_ambiguous_suffix_refused);
    RUN_TEST(ei_ts_typed_unindexed_receiver_never_same_file);
    RUN_TEST(ei_py_external_base_never_inherits_project_class);
    RUN_TEST(ei_cpp_header_include_targets_header_file);

    /* ── GREEN GUARDS — Scala package-aware resolution ── */
    RUN_TEST(ei_scala_package_imports_ignore_physical_layout);
    RUN_TEST(ei_java_import_ignores_scala_package_prefix);
    RUN_TEST(ei_scala_imports_java_class_from_mixed_package);
    RUN_TEST(ei_java_import_of_mixed_package_binds_java_file);
    RUN_TEST(ei_scala_split_package_same_name_top_level_is_ambiguous);
    RUN_TEST(ei_scala_import_ignores_nested_same_name);
    RUN_TEST(ei_scala_unresolvable_member_import_yields_no_owner_edge);
    RUN_TEST(ei_scala_chained_package_clauses_resolve);
    RUN_TEST(ei_scala_import_ignores_java_nested_type_of_same_name);
    RUN_TEST(ei_scala_incremental_reindex_keeps_imports_into_unchanged_packages);

    /* ── RED REPRODUCTIONS — Rust (expected to FAIL until pipeline fixed) ── */
    RUN_TEST(ei_rust_mod_plus_use);
    RUN_TEST(ei_rust_use_crate_path);
    RUN_TEST(ei_rust_grouped_use);
    RUN_TEST(ei_rust_aliased_use);
    RUN_TEST(ei_rust_pub_re_export);
    RUN_TEST(ei_rust_struct_use);
    RUN_TEST(ei_rust_glob_use);
    RUN_TEST(ei_rust_trait_use);

    /* ── RED REPRODUCTIONS — Kotlin (expected to FAIL until pipeline fixed) ── */
    RUN_TEST(ei_kotlin_basic_class_import);
    RUN_TEST(ei_kotlin_toplevel_function_import);
    RUN_TEST(ei_kotlin_aliased_import);
    RUN_TEST(ei_kotlin_wildcard_import);
    RUN_TEST(ei_kotlin_multiple_imports);
    RUN_TEST(ei_kotlin_object_member_import);
    RUN_TEST(ei_kotlin_data_class_import);

    /* ── RED REPRODUCTIONS — Java (expected to FAIL until pipeline fixed) ── */
    RUN_TEST(ei_java_basic_class_import);
    RUN_TEST(ei_java_subpackage_import);
    RUN_TEST(ei_java_wildcard_import);
    RUN_TEST(ei_java_static_import);
    RUN_TEST(ei_java_multiple_imports);
    RUN_TEST(ei_java_interface_import);
    RUN_TEST(ei_java_static_wildcard_import);

    /* ── RED REPRODUCTIONS — C# (expected to FAIL until pipeline fixed) ── */
    RUN_TEST(ei_csharp_basic_using);
    RUN_TEST(ei_csharp_aliased_using);
    RUN_TEST(ei_csharp_using_static);
    RUN_TEST(ei_csharp_multiple_usings);
    RUN_TEST(ei_csharp_interface_using);
    RUN_TEST(ei_csharp_subnamespace_using);
    RUN_TEST(ei_csharp_file_scoped_namespace);

    /* ── RED REPRODUCTIONS — PHP (expected to FAIL until pipeline fixed) ── */
    RUN_TEST(ei_php_basic_use);
    RUN_TEST(ei_php_aliased_use);
    RUN_TEST(ei_php_grouped_use);
    RUN_TEST(ei_php_function_use);
    RUN_TEST(ei_php_const_use);
    RUN_TEST(ei_php_multiple_use_statements);
    RUN_TEST(ei_php_interface_use);
    RUN_TEST(ei_php_psr4_class_per_file_issue1186);
    RUN_TEST(ei_php_psr4_nested_subnamespace_issue1186);
    RUN_TEST(ei_php_psr4_multiple_roots_longest_prefix_issue1186);
    RUN_TEST(ei_php_psr4_use_function_not_class_mapped_issue1186);
    RUN_TEST(ei_php_psr4_missing_class_file_unresolved_issue1186);
    RUN_TEST(ei_php_vendor_use_same_name_no_edge_issue1186);
    RUN_TEST(ei_php_vendor_use_cross_language_no_edge_issue1186);
    RUN_TEST(ei_php_undeclared_namespace_no_composer_no_edge_issue1186);
    RUN_TEST(ei_php_declared_namespace_per_class_file_issue1186);
    RUN_TEST(ei_php_vendor_use_empty_namespace_map_issue1186);
    RUN_TEST(ei_php_global_use_keeps_php_candidate_issue1186);
    RUN_TEST(ei_php_declared_functions_and_alias_issue1186);
    RUN_TEST(ei_php_null_namespace_map_keeps_php_candidate_issue1186);
    RUN_TEST(ei_php_require_path_keeps_generic_resolution_issue1186);
    RUN_TEST(ei_php_vendor_types_never_bind_by_name_issue1186);
    RUN_TEST(ei_php_vendor_function_import_keeps_same_named_class_sites);
    RUN_TEST(ei_php_binding_snapshot_requires_current_complete_evidence);
    RUN_TEST(ei_php_binding_snapshot_groups_kinds_and_invalidates_failed_rebuild);
    RUN_TEST(ei_php_psr4_missing_class_leaves_type_evidence_unknown);
    RUN_TEST(ei_pkgmap_duplicate_package_name_prefers_root_manifest_in_any_worker_order);
    RUN_TEST(ei_pkgmap_one_manifest_keeps_its_candidate_order);
    RUN_TEST(ei_python_example_project_import_binds_its_own_package);
    RUN_TEST(ei_pkgmap_duplicate_package_name_at_equal_depth_is_settled_by_path);
}
