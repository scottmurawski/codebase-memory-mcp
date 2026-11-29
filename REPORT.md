# TypeScript call-graph accuracy: upstream vs this branch

This branch is upstream `main` at `559abf7a` plus a series of fixes to how TypeScript and JavaScript
calls are resolved, and a fix that stops idle processes on Windows from reopening the lock path four
times a second; kept green against upstream's own CI lint (`lint-ci`: no test skips, no banned NOLINT, the memory-core ratchet,
clang-format 20, cppcheck 2.20.0).

## How it was measured

Each build indexed three real TypeScript code bases, frozen at fixed commits so every build is scored on
identical code. The TypeScript compiler is the referee: for every call site it knows what the call
reaches, and the graph's CALLS edges are scored against that.

| code base | what it is |
|---|---|
| **A** | a NestJS + Prisma API server |
| **B** | a Next.js web app (React components) |
| **C** | a Next.js SaaS app (React components, large test suite) |

- **Calls found:** of the call sites the compiler resolves to a function in the repo, how many the graph
  links to that function.
- **Typed field:** calls through a field whose type is declared (`this.repo.save()`), counted on their own.
- **Component uses:** JSX tags that render a component of the repo: plain, wrapped (`memo`,
  `forwardRef`) and aliases (`const Dialog = Primitive.Root`).
- **Wrong links:** an edge to the wrong function (*invented*: a same-named function the call never
  reaches) or an edge with no call the compiler can see (*unexplained*). The percentage beside them is
  the share of the graph's links that are correct.

## Results

Baseline: **upstream** `e0c7a1da` built as-is. Compared: **this branch**, index 99 (on upstream
`559abf7a`, Windows build md5 `fad0638e28bcc7aa317f8787bd6cbde3`; its numbers are identical to the
same work on `e0c7a1da` and on `b62a2ffa`, so upstream's newer commits change no row of this
branch). On code base B, upstream's
graph query exceeded its execution time limit, so B's upstream numbers come from the same upstream code
with that limit raised.

| A (API server) | version | result | change |
|---|---|---|---|
| Production calls found | upstream | 6,878 of 7,043 (97.7%) | |
| | this branch | 7,043 of 7,043 (100.0%) | **+165 calls, +2.3 pts, better** |
| Calls through a typed field | upstream | 721 of 756 (95.4%) | |
| | this branch | 756 of 756 (100.0%) | **+35, +4.6 pts, better** |
| Wrong production links | upstream | 196 (146 invented + 50 unexplained); 96.7% of links correct | |
| | this branch | 0 (0 + 0); 100.0% correct | **−196, +3.3 pts, better** |
| Test calls found | upstream | 11,991 of 16,265 (73.7%) | |
| | this branch | 16,265 of 16,265 (100.0%) | **+4,274, +26.3 pts, better** |
| Wrong test links | upstream | 779 (762 + 17); 81.8% correct | |
| | this branch | 6 (6 + 0); 99.9% correct | **−773, +18.0 pts, better** |

| B (web app) | version | result | change |
|---|---|---|---|
| Production calls found | upstream (time limit raised) | 2,563 of 2,564 (99.96%) | |
| | this branch | 2,564 of 2,564 (100.0%) | **+1, +0.04 pts, better** |
| Calls through a typed field | upstream | 8 of 43 (18.6%) | |
| | this branch | 41 of 43 (95.3%) | **+33, +76.7 pts, better** |
| Component uses (plain · wrapped · alias) | upstream | 2,865 · 2 · 0 of 3,066 · 2,052 · 157 (2,867 of 5,275, 54.4%) | |
| | this branch | 3,066 · 2,052 · 157 (all, 100.0%) | **+201 · +2,050 · +157, +45.6 pts, better** |
| Wrong production links | upstream | 921 (66 + 855); 82.0% correct | |
| | this branch | 0 (0 + 0); 100.0% correct | **−921, +18.0 pts, better** |
| Test calls found | upstream | 4,753 of 6,371 (74.6%) | |
| | this branch | 6,369 of 6,371 (99.97%) | **+1,616, +25.4 pts, better** |
| Wrong test links | upstream | 382 (318 + 64); 73.2% correct | |
| | this branch | 0 (0 + 0); 100.0% correct | **−382, +26.8 pts, better** |

| C (SaaS app) | version | result | change |
|---|---|---|---|
| Production calls found | upstream | 17,103 of 17,986 (95.1%) | |
| | this branch | 17,986 of 17,986 (100.0%) | **+883, +4.9 pts, better** |
| Calls through a typed field | upstream | 183 of 402 (45.5%) | |
| | this branch | 402 of 402 (100.0%) | **+219, +54.5 pts, better** |
| Component uses (plain · wrapped · alias) | upstream | 1,809 · 0 · 0 of 2,660 · 3,737 · 450 (1,809 of 6,847, 26.4%) | |
| | this branch | 2,660 · 3,737 · 450 (all, 100.0%) | **+851 · +3,737 · +450, +73.6 pts, better** |
| Wrong production links | upstream | 1,447 (279 + 1,168); 91.9% correct | |
| | this branch | 0 (0 + 0); 100.0% correct | **−1,447, +8.1 pts, better** |
| Test calls found | upstream | 36,687 of 41,475 (88.5%) | |
| | this branch | 41,467 of 41,475 (99.98%) | **+4,780, +11.5 pts, better** |
| Wrong test links | upstream | 2,162 (845 + 1,317); 80.7% correct | |
| | this branch | 7 (4 + 3); 99.9% correct | **−2,155, +19.3 pts, better** |

## What is left

- **B:** 2 calls through a typed field and 2 test calls are not found; both were looked at and left as
  decided (a shape the checker and the graph read differently).
- **Wrong test links:** 6 in A and 7 in C remain in test code; production code has none.
- **Known open shapes** (not seen in the three code bases): a key patched through an alias of a held
  literal (`const a = cfg; a.hs.go = x`), a call on a literal whose key is shadowed by a top-level
  function of the same name, and a cross-file write to an imported object's method.

## Tests

On the merged tree, upstream's full gate (`scripts/test.sh`: a clean ASan build, 201 suites) in
its Linux test image: 11,062 pass and 14 fail. Eleven fail the same way on upstream `main` in this
environment: `cli` (its install tests need a folder that is not world-writable, and the Windows
bind mount is 0777) and `mem` (it reads the host's RAM). The other three are this branch's own
lsp_resolution_probe probes that record known, documented gaps (S18h, S20h, S24e). Every behaviour change in the series
came with a fixture that fails when the change is switched off.
