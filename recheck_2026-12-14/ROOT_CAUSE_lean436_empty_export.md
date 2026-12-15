# lean436-check.sh empty-export bug: root cause and fix (2026-12-14)

## Root cause

The two lab machines ran different versions of the `lean436-check.sh` wrapper.

| item | node-a | node-b |
|---|---|---|
| wrapper in use | sha256 `7c6a119b...` (2026-11-26) | sha256 `32be7618...` (2026-12-02) |
| declaration extractor | unqualified: `awk '/^(theorem\|lemma\|def\|axiom\|example)/{print $2}'` | namespace-aware, prints fully qualified names |
| vacuous-export guard | none | yes (`LEAN_VACUOUS_EXPORT`, rc 5) |
| leanexport sha256 | `8298d441...` | `8298d441...` (identical) |
| nanoda_bin sha256 | `8241c5e6...` | `8241c5e6...` (identical) |

node-b keeps a backup of the old wrapper, `lean436-check.sh.bak-2026-12-02`, whose sha256 `7c6a119b...` is identical to the wrapper node-a still runs. So node-b got the 2026-12-02 fix and node-a did not. The exporter binaries are the same on both machines.

Failure path on the Nov 26 wrapper: for a file whose declarations sit inside `namespace X`, the extractor asks leanexport for the unqualified names. leanexport panics (`Constant <name> not found in environment`) but exits 0 and leaves a 173-byte header-only export. nanoda accepts an export with no declarations, and `-s` sees a non-empty file, so the wrapper printed `LEAN_OK_NANODA_OK`. The second-kernel pass was vacuous.

This is why node-b's sealed logs show full exports (fully qualified `export_decls`, multi-MB `export_bytes`, `nanoda_checked_decls` in the thousands) while first-pass node-a runs of the same namespace-heavy files show 173-byte exports.

Partial case: if a namespaced file also has a top-level declaration, the old wrapper exports that declaration and its dependencies, and the audited theorems may still be present even though the namespace-internal names panic. Example: vault `Carbon_N1034Mod22AllFiberKill` gave a 37,753,524-byte export under the old wrapper, with both audited theorems present. So a namespace alone does not guarantee an empty export; the export is empty when no requested unqualified name resolves.

## Fix: `lean436-check-v2.sh`

The original wrappers are unchanged. v2 sits next to them as `lean436-check-v2.sh` plus `lean436_export_cone_check_v2.py`.

- Built on the node-b 2026-12-02 wrapper, so declaration names are fully qualified.
- The requested set is the source extractor's names plus the names Lean itself prints for `#print axioms`.
- The cone checker rebuilds declaration names from the lean4export NDJSON (names are stored as components) and requires every requested fully qualified name to be a declaration entry. An empty requested set fails.
- Fails closed with rc 6 `LEAN_V2_EXPORT_INCOMPLETE` if the cone check fails, if leanexport stderr contains PANIC/error/not found, or if the export is at most 1000 bytes.
- Prints `V2_EXPORT <file> export_bytes=... requested=... cone={export_decl_entries, requested, requested_present, missing} export_stderr_panic=...`.

## Self-test (`selftest_lean436_v2.sh`), run on node-a and node-b

| case | node-a | node-b |
|---|---|---|
| honest non-namespace file (Wave61) | PASS, export 30,524,011 B | PASS, export 30,524,011 B |
| honest namespace-heavy file (Wave79) | PASS, export 11,320,015 B, 3068 decl entries, 5/5 present | PASS, same |
| planted-error file | FAIL rc 1 `LEAN_FAIL` | FAIL rc 1 `LEAN_FAIL` |
| namespace file under that machine's original wrapper | rc 0 `LEAN_OK_NANODA_OK`, export 173 B | rc 0, export 11,320,015 B (already fixed); Nov 26 backup reproduces 173 B |
| cone checker on header-only export / missing declaration | rejected | rejected |
