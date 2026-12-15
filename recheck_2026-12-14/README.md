# Re-check 2026-12-14 (fixed lean436 checker)

This directory adds a re-check receipt and the fixed checker. No sealed proof file, log, manifest or earlier receipt in this repository was changed.

- `RECHECK_2026-12-14_vault80.json`: per-proof results of the re-check with `lean436-check-v2.sh`.
- `ROOT_CAUSE_lean436_empty_export.md`: why first-pass node-a wrapper runs produced empty 173-byte exports while node-b sealed logs show full exports.
- `tools/lean436-check-v2.sh` (sha256 `6fefbddb735a315cbc39bf4238f252b1f566f05c4b4bfd48c78d9ed9cc9ff85f`) and `tools/lean436_export_cone_check_v2.py`: the fixed checker. This published copy differs from the lab copy (sha256 `9f3996f3...`) only in that default paths use `$HOME` instead of a machine-specific home directory.
- `tools/selftest_lean436_v2.sh` and `tools/selftest_fixtures/`: self-test. Run from `tools/`: `ST=$PWD/selftest_fixtures bash selftest_lean436_v2.sh`. Expected: `SELFTEST_PASS`.

## Result

80/80 vault proofs pass the fixed checker on node-a with non-trivial exports (smallest 7,468,185 bytes). All 80 sealed node-b second-kernel logs are non-empty, their export sizes equal the re-check export sizes, and nanoda declaration counts equal the comparator receipt. Earlier empty passes in the sealed vault record: 0.

Labels: export sizes and declaration counts are EXACT measurements of the re-check runs. QPU = false.
