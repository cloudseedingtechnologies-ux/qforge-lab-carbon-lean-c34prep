# qforge-lab-carbon-lean-c34prep

Carbon Lean 4.36 proofs for qforge-lab Campaign 34 prep/closure (`#1`–`#19`).

## Guardrails

- `QPU = false`
- `clay_proof = 0`
- Standard Lean axioms only: `propext`, `Classical.choice`, `Quot.sound`
- No RSA/AES compromise claims

## Proofs `#16`–`#19` (this fast-forward)

| # | File | Notes |
|---|------|-------|
| 16 | `lean/Carbon_FonollosaV3ReflectionAndLookahead.lean` | On-disk Proof #16 (Neon brief alias `Exact2BGADecoupledOrbit` was not present as a filename) |
| 17 | `lean/Carbon_DisjointInfoSetBrouwerZimmermann.lean` | |
| 18 | `lean/Carbon_OrderedMITMSplitBijection.lean` | |
| 19 | `lean/Carbon_DeadCosetCapClosure.lean` | sha256 starts `60c28c02…` + formalization yaml |

Independent check: `lean436-check.sh` + `nanoda_bin` → `LEAN_OK_NANODA_OK`, 0 sorry, 0 warnings, planted `1=2` rejected. `lean_comparator_v3` self-tests PASS (see `receipts/lean_comparator_v3_audit.json`).

Aliases: authored/audited in the qforge-lab lane (`node-a` / `node-b`).
