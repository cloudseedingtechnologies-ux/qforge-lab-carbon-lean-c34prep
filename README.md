# qforge-lab-carbon-lean-c34prep

Fifteen Lean 4.36 dual-kernel proofs for Campaign 34 prep (qforge-lab).

## Honesty
- `QPU = false`, `clay_proof = 0`
- Finite machine-checked lemmas only. Not Millennium / Clay proofs.

## Contents
- `lean/Carbon_*.lean` — proofs #1–#15, each with an in-kernel `mutant_M*` (except where noted).
- Independently re-verified on node-b: `LEAN_OK_NANODA_OK`; axioms ⊆ `{propext, Classical.choice, Quot.sound}`.

## License
MIT.
