# qforge-lab-carbon-lean-c34prep

Seven Lean 4.36 dual-kernel proofs staged for Campaign 34 prep (qforge-lab).

## Honesty
- `QPU = false`
- `clay_proof = 0`
- These are finite, machine-checked lemmas (Mathlib + nanoda). They are **not** Millennium / Clay proofs.

## Contents
- `lean/Carbon_*.lean` — 7 files, each with a main theorem and an in-kernel `mutant_M*` negative theorem.
- Independently re-verified on node-b with `lean436-check.sh` → `LEAN_OK_NANODA_OK`; axioms ⊆ `{propext, Classical.choice, Quot.sound}`.

## License
MIT (see `LICENSE`).
