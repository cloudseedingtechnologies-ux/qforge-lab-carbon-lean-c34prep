# qforge-lab-carbon-lean-c34prep

Carbon/Cobalt Lean 4.36 dual-kernel proofs for qforge-lab (`#1`–`#38`).

## Guardrails
- `QPU = false`
- `clay_proof = 0`
- Standard Lean axioms only: `propext`, `Classical.choice`, `Quot.sound`
- No RSA/AES compromise claims; no quantum-supremacy claims
- Aliases: `node-a` / `node-b` / `qforge-lab`

## This fast-forward (`19 -> 38`)
Adds proofs `#20`–`#38`, including analytic `N_min(11) >= 1027` and zero-GPU analytic kills of `N = 1029, 1030, 1035` (see `README_PATCH.md`).
Comparator v3.2: `34/34` Anneal SpecPreflight self-tests; `38` verified nanoda logs for the pushed suite.
**Excluded:** Proof `#39` `Carbon_PairwiseCoprimeAndZeta6Antipodal_N1027_N1032.lean` (`taint_bits=1`, missing verified nanoda log).

Also bundles `qforge_anneal_profile_v1` Rust crate sources and AK2.2 receipt (`Tier-1 78→94`, total `139→155`, `4/4` mutants rejected).
