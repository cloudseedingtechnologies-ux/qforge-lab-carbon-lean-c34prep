# qforge-lab-carbon-lean-c34prep

[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Machine-checked Lean 4.36 dual-kernel proofs (Carbon / Cobalt) that underwrite finite qforge-lab results: Fonollosa analytic bounds, non-abelian 2BGA distance lemmas, and Anneal Profile-v1 / Starlight involution facts. The suite is meant to be replayable with `lean436-check.sh` + `nanoda`, not to stand in for open Millennium problems.

Classical formal math only; no quantum hardware used.

## Key results

| Item | Value | Framing | Source |
|---|---|---|---|
| Lean files in `lean/` | **38** dual-kernel proofs | finite Lean checks | `lean/*.lean` |
| AK2.2 estate receipt | Tier-1 **78 → 94**, total **139 → 155** | sealed campaign receipt | `receipts/ANTIGRAVITY_AK2_2_CERTIFIED.json` |
| Live mutants in AK2.2 | **4/4 rejected** | sealed campaign receipt | same |
| Comparator v3.2 self-tests | **34/34** PASS | audit receipt | `receipts/lean_comparator_v3_2_audit.json` |
| Analytic `N_min(11)` | **≥ 1027** via proofs #26–#30 chain | theorem statements in Lean (finite) | e.g. `lean/Cobalt_OddPrimePlusOneImpossibility.lean` |
| Explicit kills | `N=1029,1030,1035` impossible for `n=11` ValidFonSet | theorem statements | `#28/#38` Lean files |

Proof `#39` is **not** shipped here (missing verified nanoda log at catch-up audit time); see `TAINT_NOTE.txt`.

## How to verify

Requires the lab’s Lean 4.36 + nanoda wrapper (`lean436-check.sh`) on your PATH:

```bash
lean436-check.sh lean/Cobalt_OddPrimePlusOneImpossibility.lean
lean436-check.sh lean/Carbon_Mod2pAndMod12_TwoAdicCap.lean
python3 -c "import json; print(json.load(open('receipts/lean_comparator_v3_2_audit.json'))['selftest_checks'])"
```

Rust crate sources under `qforge_anneal_profile_v1/` can be built with `cargo test` where Cargo is available (`CARGO_NOTE.txt`).

## Layout

- `lean/` — proofs `#1`–`#38`
- `formalization_manifests/` — yaml manifests
- `receipts/` — comparator + AK2.2 receipts
- `qforge_anneal_profile_v1/` — Anneal Profile-v1 Rust crate sources

## Scope and limits

- These are finite machine-checked lemmas. They are not claims of progress on Clay/Millennium problems.
- Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Related repos

Other public `qforge-lab-*` packages in this org:

- [qforge-lab-ai22-lean-affine-fonollosa](https://github.com/cloudseedingtechnologies-ux/qforge-lab-ai22-lean-affine-fonollosa) — Lean formalizations of an affine short discrete-log collision lemma and a Fonollosa upper-bound statement
- [qforge-lab-bb-circuits](https://github.com/cloudseedingtechnologies-ux/qforge-lab-bb-circuits) — Circuit-level checks for bivariate-bicycle qLDPC codes (schedules, Stim, DRAT)
- [qforge-lab-bb-codes](https://github.com/cloudseedingtechnologies-ux/qforge-lab-bb-codes) — Independent distance lower/upper checks for BB-144 and BB-192
- [qforge-lab-bb-w7-asymmetric-c34prep](https://github.com/cloudseedingtechnologies-ux/qforge-lab-bb-w7-asymmetric-c34prep) — Asymmetric weight-7 bivariate-bicycle constructions and prep artifacts
- [qforge-lab-bh4-catalog](https://github.com/cloudseedingtechnologies-ux/qforge-lab-bh4-catalog) — Catalog of BH4-related finite constructions and checkers
- [qforge-lab-fonollosa-n10-641-755](https://github.com/cloudseedingtechnologies-ux/qforge-lab-fonollosa-n10-641-755) — Fonollosa N_min(10) band receipts for moduli 641–755
- [qforge-lab-fonollosa-n10-closure-1016](https://github.com/cloudseedingtechnologies-ux/qforge-lab-fonollosa-n10-closure-1016) — Conditional exact settlement N_min(10)=1016 with 569–1015 chain
- [qforge-lab-lean-fonollosa-bb](https://github.com/cloudseedingtechnologies-ux/qforge-lab-lean-fonollosa-bb) — Lean + ledger tooling around Fonollosa / BB finite results
- [qforge-lab-lean-qpe](https://github.com/cloudseedingtechnologies-ux/qforge-lab-lean-qpe) — Lean formalizations of QPE coset law and Shor end-to-end lemmas
- [qforge-lab-nonabelian-2bga-w8-sl2f8-z127](https://github.com/cloudseedingtechnologies-ux/qforge-lab-nonabelian-2bga-w8-sl2f8-z127) — Non-abelian 2BGA / SL(2,F8) distance frontier (exact and upper bounds)
- [qforge-lab-nonabelian-frobenius-bb-w7](https://github.com/cloudseedingtechnologies-ux/qforge-lab-nonabelian-frobenius-bb-w7) — Non-abelian Frobenius BB codes with exact zero-DRAT distances
- [qforge-lab-shor-credit-study](https://github.com/cloudseedingtechnologies-ux/qforge-lab-shor-credit-study) — Finite classical Shor post-processing credit study with null baselines
- [qforge-lab-starlight-30q-frobenius-v164](https://github.com/cloudseedingtechnologies-ux/qforge-lab-starlight-30q-frobenius-v164) — ≤30-qubit classical Frobenius statevector kernels + V164 exact-integer LLL
- [qforge-lab-starlight-lightning](https://github.com/cloudseedingtechnologies-ux/qforge-lab-starlight-lightning) — Starlight/Lightning quantum-language and simulation stack artifacts
- [qforge-lab-symons192-exact-d16-closure](https://github.com/cloudseedingtechnologies-ux/qforge-lab-symons192-exact-d16-closure) — EXACT distance d=16 closure for Symons-192 [[192,20]]
- [qforge-lab-symons192-w15-cover-c33](https://github.com/cloudseedingtechnologies-ux/qforge-lab-symons192-w15-cover-c33) — DRAT-certified d≥15 cover ledger for Symons-192 (pre-exact-d16)
- [qforge-lab-zerospill-sm86-gpu-engines](https://github.com/cloudseedingtechnologies-ux/qforge-lab-zerospill-sm86-gpu-engines) — Zero-spill sm_86 GPU engines: live Fonollosa beachhead + pre-silicon stacks

## License

MIT — see [`LICENSE`](LICENSE).
