# qforge-lab-carbon-lean-c34prep

[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Machine-checked Lean 4.36 dual-kernel proofs (Carbon / Cobalt) that underwrite finite qforge-lab results: Fonollosa analytic bounds (through `N_min(11) >= 1038`), non-abelian 2BGA distance lemmas, Anneal Profile-v1 / Starlight involution facts, and the universal mod-8 multi-shift cap `c_8 <= 4` for `q <= 133`. Replay with `lean436-check.sh` + `nanoda` and the RO-safe Comparator v3.2.

Classical formal math only; no quantum hardware used.

## Key results

| Item | Value | Framing | Source |
|---|---|---|---|
| Lean files in `lean/` | **50 / 50** dual-kernel proofs | finite Lean checks | `lean/*.lean` |
| Proofs #39–#43 | `LEAN_OK_NANODA_OK`; axioms ⊆ `{propext, Classical.choice, Quot.sound}` | live lean436+nanoda | C35 closure audit / `qforge-lab-fonollosa-n11-analytic-1028` |
| `#42` | `∀ A, ValidFonSet 1027 11 A → False` ⇒ `N_min(11) >= 1028` | Lean theorem | `lean/Cobalt_N1027AnalyticKill_And_Mod13Midpoint.lean` |
| `#43` | `c_8 <= 4` for all `q <= 133` | Lean theorem | `lean/Cobalt_Mod8MultiShiftCap4_Q133.lean` |
| Proofs #44–#50 | `LEAN_OK_NANODA_OK`; axioms ⊆ `{propext, Classical.choice, Quot.sound}`; no `native_decide` | live lean436+nanoda (W34 audit) | `qforge-lab-fonollosa-n11-analytic-1038-lean50` |
| `#50` + `#38` + `#44`/`#46`/`#48`/`#49` | every `N <= 1037` ruled out for `n = 11` ⇒ `N_min(11) >= 1038` (assembled from separate Lean theorems) | Lean theorems | `lean/Cobalt_DoubleDisjointness_Nmin11Ge1038_And_OddOdd2BGAParity.lean` and others |
| AK2.2 estate receipt | Tier-1 **78 → 94**, total **139 → 155** | sealed campaign receipt | `receipts/ANTIGRAVITY_AK2_2_CERTIFIED.json` |
| Comparator v3.2 | RO-safe YAML writes; selftest **34/34**; `taint_bits = 0` on 50/50 | audit | `tools/lean_comparator_v3_1_anneal_gates.py` |
| `#41` MED-1 | disclosed 4-lane Lean pack vs CUDA 8-lane `|=` | transparency | `#41` statement / Fonollosa-n11 README |

## How to verify

Requires the lab Lean 4.36 + nanoda wrapper (`lean436-check.sh`) on PATH:

```bash
export CUDA_VISIBLE_DEVICES=""
for f in lean/*.lean; do lean436-check.sh "$f"; done

python3 -B -c "
from pathlib import Path
import sys
sys.path.insert(0, 'tools')
import lean_comparator_v3_1_anneal_gates as cmp
print(cmp.audit_directory(Path('lean'), Path('/path/to/out/audit.json')))
"
```

## Layout

- `lean/` — 50 dual-kernel `.lean` files (+ bundled lean436/nanoda logs under `lean/lean_logs/`)
- `formalization_manifests/` — Comparator YAML sidecars
- `tools/` / `receipts/` — RO-safe Comparator v3.2 and sealed campaign receipts
- `qforge_anneal_profile_v1/` — Rust Anneal Profile-v1 crate note
- `LICENSE` — MIT, Copyright (c) 2026 Cloud Seeding Technologies

## Scope and limits

- Classical formal mathematics only; no quantum hardware used.
- `#42`–`#50` raise the machine-checked bound to `N_min(11) >= 1038`; `N = 1038` and `N = 1039` are not covered by this Lean chain.
- Literature context: Sitjar's paper ([doi:10.5281/zenodo.24228247](https://doi.org/10.5281/zenodo.24228247), 2026-11-14; not formalized, not peer-reviewed as far as we know) proves the stronger `N_min(11) >= 1127`, and Fonollosa ([arXiv:2607.08366](https://arxiv.org/abs/2607.08366)) conjectures `f(11) = 2040`. What this suite adds is the machine-checked dual-kernel version of the weaker bound.
- Wave 33 CPU DP kills beyond 1027 live in `qforge-lab-fonollosa-n11-analytic-1028` and stay labeled CPU-exact-DP, not Lean theorems here.
- `#41` MED-1 (4-lane vs 8-lane pack) is disclosed.

## Related repos

- [qforge-lab-fonollosa-n11-analytic-1038-lean50](https://github.com/cloudseedingtechnologies-ux/qforge-lab-fonollosa-n11-analytic-1038-lean50) — focused `#44..#50` + all-fiber sieve
- [qforge-lab-fonollosa-n11-analytic-1028](https://github.com/cloudseedingtechnologies-ux/qforge-lab-fonollosa-n11-analytic-1028) — focused `#39..#43` + multi-shift DP pack
- [qforge-lab-c35-grand-closure-coset-lse-700k](https://github.com/cloudseedingtechnologies-ux/qforge-lab-c35-grand-closure-coset-lse-700k) — C35 700k Coset-LSE closure
- [qforge-lab-fonollosa-n10-closure-1016](https://github.com/cloudseedingtechnologies-ux/qforge-lab-fonollosa-n10-closure-1016)
- [qforge-lab-lean-fonollosa-bb](https://github.com/cloudseedingtechnologies-ux/qforge-lab-lean-fonollosa-bb)
- [qforge-lab-nonabelian-2bga-w8-sl2f8-z127](https://github.com/cloudseedingtechnologies-ux/qforge-lab-nonabelian-2bga-w8-sl2f8-z127)

## License

MIT License. See [LICENSE](LICENSE). Copyright (c) 2026 Cloud Seeding Technologies.
