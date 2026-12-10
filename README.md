# qforge-lab-carbon-lean-c34prep

[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Machine-checked Lean 4.36 dual-kernel proofs (Carbon / Cobalt) that underwrite finite qforge-lab results: Fonollosa analytic bounds (through `N_min(11) >= 1155`), non-abelian 2BGA distance lemmas, Anneal Profile-v1 / Starlight involution facts, and the universal mod-8 multi-shift cap `c_8 <= 4` for `q <= 133`. Replay with `lean436-check.sh` + `nanoda` and the RO-safe Comparator v3.2.

Classical formal math only; no quantum hardware used.

## Key results

| Item | Value | Framing | Source |
|---|---|---|---|
| Lean files in `lean/` | **55 / 55** dual-kernel proofs | finite Lean checks | `lean/*.lean` |
| Proofs #39–#43 | `LEAN_OK_NANODA_OK`; axioms ⊆ `{propext, Classical.choice, Quot.sound}` | live lean436+nanoda | C35 closure audit / `qforge-lab-fonollosa-n11-analytic-1028` |
| `#42` | `∀ A, ValidFonSet 1027 11 A → False` ⇒ `N_min(11) >= 1028` | Lean theorem | `lean/Cobalt_N1027AnalyticKill_And_Mod13Midpoint.lean` |
| `#43` | `c_8 <= 4` for all `q <= 133` | Lean theorem | `lean/Cobalt_Mod8MultiShiftCap4_Q133.lean` |
| Proofs #44–#50 | `LEAN_OK_NANODA_OK`; axioms ⊆ `{propext, Classical.choice, Quot.sound}`; no `native_decide` | live lean436+nanoda (W34 audit) | `qforge-lab-fonollosa-n11-analytic-1038-lean50` |
| `#50` + `#38` + `#44`/`#46`/`#48`/`#49` | every `N <= 1037` ruled out for `n = 11` ⇒ `N_min(11) >= 1038` (assembled from separate Lean theorems) | Lean theorems | `lean/Cobalt_DoubleDisjointness_Nmin11Ge1038_And_OddOdd2BGAParity.lean` and others |
| `#51` | `ValidFonSet N 11 A → 1127 ≤ N` (`sitjar_n11_ge_1127`), `ValidFonSet N 12 A → 2235 ≤ N`, and the general `n ≥ 5` bound `2^(n-1) + max(2n-2, ⌈(2^(n-1)-1)/(n-1)⌉) ≤ N` (`sitjar_full_max_lower_bound`) | Lean theorem: **formalization of Sitjar's Theorem A** (Cor. 3.2 + Theorem C); the mathematics is Sitjar's | `lean/Cobalt_FullSitjarBound_Nmin11Ge1127.lean` |
| `#51` checks | `LEAN_OK_NANODA_OK`, 7,684 nanoda decls; axioms ⊆ `{propext, Classical.choice, Quot.sound}`; no `sorry`, `set_option` or `native_decide`; sharp mutant `n = 4, N = 12` (witness `{0,1,3,7}`: `12 < 14`, so `5 ≤ n` cannot be dropped) | independent audit (2026-12-09) | `receipts/GROKBUILD_T320_SITJAR51_AUDIT.json` |
| `#52` | Peel step model over GF(2): syndrome coherence, exact weight identity `Δwt = bndDelta − oldUnsatSub` when δ clears the ball, strict descent under the `< 0` gate, `≤ wt(r₀)` steps; mutant shows `≤ 0` gives no descent | Lean theorems about the model (not a proof of the CUDA code) | `lean/Cobalt_PeelOpen32LyapunovCoherence.lean` |
| `#53` | `ValidFonSet N n A → 2^(n-1) + ⌈(2^(n-1) − n)/(n − 3)⌉ ≤ N` for `n ≥ 6` (`cobalt_sharper_cyclic_lower_bound`); `N_min(10) ≥ 584`, **`N_min(11) ≥ 1151`**, `N_min(12) ≥ 2275` | Lean theorem; refines the double counting of Sitjar's Theorem C; beats Sitjar's Theorem A for `n ≥ 7` | `lean/Cobalt_SharperThanSitjar_Nmin11Ge1151.lean`, [qforge-lab-fonollosa-sharper-than-sitjar-lean53](https://github.com/cloudseedingtechnologies-ux/qforge-lab-fonollosa-sharper-than-sitjar-lean53) |
| `#52`/`#53` checks | `LEAN_OK_NANODA_OK` (6,012 / 7,927 decls); standard 3 axioms; planted 1=2, `1152`, `5 ≤ n`, and negated mutant all rejected; exhaustive search finds no counterexample (N_min(3..6) = 6, 12, 28, 60; none for n = 7, N ≤ 78) | independent audit (2026-12-09) | `receipts/GROKBUILD_T321_W35_AUDIT.json` |
| `#54` | For `1 ≤ R`, `R + 4 ≤ m`, `2(R − 1) ≤ m` (`m = n − 1`): `2^m − 1 ≤ (m − R − 1)(N − 2^m) + Σ_{j<R} (R − j)·m·C(m−1, j)` (`cobalt_parametric_R_layer_bound`); **`N_min(11) ≥ 1155`**, `N_min(12) ≥ 2288`, `N_min(13) ≥ 4534`, `N_min(15) ≥ 17873`, `N_min(20) ≥ 560136`, `N_min(24) ≥ 8866929` | Lean theorem; layered refinement of the Theorem C double count; equals #53 for `n ≤ 10`, better from `n = 11` | `lean/Cobalt_ParametricRLayerBound_Nmin11Ge1155.lean`, [qforge-lab-w36-rlayer-1155-and-z127-exact-d18](https://github.com/cloudseedingtechnologies-ux/qforge-lab-w36-rlayer-1155-and-z127-exact-d18) |
| `#55` | Circular max-gap orbit shift: `|S| ≤ K` in `Z_P` shifts to contain 0 with all phases `≤ P − ⌈P/K⌉` (108 for `K = 7`, 111 for `K = 8` on `Z_127`); sharpness mutant for 108 | Lean theorem; used by the C++ `d ≥ 18` certifier | `lean/Cobalt_Z127CircularMaxGapOrbitReduction.lean` |
| `#54`/`#55` checks | `LEAN_OK_NANODA_OK` (8,086 / 5,392 decls); standard 3 axioms; planted `1156`, 1=2, flipped mutant, and `≤ 107` all rejected; formula never exceeds the known `N_min(6..9)` | independent audit (2026-12-10) | `receipts/GROKBUILD_T323_W36_AUDIT.json` |
| AK2.2 estate receipt | Tier-1 **78 → 94**, total **139 → 155** | sealed campaign receipt | `receipts/ANTIGRAVITY_AK2_2_CERTIFIED.json` |
| Comparator v3.2 | RO-safe YAML writes; selftest **34/34**; `taint_bits = 0` on 55/55 | audit | `tools/lean_comparator_v3_1_anneal_gates.py`, `receipts/wave36_lean_comparator_v3_2_55of55.json` |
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

- `lean/` — 55 dual-kernel `.lean` files (+ bundled lean436/nanoda logs under `lean/lean_logs/`)
- `formalization_manifests/` — Comparator YAML sidecars
- `tools/` / `receipts/` — RO-safe Comparator v3.2 and sealed campaign receipts
- `qforge_anneal_profile_v1/` — Rust Anneal Profile-v1 crate note
- `LICENSE` — MIT, Copyright (c) 2026 Cloud Seeding Technologies

## Scope and limits

- Classical formal mathematics only; no quantum hardware used.
- `#42`–`#50` raise the machine-checked bound to `N_min(11) >= 1038` through a chain of separate theorems; `#51` supersedes that chain with a single theorem giving `N_min(11) >= 1127`, `#53` raises it to `N_min(11) >= 1151`, and `#54` to `N_min(11) >= 1155`. The exact value of `N_min(11)` is not settled (conjectured 2040).
- Hypotheses of `#51`: `[NeZero N]` (so `N >= 1`) and `5 <= n`. The bound is false at `n = 4` (`N_min(4) = 12 < 14`); the sharpness mutant is a Lean witness of that.
- Credit and literature context: the bound in `#51` is Théo Nicolas Sitjar's, "A lower bound and the cases n = 8, 9 of Fonollosa's minimum-modulus conjecture" (Zenodo preprint, 2026-11-14, [doi:10.5281/zenodo.24228247](https://doi.org/10.5281/zenodo.24228247); also indexed as [aiXiv:2611.01450](https://aixiv.online/abs/2611.01450)); the paper declares AI assistance and is, as far as we know, not peer-reviewed. Its Theorem A states the bound; its proof combines Corollary 3.2 (Proposition 3.1, the `2n-2` branch) with Theorem C (the ceiling branch). What this repo adds is the machine-checked dual-kernel Lean formalization, via the Inal subset-sum lemmas. Fonollosa ([arXiv:2607.08366](https://arxiv.org/abs/2607.08366)) conjectures `f(11) = 2040`, so a gap between 1127 and 2040 remains open.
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
