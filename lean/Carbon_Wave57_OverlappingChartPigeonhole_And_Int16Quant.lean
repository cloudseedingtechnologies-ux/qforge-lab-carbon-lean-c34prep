import Mathlib

/-!
# Carbon_Wave57_OverlappingChartPigeonhole_And_Int16Quant — Tier-1 Dual-Kernel Proof #77
Machine-certifies the two combinatorial / numerical soundness facts behind the Wave 54
high-`k` `SL(2, F_8)` overlapping-chart unanchored exact-distance host and its `INT16`
`L2` belief-propagation message format:
1. **Overlapping-Chart Pigeonhole Completeness (Family `120`):**
   For `D > 0` charts `F : Fin D → Finset (Fin M)` such that every column of a support `supp`
   lies in at most `m_max` charts, double counting gives
   `∑_q |supp ∩ F q| ≤ m_max * |supp|`, hence some chart `q` satisfies
   `D * |supp ∩ F q| ≤ m_max * |supp|`, and therefore
   `|supp ∩ F q| ≤ (m_max * max_wt) / D` whenever `|supp| ≤ max_wt`.
   With `D = 9, m_max = 2, max_wt = 17` this is the search radius `t_max = 3`;
   with `D = 10, m_max = 2, max_wt = 19` it is again `t_max = 3`.
2. **Q8.7 `INT16` Clamped Quantization Soundness:**
   Symmetric integer clamping `clampQ Q x = max (-Q) (min Q x)` is monotone, odd,
   sign-preserving on `[1, ∞)` and `(-∞, -1]` (for `Q ≥ 1`), every real `x` has a Q8.7
   grid point `k / 128` within `1 / 256`, and for in-range `|128 x| ≤ Q` the clamped
   rounded message is exactly the rounded message.
3. **Mandatory Sharpness Mutant (`M77`):**
   `D = 4` disjoint charts of size `4` on `16` columns at search radius `t = 3`
   (`4 * 3 = 12 < 16`) miss the full weight-16 support (every chart is hit `4 > 3` times),
   whereas the overlapping parameters satisfy `(2 * 17) / 9 = 3` and `(2 * 19) / 10 = 3`
   but `(2 * 19) / 9 = 4 ≠ 3`.
-/

section OverlappingChart57

/-- Double counting: the total chart load of a support is at most `m_max * |supp|`. -/
theorem overlapping_chart_load_sum_le {D M m_max : ℕ} (F : Fin D → Finset (Fin M))
    (supp : Finset (Fin M))
    (hMult : ∀ c ∈ supp, (Finset.univ.filter (fun q : Fin D => c ∈ F q)).card ≤ m_max) :
    ∑ q : Fin D, (supp ∩ F q).card ≤ m_max * supp.card := by
  have hRow : ∀ q : Fin D, (supp ∩ F q).card = ∑ c ∈ supp, if c ∈ F q then 1 else 0 := by
    intro q
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
  have hCol : ∀ c : Fin M,
      (∑ q : Fin D, if c ∈ F q then 1 else 0) =
        (Finset.univ.filter (fun q : Fin D => c ∈ F q)).card := by
    intro c
    rw [Finset.card_filter]
  calc ∑ q : Fin D, (supp ∩ F q).card
      = ∑ q : Fin D, ∑ c ∈ supp, (if c ∈ F q then 1 else 0) := by
        exact Finset.sum_congr rfl (fun q _ => hRow q)
    _ = ∑ c ∈ supp, ∑ q : Fin D, (if c ∈ F q then 1 else 0) := Finset.sum_comm
    _ = ∑ c ∈ supp, (Finset.univ.filter (fun q : Fin D => c ∈ F q)).card := by
        exact Finset.sum_congr rfl (fun c _ => hCol c)
    _ ≤ ∑ _c ∈ supp, m_max := Finset.sum_le_sum hMult
    _ = m_max * supp.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Theorem 1 (Overlapping-Chart Pigeonhole Completeness):**
    if every support column lies in at most `m_max` of the `D > 0` charts, some chart `q`
    satisfies `D * |supp ∩ F q| ≤ m_max * |supp|`; consequently, for `|supp| ≤ max_wt`,
    `|supp ∩ F q| ≤ (m_max * max_wt) / D`. -/
theorem overlapping_chart_pigeonhole_completeness {D M m_max : ℕ} (hD : 0 < D)
    (F : Fin D → Finset (Fin M)) (supp : Finset (Fin M))
    (hMult : ∀ c ∈ supp, (Finset.univ.filter (fun q : Fin D => c ∈ F q)).card ≤ m_max) :
    ∃ q : Fin D, D * (supp ∩ F q).card ≤ m_max * supp.card := by
  have hNe : (Finset.univ : Finset (Fin D)).Nonempty := ⟨⟨0, hD⟩, Finset.mem_univ _⟩
  obtain ⟨q0, _, hMin⟩ :=
    Finset.exists_min_image Finset.univ (fun q : Fin D => (supp ∩ F q).card) hNe
  refine ⟨q0, ?_⟩
  have hLower : ∑ _q : Fin D, (supp ∩ F q0).card ≤ ∑ q : Fin D, (supp ∩ F q).card :=
    Finset.sum_le_sum (fun q hq => hMin q hq)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hLower
  exact le_trans hLower (overlapping_chart_load_sum_le F supp hMult)

/-- **Corollary (exact pigeonhole search radius):** for `|supp| ≤ max_wt`, some chart is hit
    at most `(m_max * max_wt) / D` times. -/
theorem overlapping_chart_pigeonhole_radius {D M m_max max_wt : ℕ} (hD : 0 < D)
    (F : Fin D → Finset (Fin M)) (supp : Finset (Fin M))
    (hMult : ∀ c ∈ supp, (Finset.univ.filter (fun q : Fin D => c ∈ F q)).card ≤ m_max)
    (hWt : supp.card ≤ max_wt) :
    ∃ q : Fin D, (supp ∩ F q).card ≤ (m_max * max_wt) / D := by
  obtain ⟨q, hq⟩ := overlapping_chart_pigeonhole_completeness hD F supp hMult
  refine ⟨q, ?_⟩
  rw [Nat.le_div_iff_mul_le hD]
  calc (supp ∩ F q).card * D = D * (supp ∩ F q).card := mul_comm _ _
    _ ≤ m_max * supp.card := hq
    _ ≤ m_max * max_wt := Nat.mul_le_mul_left m_max hWt

end OverlappingChart57

section Int16Quant57

/-- Symmetric integer clamp `clamp(-Q, Q, x) = max (-Q) (min Q x)`. -/
def clampQ57 (Q x : ℤ) : ℤ := max (-Q) (min Q x)

/-- **Theorem 2 (Q8.7 `INT16` Clamped Quantization Soundness):**
    1. `clampQ57 Q` is monotone.
    2. For `0 ≤ Q`, `clampQ57 Q (-x) = -clampQ57 Q x` (odd symmetry).
    3. For `1 ≤ Q`, clamping preserves sign on `[1, ∞)` and `(-∞, -1]`.
    4. Every real `x` has a Q8.7 grid point `k / 128` with `|k / 128 - x| ≤ 1 / 256`.
    5. For `|128 x| ≤ Q` (in-range message), `clampQ57 Q (round (128 x)) = round (128 x)`,
       so the clamped `INT16` message inherits the `1 / 256` rounding bound. -/
theorem q8_7_int16_clamped_quant_soundness :
    (∀ Q : ℤ, Monotone (clampQ57 Q)) ∧
    (∀ Q x : ℤ, 0 ≤ Q → clampQ57 Q (-x) = -clampQ57 Q x) ∧
    (∀ Q x : ℤ, 1 ≤ Q → 1 ≤ x → 1 ≤ clampQ57 Q x) ∧
    (∀ Q x : ℤ, 1 ≤ Q → x ≤ -1 → clampQ57 Q x ≤ -1) ∧
    (∀ x : ℝ, ∃ k : ℤ, |(k : ℝ) / 128 - x| ≤ 1 / 256) ∧
    (∀ (Q : ℤ) (x : ℝ), |128 * x| ≤ (Q : ℝ) →
      clampQ57 Q (round (128 * x)) = round (128 * x) ∧
      |((clampQ57 Q (round (128 * x)) : ℤ) : ℝ) / 128 - x| ≤ 1 / 256) := by
  have hRound : ∀ x : ℝ, |((round (128 * x) : ℤ) : ℝ) / 128 - x| ≤ 1 / 256 := by
    intro x
    have h := abs_sub_round (128 * x)
    have hEq : ((round (128 * x) : ℤ) : ℝ) / 128 - x =
        -((128 * x - (round (128 * x) : ℝ)) / 128) := by ring
    rw [hEq, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 128)]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q a b hab
    unfold clampQ57
    omega
  · intro Q x hQ
    unfold clampQ57
    omega
  · intro Q x hQ hx
    unfold clampQ57
    omega
  · intro Q x hQ hx
    unfold clampQ57
    omega
  · intro x
    exact ⟨round (128 * x), hRound x⟩
  · intro Q x hx
    have h := abs_sub_round (128 * x)
    have hAbs := abs_le.mp hx
    have hDiff := abs_le.mp h
    have hUpR : ((round (128 * x) : ℤ) : ℝ) < (Q : ℝ) + 1 := by linarith [hAbs.2, hDiff.1]
    have hLoR : (-(Q : ℝ)) - 1 < ((round (128 * x) : ℤ) : ℝ) := by linarith [hAbs.1, hDiff.2]
    have hUp : round (128 * x) < Q + 1 := by exact_mod_cast hUpR
    have hLo : -Q - 1 < round (128 * x) := by exact_mod_cast hLoR
    have hClamp : clampQ57 Q (round (128 * x)) = round (128 * x) := by
      unfold clampQ57
      omega
    refine ⟨hClamp, ?_⟩
    rw [hClamp]
    exact hRound x

end Int16Quant57

section Mutant57

/-- Disjoint chart `q` of the sealed `c47` packing: columns `4q .. 4q + 3` of `Fin 16`. -/
def disjointChart57 (q : Fin 4) : Finset (Fin 16) :=
  Finset.univ.filter (fun c : Fin 16 => c.val / 4 = q.val)

/-- **Mandatory Sharpness Mutant (`M77`):**
    `D = 4` disjoint charts at radius `t = 3` satisfy `4 * 3 = 12 < 16`, and the full
    weight-16 support hits every chart `4 > 3` times (so a `t = 3` disjoint-chart search
    misses it), whereas the overlapping parameters give `(2 * 17) / 9 = 3`,
    `(2 * 19) / 10 = 3`, but `(2 * 19) / 9 = 4 ≠ 3`. -/
theorem mutant_M77_disjoint_charts_miss_and_overlap_radius :
    4 * 3 < 16 ∧
    (Finset.univ : Finset (Fin 16)).card = 16 ∧
    (∀ q : Fin 4, ((Finset.univ : Finset (Fin 16)) ∩ disjointChart57 q).card = 4) ∧
    (∀ q : Fin 4, ¬ (((Finset.univ : Finset (Fin 16)) ∩ disjointChart57 q).card ≤ 3)) ∧
    (2 * 17) / 9 = 3 ∧ (2 * 19) / 10 = 3 ∧ (2 * 19) / 9 = 4 ∧ (2 * 19) / 9 ≠ 3 ∧
    9 * 108 ≤ 2 * 504 ∧ 10 * 100 ≤ 2 * 504 ∧ 504 / 108 = 4 ∧ 17 / 4 = 4 := by
  have hCard : ∀ q : Fin 4,
      ((Finset.univ : Finset (Fin 16)) ∩ disjointChart57 q).card = 4 := by
    unfold disjointChart57
    decide
  refine ⟨by norm_num, by simp, hCard, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩
  intro q
  rw [hCard q]
  norm_num

end Mutant57

#print axioms overlapping_chart_load_sum_le
#print axioms overlapping_chart_pigeonhole_completeness
#print axioms overlapping_chart_pigeonhole_radius
#print axioms q8_7_int16_clamped_quant_soundness
#print axioms mutant_M77_disjoint_charts_miss_and_overlap_radius
