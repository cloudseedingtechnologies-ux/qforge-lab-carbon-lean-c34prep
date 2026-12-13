import Mathlib

/-!
# Carbon_Wave56_UnbalancedHellinger_And_HypercontractiveDEM — Tier-1 Dual-Kernel Proof #76
Machine-certifies two quantitative decoding and noise-estimation bounds:
1. **Unbalanced Hellinger Affinity & Bhattacharyya Error Bound (Family `119`):**
   For `t ∈ [-1, 1]` with `p_pos t = (1 + t) / 2`, `p_neg t = (1 - t) / 2`, and
   `H_Hel t = Real.sqrt (1 - t ^ 2)`:
   - Exact Bhattacharyya identity `2 * Real.sqrt (p_pos t * p_neg t) = H_Hel t`.
   - Error upper bound `2 * min (p_pos t) (p_neg t) ≤ H_Hel t`.
   - Strict monotonicity `StrictAntiOn H_Hel (Set.Icc 0 1)`.
   - Unbalanced noise contraction: `H_Hel m < H_Hel (ρ * m)` whenever `0 < |ρ| < 1` and `0 < |m| < 1`.
2. **Bonami–Beckner Hypercontractive `L2` Box Projection Soundness (`arXiv:2612.11578`):**
   Clamping any empirical DEM correlation estimate `x_hat` into the physical hypercontractive cone
   `[0, ρ_max e]` strictly reduces (or preserves) squared `L2` error against every true moment
   `x_true e ∈ [0, ρ_max e]`.
3. **Mandatory Sharpness Mutant (`M76`):**
   Concrete out-of-cone spike (`x_hat = 3/2, ρ_max = 1/2, x_true = 1/4`) where clamped squared
   error `<` unclamped squared error (`1/16 < 25/16`), plus concrete Hellinger contraction gap
   at `m = 1/2, ρ = 1/2`.
-/

section UnbalancedHellinger56

/-- Upper binary probability `p_+(t) = (1 + t) / 2`. -/
noncomputable def pPos56 (t : ℝ) : ℝ := (1 + t) / 2

/-- Lower binary probability `p_-(t) = (1 - t) / 2`. -/
noncomputable def pNeg56 (t : ℝ) : ℝ := (1 - t) / 2

/-- Binary Hellinger affinity `H_Hel(t) = √(1 - t^2)`. -/
noncomputable def H_Hel (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2)

/-- Exact identity `2 * √(p_+(t) * p_-(t)) = H_Hel(t)`. -/
theorem hellinger_affinity_eq_two_sqrt_prod (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    2 * Real.sqrt (pPos56 t * pNeg56 t) = H_Hel t := by
  unfold pPos56 pNeg56 H_Hel
  have hNonneg : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hProd : (1 + t) / 2 * ((1 - t) / 2) = (1 - t ^ 2) / 4 := by ring
  rw [hProd, Real.sqrt_div hNonneg, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- **Theorem A (Unbalanced Hellinger Affinity, Bhattacharyya Error Bound & Noise Contraction):**
    1. `∀ t ∈ [-1, 1], 2 * min (pPos56 t) (pNeg56 t) ≤ H_Hel t`.
    2. `StrictAntiOn H_Hel (Set.Icc 0 1)`.
    3. For `0 < |ρ| < 1` and `0 < |m| < 1`, `H_Hel m < H_Hel (ρ * m)`. -/
theorem unbalanced_hellinger_bhattacharyya_and_contraction :
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, 2 * min (pPos56 t) (pNeg56 t) ≤ H_Hel t) ∧
    StrictAntiOn H_Hel (Set.Icc (0 : ℝ) 1) ∧
    (∀ ρ m : ℝ, 0 < |ρ| → |ρ| < 1 → 0 < |m| → |m| < 1 → H_Hel m < H_Hel (ρ * m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    unfold pPos56 pNeg56 H_Hel
    have hMinNonneg : 0 ≤ min ((1 + t) / 2) ((1 - t) / 2) :=
      le_min (by linarith [ht.1]) (by linarith [ht.2])
    have hSqLe : (2 * min ((1 + t) / 2) ((1 - t) / 2)) ^ 2 ≤ 1 - t ^ 2 := by
      have h1 : min ((1 + t) / 2) ((1 - t) / 2) ≤ (1 + t) / 2 := min_le_left _ _
      have h2 : min ((1 + t) / 2) ((1 - t) / 2) ≤ (1 - t) / 2 := min_le_right _ _
      have hProd :
          min ((1 + t) / 2) ((1 - t) / 2) * min ((1 + t) / 2) ((1 - t) / 2) ≤
            ((1 + t) / 2) * ((1 - t) / 2) :=
        mul_le_mul h1 h2 hMinNonneg (by linarith [ht.1])
      nlinarith
    exact Real.le_sqrt_of_sq_le hSqLe
  · intro x hx y hy hxy
    unfold H_Hel
    exact Real.sqrt_lt_sqrt (by nlinarith [hy.1, hy.2]) (by nlinarith [hx.1, hy.1])
  · intro ρ m _hρ0 hρ1 hm0 hm1
    unfold H_Hel
    have hρSq : ρ ^ 2 < 1 := by
      have h1 : |ρ| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg ρ]) hρ1
      simpa [sq_abs] using h1
    have hmSqPos : 0 < m ^ 2 := by
      have h1 : (0 : ℝ) ^ 2 < |m| ^ 2 := sq_lt_sq' (by linarith) hm0
      simpa [sq_abs] using h1
    have hmSqLt1 : m ^ 2 < 1 := by
      have h1 : |m| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg m]) hm1
      simpa [sq_abs] using h1
    have hProdLt : (ρ * m) ^ 2 < m ^ 2 := by
      have hEq : (ρ * m) ^ 2 = ρ ^ 2 * m ^ 2 := by ring
      rw [hEq]
      nlinarith
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

end UnbalancedHellinger56

section HypercontractiveBoxProjection56

/-- Coordinatewise projection of empirical moment `x_hat` onto the hypercontractive box `[0, ρ_max]`. -/
def boxProj56 {E : ℕ} (ρ_max x_hat : Fin E → ℝ) (e : Fin E) : ℝ :=
  max 0 (min (ρ_max e) (x_hat e))

/-- Coordinatewise `L2` contraction of box projection (with strict improvement outside `[0, ρ_max e]`). -/
lemma boxProj56_coord_sq_le
    {E : ℕ} (ρ_max x_true x_hat : Fin E → ℝ) (e : Fin E)
    (hTrue : 0 ≤ x_true e ∧ x_true e ≤ ρ_max e) :
    (boxProj56 ρ_max x_hat e - x_true e) ^ 2 ≤ (x_hat e - x_true e) ^ 2 ∧
    ((x_hat e < 0 ∨ ρ_max e < x_hat e) →
      (boxProj56 ρ_max x_hat e - x_true e) ^ 2 < (x_hat e - x_true e) ^ 2) := by
  unfold boxProj56
  have hρNonneg : 0 ≤ ρ_max e := le_trans hTrue.1 hTrue.2
  by_cases hLow : x_hat e < 0
  · have hMin : min (ρ_max e) (x_hat e) = x_hat e := min_eq_right (by linarith)
    have hMax : max 0 (x_hat e) = 0 := max_eq_left (le_of_lt hLow)
    rw [hMin, hMax]
    constructor
    · nlinarith [hTrue.1]
    · intro _; nlinarith [hTrue.1]
  · have hLow' : 0 ≤ x_hat e := not_lt.mp hLow
    by_cases hHigh : ρ_max e < x_hat e
    · have hMin : min (ρ_max e) (x_hat e) = ρ_max e := min_eq_left (le_of_lt hHigh)
      have hMax : max 0 (ρ_max e) = ρ_max e := max_eq_right hρNonneg
      rw [hMin, hMax]
      constructor
      · nlinarith [hTrue.2]
      · intro _; nlinarith [hTrue.2]
    · have hHigh' : x_hat e ≤ ρ_max e := not_lt.mp hHigh
      have hMin : min (ρ_max e) (x_hat e) = x_hat e := min_eq_right hHigh'
      have hMax : max 0 (x_hat e) = x_hat e := max_eq_right hLow'
      rw [hMin, hMax]
      refine ⟨le_refl _, fun hOut => ?_⟩
      rcases hOut with h1 | h2 <;> linarith

/-- **Theorem B (Bonami–Beckner Hypercontractive `L2` Box Projection Soundness):**
    For any `ρ_max ≥ 0`, true moments `x_true e ∈ [0, ρ_max e]`, and empirical estimates `x_hat`:
    1. Clamping `boxProj56 ρ_max x_hat` never increases total squared `L2` error.
    2. If ANY coordinate `e0` lies outside `[0, ρ_max e0]`, clamping STRICTLY reduces total `L2` error. -/
theorem hypercontractive_l2_box_projection_soundness
    {E : ℕ} (ρ_max x_true x_hat : Fin E → ℝ)
    (hρ : ∀ e : Fin E, 0 ≤ ρ_max e)
    (hTrue : ∀ e : Fin E, 0 ≤ x_true e ∧ x_true e ≤ ρ_max e) :
    (∑ e : Fin E, (boxProj56 ρ_max x_hat e - x_true e) ^ 2 ≤
      ∑ e : Fin E, (x_hat e - x_true e) ^ 2) ∧
    ((∃ e0 : Fin E, x_hat e0 < 0 ∨ ρ_max e0 < x_hat e0) →
      ∑ e : Fin E, (boxProj56 ρ_max x_hat e - x_true e) ^ 2 <
        ∑ e : Fin E, (x_hat e - x_true e) ^ 2) := by
  have _ := hρ
  have hLe : ∀ e : Fin E, (boxProj56 ρ_max x_hat e - x_true e) ^ 2 ≤ (x_hat e - x_true e) ^ 2 :=
    fun e => (boxProj56_coord_sq_le ρ_max x_true x_hat e (hTrue e)).1
  refine ⟨Finset.sum_le_sum (fun e _ => hLe e), ?_⟩
  rintro ⟨e0, hOut⟩
  exact Finset.sum_lt_sum (fun e _ => hLe e)
    ⟨e0, Finset.mem_univ e0, (boxProj56_coord_sq_le ρ_max x_true x_hat e0 (hTrue e0)).2 hOut⟩

end HypercontractiveBoxProjection56

section SharpnessMutantM76

/-- **Mandatory Sharpness Mutant (`M76`):**
    1. Concrete out-of-cone spike (`x_hat = 3/2, ρ_max = 1/2, x_true = 1/4`) where clamped squared
       error `1/16` is strictly smaller than unclamped squared error `25/16`.
    2. Concrete unbalanced noise contraction (`m = 1/2, ρ = 1/2`): `H_Hel (1/2) < H_Hel (1/2 * 1/2)`. -/
theorem mutant_M76_out_of_cone_spike_and_hellinger_gap :
    (max (0 : ℝ) (min (1 / 2 : ℝ) (3 / 2 : ℝ)) - (1 / 4 : ℝ)) ^ 2 <
      ((3 / 2 : ℝ) - (1 / 4 : ℝ)) ^ 2 ∧
    H_Hel (1 / 2 : ℝ) < H_Hel ((1 / 2 : ℝ) * (1 / 2 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · have hMin : min (1 / 2 : ℝ) (3 / 2 : ℝ) = (1 / 2 : ℝ) := min_eq_left (by norm_num)
    have hMax : max (0 : ℝ) (1 / 2 : ℝ) = (1 / 2 : ℝ) := max_eq_right (by norm_num)
    rw [hMin, hMax]
    norm_num
  · exact unbalanced_hellinger_bhattacharyya_and_contraction.2.2 (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end SharpnessMutantM76

#print axioms hellinger_affinity_eq_two_sqrt_prod
#print axioms unbalanced_hellinger_bhattacharyya_and_contraction
#print axioms hypercontractive_l2_box_projection_soundness
#print axioms mutant_M76_out_of_cone_spike_and_hellinger_gap
