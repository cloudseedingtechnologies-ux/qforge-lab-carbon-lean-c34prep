import Mathlib

/-!
# Carbon_Wave49_ContinuousThresholdDominance_And_CosetLSE — Tier-1 Dual-Kernel Proof #69
Harvested from `arXiv:2612.11578` (`google-research/symmetric-q-stability-lean`):
1. Single-crossing boundary-locked continuous `p ∈ (0, pStar)` circuit-distance dominance
   (`EXACT d_circ(P_B) > EXACT d_circ(P_A) → FB p < FA p` from one endpoint inequality).
2. Courtade-Kumar (`q → 1`) Coset-LSE multiplicity overturn of `q = ∞` point-minimum OSD
   (`Real.exp Δ < S.card → Z_dict < Z_lse` and strict Bayes conditional error reduction).
3. Exact `StrictAnti` Bayes logical infidelity law `(1 + Real.exp g)⁻¹` for `d_qstab_gap_f32`.
4. Sharpness mutant `M69` (`1` weight-2 dictator vs `3` weight-3 paths: `60%` vs `40%` error).
Standard 3 axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

section Helpers

lemma pow_strict_mono_pos_w49 {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ {k : ℕ}, 0 < k → a ^ k < b ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero => simpa using hab
      | succ n =>
          have h1 : a ^ (n + 1) < b ^ (n + 1) := ih (Nat.succ_pos n)
          have hbp : 0 < b := lt_trans ha hab
          have hbn : 0 < b ^ (n + 1) := pow_pos hbp (n + 1)
          have ha2 : a ^ (n + 2) = a ^ (n + 1) * a := by ring
          have hb2 : b ^ (n + 1) * b = b ^ (n + 2) := by ring
          calc
            a ^ (n + 2) = a ^ (n + 1) * a := ha2
            _ < b ^ (n + 1) * a := mul_lt_mul_of_pos_right h1 ha
            _ < b ^ (n + 1) * b := mul_lt_mul_of_pos_left hab hbn
            _ = b ^ (n + 2) := hb2

lemma inv_strict_anti_pos_w49 {a b : ℝ} (ha : 0 < a) (hab : a < b) : b⁻¹ < a⁻¹ := by
  have hb : 0 < b := lt_trans ha hab
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hProd : 0 < a⁻¹ * b⁻¹ := mul_pos (inv_pos.mpr ha) (inv_pos.mpr hb)
  have hMul : a * (a⁻¹ * b⁻¹) < b * (a⁻¹ * b⁻¹) := mul_lt_mul_of_pos_right hab hProd
  have hL : a * (a⁻¹ * b⁻¹) = b⁻¹ := by
    rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  have hR : b * (a⁻¹ * b⁻¹) = a⁻¹ := by
    rw [mul_comm a⁻¹ b⁻¹, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
  rwa [hL, hR] at hMul

end Helpers

/-- Theorem 1 (Single-Crossing Boundary-Locked Continuous `p ∈ (0, pStar)` Circuit Dominance):
    When schedule `B` has strictly higher minimum logical fault weight than `A`
    (`∀ w ∈ S, dA < w`), locking ONE single endpoint `∑ w ∈ S, b w * pStar ^ (w - dA) ≤ cA`
    guarantees `FB p < FA p` across EVERY continuous physical error rate `p ∈ (0, pStar)`. -/
theorem descartes_single_crossing_continuous_p_dominance
    (dA : ℕ) (cA pStar p : ℝ) (S : Finset ℕ) (b : ℕ → ℝ) (FA FB : ℝ → ℝ)
    (hp0 : 0 < p) (hpLt : p < pStar)
    (hGapW : ∀ w ∈ S, dA < w)
    (hNonneg : ∀ w ∈ S, 0 ≤ b w)
    (hActive : ∃ w0 ∈ S, 0 < b w0)
    (hLock : ∑ w ∈ S, b w * pStar ^ (w - dA) ≤ cA)
    (hFA : cA * p ^ dA ≤ FA p)
    (hFB : FB p ≤ ∑ w ∈ S, b w * p ^ w) :
    FB p < FA p := by
  have hSumLt : ∑ w ∈ S, b w * p ^ (w - dA) < ∑ w ∈ S, b w * pStar ^ (w - dA) := by
    refine Finset.sum_lt_sum (fun w hw => ?_) ?_
    · have hPow : p ^ (w - dA) < pStar ^ (w - dA) :=
        pow_strict_mono_pos_w49 hp0 hpLt (Nat.sub_pos_of_lt (hGapW w hw))
      exact mul_le_mul_of_nonneg_left (le_of_lt hPow) (hNonneg w hw)
    · rcases hActive with ⟨w0, hw0, hbw0⟩
      have hPow0 : p ^ (w0 - dA) < pStar ^ (w0 - dA) :=
        pow_strict_mono_pos_w49 hp0 hpLt (Nat.sub_pos_of_lt (hGapW w0 hw0))
      exact ⟨w0, hw0, mul_lt_mul_of_pos_left hPow0 hbw0⟩
  have hQuotLt : ∑ w ∈ S, b w * p ^ (w - dA) < cA := lt_of_lt_of_le hSumLt hLock
  have hMulLt : (∑ w ∈ S, b w * p ^ (w - dA)) * p ^ dA < cA * p ^ dA :=
    mul_lt_mul_of_pos_right hQuotLt (pow_pos hp0 dA)
  have hExpand : (∑ w ∈ S, b w * p ^ (w - dA)) * p ^ dA = ∑ w ∈ S, b w * p ^ w := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt (hGapW w hw))]
  rw [hExpand] at hMulLt
  exact lt_of_le_of_lt hFB (lt_of_lt_of_le hMulLt hFA)

/-- Theorem 2 (Courtade-Kumar `q → 1` Coset-LSE Multiplicity Overturns `q = ∞` Dictator OSD):
    Even when EVERY individual fault path `i ∈ S` in a rival logical coset has strictly higher
    energy than a dictator `E0` (`E0 < E i ≤ E0 + Δ`), multiplicity `Real.exp Δ < S.card` forces
    `Real.exp (-E0) < ∑ i ∈ S, Real.exp (-E i)` and strictly cuts conditional Bayes error rate. -/
theorem coset_lse_multiplicity_overturns_point_dictator
    {ι : Type*} (S : Finset ι) (E0 Δ : ℝ) (E : ι → ℝ)
    (hLoseEach : ∀ i ∈ S, E0 < E i)
    (hWindow : ∀ i ∈ S, E i ≤ E0 + Δ)
    (hMult : Real.exp Δ < (S.card : ℝ)) :
    let Z_dict := Real.exp (-E0)
    let Z_lse := ∑ i ∈ S, Real.exp (-E i)
    (∀ i ∈ S, Real.exp (-E i) < Z_dict) ∧
    Z_dict < Z_lse ∧
    Z_dict / (Z_dict + Z_lse) < Z_lse / (Z_dict + Z_lse) := by
  dsimp only
  have hEach : ∀ i ∈ S, Real.exp (-E i) < Real.exp (-E0) := fun i hi =>
    Real.exp_lt_exp.mpr (neg_lt_neg (hLoseEach i hi))
  have hFloor : (S.card : ℝ) * Real.exp (-(E0 + Δ)) ≤ ∑ i ∈ S, Real.exp (-E i) := by
    have h1 : ∑ _i ∈ S, Real.exp (-(E0 + Δ)) ≤ ∑ i ∈ S, Real.exp (-E i) :=
      Finset.sum_le_sum (fun i hi => Real.exp_le_exp.mpr (by linarith [hWindow i hi]))
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have hExpId : Real.exp (-E0) = Real.exp Δ * Real.exp (-(E0 + Δ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hStrict : Real.exp (-E0) < (S.card : ℝ) * Real.exp (-(E0 + Δ)) := by
    rw [hExpId]
    exact mul_lt_mul_of_pos_right hMult (Real.exp_pos _)
  have hBeat : Real.exp (-E0) < ∑ i ∈ S, Real.exp (-E i) := lt_of_lt_of_le hStrict hFloor
  have hZ0 : 0 < Real.exp (-E0) := Real.exp_pos _
  have hDenPos : 0 < Real.exp (-E0) + ∑ i ∈ S, Real.exp (-E i) := by linarith
  have hBayes :
      Real.exp (-E0) / (Real.exp (-E0) + ∑ i ∈ S, Real.exp (-E i)) <
      (∑ i ∈ S, Real.exp (-E i)) / (Real.exp (-E0) + ∑ i ∈ S, Real.exp (-E i)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right hBeat (inv_pos.mpr hDenPos)
  exact ⟨hEach, hBeat, hBayes⟩

/-- Exact conditional Bayes logical error rate `(1 + Real.exp g)⁻¹` of `d_qstab_gap_f32` (`g`). -/
noncomputable def bayesLogicalInfidelity (g : ℝ) : ℝ :=
  (1 + Real.exp g)⁻¹

/-- Theorem 3 (`d_qstab_gap_f32` Exact Bayes Calibration & Strict Monotonicity):
    When `Z_win = Z_riv * Real.exp g`, true conditional logical error equals
    `bayesLogicalInfidelity g` and is strictly decreasing (`StrictAnti`) in `g`. -/
theorem qstab_gap_strictly_reduces_bayes_logical_error :
    (∀ (Z_win Z_riv g : ℝ), 0 < Z_riv → Z_win = Z_riv * Real.exp g →
      Z_riv / (Z_win + Z_riv) = bayesLogicalInfidelity g) ∧
    StrictAnti bayesLogicalInfidelity := by
  refine ⟨fun Z_win Z_riv g hZr hEq => ?_, fun g1 g2 hLt => ?_⟩
  · dsimp [bayesLogicalInfidelity]
    subst hEq
    have hZr0 : Z_riv ≠ 0 := ne_of_gt hZr
    have hFac : Z_riv * Real.exp g + Z_riv = Z_riv * (1 + Real.exp g) := by ring
    rw [hFac, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hZr0, one_mul]
  · dsimp [bayesLogicalInfidelity]
    have h1 : 0 < 1 + Real.exp g1 := by linarith [Real.exp_pos g1]
    have h2 : 1 + Real.exp g1 < 1 + Real.exp g2 := by linarith [Real.exp_lt_exp.mpr hLt]
    exact inv_strict_anti_pos_w49 h1 h2

/-- Mandatory Sharpness Mutant (`M69` — `q = ∞` Dictator Blindness vs `q → 1` 3-Path Majority):
    At fault weight odds `1/2`, Coset 0 has `1` weight-2 dictator (`1/4`) while Coset 1 has `3`
    distinct weight-3 paths (`1/8 < 1/4` each). Point-min OSD picks Coset 0 (`3/5 = 60%` error),
    whereas Coset-LSE sums `3/8 > 1/4` and picks Coset 1 (`2/5 = 40%` error). -/
theorem mutant_M69_point_min_osd_loses_to_3way_multiplicity :
    let wDict : ℚ := (1 / 2) ^ 2
    let wEach : ℚ := (1 / 2) ^ 3
    let zLSE  : ℚ := 3 * wEach
    wEach < wDict ∧ wDict < zLSE ∧
    zLSE / (wDict + zLSE) = 3 / 5 ∧
    wDict / (wDict + zLSE) = 2 / 5 := by
  norm_num

#print axioms descartes_single_crossing_continuous_p_dominance
#print axioms coset_lse_multiplicity_overturns_point_dictator
#print axioms qstab_gap_strictly_reduces_bayes_logical_error
#print axioms mutant_M69_point_min_osd_loses_to_3way_multiplicity
