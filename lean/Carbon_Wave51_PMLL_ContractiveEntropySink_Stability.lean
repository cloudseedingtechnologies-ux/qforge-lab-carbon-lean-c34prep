import Mathlib

/-!
# Carbon_Wave51_PMLL_ContractiveEntropySink_Stability — Tier-1 Dual-Kernel Proof #71
Machine-certifies the Contractive Entropy-Sink Stability Law uniting PMLL recurrent memory loops
with periodic ancilla-reset syndrome-commit sinks under continuous fault injection `ε ≥ 0`:
1. Exact affine-contraction closed form `U t - E* = γ^t * (U 0 - E*)` with invariant `E* = ε / (1 - γ)`.
2. Infinite-horizon boundedness `E t ≤ max (E 0) (ε / (1 - γ))` and sub-equilibrium invariance.
3. Strict equilibrium reduction `ε / (1 - γ1) < ε / (1 - γ2)` whenever `γ1 < γ2 < 1` and `0 < ε`.
4. Sharpness mutant `M71`: disabling the sink (`γ = 1`) causes unbounded Archimedean divergence.
Standard 3 axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

/-- Exact affine upper-envelope recursion `U (t + 1) = γ * U t + ε`. -/
def sinkEnvelope (γ ε u0 : ℝ) : ℕ → ℝ
  | 0     => u0
  | t + 1 => γ * sinkEnvelope γ ε u0 t + ε

/-- Steady-state residual entropy ceiling `E* = ε / (1 - γ)`. -/
noncomputable def sinkEquilibrium (γ ε : ℝ) : ℝ :=
  ε / (1 - γ)

/-- Theorem 1 (Affine Contraction Closed-Form & Unique Invariant Equilibrium):
    For any `γ < 1`, `sinkEquilibrium γ ε` is an exact fixed point of `x ↦ γ * x + ε`, and
    `sinkEnvelope γ ε u0 t - sinkEquilibrium γ ε = γ ^ t * (u0 - sinkEquilibrium γ ε)` for all `t`. -/
theorem pmll_contractive_sink_closed_form_and_fixed_point
    (γ ε u0 : ℝ) (hγ1 : γ < 1) (t : ℕ) :
    γ * sinkEquilibrium γ ε + ε = sinkEquilibrium γ ε ∧
    sinkEnvelope γ ε u0 t - sinkEquilibrium γ ε = γ ^ t * (u0 - sinkEquilibrium γ ε) := by
  have h1g : 1 - γ ≠ 0 := by linarith
  have hFix : γ * sinkEquilibrium γ ε + ε = sinkEquilibrium γ ε := by
    unfold sinkEquilibrium
    have hMul : (γ * (ε / (1 - γ)) + ε) * (1 - γ) = ε := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ ε h1g]
      ring
    exact (eq_div_iff h1g).mpr hMul
  refine ⟨hFix, ?_⟩
  induction t with
  | zero =>
      simp [sinkEnvelope]
  | succ k ih =>
      have hStep :
          sinkEnvelope γ ε u0 (k + 1) - sinkEquilibrium γ ε =
          γ * (sinkEnvelope γ ε u0 k - sinkEquilibrium γ ε) := by
        change γ * sinkEnvelope γ ε u0 k + ε - sinkEquilibrium γ ε =
          γ * (sinkEnvelope γ ε u0 k - sinkEquilibrium γ ε)
        linarith [hFix]
      rw [hStep, ih, pow_succ']
      ring

/-- Theorem 2 (Uniform Infinite-Horizon Boundedness & Sub-Equilibrium Invariance):
    Any trajectory `E : ℕ → ℝ` satisfying `∀ t, E (t + 1) ≤ γ * E t + ε` with `0 ≤ γ < 1` and
    `0 ≤ ε` obeys `E t ≤ sinkEnvelope γ ε (E 0) t`, `E t ≤ max (E 0) (sinkEquilibrium γ ε)`,
    `0 ≤ sinkEquilibrium γ ε`, and stays `≤ sinkEquilibrium γ ε` forever whenever `E 0 ≤ E*`. -/
theorem pmll_infinite_horizon_entropy_cap
    (γ ε : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε0 : 0 ≤ ε)
    (E : ℕ → ℝ) (hStep : ∀ t : ℕ, E (t + 1) ≤ γ * E t + ε) :
    0 ≤ sinkEquilibrium γ ε ∧
    (∀ t : ℕ, E t ≤ sinkEnvelope γ ε (E 0) t) ∧
    (∀ t : ℕ, E t ≤ max (E 0) (sinkEquilibrium γ ε)) ∧
    (E 0 ≤ sinkEquilibrium γ ε → ∀ t : ℕ, E t ≤ sinkEquilibrium γ ε) := by
  have hEqNonneg : 0 ≤ sinkEquilibrium γ ε :=
    div_nonneg hε0 (by linarith)
  have hDom : ∀ t : ℕ, E t ≤ sinkEnvelope γ ε (E 0) t := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ k ih =>
        have h1 : γ * E k ≤ γ * sinkEnvelope γ ε (E 0) k := mul_le_mul_of_nonneg_left ih hγ0
        calc
          E (k + 1) ≤ γ * E k + ε := hStep k
          _ ≤ γ * sinkEnvelope γ ε (E 0) k + ε := by linarith
          _ = sinkEnvelope γ ε (E 0) (k + 1) := rfl
  have hEnvCap : ∀ t : ℕ, sinkEnvelope γ ε (E 0) t ≤ max (E 0) (sinkEquilibrium γ ε) := by
    intro t
    have hCF := (pmll_contractive_sink_closed_form_and_fixed_point γ ε (E 0) hγ1 t).2
    have hPow0 : 0 ≤ γ ^ t := pow_nonneg hγ0 t
    have hPow1 : γ ^ t ≤ 1 := pow_le_one₀ hγ0 (le_of_lt hγ1)
    rcases le_or_gt (E 0) (sinkEquilibrium γ ε) with hLe | hGt
    · have hNeg : γ ^ t * (E 0 - sinkEquilibrium γ ε) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hPow0 (by linarith)
      have hLeEq : sinkEnvelope γ ε (E 0) t ≤ sinkEquilibrium γ ε := by linarith
      exact le_trans hLeEq (le_max_right _ _)
    · have hDiffPos : 0 ≤ E 0 - sinkEquilibrium γ ε := by linarith
      have hBound : γ ^ t * (E 0 - sinkEquilibrium γ ε) ≤ 1 * (E 0 - sinkEquilibrium γ ε) :=
        mul_le_mul_of_nonneg_right hPow1 hDiffPos
      have hLeInit : sinkEnvelope γ ε (E 0) t ≤ E 0 := by linarith
      exact le_trans hLeInit (le_max_left _ _)
  have hCap : ∀ t : ℕ, E t ≤ max (E 0) (sinkEquilibrium γ ε) := fun t =>
    le_trans (hDom t) (hEnvCap t)
  refine ⟨hEqNonneg, hDom, hCap, fun hInit t => ?_⟩
  have hMax : max (E 0) (sinkEquilibrium γ ε) = sinkEquilibrium γ ε := max_eq_right hInit
  rw [← hMax]
  exact hCap t

/-- Theorem 3 (Stronger Entropy Sink Strictly Lowers Steady-State Equilibrium):
    For active noise `0 < ε` and contraction gains `γ1 < γ2 < 1`, the tighter sink `γ1` achieves
    a strictly lower steady-state entropy ceiling `ε / (1 - γ1) < ε / (1 - γ2)`. -/
theorem pmll_stronger_entropy_sink_strictly_lowers_equilibrium
    (γ1 γ2 ε : ℝ) (hε : 0 < ε) (h12 : γ1 < γ2) (h21 : γ2 < 1) :
    sinkEquilibrium γ1 ε < sinkEquilibrium γ2 ε := by
  unfold sinkEquilibrium
  exact div_lt_div_of_pos_left hε (by linarith) (by linarith)

/-- Mandatory Sharpness Mutant (`M71` — Open-Loop Unsinked Unit-Gain Loop Diverges):
    Disabling the periodic ancilla-reset entropy sink (`γ = 1`) turns `sinkEnvelope 1 ε u0 t` into
    `u0 + t * ε`, strictly breaching every finite ceiling `B : ℝ` in finite time. -/
theorem mutant_M71_unsinked_unit_gain_loop_diverges (ε u0 : ℝ) (hε : 0 < ε) :
    (∀ t : ℕ, sinkEnvelope 1 ε u0 t = u0 + (t : ℝ) * ε) ∧
    (∀ B : ℝ, ∃ N : ℕ, B < sinkEnvelope 1 ε u0 N) := by
  have hLin : ∀ t : ℕ, sinkEnvelope 1 ε u0 t = u0 + (t : ℝ) * ε := by
    intro t
    induction t with
    | zero =>
        simp [sinkEnvelope]
    | succ k ih =>
        unfold sinkEnvelope
        rw [ih, Nat.cast_add, Nat.cast_one]
        ring
  refine ⟨hLin, fun B => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((B - u0) / ε)
  refine ⟨N, ?_⟩
  rw [hLin N]
  have hMul : B - u0 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  linarith

#print axioms pmll_contractive_sink_closed_form_and_fixed_point
#print axioms pmll_infinite_horizon_entropy_cap
#print axioms pmll_stronger_entropy_sink_strictly_lowers_equilibrium
#print axioms mutant_M71_unsinked_unit_gain_loop_diverges
