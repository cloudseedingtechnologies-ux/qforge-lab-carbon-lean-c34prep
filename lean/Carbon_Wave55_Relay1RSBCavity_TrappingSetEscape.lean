import Mathlib

/-!
# Carbon_Wave55_Relay1RSBCavity_TrappingSetEscape — Tier-1 Dual-Kernel Proof #75
Machine-certifies two foundational statistical-physics decoding laws (`arXiv:2506.01779` & Family `221`):
1. **Disordered-Memory Relay Trapping-Set Escape (`relay_negative_memory_trapping_escape`):**
   For positive channel prior `L0 > 0`, opposing check feedback `S = -c` (`L0 < c`), and negative
   stored memory `m_prev < 0`:
   - Standard flooded BP (`γ = 0`) and ALL non-negative damping (`γ ≥ 0`) remain strictly trapped
     (`L_relay(γ) < 0`).
   - Negative disordered memory `γ < -(c - L0) / (L0 - m_prev)` makes
     `L_relay(γ) = (1 - γ) * L0 + γ * m_prev - c > 0` strictly escape the trapping set!
2. **1-RSB Survey Free-Energy Dominance over Point Minimum (`survey_free_energy_strictly_dominates_replica`):**
   For any `W ≥ 1`, inverse temperature `β > 0`, and replica energies `E : Fin (W + 1) → ℝ`,
   the Boltzmann survey free energy `-(1 / β) * Real.log (∑ w, Real.exp (-β * E w))` is strictly
   lower than every individual replica energy `E w0`, and bounded below by `E_min - (1 / β) * log (W + 1)`.
3. **Mandatory Sharpness Mutant (`M75`):**
   Concrete rational instance `L0 = 1, c = 2, m_prev = -3` showing `γ = 0` gives `-1 < 0` while
   `γ = -1 / 3` gives `+1 / 3 > 0`, plus 2-replica survey free-energy strict gap.
-/

section RelayTrappingEscape55

/-- Disordered-memory Relay-BP posterior LLR under prior `L0`, memory `m_prev`, opposing check
    feedback `-c`, and memory weight `γ`. -/
def relayPosterior55 (L0 m_prev c γ : ℝ) : ℝ :=
  (1 - γ) * L0 + γ * m_prev - c

/-- **Theorem A (Disordered-Memory Relay Trapping-Set Escape):**
    Given `L0 > 0`, `L0 < c`, and `m_prev < 0`:
    1. Flooded BP (`γ = 0`) stays strictly trapped (`L0 + (-c) < 0`).
    2. Every non-negative damping `0 ≤ γ` stays strictly trapped (`relayPosterior55 L0 m_prev c γ < 0`).
    3. Exact escape threshold: `0 < relayPosterior55 L0 m_prev c γ ↔ γ < -((c - L0) / (L0 - m_prev))`. -/
theorem relay_negative_memory_trapping_escape
    (L0 m_prev c : ℝ) (hL0 : 0 < L0) (hTrap : L0 < c) (hMem : m_prev < 0) :
    (relayPosterior55 L0 m_prev c 0 = L0 + (-c) ∧ relayPosterior55 L0 m_prev c 0 < 0) ∧
    (∀ γ : ℝ, 0 ≤ γ → relayPosterior55 L0 m_prev c γ < 0) ∧
    (∀ γ : ℝ, 0 < relayPosterior55 L0 m_prev c γ ↔ γ < -((c - L0) / (L0 - m_prev))) := by
  have hDiffPos : 0 < L0 - m_prev := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold relayPosterior55
    constructor <;> linarith
  · intro γ hγ
    unfold relayPosterior55
    have hProd : 0 ≤ γ * (L0 - m_prev) := mul_nonneg hγ (le_of_lt hDiffPos)
    linarith
  · intro γ
    unfold relayPosterior55
    have hNegDiv : -((c - L0) / (L0 - m_prev)) = (L0 - c) / (L0 - m_prev) := by ring
    rw [hNegDiv, lt_div_iff₀ hDiffPos]
    constructor <;> intro h <;> linarith

end RelayTrappingEscape55

section OneRSBSurveyFreeEnergy55

/-- 1-RSB Boltzmann survey free energy over `W + 1` replica states at inverse temperature `β`. -/
noncomputable def surveyFreeEnergy55 {W : ℕ} (β : ℝ) (E : Fin (W + 1) → ℝ) : ℝ :=
  -(1 / β) * Real.log (∑ w : Fin (W + 1), Real.exp (-β * E w))

/-- **Theorem B (1-RSB Survey Free-Energy Dominance over Point Minimum):**
    For `W ≥ 1`, `β > 0`, and energies `E : Fin (W + 1) → ℝ`:
    1. Strict dominance over EVERY single replica: `surveyFreeEnergy55 β E < E w0`.
    2. Explicit entropic lower bound: whenever `∀ w, E_min ≤ E w`,
       `E_min - (1 / β) * Real.log (W + 1 : ℝ) ≤ surveyFreeEnergy55 β E`. -/
theorem survey_free_energy_strictly_dominates_replica
    {W : ℕ} (hW : 1 ≤ W) (β : ℝ) (hβ : 0 < β) (E : Fin (W + 1) → ℝ) :
    (∀ w0 : Fin (W + 1), surveyFreeEnergy55 β E < E w0) ∧
    (∀ E_min : ℝ, (∀ w : Fin (W + 1), E_min ≤ E w) →
      E_min - (1 / β) * Real.log ((W + 1 : ℕ) : ℝ) ≤ surveyFreeEnergy55 β E) := by
  have hInvPos : 0 < 1 / β := one_div_pos.mpr hβ
  have hSumPos : 0 < ∑ w : Fin (W + 1), Real.exp (-β * E w) :=
    Finset.sum_pos (fun w _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun w0 => ?_, fun E_min hMin => ?_⟩
  · let w1 : Fin (W + 1) := if w0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hw1Ne : w1 ≠ w0 := by
      intro hEq
      have hVal := congrArg Fin.val hEq
      dsimp only [w1] at hVal
      split_ifs at hVal with hz <;> simp only at hVal <;> omega
    have hw1Mem : w1 ∈ (Finset.univ : Finset (Fin (W + 1))).erase w0 :=
      Finset.mem_erase.mpr ⟨hw1Ne, Finset.mem_univ w1⟩
    have hRestPos : 0 < ∑ w ∈ (Finset.univ : Finset (Fin (W + 1))).erase w0, Real.exp (-β * E w) :=
      lt_of_lt_of_le (Real.exp_pos (-β * E w1))
        (Finset.single_le_sum (fun w _ => le_of_lt (Real.exp_pos (-β * E w))) hw1Mem)
    have hSplit :
        ∑ w : Fin (W + 1), Real.exp (-β * E w) =
          Real.exp (-β * E w0) +
          ∑ w ∈ (Finset.univ : Finset (Fin (W + 1))).erase w0, Real.exp (-β * E w) :=
      (Finset.add_sum_erase Finset.univ (fun w => Real.exp (-β * E w)) (Finset.mem_univ w0)).symm
    have hExpLt : Real.exp (-β * E w0) < ∑ w : Fin (W + 1), Real.exp (-β * E w) := by linarith
    have hLogLt : -β * E w0 < Real.log (∑ w : Fin (W + 1), Real.exp (-β * E w)) := by
      have h1 := Real.log_lt_log (Real.exp_pos (-β * E w0)) hExpLt
      rwa [Real.log_exp] at h1
    have hMul : (1 / β) * (-β * E w0) < (1 / β) * Real.log (∑ w : Fin (W + 1), Real.exp (-β * E w)) :=
      mul_lt_mul_of_pos_left hLogLt hInvPos
    have hCancel : (1 / β) * (-β * E w0) = -E w0 := by
      field_simp [ne_of_gt hβ]
    unfold surveyFreeEnergy55
    linarith
  · have hTermLe : ∀ w : Fin (W + 1), Real.exp (-β * E w) ≤ Real.exp (-β * E_min) := fun w =>
      Real.exp_le_exp.mpr (by nlinarith [hMin w])
    have hSumLe :
        ∑ w : Fin (W + 1), Real.exp (-β * E w) ≤ ((W + 1 : ℕ) : ℝ) * Real.exp (-β * E_min) := by
      calc
        ∑ w : Fin (W + 1), Real.exp (-β * E w)
            ≤ ∑ _w : Fin (W + 1), Real.exp (-β * E_min) := Finset.sum_le_sum (fun w _ => hTermLe w)
        _ = ((W + 1 : ℕ) : ℝ) * Real.exp (-β * E_min) := by simp [nsmul_eq_mul]
    have hWPos : (0 : ℝ) < ((W + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos W)
    have hLogLe :
        Real.log (∑ w : Fin (W + 1), Real.exp (-β * E w)) ≤
          Real.log ((W + 1 : ℕ) : ℝ) + (-β * E_min) := by
      have h1 := Real.log_le_log hSumPos hSumLe
      rw [Real.log_mul (ne_of_gt hWPos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
      exact h1
    have hMul :
        (1 / β) * Real.log (∑ w : Fin (W + 1), Real.exp (-β * E w)) ≤
          (1 / β) * (Real.log ((W + 1 : ℕ) : ℝ) + (-β * E_min)) :=
      mul_le_mul_of_nonneg_left hLogLe (le_of_lt hInvPos)
    have hCancel : (1 / β) * (-β * E_min) = -E_min := by
      field_simp [ne_of_gt hβ]
    unfold surveyFreeEnergy55
    linarith

end OneRSBSurveyFreeEnergy55

section SharpnessMutantM75

/-- **Mandatory Sharpness Mutant (`M75`):**
    Concrete rational trapping-set instance `L0 = 1, c = 2, m_prev = -3` where flooded BP (`γ = 0`)
    yields `-1 < 0` (trapped), while disordered negative memory `γ = -1 / 3` strictly escapes with
    `+1 / 3 > 0`, alongside a 2-replica Boltzmann survey strictly below `0`. -/
theorem mutant_M75_relay_concrete_escape_and_two_replica_survey :
    relayPosterior55 1 (-3) 2 0 < 0 ∧
    0 < relayPosterior55 1 (-3) 2 (-1 / 3) ∧
    surveyFreeEnergy55 (W := 1) 1 (fun _ => 0) < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold relayPosterior55; norm_num
  · unfold relayPosterior55; norm_num
  · exact (survey_free_energy_strictly_dominates_replica (W := 1) (by decide) 1
      (by norm_num) (fun _ => 0)).1 ⟨0, by decide⟩

end SharpnessMutantM75

#print axioms relay_negative_memory_trapping_escape
#print axioms survey_free_energy_strictly_dominates_replica
#print axioms mutant_M75_relay_concrete_escape_and_two_replica_survey
