import Mathlib

/-!
# LatticeCosetCollapse — Tier-1 Dual-Kernel Proof Candidate (Gemini Carbon, 2026-12-04)
Teamwork-LEAP DAG:
  L1_cramer_identities  ──┐
  L2_cramer_integrality ──┼──► L4_zero_strip_kill ──► lattice_coset_single_progression_collapse
  L3_cramer_abs_bounds  ──┘
-/

namespace CarbonLatticeCosetCollapse

section HelperLemmas

/-- L1: Exact Cramer linear-combination identities from `v11 * v22 - v12 * v21 = A`. -/
lemma L1_cramer_identities (A v11 v12 v21 v22 x δ : ℤ)
    (hDet : v11 * v22 - v12 * v21 = A) :
    (x * v22 - δ * v21) * v11 + (δ * v11 - x * v12) * v21 = A * x ∧
    (x * v22 - δ * v21) * v12 + (δ * v11 - x * v12) * v22 = A * δ := by
  constructor
  · calc (x * v22 - δ * v21) * v11 + (δ * v11 - x * v12) * v21
      _ = (v11 * v22 - v12 * v21) * x := by ring
      _ = A * x := by rw [hDet]
  · calc (x * v22 - δ * v21) * v12 + (δ * v11 - x * v12) * v22
      _ = (v11 * v22 - v12 * v21) * δ := by ring
      _ = A * δ := by rw [hDet]

/-- L2: Both Cramer numerators are exact integer multiples of `A`. -/
lemma L2_cramer_integrality (A J v11 v12 v21 v22 x δ : ℤ)
    (hB1 : A ∣ (v11 - J * v12))
    (hB2 : A ∣ (v21 - J * v22))
    (hMod : A ∣ (x - J * δ)) :
    A ∣ (x * v22 - δ * v21) ∧ A ∣ (δ * v11 - x * v12) := by
  constructor
  · have hEq1 : x * v22 - δ * v21 = (x - J * δ) * v22 - δ * (v21 - J * v22) := by ring
    rw [hEq1]
    exact dvd_sub (dvd_mul_of_dvd_left hMod v22) (dvd_mul_of_dvd_right hB2 δ)
  · have hEq2 : δ * v11 - x * v12 = δ * (v11 - J * v12) - (x - J * δ) * v12 := by ring
    rw [hEq2]
    exact dvd_sub (dvd_mul_of_dvd_right hB1 δ) (dvd_mul_of_dvd_left hMod v12)

/-- L3: Triangle-inequality box bounds on both Cramer numerators. -/
lemma L3_cramer_abs_bounds (X Δ v11 v12 v21 v22 x δ : ℤ)
    (hx : |x| ≤ X) (hδ : |δ| ≤ Δ) :
    |x * v22 - δ * v21| ≤ X * |v22| + Δ * |v21| ∧
    |δ * v11 - x * v12| ≤ X * |v12| + Δ * |v11| := by
  have h1 : |x * v22| ≤ X * |v22| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg v22)
  have h2 : |δ * v21| ≤ Δ * |v21| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hδ (abs_nonneg v21)
  have h3 : |x * v12| ≤ X * |v12| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg v12)
  have h4 : |δ * v11| ≤ Δ * |v11| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hδ (abs_nonneg v11)
  constructor
  · calc |x * v22 - δ * v21|
      _ ≤ |x * v22| + |δ * v21| := abs_sub (x * v22) (δ * v21)
      _ ≤ X * |v22| + Δ * |v21| := add_le_add h1 h2
  · calc |δ * v11 - x * v12|
      _ ≤ |δ * v11| + |x * v12| := abs_sub (δ * v11) (x * v12)
      _ = |x * v12| + |δ * v11| := add_comm _ _
      _ ≤ X * |v12| + Δ * |v11| := add_le_add h3 h4

/-- L4: Strict inequality `|A * z₂| < A` for `0 < A` forces `z₂ = 0`. -/
lemma L4_zero_strip_kill (A z₂ : ℤ) (hA : 0 < A) (hLt : |A * z₂| < A) :
    z₂ = 0 := by
  rw [abs_mul, abs_of_pos hA] at hLt
  have hz_lt_one : |z₂| < 1 := by nlinarith
  have hz_nonneg : 0 ≤ |z₂| := abs_nonneg z₂
  have hz_abs_zero : |z₂| = 0 := by omega
  exact abs_eq_zero.mp hz_abs_zero

end HelperLemmas

theorem lattice_coset_single_progression_collapse
    (A J X Δ v11 v12 v21 v22 : ℤ) (hA : 0 < A)
    (hDet : v11 * v22 - v12 * v21 = A)
    (hB1 : A ∣ (v11 - J * v12)) (hB2 : A ∣ (v21 - J * v22))
    (hCollapse : X * |v12| + Δ * |v11| < A)
    (x δ : ℤ) (hx : |x| ≤ X) (hδ : |δ| ≤ Δ) (hMod : A ∣ (x - J * δ)) :
    ∃ z₁ : ℤ,
      x = z₁ * v11 ∧
      δ = z₁ * v12 ∧
      |z₁| * A ≤ X * |v22| + Δ * |v21| := by
  obtain ⟨hId1, hId2⟩ := L1_cramer_identities A v11 v12 v21 v22 x δ hDet
  obtain ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ := L2_cramer_integrality A J v11 v12 v21 v22 x δ hB1 hB2 hMod
  obtain ⟨hBnd1, hBnd2⟩ := L3_cramer_abs_bounds X Δ v11 v12 v21 v22 x δ hx hδ
  have hz₂_lt : |A * z₂| < A := by
    rw [← hz₂]
    exact lt_of_le_of_lt hBnd2 hCollapse
  have hz₂_zero : z₂ = 0 := L4_zero_strip_kill A z₂ hA hz₂_lt
  have hN2_zero : δ * v11 - x * v12 = 0 := by rw [hz₂, hz₂_zero, mul_zero]
  refine ⟨z₁, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hA.ne'
    calc A * x
      _ = (x * v22 - δ * v21) * v11 + (δ * v11 - x * v12) * v21 := hId1.symm
      _ = (A * z₁) * v11 + 0 * v21 := by rw [hz₁, hN2_zero]
      _ = A * (z₁ * v11) := by ring
  · apply mul_left_cancel₀ hA.ne'
    calc A * δ
      _ = (x * v22 - δ * v21) * v12 + (δ * v11 - x * v12) * v22 := hId2.symm
      _ = (A * z₁) * v12 + 0 * v22 := by rw [hz₁, hN2_zero]
      _ = A * (z₁ * v12) := by ring
  · calc |z₁| * A
      _ = |A| * |z₁| := by rw [mul_comm, abs_of_pos hA]
      _ = |A * z₁| := (abs_mul A z₁).symm
      _ = |x * v22 - δ * v21| := by rw [← hz₁]
      _ ≤ X * |v22| + Δ * |v21| := hBnd1

theorem mutant_M3_relaxed_le_is_false :
    ¬ (∀ (A J X Δ v11 v12 v21 v22 : ℤ), 0 < A →
        v11 * v22 - v12 * v21 = A →
        A ∣ (v11 - J * v12) → A ∣ (v21 - J * v22) →
        X * |v12| + Δ * |v11| ≤ A →
        ∀ (x δ : ℤ), |x| ≤ X → |δ| ≤ Δ → A ∣ (x - J * δ) →
        ∃ z₁ : ℤ, x = z₁ * v11) := by
  intro hMut
  obtain ⟨z₁, hz₁⟩ := hMut 10 3 1 3 3 1 (-1) 3
    (by decide) (by decide) ⟨0, by decide⟩ ⟨-1, by decide⟩ (by decide)
    (-1) 3 (by decide) (by decide) ⟨-1, by decide⟩
  omega

end CarbonLatticeCosetCollapse
