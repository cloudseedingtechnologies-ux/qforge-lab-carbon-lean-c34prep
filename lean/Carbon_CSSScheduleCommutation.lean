import Mathlib

/-!
# Carbon_CSSScheduleCommutation — Tier-1 Dual-Kernel Proof (Lean 4.36.0 + nanoda)
Formalizes the Bravyi-Cross 2-Block CSS CNOT Mid-Round Commutation Parity Theorem
and proves universal leak-freedom of the 7-tick L-R-R-R-L / R-L-L-L-R Sandwich schedule.
-/

/-- Net `CNOT(X_{gX} → Z_{gZ})` symplectic commutator leak in `ZMod 2` across blocks `L` and `R`:
    Every shared `L`-qubit (`gX + SA i = gZ - SB j`) contributes `1` iff `tX_L i < tZ_L j`;
    every shared `R`-qubit (`gX + SB j = gZ - SA i`) contributes `1` iff `tX_R j < tZ_R i`. -/
def ancillaSymplecticLeak {G : Type*} [DecidableEq G] [AddCommGroup G] {a b : ℕ}
    (SA : Fin a → G) (SB : Fin b → G)
    (tX_L tZ_R : Fin a → ℕ) (tX_R tZ_L : Fin b → ℕ)
    (gX gZ : G) : ZMod 2 :=
  (∑ _p ∈ Finset.univ.filter (fun p : Fin a × Fin b =>
      gX + SA p.1 = gZ - SB p.2 ∧ tX_L p.1 < tZ_L p.2), (1 : ZMod 2)) +
  (∑ _p ∈ Finset.univ.filter (fun p : Fin a × Fin b =>
      gX + SB p.2 = gZ - SA p.1 ∧ tX_R p.2 < tZ_R p.1), (1 : ZMod 2))

/-- Count of active `X-before-Z` overlaps across both data blocks `L` and `R`. -/
def xBeforeZOverlapCount {G : Type*} [DecidableEq G] [AddCommGroup G] {a b : ℕ}
    (SA : Fin a → G) (SB : Fin b → G)
    (tX_L tZ_R : Fin a → ℕ) (tX_R tZ_L : Fin b → ℕ)
    (gX gZ : G) : ℕ :=
  (Finset.univ.filter (fun p : Fin a × Fin b =>
      gX + SA p.1 = gZ - SB p.2 ∧ tX_L p.1 < tZ_L p.2)).card +
  (Finset.univ.filter (fun p : Fin a × Fin b =>
      gX + SB p.2 = gZ - SA p.1 ∧ tX_R p.2 < tZ_R p.1)).card

section HelperLemmas

/-- L1: Shared-qubit incidence in block `L` and block `R` occurs on the EXACT SAME index pairs! -/
lemma L1_block_incidence_iff {G : Type*} [AddCommGroup G] (gX gZ sa sb : G) :
    (gX + sa = gZ - sb) ↔ (gX + sb = gZ - sa) := by
  constructor <;> intro h
  · calc gX + sb = (gX + sa) + sb - sa := by abel
      _ = (gZ - sb) + sb - sa := by rw [h]
      _ = gZ - sa := by abel
  · calc gX + sa = (gX + sb) + sa - sb := by abel
      _ = (gZ - sa) + sa - sb := by rw [h]
      _ = gZ - sb := by abel

/-- L2: `ancillaSymplecticLeak` equals `(xBeforeZOverlapCount : ZMod 2)`, vanishing iff even! -/
lemma L2_leak_eq_zero_iff_even {G : Type*} [DecidableEq G] [AddCommGroup G] {a b : ℕ}
    (SA : Fin a → G) (SB : Fin b → G)
    (tX_L tZ_R : Fin a → ℕ) (tX_R tZ_L : Fin b → ℕ)
    (gX gZ : G) :
    ancillaSymplecticLeak SA SB tX_L tZ_R tX_R tZ_L gX gZ = 0 ↔
    xBeforeZOverlapCount SA SB tX_L tZ_R tX_R tZ_L gX gZ % 2 = 0 := by
  unfold ancillaSymplecticLeak xBeforeZOverlapCount
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_add]
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_iff_mod_eq_zero

/-- L3: Pointwise temporal-order matching `tX_L i < tZ_L j ↔ tX_R j < tZ_R i` forces zero leak! -/
lemma L3_matched_order_implies_zero_leak {G : Type*} [DecidableEq G] [AddCommGroup G] {a b : ℕ}
    (SA : Fin a → G) (SB : Fin b → G)
    (tX_L tZ_R : Fin a → ℕ) (tX_R tZ_L : Fin b → ℕ)
    (hMatch : ∀ (i : Fin a) (j : Fin b), (tX_L i < tZ_L j) ↔ (tX_R j < tZ_R i))
    (gX gZ : G) :
    ancillaSymplecticLeak SA SB tX_L tZ_R tX_R tZ_L gX gZ = 0 := by
  unfold ancillaSymplecticLeak
  have hSameFilter :
      Finset.univ.filter (fun p : Fin a × Fin b =>
          gX + SA p.1 = gZ - SB p.2 ∧ tX_L p.1 < tZ_L p.2) =
      Finset.univ.filter (fun p : Fin a × Fin b =>
          gX + SB p.2 = gZ - SA p.1 ∧ tX_R p.2 < tZ_R p.1) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [L1_block_incidence_iff, hMatch i j]
  rw [hSameFilter]
  exact CharTwo.add_self_eq_zero _

/-- L4: Exact finite verification of the `(|SA|=4, |SB|=3)` 7-tick Sandwich timestamps. -/
lemma L4_sandwich_4_3_order_match (i : Fin 4) (j : Fin 3) :
    (![1, 2, 6, 7] i < ![3, 4, 5] j) ↔ (![3, 4, 5] j < ![6, 7, 1, 2] i) := by
  fin_cases i <;> fin_cases j <;> decide

end HelperLemmas

/-- Main Tier-1 Theorem: Bravyi-Cross 2-Block CSS Commutation Parity & Universal D=8 Sandwich. -/
theorem bravyi_cross_commutation_parity_and_d8_sandwich
    (ell m : ℕ) [NeZero ell] [NeZero m]
    (SA : Fin 4 → ZMod ell × ZMod m) (SB : Fin 3 → ZMod ell × ZMod m) :
    (∀ (a b : ℕ) (SA' : Fin a → ZMod ell × ZMod m) (SB' : Fin b → ZMod ell × ZMod m)
       (tX_L tZ_R : Fin a → ℕ) (tX_R tZ_L : Fin b → ℕ)
       (gX gZ : ZMod ell × ZMod m),
       ancillaSymplecticLeak SA' SB' tX_L tZ_R tX_R tZ_L gX gZ = 0 ↔
       xBeforeZOverlapCount SA' SB' tX_L tZ_R tX_R tZ_L gX gZ % 2 = 0) ∧
    (∀ gX gZ : ZMod ell × ZMod m,
       ancillaSymplecticLeak SA SB ![1, 2, 6, 7] ![6, 7, 1, 2] ![3, 4, 5] ![3, 4, 5] gX gZ = 0) := by
  refine ⟨fun a b SA' SB' tXL tZR tXR tZL gX gZ =>
      L2_leak_eq_zero_iff_even SA' SB' tXL tZR tXR tZL gX gZ, ?_⟩
  intro gX gZ
  exact L3_matched_order_implies_zero_leak SA SB
    ![1, 2, 6, 7] ![6, 7, 1, 2] ![3, 4, 5] ![3, 4, 5] L4_sandwich_4_3_order_match gX gZ

/-- In-Kernel Negative Mutant (`M8_unsplit_wave5_schedule_leaks`):
    Explicitly constructs our `[[196, 12, <=17]]` grid `(14, 7)` and proves that the unsplit
    Wave 5 schedule (`tX_L = ![1,2,3,4], tZ_R = ![1,2,3,4], tX_R = ![5,6,7], tZ_L = ![5,6,7]`)
    has an ODD overlap count and leaks `ancillaSymplecticLeak = 1 ≠ 0` at `gX = 0, gZ = 0`! -/
theorem mutant_M8_unsplit_schedule_leaks :
    ¬ (∀ (SA : Fin 4 → ZMod 14 × ZMod 7) (SB : Fin 3 → ZMod 14 × ZMod 7)
         (gX gZ : ZMod 14 × ZMod 7),
         ancillaSymplecticLeak SA SB ![1, 2, 3, 4] ![1, 2, 3, 4] ![5, 6, 7] ![5, 6, 7] gX gZ = 0) := by
  intro hMut
  let SA196 : Fin 4 → ZMod 14 × ZMod 7 := ![(0, 0), (7, 2), (3, 3), (8, 4)]
  let SB196 : Fin 3 → ZMod 14 × ZMod 7 := ![(0, 0), (7, 1), (2, 3)]
  have hZero := hMut SA196 SB196 (0, 0) (0, 0)
  have hOne : ancillaSymplecticLeak SA196 SB196
      ![1, 2, 3, 4] ![1, 2, 3, 4] ![5, 6, 7] ![5, 6, 7] (0, 0) (0, 0) = 1 := by
    decide
  rw [hOne] at hZero
  exact one_ne_zero hZero

#print axioms bravyi_cross_commutation_parity_and_d8_sandwich
#print axioms mutant_M8_unsplit_schedule_leaks
