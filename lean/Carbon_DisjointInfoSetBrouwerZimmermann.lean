import Mathlib

/-!
# Carbon_DisjointInfoSetBrouwerZimmermann — Tier-1 Dual-Kernel Proof #17 (Lean 4.36.0 + nanoda_bin)
Machine-certifies the Disjoint-Information-Set Brouwer–Zimmermann Lower-Bound & Pigeonhole Theorem
powering QForge's `8.8s` zero-DRAT certification of `[[294, 18]]`:
For `m` pairwise-disjoint `Finset`s `I : Fin m → Finset α` and any `E : Finset α`:
1. `(∀ j : Fin m, t + 1 ≤ (E ∩ I j).card) → m * (t + 1) ≤ E.card`, and
2. `E.card < m * (t + 1) → ∃ j : Fin m, (E ∩ I j).card ≤ t`.
Includes mandatory in-kernel `mutant_M17` proving that dropping pairwise-disjointness FAILS
at `m = 2, t = 1, I 0 = {0, 1}, I 1 = {0, 1}, E = {0, 1}`!
-/

section HelperLemmas

/-- L1: Sum of slice cardinalities across `m` pairwise-disjoint `Finset`s is at most `E.card`. -/
lemma L1_sum_inter_card_le_of_disjoint {α : Type*} [DecidableEq α] {m : ℕ}
    (I : Fin m → Finset α)
    (hDisj : ∀ i j : Fin m, i ≠ j → Disjoint (I i) (I j))
    (E : Finset α) :
    (∑ j : Fin m, (E ∩ I j).card) ≤ E.card := by
  have hInterDisj :
      ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (fun j : Fin m => E ∩ I j) := by
    intro i _ j _ hij
    exact (hDisj i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
  have hCardUnion :
      (Finset.univ.biUnion (fun j : Fin m => E ∩ I j)).card =
        ∑ j : Fin m, (E ∩ I j).card :=
    Finset.card_biUnion hInterDisj
  have hSubE : Finset.univ.biUnion (fun j : Fin m => E ∩ I j) ⊆ E :=
    Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_left)
  rw [← hCardUnion]
  exact Finset.card_le_card hSubE

/-- L2: Uniform slice lower bound `t + 1 ≤ (E ∩ I j).card` forces `m * (t + 1) ≤ E.card`. -/
lemma L2_mul_le_card_of_slice_lower {α : Type*} [DecidableEq α] {m t : ℕ}
    (I : Fin m → Finset α)
    (hDisj : ∀ i j : Fin m, i ≠ j → Disjoint (I i) (I j))
    (E : Finset α)
    (hSlice : ∀ j : Fin m, t + 1 ≤ (E ∩ I j).card) :
    m * (t + 1) ≤ E.card := by
  have hSumLower : m * (t + 1) ≤ ∑ j : Fin m, (E ∩ I j).card := by
    have hConst : (∑ _j : Fin m, (t + 1)) = m * (t + 1) := by
      simp [Finset.sum_const]
    rw [← hConst]
    exact Finset.sum_le_sum (fun j _ => hSlice j)
  exact le_trans hSumLower (L1_sum_inter_card_le_of_disjoint I hDisj E)

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy this exact theorem signature! -/
theorem disjoint_infoset_brouwer_zimmermann
    {α : Type*} [DecidableEq α] (m t : ℕ)
    (I : Fin m → Finset α)
    (hDisj : ∀ i j : Fin m, i ≠ j → Disjoint (I i) (I j))
    (E : Finset α) :
    ((∀ j : Fin m, t + 1 ≤ (E ∩ I j).card) → m * (t + 1) ≤ E.card) ∧
    (E.card < m * (t + 1) → ∃ j : Fin m, (E ∩ I j).card ≤ t) := by
  refine ⟨fun hSlice => L2_mul_le_card_of_slice_lower I hDisj E hSlice, ?_⟩
  intro hLt
  by_contra hNo
  have hSlice : ∀ j : Fin m, t + 1 ≤ (E ∩ I j).card := by
    intro j
    by_contra hLe
    exact hNo ⟨j, by omega⟩
  have hGe : m * (t + 1) ≤ E.card := L2_mul_le_card_of_slice_lower I hDisj E hSlice
  omega

/-- Mandatory In-Kernel Non-Vacuity Mutant (`M17`):
    Dropping pairwise-disjointness FAILS at `m = 2, t = 1, I 0 = {0, 1}, I 1 = {0, 1}, E = {0, 1}`:
    every slice has card `2 ≥ 1 + 1`, yet `E.card = 2 < 2 * (1 + 1) = 4`! -/
theorem mutant_M17_drop_disjoint_fails :
    ¬ (∀ (I : Fin 2 → Finset ℕ) (E : Finset ℕ),
        (∀ j : Fin 2, 1 + 1 ≤ (E ∩ I j).card) → 2 * (1 + 1) ≤ E.card) := by
  intro hMut
  let S : Finset ℕ := {0, 1}
  have hLow : ∀ j : Fin 2, 1 + 1 ≤ (S ∩ S).card := by
    intro _
    decide
  have hBad := hMut (fun _ => S) S hLow
  revert hBad
  decide

#print axioms disjoint_infoset_brouwer_zimmermann
#print axioms mutant_M17_drop_disjoint_fails
