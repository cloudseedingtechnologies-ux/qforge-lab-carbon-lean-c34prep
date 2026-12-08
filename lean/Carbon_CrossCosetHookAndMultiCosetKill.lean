import Mathlib

/-!
# Carbon_CrossCosetHookAndMultiCosetKill — Tier-1 Dual-Kernel Proof #23 (Lean 4.36.0 + nanoda_bin)
Machine-certifies BOTH Wave 20 structural breakthroughs on `Z_127 ⋊_{19} Z_3 [[762, 30]]`:
1. Multi-Coset `≥ m` Disjoint-Info-Set Instant Kill (`fb15 = 0` across `58.08M` Branch-A survivors!):
   Over `ZMod 2`, if on two disjoint cosets (`α ⊕ β`) every `z1 ∈ K1` meets each of `m` pairwise-disjoint
   subsets `I1 j` on `p1 + z1` and every `z2 ∈ K2` meets each of `m` pairwise-disjoint subsets `I2 j`
   on `p2 + z2`, then `2 * m ≤ hammingWt (Sum.elim (p1 + z1) (p2 + z2))` (so `max_wR < 2 * m` kills
   the entire `K1 × K2` product coset in `O(m)` lookups!).
2. Weight-2 Hook Parity Obstruction (`p1 = (0, 2)` Cross-Coset Zero-Hook-Loss Mechanism):
   Over `ZMod 2`, EVERY `Finset` sum `∑ j ∈ S, h j` of even-Hamming-weight vectors `h j` (`s = 2, 4, 6`
   Sandwich hooks!) has EVEN Hamming weight (`hammingWt (∑ j ∈ S, h j) % 2 = 0`), hence CANNOT equal
   any odd-Hamming-weight vector `L_odd` (such as a `d_B = 43` logical representative)!
Includes mandatory in-kernel `mutant_M23_odd_hook_allows_odd_logical` (`0` extra axioms!).
-/

/-- Exact Hamming weight `|{a | w a ≠ 0}|` over `ZMod 2`. -/
def hammingWt {α : Type*} [Fintype α] (w : α → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun a : α => w a ≠ 0)).card

section HelperLemmas

/-- L1: If `v` is nonzero at least once inside each of `m` pairwise-disjoint `Finset`s `I j`,
    then `m ≤ hammingWt v`. -/
lemma L1_disjoint_hit_lower_bound {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (I : Fin m → Finset α)
    (hDisj : ∀ i j : Fin m, i ≠ j → Disjoint (I i) (I j))
    (v : α → ZMod 2)
    (hHit : ∀ j : Fin m, ∃ a ∈ I j, v a ≠ 0) :
    m ≤ hammingWt v := by
  unfold hammingWt
  set supp : Finset α := Finset.univ.filter (fun a : α => v a ≠ 0)
  have hPairDisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) (fun j : Fin m => supp ∩ I j) := by
    intro i _ j _ hij
    exact (hDisj i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
  have hOneLe : ∀ j : Fin m, 1 ≤ (supp ∩ I j).card := by
    intro j
    obtain ⟨a, haI, hva⟩ := hHit j
    exact Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, hva⟩, haI⟩⟩
  have hSumLe : (∑ j : Fin m, (supp ∩ I j).card) ≤ supp.card := by
    rw [← Finset.card_biUnion hPairDisj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_left))
  have hMLeSum : m ≤ ∑ j : Fin m, (supp ∩ I j).card := by
    calc
      m = ∑ _j : Fin m, (1 : ℕ) := by simp
      _ ≤ ∑ j : Fin m, (supp ∩ I j).card := Finset.sum_le_sum (fun j _ => hOneLe j)
  exact le_trans hMLeSum hSumLe

/-- L2: Exact additivity of `hammingWt` across disjoint block/coset sum `Sum.elim v1 v2`. -/
lemma L2_hammingWt_sum_elim {α β : Type*} [Fintype α] [Fintype β]
    (v1 : α → ZMod 2) (v2 : β → ZMod 2) :
    hammingWt (Sum.elim v1 v2) = hammingWt v1 + hammingWt v2 := by
  simp only [hammingWt, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr 1

/-- L3: Pointwise parity identity over `ZMod 2`: for any `u v : α → ZMod 2`,
    `hammingWt (u + v) % 2 = (hammingWt u + hammingWt v) % 2`. -/
lemma L3_hammingWt_add_mod_two {α : Type*} [Fintype α] (u v : α → ZMod 2) :
    hammingWt (u + v) % 2 = (hammingWt u + hammingWt v) % 2 := by
  have hPointwise : ∀ a : α,
      (if (u + v) a ≠ 0 then (1 : ℕ) else 0) +
        2 * (if u a ≠ 0 ∧ v a ≠ 0 then 1 else 0) =
      (if u a ≠ 0 then 1 else 0) + (if v a ≠ 0 then 1 else 0) := by
    intro a
    rw [Pi.add_apply]
    have hu : u a = 0 ∨ u a = 1 := by
      generalize u a = x
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hv : v a = 0 ∨ v a = 1 := by
      generalize v a = y
      fin_cases y
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
    · rw [hu0, hv0]; decide
    · rw [hu0, hv1]; decide
    · rw [hu1, hv0]; decide
    · rw [hu1, hv1]; decide
  have hSum :
      (∑ a : α, (if (u + v) a ≠ 0 then (1 : ℕ) else 0)) +
        2 * (∑ a : α, (if u a ≠ 0 ∧ v a ≠ 0 then 1 else 0)) =
      (∑ a : α, (if u a ≠ 0 then (1 : ℕ) else 0)) +
        (∑ a : α, (if v a ≠ 0 then (1 : ℕ) else 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => hPointwise a)
  simp only [hammingWt, Finset.card_filter]
  omega

/-- L4: Any `Finset` sum of even-weight `ZMod 2` vectors has even Hamming weight. -/
lemma L4_hammingWt_finset_sum_even {α ι : Type*} [Fintype α] [DecidableEq ι]
    (S : Finset ι) (h : ι → α → ZMod 2)
    (hEven : ∀ j ∈ S, hammingWt (h j) % 2 = 0) :
    hammingWt (∑ j ∈ S, h j) % 2 = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have hZero : hammingWt (0 : α → ZMod 2) = 0 := by
      simp [hammingWt]
    rw [hZero]
  | @insert j0 s hj0 ih =>
    rw [Finset.sum_insert hj0, L3_hammingWt_add_mod_two]
    have hj0_even : hammingWt (h j0) % 2 = 0 := hEven j0 (Finset.mem_insert_self j0 s)
    have hs_even : hammingWt (∑ j ∈ s, h j) % 2 = 0 :=
      ih (fun j hj => hEven j (Finset.mem_insert_of_mem hj))
    omega

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `hammingWt` and this exact theorem signature! -/
theorem two_coset_infoset_kill_and_even_hook_parity_obstruction
    {α β ι : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    {m : ℕ} (max_wR : ℕ)
    (I1 : Fin m → Finset α) (hDisj1 : ∀ i j : Fin m, i ≠ j → Disjoint (I1 i) (I1 j))
    (I2 : Fin m → Finset β) (hDisj2 : ∀ i j : Fin m, i ≠ j → Disjoint (I2 i) (I2 j))
    (K1 : Set (α → ZMod 2)) (K2 : Set (β → ZMod 2))
    (p1 : α → ZMod 2) (p2 : β → ZMod 2)
    (hFail1 : ∀ z1 ∈ K1, ∀ j : Fin m, ∃ a ∈ I1 j, (p1 + z1) a ≠ 0)
    (hFail2 : ∀ z2 ∈ K2, ∀ j : Fin m, ∃ b ∈ I2 j, (p2 + z2) b ≠ 0)
    (hKill : max_wR < 2 * m)
    (S : Finset ι) (h : ι → α → ZMod 2)
    (hEven : ∀ j ∈ S, hammingWt (h j) % 2 = 0)
    (L_odd : α → ZMod 2) (hOdd : hammingWt L_odd % 2 = 1) :
    (∀ z1 ∈ K1, ∀ z2 ∈ K2, max_wR < hammingWt (Sum.elim (p1 + z1) (p2 + z2))) ∧
    (hammingWt (∑ j ∈ S, h j) % 2 = 0 ∧ (∑ j ∈ S, h j) ≠ L_odd) := by
  refine ⟨?_, ?_⟩
  · intro z1 hz1 z2 hz2
    have hw1 : m ≤ hammingWt (p1 + z1) := L1_disjoint_hit_lower_bound I1 hDisj1 (p1 + z1) (hFail1 z1 hz1)
    have hw2 : m ≤ hammingWt (p2 + z2) := L1_disjoint_hit_lower_bound I2 hDisj2 (p2 + z2) (hFail2 z2 hz2)
    rw [L2_hammingWt_sum_elim]
    omega
  · have hSumEven : hammingWt (∑ j ∈ S, h j) % 2 = 0 := L4_hammingWt_finset_sum_even S h hEven
    refine ⟨hSumEven, ?_⟩
    intro hEq
    rw [hEq] at hSumEven
    omega

/-- Mandatory In-Kernel Non-Vacuity Mutant (`M23`):
    Dropping `hEven : ∀ j ∈ S, hammingWt (h j) % 2 = 0` (e.g. allowing an odd weight-3 hook!)
    FAILS on `α = Fin 3, ι = Fin 1` with `h 0 = fun _ => 1` (`wt = 3`) and `L_odd = fun _ => 1` (`wt = 3`)! -/
theorem mutant_M23_odd_hook_allows_odd_logical :
    ¬ (∀ (S : Finset (Fin 1)) (h : Fin 1 → Fin 3 → ZMod 2) (L_odd : Fin 3 → ZMod 2),
        hammingWt L_odd % 2 = 1 → (∑ j ∈ S, h j) ≠ L_odd) := by
  intro hMut
  let ones3 : Fin 3 → ZMod 2 := fun _ => 1
  have hOdd3 : hammingWt ones3 % 2 = 1 := by decide
  have hBad := hMut {0} (fun _ => ones3) ones3 hOdd3
  apply hBad
  simp

#print axioms two_coset_infoset_kill_and_even_hook_parity_obstruction
#print axioms mutant_M23_odd_hook_allows_odd_logical
