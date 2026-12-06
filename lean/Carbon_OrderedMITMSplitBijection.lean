import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Carbon Proof #18: Exact Ordered `a + b` MITM Split Bijection Soundness

Certifies the combinatorial soundness of the Ordered `5 + 5` MITM split (`i_4 < i_5`)
used in `c35_z7sq_294_exact_d20.cpp` to settle `Z7sq_k18_antiAlign_#1 [[294, 18, 20]]`
to exact distance `d_Z = d_X = 20` with zero DRAT:
  - Every `S : Finset ℕ` of cardinality `a + b` admits a **unique** decomposition
    `S = L ∪ R` with `L.card = a`, `R.card = b`, and `∀ x ∈ L, ∀ y ∈ R, x < y`.
  - Existence guarantees **zero missed subsets**; uniqueness guarantees **zero duplicates**.
  - `mutant_M18_drop_order_breaks_uniqueness` proves that dropping the ordering constraint
    `∀ x ∈ L, ∀ y ∈ R, x < y` breaks uniqueness (`S = {0, 1}, a = 1, b = 1`).
-/

namespace CarbonOrderedMITMSplit

/-- Exact ordered `(a, b)` split predicate on a finite subset of `ℕ`. -/
def IsOrderedSplit (S : Finset ℕ) (a b : ℕ) (p : Finset ℕ × Finset ℕ) : Prop :=
  p.1 ∪ p.2 = S ∧ p.1.card = a ∧ p.2.card = b ∧ ∀ x ∈ p.1, ∀ y ∈ p.2, x < y

/-- Any ordered split is automatically disjoint. -/
theorem ordered_split_disjoint {S : Finset ℕ} {a b : ℕ} {L R : Finset ℕ}
    (h : IsOrderedSplit S a b (L, R)) : Disjoint L R := by
  rw [Finset.disjoint_left]
  intro x hxL hxR
  exact Nat.lt_irrefl x (h.2.2.2 x hxL x hxR)

/-- **Main Theorem (Ordered `a + b` MITM Split Bijection Soundness):**
Every `S : Finset ℕ` with `S.card = a + b` has a unique ordered split `(L, R)` of sizes `(a, b)`. -/
theorem ordered_mitm_split_exists_unique (S : Finset ℕ) (a b : ℕ) (hcard : S.card = a + b) :
    ∃! p : Finset ℕ × Finset ℕ, IsOrderedSplit S a b p := by
  let f : Fin (a + b) ↪o ℕ := S.orderEmbOfFin hcard
  let L0 : Finset ℕ := Finset.univ.map ((Fin.castAddEmb b).trans f.toEmbedding)
  let R0 : Finset ℕ := Finset.univ.map ((Fin.natAddEmb a).trans f.toEmbedding)
  have hL0 : IsOrderedSplit S a b (L0, R0) := by
    refine ⟨?_, by simp [L0], by simp [R0], ?_⟩
    · ext x
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.trans_apply, L0, R0]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · exact S.orderEmbOfFin_mem hcard (Fin.castAddEmb b i)
        · exact S.orderEmbOfFin_mem hcard (Fin.natAddEmb a j)
      · intro hx
        have hmem : x ∈ Set.range f := by
          rw [Finset.range_orderEmbOfFin S hcard]
          exact hx
        rcases hmem with ⟨k, rfl⟩
        by_cases hk : k.val < a
        · left
          refine ⟨⟨k.val, hk⟩, ?_⟩
          exact congrArg f (Fin.ext rfl)
        · right
          refine ⟨⟨k.val - a, by omega⟩, ?_⟩
          exact congrArg f (Fin.ext (by simp only [Fin.natAddEmb_apply, Fin.val_natAdd]; omega))
    · intro x hx y hy
      simp only [Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.trans_apply, L0, R0] at hx hy
      rcases hx with ⟨i, rfl⟩
      rcases hy with ⟨j, rfl⟩
      apply f.strictMono
      show (Fin.castAddEmb b i).val < (Fin.natAddEmb a j).val
      simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.natAddEmb_apply, Fin.val_natAdd]
      omega
  refine ⟨(L0, R0), hL0, ?_⟩
  rintro ⟨L, R⟩ hLR
  have hLeq : L = L0 := by
    by_contra hne
    have hnot1 : ¬ L ⊆ L0 := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hLR.2.1, hL0.2.1]))
    have hnot2 : ¬ L0 ⊆ L := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hL0.2.1, hLR.2.1])).symm
    rcases Finset.not_subset.mp hnot1 with ⟨x, hxL, hxNotL0⟩
    rcases Finset.not_subset.mp hnot2 with ⟨y, hyL0, hyNotL⟩
    have hxS : x ∈ S := hLR.1 ▸ Finset.mem_union_left R hxL
    have hxR0 : x ∈ R0 := (Finset.mem_union.mp (hL0.1.symm ▸ hxS)).resolve_left hxNotL0
    have hyS : y ∈ S := hL0.1 ▸ Finset.mem_union_left R0 hyL0
    have hyR : y ∈ R := (Finset.mem_union.mp (hLR.1.symm ▸ hyS)).resolve_left hyNotL
    have hxy : x < y := hLR.2.2.2 x hxL y hyR
    have hyx : y < x := hL0.2.2.2 y hyL0 x hxR0
    omega
  have hReq : R = R0 := by
    have hD1 : Disjoint L R := ordered_split_disjoint hLR
    have hD0 : Disjoint L0 R0 := ordered_split_disjoint hL0
    ext z
    constructor
    · intro hzR
      have hzS : z ∈ S := hLR.1 ▸ Finset.mem_union_right L hzR
      have hzNotL0 : z ∉ L0 := hLeq ▸ (Finset.disjoint_right.mp hD1 hzR)
      exact (Finset.mem_union.mp (hL0.1.symm ▸ hzS)).resolve_left hzNotL0
    · intro hzR0
      have hzS : z ∈ S := hL0.1 ▸ Finset.mem_union_right L0 hzR0
      have hzNotL : z ∉ L := hLeq.symm ▸ (Finset.disjoint_right.mp hD0 hzR0)
      exact (Finset.mem_union.mp (hLR.1.symm ▸ hzS)).resolve_left hzNotL
  exact Prod.ext hLeq hReq

/-- **Mandatory Negative Mutant M18:** Dropping the ordering condition `∀ x ∈ L, ∀ y ∈ R, x < y`
breaks uniqueness of `(a, b)` splits (`S = {0, 1}, a = 1, b = 1` admits two distinct splits). -/
theorem mutant_M18_drop_order_breaks_uniqueness :
    ∃ (S : Finset ℕ) (a b : ℕ), S.card = a + b ∧
      ∃ (p₁ p₂ : Finset ℕ × Finset ℕ), p₁ ≠ p₂ ∧
        (p₁.1 ∪ p₁.2 = S ∧ p₁.1.card = a ∧ p₁.2.card = b) ∧
        (p₂.1 ∪ p₂.2 = S ∧ p₂.1.card = a ∧ p₂.2.card = b) := by
  refine ⟨({0, 1} : Finset ℕ), 1, 1, by decide, ({0}, {1}), ({1}, {0}), by decide, by decide, by decide⟩

#print axioms ordered_mitm_split_exists_unique
#print axioms mutant_M18_drop_order_breaks_uniqueness

end CarbonOrderedMITMSplit
