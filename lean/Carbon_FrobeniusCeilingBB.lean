import Mathlib

open scoped Matrix

/-!
# Carbon_FrobeniusCeilingBB — Tier-1 Dual-Kernel Proof (Lean 4.36.0 + nanoda)
Proves that whenever `B = shift(u) * A^2` in `GF(2)[G]`, the explicit non-zero vector
`v = (g ↦ A (-g - u), δ_0)` satisfies `(bbHX A B).mulVec v = 0` and `hammingWt v = hammingWt A + 1`
(forcing a weight `≤ 4` kernel vector for every weight-3 polynomial `A`!).
-/

def groupCirculant {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (f : G → ZMod 2) : Matrix G G (ZMod 2) :=
  Matrix.of (fun g h => f (h - g))

def bbHX {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A B : G → ZMod 2) : Matrix G (G ⊕ G) (ZMod 2) :=
  Matrix.of (fun g col => Sum.elim (groupCirculant A g) (groupCirculant B g) col)

def hammingWt {I : Type*} [Fintype I] [DecidableEq I] (v : I → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def frobSyzygyVec {G : Type*} [DecidableEq G] [AddCommGroup G]
    (A : G → ZMod 2) (u : G) : (G ⊕ G) → ZMod 2 :=
  Sum.elim (fun g => A (-g - u)) (fun g => if g = 0 then 1 else 0)

section HelperLemmas

lemma L1_frobSyzygy_ne_zero {G : Type*} [DecidableEq G] [AddCommGroup G]
    (A : G → ZMod 2) (u : G) :
    frobSyzygyVec A u ≠ 0 := by
  intro hZero
  have h0 : frobSyzygyVec A u (Sum.inr 0) = 0 := congrFun hZero (Sum.inr 0)
  simp [frobSyzygyVec] at h0

lemma L2_frobSyzygy_in_ker {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A B : G → ZMod 2) (u : G)
    (hFrob : groupCirculant B =
      groupCirculant (fun x => if x = u then 1 else 0) * (groupCirculant A * groupCirculant A)) :
    Matrix.mulVec (bbHX A B) (frobSyzygyVec A u) = 0 := by
  ext g
  simp only [Matrix.mulVec, dotProduct, bbHX, frobSyzygyVec, Matrix.of_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  have hRight : (∑ x : G, groupCirculant B g x * (if x = 0 then (1 : ZMod 2) else 0)) =
      groupCirculant B g 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x _ hx0; simp [hx0]
    · intro h0; exact absurd (Finset.mem_univ (0 : G)) h0
  have hB_g0 : groupCirculant B g 0 =
      ∑ y : G, A (y - (g + u)) * A (-y) := by
    rw [hFrob]
    simp only [Matrix.mul_apply, groupCirculant, Matrix.of_apply]
    rw [Finset.sum_eq_single (g + u)]
    · have hsub : (g + u) - g = u := by abel
      simp only [hsub, ↓reduceIte, one_mul]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have h0y : (0 : G) - y = -y := by abel
      rw [h0y]
    · intro z _ hz
      have hne : z - g ≠ u := by
        intro hEq
        apply hz
        calc z = (z - g) + g := by abel
          _ = u + g := by rw [hEq]
          _ = g + u := by abel
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ (g + u)) hmem
  have hLeft : (∑ x : G, groupCirculant A g x * A (-x - u)) =
      ∑ y : G, A (y - (g + u)) * A (-y) := by
    simp only [groupCirculant, Matrix.of_apply]
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun x => ?_)
    change A (x - g) * A (-x - u) = A ((x + u) - (g + u)) * A (-(x + u))
    have h1 : x - g = (x + u) - (g + u) := by abel
    have h2 : -x - u = -(x + u) := by abel
    rw [h1, h2]
  rw [hRight, hLeft, hB_g0]
  exact CharTwo.add_self_eq_zero _

lemma L3_frobSyzygy_exact_weight {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A : G → ZMod 2) (u : G) :
    hammingWt (frobSyzygyVec A u) = hammingWt A + 1 := by
  unfold hammingWt frobSyzygyVec
  have hSplit :
      (Finset.univ.filter (fun i : G ⊕ G =>
        Sum.elim (fun g => A (-g - u)) (fun g => if g = 0 then (1 : ZMod 2) else 0) i ≠ 0)).card =
      (Finset.univ.filter (fun g : G => A (-g - u) ≠ 0)).card +
      (Finset.univ.filter (fun g : G => (if g = 0 then (1 : ZMod 2) else 0) ≠ 0)).card := by
    rw [← Finset.card_disjSum]
    refine Finset.card_bij (fun i _ => i) (fun i hi => ?_) (fun _ _ _ _ h => h) (fun i hi => ⟨i, ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases i with
      | inl g =>
        simp only [Sum.elim_inl] at hi
        simp [Finset.mem_disjSum, hi]
      | inr g =>
        simp only [Sum.elim_inr] at hi
        by_cases hg : g = 0 <;> simp [Finset.mem_disjSum, hg] at hi ⊢
    · simp only [Finset.mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩ <;> simp [hg]
  have hLeftCard :
      (Finset.univ.filter (fun g : G => A (-g - u) ≠ 0)).card =
      (Finset.univ.filter (fun g : G => A g ≠ 0)).card := by
    refine Finset.card_bij (fun g _ => -g - u)
      (fun g hg => by simpa using hg)
      (fun g1 _ g2 _ hEq => by
        calc g1 = -(-g1 - u) - u := by abel
          _ = -(-g2 - u) - u := by rw [hEq]
          _ = g2 := by abel)
      (fun y hy => ⟨-y - u, by
        have hInv : -(-y - u) - u = y := by abel
        simpa [hInv] using hy, by abel⟩)
  have hRightCard :
      (Finset.univ.filter (fun g : G => (if g = 0 then (1 : ZMod 2) else 0) ≠ 0)).card = 1 := by
    have hEqSingleton :
        Finset.univ.filter (fun g : G => (if g = 0 then (1 : ZMod 2) else 0) ≠ 0) = {0} := by
      ext g
      by_cases hg : g = 0 <;> simp [hg]
    rw [hEqSingleton, Finset.card_singleton]
  rw [hSplit, hLeftCard, hRightCard]

end HelperLemmas

theorem frobenius_square_bb_low_weight_kernel
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A B : G → ZMod 2) (u : G)
    (hFrob : groupCirculant B =
      groupCirculant (fun x => if x = u then 1 else 0) * (groupCirculant A * groupCirculant A)) :
    frobSyzygyVec A u ≠ 0 ∧
    Matrix.mulVec (bbHX A B) (frobSyzygyVec A u) = 0 ∧
    hammingWt (frobSyzygyVec A u) = hammingWt A + 1 :=
  ⟨L1_frobSyzygy_ne_zero A u, L2_frobSyzygy_in_ker A B u hFrob, L3_frobSyzygy_exact_weight A u⟩

/-- In-Kernel Mutant Refutation (`M4_tighten_weight_bound_to_wtA`):
    Proves on `G = Unit` that tightening `≤ hammingWt A + 1` to `≤ hammingWt A` is FALSE! -/
theorem mutant_M4_tightened_weight_bound_is_false :
    ¬ (∀ (A B : Unit → ZMod 2) (u : Unit),
        groupCirculant B =
          groupCirculant (fun x => if x = u then 1 else 0) * (groupCirculant A * groupCirculant A) →
        hammingWt (frobSyzygyVec A u) ≤ hammingWt A) := by
  intro hMut
  have hFrob0 : groupCirculant (0 : Unit → ZMod 2) =
      groupCirculant (fun x : Unit => if x = () then 1 else 0) *
      (groupCirculant (0 : Unit → ZMod 2) * groupCirculant (0 : Unit → ZMod 2)) := by
    ext g h; simp [groupCirculant, Matrix.mul_apply]
  have hLe := hMut 0 0 () hFrob0
  have hExact := L3_frobSyzygy_exact_weight (0 : Unit → ZMod 2) ()
  omega

#print axioms frobenius_square_bb_low_weight_kernel
#print axioms mutant_M4_tightened_weight_bound_is_false
