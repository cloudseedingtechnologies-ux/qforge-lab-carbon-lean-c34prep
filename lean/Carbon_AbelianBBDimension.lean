import Mathlib

open scoped Matrix

/-!
# AbelianBBDimension — Tier-1 Dual-Kernel Proof (Lean 4.36.0 + nanoda)
Teamwork-LEAP DAG:
   L1_circulant_comm ──► L2_css_commutation ───────────────────────────────────────┐
   L3_transpose_conj ──► L4_hx_hz_same_rank ──► L5_orth_ker_nullity ──► Main_Theorem
-/

/-- Group-algebra left-regular matrix of `f : G → ZMod 2` on finite abelian `G`. -/
def groupCirculant {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (f : G → ZMod 2) : Matrix G G (ZMod 2) :=
  Matrix.of (fun g h => f (h - g))

/-- Horizontal block parity-check matrix `H_X = [A | B]` on `G ⊕ G`. -/
def bbHX {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A B : G → ZMod 2) : Matrix G (G ⊕ G) (ZMod 2) :=
  Matrix.of (fun g col => Sum.elim (groupCirculant A g) (groupCirculant B g) col)

/-- Vertical transpose parity-check matrix `H_Z = [Bᵀ | Aᵀ]` on `G ⊕ G`. -/
def bbHZ {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A B : G → ZMod 2) : Matrix G (G ⊕ G) (ZMod 2) :=
  Matrix.of (fun g col => Sum.elim ((groupCirculant B)ᵀ g) ((groupCirculant A)ᵀ g) col)

section HelperLemmas

/-- L1: Group circulants over an `AddCommGroup` commute under matrix multiplication. -/
lemma L1_circulant_comm {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A B : G → ZMod 2) :
    groupCirculant A * groupCirculant B = groupCirculant B * groupCirculant A := by
  ext g h
  simp only [Matrix.mul_apply, groupCirculant, Matrix.of_apply]
  refine Fintype.sum_equiv (Equiv.subLeft (g + h)) _ _ (fun x => ?_)
  simp only [Equiv.subLeft_apply]
  have h1 : (g + h - x) - g = h - x := by abel
  have h2 : h - (g + h - x) = x - g := by abel
  rw [h1, h2, mul_comm]

/-- L2: Universal CSS orthogonality `bbHX A B * (bbHZ A B)ᵀ = 0` over `ZMod 2`. -/
lemma L2_css_commutation {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A B : G → ZMod 2) :
    (bbHX A B) * (bbHZ A B)ᵀ = 0 := by
  have hComm := L1_circulant_comm A B
  ext g h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, bbHX, bbHZ, Matrix.of_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply]
  have hLeft : ∑ x : G, groupCirculant A g x * groupCirculant B x h =
                (groupCirculant A * groupCirculant B) g h := by
    simp [Matrix.mul_apply]
  have hRight : ∑ x : G, groupCirculant B g x * groupCirculant A x h =
                 (groupCirculant B * groupCirculant A) g h := by
    simp [Matrix.mul_apply]
  change (∑ x : G, groupCirculant A g x * groupCirculant B x h) +
          (∑ x : G, groupCirculant B g x * groupCirculant A x h) = 0
  rw [hLeft, hRight, hComm]
  exact CharTwo.add_self_eq_zero _

/-- L3: Negation + block-swap equivalence proves `bbHZ A B` is permutation-equivalent to `bbHX A B`. -/
lemma L3_hx_hz_same_rank {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A B : G → ZMod 2) :
    Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (bbHZ A B))) =
    Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (bbHX A B))) := by
  let σCol : (G ⊕ G) ≃ (G ⊕ G) :=
    (Equiv.sumComm G G).trans (Equiv.sumCongr (Equiv.neg G) (Equiv.neg G))
  let eDom : ((G ⊕ G) → ZMod 2) ≃ₗ[ZMod 2] ((G ⊕ G) → ZMod 2) :=
    { toFun := fun v c => v (σCol c)
      invFun := fun v c => v (σCol c)
      left_inv := fun v => by funext c; cases c <;> simp [σCol]
      right_inv := fun v => by funext c; cases c <;> simp [σCol]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eCod : (G → ZMod 2) ≃ₗ[ZMod 2] (G → ZMod 2) :=
    { toFun := fun v g => v (-g)
      invFun := fun v g => v (-g)
      left_inv := fun v => by funext g; simp
      right_inv := fun v => by funext g; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hConj : (eCod : (G → ZMod 2) →ₗ[ZMod 2] (G → ZMod 2)).comp
      ((Matrix.mulVecLin (bbHX A B)).comp (eDom : ((G ⊕ G) → ZMod 2) →ₗ[ZMod 2] _)) =
      Matrix.mulVecLin (bbHZ A B) := by
    apply LinearMap.ext
    intro v
    funext g
    simp only [LinearMap.comp_apply, eCod, eDom, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bbHX, bbHZ, Matrix.of_apply,
      Matrix.transpose_apply, σCol, Equiv.trans_apply, Equiv.sumComm_apply, Equiv.sumCongr_apply,
      Equiv.neg_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, groupCirculant]
    rw [add_comm]
    congr 1
    · refine Fintype.sum_equiv (Equiv.neg G) _ _ (fun x => ?_)
      simp only [Equiv.neg_apply, Sum.swap_inr, Sum.map_inl]
      have hEq : x - (-g) = g - (-x) := by abel
      rw [hEq]
    · refine Fintype.sum_equiv (Equiv.neg G) _ _ (fun x => ?_)
      simp only [Equiv.neg_apply, Sum.swap_inl, Sum.map_inr]
      have hEq : x - (-g) = g - (-x) := by abel
      rw [hEq]
  rw [← hConj, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  exact LinearEquiv.finrank_map_eq eCod _

/-- L4: Rank-nullity on `(bbHX A B)ᵀ` identifies `rank(bbHX)` with `|G| - finrank(ker Aᵀ ⊓ ker Bᵀ)`. -/
lemma L4_rank_hx_eq_card_sub_ker {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A B : G → ZMod 2) :
    Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (bbHX A B))) +
    Module.finrank (ZMod 2)
      ↥(LinearMap.ker (Matrix.mulVecLin (groupCirculant A)ᵀ) ⊓
        LinearMap.ker (Matrix.mulVecLin (groupCirculant B)ᵀ)) = Fintype.card G := by
  have hRkEq : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (bbHX A B))) =
               Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (bbHX A B)ᵀ)) := by
    change (bbHX A B).rank = ((bbHX A B)ᵀ).rank
    exact (Matrix.rank_transpose _).symm
  have hKerEq : LinearMap.ker (Matrix.mulVecLin (bbHX A B)ᵀ) =
      (LinearMap.ker (Matrix.mulVecLin (groupCirculant A)ᵀ) ⊓
       LinearMap.ker (Matrix.mulVecLin (groupCirculant B)ᵀ)) := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_inf, funext_iff, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, bbHX, Matrix.of_apply, Pi.zero_apply,
      Sum.forall, Sum.elim_inl, Sum.elim_inr]
  rw [hRkEq, ← hKerEq]
  have hRN := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (bbHX A B)ᵀ)
  simpa [Module.finrank_fintype_fun_eq_card] using hRN

end HelperLemmas

theorem abelian_bb_css_commutation_and_exact_dimension
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A B : G → ZMod 2) :
    (bbHX A B) * (bbHZ A B)ᵀ = 0 ∧
    Fintype.card (G ⊕ G)
      - Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (bbHX A B)))
      - Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (bbHZ A B)))
    = 2 * Module.finrank (ZMod 2)
        ↥(LinearMap.ker (Matrix.mulVecLin (groupCirculant A)ᵀ) ⊓
          LinearMap.ker (Matrix.mulVecLin (groupCirculant B)ᵀ)) := by
  refine ⟨L2_css_commutation A B, ?_⟩
  have hSame := L3_hx_hz_same_rank A B
  have hRN := L4_rank_hx_eq_card_sub_ker A B
  have hCard : Fintype.card (G ⊕ G) = Fintype.card G + Fintype.card G := Fintype.card_sum
  rw [hSame, hCard]
  omega

/-- Adversarial Mutant Refutation (`M2_drop_factor_two`):
    Proves in-kernel on `G = Unit`, `A = 0`, `B = 0` that omitting `2 *` is FALSE! -/
theorem mutant_M2_missing_two_is_false :
    ¬ (∀ (A B : Unit → ZMod 2),
        Fintype.card (Unit ⊕ Unit)
          - Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (bbHX A B)))
          - Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (bbHZ A B)))
        = Module.finrank (ZMod 2)
             ↥(LinearMap.ker (Matrix.mulVecLin (groupCirculant A)ᵀ) ⊓
               LinearMap.ker (Matrix.mulVecLin (groupCirculant B)ᵀ))) := by
  intro hMut
  have h0 := hMut 0 0
  have hL4 := L4_rank_hx_eq_card_sub_ker (0 : Unit → ZMod 2) 0
  have hSame := L3_hx_hz_same_rank (0 : Unit → ZMod 2) 0
  have hCardU : Fintype.card Unit = 1 := Fintype.card_unit
  have hCardS : Fintype.card (Unit ⊕ Unit) = 2 := by decide
  have hRk0 : Module.finrank (ZMod 2)
      (LinearMap.range (Matrix.mulVecLin (bbHX (0 : Unit → ZMod 2) 0))) = 0 := by
    have hZeroMap : Matrix.mulVecLin (bbHX (0 : Unit → ZMod 2) 0) = 0 := by
      apply LinearMap.ext; intro v; funext g
      simp [bbHX, groupCirculant, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hZeroMap, LinearMap.range_zero, finrank_bot]
  omega

#print axioms abelian_bb_css_commutation_and_exact_dimension
#print axioms mutant_M2_missing_two_is_false
