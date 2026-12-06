import Mathlib

open scoped Matrix

/-!
# Carbon_NonAbelian2BGASandwich — Tier-1 Dual-Kernel Proof (Lean 4.36.0 + nanoda)
Proves unconditionally over ANY finite (not necessarily abelian!) `[Group G]`:
1. `leftReg A * rightReg B = rightReg B * leftReg A` (via exact bijection `x ↦ h * x⁻¹ * g`),
2. `twoBgaHX A B * (twoBgaHZ A B)ᵀ = 0` over `ZMod 2`,
3. Universal leak-freedom (`nonAbelianSymplecticLeak = 0`) of the 7-tick `D = 8` Sandwich schedule,
4. In-kernel mutant refutation on non-abelian `Equiv.Perm (Fin 3)` (`S_3`) proving `leftReg` alone fails!
-/

/-- Left-regular representation `L(A)_{g, h} = A (g⁻¹ * h)` over `ZMod 2`. -/
def leftReg {G : Type*} [Group G] (A : G → ZMod 2) : Matrix G G (ZMod 2) :=
  Matrix.of (fun g h => A (g⁻¹ * h))

/-- Right-regular representation `R(B)_{g, h} = B (h * g⁻¹)` over `ZMod 2`. -/
def rightReg {G : Type*} [Group G] (B : G → ZMod 2) : Matrix G G (ZMod 2) :=
  Matrix.of (fun g h => B (h * g⁻¹))

/-- Non-abelian 2BGA horizontal check matrix `H_X = [L(A) | R(B)]`. -/
def twoBgaHX {G : Type*} [Group G] (A B : G → ZMod 2) : Matrix G (G ⊕ G) (ZMod 2) :=
  Matrix.of (fun g col => Sum.elim (leftReg A g) (rightReg B g) col)

/-- Non-abelian 2BGA vertical transpose check matrix `H_Z = [R(B)ᵀ | L(A)ᵀ]`. -/
def twoBgaHZ {G : Type*} [Group G] (A B : G → ZMod 2) : Matrix G (G ⊕ G) (ZMod 2) :=
  Matrix.of (fun g col => Sum.elim ((rightReg B)ᵀ g) ((leftReg A)ᵀ g) col)

/-- Non-abelian mid-round `CNOT(X_{gX} → Z_{gZ})` symplectic commutator leak in `ZMod 2`:
    `L`-qubit overlap: `gX * SA i = (SB j)⁻¹ * gZ`; `R`-qubit overlap: `SB j * gX = gZ * (SA i)⁻¹`. -/
def nonAbelianSymplecticLeak {G : Type*} [DecidableEq G] [Group G] {a b : ℕ}
    (SA : Fin a → G) (SB : Fin b → G)
    (tX_L tZ_R : Fin a → ℕ) (tX_R tZ_L : Fin b → ℕ)
    (gX gZ : G) : ZMod 2 :=
  (∑ _p ∈ Finset.univ.filter (fun p : Fin a × Fin b =>
      gX * SA p.1 = (SB p.2)⁻¹ * gZ ∧ tX_L p.1 < tZ_L p.2), (1 : ZMod 2)) +
  (∑ _p ∈ Finset.univ.filter (fun p : Fin a × Fin b =>
      SB p.2 * gX = gZ * (SA p.1)⁻¹ ∧ tX_R p.2 < tZ_R p.1), (1 : ZMod 2))

section HelperLemmas

/-- L1: Left-regular `A` and right-regular `B` commute over ANY finite `[Group G]`. -/
lemma L1_leftReg_comm_rightReg {G : Type*} [Fintype G] [DecidableEq G] [Group G]
    (A B : G → ZMod 2) :
    leftReg A * rightReg B = rightReg B * leftReg A := by
  ext g h
  simp only [Matrix.mul_apply, leftReg, rightReg, Matrix.of_apply]
  let e : G ≃ G :=
    { toFun     := fun x => h * x⁻¹ * g
      invFun    := fun y => g * y⁻¹ * h
      left_inv  := fun x => by group
      right_inv := fun y => by group }
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  change A (g⁻¹ * x) * B (h * x⁻¹) = B ((h * x⁻¹ * g) * g⁻¹) * A ((h * x⁻¹ * g)⁻¹ * h)
  have hB : (h * x⁻¹ * g) * g⁻¹ = h * x⁻¹ := by group
  have hA : (h * x⁻¹ * g)⁻¹ * h = g⁻¹ * x := by group
  rw [hB, hA, mul_comm]

/-- L2: Universal non-abelian 2BGA CSS orthogonality `H_X * H_Zᵀ = 0`. -/
lemma L2_twoBga_css_orth {G : Type*} [Fintype G] [DecidableEq G] [Group G]
    (A B : G → ZMod 2) :
    twoBgaHX A B * (twoBgaHZ A B)ᵀ = 0 := by
  have hComm := L1_leftReg_comm_rightReg A B
  ext g h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, twoBgaHX, twoBgaHZ, Matrix.of_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply]
  have hL : (∑ x : G, leftReg A g x * rightReg B x h) = (leftReg A * rightReg B) g h := by
    simp [Matrix.mul_apply]
  have hR : (∑ x : G, rightReg B g x * leftReg A x h) = (rightReg B * leftReg A) g h := by
    simp [Matrix.mul_apply]
  change (∑ x : G, leftReg A g x * rightReg B x h) +
          (∑ x : G, rightReg B g x * leftReg A x h) = 0
  rw [hL, hR, hComm]
  exact CharTwo.add_self_eq_zero _

/-- L3: Non-abelian `L` and `R` shared-qubit equations match via pure group associativity! -/
lemma L3_nonAbelian_incidence_iff {G : Type*} [Group G] (gX gZ sa sb : G) :
    (gX * sa = sb⁻¹ * gZ) ↔ (sb * gX = gZ * sa⁻¹) := by
  constructor <;> intro h
  · calc sb * gX = sb * (gX * sa) * sa⁻¹ := by group
         _ = sb * (sb⁻¹ * gZ) * sa⁻¹ := by rw [h]
         _ = gZ * sa⁻¹ := by group
  · calc gX * sa = sb⁻¹ * (sb * gX) * sa := by group
         _ = sb⁻¹ * (gZ * sa⁻¹) * sa := by rw [h]
         _ = sb⁻¹ * gZ := by group

lemma L4_sandwich_4_3_ticks (i : Fin 4) (j : Fin 3) :
    (![1, 2, 6, 7] i < ![3, 4, 5] j) ↔ (![3, 4, 5] j < ![6, 7, 1, 2] i) := by
  fin_cases i <;> fin_cases j <;> decide

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy the 5 `def`s above and this exact theorem signature! -/
theorem nonabelian_2bga_css_and_d8_sandwich
    {G : Type*} [Fintype G] [DecidableEq G] [Group G]
    (A B : G → ZMod 2) (SA : Fin 4 → G) (SB : Fin 3 → G) :
    leftReg A * rightReg B = rightReg B * leftReg A ∧
    twoBgaHX A B * (twoBgaHZ A B)ᵀ = 0 ∧
    (∀ gX gZ : G,
      nonAbelianSymplecticLeak SA SB ![1, 2, 6, 7] ![6, 7, 1, 2] ![3, 4, 5] ![3, 4, 5] gX gZ = 0) := by
  refine ⟨L1_leftReg_comm_rightReg A B, L2_twoBga_css_orth A B, ?_⟩
  intro gX gZ
  unfold nonAbelianSymplecticLeak
  have hEqFilter :
      Finset.univ.filter (fun p : Fin 4 × Fin 3 =>
        gX * SA p.1 = (SB p.2)⁻¹ * gZ ∧ ![1, 2, 6, 7] p.1 < ![3, 4, 5] p.2) =
      Finset.univ.filter (fun p : Fin 4 × Fin 3 =>
        SB p.2 * gX = gZ * (SA p.1)⁻¹ ∧ ![3, 4, 5] p.2 < ![6, 7, 1, 2] p.1) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [L3_nonAbelian_incidence_iff, L4_sandwich_4_3_ticks i j]
  rw [hEqFilter]
  exact CharTwo.add_self_eq_zero _

/-- Adversarial Mutant Refutation (`M9_left_with_left_fails_on_S3`):
    Proves in-kernel on `G = Equiv.Perm (Fin 3)` (`S_3`) that replacing `rightReg B` with
    `leftReg B` BREAKS commutativity (`leftReg A * leftReg B ≠ leftReg B * leftReg A`)! -/
theorem mutant_M9_leftReg_noncomm_on_S3 :
    ¬ (∀ (A B : Equiv.Perm (Fin 3) → ZMod 2),
         leftReg A * leftReg B = leftReg B * leftReg A) := by
  intro hMut
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let A : Equiv.Perm (Fin 3) → ZMod 2 := fun g => if g = s01 then 1 else 0
  let B : Equiv.Perm (Fin 3) → ZMod 2 := fun g => if g = s12 then 1 else 0
  have hEq := congrFun (congrFun (hMut A B) 1) (s01 * s12)
  revert hEq
  decide

#print axioms nonabelian_2bga_css_and_d8_sandwich
#print axioms mutant_M9_leftReg_noncomm_on_S3
