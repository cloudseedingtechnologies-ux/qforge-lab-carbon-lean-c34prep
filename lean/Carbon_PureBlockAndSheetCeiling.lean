import Mathlib

open scoped Matrix

/-!
# Carbon_PureBlockAndSheetCeiling — Tier-1 Dual-Kernel Proof #21 (Lean 4.36.0 + nanoda_bin)
Machine-certifies BOTH Waves 17–18 distance-ceiling theorems across 2BGA and `Z_2`-lifted codes:
1. Pure-Right-Block Logical Embedding: For `twoBlockHX LA RB = [LA | RB]`, any `v ∈ ker(RB)`
   whose right-embedding `embedRight v = (0, v)` is NOT in `rowspace(HZ)` satisfies
   `twoBlockHX LA RB *ᵥ embedRight v = 0`, `embedRight v ∉ rowspace(HZ)`, and
   `hammingWt (embedRight v) = hammingWt v` (certifying `d_Z ≤ d_B` whenever nontrivial!).
2. Even-Sheet `Z_2`-Lift Embedding (Wave 17 Ceiling): For `diagTwoSheet BH = diag(BH, BH)`
   acting block-diagonally across two `Z_2` sheets, any `v ∈ ker(BH)` embeds on sheet `0` as
   `embedSheet0 v = (v, 0) ∈ ker(diagTwoSheet BH)` with `hammingWt (embedSheet0 v) = hammingWt v`.
Includes mandatory in-kernel `mutant_M21_drop_nontrivial_fails` proving on a 3-qubit CSS code
that dropping `embedRight v ∉ rowspace(HZ)` allows a weight-1 trivial stabilizer below `d_Z = 2`!
-/

/-- Exact Hamming weight `|{a | w a ≠ 0}|` over `ZMod 2`. -/
def hammingWt {α : Type*} [Fintype α] (w : α → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun a : α => w a ≠ 0)).card

/-- Horizontal 2-block parity-check matrix `[LA | RB]`. -/
def twoBlockHX {I JL JR : Type*} (LA : Matrix I JL (ZMod 2)) (RB : Matrix I JR (ZMod 2)) :
    Matrix I (JL ⊕ JR) (ZMod 2) :=
  Matrix.of (fun i col => Sum.elim (LA i) (RB i) col)

/-- Pure right-block vector embedding `(0, v) : JL ⊕ JR → ZMod 2`. -/
def embedRight {JL JR : Type*} (v : JR → ZMod 2) : JL ⊕ JR → ZMod 2 :=
  Sum.elim 0 v

/-- Block-diagonal 2-sheet lift `diag(BH, BH)` induced by an even-sheet `S_B ⊂ H × {0}` support. -/
def diagTwoSheet {I J : Type*} (BH : Matrix I J (ZMod 2)) :
    Matrix (I ⊕ I) (J ⊕ J) (ZMod 2) :=
  Matrix.of (fun r c =>
    match r, c with
    | Sum.inl i, Sum.inl j => BH i j
    | Sum.inr i, Sum.inr j => BH i j
    | _, _ => 0)

/-- Sheet-0 vector embedding `(v, 0) : J ⊕ J → ZMod 2`. -/
def embedSheet0 {J : Type*} (v : J → ZMod 2) : J ⊕ J → ZMod 2 :=
  Sum.elim v 0

section HelperLemmas

/-- L1: `twoBlockHX LA RB *ᵥ embedRight v = RB *ᵥ v`. -/
lemma L1_mulVec_twoBlockHX_embedRight {I JL JR : Type*} [Fintype JL] [Fintype JR]
    (LA : Matrix I JL (ZMod 2)) (RB : Matrix I JR (ZMod 2)) (v : JR → ZMod 2) :
    Matrix.mulVec (twoBlockHX LA RB) (embedRight v) = Matrix.mulVec RB v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, twoBlockHX, embedRight, Matrix.of_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add]

/-- L2: `embedRight v` preserves exact Hamming weight (`hammingWt (0, v) = hammingWt v`). -/
lemma L2_hammingWt_embedRight {JL JR : Type*} [Fintype JL] [Fintype JR] (v : JR → ZMod 2) :
    hammingWt (embedRight (JL := JL) v) = hammingWt v := by
  unfold hammingWt
  have hSetEq :
      Finset.univ.filter (fun c : JL ⊕ JR => embedRight (JL := JL) v c ≠ 0) =
      (Finset.univ.filter (fun j : JR => v j ≠ 0)).map Function.Embedding.inr := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.inr_apply]
    cases c with
    | inl _ => simp [embedRight]
    | inr _ => simp [embedRight]
  rw [hSetEq, Finset.card_map]

/-- L3: `diagTwoSheet BH *ᵥ embedSheet0 v = (BH *ᵥ v, 0)`. -/
lemma L3_mulVec_diagTwoSheet_embedSheet0 {I J : Type*} [Fintype J]
    (BH : Matrix I J (ZMod 2)) (v : J → ZMod 2) :
    Matrix.mulVec (diagTwoSheet BH) (embedSheet0 v) = Sum.elim (Matrix.mulVec BH v) 0 := by
  ext r
  cases r with
  | inl i =>
    simp only [Matrix.mulVec, dotProduct, diagTwoSheet, embedSheet0, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
  | inr i =>
    simp only [Matrix.mulVec, dotProduct, diagTwoSheet, embedSheet0, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero]

/-- L4: `embedSheet0 v` preserves exact Hamming weight (`hammingWt (v, 0) = hammingWt v`). -/
lemma L4_hammingWt_embedSheet0 {J : Type*} [Fintype J] (v : J → ZMod 2) :
    hammingWt (embedSheet0 v) = hammingWt v := by
  unfold hammingWt
  have hSetEq :
      Finset.univ.filter (fun c : J ⊕ J => embedSheet0 v c ≠ 0) =
      (Finset.univ.filter (fun j : J => v j ≠ 0)).map Function.Embedding.inl := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.inl_apply]
    cases c with
    | inl _ => simp [embedSheet0]
    | inr _ => simp [embedSheet0]
  rw [hSetEq, Finset.card_map]

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `hammingWt`, `twoBlockHX`, `embedRight`, `diagTwoSheet`,
    `embedSheet0`, and this exact theorem signature! -/
theorem pure_block_and_even_sheet_distance_ceiling
    {I IZ JL JR IH JH : Type*} [Fintype IZ] [Fintype JL] [Fintype JR] [Fintype JH]
    (LA : Matrix I JL (ZMod 2)) (RB : Matrix I JR (ZMod 2))
    (HZ : Matrix IZ (JL ⊕ JR) (ZMod 2))
    (vR : JR → ZMod 2)
    (hKerRB : Matrix.mulVec RB vR = 0)
    (hNotStab : ¬ ∃ u : IZ → ZMod 2, Matrix.vecMul u HZ = embedRight vR)
    (BH : Matrix IH JH (ZMod 2))
    (vH : JH → ZMod 2)
    (hKerBH : Matrix.mulVec BH vH = 0) :
    (Matrix.mulVec (twoBlockHX LA RB) (embedRight vR) = 0 ∧
      (¬ ∃ u : IZ → ZMod 2, Matrix.vecMul u HZ = embedRight vR) ∧
      hammingWt (embedRight (JL := JL) vR) = hammingWt vR) ∧
    (Matrix.mulVec (diagTwoSheet BH) (embedSheet0 vH) = 0 ∧
      hammingWt (embedSheet0 vH) = hammingWt vH) := by
  refine ⟨⟨?_, hNotStab, L2_hammingWt_embedRight vR⟩, ⟨?_, L4_hammingWt_embedSheet0 vH⟩⟩
  · rw [L1_mulVec_twoBlockHX_embedRight, hKerRB]
  · rw [L3_mulVec_diagTwoSheet_embedSheet0, hKerBH]
    ext r
    cases r <;> rfl

/-- Mandatory In-Kernel Non-Vacuity Mutant (`M21`):
    Dropping `embedRight v ∉ rowspace(HZ)` FAILS on the 3-qubit CSS code `HX = [1, 1 | 0]`,
    `HZ = [0, 0 | 1]` (`HX * HZᵀ = 0`, true logical distance `d_Z = 2`): `v = ![1] ∈ ker(RB)`
    has `hammingWt v = 1`, yet `embedRight v = [0, 0 | 1]` is a trivial stabilizer in `rowspace(HZ)`
    and NO nontrivial logical codeword `e` satisfies `hammingWt e ≤ hammingWt v = 1`! -/
theorem mutant_M21_drop_nontrivial_fails :
    ¬ (∀ (LA : Matrix (Fin 1) (Fin 2) (ZMod 2))
         (RB : Matrix (Fin 1) (Fin 1) (ZMod 2))
         (HZ : Matrix (Fin 1) (Fin 2 ⊕ Fin 1) (ZMod 2))
         (v : Fin 1 → ZMod 2),
        twoBlockHX LA RB * HZᵀ = 0 →
        v ≠ 0 →
        Matrix.mulVec RB v = 0 →
        ∃ e : Fin 2 ⊕ Fin 1 → ZMod 2,
          Matrix.mulVec (twoBlockHX LA RB) e = 0 ∧
          (¬ ∃ u : Fin 1 → ZMod 2, Matrix.vecMul u HZ = e) ∧
          hammingWt e ≤ hammingWt v) := by
  intro hMut
  let LA : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of (fun _ _ => 1)
  let RB : Matrix (Fin 1) (Fin 1) (ZMod 2) := 0
  let HZ : Matrix (Fin 1) (Fin 2 ⊕ Fin 1) (ZMod 2) :=
    Matrix.of (fun _ c => Sum.elim (0 : Fin 2 → ZMod 2) (fun _ => 1) c)
  let v : Fin 1 → ZMod 2 := fun _ => 1
  have hCSS : twoBlockHX LA RB * HZᵀ = 0 := by decide
  have hvNe : v ≠ 0 := by decide
  have hKerRB : Matrix.mulVec RB v = 0 := by decide
  obtain ⟨e, hKerHX, hNotStab, hWtLe⟩ := hMut LA RB HZ v hCSS hvNe hKerRB
  have hWtV : hammingWt v = 1 := by decide
  rw [hWtV] at hWtLe
  have hRow0 : e (Sum.inl 0) + e (Sum.inl 1) = 0 := by
    have h0 : Matrix.mulVec (twoBlockHX LA RB) e 0 = 0 := congrFun hKerHX 0
    simp only [Matrix.mulVec, dotProduct, twoBlockHX, LA, RB, Matrix.of_apply, Matrix.zero_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr,
      one_mul, zero_mul, add_zero] at h0
    exact h0
  by_cases he0 : e (Sum.inl 0) = 0
  · have he1 : e (Sum.inl 1) = 0 := by
      rw [he0, zero_add] at hRow0
      exact hRow0
    apply hNotStab
    refine ⟨fun _ => e (Sum.inr 0), ?_⟩
    ext c
    rcases c with jL | jR
    · fin_cases jL
      · simp only [Matrix.vecMul, dotProduct, HZ, Matrix.of_apply, Fin.sum_univ_one,
          Sum.elim_inl, Pi.zero_apply, mul_zero, Fin.zero_eta, he0]
      · simp only [Matrix.vecMul, dotProduct, HZ, Matrix.of_apply, Fin.sum_univ_one,
          Sum.elim_inl, Pi.zero_apply, mul_zero, Fin.mk_one, he1]
    · fin_cases jR
      simp only [Matrix.vecMul, dotProduct, HZ, Matrix.of_apply, Fin.sum_univ_one,
        Sum.elim_inr, mul_one, Fin.zero_eta]
  · have he1 : e (Sum.inl 1) ≠ 0 := by
      intro h1
      rw [h1, add_zero] at hRow0
      exact he0 hRow0
    have hSub : ({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 1)) ⊆
        Finset.univ.filter (fun c : Fin 2 ⊕ Fin 1 => e c ≠ 0) := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1⟩
    have hTwoLe : 2 ≤ hammingWt e := by
      have hPairCard : ({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 1)).card = 2 := by decide
      have hLe : ({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 1)).card ≤ hammingWt e :=
        Finset.card_le_card hSub
      omega
    omega

#print axioms pure_block_and_even_sheet_distance_ceiling
#print axioms mutant_M21_drop_nontrivial_fails
