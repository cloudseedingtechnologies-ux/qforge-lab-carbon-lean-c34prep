import Mathlib

/-!
# Carbon_VectorizedLeafAndGL1 — Tier-1 Dual-Kernel Proof (Lean 4.36.0 + nanoda)
Certifies BOTH Campaign 34 GPU speedups for `fon10_gpu_kernel_v2.cu`:
1. Vectorized Leaf Bitmask Equivalence: `(s + x) ∉ R_k ↔ x ∉ R_k.map (· - s)` (`0` false prunes!).
2. Depth-`d` `GL_1(ZMod N)` Unit-Difference Canonicality: For ANY `ValidFonSet N n A` and ANY
   `u, v ∈ A` with `IsUnit (v - u)`, mapping `A` by `y ↦ ↑(u_unit⁻¹) * (y - u)` yields a
   `ValidFonSet N n` containing BOTH `0` and `1`!
-/

def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Shifted residue bitset `{r - s | r ∈ R}` corresponding to `rot_warp(R, N - s, N)`. -/
def shiftSubFinset {N : ℕ} (R : Finset (ZMod N)) (s : ZMod N) : Finset (ZMod N) :=
  R.map ⟨fun r => r - s, sub_left_injective⟩

/-- Affine `GL_1(ZMod N)` normalization `y ↦ w⁻¹ * (y - u)` sending `u ↦ 0` and `u + w ↦ 1`. -/
def affineNormMap {N : ℕ} (u : ZMod N) (w : (ZMod N)ˣ) : ZMod N ↪ ZMod N :=
  ⟨fun y => (↑w⁻¹ : ZMod N) * (y - u), fun x y h => by
    have h1 : (w : ZMod N) * ((↑w⁻¹ : ZMod N) * (x - u)) =
              (w : ZMod N) * ((↑w⁻¹ : ZMod N) * (y - u)) := congrArg ((w : ZMod N) * ·) h
    simp only [← mul_assoc, Units.mul_inv, one_mul] at h1
    exact sub_left_injective h1⟩

section HelperLemmas

/-- L1: Exact equivalence between serial `(s + x) ∉ R` and vectorized `x ∉ shiftSubFinset R s`. -/
lemma L1_vectorized_leaf_iff {N : ℕ} (R : Finset (ZMod N)) (s x : ZMod N) :
    s + x ∉ R ↔ x ∉ shiftSubFinset R s := by
  simp only [shiftSubFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro hNot ⟨r, hrR, hrEq⟩
    apply hNot
    have hsr : s + x = r := by linear_combination -hrEq
    exact hsr ▸ hrR
  · intro hNot hsxR
    exact hNot ⟨s + x, hsxR, by ring⟩

/-- L2: Sum of a `n`-element `Multiset` under affine map `y ↦ a * (y - u)` scales cleanly! -/
lemma L2_multiset_affine_sum {N : ℕ} (a u : ZMod N) (M : Multiset (ZMod N)) :
    (M.map (fun y => a * (y - u))).sum = a * (M.sum - (M.card : ZMod N) * u) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    rw [ih]
    ring

/-- L3: Sum of a `Finset` under `affineNormMap u w` matches the multiset formula. -/
lemma L3_finset_affine_sum {N : ℕ} (u : ZMod N) (w : (ZMod N)ˣ) (A : Finset (ZMod N)) :
    (∑ z ∈ A.map (affineNormMap u w), z) =
      (↑w⁻¹ : ZMod N) * ((∑ x ∈ A, x) - (A.card : ZMod N) * u) := by
  rw [Finset.sum_map]
  change ((A.val.map (fun y => (↑w⁻¹ : ZMod N) * (y - u)))).sum = _
  rw [L2_multiset_affine_sum, Finset.card_def]
  simp only [Finset.sum_val]
  rfl

/-- L4: `ValidFonSet` is invariant under every unit-scaled affine normalization `affineNormMap u w`. -/
lemma L4_validFonSet_affine_norm {N n : ℕ} (A : Finset (ZMod N))
    (hValid : ValidFonSet N n A) (u : ZMod N) (w : (ZMod N)ˣ) :
    ValidFonSet N n (A.map (affineNormMap u w)) := by
  refine ⟨by simpa [Finset.card_map] using hValid.1, ?_⟩
  intro M' hSupp' hCard' hSum'
  -- Pull `M'` back via inverse affine map `z ↦ u + w * z`:
  set invFun : ZMod N → ZMod N := fun z => u + (w : ZMod N) * z
  set M : Multiset (ZMod N) := M'.map invFun
  have hRightInv : ∀ z : ZMod N, affineNormMap u w (invFun z) = z := by
    intro z
    simp only [affineNormMap, invFun]
    calc (↑w⁻¹ : ZMod N) * (u + (w : ZMod N) * z - u)
        _ = ((↑w⁻¹ : ZMod N) * (w : ZMod N)) * z := by ring
        _ = 1 * z := by rw [Units.inv_mul]
        _ = z := one_mul z
  have hMapBack : M.map (affineNormMap u w) = M' := by
    simp only [M, Multiset.map_map, Function.comp_def, hRightInv, Multiset.map_id']
  have hSupp : ∀ x ∈ M, x ∈ A := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨z, hzM', rfl⟩
    have hzA' : z ∈ A.map (affineNormMap u w) := hSupp' z hzM'
    rcases Finset.mem_map.mp hzA' with ⟨a, haA, haEq⟩
    have hInj : invFun z = a := by
      apply (affineNormMap u w).injective
      rw [hRightInv, haEq]
    exact hInj ▸ haA
  have hCard : M.card = n := by simpa [M, Multiset.card_map] using hCard'
  have hSum : M.sum = ∑ x ∈ A, x := by
    have hM'_sum : M'.sum = (↑w⁻¹ : ZMod N) * (M.sum - (M.card : ZMod N) * u) := by
      rw [← hMapBack]
      exact L2_multiset_affine_sum (↑w⁻¹ : ZMod N) u M
    have hA'_sum := L3_finset_affine_sum u w A
    rw [hM'_sum, hA'_sum, hCard, hValid.1] at hSum'
    have hMulW := congrArg ((w : ZMod N) * ·) hSum'
    simp only [← mul_assoc, Units.mul_inv, one_mul] at hMulW
    linear_combination hMulW
  have hMA : M = A.val := hValid.2 M hSupp hCard hSum
  rw [← hMapBack, hMA]
  rfl

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet`, `shiftSubFinset`, `affineNormMap`,
    and this exact theorem signature! -/
theorem vectorized_leaf_and_gl1_unit_canonicality
    (N n : ℕ) (A R : Finset (ZMod N)) (s x u : ZMod N) (w : (ZMod N)ˣ)
    (hValid : ValidFonSet N n A)
    (hu : u ∈ A) (huw : u + (w : ZMod N) ∈ A) :
    ((s + x ∉ R) ↔ (x ∉ shiftSubFinset R s)) ∧
    ((0 : ZMod N) ∈ A.map (affineNormMap u w) ∧
     (1 : ZMod N) ∈ A.map (affineNormMap u w) ∧
     ValidFonSet N n (A.map (affineNormMap u w))) := by
  refine ⟨L1_vectorized_leaf_iff R s x, ?_, ?_, L4_validFonSet_affine_norm A hValid u w⟩
  · refine Finset.mem_map.mpr ⟨u, hu, ?_⟩
    change (↑w⁻¹ : ZMod N) * (u - u) = 0
    simp
  · refine Finset.mem_map.mpr ⟨u + (w : ZMod N), huw, ?_⟩
    change (↑w⁻¹ : ZMod N) * (u + (w : ZMod N) - u) = 1
    simp [Units.inv_mul]

/-- Adversarial Mutant Refutation (`M7_nonunit_scaling_breaks_fonollosa`):
    Proves in-kernel on `A = {0, 1, 3} ⊆ ZMod 6` (`ValidFonSet 6 3 A`) that scaling by a
    NON-UNIT difference `d = 3 - 0 = 3` (`y ↦ 3 * y`) FAILS to preserve `ValidFonSet`! -/
theorem mutant_M7_nonunit_scaling_is_false :
    ¬ (∀ (A : Finset (ZMod 6)) (d : ZMod 6),
        ValidFonSet 6 3 A → d ≠ 0 → ValidFonSet 6 3 (A.image (fun y => d * y))) := by
  intro hMut
  let A3 : Finset (ZMod 6) := {0, 1, 3}
  have hVal3 : ValidFonSet 6 3 A3 := by
    refine ⟨by decide, ?_⟩
    intro M hSupp hCard hSum
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c, M = {a, b, c} := by
      rcases M with ⟨l⟩
      have hl : l.length = 3 := hCard
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hl
      exact ⟨a, b, c, rfl⟩
    have ha : a ∈ A3 := hSupp a (by simp)
    have hb : b ∈ A3 := hSupp b (by simp)
    have hc : c ∈ A3 := hSupp c (by simp)
    revert hSum
    fin_cases ha <;> fin_cases hb <;> fin_cases hc <;> decide
  have hBad := hMut A3 3 hVal3 (by decide)
  have hCard2 : (A3.image (fun y => (3 : ZMod 6) * y)).card = 2 := by decide
  have hCard3 : (A3.image (fun y => (3 : ZMod 6) * y)).card = 3 := hBad.1
  omega

#print axioms vectorized_leaf_and_gl1_unit_canonicality
#print axioms mutant_M7_nonunit_scaling_is_false
