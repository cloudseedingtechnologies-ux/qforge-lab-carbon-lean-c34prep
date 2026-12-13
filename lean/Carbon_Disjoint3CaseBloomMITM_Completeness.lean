import Mathlib

/-!
# Carbon_Disjoint3CaseBloomMITM_Completeness — Tier-1 Dual-Kernel Proof #63
Closes the formal bridge between `#55`/`#59` and `c41_super_odd2bga_d18_d20_host.cpp` /
`c42_super_monotone_d18_d20_{sm86.cu,host.cpp}`:
1. Exact 3-Case Disjoint Slice Partition (`CaseA ⊔ CaseB ⊔ CaseC`) with `na_L = anc_end - 1`
   losslessness in `CaseB`, `anc_cnt ≥ 5 ∧ i0 + 4 < anc_end` losslessness for `w_side ≥ 5` in `CaseC`,
   and zero `L == R` self-matches (`Disjoint SL SR`).
2. Monotone Coarse-Order Blocked-Bloom Filter (`(lc >>> sh) ≤ (j0 >>> sh)`) Zero-FN Soundness.
3. Inhomogeneous Linear Cokernel MITM Zero-FN Theorem (extending `#59` to planted controls `C1..C8`).
4. Mandatory Sharpness Mutant (`M63`): omitting `CaseB` misses an explicit mixed-corner tuple!
Lean 4.36.0 + `nanoda_bin`: `0` `set_option`, `0` `native_decide`, `0` `sorry`, standard 3 axioms ONLY.
-/

def matVec63 {ρ ι : Type*} [Fintype ι] (M : ρ → ι → ZMod 2) (v : ι → ZMod 2) : ρ → ZMod 2 :=
  fun r => ∑ j : ι, M r j * v j

lemma L_matVec63_add {ρ ι : Type*} [Fintype ι] (M : ρ → ι → ZMod 2) (u w : ι → ZMod 2) :
    matVec63 M (u + w) = matVec63 M u + matVec63 M w := by
  ext r; simp only [matVec63, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma L_zmod2_eq_of_add_eq_zero {α : Type*} (u v : α → ZMod 2) (h : u + v = 0) : u = v := by
  ext i
  have hi : u i + v i = 0 := congrFun h i
  have hz : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  exact hz (u i) (v i) hi

/-- Theorem 1 (Exact 3-Case Disjoint MITM Slice Partition + Lossless `CaseB`/`CaseC` Guards + Zero Self-Matches):
    For any sorted split `anc_start ≤ i0 ≤ lc < j0 ≤ j_last < n_act` with `i0 < anc_end`,
    `(i0, lc, j0, j_last)` lies in EXACTLY ONE of `CaseA`, `CaseB`, `CaseC`, with
    `CaseB → lc < anc_end - 1`, `CaseC` (`w_side ≥ 5`) `→ 5 ≤ anc_end - anc_start ∧ i0 + 4 < anc_end`,
    and strict disjointness `Disjoint SL SR` (eliminating 100% of `L == R` self-matches!). -/
theorem disjoint_3case_slice_partition_exact
    (anc_start anc_end n_act i0 lc j0 j_last : ℕ)
    (hi0_lo : anc_start ≤ i0) (hi0_hi : i0 < anc_end)
    (hlc_lo : i0 ≤ lc) (hsplit : lc < j0) (hj_ord : j0 ≤ j_last) (_hj_hi : j_last < n_act) :
    (((anc_end ≤ j0) ∧ ¬ (anc_start < j0 ∧ j0 < anc_end ∧ anc_end ≤ j_last) ∧ ¬ (j_last < anc_end)) ∨
     (¬ (anc_end ≤ j0) ∧ (anc_start < j0 ∧ j0 < anc_end ∧ anc_end ≤ j_last) ∧ ¬ (j_last < anc_end)) ∨
     (¬ (anc_end ≤ j0) ∧ ¬ (anc_start < j0 ∧ j0 < anc_end ∧ anc_end ≤ j_last) ∧ (j_last < anc_end))) ∧
    ((anc_start < j0 ∧ j0 < anc_end ∧ anc_end ≤ j_last) → lc < anc_end - 1) ∧
    (∀ c1 c2 c3 : ℕ, i0 < c1 → c1 < c2 → c2 < c3 → c3 < j_last →
      j_last < anc_end → 5 ≤ anc_end - anc_start ∧ i0 + 4 < anc_end) ∧
    (∀ (SL SR : Finset ℕ), (∀ x ∈ SL, x ≤ lc) → (∀ y ∈ SR, j0 ≤ y) →
      Disjoint SL SR ∧ (SR.Nonempty → SL ≠ SR)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hA : anc_end ≤ j0
    · left; refine ⟨hA, by omega, by omega⟩
    · by_cases hC : j_last < anc_end
      · right; right; refine ⟨hA, by omega, hC⟩
      · right; left; refine ⟨hA, by omega, hC⟩
  · intro hB; omega
  · intro c1 c2 c3 h1 h2 h3 h4 hC; omega
  · intro SL SR hSL hSR
    have hDisj : Disjoint SL SR := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      have h1 := hSL x hxL
      have h2 := hSR x hxR
      omega
    refine ⟨hDisj, fun ⟨y, hyR⟩ hEq => ?_⟩
    exact Finset.disjoint_left.mp hDisj (hEq ▸ hyR) hyR

/-- Theorem 2 (Monotone Coarse-Order Blocked-Bloom Filter Zero-FN Soundness):
    If `lc < j0` and bit `qL = lc >>> sh` is set in lane word `blk` (`blk.testBit qL = true`),
    then `qL ≤ j0 >>> sh` and querying the prefix mask `(1 <<< ((j0 >>> sh) + 1)) - 1`
    ALWAYS returns nonzero (`blk &&& ((1 <<< ((j0 >>> sh) + 1)) - 1) ≠ 0`), guaranteeing 0 false negatives! -/
theorem monotone_shift_order_bloom_zero_fn (lc j0 sh blk : ℕ)
    (hLt : lc < j0) (hBit : blk &&& (1 <<< (lc >>> sh)) ≠ 0) :
    (lc >>> sh ≤ j0 >>> sh) ∧
    (blk &&& ((1 <<< ((j0 >>> sh) + 1)) - 1) ≠ 0) := by
  have hLe : lc >>> sh ≤ j0 >>> sh := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right (Nat.le_of_lt hLt)
  refine ⟨hLe, ?_⟩
  have hTest : blk.testBit (lc >>> sh) = true := by
    by_contra hF
    have hFalse : blk.testBit (lc >>> sh) = false := Bool.eq_false_iff.mpr hF
    apply hBit
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases hk : lc >>> sh = k
    · subst hk; simp [hFalse]
    · simp [hk]
  intro hZero
  have hK := congrArg (fun x => x.testBit (lc >>> sh)) hZero
  rw [Nat.testBit_and, hTest, Nat.zero_testBit, Bool.true_and] at hK
  have hMask : ((1 <<< ((j0 >>> sh) + 1)) - 1).testBit (lc >>> sh) = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  rw [hMask] at hK
  exact Bool.noConfusion hK

/-- Theorem 3 (Inhomogeneous Linear Cokernel MITM Zero-FN Completeness):
    Extends `#59` (`cokernel_mitm_split_zero_fn`) to arbitrary inhomogeneous planted targets `s_target`
    (such as live startup controls `C1..C8` in `c41_super` / `c42_super_monotone`). -/
theorem inhom_linear_cokernel_mitm_zero_fn {ρ α β K : Type*}
    [Fintype α] [Fintype β] [AddCommGroup K]
    (M_side : ρ → α → ZMod 2) (M_opp : ρ → β → ZMod 2)
    (π : (ρ → ZMod 2) →+ K) (hKer : ∀ u : β → ZMod 2, π (matVec63 M_opp u) = 0)
    (vL vR : α → ZMod 2) (u : β → ZMod 2) (s_target : ρ → ZMod 2)
    (hCode : matVec63 M_side (vL + vR) + matVec63 M_opp u = s_target) :
    π (matVec63 M_side vL + s_target) = π (matVec63 M_side vR) := by
  have hEq : matVec63 M_side vL + s_target = matVec63 M_side vR + matVec63 M_opp u := by
    rw [← hCode, L_matVec63_add]
    ext r
    simp only [Pi.add_apply]
    have hz : ∀ a b c : ZMod 2, a + (a + b + c) = b + c := by decide
    exact hz (matVec63 M_side vL r) (matVec63 M_side vR r) (matVec63 M_opp u r)
  rw [hEq, map_add, hKer u, add_zero]

/-- Mandatory Sharpness Mutant (`M63`):
    Omitting `CaseB` (`anc_start < j0 < anc_end ≤ j_last`) misses the valid sorted mixed-corner
    tuple `(anc_start=0, i0=0, lc=1, j0=5, j_last=12, anc_end=10, n_act=20)`, which satisfies
    all slice ordering hypotheses yet violates BOTH `CaseA` (`10 ≤ 5`) and `CaseC` (`12 < 10`)! -/
theorem mutant_M63_dropping_case_b_misses_mixed_corner :
    (0 ≤ 0 ∧ 0 < 10 ∧ 0 ≤ 1 ∧ 1 < 5 ∧ 5 ≤ 12 ∧ 12 < 20) ∧
    ¬ (10 ≤ 5) ∧ ¬ (12 < 10) := by
  exact ⟨by decide, by decide, by decide⟩

#print axioms disjoint_3case_slice_partition_exact
#print axioms monotone_shift_order_bloom_zero_fn
#print axioms inhom_linear_cokernel_mitm_zero_fn
#print axioms mutant_M63_dropping_case_b_misses_mixed_corner
