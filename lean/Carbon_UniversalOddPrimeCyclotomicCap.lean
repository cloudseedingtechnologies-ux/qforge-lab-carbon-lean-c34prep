import Mathlib

/-!
# Carbon_UniversalOddPrimeCyclotomicCap — Tier-1 Dual-Kernel Proof #31 (Lean 4.36.0 + nanoda_bin)
Unifies Proof #28 (`p = 3`) and Proof #30 (`Cobalt_OddPrimePlusOneImpossibility`, `δ = 1`) across
EVERY odd prime divisor `p ∣ N` simultaneously:
1. Universal Odd-Prime Coset Cap (`universal_odd_prime_cyclotomic_coset_cap`, Part 1):
   For ANY odd prime `p > 2`, `0 < q`, `1 ≤ n`, `c < p`, and `ValidFonSet (p * q) n A`,
   `2 ^ ((A.filter (fun x : ZMod (p * q) => x.val % p = c)).card - 1) ≤ p * q - 2 ^ (n - 1)`.
   Tightens `v5.1` caps across `g ∈ {3, 5, 7, 13, ...}` at `0` extra GPU registers.
2. Unified Pigeonhole Impossibility Corollary (`universal_odd_prime_cyclotomic_coset_cap`, Part 2):
   Whenever `p * q - 2 ^ (n - 1) < 2 ^ ((n + p - 1) / p - 1)`, NO `ValidFonSet (p * q) n A` exists
   (simultaneously sealing `N = 1025` at `p = 5` and `N = 1026, 1029` at `p = 3`!).
3. Mandatory In-Kernel Sharpness Mutant (`mutant_M31_strict_ineq_fails`):
   Proves exact sharpness (`≤` cannot be tightened to `<`), witnessed at `p = 3, q = 2, N = 6, n = 3`
   with `A = {0, 1, 3} ⊆ ZMod 6` (`2 ^ (2 - 1) = 2 = 6 - 4`).
-/

/-- Exact Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Translation embedding `x ↦ x - a0` normalizing any chosen `a0 ∈ A` to `0`. -/
def translateZeroEmb {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

/-- `p`-th root of unity `exp(2π i k / p) ∈ ℂ`. -/
noncomputable def zetaP (p k : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * (k : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Explicit squared Euclidean norm `re^2 + im^2` on `ℂ`. -/
def myNormSq (z : ℂ) : ℝ :=
  z.re * z.re + z.im * z.im

section HelperLemmas

lemma L0_finset_sum_eq_val_sum {α : Type*} [AddCommMonoid α] [DecidableEq α] (S : Finset α) :
    (∑ x ∈ S, x) = S.val.sum := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.insert_val_of_notMem ha, Multiset.sum_cons, ih]

lemma L1_multiset_sub_sum {N : ℕ} (a0 : ZMod N) (M : Multiset (ZMod N)) :
    (M.map (fun y => y - a0)).sum = M.sum - (M.card : ZMod N) * a0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]
    ring

lemma L2_validFonSet_translate_zero {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) {a0 : ZMod N} (ha0 : a0 ∈ A) :
    (0 : ZMod N) ∈ A.map (translateZeroEmb a0) ∧
    ValidFonSet N n (A.map (translateZeroEmb a0)) := by
  refine ⟨Finset.mem_map.mpr ⟨a0, ha0, sub_self a0⟩, ⟨by simpa using hValid.1, ?_⟩⟩
  intro M' hSupp' hCard' hSum'
  set M : Multiset (ZMod N) := M'.map (fun z => z + a0)
  have hMapBack : M.map (translateZeroEmb a0) = M' := by
    simp only [M, Multiset.map_map, Function.comp_def, translateZeroEmb,
      Function.Embedding.coeFn_mk, add_sub_cancel_right, Multiset.map_id']
  have hSupp : ∀ x ∈ M, x ∈ A := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨z, hzM', rfl⟩
    rcases Finset.mem_map.mp (hSupp' z hzM') with ⟨a, haA, haEq⟩
    have hEq : a = z + a0 := by
      simp only [translateZeroEmb, Function.Embedding.coeFn_mk] at haEq
      linear_combination haEq
    exact hEq ▸ haA
  have hCard : M.card = n := by simpa [M] using hCard'
  have hSum : M.sum = ∑ x ∈ A, x := by
    have hM' : M'.sum = M.sum - (M.card : ZMod N) * a0 := by
      rw [← hMapBack]; exact L1_multiset_sub_sum a0 M
    have hA' : (∑ z ∈ A.map (translateZeroEmb a0), z) = (∑ x ∈ A, x) - (A.card : ZMod N) * a0 := by
      rw [L0_finset_sum_eq_val_sum, L0_finset_sum_eq_val_sum]
      change (A.val.map (fun y => y - a0)).sum = A.val.sum - (A.val.card : ZMod N) * a0
      exact L1_multiset_sub_sum a0 A.val
    rw [hM', hA', hCard, hValid.1] at hSum'
    linear_combination hSum'
  have hMA : M = A.val := hValid.2 M hSupp hCard hSum
  rw [← hMapBack, hMA]
  rfl

lemma L3_powerset_erase_zero_sum_injOn {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A) :
    Set.InjOn (fun W : Finset (ZMod N) => ∑ x ∈ W, x) ((A.erase 0).powerset : Set (Finset (ZMod N))) := by
  intro W1 hW1 W2 hW2 hSumEq
  have hSub1 : W1 ⊆ A.erase 0 := Finset.mem_powerset.mp hW1
  have hSub2 : W2 ⊆ A.erase 0 := Finset.mem_powerset.mp hW2
  by_contra hNe
  have hAsym : ∀ U V : Finset (ZMod N),
      U ⊆ A.erase 0 → V ⊆ A.erase 0 → U ≠ V → U.card ≤ V.card →
      (∑ x ∈ U, x) ≠ (∑ x ∈ V, x) := by
    intro U V hU hV hUV_ne hCardLe hEqUV
    have hV_sub_A : V ⊆ A := hV.trans (Finset.erase_subset 0 A)
    have hU_sub_A : U ⊆ A := hU.trans (Finset.erase_subset 0 A)
    set pad0 : ℕ := V.card - U.card
    set R_rest : Finset (ZMod N) := A \ V
    set M : Multiset (ZMod N) := Multiset.replicate pad0 0 + U.val + R_rest.val
    have hUnion : V ∪ R_rest = A := Finset.union_sdiff_of_subset hV_sub_A
    have hDisj : Disjoint V R_rest := Finset.disjoint_sdiff
    have hSupp : ∀ x ∈ M, x ∈ A := by
      intro x hx
      simp only [M, Multiset.mem_add, Finset.mem_val] at hx
      rcases hx with (hx0 | hxU) | hxR
      · rw [(Multiset.mem_replicate.mp hx0).2]; exact h0
      · exact hU_sub_A hxU
      · exact (Finset.mem_sdiff.mp hxR).1
    have hCard : M.card = n := by
      have hPadAdd : pad0 + U.card = V.card := Nat.sub_add_cancel hCardLe
      have hVR : V.card + R_rest.card = n := by
        rw [← Finset.card_union_of_disjoint hDisj, hUnion, hValid.1]
      simp only [M, Multiset.card_add, Multiset.card_replicate, ← Finset.card_def]
      omega
    have hValA : A.val = V.val + R_rest.val := by
      have hDU : V.disjUnion R_rest hDisj = A := by rw [Finset.disjUnion_eq_union, hUnion]
      rw [← hDU]; rfl
    have hSum : M.sum = ∑ x ∈ A, x := by
      rw [L0_finset_sum_eq_val_sum, hValA, Multiset.sum_add]
      simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add]
      rw [← L0_finset_sum_eq_val_sum U, ← L0_finset_sum_eq_val_sum V, hEqUV]
    have hMA : M = A.val := hValid.2 M hSupp hCard hSum
    have hNonempty : (V \ U).Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      exact hUV_ne (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hEmpty) hCardLe).symm
    obtain ⟨y, hyVU⟩ := hNonempty
    rcases Finset.mem_sdiff.mp hyVU with ⟨hyV, hyNotU⟩
    have hyNe0 : y ≠ 0 := (Finset.mem_erase.mp (hV hyV)).1
    have hyA : y ∈ A := hV_sub_A hyV
    have hyNotM : y ∉ M := by
      simp only [M, Multiset.mem_add, Finset.mem_val, not_or]
      refine ⟨⟨fun hRep => hyNe0 (Multiset.mem_replicate.mp hRep).2, hyNotU⟩,
              fun hRest => (Finset.mem_sdiff.mp hRest).2 hyV⟩
    exact hyNotM (hMA ▸ Finset.mem_def.mp hyA)
  by_cases hLe : W1.card ≤ W2.card
  · exact hAsym W1 W2 hSub1 hSub2 hNe hLe hSumEq
  · exact hAsym W2 W1 hSub2 hSub1 (Ne.symm hNe) (by omega) hSumEq.symm

/-- L4: Root-of-unity algebra for `zetaP p k`. -/
lemma L4_zetaP_zero (p : ℕ) : zetaP p 0 = 1 := by
  simp [zetaP]

lemma L4_zetaP_add (p a b : ℕ) : zetaP p (a + b) = zetaP p a * zetaP p b := by
  unfold zetaP
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma L4_zetaP_pow (p k m : ℕ) : (zetaP p k) ^ m = zetaP p (k * m) := by
  induction m with
  | zero => simp [L4_zetaP_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← L4_zetaP_add, show k * n + k = k * (n + 1) by ring]

lemma L4_zetaP_pow_p {p : ℕ} (hp : 0 < p) (k : ℕ) : (zetaP p k) ^ p = 1 := by
  rw [L4_zetaP_pow]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hArg : (2 * Real.pi * ((k * p : ℕ) : ℝ) / (p : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp [hpR]
  unfold zetaP
  rw [hArg]
  have hExpTwoPi : ∀ m : ℕ, Complex.exp ((((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      have hSplit :
          ((((r + 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
          ((((r : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) +
            ((Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [hSplit, Complex.exp_add, ih, one_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      norm_num
  exact hExpTwoPi k

lemma L4_zetaP_period {p : ℕ} (hp : 0 < p) (k m : ℕ) :
    (zetaP p k) ^ m = (zetaP p k) ^ (m % p) := by
  have hDiv : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
  conv_lhs => rw [hDiv]
  rw [pow_add, pow_mul, L4_zetaP_pow_p hp k, one_pow, one_mul]

lemma L4_zetaP_ne_one {p j : ℕ} (hp2 : 2 < p) (hjPos : 0 < j) (hjLt : j < p)
    (hOdd : p % 2 = 1) : zetaP p j ≠ 1 := by
  set θ : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
  have hEuler : zetaP p j = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    unfold zetaP
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hSinNe0 : Real.sin θ ≠ 0 := by
    by_cases hHalf : 2 * j < p
    · have h0lt : 0 < θ := div_pos (mul_pos (by linarith) (Nat.cast_pos.mpr hjPos)) hpR
      have hltPi : θ < Real.pi := by
        rw [div_lt_iff₀ hpR]
        have h2j : (2 * (j : ℝ)) < (p : ℝ) := by exact_mod_cast hHalf
        nlinarith
      exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h0lt hltPi)
    · have hGt : p < 2 * j := by omega
      have h0lt : 0 < 2 * Real.pi - θ := by
        have hlt2 : θ < 2 * Real.pi := by
          rw [div_lt_iff₀ hpR]
          have hjR : (j : ℝ) < (p : ℝ) := by exact_mod_cast hjLt
          nlinarith
        linarith
      have hltPi : 2 * Real.pi - θ < Real.pi := by
        have hgtPi : Real.pi < θ := by
          rw [lt_div_iff₀ hpR]
          have h2j : (p : ℝ) < 2 * (j : ℝ) := by exact_mod_cast hGt
          nlinarith
        linarith
      have hPosSub : 0 < Real.sin (2 * Real.pi - θ) :=
        Real.sin_pos_of_pos_of_lt_pi h0lt hltPi
      rw [Real.sin_two_pi_sub] at hPosSub
      linarith
  intro hEq1
  have hIm : (zetaP p j).im = (1 : ℂ).im := congrArg Complex.im hEq1
  rw [hEuler] at hIm
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, Complex.one_im] at hIm
  exact hSinNe0 hIm

lemma L4_sum_zetaP_mul {p : ℕ} (hp2 : 2 < p) (hOdd : p % 2 = 1)
    {k : ℕ} (hkPos : 0 < k) (hkLt : k < p) (q : ℕ) :
    (∑ r ∈ Finset.range (p * q), (zetaP p k) ^ r) = 0 := by
  have hSubNe0 : zetaP p k - 1 ≠ 0 :=
    sub_ne_zero.mpr (L4_zetaP_ne_one hp2 hkPos hkLt hOdd)
  have hTele : (zetaP p k - 1) * (∑ r ∈ Finset.range (p * q), (zetaP p k) ^ r) =
      (zetaP p k) ^ (p * q) - 1 := by
    induction (p * q) with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  rw [pow_mul, L4_zetaP_pow_p (by omega : 0 < p) k, one_pow, sub_self] at hTele
  exact (mul_eq_zero.mp hTele).resolve_left hSubNe0

/-- L5: Elementary monic polynomial root factorization proving `∏ j ∈ Ico 1 p, (1 + zetaP p j) = 1`. -/
lemma L5_prod_X_sub_C_dvd {S : Finset ℂ} {Q : Polynomial ℂ}
    (hRoots : ∀ z ∈ S, Polynomial.eval z Q = 0) :
    (∏ z ∈ S, (Polynomial.X - Polynomial.C z)) ∣ Q := by
  induction S using Finset.induction_on generalizing Q with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨Q1, hQ1⟩ := Polynomial.dvd_iff_isRoot.mpr (hRoots a (Finset.mem_insert_self a s))
    have hRootsQ1 : ∀ z ∈ s, Polynomial.eval z Q1 = 0 := by
      intro z hz
      have hzNeA : z - a ≠ 0 := sub_ne_zero.mpr (fun hEq => ha (hEq ▸ hz))
      have h0 : Polynomial.eval z Q = 0 := hRoots z (Finset.mem_insert_of_mem hz)
      rw [hQ1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at h0
      exact (mul_eq_zero.mp h0).resolve_left hzNeA
    obtain ⟨Q2, hQ2⟩ := ih hRootsQ1
    exact ⟨Q2, by rw [hQ1, hQ2, ← mul_assoc]⟩

lemma L5_monic_and_deg_prod_X_sub_C (S : Finset ℂ) :
    (∏ z ∈ S, (Polynomial.X - Polynomial.C z)).Monic ∧
    (∏ z ∈ S, (Polynomial.X - Polynomial.C z)).natDegree = S.card ∧
    ∀ w : ℂ, Polynomial.eval w (∏ z ∈ S, (Polynomial.X - Polynomial.C z)) =
      ∏ z ∈ S, (w - z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rcases ih with ⟨hMonS, hDegS, hEvalS⟩
    have hMonA : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨hMonA.mul hMonS, ?_, ?_⟩
    · rw [hMonA.natDegree_mul hMonS, Polynomial.natDegree_X_sub_C, hDegS, add_comm]
    · intro w
      rw [Finset.prod_insert ha, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, hEvalS w]

lemma L5_prod_one_add_zetaP_eq_one {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    (∏ j ∈ Finset.Ico 1 p, (1 + zetaP p j)) = 1 := by
  have hOdd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hInj : Set.InjOn (zetaP p) (Finset.range p : Set ℕ) := by
    intro a ha b hb hEq
    have haLt : a < p := Finset.mem_range.mp ha
    have hbLt : b < p := Finset.mem_range.mp hb
    by_contra hNe
    have hWlog : ∀ u v : ℕ, u < v → v < p → zetaP p u ≠ zetaP p v := by
      intro u v huv hvp hUV
      have hSplit : v = u + (v - u) := by omega
      rw [hSplit, L4_zetaP_add] at hUV
      have hU_ne0 : zetaP p u ≠ 0 := Complex.exp_ne_zero _
      have hOne : zetaP p (v - u) = 1 :=
        mul_left_cancel₀ hU_ne0 (by linear_combination hUV.symm)
      exact L4_zetaP_ne_one hp2 (by omega) (by omega) hOdd hOne
    by_cases hlt : a < b
    · exact hWlog a b hlt hbLt hEq
    · exact hWlog b a (by omega) haLt hEq.symm
  set S : Finset ℂ := (Finset.range p).image (zetaP p)
  have hSCard : S.card = p := by rw [Finset.card_image_of_injOn hInj, Finset.card_range]
  set P : Polynomial ℂ := Polynomial.X ^ p - Polynomial.C 1
  have hMonP : P.Monic := Polynomial.monic_X_pow_sub_C (1 : ℂ) hp.ne_zero
  have hDegP : P.natDegree = p := Polynomial.natDegree_X_pow_sub_C 1
  have hRootsP : ∀ z ∈ S, Polynomial.eval z P = 0 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, L4_zetaP_pow_p (by omega : 0 < p) j, sub_self]
  obtain ⟨R, hPR⟩ := L5_prod_X_sub_C_dvd hRootsP
  obtain ⟨hMonF, hDegF, hEvalF⟩ := L5_monic_and_deg_prod_X_sub_C S
  set F : Polynomial ℂ := ∏ z ∈ S, (Polynomial.X - Polynomial.C z)
  have hR_ne0 : R ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hPR; exact hMonP.ne_zero hPR
  have hDegSum : P.natDegree = F.natDegree + R.natDegree := by
    rw [hPR, Polynomial.natDegree_mul hMonF.ne_zero hR_ne0]
  have hRDeg0 : R.natDegree = 0 := by omega
  have hREqC : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hRDeg0
  have hLeadEq : P.leadingCoeff = F.leadingCoeff * R.leadingCoeff := by
    rw [hPR, Polynomial.leadingCoeff_mul]
  rw [hMonP.leadingCoeff, hMonF.leadingCoeff, one_mul, Polynomial.leadingCoeff, hRDeg0] at hLeadEq
  have hPF : P = F := by
    rw [hPR, hREqC, ← hLeadEq, Polynomial.C_1, mul_one]
  have hEvalEq : Polynomial.eval (-1 : ℂ) P = Polynomial.eval (-1 : ℂ) F := by rw [hPF]
  have hNeg1Odd : (-1 : ℂ) ^ p = -1 := by
    have hpSplit : p = 2 * (p / 2) + 1 := by omega
    rw [hpSplit, pow_add, pow_mul]
    norm_num
  have hLHS : Polynomial.eval (-1 : ℂ) P = -2 := by
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, hNeg1Odd]
    norm_num
  rw [hLHS, hEvalF (-1), Finset.prod_image hInj] at hEvalEq
  have hRangeSplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0NotIco : (0 : ℕ) ∉ Finset.Ico 1 p := by simp
  rw [hRangeSplit, Finset.prod_insert h0NotIco, L4_zetaP_zero] at hEvalEq
  have hSignPull :
      (∏ x ∈ Finset.Ico 1 p, ((-1 : ℂ) - zetaP p x)) =
      (-1 : ℂ) ^ (Finset.Ico 1 p).card * ∏ x ∈ Finset.Ico 1 p, (1 + zetaP p x) := by
    have hRewrite :
        (∏ x ∈ Finset.Ico 1 p, ((-1 : ℂ) - zetaP p x)) =
        ∏ x ∈ Finset.Ico 1 p, ((-1 : ℂ) * (1 + zetaP p x)) :=
      Finset.prod_congr rfl (fun _ _ => by ring)
    rw [hRewrite, Finset.prod_mul_distrib, Finset.prod_const]
  have hCardIco : (Finset.Ico 1 p).card = 2 * (p / 2) := by
    rw [Nat.card_Ico]
    omega
  rw [hSignPull, hCardIco, pow_mul] at hEvalEq
  have hSimpNeg1 : ((-1 : ℂ) ^ 2) ^ (p / 2) = 1 := by norm_num
  rw [hSimpNeg1, one_mul] at hEvalEq
  have hCancel : (-2 : ℂ) * (∏ j ∈ Finset.Ico 1 p, (1 + zetaP p j)) = (-2 : ℂ) * 1 := by
    linear_combination -hEvalEq
  exact mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) hCancel

/-- L6: Dichotomy `∏ k ∈ Ico 1 p, (1 + (zetaP p k)^b) = if b % p = 0 then 2^(p-1) else 1`. -/
lemma L6_prod_k_one_add_zetaP_pow {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) (b : ℕ) :
    (∏ k ∈ Finset.Ico 1 p, (1 + (zetaP p k) ^ b)) =
      if b % p = 0 then (2 : ℂ) ^ (p - 1) else 1 := by
  by_cases hMod0 : b % p = 0
  · simp only [hMod0, ↓reduceIte]
    have hTerms : ∀ k ∈ Finset.Ico 1 p, (1 : ℂ) + (zetaP p k) ^ b = 2 := by
      intro k _
      rw [L4_zetaP_period (by omega : 0 < p) k b, hMod0, pow_zero]
      norm_num
    rw [Finset.prod_congr rfl hTerms, Finset.prod_const, Nat.card_Ico]
  · simp only [hMod0, ↓reduceIte]
    have hNotDvdB : ¬ (p ∣ b) := fun hDvd => hMod0 (Nat.mod_eq_zero_of_dvd hDvd)
    have hInj : Set.InjOn (fun k : ℕ => (k * b) % p) (Finset.Ico 1 p : Set ℕ) := by
      intro k1 hk1 k2 hk2 hEqMod
      rcases Finset.mem_Ico.mp hk1 with ⟨_, hk1Lt⟩
      rcases Finset.mem_Ico.mp hk2 with ⟨_, hk2Lt⟩
      by_contra hNe
      have hWlog : ∀ u v : ℕ, u < v → v < p → (u * b) % p ≠ (v * b) % p := by
        intro u v huv hvp hModUV
        have hDvdDiff : p ∣ (v - u) * b := by
          have hSubMul : (v - u) * b = v * b - u * b := Nat.sub_mul v u b
          rw [hSubMul]
          have h1 := Nat.div_add_mod (v * b) p
          have h2 := Nat.div_add_mod (u * b) p
          refine ⟨v * b / p - u * b / p, ?_⟩
          have hDivGe : u * b / p ≤ v * b / p := Nat.div_le_div_right (Nat.mul_le_mul_right b (by omega))
          rw [Nat.mul_sub_left_distrib]
          omega
        rcases hp.dvd_mul.mp hDvdDiff with hDvdVU | hDvdB
        · have hLe : p ≤ v - u := Nat.le_of_dvd (by omega) hDvdVU
          omega
        · exact hNotDvdB hDvdB
      by_cases hlt : k1 < k2
      · exact hWlog k1 k2 hlt hk2Lt hEqMod
      · exact hWlog k2 k1 (by omega) hk1Lt hEqMod.symm
    have hSub : (Finset.Ico 1 p).image (fun k : ℕ => (k * b) % p) ⊆ Finset.Ico 1 p := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkLt⟩
      refine Finset.mem_Ico.mpr ⟨?_, Nat.mod_lt _ (by omega)⟩
      by_contra h0
      have hModEq0 : (k * b) % p = 0 := by omega
      rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hModEq0) with hDvdK | hDvdB
      · have hLe : p ≤ k := Nat.le_of_dvd (by omega) hDvdK
        omega
      · exact hNotDvdB hDvdB
    have hImgEq : (Finset.Ico 1 p).image (fun k : ℕ => (k * b) % p) = Finset.Ico 1 p :=
      Finset.eq_of_subset_of_card_le hSub (by rw [Finset.card_image_of_injOn hInj])
    have hStep :
        (∏ k ∈ Finset.Ico 1 p, (1 + (zetaP p k) ^ b)) =
        ∏ k ∈ Finset.Ico 1 p, (1 + zetaP p ((k * b) % p)) := by
      refine Finset.prod_congr rfl (fun k _ => ?_)
      have hPowEq : (zetaP p k) ^ b = zetaP p ((k * b) % p) := by
        calc (zetaP p k) ^ b = zetaP p (k * b) := L4_zetaP_pow p k b
          _ = zetaP p (1 * (k * b)) := by rw [one_mul]
          _ = (zetaP p 1) ^ (k * b) := (L4_zetaP_pow p 1 (k * b)).symm
          _ = (zetaP p 1) ^ ((k * b) % p) := L4_zetaP_period (by omega : 0 < p) 1 (k * b)
          _ = zetaP p (1 * ((k * b) % p)) := L4_zetaP_pow p 1 ((k * b) % p)
          _ = zetaP p ((k * b) % p) := by rw [one_mul]
      rw [hPowEq]
    rw [hStep]
    have hProdImg : (∏ r ∈ (Finset.Ico 1 p).image (fun k : ℕ => (k * b) % p), (1 + zetaP p r)) =
        ∏ k ∈ Finset.Ico 1 p, (1 + zetaP p ((k * b) % p)) := Finset.prod_image hInj
    rw [← hProdImg, hImgEq]
    exact L5_prod_one_add_zetaP_eq_one hp hp2

/-- L7: Norm properties (`myNormSq (zetaP p k ^ r) = 1`, multiplicativity, Cauchy-Schwarz). -/
lemma L7_myNormSq_mul (z w : ℂ) : myNormSq (z * w) = myNormSq z * myNormSq w := by
  simp only [myNormSq, Complex.mul_re, Complex.mul_im]; ring

lemma L7_myNormSq_prod {α : Type*} (S : Finset α) (f : α → ℂ) :
    myNormSq (∏ x ∈ S, f x) = ∏ x ∈ S, myNormSq (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [myNormSq]
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, L7_myNormSq_mul, ih]

lemma L7_myNormSq_zetaP_pow (p k r : ℕ) : myNormSq ((zetaP p k) ^ r) = 1 := by
  rw [L4_zetaP_pow]
  set θ : ℝ := 2 * Real.pi * ((k * r : ℕ) : ℝ) / (p : ℝ)
  have hEuler : zetaP p (k * r) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    unfold zetaP
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hEuler]
  simp only [myNormSq, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add]
  linarith [Real.cos_sq_add_sin_sq θ]

lemma L7_myNormSq_sum_le_card_sq {α : Type*} (S : Finset α) (f : α → ℂ)
    (hUnit : ∀ x ∈ S, myNormSq (f x) ≤ 1) :
    myNormSq (∑ x ∈ S, f x) ≤ (S.card : ℝ) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [myNormSq]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    set w : ℂ := f a
    set z : ℂ := ∑ x ∈ s, f x
    have hw : myNormSq w ≤ 1 := hUnit a (Finset.mem_insert_self a s)
    have hz : myNormSq z ≤ (s.card : ℝ) ^ 2 :=
      ih (fun x hx => hUnit x (Finset.mem_insert_of_mem hx))
    have hNz : 0 ≤ myNormSq z := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hId : (z.re * w.re + z.im * w.im) ^ 2 + (z.re * w.im - z.im * w.re) ^ 2 =
        myNormSq z * myNormSq w := by dsimp only [myNormSq]; ring
    have hSqLe : (z.re * w.re + z.im * w.im) ^ 2 ≤ (s.card : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
    have hCrossLe : z.re * w.re + z.im * w.im ≤ (s.card : ℝ) := by
      by_contra hNotLe
      have hGt : (s.card : ℝ) < z.re * w.re + z.im * w.im := lt_of_not_ge hNotLe
      have hk0 : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg s.card
      nlinarith
    have hExpand : myNormSq (w + z) =
        myNormSq z + myNormSq w + 2 * (z.re * w.re + z.im * w.im) := by
      simp only [myNormSq, Complex.add_re, Complex.add_im]; ring
    push_cast
    nlinarith

lemma L8_prod_one_add_eq_sum_powerset {α : Type*} [DecidableEq α]
    (B : Finset α) (f : α → ℕ) (z : ℂ) :
    (∏ b ∈ B, (1 + z ^ f b)) = ∑ W ∈ B.powerset, z ^ (∑ b ∈ W, f b) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih]
    have hPowSplit : (insert a s).powerset = s.powerset ∪ s.powerset.image (insert a) := by
      ext W
      simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hSub
        by_cases haW : a ∈ W
        · right
          refine ⟨W.erase a, ?_, Finset.insert_erase haW⟩
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxa, hxW⟩
          rcases Finset.mem_insert.mp (hSub hxW) with rfl | hxs
          · exact False.elim (hxa rfl)
          · exact hxs
        · left
          intro x hxW
          rcases Finset.mem_insert.mp (hSub hxW) with rfl | hxs
          · exact False.elim (haW hxW)
          · exact hxs
      · rintro (hSub | ⟨U, hUSub, rfl⟩)
        · exact hSub.trans (Finset.subset_insert a s)
        · exact Finset.insert_subset_insert a hUSub
    have hDisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro W hW1 hW2
      have haNotW : a ∉ W := fun haW => ha (Finset.mem_powerset.mp hW1 haW)
      rcases Finset.mem_image.mp hW2 with ⟨U, _, hUW⟩
      exact haNotW (hUW ▸ Finset.mem_insert_self a U)
    have hInj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro U1 hU1 U2 hU2 hEq
      have ha1 : a ∉ U1 := fun h => ha (Finset.mem_powerset.mp hU1 h)
      have ha2 : a ∉ U2 := fun h => ha (Finset.mem_powerset.mp hU2 h)
      have hEr := congrArg (fun T : Finset α => T.erase a) hEq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using hEr
    have hShift :
        (∑ U ∈ s.powerset, z ^ (∑ b ∈ insert a U, f b)) =
        ∑ U ∈ s.powerset, z ^ f a * z ^ (∑ b ∈ U, f b) := by
      refine Finset.sum_congr rfl (fun U hU => ?_)
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      rw [Finset.sum_insert haU, pow_add]
    rw [hPowSplit, Finset.sum_union hDisj, Finset.sum_image hInj, hShift, ← Finset.mul_sum]
    ring

lemma L7_prod_le_prod_nonneg {α : Type*} (S : Finset α) (f g : α → ℝ)
    (h0 : ∀ x ∈ S, 0 ≤ f x) (hle : ∀ x ∈ S, f x ≤ g x) :
    (∏ x ∈ S, f x) ≤ ∏ x ∈ S, g x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hle a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
    have hgs : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x :=
      ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
         (fun x hx => hle x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hfga hgs hfs (le_trans hfa hfga)

/-- L9: Zero-normalized universal odd-prime bound (`0 ∈ A`):
    `2 ^ ((A.erase 0).filter (·.val % p = 0)).card ≤ p * q - 2 ^ (n - 1)`. -/
lemma L9_zero_normalized_odd_prime_cap {p q n : ℕ}
    (hp : Nat.Prime p) (hp2 : 2 < p) (hq : 0 < q) (_hn : 1 ≤ n)
    {A : Finset (ZMod (p * q))} (hValid : ValidFonSet (p * q) n A) (h0 : (0 : ZMod (p * q)) ∈ A) :
    2 ^ (((A.erase 0).filter (fun x : ZMod (p * q) => x.val % p = 0)).card) ≤
      p * q - 2 ^ (n - 1) := by
  have hOdd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hNPos : 0 < p * q := Nat.mul_pos (by omega) hq
  have _ : NeZero (p * q) := ⟨Nat.ne_of_gt hNPos⟩
  set B : Finset (ZMod (p * q)) := A.erase 0
  have hBCard : B.card = n - 1 := by rw [Finset.card_erase_of_mem h0, hValid.1]
  have hInj := L3_powerset_erase_zero_sum_injOn hValid h0
  set Img : Finset (ZMod (p * q)) := B.powerset.image (fun W : Finset (ZMod (p * q)) => ∑ b ∈ W, b)
  set Miss : Finset (ZMod (p * q)) := Finset.univ \ Img
  have hImgCard : Img.card = 2 ^ (n - 1) := by
    rw [Finset.card_image_of_injOn hInj, Finset.card_powerset, hBCard]
  have hMissCard : Miss.card = p * q - 2 ^ (n - 1) := by
    have hU : Img.card + Miss.card = (Finset.univ : Finset (ZMod (p * q))).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ Img)]
    rw [Finset.card_univ, ZMod.card (p * q), hImgCard] at hU
    omega
  have hDvdP : p ∣ p * q := ⟨q, rfl⟩
  have hPerK : ∀ k ∈ Finset.Ico 1 p,
      myNormSq (∏ b ∈ B, (1 + (zetaP p k) ^ b.val)) ≤ ((p * q - 2 ^ (n - 1) : ℕ) : ℝ) ^ 2 := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkLt⟩
    have hUniv0 : (∑ r : ZMod (p * q), (zetaP p k) ^ r.val) = 0 := by
      have hBij : (∑ r ∈ (Finset.univ : Finset (ZMod (p * q))), (zetaP p k) ^ r.val) =
          ∑ r ∈ Finset.range (p * q), (zetaP p k) ^ r := by
        refine Finset.sum_bij (fun (r : ZMod (p * q)) _ => r.val) ?_ ?_ ?_ ?_
        · intro r _; exact Finset.mem_range.mpr (ZMod.val_lt r)
        · intro r1 _ r2 _ hEq; exact ZMod.val_injective (p * q) hEq
        · intro m hm
          have hmLt : m < p * q := Finset.mem_range.mp hm
          refine ⟨(m : ZMod (p * q)), Finset.mem_univ _, ?_⟩
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmLt]
        · intro _ _; rfl
      rw [hBij]
      exact L4_sum_zetaP_mul hp2 hOdd (by omega) hkLt q
    have hEqNegMiss :
        (∏ b ∈ B, (1 + (zetaP p k) ^ b.val)) = - (∑ r ∈ Miss, (zetaP p k) ^ r.val) := by
      rw [L8_prod_one_add_eq_sum_powerset B ZMod.val (zetaP p k)]
      have hModCongr :
          (∑ W ∈ B.powerset, (zetaP p k) ^ (∑ b ∈ W, b.val)) =
          ∑ W ∈ B.powerset, (zetaP p k) ^ ((∑ b ∈ W, b : ZMod (p * q)).val) := by
        refine Finset.sum_congr rfl (fun W _ => ?_)
        have hCast : (((∑ b ∈ W, b.val : ℕ) : ZMod (p * q))) = ∑ b ∈ W, b := by
          push_cast
          exact Finset.sum_congr rfl (fun b _ => ZMod.natCast_zmod_val b)
        have hVal : ((∑ b ∈ W, b : ZMod (p * q))).val = (∑ b ∈ W, b.val) % (p * q) := by
          rw [← hCast, ZMod.val_natCast]
        rw [L4_zetaP_period (by omega) k (∑ b ∈ W, b.val),
          L4_zetaP_period (by omega) k ((∑ b ∈ W, b).val), hVal, Nat.mod_mod_of_dvd _ hDvdP]
      rw [hModCongr]
      have hImgSum : (∑ r ∈ Img, (zetaP p k) ^ r.val) =
          ∑ W ∈ B.powerset, (zetaP p k) ^ ((∑ b ∈ W, b : ZMod (p * q)).val) :=
        Finset.sum_image hInj
      rw [← hImgSum]
      have hSplit : (∑ r ∈ Img, (zetaP p k) ^ r.val) + (∑ r ∈ Miss, (zetaP p k) ^ r.val) = 0 := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ Img)]
        exact hUniv0
      linear_combination hSplit
    rw [hEqNegMiss]
    have hNeg : myNormSq (- (∑ r ∈ Miss, (zetaP p k) ^ r.val)) =
        myNormSq (∑ r ∈ Miss, (zetaP p k) ^ r.val) := by
      simp only [myNormSq, Complex.neg_re, Complex.neg_im]; ring
    rw [hNeg, ← hMissCard]
    exact L7_myNormSq_sum_le_card_sq Miss (fun r => (zetaP p k) ^ r.val)
      (fun r _ => le_of_eq (L7_myNormSq_zetaP_pow p k r.val))
  set B0 : Finset (ZMod (p * q)) := B.filter (fun x : ZMod (p * q) => x.val % p = 0)
  have hProdBound :
      (∏ k ∈ Finset.Ico 1 p, myNormSq (∏ b ∈ B, (1 + (zetaP p k) ^ b.val))) ≤
      ∏ _k ∈ Finset.Ico 1 p, (((p * q - 2 ^ (n - 1) : ℕ) : ℝ) ^ 2) :=
    L7_prod_le_prod_nonneg (Finset.Ico 1 p)
      (fun k => myNormSq (∏ b ∈ B, (1 + (zetaP p k) ^ b.val)))
      (fun _ => (((p * q - 2 ^ (n - 1) : ℕ) : ℝ) ^ 2))
      (fun _ _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) hPerK
  have hCollapseLHS :
      (∏ k ∈ Finset.Ico 1 p, ∏ b ∈ B, (1 + (zetaP p k) ^ b.val)) =
      (((2 ^ B0.card) ^ (p - 1) : ℕ) : ℂ) := by
    rw [Finset.prod_comm]
    have hInner :
        (∏ b ∈ B, ∏ k ∈ Finset.Ico 1 p, (1 + (zetaP p k) ^ b.val)) =
        ∏ b ∈ B, (if b.val % p = 0 then (2 : ℂ) ^ (p - 1) else 1) :=
      Finset.prod_congr rfl (fun b _ => L6_prod_k_one_add_zetaP_pow hp hp2 b.val)
    rw [hInner, ← Finset.prod_filter, Finset.prod_const]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
  have hLHSNorm :
      (∏ k ∈ Finset.Ico 1 p, myNormSq (∏ b ∈ B, (1 + (zetaP p k) ^ b.val))) =
      ((((2 ^ B0.card) ^ (p - 1) : ℕ) : ℝ)) ^ 2 := by
    rw [← L7_myNormSq_prod, hCollapseLHS]
    simp only [myNormSq, Complex.natCast_re, Complex.natCast_im]
    ring
  have hRHSNorm :
      (∏ _k ∈ Finset.Ico 1 p, (((p * q - 2 ^ (n - 1) : ℕ) : ℝ) ^ 2)) =
      ((((p * q - 2 ^ (n - 1)) ^ (p - 1) : ℕ) : ℝ)) ^ 2 := by
    rw [Finset.prod_const, Nat.card_Ico]
    push_cast
    rw [← pow_mul, mul_comm 2 (p - 1), pow_mul]
  rw [hLHSNorm, hRHSNorm] at hProdBound
  have hPowNatLe : (2 ^ B0.card) ^ (p - 1) ≤ (p * q - 2 ^ (n - 1)) ^ (p - 1) := by
    by_contra hNot
    have hGtR : ((((p * q - 2 ^ (n - 1)) ^ (p - 1) : ℕ) : ℝ)) <
        ((((2 ^ B0.card) ^ (p - 1) : ℕ) : ℝ)) := Nat.cast_lt.mpr (lt_of_not_ge hNot)
    have h0R : (0 : ℝ) ≤ ((((p * q - 2 ^ (n - 1)) ^ (p - 1) : ℕ) : ℝ)) := Nat.cast_nonneg _
    nlinarith
  by_contra hNotBase
  have hStrictPow : (p * q - 2 ^ (n - 1)) ^ (p - 1) < (2 ^ B0.card) ^ (p - 1) :=
    Nat.pow_lt_pow_left (lt_of_not_ge hNotBase) (by omega : p - 1 ≠ 0)
  omega

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet` and this exact theorem signature! -/
theorem universal_odd_prime_cyclotomic_coset_cap :
    (∀ (p q n c : ℕ), Nat.Prime p → 2 < p → 0 < q → 1 ≤ n → c < p →
      ∀ A : Finset (ZMod (p * q)), ValidFonSet (p * q) n A →
        2 ^ ((A.filter (fun x : ZMod (p * q) => x.val % p = c)).card - 1) ≤
          p * q - 2 ^ (n - 1)) ∧
    (∀ (p q n : ℕ), Nat.Prime p → 2 < p → 0 < q → 1 ≤ n →
      p * q - 2 ^ (n - 1) < 2 ^ ((n + p - 1) / p - 1) →
      ¬ ∃ A : Finset (ZMod (p * q)), ValidFonSet (p * q) n A) := by
  have hPart1 : ∀ (p q n c : ℕ), Nat.Prime p → 2 < p → 0 < q → 1 ≤ n → c < p →
      ∀ A : Finset (ZMod (p * q)), ValidFonSet (p * q) n A →
        2 ^ ((A.filter (fun x : ZMod (p * q) => x.val % p = c)).card - 1) ≤
          p * q - 2 ^ (n - 1) := by
    intro p q n c hp hp2 hq hn hc A hValid
    have _ : NeZero (p * q) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) hq)⟩
    set Ac := A.filter (fun x : ZMod (p * q) => x.val % p = c)
    by_cases hEmpty : Ac.card = 0
    · rw [hEmpty]
      simp only [Nat.zero_sub, pow_zero]
      obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by rw [hValid.1]; omega : 0 < A.card)
      obtain ⟨h0', hVal'⟩ := L2_validFonSet_translate_zero hValid ha0
      exact le_trans (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
        (L9_zero_normalized_odd_prime_cap hp hp2 hq hn hVal' h0')
    · obtain ⟨a0, ha0Ac⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hEmpty)
      rcases Finset.mem_filter.mp ha0Ac with ⟨ha0A, ha0Mod⟩
      obtain ⟨h0', hVal'⟩ := L2_validFonSet_translate_zero hValid ha0A
      have hBound := L9_zero_normalized_odd_prime_cap hp hp2 hq hn hVal' h0'
      have hImg : (Ac.erase a0).map (translateZeroEmb a0) =
          (((A.map (translateZeroEmb a0)).erase 0).filter (fun y => y.val % p = 0)) := by
        ext y
        simp only [Ac, Finset.mem_map, Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨hxa0, hxA, hxMod⟩, rfl⟩
          have hyNe0 : translateZeroEmb a0 x ≠ 0 := sub_ne_zero.mpr hxa0
          have hAdd : a0 + translateZeroEmb a0 x = x := add_sub_cancel a0 x
          have hValAdd : x.val = (a0.val + (translateZeroEmb a0 x).val) % (p * q) := by
            conv_lhs => rw [← hAdd]
            exact ZMod.val_add a0 (translateZeroEmb a0 x)
          have hMp : x.val % p = (a0.val + (translateZeroEmb a0 x).val) % p := by
            rw [hValAdd, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]
          have hZeroMod : (translateZeroEmb a0 x).val % p = 0 := by
            rw [hxMod] at hMp
            have h1 : (a0.val % p + (translateZeroEmb a0 x).val % p) % p = a0.val % p := by
              rw [← Nat.add_mod, ← hMp, ha0Mod]
            have hLt1 : a0.val % p < p := Nat.mod_lt _ (by omega)
            have hLt2 : (translateZeroEmb a0 x).val % p < p := Nat.mod_lt _ (by omega)
            by_cases hWrap : a0.val % p + (translateZeroEmb a0 x).val % p < p
            · rw [Nat.mod_eq_of_lt hWrap] at h1; omega
            · have hSub : (a0.val % p + (translateZeroEmb a0 x).val % p) % p =
                  a0.val % p + (translateZeroEmb a0 x).val % p - p := by
                have hEqP : a0.val % p + (translateZeroEmb a0 x).val % p =
                    p * 1 + (a0.val % p + (translateZeroEmb a0 x).val % p - p) := by omega
                conv_lhs => rw [hEqP]
                rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              rw [hSub] at h1; omega
          exact ⟨⟨hyNe0, ⟨x, hxA, rfl⟩⟩, hZeroMod⟩
        · rintro ⟨⟨hyNe0, ⟨x, hxA, rfl⟩⟩, hyMod0⟩
          have hxa0 : x ≠ a0 := fun hS => hyNe0 (hS ▸ sub_self a0)
          have hAdd : a0 + translateZeroEmb a0 x = x := add_sub_cancel a0 x
          have hValAdd : x.val = (a0.val + (translateZeroEmb a0 x).val) % (p * q) := by
            conv_lhs => rw [← hAdd]
            exact ZMod.val_add a0 (translateZeroEmb a0 x)
          have hMp : x.val % p = (a0.val + (translateZeroEmb a0 x).val) % p := by
            rw [hValAdd, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]
          rw [Nat.add_mod, ha0Mod, hyMod0, add_zero, Nat.mod_eq_of_lt hc] at hMp
          exact ⟨x, ⟨hxa0, hxA, hMp⟩, rfl⟩
      have hCardMatch :
          (((A.map (translateZeroEmb a0)).erase 0).filter (fun y => y.val % p = 0)).card =
          Ac.card - 1 := by
        rw [← hImg, Finset.card_map, Finset.card_erase_of_mem ha0Ac]
      rw [← hCardMatch]
      exact hBound
  refine ⟨hPart1, ?_⟩
  rintro p q n hp hp2 hq hn hDeficitLt ⟨A, hValid⟩
  have _ : NeZero (p * q) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) hq)⟩
  have hSumFibers :
      (∑ c : Fin p, (A.filter (fun x : ZMod (p * q) => x.val % p = c.val)).card) = n := by
    have hOne : ∀ x ∈ A,
        (∑ c : Fin p, if x.val % p = c.val then (1 : ℕ) else 0) = 1 := by
      intro x _
      let c0 : Fin p := ⟨x.val % p, Nat.mod_lt _ (by omega)⟩
      rw [← Finset.card_filter]
      have hSing : Finset.univ.filter (fun c : Fin p => x.val % p = c.val) = {c0} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hEq; exact Fin.ext hEq.symm
        · rintro rfl; rfl
      rw [hSing, Finset.card_singleton]
    calc (∑ c : Fin p, (A.filter (fun x : ZMod (p * q) => x.val % p = c.val)).card)
        = ∑ c : Fin p, ∑ x ∈ A, (if x.val % p = c.val then (1 : ℕ) else 0) := by
            refine Finset.sum_congr rfl (fun c _ => Finset.card_filter _ _)
      _ = ∑ x ∈ A, ∑ c : Fin p, (if x.val % p = c.val then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ _x ∈ A, (1 : ℕ) := Finset.sum_congr rfl hOne
      _ = A.card := by simp
      _ = n := hValid.1
  set ceilK : ℕ := (n + p - 1) / p
  have hExistsBig : ∃ c : Fin p, ceilK ≤ (A.filter (fun x => x.val % p = c.val)).card := by
    by_contra hAllLt
    have hEach : ∀ c : Fin p, (A.filter (fun x => x.val % p = c.val)).card ≤ ceilK - 1 := by
      intro c
      have hNot : ¬ (ceilK ≤ (A.filter (fun x => x.val % p = c.val)).card) := fun h => hAllLt ⟨c, h⟩
      omega
    have hSumLe :
        (∑ c : Fin p, (A.filter (fun x => x.val % p = c.val)).card) ≤ p * (ceilK - 1) := by
      calc (∑ c : Fin p, (A.filter (fun x => x.val % p = c.val)).card)
          ≤ ∑ _c : Fin p, (ceilK - 1) := Finset.sum_le_sum (fun c _ => hEach c)
        _ = p * (ceilK - 1) := by simp
    rw [hSumFibers] at hSumLe
    have hCeilPos : 1 ≤ ceilK := by
      dsimp only [ceilK]
      exact Nat.div_pos (by omega) (by omega)
    have hDivMod : p * ceilK + (n + p - 1) % p = n + p - 1 := Nat.div_add_mod (n + p - 1) p
    have hRemLt : (n + p - 1) % p < p := Nat.mod_lt _ (by omega)
    have hMulSub : p * (ceilK - 1) = p * ceilK - p := Nat.mul_sub_left_distrib p ceilK 1 |>.trans (by simp)
    omega
  obtain ⟨c, hcGe⟩ := hExistsBig
  have hPowLe := hPart1 p q n c.val hp hp2 hq hn c.isLt A hValid
  have hMonoPow : 2 ^ (ceilK - 1) ≤
      2 ^ ((A.filter (fun x : ZMod (p * q) => x.val % p = c.val)).card - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Mandatory In-Kernel Sharpness Mutant (`M31`):
    Proves the universal bound is sharp with equality (`≤` cannot be strengthened to `<`),
    witnessed at `p = 3, q = 2` (`N = 6, n = 3`), `A = {0, 1, 3}` (`2 ^ (2 - 1) = 2 = 6 - 4`). -/
theorem mutant_M31_strict_ineq_fails :
    ¬ (∀ (p q n c : ℕ), Nat.Prime p → 2 < p → 0 < q → 1 ≤ n → c < p →
        ∀ A : Finset (ZMod (p * q)), ValidFonSet (p * q) n A →
          2 ^ ((A.filter (fun x : ZMod (p * q) => x.val % p = c)).card - 1) <
            p * q - 2 ^ (n - 1)) := by
  intro hMut
  let A6 : Finset (ZMod (3 * 2)) := {0, 1, 3}
  have hVal6 : ValidFonSet (3 * 2) 3 A6 := by
    refine ⟨by decide, ?_⟩
    intro M hSupp hCard hSum
    rcases Multiset.card_eq_three.mp hCard with ⟨a, b, d, rfl⟩
    have ha : a ∈ A6 := hSupp a (by simp)
    have hb : b ∈ A6 := hSupp b (by simp)
    have hd : d ∈ A6 := hSupp d (by simp)
    revert hSum
    fin_cases ha <;> fin_cases hb <;> fin_cases hd <;> decide
  have hBad := hMut 3 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) A6 hVal6
  have hCard2 : (A6.filter (fun x : ZMod 6 => x.val % 3 = 0)).card = 2 := by decide
  change 2 ^ ((A6.filter (fun x : ZMod 6 => x.val % 3 = 0)).card - 1) < 3 * 2 - 2 ^ (3 - 1) at hBad
  rw [hCard2] at hBad
  omega

#print axioms universal_odd_prime_cyclotomic_coset_cap
#print axioms mutant_M31_strict_ineq_fails
