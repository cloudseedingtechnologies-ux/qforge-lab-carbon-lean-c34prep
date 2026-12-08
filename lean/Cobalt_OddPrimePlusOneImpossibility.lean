import Mathlib

/-!
# Cobalt_OddPrimePlusOneImpossibility — Tier-1 Dual-Kernel Proof #30 (Lean 4.36.0 + nanoda_bin)
Discovered and formalized by Cobalt (Antigravity Desktop) in Wave 25!
Machine-certifies the universal Odd-Prime Cyclotomic Norm Pigeonhole Impossibility for `N = 2 ^ (n - 1) + 1`:
1. Universal Theorem (`odd_prime_plus_one_fonollosa_impossible`):
   For ANY `n ≥ 1` and ANY odd prime `p > 2` with `p < n` and `p ∣ (2 ^ (n - 1) + 1)`,
   NO `ValidFonSet (2 ^ (n - 1) + 1) n A` exists!
   Proof: Translation invariance of `ValidFonSet` + Pigeonhole (`p < n`) forces `0 ∈ A'` and a
   nonzero `b* ∈ A' \ {0}` with `p ∣ b*.val`. Evaluating `∏_{b ∈ B} (1 + ζ^{k b}) = -ζ^{k c}`
   over all `k ∈ {1, ..., p - 1}` and multiplying yields `2 ^ ((p - 1) * |B_0|) = 1`
   (using `∏_{m=1}^{p-1} (1 + ζ^m) = Φ_p(-1) = 1` for odd prime `p`), contradicting `1 ≤ |B_0|`!
2. Zero-GPU Analytic Corollary (`n11_N1025_impossible`):
   Instantiates `n = 11, p = 5` (`5 < 11`, `5 ∣ 1025`) to analytically seal **`N = 1,025`**!
   Combined with Proofs #26 (`1016..1023`), #27 (`1024`), and #28 (`1026, 1029`), ALL ELEVEN
   moduli `N ∈ {1016..1026}` (+ `1029`) are formally sealed EMPTY (`N_min(11) ≥ 1,027` in pure Lean!).
3. Mandatory In-Kernel Sharpness Mutant (`mutant_M30_dropping_p_lt_n_allows_N3_n2`):
   Proves `p < n` cannot be dropped: at `n = 2, p = 3, N = 3 = 2^1 + 1`, `A = {0, 1} ⊆ ZMod 3`
   IS a valid `ValidFonSet 3 2 A`!
-/

/-- Exact Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Translation embedding `x ↦ x - a0` normalizing any chosen `a0 ∈ A` to `0`. -/
def translateZeroEmb {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

/-- Primitive `p`-th root of unity `exp(2 π i / p) ∈ ℂ`. -/
noncomputable def zetaP (p : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))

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

lemma L4_prod_one_add_eq_sum_powerset {α : Type*} [DecidableEq α]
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
    rw [hPowSplit, Finset.sum_union hDisj, Finset.sum_image hInj]
    have hShift :
        (∑ U ∈ s.powerset, z ^ (∑ b ∈ insert a U, f b)) =
        z ^ f a * ∑ U ∈ s.powerset, z ^ (∑ b ∈ U, f b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun U hU => ?_)
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      rw [Finset.sum_insert haU, pow_add]
    rw [hShift]
    ring

/-- L5: Periodicity `ζ ^ k = ζ ^ (k % p)` for `ζ = zetaP p`. -/
lemma L5_zetaP_period {p : ℕ} (hp : p ≠ 0) (k : ℕ) :
    (zetaP p) ^ k = (zetaP p) ^ (k % p) := by
  have hPrim : IsPrimitiveRoot (zetaP p) p := Complex.isPrimitiveRoot_exp p hp
  have hDiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
  conv_lhs => rw [hDiv]
  rw [pow_add, pow_mul, hPrim.pow_eq_one, one_pow, one_mul]

/-- L6: Cyclotomic identity `∏_{m ∈ Ico 1 p} (1 + (zetaP p) ^ m) = 1` for every odd prime `p > 2`! -/
lemma L6_prod_one_add_zetaP_eq_one {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    (∏ m ∈ Finset.Ico 1 p, (1 + (zetaP p) ^ m)) = 1 := by
  have hPrim : IsPrimitiveRoot (zetaP p) p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  set ζ : ℂ := zetaP p
  -- Factor `X^p - 1 = ∏_{m < p} (X - C (ζ^m))` in `Polynomial ℂ` via `p` distinct roots!
  set P1 : Polynomial ℂ := Polynomial.X ^ p - Polynomial.C 1
  set P2 : Polynomial ℂ := ∏ m ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ m))
  have hMon1 : P1.Monic := Polynomial.monic_X_pow_sub_C 1 hp.ne_zero
  have hDeg1 : P1.natDegree = p := Polynomial.natDegree_X_pow_sub_C 1
  have hMon2 : P2.Monic := Polynomial.monic_prod_of_monic _ _ (fun m _ => Polynomial.monic_X_sub_C _)
  have hDeg2 : P2.natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun m _ => Polynomial.monic_X_sub_C _)]
    exact (Finset.sum_congr rfl (fun m _ => Polynomial.natDegree_X_sub_C (ζ ^ m))).trans (by simp)
  have hPolyEq : P1 = P2 := by
    have hDiffZero : P1 - P2 = 0 := by
      set rootsFin : Finset ℂ := (Finset.range p).image (fun m => ζ ^ m)
      have hCardRoots : rootsFin.card = p := by
        rw [Finset.card_image_of_injOn hPrim.injOn_pow, Finset.card_range]
      have hEvalZero : ∀ r ∈ rootsFin, Polynomial.eval r (P1 - P2) = 0 := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨m, hm, rfl⟩
        rw [Polynomial.eval_sub]
        have hE1 : Polynomial.eval (ζ ^ m) P1 = 0 := by
          simp only [P1, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C]
          rw [← pow_mul, mul_comm, pow_mul, hPrim.pow_eq_one, one_pow, sub_self]
        have hE2 : Polynomial.eval (ζ ^ m) P2 = 0 := by
          simp only [P2, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          exact Finset.prod_eq_zero hm (sub_self _)
        rw [hE1, hE2, sub_self]
      have hDegLt : (P1 - P2).natDegree < rootsFin.card := by
        rw [hCardRoots]
        by_cases h0 : P1 - P2 = 0
        · rw [h0, Polynomial.natDegree_zero]; omega
        · have hLeadEq : P1.coeff p = P2.coeff p :=
            calc P1.coeff p = P1.coeff P1.natDegree := by rw [hDeg1]
              _ = 1 := hMon1.coeff_natDegree
              _ = P2.coeff P2.natDegree := hMon2.coeff_natDegree.symm
              _ = P2.coeff p := by rw [hDeg2]
          have hLeP : (P1 - P2).natDegree ≤ p := by
            exact le_trans (Polynomial.natDegree_sub_le P1 P2) (by rw [hDeg1, hDeg2]; exact max_le le_rfl le_rfl)
          have hNeP : (P1 - P2).natDegree ≠ p := by
            intro hEqP
            have hNz := Polynomial.leadingCoeff_ne_zero.mpr h0
            rw [Polynomial.leadingCoeff, hEqP, Polynomial.coeff_sub, hLeadEq, sub_self] at hNz
            exact hNz rfl
          omega
      exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (P1 - P2) rootsFin hEvalZero hDegLt
    exact sub_eq_zero.mp hDiffZero
  -- Evaluate `P1 = P2` at `X = -1`!
  have hAtNeg1 := congrArg (Polynomial.eval (-1 : ℂ)) hPolyEq
  simp only [P1, P2, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_prod, Polynomial.eval_C] at hAtNeg1
  have hOdd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hLHS : (-1 : ℂ) ^ p - 1 = -2 := by
    have hpSplit : p = 2 * (p / 2) + 1 := by omega
    rw [hpSplit, pow_add, pow_mul]
    norm_num
  have hRangeSplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0NotMem : (0 : ℕ) ∉ Finset.Ico 1 p := by simp
  rw [hLHS, hRangeSplit, Finset.prod_insert h0NotMem, pow_zero] at hAtNeg1
  have hFactorNeg :
      (∏ m ∈ Finset.Ico 1 p, (-1 - ζ ^ m)) =
      (-1 : ℂ) ^ (p - 1) * (∏ m ∈ Finset.Ico 1 p, (1 + ζ ^ m)) := by
    have hTerm : ∀ m ∈ Finset.Ico 1 p, (-1 - ζ ^ m) = (-1 : ℂ) * (1 + ζ ^ m) := by
      intro m _; ring
    rw [Finset.prod_congr rfl hTerm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
  have hNegEven : (-1 : ℂ) ^ (p - 1) = 1 := by
    have hpEven : p - 1 = 2 * (p / 2) := by omega
    rw [hpEven, pow_mul]
    norm_num
  rw [hFactorNeg, hNegEven, one_mul] at hAtNeg1
  have hCancel : (-2 : ℂ) * (∏ m ∈ Finset.Ico 1 p, (1 + ζ ^ m)) = (-2 : ℂ) * 1 := by
    linear_combination -hAtNeg1
  exact mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) hCancel

/-- L7: For `p ∤ b`, `∏_{k ∈ Ico 1 p} (1 + (zetaP p) ^ (k * b)) = 1` via bijection mod `p`. -/
lemma L7_prod_coprime_eq_one {p b : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) (hb : ¬ (p ∣ b)) :
    (∏ k ∈ Finset.Ico 1 p, (1 + (zetaP p) ^ (k * b))) = 1 := by
  have hBij :
      (∏ k ∈ Finset.Ico 1 p, (1 + (zetaP p) ^ (k * b))) =
      ∏ m ∈ Finset.Ico 1 p, (1 + (zetaP p) ^ m) := by
    refine Finset.prod_bij (fun k _ => (k * b) % p) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkp⟩
      have hLt : (k * b) % p < p := Nat.mod_lt _ hp.pos
      have hNe0 : (k * b) % p ≠ 0 := by
        intro h0
        have hDvd : p ∣ k * b := Nat.dvd_of_mod_eq_zero h0
        rcases hp.dvd_mul.mp hDvd with hkDvd | hbDvd
        · exact Nat.not_dvd_of_pos_of_lt hk1 hkp hkDvd
        · exact hb hbDvd
      exact Finset.mem_Ico.mpr ⟨by omega, hLt⟩
    · intro k1 hk1 k2 hk2 hEq
      rcases Finset.mem_Ico.mp hk1 with ⟨h1, hp1⟩
      rcases Finset.mem_Ico.mp hk2 with ⟨h2, hp2'⟩
      have hCast : ((k1 : ZMod p) * (b : ZMod p)) = ((k2 : ZMod p) * (b : ZMod p)) := by
        have h1' : (((k1 * b : ℕ) : ZMod p)) = (((k2 * b : ℕ) : ZMod p)) :=
          (ZMod.natCast_eq_natCast_iff' (k1 * b) (k2 * b) p).mpr hEq
        simpa [Nat.cast_mul] using h1'
      have hbNe0 : (b : ZMod p) ≠ 0 := by
        intro hb0
        exact hb ((ZMod.natCast_eq_zero_iff b p).mp hb0)
      have _ : Fact (Nat.Prime p) := ⟨hp⟩
      have hkEq : (k1 : ZMod p) = (k2 : ZMod p) := mul_right_cancel₀ hbNe0 hCast
      have hModEq : k1 % p = k2 % p := (ZMod.natCast_eq_natCast_iff' k1 k2 p).mp hkEq
      rw [Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2'] at hModEq
      exact hModEq
    · intro m hm
      rcases Finset.mem_Ico.mp hm with ⟨hm1, hmp⟩
      have _ : Fact (Nat.Prime p) := ⟨hp⟩
      have hbNe0 : (b : ZMod p) ≠ 0 := by
        intro hb0
        exact hb ((ZMod.natCast_eq_zero_iff b p).mp hb0)
      set kZ : ZMod p := (m : ZMod p) * (b : ZMod p)⁻¹
      have hkZNe0 : kZ ≠ 0 := by
        apply mul_ne_zero
        · intro hm0
          have hDvd := (ZMod.natCast_eq_zero_iff m p).mp hm0
          exact Nat.not_dvd_of_pos_of_lt hm1 hmp hDvd
        · exact inv_ne_zero hbNe0
      have hkLt : kZ.val < p := ZMod.val_lt kZ
      have hkPos : 0 < kZ.val := by
        by_contra h0
        have hv0 : kZ.val = 0 := by omega
        exact hkZNe0 ((ZMod.val_eq_zero kZ).mp hv0)
      refine ⟨kZ.val, Finset.mem_Ico.mpr ⟨hkPos, hkLt⟩, ?_⟩
      have hProd : ((kZ.val * b : ℕ) : ZMod p) = (m : ZMod p) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        simp [kZ, mul_assoc, inv_mul_cancel₀ hbNe0]
      have hModEq := (ZMod.natCast_eq_natCast_iff' (kZ.val * b) m p).mp hProd
      rw [Nat.mod_eq_of_lt hmp] at hModEq
      exact hModEq
    · intro k _
      rw [L5_zetaP_period hp.ne_zero (k * b)]
  rw [hBij]
  exact L6_prod_one_add_zetaP_eq_one hp hp2

/-- L8: Sum of `k`-th powers of `zetaP p` over all `r : ZMod N` vanishes when `p ∣ N` and `1 ≤ k < p`. -/
lemma L8_sum_zmod_zetaP_eq_zero {p N k : ℕ} [NeZero N] (hp : Nat.Prime p) (hDvd : p ∣ N)
    (hk1 : 1 ≤ k) (hkp : k < p) :
    (∑ r : ZMod N, (zetaP p) ^ (k * r.val)) = 0 := by
  have hNNe0 : N ≠ 0 := NeZero.ne N
  rcases hDvd with ⟨q, hNq⟩
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hNq; exact hNNe0 hNq
  have hPrim : IsPrimitiveRoot (zetaP p) p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hzkNe1 : (zetaP p) ^ k ≠ 1 := hPrim.pow_ne_one_of_pos_of_lt (by omega) hkp
  have hzkP : ((zetaP p) ^ k) ^ p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hPrim.pow_eq_one, one_pow]
  have hBij : (∑ r ∈ (Finset.univ : Finset (ZMod N)), (zetaP p) ^ (k * r.val)) =
      ∑ m ∈ Finset.range N, ((zetaP p) ^ k) ^ m := by
    refine Finset.sum_bij (fun (r : ZMod N) _ => r.val) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_range.mpr (ZMod.val_lt r)
    · intro r1 _ r2 _ hEq; exact ZMod.val_injective N hEq
    · intro m hm
      have hmLt : m < N := Finset.mem_range.mp hm
      refine ⟨(m : ZMod N), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmLt]
    · intro r _; rw [pow_mul]
  rw [hBij]
  have hGeom := geom_sum_mul ((zetaP p) ^ k) N
  have hPowPQ : ((zetaP p) ^ k) ^ N = 1 := by
    rw [hNq, pow_mul, hzkP, one_pow]
  rw [hPowPQ, sub_self] at hGeom
  exact (mul_eq_zero.mp hGeom).resolve_right (sub_ne_zero.mpr hzkNe1)

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet` and this exact theorem signature! -/
theorem odd_prime_plus_one_fonollosa_impossible :
    ∀ (n p : ℕ), 1 ≤ n → Nat.Prime p → 2 < p → p < n → p ∣ (2 ^ (n - 1) + 1) →
      ¬ ∃ A : Finset (ZMod (2 ^ (n - 1) + 1)), ValidFonSet (2 ^ (n - 1) + 1) n A := by
  rintro n p _hn hp hp2 hpn hDvd ⟨A0, hValid0⟩
  let N : ℕ := 2 ^ (n - 1) + 1
  have _ : NeZero N := ⟨Nat.succ_ne_zero _⟩
  -- Step 1: Pigeonhole on `A0 → Fin p` (`x ↦ x.val % p`) since `p < n = A0.card`!
  have hNotInj : ¬ Set.InjOn (fun x : ZMod N => (⟨x.val % p, Nat.mod_lt _ hp.pos⟩ : Fin p)) (A0 : Set (ZMod N)) := by
    intro hInj
    have hCardLe : A0.card ≤ Fintype.card (Fin p) := by
      have hSub : A0.image (fun x : ZMod N => (⟨x.val % p, Nat.mod_lt _ hp.pos⟩ : Fin p)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have h1 := Finset.card_le_card hSub
      rw [Finset.card_image_of_injOn hInj, Finset.card_univ] at h1
      exact h1
    rw [Fintype.card_fin, hValid0.1] at hCardLe
    omega
  rw [Set.InjOn] at hNotInj
  push Not at hNotInj
  rcases hNotInj with ⟨a0, ha0, a1, ha1, hModEqFin, haNe⟩
  have hModEq : a0.val % p = a1.val % p := congrArg Fin.val hModEqFin
  -- Step 2: Translate `A0` by `-a0` so `0 ∈ A` and `b* = a1 - a0 ∈ A.erase 0` has `p ∣ b*.val`!
  obtain ⟨h0, hValid⟩ := L2_validFonSet_translate_zero hValid0 ha0
  set A : Finset (ZMod N) := A0.map (translateZeroEmb a0)
  set B : Finset (ZMod N) := A.erase 0
  set bstar : ZMod N := translateZeroEmb a0 a1
  have hbstarB : bstar ∈ B := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_map.mpr ⟨a1, ha1, rfl⟩⟩
    simp only [bstar, translateZeroEmb, Function.Embedding.coeFn_mk]
    exact sub_ne_zero.mpr (Ne.symm haNe)
  have hbstarDvd : p ∣ bstar.val := by
    have hAddEq : a0 + bstar = a1 := by
      simp only [bstar, translateZeroEmb, Function.Embedding.coeFn_mk, add_sub_cancel]
    have hValAdd : a1.val = (a0.val + bstar.val) % N := by
      conv_lhs => rw [← hAddEq]
      exact ZMod.val_add a0 bstar
    have hModP : a1.val % p = (a0.val + bstar.val) % p := by
      rw [hValAdd, Nat.mod_mod_of_dvd _ hDvd]
    have hAddMod : (a0.val + bstar.val) % p = (a0.val % p + bstar.val % p) % p :=
      Nat.add_mod a0.val bstar.val p
    have hLtA : a0.val % p < p := Nat.mod_lt _ hp.pos
    have hLtB : bstar.val % p < p := Nat.mod_lt _ hp.pos
    have hZeroMod : bstar.val % p = 0 := by
      by_cases hSum : a0.val % p + bstar.val % p < p
      · rw [Nat.mod_eq_of_lt hSum] at hAddMod
        omega
      · have hSubLt : a0.val % p + bstar.val % p - p < p := by omega
        have hRhs : (a0.val % p + bstar.val % p) % p = a0.val % p + bstar.val % p - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hSubLt]
        rw [hRhs] at hAddMod
        omega
    exact Nat.dvd_of_mod_eq_zero hZeroMod
  -- Step 3: Exactly ONE missing residue `c ∈ ZMod N \ Img`!
  have hBCard : B.card = n - 1 := by rw [Finset.card_erase_of_mem h0, hValid.1]
  have hInj : Set.InjOn (fun W : Finset (ZMod N) => ∑ b ∈ W, b) (B.powerset : Set (Finset (ZMod N))) :=
    L3_powerset_erase_zero_sum_injOn hValid h0
  set Img : Finset (ZMod N) := B.powerset.image (fun W : Finset (ZMod N) => ∑ b ∈ W, b)
  set Miss : Finset (ZMod N) := Finset.univ \ Img
  have hImgCard : Img.card = 2 ^ (n - 1) := by
    rw [Finset.card_image_of_injOn hInj, Finset.card_powerset, hBCard]
  have hMissCard : Miss.card = 1 := by
    have hU : Img.card + Miss.card = Fintype.card (ZMod N) := by
      change Img.card + Miss.card = (Finset.univ : Finset (ZMod N)).card
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ Img)]
    rw [ZMod.card N, hImgCard] at hU
    dsimp only [N] at hU
    omega
  obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp hMissCard
  -- Step 4: For every `k ∈ Ico 1 p`, `∏_{b ∈ B} (1 + ζ^{k b}) = -ζ^{k c}`!
  have hEachK : ∀ k ∈ Finset.Ico 1 p,
      (∏ b ∈ B, (1 + (zetaP p) ^ (k * b.val))) = -((zetaP p) ^ (k * c.val)) := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkp⟩
    have hProdExpand :
        (∏ b ∈ B, (1 + (zetaP p) ^ (k * b.val))) =
        ∑ W ∈ B.powerset, (zetaP p) ^ (k * (∑ b ∈ W, b.val)) := by
      have h1 := L4_prod_one_add_eq_sum_powerset B (fun b => k * b.val) (zetaP p)
      rw [h1]
      refine Finset.sum_congr rfl (fun W _ => ?_)
      rw [← Finset.mul_sum]
    rw [hProdExpand]
    have hCongr :
        (∑ W ∈ B.powerset, (zetaP p) ^ (k * (∑ b ∈ W, b.val))) =
        ∑ W ∈ B.powerset, (zetaP p) ^ (k * (∑ b ∈ W, b : ZMod N).val) := by
      refine Finset.sum_congr rfl (fun W _ => ?_)
      have hCast : (((∑ b ∈ W, b.val : ℕ) : ZMod N)) = ∑ b ∈ W, b := by
        push_cast
        exact Finset.sum_congr rfl (fun b _ => ZMod.natCast_zmod_val b)
      have hVal : ((∑ b ∈ W, b : ZMod N)).val = (∑ b ∈ W, b.val) % N := by
        rw [← hCast, ZMod.val_natCast]
      rw [L5_zetaP_period hp.ne_zero (k * (∑ b ∈ W, b.val)),
        L5_zetaP_period hp.ne_zero (k * (∑ b ∈ W, b).val), hVal]
      congr 1
      rw [Nat.mul_mod, Nat.mul_mod k ((∑ b ∈ W, b.val) % N), Nat.mod_mod_of_dvd _ hDvd]
    rw [hCongr]
    have hSumImg := Finset.sum_image (f := fun r : ZMod N => (zetaP p) ^ (k * r.val)) hInj
    rw [← hSumImg]
    have hSplit :
        (∑ r ∈ Img, (zetaP p) ^ (k * r.val)) + (∑ r ∈ Miss, (zetaP p) ^ (k * r.val)) = 0 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ Img)]
      exact L8_sum_zmod_zetaP_eq_zero hp hDvd hk1 hkp
    rw [hcEq, Finset.sum_singleton] at hSplit
    linear_combination hSplit
  -- Step 5: Multiply over all `k ∈ Ico 1 p`: RHS = 1, LHS = 2 ^ ((p - 1) * |B0|) ≥ 4!
  have hProdAll :
      (∏ k ∈ Finset.Ico 1 p, ∏ b ∈ B, (1 + (zetaP p) ^ (k * b.val))) =
      ∏ k ∈ Finset.Ico 1 p, -((zetaP p) ^ (k * c.val)) :=
    Finset.prod_congr rfl hEachK
  have hRHS1 : (∏ k ∈ Finset.Ico 1 p, -((zetaP p) ^ (k * c.val))) = 1 := by
    have hTerm : ∀ k ∈ Finset.Ico 1 p, -((zetaP p) ^ (k * c.val)) = (-1 : ℂ) * (zetaP p) ^ (k * c.val) := by
      intro k _; ring
    rw [Finset.prod_congr rfl hTerm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
    have hOdd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · omega
      · exact h
    have hNeg1 : (-1 : ℂ) ^ (p - 1) = 1 := by
      have hpE : p - 1 = 2 * (p / 2) := by omega
      rw [hpE, pow_mul]; norm_num
    rw [hNeg1, one_mul, Finset.prod_pow_eq_pow_sum]
    -- Show `p ∣ ∑ k ∈ Ico 1 p, k * c.val`!
    have hSumK : 2 * (∑ k ∈ Finset.Ico 1 p, k) = p * (p - 1) := by
      have hRange : (∑ k ∈ Finset.Ico 1 p, k) = ∑ k ∈ Finset.range p, k := by
        have hEq : Finset.range p = insert 0 (Finset.Ico 1 p) := by
          ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hEq, Finset.sum_insert (by simp), zero_add]
      rw [hRange]
      have hT := Finset.sum_range_id_mul_two p
      linarith
    have hDvdSum : p ∣ (∑ k ∈ Finset.Ico 1 p, k * c.val) := by
      rw [← Finset.sum_mul]
      have hDvdS : p ∣ (∑ k ∈ Finset.Ico 1 p, k) := by
        have hpEven : p - 1 = 2 * ((p - 1) / 2) := by omega
        rw [hpEven] at hSumK
        refine ⟨(p - 1) / 2, ?_⟩
        linarith
      exact dvd_mul_of_dvd_left hDvdS c.val
    rcases hDvdSum with ⟨t, ht⟩
    have hPrim : IsPrimitiveRoot (zetaP p) p := Complex.isPrimitiveRoot_exp p hp.ne_zero
    rw [ht, pow_mul, hPrim.pow_eq_one, one_pow]
  rw [Finset.prod_comm, hRHS1] at hProdAll
  set B0 : Finset (ZMod N) := B.filter (fun b : ZMod N => p ∣ b.val)
  have hLHS :
      (∏ b ∈ B, ∏ k ∈ Finset.Ico 1 p, (1 + (zetaP p) ^ (k * b.val))) =
      ((2 ^ (p - 1) : ℂ)) ^ B0.card := by
    have hEachB : ∀ b ∈ B,
        (∏ k ∈ Finset.Ico 1 p, (1 + (zetaP p) ^ (k * b.val))) =
        if p ∣ b.val then (2 : ℂ) ^ (p - 1) else 1 := by
      intro b _
      by_cases hbd : p ∣ b.val
      · simp only [hbd, ↓reduceIte]
        have hPrim : IsPrimitiveRoot (zetaP p) p := Complex.isPrimitiveRoot_exp p hp.ne_zero
        have hConst : ∀ k ∈ Finset.Ico 1 p, (1 + (zetaP p) ^ (k * b.val)) = (2 : ℂ) := by
          intro k _
          rcases hbd with ⟨t, ht⟩
          rw [ht, show k * (p * t) = p * (k * t) by ring, pow_mul, hPrim.pow_eq_one, one_pow]
          norm_num
        rw [Finset.prod_congr rfl hConst, Finset.prod_const, Nat.card_Ico]
      · simp only [hbd, ↓reduceIte]
        exact L7_prod_coprime_eq_one hp hp2 hbd
    rw [Finset.prod_congr rfl hEachB, ← Finset.prod_filter, Finset.prod_const]
  rw [hLHS] at hProdAll
  have hB0Pos : 1 ≤ B0.card := Finset.card_pos.mpr ⟨bstar, Finset.mem_filter.mpr ⟨hbstarB, hbstarDvd⟩⟩
  have hNatCast : (((2 ^ (p - 1)) ^ B0.card : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
    simpa [Nat.cast_pow] using hProdAll
  have hNatEq : (2 ^ (p - 1)) ^ B0.card = 1 := Nat.cast_injective hNatCast
  have hGe2 : 2 ≤ 2 ^ (p - 1) := by
    have h1 : 2 ^ 1 ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using h1
  have hPowGe2 : 2 ≤ (2 ^ (p - 1)) ^ B0.card := by
    have h1 := Nat.pow_le_pow_left hGe2 B0.card
    have h2 : 2 ^ 1 ≤ 2 ^ B0.card := Nat.pow_le_pow_right (by decide) hB0Pos
    omega
  omega

/-- Immediate Campaign 36 Corollary: Analytically seals `N = 1,025` for `n = 11` (`p = 5`, `0` GPU cycles)! -/
theorem n11_N1025_impossible :
    ¬ ∃ A : Finset (ZMod 1025), ValidFonSet 1025 11 A :=
  odd_prime_plus_one_fonollosa_impossible 11 5 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Mandatory In-Kernel Sharpness Mutant (`M30`):
    Proves `p < n` is strictly necessary: dropping `p < n` fails at `n = 2, p = 3, N = 3 = 2 ^ 1 + 1`,
    where `A = {0, 1} ⊆ ZMod 3` IS a valid `ValidFonSet 3 2 A`! -/
theorem mutant_M30_dropping_p_lt_n_allows_N3_n2 :
    ¬ (∀ (n p : ℕ), 1 ≤ n → Nat.Prime p → 2 < p → p ∣ (2 ^ (n - 1) + 1) →
        ¬ ∃ A : Finset (ZMod (2 ^ (n - 1) + 1)), ValidFonSet (2 ^ (n - 1) + 1) n A) := by
  intro hMut
  apply hMut 2 3 (by decide) (by decide) (by decide) (by decide)
  let A3 : Finset (ZMod 3) := {0, 1}
  refine ⟨A3, ⟨by decide, ?_⟩⟩
  intro M hSupp hCard hSum
  rcases Multiset.card_eq_two.mp hCard with ⟨a, b, rfl⟩
  have ha : a ∈ A3 := hSupp a (by simp)
  have hb : b ∈ A3 := hSupp b (by simp)
  revert hSum
  fin_cases ha <;> fin_cases hb <;> decide

#print axioms odd_prime_plus_one_fonollosa_impossible
#print axioms n11_N1025_impossible
#print axioms mutant_M30_dropping_p_lt_n_allows_N3_n2
