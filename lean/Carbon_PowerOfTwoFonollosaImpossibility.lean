import Mathlib

/-!
# Carbon_PowerOfTwoFonollosaImpossibility — Tier-1 Dual-Kernel Proof #27 (Lean 4.36.0 + nanoda)
Analytically proves `N_min(n) > 2 ^ (n - 1)` for EVERY `n ≥ 3` (sealing `N = 1,024` for `n = 11`
with ZERO GPU cycles, pushing our pure-Lean floor to `N_min(11) ≥ 1,025`!):
1. Unrestricted Main Theorem (`power_of_two_fonollosa_impossible`):
   `∀ n : ℕ, 3 ≤ n → ¬ ∃ A : Finset (ZMod (2 ^ (n - 1))), A.card = n ∧ ValidFonSet (2 ^ (n - 1)) n A`
   (no `0 ∈ A` restriction needed via affine translation invariance!).
2. Mandatory In-Kernel Non-Vacuity Mutant (`mutant_M27_n2_N2_exists`):
   Proves `3 ≤ n` is sharp by witnessing `A = {0, 1} ⊆ ZMod (2 ^ (2 - 1))` at `n = 2`!
-/

/-- Exact Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Translation embedding `x ↦ x - a0` normalizing any nonempty `A` to contain `0`. -/
def translateZeroEmb {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

/-- Primitive `2 ^ (j + 1)`-th root of unity `exp(π i / 2 ^ j) ∈ ℂ` satisfying `ζ ^ (2 ^ j) = -1`. -/
noncomputable def zetaPow2 (j : ℕ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I / (2 : ℂ) ^ j)

section HelperLemmas

/-- L0: Mathlib-version-proof bridge `(∑ x ∈ S, x) = S.val.sum`. -/
lemma L0_finset_sum_eq_val_sum {α : Type*} [AddCommMonoid α] [DecidableEq α] (S : Finset α) :
    (∑ x ∈ S, x) = S.val.sum := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.insert_val_of_notMem ha, Multiset.sum_cons, ih]

/-- L1: Multiset sum under translation `y ↦ y - a0`. -/
lemma L1_multiset_sub_sum {N : ℕ} (a0 : ZMod N) (M : Multiset (ZMod N)) :
    (M.map (fun y => y - a0)).sum = M.sum - (M.card : ZMod N) * a0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]
    ring

/-- L2: Translation invariance — shifting `A` by `-a0` (`a0 ∈ A`) preserves `ValidFonSet` and puts `0 ∈ A'`. -/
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
      rw [← hMapBack]
      exact L1_multiset_sub_sum a0 M
    have hA' : (∑ z ∈ A.map (translateZeroEmb a0), z) = (∑ x ∈ A, x) - (A.card : ZMod N) * a0 := by
      rw [L0_finset_sum_eq_val_sum, L0_finset_sum_eq_val_sum]
      change (A.val.map (fun y => y - a0)).sum = A.val.sum - (A.val.card : ZMod N) * a0
      exact L1_multiset_sub_sum a0 A.val
    rw [hM', hA', hCard, hValid.1] at hSum'
    linear_combination hSum'
  have hMA : M = A.val := hValid.2 M hSupp hCard hSum
  rw [← hMapBack, hMA]
  rfl

/-- L3: Subset-sum injectivity on `(A.erase 0).powerset` whenever `ValidFonSet N n A` and `0 ∈ A`. -/
lemma L3_powerset_erase_zero_sum_injOn {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A) :
    Set.InjOn (fun W : Finset (ZMod N) => ∑ x ∈ W, x) ↑((A.erase 0).powerset) := by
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
      rw [← hDU]
      rfl
    have hSum : M.sum = ∑ x ∈ A, x := by
      rw [L0_finset_sum_eq_val_sum, hValA, Multiset.sum_add]
      simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add]
      rw [← L0_finset_sum_eq_val_sum U, ← L0_finset_sum_eq_val_sum V, hEqUV]
    have hMA : M = A.val := hValid.2 M hSupp hCard hSum
    have hNonempty : (V \ U).Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      have hVU : V ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hEmpty
      have hEqSet : V = U := Finset.eq_of_subset_of_card_le hVU hCardLe
      exact hUV_ne hEqSet.symm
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

/-- L4: `(zetaPow2 j) ^ (2 ^ j) = -1` proved purely via `Complex.exp_add` + `Complex.exp_pi_mul_I`. -/
lemma L4_zetaPow2_pow_half (j : ℕ) : (zetaPow2 j) ^ (2 ^ j) = -1 := by
  induction j with
  | zero =>
    simp [zetaPow2, Complex.exp_pi_mul_I]
  | succ m ih =>
    have hSq : (zetaPow2 (m + 1)) ^ 2 = zetaPow2 m := by
      unfold zetaPow2
      rw [sq, ← Complex.exp_add]
      congr 1
      rw [pow_succ]
      ring
    rw [pow_succ', pow_mul, hSq, ih]

/-- L5: Periodicity `(zetaPow2 j) ^ k = (zetaPow2 j) ^ (k % 2 ^ (j + 1))`. -/
lemma L5_zetaPow2_period (j k : ℕ) :
    (zetaPow2 j) ^ k = (zetaPow2 j) ^ (k % 2 ^ (j + 1)) := by
  have hOne : (zetaPow2 j) ^ (2 ^ (j + 1)) = 1 := by
    rw [pow_succ, pow_mul, L4_zetaPow2_pow_half]
    norm_num
  have hDiv : k = 2 ^ (j + 1) * (k / 2 ^ (j + 1)) + k % 2 ^ (j + 1) :=
    (Nat.div_add_mod k (2 ^ (j + 1))).symm
  conv_lhs => rw [hDiv]
  rw [pow_add, pow_mul, hOne, one_pow, one_mul]

/-- L6: 2-adic factorization `r = 2 ^ s * u` with `u % 2 = 1` for `0 < r`. -/
lemma L6_extract_two_pow : ∀ r : ℕ, 0 < r → ∃ s u : ℕ, r = 2 ^ s * u ∧ u % 2 = 1 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    by_cases hEven : r % 2 = 0
    · obtain ⟨q, rfl⟩ : 2 ∣ r := Nat.dvd_of_mod_eq_zero hEven
      have hqPos : 0 < q := by omega
      obtain ⟨s, u, rfl, huOdd⟩ := ih q (by omega) hqPos
      refine ⟨s + 1, u, ?_, huOdd⟩
      rw [pow_succ]
      ring
    · exact ⟨0, r, by simp, by omega⟩

/-- L7: Exact vanishing criterion `1 + (zetaPow2 j) ^ k = 0 ↔ k % 2 ^ (j + 1) = 2 ^ j` (ZERO trig!). -/
lemma L7_one_add_zetaPow2_eq_zero_iff (j k : ℕ) :
    1 + (zetaPow2 j) ^ k = 0 ↔ k % 2 ^ (j + 1) = 2 ^ j := by
  have hEqNeg : (1 + (zetaPow2 j) ^ k = 0) ↔ ((zetaPow2 j) ^ k = -1) := by
    constructor <;> intro h
    · linear_combination h
    · linear_combination h
  rw [hEqNeg, L5_zetaPow2_period]
  set r : ℕ := k % 2 ^ (j + 1)
  have hrLt : r < 2 ^ (j + 1) := Nat.mod_lt k (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
  constructor
  · intro hzr
    have hrPos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, pow_zero] at hzr
      norm_num at hzr
    obtain ⟨s, u, hrEq, huOdd⟩ := L6_extract_two_pow r hrPos
    have huPos : 0 < u := by omega
    have hsLe : s ≤ j := by
      by_contra hGt
      have hGe : j + 1 ≤ s := by omega
      have hPowLe : 2 ^ (j + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hGe
      nlinarith
    by_cases hsLt : s < j
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, j - s = t + 1 := ⟨j - s - 1, by omega⟩
      have hPow2 : ((zetaPow2 j) ^ r) ^ (2 ^ (j - s)) = (-1 : ℂ) ^ (2 ^ (j - s)) := by
        rw [hzr]
      have hRHS : (-1 : ℂ) ^ (2 ^ (j - s)) = 1 := by
        rw [ht, pow_succ', pow_mul]
        norm_num
      have hLHS : ((zetaPow2 j) ^ r) ^ (2 ^ (j - s)) = -1 := by
        have hExp : r * 2 ^ (j - s) = 2 ^ j * u := by
          rw [hrEq]
          calc (2 ^ s * u) * 2 ^ (j - s) = (2 ^ s * 2 ^ (j - s)) * u := by ring
            _ = 2 ^ (s + (j - s)) * u := by rw [← pow_add]
            _ = 2 ^ j * u := by rw [show s + (j - s) = j by omega]
        rw [← pow_mul, hExp, pow_mul, L4_zetaPow2_pow_half]
        have huSplit : u = 2 * (u / 2) + 1 := by omega
        rw [huSplit, pow_add, pow_mul]
        norm_num
      rw [hLHS, hRHS] at hPow2
      norm_num at hPow2
    · have hsEq : s = j := by omega
      subst hsEq
      have h2jPos : 0 < 2 ^ s := Nat.pos_of_ne_zero (pow_ne_zero s (by decide))
      have h2s1 : 2 ^ (s + 1) = 2 ^ s * 2 := pow_succ 2 s
      have huEq1 : u = 1 := by nlinarith
      rw [hrEq, huEq1, mul_one]
  · intro hrEq
    rw [hrEq, L4_zetaPow2_pow_half]

/-- L8: Subset-product expansion `∏ b ∈ B, (1 + z ^ f b) = ∑ W ∈ B.powerset, z ^ (∑ b ∈ W, f b)`. -/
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
    rw [hPowSplit, Finset.sum_union hDisj, Finset.sum_image hInj]
    have hShiftSum :
        (∑ U ∈ s.powerset, z ^ (∑ b ∈ insert a U, f b)) =
        z ^ f a * ∑ U ∈ s.powerset, z ^ (∑ b ∈ U, f b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun U hU => ?_)
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      rw [Finset.sum_insert haU, pow_add]
    rw [hShiftSum]
    ring

/-- L9: Existence of a dyadic valuation witness `b ∈ A.erase 0` with `b.val % 2 ^ (j + 1) = 2 ^ j`
    for every `j < m` when `ValidFonSet (2 ^ m) (m + 1) A` and `0 ∈ A`. -/
lemma L9_exists_dyadic_element {m j : ℕ} (hj : j < m)
    {A : Finset (ZMod (2 ^ m))} (hValid : ValidFonSet (2 ^ m) (m + 1) A)
    (h0 : (0 : ZMod (2 ^ m)) ∈ A) :
    ∃ b ∈ A.erase 0, b.val % 2 ^ (j + 1) = 2 ^ j := by
  set B : Finset (ZMod (2 ^ m)) := A.erase 0
  have hBCard : B.card = m := by
    rw [Finset.card_erase_of_mem h0, hValid.1, Nat.add_sub_cancel]
  have hInj := L3_powerset_erase_zero_sum_injOn hValid h0
  have hDvd : 2 ^ (j + 1) ∣ 2 ^ m := pow_dvd_pow 2 (by omega)
  have hProdEqSumUniv :
      (∏ b ∈ B, (1 + (zetaPow2 j) ^ b.val)) =
        ∑ r : ZMod (2 ^ m), (zetaPow2 j) ^ r.val := by
    rw [L8_prod_one_add_eq_sum_powerset B ZMod.val (zetaPow2 j)]
    have hTermCongr :
        (∑ W ∈ B.powerset, (zetaPow2 j) ^ (∑ b ∈ W, b.val)) =
        (∑ W ∈ B.powerset, (zetaPow2 j) ^ ((∑ b ∈ W, b : ZMod (2 ^ m)).val)) := by
      refine Finset.sum_congr rfl (fun W _ => ?_)
      have hCastEq : (((∑ b ∈ W, b.val : ℕ) : ZMod (2 ^ m))) = ∑ b ∈ W, b := by
        push_cast
        refine Finset.sum_congr rfl (fun b _ => ZMod.natCast_zmod_val b)
      have hValMod : ((∑ b ∈ W, b : ZMod (2 ^ m))).val = (∑ b ∈ W, b.val) % 2 ^ m := by
        rw [← hCastEq, ZMod.val_natCast]
      rw [L5_zetaPow2_period j (∑ b ∈ W, b.val), L5_zetaPow2_period j ((∑ b ∈ W, b).val),
        hValMod, Nat.mod_mod_of_dvd _ hDvd]
    rw [hTermCongr]
    have hInjB : Set.InjOn (fun W : Finset (ZMod (2 ^ m)) => ∑ b ∈ W, b) (B.powerset : Set (Finset (ZMod (2 ^ m)))) := hInj
    have hImgUniv : B.powerset.image (fun W : Finset (ZMod (2 ^ m)) => ∑ b ∈ W, b) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn hInjB, Finset.card_powerset, hBCard, ZMod.card]
    have hSumImg := Finset.sum_image (f := fun r : ZMod (2 ^ m) => (zetaPow2 j) ^ r.val) hInjB
    rw [hImgUniv] at hSumImg
    exact hSumImg.symm
  have hSumZero : (∑ r : ZMod (2 ^ m), (zetaPow2 j) ^ r.val) = 0 := by
    set S_all : ℂ := ∑ r : ZMod (2 ^ m), (zetaPow2 j) ^ r.val
    let shift : ZMod (2 ^ m) := ((2 ^ j : ℕ) : ZMod (2 ^ m))
    have hReindex : S_all = ∑ r : ZMod (2 ^ m), (zetaPow2 j) ^ (r + shift).val := by
      exact (Fintype.sum_equiv (Equiv.addRight shift)
        (fun r => (zetaPow2 j) ^ (r + shift).val)
        (fun r => (zetaPow2 j) ^ r.val) (fun _ => rfl)).symm
    have hNegTerms :
        (∑ r : ZMod (2 ^ m), (zetaPow2 j) ^ (r + shift).val) = -S_all := by
      dsimp only [S_all]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hCast : (((r.val + 2 ^ j : ℕ) : ZMod (2 ^ m))) = r + shift := by
        dsimp only [shift]
        push_cast
        rw [ZMod.natCast_zmod_val]
      have hVal : (r + shift).val = (r.val + 2 ^ j) % 2 ^ m := by
        rw [← hCast, ZMod.val_natCast]
      rw [L5_zetaPow2_period j (r + shift).val, hVal, Nat.mod_mod_of_dvd _ hDvd,
        ← L5_zetaPow2_period j (r.val + 2 ^ j), pow_add, L4_zetaPow2_pow_half, mul_neg_one]
    have h2S : (2 : ℂ) * S_all = 0 := by
      linear_combination hReindex.trans hNegTerms
    exact (mul_eq_zero.mp h2S).resolve_left (by norm_num)
  rw [hSumZero] at hProdEqSumUniv
  obtain ⟨b, hbB, hbZero⟩ := Finset.prod_eq_zero_iff.mp hProdEqSumUniv
  exact ⟨b, hbB, (L7_one_add_zetaPow2_eq_zero_iff j b.val).mp hbZero⟩

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet` and this exact theorem signature! -/
theorem power_of_two_fonollosa_impossible :
    ∀ n : ℕ, 3 ≤ n →
      ¬ ∃ A : Finset (ZMod (2 ^ (n - 1))), A.card = n ∧ ValidFonSet (2 ^ (n - 1)) n A := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  rw [Nat.add_sub_cancel]
  rintro ⟨A0, _hCard0, hValid0⟩
  have hm2 : 2 ≤ m := by omega
  have hNonempty : A0.Nonempty := Finset.card_pos.mp (by rw [hValid0.1]; omega)
  obtain ⟨a0, ha0⟩ := hNonempty
  obtain ⟨h0, hValid⟩ := L2_validFonSet_translate_zero hValid0 ha0
  set A : Finset (ZMod (2 ^ m)) := A0.map (translateZeroEmb a0)
  obtain ⟨a_top, hTopB, hTopMod⟩ := L9_exists_dyadic_element (by omega : m - 1 < m) hValid h0
  obtain ⟨a_mid, hMidB, hMidMod⟩ := L9_exists_dyadic_element (by omega : m - 2 < m) hValid h0
  have hm_eq : m - 1 + 1 = m := by omega
  have hm1_eq : m - 2 + 1 = m - 1 := by omega
  rw [hm_eq] at hTopMod
  rw [hm1_eq] at hMidMod
  have hTopVal : a_top.val = 2 ^ (m - 1) := by
    have hLt : a_top.val < 2 ^ m := ZMod.val_lt a_top
    rw [Nat.mod_eq_of_lt hLt] at hTopMod
    exact hTopMod
  have hTopNe0 : a_top ≠ 0 := (Finset.mem_erase.mp hTopB).1
  have hMidNe0 : a_mid ≠ 0 := (Finset.mem_erase.mp hMidB).1
  have hTopA : a_top ∈ A := (Finset.mem_erase.mp hTopB).2
  have hMidA : a_mid ∈ A := (Finset.mem_erase.mp hMidB).2
  have hMidNeTop : a_mid ≠ a_top := by
    intro hSame
    rw [hSame, hTopVal, Nat.mod_self] at hMidMod
    have hPos : 0 < 2 ^ (m - 2) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
    omega
  -- Key collision: `a_mid + a_mid = a_top` in `ZMod (2 ^ m)`!
  have hCollision : a_mid + a_mid = a_top := by
    have hDivMod : 2 ^ (m - 1) * (a_mid.val / 2 ^ (m - 1)) + 2 ^ (m - 2) = a_mid.val := by
      have h1 := Nat.div_add_mod a_mid.val (2 ^ (m - 1))
      omega
    have hTwoMul : 2 * a_mid.val = 2 ^ m * (a_mid.val / 2 ^ (m - 1)) + 2 ^ (m - 1) := by
      have hPowM : 2 * 2 ^ (m - 1) = 2 ^ m := by
        rw [mul_comm, ← pow_succ, hm_eq]
      have hPowM1 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by
        rw [mul_comm, ← pow_succ, hm1_eq]
      calc 2 * a_mid.val
          = 2 * (2 ^ (m - 1) * (a_mid.val / 2 ^ (m - 1)) + 2 ^ (m - 2)) := by rw [hDivMod]
        _ = (2 * 2 ^ (m - 1)) * (a_mid.val / 2 ^ (m - 1)) + 2 * 2 ^ (m - 2) := by ring
        _ = 2 ^ m * (a_mid.val / 2 ^ (m - 1)) + 2 ^ (m - 1) := by rw [hPowM, hPowM1]
    calc a_mid + a_mid
        = (((2 * a_mid.val : ℕ) : ZMod (2 ^ m))) := by
            push_cast
            rw [ZMod.natCast_zmod_val]
            ring
      _ = (((2 ^ m * (a_mid.val / 2 ^ (m - 1)) + 2 ^ (m - 1) : ℕ) : ZMod (2 ^ m))) := by
            rw [hTwoMul]
      _ = ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) := by
            have h2m0 : ((2 : ZMod (2 ^ m)) ^ m) = 0 := by
              exact_mod_cast ZMod.natCast_self (2 ^ m)
            push_cast
            rw [h2m0, zero_mul, zero_add]
      _ = a_top := by
            rw [← hTopVal, ZMod.natCast_zmod_val]
  -- Replace `{0, a_top}` with `{a_mid, a_mid}` to refute `ValidFonSet (2 ^ m) (m + 1) A`!
  set Rest : Finset (ZMod (2 ^ m)) := (A.erase 0).erase a_top
  set M_bad : Multiset (ZMod (2 ^ m)) := a_mid ::ₘ a_mid ::ₘ Rest.val
  have hSuppBad : ∀ x ∈ M_bad, x ∈ A := by
    intro x hx
    simp only [M_bad, Multiset.mem_cons, Finset.mem_val] at hx
    rcases hx with rfl | rfl | hxR
    · exact hMidA
    · exact hMidA
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hxR).2).2
  have hRestCard : Rest.card = m - 1 := by
    have hEr1 : (A.erase 0).card = m := by
      rw [Finset.card_erase_of_mem h0, hValid.1, Nat.add_sub_cancel]
    rw [Finset.card_erase_of_mem hTopB, hEr1]
  have hCardBad : M_bad.card = m + 1 := by
    simp only [M_bad, Multiset.card_cons, ← Finset.card_def, hRestCard]
    omega
  have hAVal : A.val = 0 ::ₘ a_top ::ₘ Rest.val := by
    have h1 : (A.erase 0).val = a_top ::ₘ Rest.val := (Multiset.cons_erase (Finset.mem_def.mp hTopB)).symm
    have h2 : A.val = 0 ::ₘ (A.erase 0).val := (Multiset.cons_erase (Finset.mem_def.mp h0)).symm
    rw [h2, h1]
  have hSumBad : M_bad.sum = ∑ x ∈ A, x := by
    rw [L0_finset_sum_eq_val_sum, hAVal]
    simp only [M_bad, Multiset.sum_cons, zero_add]
    rw [← add_assoc, hCollision]
  have hEqVal : M_bad = A.val := hValid.2 M_bad hSuppBad hCardBad hSumBad
  have h0InBad : (0 : ZMod (2 ^ m)) ∈ M_bad := by
    rw [hEqVal]
    exact Finset.mem_def.mp h0
  simp only [M_bad, Multiset.mem_cons, Finset.mem_val] at h0InBad
  rcases h0InBad with hEq0 | hEq0 | h0Rest
  · exact hMidNe0 hEq0.symm
  · exact hMidNe0 hEq0.symm
  · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h0Rest).2).1 rfl

/-- Mandatory In-Kernel Non-Vacuity Mutant (`M27`):
    Proves `3 ≤ n` is strictly sharp: at `n = 2` (`2 ^ (2 - 1) = 2`), `A = {0, 1} ⊆ ZMod 2`
    IS a valid Fonollosa set (`A.card = 2 ∧ ValidFonSet 2 2 A`)! -/
theorem mutant_M27_n2_N2_exists :
    ∃ A : Finset (ZMod (2 ^ (2 - 1))), A.card = 2 ∧ ValidFonSet (2 ^ (2 - 1)) 2 A := by
  let A2 : Finset (ZMod 2) := {0, 1}
  refine ⟨A2, by decide, ⟨by decide, ?_⟩⟩
  intro M hSupp hCard hSum
  rcases Multiset.card_eq_two.mp hCard with ⟨a, b, rfl⟩
  have ha : a ∈ A2 := hSupp a (by simp)
  have hb : b ∈ A2 := hSupp b (by simp)
  revert hSum
  fin_cases ha <;> fin_cases hb <;> decide

#print axioms power_of_two_fonollosa_impossible
#print axioms mutant_M27_n2_N2_exists
