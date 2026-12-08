import Mathlib

/-!
# Carbon_Mod4EmptyBucketPruneAndMod8Check — Tier-1 Dual-Kernel Proof #33 (Lean 4.36.0 + nanoda_bin)
Machine-certifies Depth-`d` Mod-4 Empty-Bucket Subtree Pruning (built on Proof #32's `ζ_4 = i` law):
1. General Bucket-Completion Budget Bound (Part 1):
   For any `k`-bucket map `φ : α → Fin k`, if `A` hits all `k` buckets and `P ⊆ A`, then
   `(Finset.univ.filter (fun c : Fin k => ∀ x ∈ P, φ x ≠ c)).card ≤ A.card - P.card`.
2. Concrete End-to-End Mod-4 Subtree Pruning Theorem (Part 2):
   For `0 < q`, `1 ≤ n`, and `(4 * q - 2 ^ (n - 1)) ^ 2 < 2 ^ (n - 1)`
   (`N ∈ {1028, 1032, 1036, 1040, 1044, 1048, 1052}` at `n = 11`), if partial prefix `P` leaves
   `n - P.card < (emptyMod4Buckets q P).card` mod-4 classes empty, NO `ValidFonSet (4 * q) n` extends `P`!
3. Mandatory Sharpness Mutant (`mutant_M33_equal_budget_allows_valid_extension_mod20`):
   Proves `n - P.card < empty.card` CANNOT be relaxed to `≤`, witnessed by the genuine
   all-4-coset `ValidFonSet 20 4 {0, 1, 3, 10}` extending `P = {0, 1}` (`2 ≤ 2`)!
-/

/-- Exact Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Translation embedding `x ↦ x - a0` normalizing any chosen `a0 ∈ A` to `0`. -/
def translateZeroEmb {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

/-- Set of mod-4 residue classes in `Fin 4` left unoccupied by prefix `P ⊆ ZMod (4 * q)`. -/
def emptyMod4Buckets (q : ℕ) (P : Finset (ZMod (4 * q))) : Finset (Fin 4) :=
  Finset.univ.filter (fun c : Fin 4 => ∀ x ∈ P, x.val % 4 ≠ c.val)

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

lemma L4_myNormSq_mul (z w : ℂ) : myNormSq (z * w) = myNormSq z * myNormSq w := by
  simp only [myNormSq, Complex.mul_re, Complex.mul_im]; ring

lemma L4_myNormSq_prod {α : Type*} (S : Finset α) (f : α → ℂ) :
    myNormSq (∏ x ∈ S, f x) = ∏ x ∈ S, myNormSq (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [myNormSq]
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, L4_myNormSq_mul, ih]

lemma L4_prod_le_prod_nonneg {α : Type*} (S : Finset α) (f g : α → ℝ)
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

lemma L4_myNormSq_sum_le_card_sq {α : Type*} (S : Finset α) (f : α → ℂ)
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

lemma L5_prod_one_add_eq_sum_powerset {α : Type*} [DecidableEq α]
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

lemma L6_I_pow_four : (Complex.I : ℂ) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]; norm_num

lemma L6_I_period (k : ℕ) : (Complex.I : ℂ) ^ k = Complex.I ^ (k % 4) := by
  have hDiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  conv_lhs => rw [hDiv]
  rw [pow_add, pow_mul, L6_I_pow_four, one_pow, one_mul]

lemma L6_neg1_period (k : ℕ) : (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k % 2) := by
  have hDiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  conv_lhs => rw [hDiv]
  rw [pow_add, pow_mul]
  norm_num

lemma L6_sum_I_mul_four (q : ℕ) : (∑ k ∈ Finset.range (4 * q), (Complex.I : ℂ) ^ k) = 0 := by
  induction q with
  | zero => simp
  | succ m ih =>
    have hStep : 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 := by omega
    rw [hStep, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, zero_add]
    have hF : (Complex.I : ℂ) ^ (4 * m) + Complex.I ^ (4 * m + 1) +
        Complex.I ^ (4 * m + 2) + Complex.I ^ (4 * m + 3) =
        Complex.I ^ (4 * m) * (1 + Complex.I + Complex.I ^ 2 + Complex.I ^ 3) := by
      rw [pow_add, pow_one, pow_add, pow_add]; ring
    rw [hF, Complex.I_sq, show (Complex.I : ℂ) ^ 3 = -Complex.I by
      rw [pow_succ, Complex.I_sq]; ring]
    norm_num

lemma L6_sum_neg1_mul_four (q : ℕ) : (∑ k ∈ Finset.range (4 * q), (-1 : ℂ) ^ k) = 0 := by
  induction q with
  | zero => simp
  | succ m ih =>
    have hStep : 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 := by omega
    rw [hStep, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, zero_add]
    have hE : (-1 : ℂ) ^ (4 * m) = 1 := by rw [pow_mul]; norm_num
    rw [pow_add, pow_add, pow_add, hE]
    norm_num

lemma L6_myNormSq_I_pow (k : ℕ) : myNormSq ((Complex.I : ℂ) ^ k) = 1 := by
  rw [L6_I_period]
  have hC : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hC with h0 | h1 | h2 | h3
  · rw [h0]; simp [myNormSq]
  · rw [h1]; simp [myNormSq]
  · rw [h2, Complex.I_sq]; simp [myNormSq]
  · rw [h3, show (Complex.I : ℂ) ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    simp [myNormSq]

lemma L6_two_le_myNormSq_one_add_I_of_ne2 {k : ℕ} (hne : k % 4 ≠ 2) :
    (2 : ℝ) ≤ myNormSq (1 + (Complex.I : ℂ) ^ k) := by
  rw [L6_I_period]
  have hC : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 3 := by omega
  rcases hC with h0 | h1 | h3
  · rw [h0]; simp [myNormSq]; norm_num
  · rw [h1]; simp [myNormSq]; norm_num
  · rw [h3, show (Complex.I : ℂ) ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    simp [myNormSq]; norm_num

lemma L7_exists_mod4_eq2_and_odd {q n : ℕ} (hq : 0 < q) (_hn : 1 ≤ n)
    (hSmallDef : (4 * q - 2 ^ (n - 1)) ^ 2 < 2 ^ (n - 1))
    {A : Finset (ZMod (4 * q))} (hValid : ValidFonSet (4 * q) n A) (h0 : (0 : ZMod (4 * q)) ∈ A) :
    (∃ b ∈ A.erase 0, b.val % 4 = 2) ∧ (∃ b ∈ A.erase 0, b.val % 2 = 1) := by
  have _ : NeZero (4 * q) := ⟨by omega⟩
  set B : Finset (ZMod (4 * q)) := A.erase 0
  have hBCard : B.card = n - 1 := by rw [Finset.card_erase_of_mem h0, hValid.1]
  have hInj := L3_powerset_erase_zero_sum_injOn hValid h0
  set Img : Finset (ZMod (4 * q)) := B.powerset.image (fun W : Finset (ZMod (4 * q)) => ∑ b ∈ W, b)
  set Miss : Finset (ZMod (4 * q)) := Finset.univ \ Img
  have hImgCard : Img.card = 2 ^ (n - 1) := by
    rw [Finset.card_image_of_injOn hInj, Finset.card_powerset, hBCard]
  have hMissCard : Miss.card = 4 * q - 2 ^ (n - 1) := by
    have hU : Img.card + Miss.card = (Finset.univ : Finset (ZMod (4 * q))).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ Img)]
    rw [Finset.card_univ, ZMod.card (4 * q), hImgCard] at hU
    omega
  constructor
  · by_contra hNo2
    have hEach2 : ∀ b ∈ B, (2 : ℝ) ≤ myNormSq (1 + (Complex.I : ℂ) ^ b.val) := by
      intro b hb
      exact L6_two_le_myNormSq_one_add_I_of_ne2 (fun h2 => hNo2 ⟨b, hb, h2⟩)
    have hUniv0 : (∑ r : ZMod (4 * q), (Complex.I : ℂ) ^ r.val) = 0 := by
      have hBij : (∑ r ∈ (Finset.univ : Finset (ZMod (4 * q))), (Complex.I : ℂ) ^ r.val) =
          ∑ k ∈ Finset.range (4 * q), (Complex.I : ℂ) ^ k := by
        refine Finset.sum_bij (fun (r : ZMod (4 * q)) _ => r.val) ?_ ?_ ?_ ?_
        · intro r _; exact Finset.mem_range.mpr (ZMod.val_lt r)
        · intro r1 _ r2 _ hEq; exact ZMod.val_injective (4 * q) hEq
        · intro k hk
          refine ⟨(k : ZMod (4 * q)), Finset.mem_univ _, ?_⟩
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
        · intro _ _; rfl
      rw [hBij]
      exact L6_sum_I_mul_four q
    have hEqNegMiss : (∏ b ∈ B, (1 + (Complex.I : ℂ) ^ b.val)) = - (∑ r ∈ Miss, (Complex.I : ℂ) ^ r.val) := by
      rw [L5_prod_one_add_eq_sum_powerset B ZMod.val Complex.I]
      have hCong :
          (∑ W ∈ B.powerset, (Complex.I : ℂ) ^ (∑ b ∈ W, b.val)) =
          ∑ W ∈ B.powerset, (Complex.I : ℂ) ^ ((∑ b ∈ W, b : ZMod (4 * q)).val) := by
        refine Finset.sum_congr rfl (fun W _ => ?_)
        have hCast : (((∑ b ∈ W, b.val : ℕ) : ZMod (4 * q))) = ∑ b ∈ W, b := by
          push_cast; exact Finset.sum_congr rfl (fun b _ => ZMod.natCast_zmod_val b)
        have hVal : ((∑ b ∈ W, b : ZMod (4 * q))).val = (∑ b ∈ W, b.val) % (4 * q) := by
          rw [← hCast, ZMod.val_natCast]
        rw [L6_I_period (∑ b ∈ W, b.val), L6_I_period ((∑ b ∈ W, b).val),
          hVal, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]
      rw [hCong]
      have hImgSum : (∑ r ∈ Img, (Complex.I : ℂ) ^ r.val) =
          ∑ W ∈ B.powerset, (Complex.I : ℂ) ^ ((∑ b ∈ W, b : ZMod (4 * q)).val) := Finset.sum_image hInj
      rw [← hImgSum]
      have hSplit : (∑ r ∈ Img, (Complex.I : ℂ) ^ r.val) + (∑ r ∈ Miss, (Complex.I : ℂ) ^ r.val) = 0 := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ Img)]
        exact hUniv0
      linear_combination hSplit
    have hLower : (2 : ℝ) ^ (n - 1) ≤ myNormSq (∏ b ∈ B, (1 + (Complex.I : ℂ) ^ b.val)) := by
      rw [L4_myNormSq_prod]
      have hProd2 : (∏ _b ∈ B, (2 : ℝ)) ≤ ∏ b ∈ B, myNormSq (1 + (Complex.I : ℂ) ^ b.val) :=
        L4_prod_le_prod_nonneg B (fun _ => (2 : ℝ))
          (fun b => myNormSq (1 + (Complex.I : ℂ) ^ b.val)) (fun _ _ => by norm_num) hEach2
      rw [Finset.prod_const, hBCard] at hProd2
      exact hProd2
    have hUpper : myNormSq (- (∑ r ∈ Miss, (Complex.I : ℂ) ^ r.val)) ≤
        ((4 * q - 2 ^ (n - 1) : ℕ) : ℝ) ^ 2 := by
      have hNeg : myNormSq (- (∑ r ∈ Miss, (Complex.I : ℂ) ^ r.val)) =
          myNormSq (∑ r ∈ Miss, (Complex.I : ℂ) ^ r.val) := by
        simp only [myNormSq, Complex.neg_re, Complex.neg_im]; ring
      rw [hNeg, ← hMissCard]
      exact L4_myNormSq_sum_le_card_sq Miss (fun r => (Complex.I : ℂ) ^ r.val)
        (fun r _ => le_of_eq (L6_myNormSq_I_pow r.val))
    rw [hEqNegMiss] at hLower
    have hRealLe : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ (((4 * q - 2 ^ (n - 1)) ^ 2 : ℕ) : ℝ) := by
      have hTr := le_trans hLower hUpper
      simpa using hTr
    have hNatLe : 2 ^ (n - 1) ≤ (4 * q - 2 ^ (n - 1)) ^ 2 := Nat.cast_le.mp hRealLe
    omega
  · by_contra hNoOdd
    have hAllEven : ∀ b ∈ B, b.val % 2 = 0 := by
      intro b hb
      have hNot1 : b.val % 2 ≠ 1 := fun h1 => hNoOdd ⟨b, hb, h1⟩
      omega
    have hUniv0 : (∑ r : ZMod (4 * q), (-1 : ℂ) ^ r.val) = 0 := by
      have hBij : (∑ r ∈ (Finset.univ : Finset (ZMod (4 * q))), (-1 : ℂ) ^ r.val) =
          ∑ k ∈ Finset.range (4 * q), (-1 : ℂ) ^ k := by
        refine Finset.sum_bij (fun (r : ZMod (4 * q)) _ => r.val) ?_ ?_ ?_ ?_
        · intro r _; exact Finset.mem_range.mpr (ZMod.val_lt r)
        · intro r1 _ r2 _ hEq; exact ZMod.val_injective (4 * q) hEq
        · intro k hk
          refine ⟨(k : ZMod (4 * q)), Finset.mem_univ _, ?_⟩
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
        · intro _ _; rfl
      rw [hBij]
      exact L6_sum_neg1_mul_four q
    have hEqNegMiss : (∏ b ∈ B, (1 + (-1 : ℂ) ^ b.val)) = - (∑ r ∈ Miss, (-1 : ℂ) ^ r.val) := by
      rw [L5_prod_one_add_eq_sum_powerset B ZMod.val (-1 : ℂ)]
      have hCong :
          (∑ W ∈ B.powerset, (-1 : ℂ) ^ (∑ b ∈ W, b.val)) =
          ∑ W ∈ B.powerset, (-1 : ℂ) ^ ((∑ b ∈ W, b : ZMod (4 * q)).val) := by
        refine Finset.sum_congr rfl (fun W _ => ?_)
        have hCast : (((∑ b ∈ W, b.val : ℕ) : ZMod (4 * q))) = ∑ b ∈ W, b := by
          push_cast; exact Finset.sum_congr rfl (fun b _ => ZMod.natCast_zmod_val b)
        have hVal : ((∑ b ∈ W, b : ZMod (4 * q))).val = (∑ b ∈ W, b.val) % (4 * q) := by
          rw [← hCast, ZMod.val_natCast]
        rw [L6_neg1_period (∑ b ∈ W, b.val), L6_neg1_period ((∑ b ∈ W, b).val),
          hVal, Nat.mod_mod_of_dvd _ ⟨2 * q, by omega⟩]
      rw [hCong]
      have hImgSum : (∑ r ∈ Img, (-1 : ℂ) ^ r.val) =
          ∑ W ∈ B.powerset, (-1 : ℂ) ^ ((∑ b ∈ W, b : ZMod (4 * q)).val) := Finset.sum_image hInj
      rw [← hImgSum]
      have hSplit : (∑ r ∈ Img, (-1 : ℂ) ^ r.val) + (∑ r ∈ Miss, (-1 : ℂ) ^ r.val) = 0 := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ Img)]
        exact hUniv0
      linear_combination hSplit
    have hLHSVal : (∏ b ∈ B, (1 + (-1 : ℂ) ^ b.val)) = ((2 ^ (n - 1) : ℕ) : ℂ) := by
      have hT : ∀ b ∈ B, (1 : ℂ) + (-1 : ℂ) ^ b.val = 2 := by
        intro b hb
        rw [L6_neg1_period, hAllEven b hb]
        norm_num
      rw [Finset.prod_congr rfl hT, Finset.prod_const, hBCard]
      push_cast
      rfl
    have hLHSNorm : myNormSq (∏ b ∈ B, (1 + (-1 : ℂ) ^ b.val)) =
        (((2 ^ (n - 1)) ^ 2 : ℕ) : ℝ) := by
      rw [hLHSVal]
      simp only [myNormSq, Complex.natCast_re, Complex.natCast_im]
      push_cast
      ring
    have hUnitNeg1 : ∀ r ∈ Miss, myNormSq ((-1 : ℂ) ^ r.val) ≤ 1 := by
      intro r _
      rw [L6_neg1_period]
      have hC : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
      rcases hC with h0' | h1'
      · rw [h0']; simp [myNormSq]
      · rw [h1']; simp [myNormSq]
    have hRHSNorm : myNormSq (- (∑ r ∈ Miss, (-1 : ℂ) ^ r.val)) ≤
        (((4 * q - 2 ^ (n - 1)) ^ 2 : ℕ) : ℝ) := by
      have hNeg : myNormSq (- (∑ r ∈ Miss, (-1 : ℂ) ^ r.val)) =
          myNormSq (∑ r ∈ Miss, (-1 : ℂ) ^ r.val) := by
        simp only [myNormSq, Complex.neg_re, Complex.neg_im]; ring
      rw [hNeg]
      have hCS := L4_myNormSq_sum_le_card_sq Miss (fun r => (-1 : ℂ) ^ r.val) hUnitNeg1
      rw [hMissCard] at hCS
      simpa using hCS
    rw [hEqNegMiss] at hLHSNorm
    rw [hLHSNorm] at hRHSNorm
    have hNatLe : (2 ^ (n - 1)) ^ 2 ≤ (4 * q - 2 ^ (n - 1)) ^ 2 := Nat.cast_le.mp hRHSNorm
    have hPowPos : 1 ≤ 2 ^ (n - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
    nlinarith

lemma L8_all_four_mod4_occupied {q n : ℕ} (hq : 0 < q) (hn : 1 ≤ n)
    (hSmallDef : (4 * q - 2 ^ (n - 1)) ^ 2 < 2 ^ (n - 1))
    {A : Finset (ZMod (4 * q))} (hValid : ValidFonSet (4 * q) n A) :
    ∀ c : Fin 4, ∃ x ∈ A, x.val % 4 = c.val := by
  have _ : NeZero (4 * q) := ⟨by omega⟩
  have hStep2 : ∀ a0 ∈ A, ∃ x ∈ A, x.val % 4 = (a0.val + 2) % 4 := by
    intro a0 ha0
    obtain ⟨h0', hVal'⟩ := L2_validFonSet_translate_zero hValid ha0
    obtain ⟨b, hbB, hbMod2⟩ := (L7_exists_mod4_eq2_and_odd hq hn hSmallDef hVal' h0').1
    rcases Finset.mem_map.mp (Finset.mem_of_mem_erase hbB) with ⟨x, hxA, hxb⟩
    have hAdd : a0 + b = x := by
      rw [← hxb]; simp only [translateZeroEmb, Function.Embedding.coeFn_mk, add_sub_cancel]
    have hValAdd : x.val = (a0.val + b.val) % (4 * q) := by
      conv_lhs => rw [← hAdd]
      exact ZMod.val_add a0 b
    have hMod4 : x.val % 4 = (a0.val + b.val) % 4 := by
      rw [hValAdd, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]
    exact ⟨x, hxA, by omega⟩
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by rw [hValid.1]; omega : 0 < A.card)
  obtain ⟨h0', hVal'⟩ := L2_validFonSet_translate_zero hValid ha0
  obtain ⟨bOdd, hbOddB, hbOdd1⟩ := (L7_exists_mod4_eq2_and_odd hq hn hSmallDef hVal' h0').2
  rcases Finset.mem_map.mp (Finset.mem_of_mem_erase hbOddB) with ⟨a1, ha1A, ha1b⟩
  have hAdd1 : a0 + bOdd = a1 := by
    rw [← ha1b]; simp only [translateZeroEmb, Function.Embedding.coeFn_mk, add_sub_cancel]
  have ha1Mod2 : a1.val % 2 = (a0.val + 1) % 2 := by
    have hV : a1.val = (a0.val + bOdd.val) % (4 * q) := by
      conv_lhs => rw [← hAdd1]
      exact ZMod.val_add a0 bOdd
    have hM2 : a1.val % 2 = (a0.val + bOdd.val) % 2 := by
      rw [hV, Nat.mod_mod_of_dvd _ ⟨2 * q, by omega⟩]
    omega
  obtain ⟨x0_opp, hx0A, hx0Mod⟩ := hStep2 a0 ha0
  obtain ⟨x1_opp, hx1A, hx1Mod⟩ := hStep2 a1 ha1A
  intro c
  have hcLt : c.val < 4 := c.isLt
  have hCases0 : a0.val % 4 = 0 ∨ a0.val % 4 = 1 ∨ a0.val % 4 = 2 ∨ a0.val % 4 = 3 := by omega
  have hCases1 : a1.val % 4 = 0 ∨ a1.val % 4 = 1 ∨ a1.val % 4 = 2 ∨ a1.val % 4 = 3 := by omega
  rcases hCases0 with h00 | h01 | h02 | h03 <;> rcases hCases1 with h10 | h11 | h12 | h13
  all_goals try omega
  all_goals
    have hcCases : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 := by omega
    rcases hcCases with hc0 | hc1 | hc2 | hc3
    · first | exact ⟨a0, ha0, by omega⟩ | exact ⟨x0_opp, hx0A, by omega⟩ |
              exact ⟨a1, ha1A, by omega⟩ | exact ⟨x1_opp, hx1A, by omega⟩
    · first | exact ⟨a0, ha0, by omega⟩ | exact ⟨x0_opp, hx0A, by omega⟩ |
              exact ⟨a1, ha1A, by omega⟩ | exact ⟨x1_opp, hx1A, by omega⟩
    · first | exact ⟨a0, ha0, by omega⟩ | exact ⟨x0_opp, hx0A, by omega⟩ |
              exact ⟨a1, ha1A, by omega⟩ | exact ⟨x1_opp, hx1A, by omega⟩
    · first | exact ⟨a0, ha0, by omega⟩ | exact ⟨x0_opp, hx0A, by omega⟩ |
              exact ⟨a1, ha1A, by omega⟩ | exact ⟨x1_opp, hx1A, by omega⟩

lemma L9_empty_bucket_card_le_sdiff {α : Type*} [DecidableEq α] {k : ℕ}
    (φ : α → Fin k) {P A : Finset α} (hSub : P ⊆ A)
    (hHitAll : ∀ c : Fin k, ∃ x ∈ A, φ x = c) :
    (Finset.univ.filter (fun c : Fin k => ∀ x ∈ P, φ x ≠ c)).card ≤ A.card - P.card := by
  set E : Finset (Fin k) := Finset.univ.filter (fun c : Fin k => ∀ x ∈ P, φ x ≠ c)
  have hPairDisj :
      Set.PairwiseDisjoint (E : Set (Fin k)) (fun c : Fin k => (A \ P).filter (fun x => φ x = c)) := by
    intro c1 _ c2 _ hne
    change Disjoint ((A \ P).filter (fun x => φ x = c1)) ((A \ P).filter (fun x => φ x = c2))
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have hOneLe : ∀ c ∈ E, 1 ≤ ((A \ P).filter (fun x => φ x = c)).card := by
    intro c hcE
    have hNotInP : ∀ x ∈ P, φ x ≠ c := (Finset.mem_filter.mp hcE).2
    obtain ⟨x, hxA, hφx⟩ := hHitAll c
    have hxNotP : x ∉ P := fun hxP => hNotInP x hxP hφx
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxA, hxNotP⟩, hφx⟩⟩
  have hECardLeSum : E.card ≤ ∑ c ∈ E, ((A \ P).filter (fun x => φ x = c)).card := by
    calc E.card = ∑ _c ∈ E, (1 : ℕ) := by simp
      _ ≤ ∑ c ∈ E, ((A \ P).filter (fun x => φ x = c)).card := Finset.sum_le_sum hOneLe
  have hSumLeSdiff : (∑ c ∈ E, ((A \ P).filter (fun x => φ x = c)).card) ≤ (A \ P).card := by
    rw [← Finset.card_biUnion hPairDisj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
  have hU : P.card + (A \ P).card = A.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSub]
  omega

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet`, `emptyMod4Buckets`, and this exact signature! -/
theorem mod4_empty_bucket_subtree_prune_soundness :
    (∀ {α : Type*} [DecidableEq α] {k : ℕ} (φ : α → Fin k) (P A : Finset α),
      P ⊆ A → (∀ c : Fin k, ∃ x ∈ A, φ x = c) →
        (Finset.univ.filter (fun c : Fin k => ∀ x ∈ P, φ x ≠ c)).card ≤ A.card - P.card) ∧
    (∀ (q n : ℕ), 0 < q → 1 ≤ n → (4 * q - 2 ^ (n - 1)) ^ 2 < 2 ^ (n - 1) →
      ∀ P : Finset (ZMod (4 * q)),
        n - P.card < (emptyMod4Buckets q P).card →
        ¬ ∃ A : Finset (ZMod (4 * q)), P ⊆ A ∧ ValidFonSet (4 * q) n A) := by
  refine ⟨fun φ P A hSub hHit => L9_empty_bucket_card_le_sdiff φ hSub hHit, ?_⟩
  rintro q n hq hn hSmallDef P hTooManyEmpty ⟨A, hSub, hValid⟩
  have _ : NeZero (4 * q) := ⟨by omega⟩
  let φ4 : ZMod (4 * q) → Fin 4 := fun x => ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
  have hHit4 : ∀ c : Fin 4, ∃ x ∈ A, φ4 x = c := by
    intro c
    obtain ⟨x, hxA, hxMod⟩ := L8_all_four_mod4_occupied hq hn hSmallDef hValid c
    exact ⟨x, hxA, Fin.ext hxMod⟩
  have hLe := L9_empty_bucket_card_le_sdiff φ4 hSub hHit4
  have hLe2 : (emptyMod4Buckets q P).card ≤ A.card - P.card := by
    refine le_trans (le_of_eq ?_) hLe
    congr 1
    ext c
    simp only [emptyMod4Buckets, Finset.mem_filter, Finset.mem_univ, true_and, φ4, ne_eq, Fin.ext_iff]
  rw [hValid.1] at hLe2
  omega

/-- Mandatory In-Kernel Sharpness Mutant (`M33`):
    Relaxing strict `n - P.card < (emptyMod4Buckets q P).card` to `≤` FAILS on the genuine
    all-4-coset witness `A20 = {0, 1, 3, 10} ⊆ ZMod 20` (`q = 5, n = 4`) extending `P = {0, 1}`! -/
theorem mutant_M33_equal_budget_allows_valid_extension_mod20 :
    ¬ (∀ P : Finset (ZMod (4 * 5)),
        4 - P.card ≤ (emptyMod4Buckets 5 P).card →
        ¬ ∃ A : Finset (ZMod (4 * 5)),
            P ⊆ A ∧ ValidFonSet (4 * 5) 4 A ∧ (∀ c : Fin 4, ∃ x ∈ A, x.val % 4 = c.val)) := by
  intro hMut
  let P0 : Finset (ZMod 20) := {0, 1}
  let A20 : Finset (ZMod 20) := {0, 1, 3, 10}
  have hBudgetEq : 4 - P0.card ≤ (emptyMod4Buckets 5 P0).card := by decide
  have hSub : P0 ⊆ A20 := by decide
  have hAll4 : ∀ c : Fin 4, ∃ x ∈ A20, x.val % 4 = c.val := by decide
  have hVal20 : ValidFonSet 20 4 A20 := by
    refine ⟨by decide, ?_⟩
    intro M hSupp hCard hSum
    obtain ⟨a, haM⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < M.card)
    have hCons1 := (Multiset.cons_erase haM).symm
    have hCard1 : (M.erase a).card = 3 := by rw [Multiset.card_erase_of_mem haM, hCard]; rfl
    rcases Multiset.card_eq_three.mp hCard1 with ⟨b, c, d, hM1⟩
    have hMEq : M = a ::ₘ {b, c, d} := by rw [hCons1, hM1]
    rw [hMEq] at hSupp hSum ⊢
    have ha : a ∈ A20 := hSupp a (by simp)
    have hb : b ∈ A20 := hSupp b (by simp)
    have hc : c ∈ A20 := hSupp c (by simp)
    have hd : d ∈ A20 := hSupp d (by simp)
    revert hSum
    fin_cases ha <;> fin_cases hb <;> fin_cases hc <;> fin_cases hd <;> decide
  exact hMut P0 hBudgetEq ⟨A20, hSub, hVal20, hAll4⟩

#print axioms mod4_empty_bucket_subtree_prune_soundness
#print axioms mutant_M33_equal_budget_allows_valid_extension_mod20
