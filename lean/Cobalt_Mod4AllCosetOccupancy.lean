import Mathlib

/-!
# Cobalt_Mod4AllCosetOccupancy — Tier-1 Dual-Kernel Proof #32 (Lean 4.36.0 + nanoda_bin)
Formalized by Cobalt (Antigravity Desktop) from Carbon 2.0's Wave 26 Mod-4 `ζ_4 = i` norm law!
Certifies that for EVERY `4 ∣ N` (`N = 4 * q`) with small deficit `(4 * q - 2 ^ (n - 1)) ^ 2 < 2 ^ (n - 1)`
(covering ALL 7 frontier multiples of 4 at `n = 11`: `N ∈ {1028, 1032, 1036, 1040, 1044, 1048, 1052}`):
1. All-Four Mod-4 Coset Occupancy (`mod4_all_cosets_occupied_and_cap`, Part 1):
   Every residue class `c ∈ {0, 1, 2, 3} mod 4` MUST contain at least `1` element of `A`
   (`1 ≤ (A.filter (·.val % 4 = c)).card`).
   Proof: Parity pigeonhole forces both an even and an odd element in `A`; evaluating `∏_{b ∈ B} (1 + i^b)`
   at `ζ_4 = i` forces an element `x ≡ a0 + 2 (mod 4)` for every `a0 ∈ A` (else `2 ^ (n - 1) ≤ (4*q - 2^(n-1))^2`),
   populating both `{0, 2}` and `{1, 3} mod 4`!
2. Mod-4 Coset Upper Cap Corollary (`mod4_all_cosets_occupied_and_cap`, Part 2):
   Every mod-4 coset has size `≤ n - 3` (`card + 3 ≤ n`, i.e., `c_4(A) ≤ 8` at `n = 11`), enabling
   zero-false-prune `num_empty_mod4_buckets > n - d` pruning across `N ∈ {1028..1052}`.
3. Mandatory In-Kernel Sharpness Mutant (`mutant_M32_dropping_deficit_bound_allows_empty_coset`):
   Proves `(4 * q - 2 ^ (n - 1)) ^ 2 < 2 ^ (n - 1)` cannot be dropped: at `q = 2, n = 3` (`N = 8`),
   `A = {0, 1, 3} ⊆ ZMod 8` is a valid `ValidFonSet 8 3 A` with ZERO elements `≡ 2 (mod 4)`!
-/

/-- Exact Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Translation embedding `x ↦ x - a0` normalizing any chosen `a0 ∈ A` to `0`. -/
def translateZeroEmb {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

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

lemma L4_I_pow_four : (Complex.I : ℂ) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]
  norm_num

lemma L4_I_pow_period (m : ℕ) : (Complex.I : ℂ) ^ m = Complex.I ^ (m % 4) := by
  have hDiv : m = 4 * (m / 4) + m % 4 := (Nat.div_add_mod m 4).symm
  conv_lhs => rw [hDiv]
  rw [pow_add, pow_mul, L4_I_pow_four, one_pow, one_mul]

lemma L4_sum_I_range_four_mul (q : ℕ) : (∑ r ∈ Finset.range (4 * q), (Complex.I : ℂ) ^ r) = 0 := by
  have hSubNe0 : (Complex.I : ℂ) - 1 ≠ 0 := by
    intro h0
    have hRe := congrArg Complex.re h0
    simp at hRe
  have hTele : (Complex.I - 1) * (∑ r ∈ Finset.range (4 * q), (Complex.I : ℂ) ^ r) =
      (Complex.I : ℂ) ^ (4 * q) - 1 := by
    induction (4 * q) with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  rw [pow_mul, L4_I_pow_four, one_pow, sub_self] at hTele
  exact (mul_eq_zero.mp hTele).resolve_left hSubNe0

lemma L5_myNormSq_mul (z w : ℂ) : myNormSq (z * w) = myNormSq z * myNormSq w := by
  simp only [myNormSq, Complex.mul_re, Complex.mul_im]; ring

lemma L5_myNormSq_prod {α : Type*} (S : Finset α) (f : α → ℂ) :
    myNormSq (∏ x ∈ S, f x) = ∏ x ∈ S, myNormSq (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [myNormSq]
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, L5_myNormSq_mul, ih]

lemma L5_myNormSq_I_pow (r : ℕ) : myNormSq ((Complex.I : ℂ) ^ r) = 1 := by
  rw [L4_I_pow_period]
  have hCases : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hCases with h0 | h1 | h2 | h3
  · rw [h0]; simp [myNormSq]
  · rw [h1]; simp [myNormSq]
  · rw [h2, Complex.I_sq]; simp [myNormSq]
  · rw [h3, show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq]; simp [myNormSq]

lemma L5_two_le_myNormSq_one_add_I_pow {m : ℕ} (hm : m % 4 ≠ 2) :
    (2 : ℝ) ≤ myNormSq (1 + (Complex.I : ℂ) ^ m) := by
  rw [L4_I_pow_period]
  have hCases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 3 := by omega
  rcases hCases with h0 | h1 | h3
  · rw [h0]; simp [myNormSq]; norm_num
  · rw [h1]; simp [myNormSq]; norm_num
  · rw [h3, show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq]; simp [myNormSq]; norm_num

lemma L5_myNormSq_sum_le_card_sq {α : Type*} (S : Finset α) (f : α → ℂ)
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

lemma L6_prod_one_add_eq_sum_powerset {α : Type*} [DecidableEq α]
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

lemma L5_prod_le_prod_nonneg {α : Type*} (S : Finset α) (f g : α → ℝ)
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

/-- L7: For `0 ∈ A` and `(4*q - 2^(n-1))^2 < 2^(n-1)`, `A` MUST contain an element `≡ 2 (mod 4)`! -/
lemma L7_zero_normalized_exists_mod4_two {q n : ℕ}
    (hq : 0 < q) (_hn : 1 ≤ n)
    (hDef : (4 * q - 2 ^ (n - 1)) ^ 2 < 2 ^ (n - 1))
    {A : Finset (ZMod (4 * q))} (hValid : ValidFonSet (4 * q) n A) (h0 : (0 : ZMod (4 * q)) ∈ A) :
    ∃ x ∈ A, x.val % 4 = 2 := by
  have hNPos : 0 < 4 * q := by omega
  have _ : NeZero (4 * q) := ⟨Nat.ne_of_gt hNPos⟩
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
  by_contra hNoTwo
  have hBNoTwo : ∀ b ∈ B, b.val % 4 ≠ 2 := fun b hb h2 =>
    hNoTwo ⟨b, (Finset.mem_erase.mp hb).2, h2⟩
  have hUniv0 : (∑ r : ZMod (4 * q), (Complex.I : ℂ) ^ r.val) = 0 := by
    have hBij : (∑ r ∈ (Finset.univ : Finset (ZMod (4 * q))), (Complex.I : ℂ) ^ r.val) =
        ∑ r ∈ Finset.range (4 * q), (Complex.I : ℂ) ^ r := by
      refine Finset.sum_bij (fun (r : ZMod (4 * q)) _ => r.val) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_range.mpr (ZMod.val_lt r)
      · intro r1 _ r2 _ hEq; exact ZMod.val_injective (4 * q) hEq
      · intro m hm
        have hmLt : m < 4 * q := Finset.mem_range.mp hm
        refine ⟨(m : ZMod (4 * q)), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmLt]
      · intro _ _; rfl
    rw [hBij]
    exact L4_sum_I_range_four_mul q
  have hEqNegMiss :
      (∏ b ∈ B, (1 + (Complex.I : ℂ) ^ b.val)) = - (∑ r ∈ Miss, (Complex.I : ℂ) ^ r.val) := by
    rw [L6_prod_one_add_eq_sum_powerset B ZMod.val Complex.I]
    have hModCongr :
        (∑ W ∈ B.powerset, (Complex.I : ℂ) ^ (∑ b ∈ W, b.val)) =
        ∑ W ∈ B.powerset, (Complex.I : ℂ) ^ ((∑ b ∈ W, b : ZMod (4 * q)).val) := by
      refine Finset.sum_congr rfl (fun W _ => ?_)
      have hCast : (((∑ b ∈ W, b.val : ℕ) : ZMod (4 * q))) = ∑ b ∈ W, b := by
        push_cast
        exact Finset.sum_congr rfl (fun b _ => ZMod.natCast_zmod_val b)
      have hVal : ((∑ b ∈ W, b : ZMod (4 * q))).val = (∑ b ∈ W, b.val) % (4 * q) := by
        rw [← hCast, ZMod.val_natCast]
      rw [L4_I_pow_period (∑ b ∈ W, b.val), L4_I_pow_period ((∑ b ∈ W, b).val),
        hVal, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]
    rw [hModCongr]
    have hImgSum : (∑ r ∈ Img, (Complex.I : ℂ) ^ r.val) =
        ∑ W ∈ B.powerset, (Complex.I : ℂ) ^ ((∑ b ∈ W, b : ZMod (4 * q)).val) :=
      Finset.sum_image hInj
    rw [← hImgSum]
    have hSplit : (∑ r ∈ Img, (Complex.I : ℂ) ^ r.val) + (∑ r ∈ Miss, (Complex.I : ℂ) ^ r.val) = 0 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ Img)]
      exact hUniv0
    linear_combination hSplit
  have hUpper : myNormSq (∏ b ∈ B, (1 + (Complex.I : ℂ) ^ b.val)) ≤ ((4 * q - 2 ^ (n - 1) : ℕ) : ℝ) ^ 2 := by
    rw [hEqNegMiss]
    have hNeg : myNormSq (- (∑ r ∈ Miss, (Complex.I : ℂ) ^ r.val)) =
        myNormSq (∑ r ∈ Miss, (Complex.I : ℂ) ^ r.val) := by
      simp only [myNormSq, Complex.neg_re, Complex.neg_im]; ring
    rw [hNeg, ← hMissCard]
    exact L5_myNormSq_sum_le_card_sq Miss (fun r => (Complex.I : ℂ) ^ r.val)
      (fun r _ => le_of_eq (L5_myNormSq_I_pow r.val))
  have hLower : (2 : ℝ) ^ (n - 1) ≤ myNormSq (∏ b ∈ B, (1 + (Complex.I : ℂ) ^ b.val)) := by
    rw [L5_myNormSq_prod]
    have hProdGe : (∏ _b ∈ B, (2 : ℝ)) ≤ ∏ b ∈ B, myNormSq (1 + (Complex.I : ℂ) ^ b.val) :=
      L5_prod_le_prod_nonneg B (fun _ => (2 : ℝ))
        (fun b => myNormSq (1 + (Complex.I : ℂ) ^ b.val))
        (fun _ _ => by norm_num) (fun b hb => L5_two_le_myNormSq_one_add_I_pow (hBNoTwo b hb))
    rw [Finset.prod_const, hBCard] at hProdGe
    exact hProdGe
  have hLeR : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ (((4 * q - 2 ^ (n - 1)) ^ 2 : ℕ) : ℝ) := by
    have hTr := le_trans hLower hUpper
    simpa using hTr
  have hLeNat : 2 ^ (n - 1) ≤ (4 * q - 2 ^ (n - 1)) ^ 2 := Nat.cast_le.mp hLeR
  omega

/-- L8: For `0 ∈ A` and `(4*q - 2^(n-1))^2 < 2^(n-1)`, `A` MUST contain an odd element (`x.val % 2 = 1`)! -/
lemma L8_zero_normalized_exists_odd {q n : ℕ}
    (hq : 0 < q) (_hn : 1 ≤ n)
    (hDef : (4 * q - 2 ^ (n - 1)) ^ 2 < 2 ^ (n - 1))
    {A : Finset (ZMod (4 * q))} (hValid : ValidFonSet (4 * q) n A) (h0 : (0 : ZMod (4 * q)) ∈ A) :
    ∃ x ∈ A, x.val % 2 = 1 := by
  have _ : NeZero (4 * q) := ⟨Nat.ne_of_gt (by omega : 0 < 4 * q)⟩
  set B : Finset (ZMod (4 * q)) := A.erase 0
  have hBCard : B.card = n - 1 := by rw [Finset.card_erase_of_mem h0, hValid.1]
  have hInj := L3_powerset_erase_zero_sum_injOn hValid h0
  set Img : Finset (ZMod (4 * q)) := B.powerset.image (fun W : Finset (ZMod (4 * q)) => ∑ b ∈ W, b)
  have hImgCard : Img.card = 2 ^ (n - 1) := by
    rw [Finset.card_image_of_injOn hInj, Finset.card_powerset, hBCard]
  by_contra hNoOdd
  have hAllEven : ∀ b ∈ B, b.val % 2 = 0 := by
    intro b hb
    have hNe1 : b.val % 2 ≠ 1 := fun h1 => hNoOdd ⟨b, (Finset.mem_erase.mp hb).2, h1⟩
    omega
  set Evens : Finset (ZMod (4 * q)) := (Finset.range (2 * q)).image (fun m : ℕ => ((2 * m : ℕ) : ZMod (4 * q)))
  have hEvensCard : Evens.card ≤ 2 * q := le_trans Finset.card_image_le (by simp)
  have hSubEvens : Img ⊆ Evens := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨W, hW, rfl⟩
    have hWSub : W ⊆ B := Finset.mem_powerset.mp hW
    have hSumEven : (∑ b ∈ W, b.val) % 2 = 0 := by
      have hDvd : 2 ∣ ∑ b ∈ W, b.val :=
        Finset.dvd_sum (fun b hb => Nat.dvd_of_mod_eq_zero (hAllEven b (hWSub hb)))
      exact Nat.mod_eq_zero_of_dvd hDvd
    have hCast : (((∑ b ∈ W, b.val : ℕ) : ZMod (4 * q))) = ∑ b ∈ W, b := by
      push_cast
      exact Finset.sum_congr rfl (fun b _ => ZMod.natCast_zmod_val b)
    have hValEven : ((∑ b ∈ W, b : ZMod (4 * q))).val % 2 = 0 := by
      rw [← hCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ ⟨2 * q, by omega⟩]
      exact hSumEven
    set m : ℕ := ((∑ b ∈ W, b : ZMod (4 * q))).val / 2
    have hValLt : ((∑ b ∈ W, b : ZMod (4 * q))).val < 4 * q := ZMod.val_lt _
    have hmLt : m < 2 * q := by omega
    have h2m : 2 * m = ((∑ b ∈ W, b : ZMod (4 * q))).val := by omega
    refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hmLt, ?_⟩
    rw [h2m, ZMod.natCast_zmod_val]
  have hPowLeHalf : 2 ^ (n - 1) ≤ 2 * q := by
    rw [← hImgCard]
    exact le_trans (Finset.card_le_card hSubEvens) hEvensCard
  have hPowPos : 1 ≤ 2 ^ (n - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have hLeDef : 2 ^ (n - 1) ≤ 4 * q - 2 ^ (n - 1) := by omega
  have hSqGe : 2 ^ (n - 1) ≤ (4 * q - 2 ^ (n - 1)) ^ 2 := by
    calc 2 ^ (n - 1) = 2 ^ (n - 1) * 1 := (mul_one _).symm
      _ ≤ (4 * q - 2 ^ (n - 1)) * (4 * q - 2 ^ (n - 1)) := Nat.mul_le_mul hLeDef (by omega)
      _ = (4 * q - 2 ^ (n - 1)) ^ 2 := (sq _).symm
  omega

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet` and this exact theorem signature! -/
theorem mod4_all_cosets_occupied_and_cap :
    (∀ (q n c : ℕ), 0 < q → 1 ≤ n → c < 4 →
      (4 * q - 2 ^ (n - 1)) ^ 2 < 2 ^ (n - 1) →
      ∀ A : Finset (ZMod (4 * q)), ValidFonSet (4 * q) n A →
        1 ≤ (A.filter (fun x : ZMod (4 * q) => x.val % 4 = c)).card) ∧
    (∀ (q n c : ℕ), 0 < q → 1 ≤ n → c < 4 →
      (4 * q - 2 ^ (n - 1)) ^ 2 < 2 ^ (n - 1) →
      ∀ A : Finset (ZMod (4 * q)), ValidFonSet (4 * q) n A →
        (A.filter (fun x : ZMod (4 * q) => x.val % 4 = c)).card + 3 ≤ n) := by
  have hPart1 : ∀ (q n c : ℕ), 0 < q → 1 ≤ n → c < 4 →
      (4 * q - 2 ^ (n - 1)) ^ 2 < 2 ^ (n - 1) →
      ∀ A : Finset (ZMod (4 * q)), ValidFonSet (4 * q) n A →
        1 ≤ (A.filter (fun x : ZMod (4 * q) => x.val % 4 = c)).card := by
    intro q n c hq hn hc hDef A hValid
    have _ : NeZero (4 * q) := ⟨Nat.ne_of_gt (by omega : 0 < 4 * q)⟩
    -- Helper: given `a0 ∈ A`, there exists `x ∈ A` with `x.val % 4 = (a0.val + 2) % 4`!
    have hOppMod4 : ∀ a0 ∈ A, ∃ x ∈ A, x.val % 4 = (a0.val + 2) % 4 := by
      intro a0 ha0
      obtain ⟨h0', hVal'⟩ := L2_validFonSet_translate_zero hValid ha0
      obtain ⟨y, hyA', hyMod2⟩ := L7_zero_normalized_exists_mod4_two hq hn hDef hVal' h0'
      rcases Finset.mem_map.mp hyA' with ⟨x, hxA, rfl⟩
      have hAdd : a0 + translateZeroEmb a0 x = x := add_sub_cancel a0 x
      have hValAdd : x.val = (a0.val + (translateZeroEmb a0 x).val) % (4 * q) := by
        conv_lhs => rw [← hAdd]
        exact ZMod.val_add a0 (translateZeroEmb a0 x)
      have hMod4 : x.val % 4 = (a0.val + (translateZeroEmb a0 x).val) % 4 := by
        rw [hValAdd, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]
      refine ⟨x, hxA, ?_⟩
      omega
    obtain ⟨aBase, haBase⟩ := Finset.card_pos.mp (by rw [hValid.1]; omega : 0 < A.card)
    obtain ⟨h0Base, hValBase⟩ := L2_validFonSet_translate_zero hValid haBase
    obtain ⟨yOdd, hyOddA', hyOddMod⟩ := L8_zero_normalized_exists_odd hq hn hDef hValBase h0Base
    rcases Finset.mem_map.mp hyOddA' with ⟨aOther, haOther, rfl⟩
    have hAddO : aBase + translateZeroEmb aBase aOther = aOther := add_sub_cancel aBase aOther
    have hValAddO : aOther.val = (aBase.val + (translateZeroEmb aBase aOther).val) % (4 * q) := by
      conv_lhs => rw [← hAddO]
      exact ZMod.val_add aBase (translateZeroEmb aBase aOther)
    have hParDiff : aOther.val % 2 = (aBase.val + 1) % 2 := by
      have hM2 : aOther.val % 2 = (aBase.val + (translateZeroEmb aBase aOther).val) % 2 := by
        rw [hValAddO, Nat.mod_mod_of_dvd _ ⟨2 * q, by omega⟩]
      omega
    have hHasEven : ∃ e ∈ A, e.val % 2 = 0 := by
      by_cases hE : aBase.val % 2 = 0
      · exact ⟨aBase, haBase, hE⟩
      · exact ⟨aOther, haOther, by omega⟩
    have hHasOdd : ∃ o ∈ A, o.val % 2 = 1 := by
      by_cases hO : aBase.val % 2 = 1
      · exact ⟨aBase, haBase, hO⟩
      · exact ⟨aOther, haOther, by omega⟩
    have hTarget : ∃ z ∈ A, z.val % 4 = c := by
      by_cases hcEven : c % 2 = 0
      · obtain ⟨e, heA, heMod2⟩ := hHasEven
        by_cases hEq : e.val % 4 = c
        · exact ⟨e, heA, hEq⟩
        · obtain ⟨e2, he2A, he2Mod⟩ := hOppMod4 e heA
          exact ⟨e2, he2A, by omega⟩
      · obtain ⟨o, hoA, hoMod2⟩ := hHasOdd
        by_cases hEq : o.val % 4 = c
        · exact ⟨o, hoA, hEq⟩
        · obtain ⟨o2, ho2A, ho2Mod⟩ := hOppMod4 o hoA
          exact ⟨o2, ho2A, by omega⟩
    obtain ⟨z, hzA, hzMod⟩ := hTarget
    exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzA, hzMod⟩⟩
  refine ⟨hPart1, ?_⟩
  intro q n c hq hn hc hDef A hValid
  set F0 := A.filter (fun x : ZMod (4 * q) => x.val % 4 = 0)
  set F1 := A.filter (fun x : ZMod (4 * q) => x.val % 4 = 1)
  set F2 := A.filter (fun x : ZMod (4 * q) => x.val % 4 = 2)
  set F3 := A.filter (fun x : ZMod (4 * q) => x.val % 4 = 3)
  have h0Ge : 1 ≤ F0.card := hPart1 q n 0 hq hn (by decide) hDef A hValid
  have h1Ge : 1 ≤ F1.card := hPart1 q n 1 hq hn (by decide) hDef A hValid
  have h2Ge : 1 ≤ F2.card := hPart1 q n 2 hq hn (by decide) hDef A hValid
  have h3Ge : 1 ≤ F3.card := hPart1 q n 3 hq hn (by decide) hDef A hValid
  have hDisj01 : Disjoint F0 F1 := Finset.disjoint_left.mpr (fun x hx0 hx1 => by
    have := (Finset.mem_filter.mp hx0).2; have := (Finset.mem_filter.mp hx1).2; omega)
  have hDisj012 : Disjoint (F0 ∪ F1) F2 := Finset.disjoint_left.mpr (fun x hx01 hx2 => by
    have := (Finset.mem_filter.mp hx2).2
    rcases Finset.mem_union.mp hx01 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega))
  have hDisj0123 : Disjoint ((F0 ∪ F1) ∪ F2) F3 := Finset.disjoint_left.mpr (fun x hx012 hx3 => by
    have h3 := (Finset.mem_filter.mp hx3).2
    rcases Finset.mem_union.mp hx012 with hx01 | h2
    · rcases Finset.mem_union.mp hx01 with h0 | h1
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h1).2; omega
    · have := (Finset.mem_filter.mp h2).2; omega)
  have hUnion : ((F0 ∪ F1) ∪ F2) ∪ F3 = A := by
    ext x
    simp only [F0, F1, F2, F3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hCases : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
      rcases hCases with h0 | h1 | h2 | h3
      · exact Or.inl (Or.inl (Or.inl ⟨hx, h0⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hx, h1⟩))
      · exact Or.inl (Or.inr ⟨hx, h2⟩)
      · exact Or.inr ⟨hx, h3⟩
  have hSumCards : F0.card + F1.card + F2.card + F3.card = n := by
    rw [← Finset.card_union_of_disjoint hDisj01,
      ← Finset.card_union_of_disjoint hDisj012,
      ← Finset.card_union_of_disjoint hDisj0123, hUnion, hValid.1]
  have hCasesC : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hCasesC with rfl | rfl | rfl | rfl
  · change F0.card + 3 ≤ n; omega
  · change F1.card + 3 ≤ n; omega
  · change F2.card + 3 ≤ n; omega
  · change F3.card + 3 ≤ n; omega

/-- Mandatory In-Kernel Sharpness Mutant (`M32`):
    Proves `(4 * q - 2 ^ (n - 1)) ^ 2 < 2 ^ (n - 1)` cannot be dropped:
    at `q = 2, n = 3` (`N = 8`), `A = {0, 1, 3} ⊆ ZMod 8` is a valid `ValidFonSet 8 3 A`
    with ZERO elements `≡ 2 (mod 4)`! -/
theorem mutant_M32_dropping_deficit_bound_allows_empty_coset :
    ¬ (∀ (q n c : ℕ), 0 < q → 1 ≤ n → c < 4 →
        ∀ A : Finset (ZMod (4 * q)), ValidFonSet (4 * q) n A →
          1 ≤ (A.filter (fun x : ZMod (4 * q) => x.val % 4 = c)).card) := by
  intro hMut
  let A8 : Finset (ZMod (4 * 2)) := {0, 1, 3}
  have hVal8 : ValidFonSet (4 * 2) 3 A8 := by
    refine ⟨by decide, ?_⟩
    intro M hSupp hCard hSum
    rcases Multiset.card_eq_three.mp hCard with ⟨a, b, d, rfl⟩
    have ha : a ∈ A8 := hSupp a (by simp)
    have hb : b ∈ A8 := hSupp b (by simp)
    have hd : d ∈ A8 := hSupp d (by simp)
    revert hSum
    fin_cases ha <;> fin_cases hb <;> fin_cases hd <;> decide
  have hBad := hMut 2 3 2 (by decide) (by decide) (by decide) A8 hVal8
  have hCard0 : (A8.filter (fun x : ZMod 8 => x.val % 4 = 2)).card = 0 := by decide
  change 1 ≤ (A8.filter (fun x : ZMod 8 => x.val % 4 = 2)).card at hBad
  rw [hCard0] at hBad
  omega

#print axioms mod4_all_cosets_occupied_and_cap
#print axioms mutant_M32_dropping_deficit_bound_allows_empty_coset
