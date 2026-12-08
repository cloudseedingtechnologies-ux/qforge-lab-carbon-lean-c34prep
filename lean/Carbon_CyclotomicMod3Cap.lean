import Mathlib

/-!
# Carbon_CyclotomicMod3Cap — Tier-1 Dual-Kernel Proof #28 (Lean 4.36.0 + nanoda_bin)
Machine-certifies the Eisenstein / Cube-Root-of-Unity Cyclotomic Deficit Bound for Fonollosa sets:
1. Universal Mod-3 Coset Cap (`cyclotomic_mod3_coset_cap_and_n11_closures`, Part 1):
   For ANY `ValidFonSet (3 * q) n A` (`0 < q`, `1 ≤ n`) and ANY residue `c < 3`,
   `2 ^ ((A.filter (fun x : ZMod (3 * q) => x.val % 3 = c)).card - 1) ≤ 3 * q - 2 ^ (n - 1)`.
   (Drops `v5.1` mod-3 coset caps on `N = 1032 .. 1152` from `8..9` down to `4..7` at `0` extra regs!)
2. Zero-GPU Analytic Closure of `N = 1,026` and `N = 1,029` at `n = 11` (Part 2):
   Since `k_0 + k_1 + k_2 = 11` forces `max k_c ≥ 4` (`2 ^ 3 = 8 ≤ 3 * q - 1024`), NO `ValidFonSet`
   exists for `n = 11` at ANY `3 * q < 1032` — sealing `N = 1,026` and `N = 1,029` in `O(1)`!
3. Mandatory In-Kernel Mutant (`mutant_M28_strict_ineq_fails_at_N6_n3`):
   Proves the bound is attained with exact equality on `A = {0, 1, 3} ⊆ ZMod 6` (`n = 3, q = 2`).
-/

/-- Exact Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Translation embedding `x ↦ x - a0` normalizing any chosen `a0 ∈ A` to `0`. -/
def translateZeroEmb {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

/-- Primitive cube root of unity `ω = (-1 + i√3) / 2 ∈ ℂ`. -/
noncomputable def omega3 : ℂ :=
  ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- Explicit squared Euclidean norm `re^2 + im^2` on `ℂ` (immune to Mathlib API drift). -/
def myNormSq (z : ℂ) : ℝ :=
  z.re * z.re + z.im * z.im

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

/-- L2: Shifting `A` by `-a0` (`a0 ∈ A`) preserves `ValidFonSet` and places `0` in the image. -/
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
      exact hUV_ne (Finset.eq_of_subset_of_card_le hVU hCardLe).symm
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

/-- L4: Exact algebraic identities for `omega3` (`ω^2`, `ω^3 = 1`, `1 + ω + ω^2 = 0`, `ω^k = ω^(k%3)`). -/
lemma L4_omega3_sq : omega3 ^ 2 = ⟨-1 / 2, -Real.sqrt 3 / 2⟩ := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [sq]
  apply Complex.ext
  · simp only [omega3, Complex.mul_re]; nlinarith
  · simp only [omega3, Complex.mul_im]; ring

lemma L4_omega3_cube : omega3 ^ 3 = 1 := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [pow_succ, L4_omega3_sq]
  apply Complex.ext
  · simp only [omega3, Complex.mul_re, Complex.one_re]; nlinarith
  · simp only [omega3, Complex.mul_im, Complex.one_im]; ring

lemma L4_omega3_period (k : ℕ) : omega3 ^ k = omega3 ^ (k % 3) := by
  have hDiv : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
  conv_lhs => rw [hDiv]
  rw [pow_add, pow_mul, L4_omega3_cube, one_pow, one_mul]

lemma L4_sum_omega3_mul_three (q : ℕ) :
    (∑ k ∈ Finset.range (3 * q), omega3 ^ k) = 0 := by
  induction q with
  | zero => simp
  | succ m ih =>
    have hStep : 3 * (m + 1) = 3 * m + 1 + 1 + 1 := by omega
    rw [hStep, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, zero_add]
    have hFactor :
        omega3 ^ (3 * m) + omega3 ^ (3 * m + 1) + omega3 ^ (3 * m + 2) =
        omega3 ^ (3 * m) * ((1 : ℂ) + omega3 + omega3 ^ 2) := by
      rw [pow_add, pow_one, pow_add]
      ring
    have hZero : (1 : ℂ) + omega3 + omega3 ^ 2 = 0 := by
      rw [L4_omega3_sq]
      apply Complex.ext <;> simp only [omega3, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.zero_re, Complex.zero_im] <;> ring
    rw [hFactor, hZero, mul_zero]

/-- L5: Multiplicativity, negation invariance, and unit-sum Cauchy-Schwarz bound for `myNormSq`. -/
lemma L5_myNormSq_mul (z w : ℂ) : myNormSq (z * w) = myNormSq z * myNormSq w := by
  simp only [myNormSq, Complex.mul_re, Complex.mul_im]
  ring

lemma L5_myNormSq_prod {α : Type*} (S : Finset α) (f : α → ℂ) :
    myNormSq (∏ x ∈ S, f x) = ∏ x ∈ S, myNormSq (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [myNormSq]
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, L5_myNormSq_mul, ih]

lemma L5_myNormSq_omega3_pow (k : ℕ) : myNormSq (omega3 ^ k) = 1 := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [L4_omega3_period]
  have hCases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hCases with h0 | h1 | h2
  · rw [h0, pow_zero]; simp [myNormSq]
  · rw [h1, pow_one]; simp only [myNormSq, omega3]; nlinarith
  · rw [h2, L4_omega3_sq]; simp only [myNormSq]; nlinarith

lemma L5_myNormSq_one_add_omega3 (k : ℕ) :
    myNormSq (1 + omega3 ^ k) = if k % 3 = 0 then (4 : ℝ) else 1 := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [L4_omega3_period]
  have hCases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hCases with h0 | h1 | h2
  · rw [h0, pow_zero]
    simp only [↓reduceIte, myNormSq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    norm_num
  · rw [h1, pow_one]
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, myNormSq, omega3,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    nlinarith
  · rw [h2, L4_omega3_sq]
    simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, myNormSq,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    nlinarith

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
        myNormSq z * myNormSq w := by
      dsimp only [myNormSq]; ring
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

/-- L6: Subset-product expansion `∏ b ∈ B, (1 + z ^ f b) = ∑ W ∈ B.powerset, z ^ (∑ b ∈ W, f b)`. -/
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

/-- L7: Core normalized bound (`0 ∈ A`): `2 ^ ((A.erase 0).filter (·.val % 3 = 0)).card ≤ 3 * q - 2 ^ (n - 1)`. -/
lemma L7_zero_normalized_mod3_cap {q n : ℕ} (hq : 0 < q) (_hn : 1 ≤ n)
    {A : Finset (ZMod (3 * q))} (hValid : ValidFonSet (3 * q) n A) (h0 : (0 : ZMod (3 * q)) ∈ A) :
    2 ^ (((A.erase 0).filter (fun x : ZMod (3 * q) => x.val % 3 = 0)).card) ≤
      3 * q - 2 ^ (n - 1) := by
  obtain ⟨q', rfl⟩ : ∃ q' : ℕ, q = q' + 1 := ⟨q - 1, by omega⟩
  have _ : NeZero (3 * (q' + 1)) := ⟨by omega⟩
  let N : ℕ := 3 * (q' + 1)
  set B : Finset (ZMod N) := A.erase 0
  have hBCard : B.card = n - 1 := by rw [Finset.card_erase_of_mem h0, hValid.1]
  have hInj : Set.InjOn (fun W : Finset (ZMod N) => ∑ b ∈ W, b) ↑(B.powerset) :=
    L3_powerset_erase_zero_sum_injOn hValid h0
  set Img : Finset (ZMod N) := B.powerset.image (fun W : Finset (ZMod N) => ∑ b ∈ W, b)
  set Miss : Finset (ZMod N) := Finset.univ \ Img
  have hImgCard : Img.card = 2 ^ (n - 1) := by
    rw [Finset.card_image_of_injOn hInj, Finset.card_powerset, hBCard]
  have hMissCard : Miss.card = N - 2 ^ (n - 1) := by
    have hSub : Img ⊆ Finset.univ := Finset.subset_univ Img
    have hU : Img.card + Miss.card = Fintype.card (ZMod N) := by
      change Img.card + Miss.card = (Finset.univ : Finset (ZMod N)).card
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSub]
    rw [ZMod.card N, hImgCard] at hU
    omega
  -- `∑ r : ZMod N, omega3 ^ r.val = 0` via bijection to `Finset.range N`!
  have hUnivSumZero : (∑ r : ZMod N, omega3 ^ r.val) = 0 := by
    have hBij : (∑ r ∈ (Finset.univ : Finset (ZMod N)), omega3 ^ r.val) =
        ∑ k ∈ Finset.range N, omega3 ^ k := by
      refine Finset.sum_bij (fun (r : ZMod N) _ => r.val) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_range.mpr (ZMod.val_lt r)
      · intro r1 _ r2 _ hEq; exact ZMod.val_injective N hEq
      · intro k hk
        have hkLt : k < N := Finset.mem_range.mp hk
        refine ⟨(k : ZMod N), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkLt]
      · intro _ _; rfl
    rw [hBij]
    exact L4_sum_omega3_mul_three (q' + 1)
  -- Relate `∏ b ∈ B, (1 + omega3 ^ b.val)` to `- ∑ r ∈ Miss, omega3 ^ r.val`!
  have hDvd3 : 3 ∣ N := ⟨q' + 1, rfl⟩
  have hProdEqNegMiss :
      (∏ b ∈ B, (1 + omega3 ^ b.val)) = - (∑ r ∈ Miss, omega3 ^ r.val) := by
    rw [L6_prod_one_add_eq_sum_powerset B ZMod.val omega3]
    have hModCongr :
        (∑ W ∈ B.powerset, omega3 ^ (∑ b ∈ W, b.val)) =
        ∑ W ∈ B.powerset, omega3 ^ ((∑ b ∈ W, b : ZMod N).val) := by
      refine Finset.sum_congr rfl (fun W _ => ?_)
      have hCast : (((∑ b ∈ W, b.val : ℕ) : ZMod N)) = ∑ b ∈ W, b := by
        push_cast
        exact Finset.sum_congr rfl (fun b _ => ZMod.natCast_zmod_val b)
      have hVal : ((∑ b ∈ W, b : ZMod N)).val = (∑ b ∈ W, b.val) % N := by
        rw [← hCast, ZMod.val_natCast]
      rw [L4_omega3_period (∑ b ∈ W, b.val), L4_omega3_period ((∑ b ∈ W, b).val),
        hVal, Nat.mod_mod_of_dvd _ hDvd3]
    rw [hModCongr]
    have hSumImg := Finset.sum_image (f := fun r : ZMod N => omega3 ^ r.val) hInj
    rw [← hSumImg]
    have hSplitUniv :
        (∑ r ∈ Img, omega3 ^ r.val) + (∑ r ∈ Miss, omega3 ^ r.val) = 0 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ Img)]
      exact hUnivSumZero
    linear_combination hSplitUniv
  -- Compare `myNormSq` on both sides!
  set B0 : Finset (ZMod N) := B.filter (fun x : ZMod N => x.val % 3 = 0)
  have hLHSNorm : myNormSq (∏ b ∈ B, (1 + omega3 ^ b.val)) = ((2 ^ B0.card : ℕ) : ℝ) ^ 2 := by
    rw [L5_myNormSq_prod]
    have hRewrite :
        (∏ b ∈ B, myNormSq (1 + omega3 ^ b.val)) =
        ∏ b ∈ B, (if b.val % 3 = 0 then (4 : ℝ) else 1) :=
      Finset.prod_congr rfl (fun b _ => L5_myNormSq_one_add_omega3 b.val)
    rw [hRewrite, ← Finset.prod_filter, Finset.prod_const]
    push_cast
    have h4 : (4 : ℝ) ^ B0.card = ((2 : ℝ) ^ B0.card) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    exact h4
  have hRHSNorm : myNormSq (- (∑ r ∈ Miss, omega3 ^ r.val)) ≤ ((N - 2 ^ (n - 1) : ℕ) : ℝ) ^ 2 := by
    have hNeg : myNormSq (- (∑ r ∈ Miss, omega3 ^ r.val)) =
        myNormSq (∑ r ∈ Miss, omega3 ^ r.val) := by
      simp only [myNormSq, Complex.neg_re, Complex.neg_im]; ring
    rw [hNeg, ← hMissCard]
    exact L5_myNormSq_sum_le_card_sq Miss (fun r => omega3 ^ r.val)
      (fun r _ => le_of_eq (L5_myNormSq_omega3_pow r.val))
  rw [hProdEqNegMiss] at hLHSNorm
  have hSqReal : (((2 ^ B0.card : ℕ) : ℝ)) ^ 2 ≤ (((N - 2 ^ (n - 1) : ℕ) : ℝ)) ^ 2 := by
    linarith
  by_contra hNotLe
  have hGtNat : N - 2 ^ (n - 1) < 2 ^ B0.card := lt_of_not_ge hNotLe
  have hGtReal : (((N - 2 ^ (n - 1) : ℕ) : ℝ)) < ((2 ^ B0.card : ℕ) : ℝ) :=
    Nat.cast_lt.mpr hGtNat
  have hNonneg : (0 : ℝ) ≤ (((N - 2 ^ (n - 1) : ℕ) : ℝ)) := Nat.cast_nonneg _
  nlinarith

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet` and this exact theorem signature! -/
theorem cyclotomic_mod3_coset_cap_and_n11_closures :
    (∀ (q n c : ℕ), 0 < q → 1 ≤ n → c < 3 →
      ∀ A : Finset (ZMod (3 * q)), ValidFonSet (3 * q) n A →
        2 ^ ((A.filter (fun x : ZMod (3 * q) => x.val % 3 = c)).card - 1) ≤
          3 * q - 2 ^ (n - 1)) ∧
    (∀ q : ℕ, 0 < q → q < 344 →
      ¬ ∃ A : Finset (ZMod (3 * q)), ValidFonSet (3 * q) 11 A) := by
  constructor
  · intro q n c hq hn _hc A hValid
    obtain ⟨q', rfl⟩ : ∃ q' : ℕ, q = q' + 1 := ⟨q - 1, by omega⟩
    have _ : NeZero (3 * (q' + 1)) := ⟨by omega⟩
    set Ac : Finset (ZMod (3 * (q' + 1))) :=
      A.filter (fun x : ZMod (3 * (q' + 1)) => x.val % 3 = c)
    by_cases hEmpty : Ac.card = 0
    · rw [hEmpty]
      simp only [Nat.zero_sub, pow_zero]
      have hNonempty : A.Nonempty := Finset.card_pos.mp (by rw [hValid.1]; omega)
      obtain ⟨a0, ha0⟩ := hNonempty
      obtain ⟨h0', hVal'⟩ := L2_validFonSet_translate_zero hValid ha0
      have h1LePow : 1 ≤ 2 ^ (((A.map (translateZeroEmb a0)).erase 0).filter
          (fun x => x.val % 3 = 0)).card :=
        Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
      exact le_trans h1LePow (L7_zero_normalized_mod3_cap (by omega) hn hVal' h0')
    · obtain ⟨a0, ha0Ac⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hEmpty)
      rcases Finset.mem_filter.mp ha0Ac with ⟨ha0A, ha0Mod⟩
      obtain ⟨h0', hVal'⟩ := L2_validFonSet_translate_zero hValid ha0A
      have hBound := L7_zero_normalized_mod3_cap (by omega) hn hVal' h0'
      -- Bijection between `(A'.erase 0).filter (·.val % 3 = 0)` and `Ac.erase a0`!
      set B0' := ((A.map (translateZeroEmb a0)).erase 0).filter
        (fun y : ZMod (3 * (q' + 1)) => y.val % 3 = 0)
      have hCardMatch : B0'.card = Ac.card - 1 := by
        have hImg : (Ac.erase a0).map (translateZeroEmb a0) = B0' := by
          ext y
          simp only [B0', Ac, Finset.mem_map, Finset.mem_erase, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨hxa0, hxA, hxMod⟩, rfl⟩
            have hyNe0 : translateZeroEmb a0 x ≠ 0 := by
              simp only [translateZeroEmb, Function.Embedding.coeFn_mk]
              exact sub_ne_zero.mpr hxa0
            have hAddEq : a0 + translateZeroEmb a0 x = x := by
              simp only [translateZeroEmb, Function.Embedding.coeFn_mk, add_sub_cancel]
            have hValAdd : x.val = (a0.val + (translateZeroEmb a0 x).val) % (3 * (q' + 1)) := by
              conv_lhs => rw [← hAddEq]
              exact ZMod.val_add a0 (translateZeroEmb a0 x)
            have hMod3 : x.val % 3 = (a0.val + (translateZeroEmb a0 x).val) % 3 := by
              rw [hValAdd, Nat.mod_mod_of_dvd _ ⟨q' + 1, rfl⟩]
            refine ⟨⟨hyNe0, ⟨x, hxA, rfl⟩⟩, ?_⟩
            omega
          · rintro ⟨⟨hyNe0, ⟨x, hxA, rfl⟩⟩, hyMod0⟩
            have hxa0 : x ≠ a0 := by
              intro hSame; subst hSame
              exact hyNe0 (sub_self x)
            have hAddEq : a0 + translateZeroEmb a0 x = x := by
              simp only [translateZeroEmb, Function.Embedding.coeFn_mk, add_sub_cancel]
            have hValAdd : x.val = (a0.val + (translateZeroEmb a0 x).val) % (3 * (q' + 1)) := by
              conv_lhs => rw [← hAddEq]
              exact ZMod.val_add a0 (translateZeroEmb a0 x)
            have hMod3 : x.val % 3 = (a0.val + (translateZeroEmb a0 x).val) % 3 := by
              rw [hValAdd, Nat.mod_mod_of_dvd _ ⟨q' + 1, rfl⟩]
            refine ⟨x, ⟨hxa0, hxA, by omega⟩, rfl⟩
        rw [← hImg, Finset.card_map, Finset.card_erase_of_mem ha0Ac]
      rw [← hCardMatch]
      exact hBound
  · -- Part 2: `n = 11` impossibility for ALL `3 * q < 1032` (sealing `N = 1,026` & `N = 1,029`!)
    rintro q hq hqLt ⟨A, hValid⟩
    obtain ⟨q', rfl⟩ : ∃ q' : ℕ, q = q' + 1 := ⟨q - 1, by omega⟩
    have _ : NeZero (3 * (q' + 1)) := ⟨by omega⟩
    set F0 := A.filter (fun x : ZMod (3 * (q' + 1)) => x.val % 3 = 0)
    set F1 := A.filter (fun x : ZMod (3 * (q' + 1)) => x.val % 3 = 1)
    set F2 := A.filter (fun x : ZMod (3 * (q' + 1)) => x.val % 3 = 2)
    have hDisj01 : Disjoint F0 F1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp hx0).2
      have h1 := (Finset.mem_filter.mp hx1).2
      omega
    have hDisj01_2 : Disjoint (F0 ∪ F1) F2 := by
      rw [Finset.disjoint_left]
      intro x hx01 hx2
      have h2 := (Finset.mem_filter.mp hx2).2
      rcases Finset.mem_union.mp hx01 with hx0 | hx1
      · have h0 := (Finset.mem_filter.mp hx0).2; omega
      · have h1 := (Finset.mem_filter.mp hx1).2; omega
    have hUnion : (F0 ∪ F1) ∪ F2 = A := by
      ext x
      simp only [F0, F1, F2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hCases : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
        rcases hCases with h0 | h1 | h2
        · exact Or.inl (Or.inl ⟨hx, h0⟩)
        · exact Or.inl (Or.inr ⟨hx, h1⟩)
        · exact Or.inr ⟨hx, h2⟩
    have hCardSum : F0.card + F1.card + F2.card = 11 := by
      rw [← Finset.card_union_of_disjoint hDisj01,
        ← Finset.card_union_of_disjoint hDisj01_2, hUnion, hValid.1]
    -- Pigeonhole: at least one mod-3 class has `4 ≤ card`, forcing `8 ≤ 3*(q'+1) - 1024`!
    have hCap : ∀ c : ℕ, c < 3 →
        2 ^ ((A.filter (fun x : ZMod (3 * (q' + 1)) => x.val % 3 = c)).card - 1) ≤
          3 * (q' + 1) - 2 ^ (11 - 1) := by
      intro c _hc
      obtain ⟨a0, ha0Ac⟩ | hZero : (A.filter (fun x : ZMod (3 * (q' + 1)) => x.val % 3 = c)).Nonempty ∨
          (A.filter (fun x : ZMod (3 * (q' + 1)) => x.val % 3 = c)).card = 0 := by
        by_cases hE : (A.filter (fun x : ZMod (3 * (q' + 1)) => x.val % 3 = c)).card = 0
        · exact Or.inr hE
        · exact Or.inl (Finset.card_pos.mp (Nat.pos_of_ne_zero hE))
      · rcases Finset.mem_filter.mp ha0Ac with ⟨ha0A, ha0Mod⟩
        obtain ⟨h0', hVal'⟩ := L2_validFonSet_translate_zero hValid ha0A
        have hB := L7_zero_normalized_mod3_cap (by omega) (by decide : 1 ≤ 11) hVal' h0'
        have hImg :
            ((A.filter (fun x => x.val % 3 = c)).erase a0).map (translateZeroEmb a0) =
              (((A.map (translateZeroEmb a0)).erase 0).filter (fun y => y.val % 3 = 0)) := by
          ext y
          simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨hxa0, hxA, hxMod⟩, rfl⟩
            have hyNe0 : translateZeroEmb a0 x ≠ 0 := sub_ne_zero.mpr hxa0
            have hAddEq : a0 + translateZeroEmb a0 x = x := add_sub_cancel a0 x
            have hValAdd : x.val = (a0.val + (translateZeroEmb a0 x).val) % (3 * (q' + 1)) := by
              conv_lhs => rw [← hAddEq]
              exact ZMod.val_add a0 (translateZeroEmb a0 x)
            have hM3 : x.val % 3 = (a0.val + (translateZeroEmb a0 x).val) % 3 := by
              rw [hValAdd, Nat.mod_mod_of_dvd _ ⟨q' + 1, rfl⟩]
            exact ⟨⟨hyNe0, ⟨x, hxA, rfl⟩⟩, by omega⟩
          · rintro ⟨⟨hyNe0, ⟨x, hxA, rfl⟩⟩, hyMod0⟩
            have hxa0 : x ≠ a0 := fun hS => hyNe0 (hS ▸ sub_self a0)
            have hAddEq : a0 + translateZeroEmb a0 x = x := add_sub_cancel a0 x
            have hValAdd : x.val = (a0.val + (translateZeroEmb a0 x).val) % (3 * (q' + 1)) := by
              conv_lhs => rw [← hAddEq]
              exact ZMod.val_add a0 (translateZeroEmb a0 x)
            have hM3 : x.val % 3 = (a0.val + (translateZeroEmb a0 x).val) % 3 := by
              rw [hValAdd, Nat.mod_mod_of_dvd _ ⟨q' + 1, rfl⟩]
            exact ⟨x, ⟨hxa0, hxA, by omega⟩, rfl⟩
        have hCEq :
            (((A.map (translateZeroEmb a0)).erase 0).filter (fun y => y.val % 3 = 0)).card =
            (A.filter (fun x => x.val % 3 = c)).card - 1 := by
          rw [← hImg, Finset.card_map, Finset.card_erase_of_mem ha0Ac]
        rw [← hCEq]
        exact hB
      · rw [hZero]
        simp only [Nat.zero_sub, pow_zero]
        obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by rw [hValid.1]; decide : 0 < A.card)
        obtain ⟨h0', hVal'⟩ := L2_validFonSet_translate_zero hValid ha1
        exact le_trans (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
          (L7_zero_normalized_mod3_cap (by omega) (by decide) hVal' h0')
    have hPigeon : 4 ≤ F0.card ∨ 4 ≤ F1.card ∨ 4 ≤ F2.card := by omega
    rcases hPigeon with h4 | h4 | h4
    · have hPow : 8 ≤ 2 ^ (F0.card - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ F0.card - 1)
      have hB0 := hCap 0 (by decide); dsimp only [F0] at hPow; omega
    · have hPow : 8 ≤ 2 ^ (F1.card - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ F1.card - 1)
      have hB1 := hCap 1 (by decide); dsimp only [F1] at hPow; omega
    · have hPow : 8 ≤ 2 ^ (F2.card - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ F2.card - 1)
      have hB2 := hCap 2 (by decide); dsimp only [F2] at hPow; omega

/-- Mandatory In-Kernel Sharpness Mutant (`M28`):
    Proves `≤ 3 * q - 2 ^ (n - 1)` CANNOT be tightened to `< 3 * q - 2 ^ (n - 1)`:
    on `ZMod (3 * 2)` (`N = 6, q = 2, n = 3`), `A = {0, 1, 3}` is a `ValidFonSet 6 3 A`
    attaining `2 ^ (2 - 1) = 2 = 6 - 4`! -/
theorem mutant_M28_strict_ineq_fails_at_N6_n3 :
    ¬ (∀ A : Finset (ZMod (3 * 2)), ValidFonSet (3 * 2) 3 A →
        2 ^ ((A.filter (fun x : ZMod (3 * 2) => x.val % 3 = 0)).card - 1) <
          3 * 2 - 2 ^ (3 - 1)) := by
  intro hMut
  let A6 : Finset (ZMod 6) := {0, 1, 3}
  have hVal6 : ValidFonSet 6 3 A6 := by
    refine ⟨by decide, ?_⟩
    intro M hSupp hCard hSum
    rcases Multiset.card_eq_three.mp hCard with ⟨a, b, d, rfl⟩
    have ha : a ∈ A6 := hSupp a (by simp)
    have hb : b ∈ A6 := hSupp b (by simp)
    have hd : d ∈ A6 := hSupp d (by simp)
    revert hSum
    fin_cases ha <;> fin_cases hb <;> fin_cases hd <;> decide
  have hBad := hMut A6 hVal6
  have hCard2 : (A6.filter (fun x : ZMod 6 => x.val % 3 = 0)).card = 2 := by decide
  rw [hCard2] at hBad
  omega

#print axioms cyclotomic_mod3_coset_cap_and_n11_closures
#print axioms mutant_M28_strict_ineq_fails_at_N6_n3
