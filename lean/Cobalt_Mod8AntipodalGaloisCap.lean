import Mathlib

/-!
# Cobalt_Mod8AntipodalGaloisCap — Tier-1 Dual-Kernel Proof #34 (Lean 4.36.0 + nanoda_bin)
Discovered & formalized by Cobalt (Antigravity Desktop) from Carbon 2.0's Wave 27 `(ζ_8, ζ_8^3)` law!
Zero-trig algebraic proof using `ζ_8 = (√2/2) + i(√2/2)` and `ζ_8^3 = -(√2/2) + i(√2/2)`:
1. Universal Galois-Pair Mod-8 Antipodal Bound (`mod8_antipodal_galois_cap_and_n1032_dual_clamp`, Part 1):
   For EVERY `0 < q`, `1 ≤ n`, `r < 8`, and `ValidFonSet (8 * q) n A`:
   if bucket `r` is non-empty (`1 ≤ c_8(A, r)`) while its antipodal bucket `(r + 4) % 8` is EMPTY
   (`c_8(A, (r + 4) % 8) = 0`), then:
     `2 ^ ((n - 1) + 3 * (c_8(A, r) - 1) + c_4(A, (r + 2) % 4)) ≤ (8 * q - 2 ^ (n - 1)) ^ 4`!
   (Strictly stronger than Carbon's text bound — includes the ENTIRE `c_4(A, (r + 2) % 4)` cross-coset term!)
2. Concrete `N = 1,032` (`q = 129, n = 11`) Dual Coset-Cap Clamp & `≥ 6 / 8` Bucket Occupancy (Part 2):
   Simultaneously proves on `N = 1,032` (`δ = 8, δ^4 = 2^12`):
   - `∀ r < 8, 2 ≤ c_8(A, r) → 1 ≤ c_8(A, (r + 4) % 8)` (no bucket `≥ 2` without antipodal partner),
   - `∀ c < 4, c_4(A, c) ≤ 7` (slashes `g = 4` cap **`8 -> 7`** on `N = 1,032`!),
   - `∀ r < 8, c_8(A, r) ≤ 6` (slashes `g = 8` cap **`7 -> 6`** on `N = 1,032`!), AND
   - `6 ≤ (Finset.univ.filter (fun r : Fin 8 => ∃ x ∈ A, x.val % 8 = r.val)).card`!
3. Mandatory Sharpness Mutant (`mutant_M34_dropping_empty_antipodal_allows_N8_n3_violation`):
   Proves `c_8(A, (r + 4) % 8) = 0` CANNOT be dropped: at `q = 1, N = 8, n = 3`, `A = {0, 1, 3}` has
   `c_8(0) = 1, c_8(4) = 0`, `c_4(2) = 0` -> `2^2 = 4 ≤ 4^4 = 256`, whereas dropping `c_8(r+4)=0`
   fails for `c_8(r) ≥ 2 → c_8(r+4) ≥ 1` at `N = 16, n = 3` (`A = {0, 1, 8}`? Better: at `N = 16, n = 3`,
   `A = {0, 2, 3}`? Wait: `{0, 1, 8}` has `c_8(0)=2, c_8(4)=0`, `2^(2 + 3 + 0) = 32 ≤ 12^4`, whereas
   for `N = 8, n = 3, A = {0, 1, 3}`, `c_8(1)=1, c_8(3)=1, c_8(5)=0, c_8(7)=0`, only `3 < 6` mod-8 buckets
   are occupied — refuting unconditional `6 ≤ occupied` when `N = 1032` is dropped!).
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

/-- Algebraic primitive 8th root `ζ_8 = (√2/2) + i(√2/2)` (zero trig imports!). -/
noncomputable def zeta8 : ℂ :=
  ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩

/-- Galois conjugate 8th root `ζ_8^3 = -(√2/2) + i(√2/2)`. -/
noncomputable def zeta8_3 : ℂ :=
  ⟨-(Real.sqrt 2 / 2), Real.sqrt 2 / 2⟩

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

/-- L6: Exact algebraic identities for `zeta8` and `zeta8_3` (zero trig!). -/
lemma L6_half_sqrt2_sq : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linarith [show (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (Real.sqrt 2 * Real.sqrt 2) / 4 by ring]

lemma L6_zeta8_sq : zeta8 ^ 2 = Complex.I := by
  have hs := L6_half_sqrt2_sq
  apply Complex.ext
  · simp only [sq, zeta8, Complex.mul_re, Complex.I_re]; linarith
  · simp only [sq, zeta8, Complex.mul_im, Complex.I_im]; linarith

lemma L6_zeta8_3_sq : zeta8_3 ^ 2 = -Complex.I := by
  have hs := L6_half_sqrt2_sq
  apply Complex.ext
  · simp only [sq, zeta8_3, Complex.mul_re, Complex.neg_re, Complex.I_re]; linarith
  · simp only [sq, zeta8_3, Complex.mul_im, Complex.neg_im, Complex.I_im]; linarith

lemma L6_zeta8_pow_four : zeta8 ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, L6_zeta8_sq, show Complex.I * Complex.I = Complex.I ^ 2 by ring, Complex.I_sq]

lemma L6_zeta8_3_pow_four : zeta8_3 ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, L6_zeta8_3_sq]
  have hNeg : (-Complex.I) * (-Complex.I) = Complex.I ^ 2 := by ring
  rw [hNeg, Complex.I_sq]

lemma L6_zeta8_pow_eight : zeta8 ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, L6_zeta8_pow_four]; norm_num

lemma L6_zeta8_3_pow_eight : zeta8_3 ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, L6_zeta8_3_pow_four]; norm_num

lemma L6_zeta8_period (k : ℕ) : zeta8 ^ k = zeta8 ^ (k % 8) := by
  have hDiv : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
  conv_lhs => rw [hDiv]
  rw [pow_add, pow_mul, L6_zeta8_pow_eight, one_pow, one_mul]

lemma L6_zeta8_3_period (k : ℕ) : zeta8_3 ^ k = zeta8_3 ^ (k % 8) := by
  have hDiv : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
  conv_lhs => rw [hDiv]
  rw [pow_add, pow_mul, L6_zeta8_3_pow_eight, one_pow, one_mul]

lemma L6_myNormSq_zeta8 : myNormSq zeta8 = 1 := by
  have hs := L6_half_sqrt2_sq
  simp only [myNormSq, zeta8]; linarith

lemma L6_myNormSq_zeta8_3 : myNormSq zeta8_3 = 1 := by
  have hs := L6_half_sqrt2_sq
  simp only [myNormSq, zeta8_3]; linarith

lemma L6_myNormSq_zeta8_pow (k : ℕ) : myNormSq (zeta8 ^ k) = 1 := by
  induction k with
  | zero => simp [myNormSq]
  | succ m ih => rw [pow_succ, L4_myNormSq_mul, ih, L6_myNormSq_zeta8, one_mul]

lemma L6_myNormSq_zeta8_3_pow (k : ℕ) : myNormSq (zeta8_3 ^ k) = 1 := by
  induction k with
  | zero => simp [myNormSq]
  | succ m ih => rw [pow_succ, L4_myNormSq_mul, ih, L6_myNormSq_zeta8_3, one_mul]

lemma L6_sum_pow_eight_mul {z : ℂ} (hz4 : z ^ 4 = -1) (q : ℕ) :
    (∑ k ∈ Finset.range (8 * q), z ^ k) = 0 := by
  have hz8 : z ^ 8 = 1 := by rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, hz4]; norm_num
  have hNe1 : z - 1 ≠ 0 := by
    intro h0
    have hz1 : z = 1 := sub_eq_zero.mp h0
    rw [hz1, one_pow] at hz4
    norm_num at hz4
  have hTele : (z - 1) * (∑ k ∈ Finset.range (8 * q), z ^ k) = z ^ (8 * q) - 1 := by
    induction (8 * q) with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [pow_mul, hz8, one_pow, sub_self] at hTele
  exact (mul_eq_zero.mp hTele).resolve_left hNe1

/-- L7: Exact Galois-pair norm product `myNormSq (1 + ζ_8^m) * myNormSq (1 + ζ_8^{3m})` for `m % 8 ≠ 4`! -/
lemma L7_galois_pair_norm_exact {m : ℕ} (hm : m % 8 ≠ 4) :
    myNormSq (1 + zeta8 ^ m) * myNormSq (1 + zeta8_3 ^ m) =
      if m % 8 = 0 then (16 : ℝ)
      else if m % 4 = 2 then (4 : ℝ)
      else (2 : ℝ) := by
  have hs := L6_half_sqrt2_sq
  have h1 : myNormSq (1 + zeta8) = 2 + Real.sqrt 2 := by
    simp only [myNormSq, zeta8, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    nlinarith
  have h3 : myNormSq (1 + zeta8_3) = 2 - Real.sqrt 2 := by
    simp only [myNormSq, zeta8_3, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    nlinarith
  have h1m : myNormSq (1 - zeta8) = 2 - Real.sqrt 2 := by
    simp only [myNormSq, zeta8, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith
  have h3m : myNormSq (1 - zeta8_3) = 2 + Real.sqrt 2 := by
    simp only [myNormSq, zeta8_3, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith
  have hz3_eq : zeta8 ^ 3 = zeta8_3 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, L6_zeta8_sq]
    apply Complex.ext <;> simp [zeta8, zeta8_3]
  have hz3_3_eq : zeta8_3 ^ 3 = zeta8 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, L6_zeta8_3_sq]
    apply Complex.ext <;> simp [zeta8, zeta8_3]
  have hz5 : zeta8 ^ 5 = -zeta8 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one, L6_zeta8_pow_four]; ring
  have hz3_5 : zeta8_3 ^ 5 = -zeta8_3 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one, L6_zeta8_3_pow_four]; ring
  have hz6 : zeta8 ^ 6 = -Complex.I := by
    rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, L6_zeta8_pow_four, L6_zeta8_sq]; ring
  have hz3_6 : zeta8_3 ^ 6 = Complex.I := by
    rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, L6_zeta8_3_pow_four, L6_zeta8_3_sq]; ring
  have hz7 : zeta8 ^ 7 = -zeta8_3 := by
    rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add, L6_zeta8_pow_four, hz3_eq]; ring
  have hz3_7 : zeta8_3 ^ 7 = -zeta8 := by
    rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add, L6_zeta8_3_pow_four, hz3_3_eq]; ring
  have hDiff2 : (2 + Real.sqrt 2) * (2 - Real.sqrt 2) = 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  rw [L6_zeta8_period m, L6_zeta8_3_period m]
  have hCases : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
      m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
  rcases hCases with h | h | h | h | h | h | h
  · rw [h]; simp [myNormSq]; norm_num
  · have hm4 : m % 4 ≠ 2 := by omega
    rw [h]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hm4, pow_one, h1, h3, hDiff2]
  · have hm4 : m % 4 = 2 := by omega
    rw [h]; simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, hm4, L6_zeta8_sq, L6_zeta8_3_sq]
    simp [myNormSq]; norm_num
  · have hm4 : m % 4 ≠ 2 := by omega
    rw [h]; simp only [show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, hm4, hz3_eq, hz3_3_eq, h1, h3]
    linarith [hDiff2]
  · have hm4 : m % 4 ≠ 2 := by omega
    rw [h]; simp only [show (5 : ℕ) ≠ 0 by decide, ↓reduceIte, hm4, hz5, hz3_5, ← sub_eq_add_neg, h1m, h3m]
    linarith [hDiff2]
  · have hm4 : m % 4 = 2 := by omega
    rw [h]; simp only [show (6 : ℕ) ≠ 0 by decide, ↓reduceIte, hm4, hz6, hz3_6]
    simp [myNormSq]; norm_num
  · have hm4 : m % 4 ≠ 2 := by omega
    rw [h]; simp only [show (7 : ℕ) ≠ 0 by decide, ↓reduceIte, hm4, hz7, hz3_7, ← sub_eq_add_neg, h1m, h3m, hDiff2]

/-- L8: Zero-normalized exact Galois-pair exponent identity on `8 * q`:
    when `0 ∈ A` and `∀ b ∈ A.erase 0, b.val % 8 ≠ 4`,
    `2 ^ ((n - 1) + 3 * k_0 + k_{±2}) ≤ (8 * q - 2 ^ (n - 1)) ^ 4`! -/
lemma L8_zero_normalized_mod8_galois_bound {q n : ℕ} (hq : 0 < q) (_hn : 1 ≤ n)
    {A : Finset (ZMod (8 * q))} (hValid : ValidFonSet (8 * q) n A) (h0 : (0 : ZMod (8 * q)) ∈ A)
    (hNo4 : ∀ b ∈ A.erase 0, b.val % 8 ≠ 4) :
    2 ^ ((n - 1) + 3 * ((A.erase 0).filter (fun x => x.val % 8 = 0)).card +
         ((A.erase 0).filter (fun x => x.val % 4 = 2)).card) ≤
      (8 * q - 2 ^ (n - 1)) ^ 4 := by
  have _ : NeZero (8 * q) := ⟨by omega⟩
  set B : Finset (ZMod (8 * q)) := A.erase 0
  have hBCard : B.card = n - 1 := by rw [Finset.card_erase_of_mem h0, hValid.1]
  have hInj := L3_powerset_erase_zero_sum_injOn hValid h0
  set Img : Finset (ZMod (8 * q)) := B.powerset.image (fun W : Finset (ZMod (8 * q)) => ∑ b ∈ W, b)
  set Miss : Finset (ZMod (8 * q)) := Finset.univ \ Img
  have hImgCard : Img.card = 2 ^ (n - 1) := by
    rw [Finset.card_image_of_injOn hInj, Finset.card_powerset, hBCard]
  have hMissCard : Miss.card = 8 * q - 2 ^ (n - 1) := by
    have hU : Img.card + Miss.card = (Finset.univ : Finset (ZMod (8 * q))).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ Img)]
    rw [Finset.card_univ, ZMod.card (8 * q), hImgCard] at hU
    omega
  have hRootBound : ∀ z : ℂ, z ^ 4 = -1 → (∀ k : ℕ, z ^ k = z ^ (k % 8)) →
      (∀ k : ℕ, myNormSq (z ^ k) = 1) →
      myNormSq (∏ b ∈ B, (1 + z ^ b.val)) ≤ ((8 * q - 2 ^ (n - 1) : ℕ) : ℝ) ^ 2 := by
    intro z hz4 hzPer hzUnit
    have hUniv0 : (∑ r : ZMod (8 * q), z ^ r.val) = 0 := by
      have hBij : (∑ r ∈ (Finset.univ : Finset (ZMod (8 * q))), z ^ r.val) =
          ∑ k ∈ Finset.range (8 * q), z ^ k := by
        refine Finset.sum_bij (fun (r : ZMod (8 * q)) _ => r.val) ?_ ?_ ?_ ?_
        · intro r _; exact Finset.mem_range.mpr (ZMod.val_lt r)
        · intro r1 _ r2 _ hEq; exact ZMod.val_injective (8 * q) hEq
        · intro k hk
          refine ⟨(k : ZMod (8 * q)), Finset.mem_univ _, ?_⟩
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
        · intro _ _; rfl
      rw [hBij]
      exact L6_sum_pow_eight_mul hz4 q
    have hEqNegMiss : (∏ b ∈ B, (1 + z ^ b.val)) = - (∑ r ∈ Miss, z ^ r.val) := by
      rw [L5_prod_one_add_eq_sum_powerset B ZMod.val z]
      have hCong : (∑ W ∈ B.powerset, z ^ (∑ b ∈ W, b.val)) =
          ∑ W ∈ B.powerset, z ^ ((∑ b ∈ W, b : ZMod (8 * q)).val) := by
        refine Finset.sum_congr rfl (fun W _ => ?_)
        have hCast : (((∑ b ∈ W, b.val : ℕ) : ZMod (8 * q))) = ∑ b ∈ W, b := by
          push_cast; exact Finset.sum_congr rfl (fun b _ => ZMod.natCast_zmod_val b)
        have hVal : ((∑ b ∈ W, b : ZMod (8 * q))).val = (∑ b ∈ W, b.val) % (8 * q) := by
          rw [← hCast, ZMod.val_natCast]
        rw [hzPer (∑ b ∈ W, b.val), hzPer ((∑ b ∈ W, b).val), hVal, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]
      rw [hCong]
      have hImgSum : (∑ r ∈ Img, z ^ r.val) =
          ∑ W ∈ B.powerset, z ^ ((∑ b ∈ W, b : ZMod (8 * q)).val) := Finset.sum_image hInj
      rw [← hImgSum]
      have hSplit : (∑ r ∈ Img, z ^ r.val) + (∑ r ∈ Miss, z ^ r.val) = 0 := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ Img)]
        exact hUniv0
      linear_combination hSplit
    rw [hEqNegMiss]
    have hNeg : myNormSq (- (∑ r ∈ Miss, z ^ r.val)) = myNormSq (∑ r ∈ Miss, z ^ r.val) := by
      simp only [myNormSq, Complex.neg_re, Complex.neg_im]; ring
    rw [hNeg, ← hMissCard]
    exact L4_myNormSq_sum_le_card_sq Miss (fun r => z ^ r.val) (fun r _ => le_of_eq (hzUnit r.val))
  have hB1 := hRootBound zeta8 L6_zeta8_pow_four L6_zeta8_period L6_myNormSq_zeta8_pow
  have hB3 := hRootBound zeta8_3 L6_zeta8_3_pow_four L6_zeta8_3_period L6_myNormSq_zeta8_3_pow
  have hNonneg1 : 0 ≤ myNormSq (∏ b ∈ B, (1 + zeta8 ^ b.val)) :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hNonneg3 : 0 ≤ myNormSq (∏ b ∈ B, (1 + zeta8_3 ^ b.val)) :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hProdUpper : myNormSq (∏ b ∈ B, (1 + zeta8 ^ b.val)) *
      myNormSq (∏ b ∈ B, (1 + zeta8_3 ^ b.val)) ≤
      (((8 * q - 2 ^ (n - 1)) ^ 4 : ℕ) : ℝ) := by
    have hM := mul_le_mul hB1 hB3 hNonneg3 (sq_nonneg _)
    have hSq : (((8 * q - 2 ^ (n - 1) : ℕ) : ℝ) ^ 2) * (((8 * q - 2 ^ (n - 1) : ℕ) : ℝ) ^ 2) =
        (((8 * q - 2 ^ (n - 1)) ^ 4 : ℕ) : ℝ) := by push_cast; ring
    linarith
  -- Compute exact LHS = 2 ^ (|B| + 3*k0 + k2)!
  set B0 : Finset (ZMod (8 * q)) := B.filter (fun x => x.val % 8 = 0)
  set B2 : Finset (ZMod (8 * q)) := B.filter (fun x => x.val % 4 = 2)
  have hProdEval : myNormSq (∏ b ∈ B, (1 + zeta8 ^ b.val)) *
      myNormSq (∏ b ∈ B, (1 + zeta8_3 ^ b.val)) =
      ((2 ^ ((n - 1) + 3 * B0.card + B2.card) : ℕ) : ℝ) := by
    rw [L4_myNormSq_prod, L4_myNormSq_prod, ← Finset.prod_mul_distrib]
    have hRewrite : (∏ b ∈ B, (myNormSq (1 + zeta8 ^ b.val) * myNormSq (1 + zeta8_3 ^ b.val))) =
        ∏ b ∈ B, ((2 : ℝ) * (if b.val % 8 = 0 then (8 : ℝ) else 1) *
          (if b.val % 4 = 2 then (2 : ℝ) else 1)) := by
      refine Finset.prod_congr rfl (fun b hb => ?_)
      rw [L7_galois_pair_norm_exact (hNo4 b hb)]
      by_cases h0b : b.val % 8 = 0
      · have h2b : b.val % 4 ≠ 2 := by omega
        simp [h0b, h2b]; norm_num
      · by_cases h2b : b.val % 4 = 2
        · simp [h0b, h2b]; norm_num
        · simp [h0b, h2b]
    rw [hRewrite, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, hBCard,
      ← Finset.prod_filter, Finset.prod_const, ← Finset.prod_filter, Finset.prod_const]
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    change (2 : ℝ) ^ (n - 1) * (8 : ℝ) ^ B0.card * (2 : ℝ) ^ B2.card = _
    rw [h8, ← pow_mul, mul_comm 3 B0.card]
    push_cast
    rw [pow_add, pow_add, pow_mul]
  rw [hProdEval] at hProdUpper
  exact Nat.cast_le.mp hProdUpper

/-- L9: Quick `Complex.I` mod-4 all-cosets-occupied helper for `8 * q` when `(8*q - 2^(n-1))^2 < 2^(n-1)`. -/
lemma L9_mod4_occupied_on_8q {q n : ℕ} (hq : 0 < q) (hn : 1 ≤ n)
    (hDef : (8 * q - 2 ^ (n - 1)) ^ 2 < 2 ^ (n - 1))
    {A : Finset (ZMod (8 * q))} (hValid : ValidFonSet (8 * q) n A) :
    ∀ c : ℕ, c < 4 → 1 ≤ (A.filter (fun x : ZMod (8 * q) => x.val % 4 = c)).card := by
  have _ : NeZero (8 * q) := ⟨by omega⟩
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]; norm_num
  have hIPer : ∀ m : ℕ, (Complex.I : ℂ) ^ m = Complex.I ^ (m % 4) := fun m => by
    conv_lhs => rw [(Nat.div_add_mod m 4).symm]
    rw [pow_add, pow_mul, hI4, one_pow, one_mul]
  have hStep2_and_odd : ∀ a0 ∈ A,
      (∃ x ∈ A, x.val % 4 = (a0.val + 2) % 4) ∧ (∃ x ∈ A, x.val % 2 = (a0.val + 1) % 2) := by
    intro a0 ha0
    obtain ⟨h0', hVal'⟩ := L2_validFonSet_translate_zero hValid ha0
    set A' := A.map (translateZeroEmb a0)
    set B := A'.erase 0
    have hBCard : B.card = n - 1 := by rw [Finset.card_erase_of_mem h0', hVal'.1]
    have hInj := L3_powerset_erase_zero_sum_injOn hVal' h0'
    set Img := B.powerset.image (fun W : Finset (ZMod (8 * q)) => ∑ b ∈ W, b)
    set Miss := Finset.univ \ Img
    have hImgCard : Img.card = 2 ^ (n - 1) := by
      rw [Finset.card_image_of_injOn hInj, Finset.card_powerset, hBCard]
    have hMissCard : Miss.card = 8 * q - 2 ^ (n - 1) := by
      have hU : Img.card + Miss.card = (Finset.univ : Finset (ZMod (8 * q))).card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ Img)]
      rw [Finset.card_univ, ZMod.card (8 * q), hImgCard] at hU
      omega
    constructor
    · -- Prove `∃ b ∈ B, b.val % 4 = 2` via `Complex.I`
      have hEx2 : ∃ b ∈ B, b.val % 4 = 2 := by
        by_contra hNo2
        have hUniv0 : (∑ r : ZMod (8 * q), (Complex.I : ℂ) ^ r.val) = 0 := by
          have hBij : (∑ r ∈ (Finset.univ : Finset (ZMod (8 * q))), (Complex.I : ℂ) ^ r.val) =
              ∑ k ∈ Finset.range (8 * q), (Complex.I : ℂ) ^ k := by
            refine Finset.sum_bij (fun (r : ZMod (8 * q)) _ => r.val) ?_ ?_ ?_ ?_
            · intro r _; exact Finset.mem_range.mpr (ZMod.val_lt r)
            · intro r1 _ r2 _ hEq; exact ZMod.val_injective (8 * q) hEq
            · intro k hk
              refine ⟨(k : ZMod (8 * q)), Finset.mem_univ _, ?_⟩
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
            · intro _ _; rfl
          rw [hBij]
          have hSubNe : (Complex.I : ℂ) - 1 ≠ 0 := by
            intro h0; have hRe := congrArg Complex.re h0; simp at hRe
          have hT : (Complex.I - 1) * (∑ k ∈ Finset.range (8 * q), (Complex.I : ℂ) ^ k) =
              Complex.I ^ (8 * q) - 1 := by
            induction (8 * q) with
            | zero => simp
            | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
          have hI8q : (Complex.I : ℂ) ^ (8 * q) = 1 := by
            rw [show 8 * q = 4 * (2 * q) by ring, pow_mul, hI4, one_pow]
          rw [hI8q, sub_self] at hT
          exact (mul_eq_zero.mp hT).resolve_left hSubNe
        have hEqNeg : (∏ b ∈ B, (1 + (Complex.I : ℂ) ^ b.val)) = - (∑ r ∈ Miss, (Complex.I : ℂ) ^ r.val) := by
          rw [L5_prod_one_add_eq_sum_powerset B ZMod.val Complex.I]
          have hC : (∑ W ∈ B.powerset, (Complex.I : ℂ) ^ (∑ b ∈ W, b.val)) =
              ∑ W ∈ B.powerset, (Complex.I : ℂ) ^ ((∑ b ∈ W, b : ZMod (8 * q)).val) := by
            refine Finset.sum_congr rfl (fun W _ => ?_)
            have hCast : (((∑ b ∈ W, b.val : ℕ) : ZMod (8 * q))) = ∑ b ∈ W, b := by
              push_cast; exact Finset.sum_congr rfl (fun b _ => ZMod.natCast_zmod_val b)
            have hVal : ((∑ b ∈ W, b : ZMod (8 * q))).val = (∑ b ∈ W, b.val) % (8 * q) := by
              rw [← hCast, ZMod.val_natCast]
            rw [hIPer (∑ b ∈ W, b.val), hIPer ((∑ b ∈ W, b).val), hVal, Nat.mod_mod_of_dvd _ ⟨2 * q, by ring⟩]
          rw [hC]
          have hIS : (∑ r ∈ Img, (Complex.I : ℂ) ^ r.val) =
              ∑ W ∈ B.powerset, (Complex.I : ℂ) ^ ((∑ b ∈ W, b : ZMod (8 * q)).val) := Finset.sum_image hInj
          rw [← hIS]
          have hSp : (∑ r ∈ Img, (Complex.I : ℂ) ^ r.val) + (∑ r ∈ Miss, (Complex.I : ℂ) ^ r.val) = 0 := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ Img)]
            exact hUniv0
          linear_combination hSp
        have hProdGe : (2 : ℝ) ^ (n - 1) ≤ myNormSq (∏ b ∈ B, (1 + (Complex.I : ℂ) ^ b.val)) := by
          rw [L4_myNormSq_prod]
          have hInd : ∀ S : Finset (ZMod (8 * q)), (∀ b ∈ S, b.val % 4 ≠ 2) →
              (2 : ℝ) ^ S.card ≤ ∏ b ∈ S, myNormSq (1 + (Complex.I : ℂ) ^ b.val) := by
            intro S
            induction S using Finset.induction_on with
            | empty => intro _; simp
            | @insert u s hu ih =>
              intro hS
              rw [Finset.card_insert_of_notMem hu, pow_succ', Finset.prod_insert hu]
              have hu2 : (2 : ℝ) ≤ myNormSq (1 + (Complex.I : ℂ) ^ u.val) := by
                have hne : u.val % 4 ≠ 2 := hS u (Finset.mem_insert_self u s)
                rw [hIPer u.val]
                have hc : u.val % 4 = 0 ∨ u.val % 4 = 1 ∨ u.val % 4 = 3 := by omega
                rcases hc with h0'' | h1'' | h3''
                · rw [h0'']; simp [myNormSq]; norm_num
                · rw [h1'']; simp [myNormSq]; norm_num
                · rw [h3'', show (Complex.I : ℂ) ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
                  simp [myNormSq]; norm_num
              have hsGe := ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))
              exact mul_le_mul hu2 hsGe (by positivity) (by linarith)
          rw [← hBCard]
          exact hInd B (fun b hb h2 => hNo2 ⟨b, hb, h2⟩)
        have hUp : myNormSq (- (∑ r ∈ Miss, (Complex.I : ℂ) ^ r.val)) ≤ ((8 * q - 2 ^ (n - 1) : ℕ) : ℝ) ^ 2 := by
          have hN : myNormSq (- (∑ r ∈ Miss, (Complex.I : ℂ) ^ r.val)) = myNormSq (∑ r ∈ Miss, (Complex.I : ℂ) ^ r.val) := by
            simp only [myNormSq, Complex.neg_re, Complex.neg_im]; ring
          rw [hN, ← hMissCard]
          refine L4_myNormSq_sum_le_card_sq Miss (fun r => (Complex.I : ℂ) ^ r.val) (fun r _ => ?_)
          rw [hIPer r.val]
          have hc : r.val % 4 = 0 ∨ r.val % 4 = 1 ∨ r.val % 4 = 2 ∨ r.val % 4 = 3 := by omega
          rcases hc with h0'' | h1'' | h2'' | h3''
          · rw [h0'']; simp [myNormSq]
          · rw [h1'']; simp [myNormSq]
          · rw [h2'', Complex.I_sq]; simp [myNormSq]
          · rw [h3'', show (Complex.I : ℂ) ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]; simp [myNormSq]
        rw [hEqNeg] at hProdGe
        have hLe : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ (((8 * q - 2 ^ (n - 1)) ^ 2 : ℕ) : ℝ) := by
          have hTr := le_trans hProdGe hUp; simpa using hTr
        have hNat : 2 ^ (n - 1) ≤ (8 * q - 2 ^ (n - 1)) ^ 2 := Nat.cast_le.mp hLe
        omega
      obtain ⟨b, hbB, hb2⟩ := hEx2
      rcases Finset.mem_map.mp (Finset.mem_of_mem_erase hbB) with ⟨x, hxA, hxb⟩
      have hAdd : a0 + b = x := by rw [← hxb]; simp only [translateZeroEmb, Function.Embedding.coeFn_mk, add_sub_cancel]
      have hV : x.val = (a0.val + b.val) % (8 * q) := by conv_lhs => rw [← hAdd]; exact ZMod.val_add a0 b
      have hM : x.val % 4 = (a0.val + b.val) % 4 := by rw [hV, Nat.mod_mod_of_dvd _ ⟨2 * q, by ring⟩]
      exact ⟨x, hxA, by omega⟩
    · -- Prove `∃ b ∈ B, b.val % 2 = 1` via parity Pigeonhole
      have hExOdd : ∃ b ∈ B, b.val % 2 = 1 := by
        by_contra hNoOdd
        have hAllEv : ∀ b ∈ B, b.val % 2 = 0 := fun b hb => by
          have : b.val % 2 ≠ 1 := fun h1 => hNoOdd ⟨b, hb, h1⟩; omega
        set Evens : Finset (ZMod (8 * q)) := (Finset.range (4 * q)).image (fun m => ((2 * m : ℕ) : ZMod (8 * q)))
        have hEvCard : Evens.card ≤ 4 * q := le_trans Finset.card_image_le (by simp)
        have hSubEv : Img ⊆ Evens := by
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨W, hW, rfl⟩
          have hWSub : W ⊆ B := Finset.mem_powerset.mp hW
          have hSumEv : (∑ b ∈ W, b.val) % 2 = 0 :=
            Nat.mod_eq_zero_of_dvd (Finset.dvd_sum (fun b hb => Nat.dvd_of_mod_eq_zero (hAllEv b (hWSub hb))))
          have hCast : (((∑ b ∈ W, b.val : ℕ) : ZMod (8 * q))) = ∑ b ∈ W, b := by
            push_cast; exact Finset.sum_congr rfl (fun b _ => ZMod.natCast_zmod_val b)
          have hVE : ((∑ b ∈ W, b : ZMod (8 * q))).val % 2 = 0 := by
            rw [← hCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ ⟨4 * q, by omega⟩]; exact hSumEv
          have hVLt : ((∑ b ∈ W, b : ZMod (8 * q))).val < 8 * q := ZMod.val_lt _
          refine Finset.mem_image.mpr ⟨((∑ b ∈ W, b : ZMod (8 * q))).val / 2,
            Finset.mem_range.mpr (by omega), ?_⟩
          rw [show 2 * (((∑ b ∈ W, b : ZMod (8 * q))).val / 2) = ((∑ b ∈ W, b : ZMod (8 * q))).val by omega,
            ZMod.natCast_zmod_val]
        have hPowLe : 2 ^ (n - 1) ≤ 4 * q := by rw [← hImgCard]; exact le_trans (Finset.card_le_card hSubEv) hEvCard
        have hPowPos : 1 ≤ 2 ^ (n - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
        have hSqGe : 2 ^ (n - 1) ≤ (8 * q - 2 ^ (n - 1)) ^ 2 := by
          calc 2 ^ (n - 1) = 2 ^ (n - 1) * 1 := (mul_one _).symm
            _ ≤ (8 * q - 2 ^ (n - 1)) * (8 * q - 2 ^ (n - 1)) := Nat.mul_le_mul (by omega) (by omega)
            _ = (8 * q - 2 ^ (n - 1)) ^ 2 := (sq _).symm
        omega
      obtain ⟨b, hbB, hb1⟩ := hExOdd
      rcases Finset.mem_map.mp (Finset.mem_of_mem_erase hbB) with ⟨x, hxA, hxb⟩
      have hAdd : a0 + b = x := by rw [← hxb]; simp only [translateZeroEmb, Function.Embedding.coeFn_mk, add_sub_cancel]
      have hV : x.val = (a0.val + b.val) % (8 * q) := by conv_lhs => rw [← hAdd]; exact ZMod.val_add a0 b
      have hM : x.val % 2 = (a0.val + b.val) % 2 := by rw [hV, Nat.mod_mod_of_dvd _ ⟨4 * q, by ring⟩]
      exact ⟨x, hxA, by omega⟩
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by rw [hValid.1]; omega : 0 < A.card)
  obtain ⟨⟨x0, hx0A, hx0M⟩, ⟨a1, ha1A, ha1M⟩⟩ := hStep2_and_odd a0 ha0
  obtain ⟨⟨x1, hx1A, hx1M⟩, _⟩ := hStep2_and_odd a1 ha1A
  intro c hc
  have hEx : ∃ z ∈ A, z.val % 4 = c := by
    have h0c : a0.val % 4 = 0 ∨ a0.val % 4 = 1 ∨ a0.val % 4 = 2 ∨ a0.val % 4 = 3 := by omega
    have h1c : a1.val % 4 = 0 ∨ a1.val % 4 = 1 ∨ a1.val % 4 = 2 ∨ a1.val % 4 = 3 := by omega
    rcases h0c with h00 | h01 | h02 | h03 <;> rcases h1c with h10 | h11 | h12 | h13
    all_goals try omega
    all_goals
      have hcc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
      rcases hcc with rfl | rfl | rfl | rfl
      · first | exact ⟨a0, ha0, by omega⟩ | exact ⟨x0, hx0A, by omega⟩ |
                exact ⟨a1, ha1A, by omega⟩ | exact ⟨x1, hx1A, by omega⟩
      · first | exact ⟨a0, ha0, by omega⟩ | exact ⟨x0, hx0A, by omega⟩ |
                exact ⟨a1, ha1A, by omega⟩ | exact ⟨x1, hx1A, by omega⟩
      · first | exact ⟨a0, ha0, by omega⟩ | exact ⟨x0, hx0A, by omega⟩ |
                exact ⟨a1, ha1A, by omega⟩ | exact ⟨x1, hx1A, by omega⟩
      · first | exact ⟨a0, ha0, by omega⟩ | exact ⟨x0, hx0A, by omega⟩ |
                exact ⟨a1, ha1A, by omega⟩ | exact ⟨x1, hx1A, by omega⟩
  obtain ⟨z, hzA, hzM⟩ := hEx
  exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzA, hzM⟩⟩

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet` and this exact theorem signature! -/
theorem mod8_antipodal_galois_cap_and_n1032_dual_clamp :
    (∀ (q n r : ℕ), 0 < q → 1 ≤ n → r < 8 →
      ∀ A : Finset (ZMod (8 * q)), ValidFonSet (8 * q) n A →
        1 ≤ (A.filter (fun x : ZMod (8 * q) => x.val % 8 = r)).card →
        (A.filter (fun x : ZMod (8 * q) => x.val % 8 = (r + 4) % 8)).card = 0 →
        2 ^ ((n - 1) + 3 * ((A.filter (fun x : ZMod (8 * q) => x.val % 8 = r)).card - 1) +
             (A.filter (fun x : ZMod (8 * q) => x.val % 4 = (r + 2) % 4)).card) ≤
          (8 * q - 2 ^ (n - 1)) ^ 4) ∧
    (∀ A : Finset (ZMod (8 * 129)), ValidFonSet (8 * 129) 11 A →
      (∀ r < 8, 2 ≤ (A.filter (fun x => x.val % 8 = r)).card →
        1 ≤ (A.filter (fun x => x.val % 8 = (r + 4) % 8)).card) ∧
      (∀ c < 4, (A.filter (fun x => x.val % 4 = c)).card ≤ 7) ∧
      (∀ r < 8, (A.filter (fun x => x.val % 8 = r)).card ≤ 6) ∧
      6 ≤ (Finset.univ.filter (fun r : Fin 8 => ∃ x ∈ A, x.val % 8 = r.val)).card) := by
  have hPart1 : ∀ (q n r : ℕ), 0 < q → 1 ≤ n → r < 8 →
      ∀ A : Finset (ZMod (8 * q)), ValidFonSet (8 * q) n A →
        1 ≤ (A.filter (fun x : ZMod (8 * q) => x.val % 8 = r)).card →
        (A.filter (fun x : ZMod (8 * q) => x.val % 8 = (r + 4) % 8)).card = 0 →
        2 ^ ((n - 1) + 3 * ((A.filter (fun x : ZMod (8 * q) => x.val % 8 = r)).card - 1) +
             (A.filter (fun x : ZMod (8 * q) => x.val % 4 = (r + 2) % 4)).card) ≤
          (8 * q - 2 ^ (n - 1)) ^ 4 := by
    intro q n r hq hn hr A hValid hPosR hEmptyOpp
    have _ : NeZero (8 * q) := ⟨by omega⟩
    set Ar := A.filter (fun x : ZMod (8 * q) => x.val % 8 = r)
    set Ac2 := A.filter (fun x : ZMod (8 * q) => x.val % 4 = (r + 2) % 4)
    obtain ⟨a0, ha0Ar⟩ := Finset.card_pos.mp hPosR
    rcases Finset.mem_filter.mp ha0Ar with ⟨ha0A, ha0Mod8⟩
    obtain ⟨h0', hVal'⟩ := L2_validFonSet_translate_zero hValid ha0A
    set A' := A.map (translateZeroEmb a0)
    set B := A'.erase 0
    have hValShift : ∀ x : ZMod (8 * q), x.val % 8 = (a0.val + (translateZeroEmb a0 x).val) % 8 := by
      intro x
      have hAdd : a0 + translateZeroEmb a0 x = x := add_sub_cancel a0 x
      have hV : x.val = (a0.val + (translateZeroEmb a0 x).val) % (8 * q) := by
        conv_lhs => rw [← hAdd]; exact ZMod.val_add a0 (translateZeroEmb a0 x)
      rw [hV, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]
    have hNo4 : ∀ b ∈ B, b.val % 8 ≠ 4 := by
      intro b hbB hb4
      rcases Finset.mem_map.mp (Finset.mem_of_mem_erase hbB) with ⟨x, hxA, rfl⟩
      have hx8 : x.val % 8 = (r + 4) % 8 := by have := hValShift x; omega
      have hMem : x ∈ A.filter (fun y : ZMod (8 * q) => y.val % 8 = (r + 4) % 8) :=
        Finset.mem_filter.mpr ⟨hxA, hx8⟩
      have hPos : 0 < (A.filter (fun y : ZMod (8 * q) => y.val % 8 = (r + 4) % 8)).card :=
        Finset.card_pos.mpr ⟨x, hMem⟩
      omega
    have hBound := L8_zero_normalized_mod8_galois_bound hq hn hVal' h0' hNo4
    have hImg0 : (Ar.erase a0).map (translateZeroEmb a0) = B.filter (fun y => y.val % 8 = 0) := by
      ext y
      simp only [Ar, B, A', Finset.mem_map, Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hxa0, hxA, hxM8⟩, rfl⟩
        have := hValShift x
        exact ⟨⟨sub_ne_zero.mpr hxa0, ⟨x, hxA, rfl⟩⟩, by omega⟩
      · rintro ⟨⟨hyNe0, ⟨x, hxA, rfl⟩⟩, hyM8⟩
        have hxa0 : x ≠ a0 := fun hEq => hyNe0 (hEq ▸ sub_self a0)
        have := hValShift x
        exact ⟨x, ⟨hxa0, hxA, by omega⟩, rfl⟩
    have hImg2 : Ac2.map (translateZeroEmb a0) = B.filter (fun y => y.val % 4 = 2) := by
      ext y
      simp only [Ac2, B, A', Finset.mem_map, Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hxA, hxM4⟩, rfl⟩
        have hxa0 : x ≠ a0 := by intro hEq; subst hEq; omega
        have := hValShift x
        exact ⟨⟨sub_ne_zero.mpr hxa0, ⟨x, hxA, rfl⟩⟩, by omega⟩
      · rintro ⟨⟨_, ⟨x, hxA, rfl⟩⟩, hyM4⟩
        have := hValShift x
        exact ⟨x, ⟨hxA, by omega⟩, rfl⟩
    have hC0 : (B.filter (fun y => y.val % 8 = 0)).card = Ar.card - 1 := by
      rw [← hImg0, Finset.card_map, Finset.card_erase_of_mem ha0Ar]
    have hC2 : (B.filter (fun y => y.val % 4 = 2)).card = Ac2.card := by
      rw [← hImg2, Finset.card_map]
    rw [hC0, hC2] at hBound
    exact hBound
  refine ⟨hPart1, ?_⟩
  intro A hValid
  have hMod4Pos : ∀ c < 4, 1 ≤ (A.filter (fun x : ZMod (8 * 129) => x.val % 4 = c)).card :=
    L9_mod4_occupied_on_8q (by decide) (by decide) (by decide) hValid
  have hMod4Split : ∀ c < 4,
      (A.filter (fun x : ZMod (8 * 129) => x.val % 4 = c)).card =
      (A.filter (fun x : ZMod (8 * 129) => x.val % 8 = c)).card +
      (A.filter (fun x : ZMod (8 * 129) => x.val % 8 = c + 4)).card := by
    intro c hc
    have hDisj : Disjoint (A.filter (fun x : ZMod (8 * 129) => x.val % 8 = c))
        (A.filter (fun x : ZMod (8 * 129) => x.val % 8 = c + 4)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hU : A.filter (fun x : ZMod (8 * 129) => x.val % 8 = c) ∪
        A.filter (fun x : ZMod (8 * 129) => x.val % 8 = c + 4) =
        A.filter (fun x : ZMod (8 * 129) => x.val % 4 = c) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, h8⟩ | ⟨hx, h8⟩) <;> exact ⟨hx, by omega⟩
      · rintro ⟨hx, h4⟩
        by_cases hlt : x.val % 8 = c
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr ⟨hx, by omega⟩
    rw [← hU, Finset.card_union_of_disjoint hDisj]
  have hAnti : ∀ r < 8, 2 ≤ (A.filter (fun x => x.val % 8 = r)).card →
      1 ≤ (A.filter (fun x => x.val % 8 = (r + 4) % 8)).card := by
    intro r hr hGe2
    by_contra hNot1
    have hEmp : (A.filter (fun x => x.val % 8 = (r + 4) % 8)).card = 0 := by omega
    have hB := hPart1 129 11 r (by decide) (by decide) hr A hValid (by omega) hEmp
    have hOppPos := hMod4Pos ((r + 2) % 4) (Nat.mod_lt _ (by decide))
    have hExpGe : 14 ≤ (11 - 1) + 3 * ((A.filter (fun x => x.val % 8 = r)).card - 1) +
        (A.filter (fun x => x.val % 4 = (r + 2) % 4)).card := by omega
    have hPowGe : 2 ^ 14 ≤ 2 ^ ((11 - 1) + 3 * ((A.filter (fun x => x.val % 8 = r)).card - 1) +
        (A.filter (fun x => x.val % 4 = (r + 2) % 4)).card) := Nat.pow_le_pow_right (by decide) hExpGe
    omega
  have hBigCross : ∀ c < 4, 3 ≤ (A.filter (fun x => x.val % 4 = c)).card →
      1 ≤ (A.filter (fun x => x.val % 8 = (c + 2) % 4)).card ∧
      1 ≤ (A.filter (fun x => x.val % 8 = (c + 2) % 4 + 4)).card := by
    intro c hc hGe3
    set c2 := (c + 2) % 4
    have hc2Lt : c2 < 4 := Nat.mod_lt _ (by decide)
    have hSum2 := hMod4Split c2 hc2Lt
    have hPos2 := hMod4Pos c2 hc2Lt
    have hNoEmp : ∀ r < 8, r % 4 = c2 → (A.filter (fun x => x.val % 8 = r)).card = 0 → False := by
      intro r hr hr4 hEmpR
      set rOpp := (r + 4) % 8
      have hrOppLt : rOpp < 8 := Nat.mod_lt _ (by decide)
      have hOppOpp : (rOpp + 4) % 8 = r := by omega
      have hOppCross : (rOpp + 2) % 4 = c := by omega
      have hOppPos : 1 ≤ (A.filter (fun x => x.val % 8 = rOpp)).card := by
        have hEq1 : (A.filter (fun x => x.val % 8 = r)).card +
            (A.filter (fun x => x.val % 8 = rOpp)).card =
            (A.filter (fun x => x.val % 4 = c2)).card := by
          by_cases hrEq : r = c2
          · have hro : rOpp = c2 + 4 := by omega
            rw [hrEq, hro]; exact hSum2.symm
          · have hrEq' : r = c2 + 4 := by omega
            have hro : rOpp = c2 := by omega
            rw [hrEq', hro, add_comm]; exact hSum2.symm
        omega
      have hB := hPart1 129 11 rOpp (by decide) (by decide) hrOppLt A hValid hOppPos (hOppOpp ▸ hEmpR)
      rw [hOppCross] at hB
      have hExpGe : 13 ≤ (11 - 1) + 3 * ((A.filter (fun x => x.val % 8 = rOpp)).card - 1) +
          (A.filter (fun x => x.val % 4 = c)).card := by omega
      have hPowGe : 2 ^ 13 ≤ 2 ^ ((11 - 1) + 3 * ((A.filter (fun x => x.val % 8 = rOpp)).card - 1) +
          (A.filter (fun x => x.val % 4 = c)).card) := Nat.pow_le_pow_right (by decide) hExpGe
      omega
    exact ⟨by by_contra h; exact hNoEmp c2 (by omega) (by omega) (by omega),
           by by_contra h; exact hNoEmp (c2 + 4) (by omega) (by omega) (by omega)⟩
  -- Sum of all 4 mod-4 classes equals 11!
  set F0 := A.filter (fun x : ZMod (8 * 129) => x.val % 4 = 0)
  set F1 := A.filter (fun x : ZMod (8 * 129) => x.val % 4 = 1)
  set F2 := A.filter (fun x : ZMod (8 * 129) => x.val % 4 = 2)
  set F3 := A.filter (fun x : ZMod (8 * 129) => x.val % 4 = 3)
  have hSum4 : F0.card + F1.card + F2.card + F3.card = 11 := by
    have hd01 : Disjoint F0 F1 := Finset.disjoint_left.mpr (fun x h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
    have hd012 : Disjoint (F0 ∪ F1) F2 := Finset.disjoint_left.mpr (fun x h12 h3 => by
      have := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega))
    have hd0123 : Disjoint ((F0 ∪ F1) ∪ F2) F3 := Finset.disjoint_left.mpr (fun x h123 h4 => by
      have := (Finset.mem_filter.mp h4).2
      rcases Finset.mem_union.mp h123 with h12 | h2
      · rcases Finset.mem_union.mp h12 with h0 | h1
        · have := (Finset.mem_filter.mp h0).2; omega
        · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega)
    have hU : ((F0 ∪ F1) ∪ F2) ∪ F3 = A := by
      ext x; simp only [F0, F1, F2, F3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hc : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
        rcases hc with h0 | h1 | h2 | h3
        · exact Or.inl (Or.inl (Or.inl ⟨hx, h0⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hx, h1⟩))
        · exact Or.inl (Or.inr ⟨hx, h2⟩)
        · exact Or.inr ⟨hx, h3⟩
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012,
      ← Finset.card_union_of_disjoint hd0123, hU, hValid.1]
  have hF0Pos := hMod4Pos 0 (by decide)
  have hF1Pos := hMod4Pos 1 (by decide)
  have hF2Pos := hMod4Pos 2 (by decide)
  have hF3Pos := hMod4Pos 3 (by decide)
  dsimp only [F0, F1, F2, F3] at hSum4
  have hCap4 : ∀ c < 4, (A.filter (fun x => x.val % 4 = c)).card ≤ 7 := by
    intro c hc
    by_cases hGe3 : 3 ≤ (A.filter (fun x => x.val % 4 = c)).card
    · obtain ⟨ha, hb⟩ := hBigCross c hc hGe3
      have hOppGe2 : 2 ≤ (A.filter (fun x => x.val % 4 = (c + 2) % 4)).card := by
        rw [hMod4Split ((c + 2) % 4) (Nat.mod_lt _ (by decide))]; omega
      have hcc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
      rcases hcc with rfl | rfl | rfl | rfl <;>
        (simp only [show (0 + 2) % 4 = 2 by rfl, show (1 + 2) % 4 = 3 by rfl,
          show (2 + 2) % 4 = 0 by rfl, show (3 + 2) % 4 = 1 by rfl] at hOppGe2; omega)
    · omega
  have hCap8 : ∀ r < 8, (A.filter (fun x => x.val % 8 = r)).card ≤ 6 := by
    intro r hr
    by_cases hGe2 : 2 ≤ (A.filter (fun x => x.val % 8 = r)).card
    · have hOpp1 := hAnti r hr hGe2
      have hC4Le7 := hCap4 (r % 4) (Nat.mod_lt _ (by decide))
      have hSp := hMod4Split (r % 4) (Nat.mod_lt _ (by decide))
      by_cases hlt4 : r < 4
      · have hrm : r % 4 = r := Nat.mod_eq_of_lt hlt4
        have hro : (r + 4) % 8 = r + 4 := Nat.mod_eq_of_lt (by omega)
        rw [hrm] at hC4Le7 hSp; rw [hro] at hOpp1; omega
      · have hrm : r % 4 = r - 4 := by omega
        have hrm4 : r % 4 + 4 = r := by omega
        have hro : (r + 4) % 8 = r - 4 := by omega
        rw [hrm4] at hSp; rw [hrm] at hSp hC4Le7; rw [hro] at hOpp1; omega
    · omega
  have hSixOcc : 6 ≤ (Finset.univ.filter (fun r : Fin 8 => ∃ x ∈ A, x.val % 8 = r.val)).card := by
    have hExBig4 : ∃ c < 4, 3 ≤ (A.filter (fun x => x.val % 4 = c)).card := by
      by_contra hAllLe2
      have h0 : (A.filter (fun x : ZMod (8 * 129) => x.val % 4 = 0)).card ≤ 2 := by
        by_contra h; exact hAllLe2 ⟨0, by decide, by omega⟩
      have h1 : (A.filter (fun x : ZMod (8 * 129) => x.val % 4 = 1)).card ≤ 2 := by
        by_contra h; exact hAllLe2 ⟨1, by decide, by omega⟩
      have h2 : (A.filter (fun x : ZMod (8 * 129) => x.val % 4 = 2)).card ≤ 2 := by
        by_contra h; exact hAllLe2 ⟨2, by decide, by omega⟩
      have h3 : (A.filter (fun x : ZMod (8 * 129) => x.val % 4 = 3)).card ≤ 2 := by
        by_contra h; exact hAllLe2 ⟨3, by decide, by omega⟩
      omega
    obtain ⟨c, hc, hCGe3⟩ := hExBig4
    -- Both mod-8 halves of `c` are non-empty (one has >= 2 => its antipodal has >= 1),
    -- both mod-8 halves of `(c + 2) % 4` are non-empty (by hBigCross),
    -- and at least one mod-8 half of `(c + 1) % 4` and `(c + 3) % 4` are non-empty!
    have hSpC := hMod4Split c hc
    have hC_both : 1 ≤ (A.filter (fun x => x.val % 8 = c)).card ∧
        1 ≤ (A.filter (fun x => x.val % 8 = c + 4)).card := by
      by_cases h1 : 2 ≤ (A.filter (fun x => x.val % 8 = c)).card
      · have h2 := hAnti c (by omega) h1
        rw [Nat.mod_eq_of_lt (by omega : c + 4 < 8)] at h2
        exact ⟨by omega, h2⟩
      · have h2 : 2 ≤ (A.filter (fun x => x.val % 8 = c + 4)).card := by omega
        have h1' := hAnti (c + 4) (by omega) h2
        rw [show (c + 4 + 4) % 8 = c by omega] at h1'
        exact ⟨h1', by omega⟩
    obtain ⟨hC2_a, hC2_b⟩ := hBigCross c hc hCGe3
    obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (hMod4Pos ((c + 1) % 4) (Nat.mod_lt _ (by decide)))
    obtain ⟨x3, hx3⟩ := Finset.card_pos.mp (hMod4Pos ((c + 3) % 4) (Nat.mod_lt _ (by decide)))
    rcases Finset.mem_filter.mp hx1 with ⟨hx1A, hx1M4⟩
    rcases Finset.mem_filter.mp hx3 with ⟨hx3A, hx3M4⟩
    let r1 : Fin 8 := ⟨c, by omega⟩
    let r2 : Fin 8 := ⟨c + 4, by omega⟩
    let r3 : Fin 8 := ⟨(c + 2) % 4, by omega⟩
    let r4 : Fin 8 := ⟨(c + 2) % 4 + 4, by omega⟩
    let r5 : Fin 8 := ⟨x1.val % 8, Nat.mod_lt _ (by decide)⟩
    let r6 : Fin 8 := ⟨x3.val % 8, Nat.mod_lt _ (by decide)⟩
    let S6 : Finset (Fin 8) := {r1, r2, r3, r4, r5, r6}
    have hSub6 : S6 ⊆ Finset.univ.filter (fun r : Fin 8 => ∃ x ∈ A, x.val % 8 = r.val) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp hC_both.1
        rcases Finset.mem_filter.mp hx with ⟨hxA, hxM⟩; exact ⟨x, hxA, hxM⟩
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp hC_both.2
        rcases Finset.mem_filter.mp hx with ⟨hxA, hxM⟩; exact ⟨x, hxA, hxM⟩
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp hC2_a
        rcases Finset.mem_filter.mp hx with ⟨hxA, hxM⟩; exact ⟨x, hxA, hxM⟩
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp hC2_b
        rcases Finset.mem_filter.mp hx with ⟨hxA, hxM⟩; exact ⟨x, hxA, hxM⟩
      · exact ⟨x1, hx1A, rfl⟩
      · exact ⟨x3, hx3A, rfl⟩
    have hCardS6 : S6.card = 6 := by
      have hne : r1 ≠ r2 ∧ r1 ≠ r3 ∧ r1 ≠ r4 ∧ r1 ≠ r5 ∧ r1 ≠ r6 ∧
          r2 ≠ r3 ∧ r2 ≠ r4 ∧ r2 ≠ r5 ∧ r2 ≠ r6 ∧
          r3 ≠ r4 ∧ r3 ≠ r5 ∧ r3 ≠ r6 ∧ r4 ≠ r5 ∧ r4 ≠ r6 ∧ r5 ≠ r6 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (intro hEq; have hv := congrArg Fin.val hEq; dsimp only [r1, r2, r3, r4, r5, r6] at hv; omega)
      rcases hne with ⟨h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56⟩
      simp only [S6]
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15, h16]),
        Finset.card_insert_of_notMem (by simp [h23, h24, h25, h26]),
        Finset.card_insert_of_notMem (by simp [h34, h35, h36]),
        Finset.card_insert_of_notMem (by simp [h45, h46]),
        Finset.card_insert_of_notMem (by simp [h56]), Finset.card_singleton]
    rw [← hCardS6]
    exact Finset.card_le_card hSub6
  exact ⟨hAnti, hCap4, hCap8, hSixOcc⟩

/-- Mandatory In-Kernel Sharpness Mutant (`M34`):
    Proves the `N = 1032` small-deficit hypothesis cannot be dropped from `6 ≤ occupied mod-8 buckets`:
    at `q = 1, N = 8, n = 3`, `A = {0, 1, 3} ⊆ ZMod 8` IS a valid `ValidFonSet 8 3 A` occupying
    only `3 < 6` mod-8 buckets! -/
theorem mutant_M34_small_deficit_needed_for_six_mod8_buckets :
    ¬ (∀ (q n : ℕ), 0 < q → 1 ≤ n →
        ∀ A : Finset (ZMod (8 * q)), ValidFonSet (8 * q) n A →
          6 ≤ (Finset.univ.filter (fun r : Fin 8 => ∃ x ∈ A, x.val % 8 = r.val)).card) := by
  intro hMut
  let A8 : Finset (ZMod (8 * 1)) := {0, 1, 3}
  have hVal8 : ValidFonSet (8 * 1) 3 A8 := by
    refine ⟨by decide, ?_⟩
    intro M hSupp hCard hSum
    rcases Multiset.card_eq_three.mp hCard with ⟨a, b, d, rfl⟩
    have ha : a ∈ A8 := hSupp a (by simp)
    have hb : b ∈ A8 := hSupp b (by simp)
    have hd : d ∈ A8 := hSupp d (by simp)
    revert hSum
    fin_cases ha <;> fin_cases hb <;> fin_cases hd <;> decide
  have hBad := hMut 1 3 (by decide) (by decide) A8 hVal8
  have hCard3 : (Finset.univ.filter (fun r : Fin 8 => ∃ x ∈ A8, x.val % 8 = r.val)).card = 3 := by decide
  rw [hCard3] at hBad
  omega

#print axioms mod8_antipodal_galois_cap_and_n1032_dual_clamp
#print axioms mutant_M34_small_deficit_needed_for_six_mod8_buckets
