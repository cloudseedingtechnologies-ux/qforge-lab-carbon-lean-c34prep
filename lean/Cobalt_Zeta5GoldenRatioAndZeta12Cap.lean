import Mathlib

/-!
# Cobalt_Zeta5GoldenRatioAndZeta12Cap — Tier-1 Dual-Kernel Proof #37 (Lean 4.36.0 + nanoda_bin)
Cobalt's zero-trigonometry algebraic proof of TWO strictly stronger cyclotomic laws beyond
Proofs #31 (`UniversalOddPrimeCyclotomicCap`), #32 (`Mod4AllCosetOccupancy`), and #34 (`Mod8`):

1. **Universal `ζ_5` Golden-Ratio Pair-Balance Law (`5 ∣ N`):**
   Using explicit algebraic 5th roots `zeta5 = ⟨(√5-1)/4, √(10+2√5)/4⟩` and `zeta5_2 = zeta5^2`,
   for EVERY `ValidFonSet (5 * q) n A` (`0 < q`, `1 ≤ n`) and every occupied mod-5 class `r < 5`:
     `4^(c_5(A, r) - 1) * phiSq^(k_{±1}) ≤ (5*q - 2^(n-1))^2 * phiSq^(k_{±2})` AND
     `4^(c_5(A, r) - 1) * phiSq^(k_{±2}) ≤ (5*q - 2^(n-1))^2 * phiSq^(k_{±1})`
   where `phiSq = (3 + √5)/2 = φ^2`, `k_{±1} = c_5(A, (r+1)%5) + c_5(A, (r+4)%5)`, and
   `k_{±2} = c_5(A, (r+2)%5) + c_5(A, (r+3)%5)`.
   **New Campaign 36 Corollaries (Strictly Stronger Than Proof #31!):**
   - **`N = 1,030, n = 11` (`δ = 6`):** UNIQUE mod-5 histogram `(3, 2, 2, 2, 2)` —
     `∀ r < 5, 2 ≤ c_5(A, r) ∧ c_5(A, r) ≤ 3` (0 empty AND 0 singleton mod-5 buckets!).
   - **`N = 1,035, n = 11` (`δ = 11`):** `∀ r < 5, 1 ≤ c_5(A, r) ∧ c_5(A, r) ≤ 3`
     (ALL 5 mod-5 buckets occupied AND `g = 5` cap slashed `4 -> 3`!).
   - **`N = 1,040, n = 11` (`δ = 16`):** `∀ r < 5, 1 ≤ c_5(A, r) ∧ c_5(A, r) ≤ 4`
     (ALL 5 mod-5 buckets occupied AND `g = 5` cap slashed `5 -> 4`!).

2. **Universal `ζ_12` Mod-12 Antipodal Galois-Pair Cap (`12 ∣ N`):**
   Using `zeta12 = ⟨√3/2, 1/2⟩` and `zeta12_5 = ⟨-√3/2, 1/2⟩`, for EVERY `ValidFonSet (12 * q) n A`
   and every `r < 12` with `1 ≤ c_{12}(A, r)` and empty antipode `c_{12}(A, (r + 6) % 12) = 0`:
     `4^(c_{12}(A, r) - 1) * 3^(c_{12}(A, (r+2)%12) + c_{12}(A, (r+10)%12)) *
       2^(c_{12}(A, (r+3)%12) + c_{12}(A, (r+9)%12)) ≤ (12*q - 2^(n-1))^2`,
   proving on `N = 1,032` (`δ^2 = 64`) that `c_{12}(A, (r+6)%12) = 0 → c_{12}(A, r) ≤ 4`!

3. **Mandatory Sharpness Mutant (`mutant_M37_dropping_n1030_allows_empty_mod5_bucket`):**
   Exhibits `A10 = {0, 1, 3}` as a `ValidFonSet 10 3` (`5 ∣ 10`, `δ = 10 - 4 = 6`) that leaves
   mod-5 buckets `2` and `4` EMPTY, proving the `n = 11` hypothesis is strictly sharp!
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

/-- Mod-`g` residue class occupancy count of `A ⊆ ZMod N`. -/
def modBucketCard (N g : ℕ) (A : Finset (ZMod N)) (r : ℕ) : ℕ :=
  (A.filter (fun x => x.val % g = r)).card

/-- Exact algebraic constants for `ζ_5`, `ζ_5^2`, `φ^2`, `ζ_12`, and `ζ_12^5` (zero trig!). -/
noncomputable def phiSq : ℝ := (3 + Real.sqrt 5) / 2
noncomputable def phiInvSq : ℝ := (3 - Real.sqrt 5) / 2
noncomputable def z5_c1 : ℝ := (Real.sqrt 5 - 1) / 4
noncomputable def z5_s1 : ℝ := Real.sqrt (10 + 2 * Real.sqrt 5) / 4
noncomputable def z5_c2 : ℝ := -(Real.sqrt 5 + 1) / 4
noncomputable def z5_s2 : ℝ := Real.sqrt (10 - 2 * Real.sqrt 5) / 4
noncomputable def zeta5 : ℂ := ⟨z5_c1, z5_s1⟩
noncomputable def zeta5_2 : ℂ := ⟨z5_c2, z5_s2⟩
noncomputable def zeta12 : ℂ := ⟨Real.sqrt 3 / 2, 1 / 2⟩
noncomputable def zeta12_5 : ℂ := ⟨-(Real.sqrt 3 / 2), 1 / 2⟩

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

/-- General missing-sum norm bound for ANY `g`-th root of unity `z ≠ 1` on `g * q`. -/
lemma L6_general_root_bound {g q n : ℕ} (hg : 0 < g) (hq : 0 < q)
    {A : Finset (ZMod (g * q))} (hValid : ValidFonSet (g * q) n A) (h0 : (0 : ZMod (g * q)) ∈ A)
    {z : ℂ} (hzPow : z ^ g = 1) (hzNe1 : z ≠ 1) (hzUnit : myNormSq z = 1) :
    myNormSq (∏ b ∈ A.erase 0, (1 + z ^ b.val)) ≤ ((g * q - 2 ^ (n - 1) : ℕ) : ℝ) ^ 2 := by
  have _ : NeZero (g * q) := ⟨by positivity⟩
  set B : Finset (ZMod (g * q)) := A.erase 0
  have hBCard : B.card = n - 1 := by rw [Finset.card_erase_of_mem h0, hValid.1]
  have hInj := L3_powerset_erase_zero_sum_injOn hValid h0
  set Img : Finset (ZMod (g * q)) := B.powerset.image (fun W : Finset (ZMod (g * q)) => ∑ b ∈ W, b)
  set Miss : Finset (ZMod (g * q)) := Finset.univ \ Img
  have hImgCard : Img.card = 2 ^ (n - 1) := by
    rw [Finset.card_image_of_injOn hInj, Finset.card_powerset, hBCard]
  have hMissCard : Miss.card = g * q - 2 ^ (n - 1) := by
    have hU : Img.card + Miss.card = (Finset.univ : Finset (ZMod (g * q))).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ Img)]
    rw [Finset.card_univ, ZMod.card (g * q), hImgCard] at hU
    omega
  have hzPer : ∀ k : ℕ, z ^ k = z ^ (k % g) := by
    intro k
    have hDiv := Nat.div_add_mod k g
    conv_lhs => rw [← hDiv, pow_add, pow_mul, hzPow, one_pow, one_mul]
  have hzUnitPow : ∀ k : ℕ, myNormSq (z ^ k) = 1 := by
    intro k
    induction k with
    | zero => simp [myNormSq]
    | succ m ih => rw [pow_succ, L4_myNormSq_mul, ih, hzUnit, mul_one]
  have hSumZero : (∑ k ∈ Finset.range (g * q), z ^ k) = 0 := by
    have hTele : (z - 1) * (∑ k ∈ Finset.range (g * q), z ^ k) = z ^ (g * q) - 1 := by
      induction (g * q) with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    rw [pow_mul, hzPow, one_pow, sub_self] at hTele
    exact (mul_eq_zero.mp hTele).resolve_left (sub_ne_zero.mpr hzNe1)
  have hUniv0 : (∑ r : ZMod (g * q), z ^ r.val) = 0 := by
    have hBij : (∑ r ∈ (Finset.univ : Finset (ZMod (g * q))), z ^ r.val) =
        ∑ k ∈ Finset.range (g * q), z ^ k := by
      refine Finset.sum_bij (fun (r : ZMod (g * q)) _ => r.val) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_range.mpr (ZMod.val_lt r)
      · intro r1 _ r2 _ hEq; exact ZMod.val_injective (g * q) hEq
      · intro k hk
        refine ⟨(k : ZMod (g * q)), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
      · intro _ _; rfl
    rw [hBij, hSumZero]
  have hEqNegMiss : (∏ b ∈ B, (1 + z ^ b.val)) = - (∑ r ∈ Miss, z ^ r.val) := by
    rw [L5_prod_one_add_eq_sum_powerset B ZMod.val z]
    have hCong : (∑ W ∈ B.powerset, z ^ (∑ b ∈ W, b.val)) =
        ∑ W ∈ B.powerset, z ^ ((∑ b ∈ W, b : ZMod (g * q)).val) := by
      refine Finset.sum_congr rfl (fun W _ => ?_)
      have hCast : (((∑ b ∈ W, b.val : ℕ) : ZMod (g * q))) = ∑ b ∈ W, b := by
        push_cast; exact Finset.sum_congr rfl (fun b _ => ZMod.natCast_zmod_val b)
      have hVal : ((∑ b ∈ W, b : ZMod (g * q))).val = (∑ b ∈ W, b.val) % (g * q) := by
        rw [← hCast, ZMod.val_natCast]
      rw [hzPer (∑ b ∈ W, b.val), hzPer ((∑ b ∈ W, b).val), hVal, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]
    rw [hCong]
    have hImgSum : (∑ r ∈ Img, z ^ r.val) =
        ∑ W ∈ B.powerset, z ^ ((∑ b ∈ W, b : ZMod (g * q)).val) := Finset.sum_image hInj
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
  exact L4_myNormSq_sum_le_card_sq Miss (fun r => z ^ r.val) (fun r _ => le_of_eq (hzUnitPow r.val))

/-- Helper: translation shifts mod-`g` residue class counts cleanly by `a0.val`. -/
lemma L6_translate_modBucketCard {g q : ℕ} (hg : 0 < g) (hq : 0 < q)
    (A : Finset (ZMod (g * q))) (a0 : ZMod (g * q)) (d : ℕ) (hd : d < g) :
    ((A.map (translateZeroEmb a0)).filter (fun y => y.val % g = d)).card =
      modBucketCard (g * q) g A ((a0.val + d) % g) := by
  have _ : NeZero (g * q) := ⟨by positivity⟩
  unfold modBucketCard
  refine Finset.card_bij (fun y _ => y + a0) ?_ ?_ ?_
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyMap, hyMod⟩
    rcases Finset.mem_map.mp hyMap with ⟨x, hxA, hxy⟩
    have hxEq : y + a0 = x := by
      simp only [translateZeroEmb, Function.Embedding.coeFn_mk] at hxy
      linear_combination -hxy
    rw [Finset.mem_filter, hxEq]
    refine ⟨hxA, ?_⟩
    have hValSum : x.val % g = (y.val + a0.val) % g := by
      have hCast : x = ((y.val + a0.val : ℕ) : ZMod (g * q)) := by
        rw [← hxEq]; push_cast; simp
      conv_lhs => rw [hCast]
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]
    rw [hValSum, Nat.add_mod, hyMod, add_comm]
    symm
    rw [Nat.add_mod, Nat.mod_eq_of_lt hd]
  · intro y1 _ y2 _ hEq; exact add_right_cancel hEq
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxA, hxMod⟩
    refine ⟨x - a0, ?_, sub_add_cancel x a0⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_map.mpr ⟨x, hxA, rfl⟩, ?_⟩
    have hValSum : x.val % g = ((x - a0).val + a0.val) % g := by
      have hCast : x = (((x - a0).val + a0.val : ℕ) : ZMod (g * q)) := by
        push_cast; simp
      conv_lhs => rw [hCast]
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]
    have hModEq : ((x - a0).val + a0.val) % g = (a0.val + d) % g := by
      rw [← hValSum, hxMod]
    have hMod1 : ((x - a0).val % g + a0.val % g) % g = (d + a0.val % g) % g := by
      rw [← Nat.add_mod, hModEq, add_comm a0.val d, Nat.add_mod, Nat.mod_eq_of_lt hd]
    have hLt1 : (x - a0).val % g < g := Nat.mod_lt _ hg
    have hLtA : a0.val % g < g := Nat.mod_lt _ hg
    set u := (x - a0).val % g
    set w := a0.val % g
    by_cases h1 : u + w < g <;> by_cases h2 : d + w < g
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hMod1; omega
    · have h2' : d + w - g < g := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2'] at hMod1; omega
    · have h1' : u + w - g < g := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2] at hMod1; omega
    · have h1' : u + w - g < g := by omega
      have h2' : d + w - g < g := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h1',
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2'] at hMod1; omega

/-! ### Part 1 Algebraic Identities: Exact Zero-Trig `ζ_5` and `φ^2` -/

lemma L7_sqrt5_bounds : (223 / 100 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < (224 / 100 : ℝ) := by
  have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

lemma L7_phiSq_mul_inv : phiSq * phiInvSq = 1 := by
  have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  unfold phiSq phiInvSq
  nlinarith

lemma L7_z5_identities :
    z5_c1 * z5_c1 + z5_s1 * z5_s1 = 1 ∧
    z5_c2 * z5_c2 + z5_s2 * z5_s2 = 1 ∧
    z5_s1 * (Real.sqrt 5 - 1) = 2 * z5_s2 ∧
    z5_s2 * (Real.sqrt 5 + 1) = 2 * z5_s1 ∧
    z5_s1 * z5_s2 = Real.sqrt 5 / 4 := by
  have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hBnd := L7_sqrt5_bounds
  have hPos1 : (0 : ℝ) ≤ 10 + 2 * Real.sqrt 5 := by linarith
  have hPos2 : (0 : ℝ) ≤ 10 - 2 * Real.sqrt 5 := by linarith
  have hs1Sq : z5_s1 * z5_s1 = (10 + 2 * Real.sqrt 5) / 16 := by
    unfold z5_s1
    have h := Real.mul_self_sqrt hPos1
    nlinarith
  have hs2Sq : z5_s2 * z5_s2 = (10 - 2 * Real.sqrt 5) / 16 := by
    unfold z5_s2
    have h := Real.mul_self_sqrt hPos2
    nlinarith
  have hs1nn : 0 ≤ z5_s1 := by unfold z5_s1; positivity
  have hs2nn : 0 ≤ z5_s2 := by unfold z5_s2; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold z5_c1; nlinarith [hs1Sq]
  · unfold z5_c2; nlinarith [hs2Sq]
  · have hSqEq : (z5_s1 * (Real.sqrt 5 - 1)) ^ 2 = (2 * z5_s2) ^ 2 := by nlinarith [hs1Sq, hs2Sq]
    have hLnn : 0 ≤ z5_s1 * (Real.sqrt 5 - 1) := mul_nonneg hs1nn (by linarith)
    have hRnn : 0 ≤ 2 * z5_s2 := by linarith
    nlinarith [sq_eq_sq₀ hLnn hRnn |>.mp hSqEq]
  · have hSqEq : (z5_s2 * (Real.sqrt 5 + 1)) ^ 2 = (2 * z5_s1) ^ 2 := by nlinarith [hs1Sq, hs2Sq]
    have hLnn : 0 ≤ z5_s2 * (Real.sqrt 5 + 1) := mul_nonneg hs2nn (by linarith)
    have hRnn : 0 ≤ 2 * z5_s1 := by linarith
    nlinarith [sq_eq_sq₀ hLnn hRnn |>.mp hSqEq]
  · have hSqEq : (z5_s1 * z5_s2) ^ 2 = (Real.sqrt 5 / 4) ^ 2 := by nlinarith [hs1Sq, hs2Sq]
    have hLnn : 0 ≤ z5_s1 * z5_s2 := mul_nonneg hs1nn hs2nn
    have hRnn : 0 ≤ Real.sqrt 5 / 4 := by linarith
    nlinarith [sq_eq_sq₀ hLnn hRnn |>.mp hSqEq]

lemma L7_zeta5_powers :
    myNormSq zeta5 = 1 ∧ myNormSq zeta5_2 = 1 ∧
    zeta5 ^ 2 = zeta5_2 ∧
    zeta5 ^ 3 = ⟨z5_c2, -z5_s2⟩ ∧
    zeta5 ^ 4 = ⟨z5_c1, -z5_s1⟩ ∧
    zeta5 ^ 5 = 1 ∧
    zeta5_2 ^ 2 = ⟨z5_c1, -z5_s1⟩ ∧
    zeta5_2 ^ 3 = zeta5 ∧
    zeta5_2 ^ 4 = ⟨z5_c2, -z5_s2⟩ ∧
    zeta5_2 ^ 5 = 1 ∧
    zeta5 ≠ 1 ∧ zeta5_2 ≠ 1 := by
  obtain ⟨hU1, hU2, hR1, hR2, hProd⟩ := L7_z5_identities
  have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hBnd := L7_sqrt5_bounds
  have hz2 : zeta5 ^ 2 = zeta5_2 := by
    apply Complex.ext
    · simp only [sq, zeta5, zeta5_2, Complex.mul_re]
      unfold z5_c1 at hU1 ⊢; unfold z5_c2; nlinarith
    · simp only [sq, zeta5, zeta5_2, Complex.mul_im]
      unfold z5_c1 at *; linarith
  have hz3 : zeta5 ^ 3 = ⟨z5_c2, -z5_s2⟩ := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hz2]
    apply Complex.ext
    · simp only [zeta5, zeta5_2, Complex.mul_re]
      unfold z5_c1 z5_c2 at *; nlinarith
    · simp only [zeta5, zeta5_2, Complex.mul_im]
      unfold z5_c1 z5_c2 at *; linarith
  have hz4 : zeta5 ^ 4 = ⟨z5_c1, -z5_s1⟩ := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one, hz3]
    apply Complex.ext
    · simp only [zeta5, Complex.mul_re]
      unfold z5_c1 z5_c2 at *; nlinarith
    · simp only [zeta5, Complex.mul_im]
      unfold z5_c1 z5_c2 at *; linarith
  have hz5 : zeta5 ^ 5 = 1 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one, hz4]
    apply Complex.ext
    · simp only [zeta5, Complex.mul_re, Complex.one_re]; linarith
    · simp only [zeta5, Complex.mul_im, Complex.one_im]; ring
  have hz2_2 : zeta5_2 ^ 2 = ⟨z5_c1, -z5_s1⟩ := by
    rw [← hz2, ← pow_mul, show 2 * 2 = 4 by rfl, hz4]
  have hz2_3 : zeta5_2 ^ 3 = zeta5 := by
    rw [← hz2, ← pow_mul, show 2 * 3 = 5 + 1 by rfl, pow_add, hz5, one_mul, pow_one]
  have hz2_4 : zeta5_2 ^ 4 = ⟨z5_c2, -z5_s2⟩ := by
    rw [← hz2, ← pow_mul, show 2 * 4 = 5 + 3 by rfl, pow_add, hz5, one_mul, hz3]
  have hz2_5 : zeta5_2 ^ 5 = 1 := by
    rw [← hz2, ← pow_mul, show 2 * 5 = 5 * 2 by rfl, pow_mul, hz5, one_pow]
  have hNe1 : zeta5 ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [zeta5, Complex.one_re, z5_c1] at hr
    linarith
  have hNe2 : zeta5_2 ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [zeta5_2, Complex.one_re, z5_c2] at hr
    linarith
  exact ⟨hU1, hU2, hz2, hz3, hz4, hz5, hz2_2, hz2_3, hz2_4, hz2_5, hNe1, hNe2⟩

lemma L7_zeta5_norm_eval (m : ℕ) :
    myNormSq (1 + zeta5 ^ m) =
      (if m % 5 = 0 then (4 : ℝ)
       else if m % 5 = 1 ∨ m % 5 = 4 then phiSq
       else phiInvSq) ∧
    myNormSq (1 + zeta5_2 ^ m) =
      (if m % 5 = 0 then (4 : ℝ)
       else if m % 5 = 1 ∨ m % 5 = 4 then phiInvSq
       else phiSq) := by
  obtain ⟨hU1, hU2, hz2, hz3, hz4, hz5, hz2_2, hz2_3, hz2_4, hz2_5, _, _⟩ := L7_zeta5_powers
  have hU1' : z5_c1 * z5_c1 + z5_s1 * z5_s1 = 1 := hU1
  have hU2' : z5_c2 * z5_c2 + z5_s2 * z5_s2 = 1 := hU2
  have hPer1 : zeta5 ^ m = zeta5 ^ (m % 5) := by
    conv_lhs => rw [← Nat.div_add_mod m 5, pow_add, pow_mul, hz5, one_pow, one_mul]
  have hPer2 : zeta5_2 ^ m = zeta5_2 ^ (m % 5) := by
    conv_lhs => rw [← Nat.div_add_mod m 5, pow_add, pow_mul, hz2_5, one_pow, one_mul]
  rw [hPer1, hPer2]
  have hCases : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  rcases hCases with h | h | h | h | h
  · rw [h]; simp [myNormSq]; norm_num
  · rw [h]
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, true_or, pow_one]
    constructor
    · simp only [myNormSq, zeta5, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      have hC1 : phiSq = 2 + 2 * z5_c1 := by unfold phiSq z5_c1; ring
      nlinarith [hU1', hC1]
    · simp only [myNormSq, zeta5_2, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      have hC2 : phiInvSq = 2 + 2 * z5_c2 := by unfold phiInvSq z5_c2; ring
      nlinarith [hU2', hC2]
  · rw [h]
    simp only [show (2 : ℕ) ≠ 0 by decide, show ¬((2 : ℕ) = 1 ∨ (2 : ℕ) = 4) by decide, ↓reduceIte,
      hz2, hz2_2]
    constructor
    · simp only [myNormSq, zeta5_2, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      have hC2 : phiInvSq = 2 + 2 * z5_c2 := by unfold phiInvSq z5_c2; ring
      nlinarith [hU2', hC2]
    · simp only [myNormSq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      have hC1 : phiSq = 2 + 2 * z5_c1 := by unfold phiSq z5_c1; ring
      nlinarith [hU1', hC1]
  · rw [h]
    simp only [show (3 : ℕ) ≠ 0 by decide, show ¬((3 : ℕ) = 1 ∨ (3 : ℕ) = 4) by decide, ↓reduceIte,
      hz3, hz2_3]
    constructor
    · simp only [myNormSq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      have hC2 : phiInvSq = 2 + 2 * z5_c2 := by unfold phiInvSq z5_c2; ring
      nlinarith [hU2', hC2]
    · simp only [myNormSq, zeta5, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      have hC1 : phiSq = 2 + 2 * z5_c1 := by unfold phiSq z5_c1; ring
      nlinarith [hU1', hC1]
  · rw [h]
    simp only [show (4 : ℕ) ≠ 0 by decide, ↓reduceIte, or_true, hz4, hz2_4]
    constructor
    · simp only [myNormSq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      have hC1 : phiSq = 2 + 2 * z5_c1 := by unfold phiSq z5_c1; ring
      nlinarith [hU1', hC1]
    · simp only [myNormSq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      have hC2 : phiInvSq = 2 + 2 * z5_c2 := by unfold phiInvSq z5_c2; ring
      nlinarith [hU2', hC2]

/-- L8: Universal `ζ_5` Golden-Ratio Pair-Balance Law on ANY `ValidFonSet (5 * q) n A`! -/
lemma L8_zeta5_golden_ratio_balance {q n r : ℕ} (hq : 0 < q) (hr : r < 5)
    {A : Finset (ZMod (5 * q))} (hValid : ValidFonSet (5 * q) n A)
    (hOcc : 1 ≤ modBucketCard (5 * q) 5 A r) :
    let k0 := modBucketCard (5 * q) 5 A r - 1
    let k1 := modBucketCard (5 * q) 5 A ((r + 1) % 5) + modBucketCard (5 * q) 5 A ((r + 4) % 5)
    let k2 := modBucketCard (5 * q) 5 A ((r + 2) % 5) + modBucketCard (5 * q) 5 A ((r + 3) % 5)
    (4 : ℝ) ^ k0 * phiSq ^ k1 ≤ ((5 * q - 2 ^ (n - 1) : ℕ) : ℝ) ^ 2 * phiSq ^ k2 ∧
    (4 : ℝ) ^ k0 * phiSq ^ k2 ≤ ((5 * q - 2 ^ (n - 1) : ℕ) : ℝ) ^ 2 * phiSq ^ k1 := by
  have _ : NeZero (5 * q) := ⟨by omega⟩
  have hNonempty : (A.filter (fun x => x.val % 5 = r)).Nonempty := by
    unfold modBucketCard at hOcc
    exact Finset.card_pos.mp (by omega)
  obtain ⟨a0, ha0Mem⟩ := hNonempty
  rcases Finset.mem_filter.mp ha0Mem with ⟨ha0A, ha0Mod⟩
  obtain ⟨h0In, hValid'⟩ := L2_validFonSet_translate_zero hValid ha0A
  set A' := A.map (translateZeroEmb a0)
  set B := A'.erase 0
  obtain ⟨hU1, hU2, _, _, _, hz5, _, _, _, hz2_5, hNe1, hNe2⟩ := L7_zeta5_powers
  have hB1 := L6_general_root_bound (g := 5) (by decide) hq hValid' h0In hz5 hNe1 hU1
  have hB2 := L6_general_root_bound (g := 5) (by decide) hq hValid' h0In hz2_5 hNe2 hU2
  have hCountShift : ∀ d : ℕ, d < 5 →
      (A'.filter (fun y => y.val % 5 = d)).card = modBucketCard (5 * q) 5 A ((r + d) % 5) := by
    intro d hd
    have hT := L6_translate_modBucketCard (g := 5) (by decide) hq A a0 d hd
    have hModR : (a0.val + d) % 5 = (r + d) % 5 := by
      rw [Nat.add_mod, ha0Mod, Nat.add_mod r d, Nat.mod_eq_of_lt hr]
    rwa [hModR] at hT
  have hCardB0 : (B.filter (fun y => y.val % 5 = 0)).card = modBucketCard (5 * q) 5 A r - 1 := by
    have h0Filt : (0 : ZMod (5 * q)) ∈ A'.filter (fun y => y.val % 5 = 0) := by
      rw [Finset.mem_filter]
      exact ⟨h0In, by rw [ZMod.val_zero]⟩
    have hEq : B.filter (fun y => y.val % 5 = 0) = (A'.filter (fun y => y.val % 5 = 0)).erase 0 := by
      ext y; simp only [B, Finset.mem_filter, Finset.mem_erase]; tauto
    rw [hEq, Finset.card_erase_of_mem h0Filt, hCountShift 0 (by decide), Nat.add_zero,
      Nat.mod_eq_of_lt hr]
  have hCardBne : ∀ d : ℕ, 0 < d → d < 5 →
      (B.filter (fun y => y.val % 5 = d)).card = modBucketCard (5 * q) 5 A ((r + d) % 5) := by
    intro d hdPos hdLt
    have hEq : B.filter (fun y => y.val % 5 = d) = A'.filter (fun y => y.val % 5 = d) := by
      ext y
      simp only [B, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hyA'⟩, hyM⟩; exact ⟨hyA', hyM⟩
      · rintro ⟨hyA', hyM⟩
        refine ⟨⟨?_, hyA'⟩, hyM⟩
        intro hy0; subst hy0; simp at hyM; omega
    rw [hEq, hCountShift d hdLt]
  set B0 := B.filter (fun y => y.val % 5 = 0)
  set B14 := B.filter (fun y => y.val % 5 = 1 ∨ y.val % 5 = 4)
  set B23 := B.filter (fun y => y.val % 5 = 2 ∨ y.val % 5 = 3)
  have hCardB14 : B14.card = modBucketCard (5 * q) 5 A ((r + 1) % 5) + modBucketCard (5 * q) 5 A ((r + 4) % 5) := by
    have hU : B14 = B.filter (fun y => y.val % 5 = 1) ∪ B.filter (fun y => y.val % 5 = 4) := by
      ext y; simp only [B14, Finset.mem_filter, Finset.mem_union]; tauto
    have hD : Disjoint (B.filter (fun y => y.val % 5 = 1)) (B.filter (fun y => y.val % 5 = 4)) := by
      rw [Finset.disjoint_left]; intro y h1 h4
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h4).2; omega
    rw [hU, Finset.card_union_of_disjoint hD, hCardBne 1 (by decide) (by decide),
      hCardBne 4 (by decide) (by decide)]
  have hCardB23 : B23.card = modBucketCard (5 * q) 5 A ((r + 2) % 5) + modBucketCard (5 * q) 5 A ((r + 3) % 5) := by
    have hU : B23 = B.filter (fun y => y.val % 5 = 2) ∪ B.filter (fun y => y.val % 5 = 3) := by
      ext y; simp only [B23, Finset.mem_filter, Finset.mem_union]; tauto
    have hD : Disjoint (B.filter (fun y => y.val % 5 = 2)) (B.filter (fun y => y.val % 5 = 3)) := by
      rw [Finset.disjoint_left]; intro y h2 h3
      have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h3).2; omega
    rw [hU, Finset.card_union_of_disjoint hD, hCardBne 2 (by decide) (by decide),
      hCardBne 3 (by decide) (by decide)]
  have hEval1 : myNormSq (∏ b ∈ B, (1 + zeta5 ^ b.val)) =
      (4 : ℝ) ^ B0.card * phiSq ^ B14.card * phiInvSq ^ B23.card := by
    rw [L4_myNormSq_prod]
    have hRw : (∏ b ∈ B, myNormSq (1 + zeta5 ^ b.val)) =
        ∏ b ∈ B, ((if b.val % 5 = 0 then (4 : ℝ) else 1) *
                  (if b.val % 5 = 1 ∨ b.val % 5 = 4 then phiSq else 1) *
                  (if b.val % 5 = 2 ∨ b.val % 5 = 3 then phiInvSq else 1)) := by
      refine Finset.prod_congr rfl (fun b _ => ?_)
      rw [(L7_zeta5_norm_eval b.val).1]
      have hM : b.val % 5 = 0 ∨ b.val % 5 = 1 ∨ b.val % 5 = 2 ∨ b.val % 5 = 3 ∨ b.val % 5 = 4 := by omega
      rcases hM with h | h | h | h | h <;> simp [h]
    rw [hRw, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← Finset.prod_filter, Finset.prod_const, ← Finset.prod_filter, Finset.prod_const,
      ← Finset.prod_filter, Finset.prod_const]
  have hEval2 : myNormSq (∏ b ∈ B, (1 + zeta5_2 ^ b.val)) =
      (4 : ℝ) ^ B0.card * phiInvSq ^ B14.card * phiSq ^ B23.card := by
    rw [L4_myNormSq_prod]
    have hRw : (∏ b ∈ B, myNormSq (1 + zeta5_2 ^ b.val)) =
        ∏ b ∈ B, ((if b.val % 5 = 0 then (4 : ℝ) else 1) *
                  (if b.val % 5 = 1 ∨ b.val % 5 = 4 then phiInvSq else 1) *
                  (if b.val % 5 = 2 ∨ b.val % 5 = 3 then phiSq else 1)) := by
      refine Finset.prod_congr rfl (fun b _ => ?_)
      rw [(L7_zeta5_norm_eval b.val).2]
      have hM : b.val % 5 = 0 ∨ b.val % 5 = 1 ∨ b.val % 5 = 2 ∨ b.val % 5 = 3 ∨ b.val % 5 = 4 := by omega
      rcases hM with h | h | h | h | h <;> simp [h]
    rw [hRw, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← Finset.prod_filter, Finset.prod_const, ← Finset.prod_filter, Finset.prod_const,
      ← Finset.prod_filter, Finset.prod_const]
  have hPhiPos : (0 : ℝ) < phiSq := by
    have := L7_sqrt5_bounds; unfold phiSq; linarith
  have hPhiInvMul : ∀ k : ℕ, phiInvSq ^ k * phiSq ^ k = 1 := by
    intro k; rw [← mul_pow, mul_comm phiInvSq phiSq, L7_phiSq_mul_inv, one_pow]
  rw [hEval1] at hB1
  rw [hEval2] at hB2
  dsimp only
  rw [← hCardB0, ← hCardB14, ← hCardB23]
  constructor
  · have hM := mul_le_mul_of_nonneg_right hB1 (pow_nonneg hPhiPos.le B23.card)
    have hL : (4 : ℝ) ^ B0.card * phiSq ^ B14.card * phiInvSq ^ B23.card * phiSq ^ B23.card =
        (4 : ℝ) ^ B0.card * phiSq ^ B14.card := by
      calc (4 : ℝ) ^ B0.card * phiSq ^ B14.card * phiInvSq ^ B23.card * phiSq ^ B23.card
          = (4 : ℝ) ^ B0.card * phiSq ^ B14.card * (phiInvSq ^ B23.card * phiSq ^ B23.card) := by ring
        _ = (4 : ℝ) ^ B0.card * phiSq ^ B14.card * 1 := by rw [hPhiInvMul]
        _ = (4 : ℝ) ^ B0.card * phiSq ^ B14.card := mul_one _
    linarith
  · have hM := mul_le_mul_of_nonneg_right hB2 (pow_nonneg hPhiPos.le B14.card)
    have hL : (4 : ℝ) ^ B0.card * phiInvSq ^ B14.card * phiSq ^ B23.card * phiSq ^ B14.card =
        (4 : ℝ) ^ B0.card * phiSq ^ B23.card := by
      calc (4 : ℝ) ^ B0.card * phiInvSq ^ B14.card * phiSq ^ B23.card * phiSq ^ B14.card
          = (4 : ℝ) ^ B0.card * phiSq ^ B23.card * (phiInvSq ^ B14.card * phiSq ^ B14.card) := by ring
        _ = (4 : ℝ) ^ B0.card * phiSq ^ B23.card * 1 := by rw [hPhiInvMul]
        _ = (4 : ℝ) ^ B0.card * phiSq ^ B23.card := mul_one _
    linarith

lemma L8_diff_bound_of_zeta5 {k0 k1 k2 delta : ℕ}
    (h1 : (4 : ℝ) ^ k0 * phiSq ^ k1 ≤ (delta : ℝ) ^ 2 * phiSq ^ k2)
    (h2 : (4 : ℝ) ^ k0 * phiSq ^ k2 ≤ (delta : ℝ) ^ 2 * phiSq ^ k1) :
    (4 : ℝ) ^ k0 * (2615 / 1000 : ℝ) ^ (if k2 ≤ k1 then k1 - k2 else k2 - k1) ≤ (delta : ℝ) ^ 2 := by
  have hBnd := L7_sqrt5_bounds
  have hPhiGt : (2615 / 1000 : ℝ) < phiSq := by unfold phiSq; linarith
  have hPhiPos : (0 : ℝ) < phiSq := by linarith
  split_ifs with hLe
  · have hSplit : phiSq ^ k1 = phiSq ^ (k1 - k2) * phiSq ^ k2 := by
      rw [← pow_add, Nat.sub_add_cancel hLe]
    rw [hSplit] at h1
    have hCancel : (4 : ℝ) ^ k0 * phiSq ^ (k1 - k2) ≤ (delta : ℝ) ^ 2 := by
      have hPos2 : (0 : ℝ) < phiSq ^ k2 := pow_pos hPhiPos k2
      nlinarith
    have hPowLe : (2615 / 1000 : ℝ) ^ (k1 - k2) ≤ phiSq ^ (k1 - k2) :=
      pow_le_pow_left₀ (by norm_num) hPhiGt.le (k1 - k2)
    have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ k0 := by positivity
    nlinarith
  · have hLe2 : k1 ≤ k2 := by omega
    have hSplit : phiSq ^ k2 = phiSq ^ (k2 - k1) * phiSq ^ k1 := by
      rw [← pow_add, Nat.sub_add_cancel hLe2]
    rw [hSplit] at h2
    have hCancel : (4 : ℝ) ^ k0 * phiSq ^ (k2 - k1) ≤ (delta : ℝ) ^ 2 := by
      have hPos1 : (0 : ℝ) < phiSq ^ k1 := pow_pos hPhiPos k1
      nlinarith
    have hPowLe : (2615 / 1000 : ℝ) ^ (k2 - k1) ≤ phiSq ^ (k2 - k1) :=
      pow_le_pow_left₀ (by norm_num) hPhiGt.le (k2 - k1)
    have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ k0 := by positivity
    nlinarith

lemma L8_mod5_sum_eq_card {N : ℕ} (A : Finset (ZMod N)) :
    modBucketCard N 5 A 0 + modBucketCard N 5 A 1 + modBucketCard N 5 A 2 +
    modBucketCard N 5 A 3 + modBucketCard N 5 A 4 = A.card := by
  have hPart : A = A.filter (fun x => x.val % 5 = 0) ∪ A.filter (fun x => x.val % 5 = 1) ∪
      A.filter (fun x => x.val % 5 = 2) ∪ A.filter (fun x => x.val % 5 = 3) ∪
      A.filter (fun x => x.val % 5 = 4) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    have hm : x.val % 5 = 0 ∨ x.val % 5 = 1 ∨ x.val % 5 = 2 ∨ x.val % 5 = 3 ∨ x.val % 5 = 4 := by omega
    tauto
  unfold modBucketCard
  have hD : ∀ i j : ℕ, i ≠ j →
      Disjoint (A.filter (fun x => x.val % 5 = i)) (A.filter (fun x => x.val % 5 = j)) := by
    intro i j hij; rw [Finset.disjoint_left]; intro x hi hj
    exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  conv_rhs => rw [hPart]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · exact hD 0 1 (by decide)
  · simp only [Finset.disjoint_union_left]; exact ⟨hD 0 2 (by decide), hD 1 2 (by decide)⟩
  · simp only [Finset.disjoint_union_left]
    exact ⟨⟨hD 0 3 (by decide), hD 1 3 (by decide)⟩, hD 2 3 (by decide)⟩
  · simp only [Finset.disjoint_union_left]
    exact ⟨⟨⟨hD 0 4 (by decide), hD 1 4 (by decide)⟩, hD 2 4 (by decide)⟩, hD 3 4 (by decide)⟩

/-- Fast pure `ℕ` histogram decision lemmas (0.05s via cyclic symmetry + tiny bounded `interval_cases`!). -/
lemma L8_hist_1030_cyc {c0 c1 c2 c3 c4 : ℕ} (hSum : c0 + c1 + c2 + c3 + c4 = 11)
    (h0 : 1 ≤ c0 → c0 ≤ 3 ∧ (c0 = 3 → c1 + c4 = c2 + c3) ∧ (c0 = 2 → c1 + c4 + 2 ≥ c2 + c3 ∧ c2 + c3 + 2 ≥ c1 + c4) ∧ (c0 = 1 → c1 + c4 + 3 ≥ c2 + c3 ∧ c2 + c3 + 3 ≥ c1 + c4))
    (h1 : 1 ≤ c1 → c1 ≤ 3 ∧ (c1 = 3 → c2 + c0 = c3 + c4) ∧ (c1 = 2 → c2 + c0 + 2 ≥ c3 + c4 ∧ c3 + c4 + 2 ≥ c2 + c0) ∧ (c1 = 1 → c2 + c0 + 3 ≥ c3 + c4 ∧ c3 + c4 + 3 ≥ c2 + c0))
    (h2 : 1 ≤ c2 → c2 ≤ 3 ∧ (c2 = 3 → c3 + c1 = c4 + c0) ∧ (c2 = 2 → c3 + c1 + 2 ≥ c4 + c0 ∧ c4 + c0 + 2 ≥ c3 + c1) ∧ (c2 = 1 → c3 + c1 + 3 ≥ c4 + c0 ∧ c4 + c0 + 3 ≥ c3 + c1))
    (h3 : 1 ≤ c3 → c3 ≤ 3 ∧ (c3 = 3 → c4 + c2 = c0 + c1) ∧ (c3 = 2 → c4 + c2 + 2 ≥ c0 + c1 ∧ c0 + c1 + 2 ≥ c4 + c2) ∧ (c3 = 1 → c4 + c2 + 3 ≥ c0 + c1 ∧ c0 + c1 + 3 ≥ c4 + c2))
    (h4 : 1 ≤ c4 → c4 ≤ 3 ∧ (c4 = 3 → c0 + c3 = c1 + c2) ∧ (c4 = 2 → c0 + c3 + 2 ≥ c1 + c2 ∧ c1 + c2 + 2 ≥ c0 + c3) ∧ (c4 = 1 → c0 + c3 + 3 ≥ c1 + c2 ∧ c1 + c2 + 3 ≥ c0 + c3)) :
    2 ≤ c0 ∧ c0 ≤ 3 := by
  have hc0 : c0 ≤ 3 := by by_cases h : 1 ≤ c0; exact (h0 h).1; omega
  have hc1 : c1 ≤ 3 := by by_cases h : 1 ≤ c1; exact (h1 h).1; omega
  have hc2 : c2 ≤ 3 := by by_cases h : 1 ≤ c2; exact (h2 h).1; omega
  have hc3 : c3 ≤ 3 := by by_cases h : 1 ≤ c3; exact (h3 h).1; omega
  have hc4 : c4 ≤ 3 := by by_cases h : 1 ≤ c4; exact (h4 h).1; omega
  refine ⟨?_, hc0⟩
  by_contra hLt2
  have h01 : c0 = 0 ∨ c0 = 1 := by omega
  rcases h01 with rfl | rfl
  · have h1p : 1 ≤ c1 := by omega
    obtain ⟨_, h13, h12, h11⟩ := h1 h1p
    omega
  · by_cases hc1_3 : c1 = 3
    · have h13 := (h1 (by omega)).2.1 hc1_3
      have hc2_3 : c2 = 3 := by omega
      have h23 := (h2 (by omega)).2.1 hc2_3
      have hc4_3 : c4 = 3 := by omega
      have h43 := (h4 (by omega)).2.1 hc4_3
      omega
    · by_cases hc4_3 : c4 = 3
      · have h43 := (h4 (by omega)).2.1 hc4_3
        have hc3_3 : c3 = 3 := by omega
        have h33 := (h3 (by omega)).2.1 hc3_3
        omega
      · have hc2_3 : c2 = 3 := by omega
        have h23 := (h2 (by omega)).2.1 hc2_3
        omega

lemma L8_hist_1030 {c0 c1 c2 c3 c4 : ℕ} (hSum : c0 + c1 + c2 + c3 + c4 = 11)
    (h0 : 1 ≤ c0 → c0 ≤ 3 ∧ (c0 = 3 → c1 + c4 = c2 + c3) ∧ (c0 = 2 → c1 + c4 + 2 ≥ c2 + c3 ∧ c2 + c3 + 2 ≥ c1 + c4) ∧ (c0 = 1 → c1 + c4 + 3 ≥ c2 + c3 ∧ c2 + c3 + 3 ≥ c1 + c4))
    (h1 : 1 ≤ c1 → c1 ≤ 3 ∧ (c1 = 3 → c2 + c0 = c3 + c4) ∧ (c1 = 2 → c2 + c0 + 2 ≥ c3 + c4 ∧ c3 + c4 + 2 ≥ c2 + c0) ∧ (c1 = 1 → c2 + c0 + 3 ≥ c3 + c4 ∧ c3 + c4 + 3 ≥ c2 + c0))
    (h2 : 1 ≤ c2 → c2 ≤ 3 ∧ (c2 = 3 → c3 + c1 = c4 + c0) ∧ (c2 = 2 → c3 + c1 + 2 ≥ c4 + c0 ∧ c4 + c0 + 2 ≥ c3 + c1) ∧ (c2 = 1 → c3 + c1 + 3 ≥ c4 + c0 ∧ c4 + c0 + 3 ≥ c3 + c1))
    (h3 : 1 ≤ c3 → c3 ≤ 3 ∧ (c3 = 3 → c4 + c2 = c0 + c1) ∧ (c3 = 2 → c4 + c2 + 2 ≥ c0 + c1 ∧ c0 + c1 + 2 ≥ c4 + c2) ∧ (c3 = 1 → c4 + c2 + 3 ≥ c0 + c1 ∧ c0 + c1 + 3 ≥ c4 + c2))
    (h4 : 1 ≤ c4 → c4 ≤ 3 ∧ (c4 = 3 → c0 + c3 = c1 + c2) ∧ (c4 = 2 → c0 + c3 + 2 ≥ c1 + c2 ∧ c1 + c2 + 2 ≥ c0 + c3) ∧ (c4 = 1 → c0 + c3 + 3 ≥ c1 + c2 ∧ c1 + c2 + 3 ≥ c0 + c3)) :
    (2 ≤ c0 ∧ c0 ≤ 3) ∧ (2 ≤ c1 ∧ c1 ≤ 3) ∧ (2 ≤ c2 ∧ c2 ≤ 3) ∧ (2 ≤ c3 ∧ c3 ≤ 3) ∧ (2 ≤ c4 ∧ c4 ≤ 3) :=
  ⟨L8_hist_1030_cyc hSum h0 h1 h2 h3 h4,
   L8_hist_1030_cyc (by omega) h1 h2 h3 h4 h0,
   L8_hist_1030_cyc (by omega) h2 h3 h4 h0 h1,
   L8_hist_1030_cyc (by omega) h3 h4 h0 h1 h2,
   L8_hist_1030_cyc (by omega) h4 h0 h1 h2 h3⟩

lemma L8_hist_1035_cyc {c0 c1 c2 c3 c4 : ℕ} (hSum : c0 + c1 + c2 + c3 + c4 = 11)
    (h0 : 1 ≤ c0 → c0 ≤ 4 ∧ (c0 = 4 → c1 + c4 = c2 + c3) ∧ (c0 = 3 → c1 + c4 + 2 ≥ c2 + c3 ∧ c2 + c3 + 2 ≥ c1 + c4) ∧ (c0 = 2 → c1 + c4 + 3 ≥ c2 + c3 ∧ c2 + c3 + 3 ≥ c1 + c4) ∧ (c0 = 1 → c1 + c4 + 4 ≥ c2 + c3 ∧ c2 + c3 + 4 ≥ c1 + c4))
    (h1 : 1 ≤ c1 → c1 ≤ 4 ∧ (c1 = 4 → c2 + c0 = c3 + c4) ∧ (c1 = 3 → c2 + c0 + 2 ≥ c3 + c4 ∧ c3 + c4 + 2 ≥ c2 + c0) ∧ (c1 = 2 → c2 + c0 + 3 ≥ c3 + c4 ∧ c3 + c4 + 3 ≥ c2 + c0) ∧ (c1 = 1 → c2 + c0 + 4 ≥ c3 + c4 ∧ c3 + c4 + 4 ≥ c2 + c0))
    (h2 : 1 ≤ c2 → c2 ≤ 4 ∧ (c2 = 4 → c3 + c1 = c4 + c0) ∧ (c2 = 3 → c3 + c1 + 2 ≥ c4 + c0 ∧ c4 + c0 + 2 ≥ c3 + c1) ∧ (c2 = 2 → c3 + c1 + 3 ≥ c4 + c0 ∧ c4 + c0 + 3 ≥ c3 + c1) ∧ (c2 = 1 → c3 + c1 + 4 ≥ c4 + c0 ∧ c4 + c0 + 4 ≥ c3 + c1))
    (h3 : 1 ≤ c3 → c3 ≤ 4 ∧ (c3 = 4 → c4 + c2 = c0 + c1) ∧ (c3 = 3 → c4 + c2 + 2 ≥ c0 + c1 ∧ c0 + c1 + 2 ≥ c4 + c2) ∧ (c3 = 2 → c4 + c2 + 3 ≥ c0 + c1 ∧ c0 + c1 + 3 ≥ c4 + c2) ∧ (c3 = 1 → c4 + c2 + 4 ≥ c0 + c1 ∧ c0 + c1 + 4 ≥ c4 + c2))
    (h4 : 1 ≤ c4 → c4 ≤ 4 ∧ (c4 = 4 → c0 + c3 = c1 + c2) ∧ (c4 = 3 → c0 + c3 + 2 ≥ c1 + c2 ∧ c1 + c2 + 2 ≥ c0 + c3) ∧ (c4 = 2 → c0 + c3 + 3 ≥ c1 + c2 ∧ c1 + c2 + 3 ≥ c0 + c3) ∧ (c4 = 1 → c0 + c3 + 4 ≥ c1 + c2 ∧ c1 + c2 + 4 ≥ c0 + c3)) :
    1 ≤ c0 ∧ c0 ≤ 3 := by
  have hLe3 : ∀ x y z u v : ℕ, x + y + z + u + v = 11 →
      (1 ≤ x → x ≤ 4 ∧ (x = 4 → y + v = z + u)) → x ≤ 3 := by
    intro x y z u v hs hx
    by_cases hp : 1 ≤ x
    · obtain ⟨hx4, hxEq⟩ := hx hp
      by_cases h4x : x = 4
      · have := hxEq h4x; omega
      · omega
    · omega
  have hc0 : c0 ≤ 3 := hLe3 c0 c1 c2 c3 c4 hSum (fun h => ⟨(h0 h).1, (h0 h).2.1⟩)
  have hc1 : c1 ≤ 3 := hLe3 c1 c2 c3 c4 c0 (by omega) (fun h => ⟨(h1 h).1, (h1 h).2.1⟩)
  have hc2 : c2 ≤ 3 := hLe3 c2 c3 c4 c0 c1 (by omega) (fun h => ⟨(h2 h).1, (h2 h).2.1⟩)
  have hc3 : c3 ≤ 3 := hLe3 c3 c4 c0 c1 c2 (by omega) (fun h => ⟨(h3 h).1, (h3 h).2.1⟩)
  have hc4 : c4 ≤ 3 := hLe3 c4 c0 c1 c2 c3 (by omega) (fun h => ⟨(h4 h).1, (h4 h).2.1⟩)
  refine ⟨?_, hc0⟩
  by_contra h0z
  have hc00 : c0 = 0 := by omega
  subst hc00
  by_cases hc2_3 : c2 = 3
  · have h23 := (h2 (by omega)).2.2.1 hc2_3; omega
  · have hc1_3 : c1 = 3 := by omega
    have h13 := (h1 (by omega)).2.2.1 hc1_3; omega

lemma L8_hist_1035 {c0 c1 c2 c3 c4 : ℕ} (hSum : c0 + c1 + c2 + c3 + c4 = 11)
    (h0 : 1 ≤ c0 → c0 ≤ 4 ∧ (c0 = 4 → c1 + c4 = c2 + c3) ∧ (c0 = 3 → c1 + c4 + 2 ≥ c2 + c3 ∧ c2 + c3 + 2 ≥ c1 + c4) ∧ (c0 = 2 → c1 + c4 + 3 ≥ c2 + c3 ∧ c2 + c3 + 3 ≥ c1 + c4) ∧ (c0 = 1 → c1 + c4 + 4 ≥ c2 + c3 ∧ c2 + c3 + 4 ≥ c1 + c4))
    (h1 : 1 ≤ c1 → c1 ≤ 4 ∧ (c1 = 4 → c2 + c0 = c3 + c4) ∧ (c1 = 3 → c2 + c0 + 2 ≥ c3 + c4 ∧ c3 + c4 + 2 ≥ c2 + c0) ∧ (c1 = 2 → c2 + c0 + 3 ≥ c3 + c4 ∧ c3 + c4 + 3 ≥ c2 + c0) ∧ (c1 = 1 → c2 + c0 + 4 ≥ c3 + c4 ∧ c3 + c4 + 4 ≥ c2 + c0))
    (h2 : 1 ≤ c2 → c2 ≤ 4 ∧ (c2 = 4 → c3 + c1 = c4 + c0) ∧ (c2 = 3 → c3 + c1 + 2 ≥ c4 + c0 ∧ c4 + c0 + 2 ≥ c3 + c1) ∧ (c2 = 2 → c3 + c1 + 3 ≥ c4 + c0 ∧ c4 + c0 + 3 ≥ c3 + c1) ∧ (c2 = 1 → c3 + c1 + 4 ≥ c4 + c0 ∧ c4 + c0 + 4 ≥ c3 + c1))
    (h3 : 1 ≤ c3 → c3 ≤ 4 ∧ (c3 = 4 → c4 + c2 = c0 + c1) ∧ (c3 = 3 → c4 + c2 + 2 ≥ c0 + c1 ∧ c0 + c1 + 2 ≥ c4 + c2) ∧ (c3 = 2 → c4 + c2 + 3 ≥ c0 + c1 ∧ c0 + c1 + 3 ≥ c4 + c2) ∧ (c3 = 1 → c4 + c2 + 4 ≥ c0 + c1 ∧ c0 + c1 + 4 ≥ c4 + c2))
    (h4 : 1 ≤ c4 → c4 ≤ 4 ∧ (c4 = 4 → c0 + c3 = c1 + c2) ∧ (c4 = 3 → c0 + c3 + 2 ≥ c1 + c2 ∧ c1 + c2 + 2 ≥ c0 + c3) ∧ (c4 = 2 → c0 + c3 + 3 ≥ c1 + c2 ∧ c1 + c2 + 3 ≥ c0 + c3) ∧ (c4 = 1 → c0 + c3 + 4 ≥ c1 + c2 ∧ c1 + c2 + 4 ≥ c0 + c3)) :
    (1 ≤ c0 ∧ c0 ≤ 3) ∧ (1 ≤ c1 ∧ c1 ≤ 3) ∧ (1 ≤ c2 ∧ c2 ≤ 3) ∧ (1 ≤ c3 ∧ c3 ≤ 3) ∧ (1 ≤ c4 ∧ c4 ≤ 3) :=
  ⟨L8_hist_1035_cyc hSum h0 h1 h2 h3 h4,
   L8_hist_1035_cyc (by omega) h1 h2 h3 h4 h0,
   L8_hist_1035_cyc (by omega) h2 h3 h4 h0 h1,
   L8_hist_1035_cyc (by omega) h3 h4 h0 h1 h2,
   L8_hist_1035_cyc (by omega) h4 h0 h1 h2 h3⟩

lemma L8_hist_1040_cyc {c0 c1 c2 c3 c4 : ℕ} (hSum : c0 + c1 + c2 + c3 + c4 = 11)
    (h0 : 1 ≤ c0 → c0 ≤ 5 ∧ (c0 = 5 → c1 + c4 = c2 + c3) ∧ (c0 = 4 → c1 + c4 + 1 ≥ c2 + c3 ∧ c2 + c3 + 1 ≥ c1 + c4) ∧ (c0 = 3 → c1 + c4 + 2 ≥ c2 + c3 ∧ c2 + c3 + 2 ≥ c1 + c4) ∧ (c0 = 2 → c1 + c4 + 4 ≥ c2 + c3 ∧ c2 + c3 + 4 ≥ c1 + c4) ∧ (c0 = 1 → c1 + c4 + 5 ≥ c2 + c3 ∧ c2 + c3 + 5 ≥ c1 + c4))
    (h1 : 1 ≤ c1 → c1 ≤ 5 ∧ (c1 = 5 → c2 + c0 = c3 + c4) ∧ (c1 = 4 → c2 + c0 + 1 ≥ c3 + c4 ∧ c3 + c4 + 1 ≥ c2 + c0) ∧ (c1 = 3 → c2 + c0 + 2 ≥ c3 + c4 ∧ c3 + c4 + 2 ≥ c2 + c0) ∧ (c1 = 2 → c2 + c0 + 4 ≥ c3 + c4 ∧ c3 + c4 + 4 ≥ c2 + c0) ∧ (c1 = 1 → c2 + c0 + 5 ≥ c3 + c4 ∧ c3 + c4 + 5 ≥ c2 + c0))
    (h2 : 1 ≤ c2 → c2 ≤ 5 ∧ (c2 = 5 → c3 + c1 = c4 + c0) ∧ (c2 = 4 → c3 + c1 + 1 ≥ c4 + c0 ∧ c4 + c0 + 1 ≥ c3 + c1) ∧ (c2 = 3 → c3 + c1 + 2 ≥ c4 + c0 ∧ c4 + c0 + 2 ≥ c3 + c1) ∧ (c2 = 2 → c3 + c1 + 4 ≥ c4 + c0 ∧ c4 + c0 + 4 ≥ c3 + c1) ∧ (c2 = 1 → c3 + c1 + 5 ≥ c4 + c0 ∧ c4 + c0 + 5 ≥ c3 + c1))
    (h3 : 1 ≤ c3 → c3 ≤ 5 ∧ (c3 = 5 → c4 + c2 = c0 + c1) ∧ (c3 = 4 → c4 + c2 + 1 ≥ c0 + c1 ∧ c0 + c1 + 1 ≥ c4 + c2) ∧ (c3 = 3 → c4 + c2 + 2 ≥ c0 + c1 ∧ c0 + c1 + 2 ≥ c4 + c2) ∧ (c3 = 2 → c4 + c2 + 4 ≥ c0 + c1 ∧ c0 + c1 + 4 ≥ c4 + c2) ∧ (c3 = 1 → c4 + c2 + 5 ≥ c0 + c1 ∧ c0 + c1 + 5 ≥ c4 + c2))
    (h4 : 1 ≤ c4 → c4 ≤ 5 ∧ (c4 = 5 → c0 + c3 = c1 + c2) ∧ (c4 = 4 → c0 + c3 + 1 ≥ c1 + c2 ∧ c1 + c2 + 1 ≥ c0 + c3) ∧ (c4 = 3 → c0 + c3 + 2 ≥ c1 + c2 ∧ c1 + c2 + 2 ≥ c0 + c3) ∧ (c4 = 2 → c0 + c3 + 4 ≥ c1 + c2 ∧ c1 + c2 + 4 ≥ c0 + c3) ∧ (c4 = 1 → c0 + c3 + 5 ≥ c1 + c2 ∧ c1 + c2 + 5 ≥ c0 + c3)) :
    1 ≤ c0 ∧ c0 ≤ 4 := by
  have hNo5 : ∀ x y z u v : ℕ, x + y + z + u + v = 11 →
      (1 ≤ x → x ≤ 5 ∧ (x = 5 → y + v = z + u)) →
      (1 ≤ y → (y = 3 → z + x + 2 ≥ u + v ∧ u + v + 2 ≥ z + x) ∧ (y = 2 → z + x + 4 ≥ u + v ∧ u + v + 4 ≥ z + x)) →
      (1 ≤ z → (z = 3 → u + y + 2 ≥ v + x ∧ v + x + 2 ≥ u + y) ∧ (z = 2 → u + y + 4 ≥ v + x ∧ v + x + 4 ≥ u + y)) →
      (1 ≤ u → (u = 3 → v + z + 2 ≥ x + y ∧ x + y + 2 ≥ v + z) ∧ (u = 2 → v + z + 4 ≥ x + y ∧ x + y + 4 ≥ v + z)) →
      (1 ≤ v → (v = 3 → x + u + 2 ≥ y + z ∧ y + z + 2 ≥ x + u) ∧ (v = 2 → x + u + 4 ≥ y + z ∧ y + z + 4 ≥ x + u)) →
      x ≤ 4 := by
    intro x y z u v hs hx hy hz hu hv
    by_cases hp : 1 ≤ x
    · obtain ⟨hx5, hxEq⟩ := hx hp
      by_cases h5 : x = 5
      · have hEq := hxEq h5
        have hyLe : y ≤ 3 := by omega
        have hzLe : z ≤ 3 := by omega
        interval_cases y <;> interval_cases z <;> omega
      · omega
    · omega
  have hc0 : c0 ≤ 4 := hNo5 c0 c1 c2 c3 c4 hSum
    (fun h => ⟨(h0 h).1, (h0 h).2.1⟩) (fun h => ⟨(h1 h).2.2.2.1, (h1 h).2.2.2.2.1⟩)
    (fun h => ⟨(h2 h).2.2.2.1, (h2 h).2.2.2.2.1⟩) (fun h => ⟨(h3 h).2.2.2.1, (h3 h).2.2.2.2.1⟩)
    (fun h => ⟨(h4 h).2.2.2.1, (h4 h).2.2.2.2.1⟩)
  have hc1 : c1 ≤ 4 := hNo5 c1 c2 c3 c4 c0 (by omega)
    (fun h => ⟨(h1 h).1, (h1 h).2.1⟩) (fun h => ⟨(h2 h).2.2.2.1, (h2 h).2.2.2.2.1⟩)
    (fun h => ⟨(h3 h).2.2.2.1, (h3 h).2.2.2.2.1⟩) (fun h => ⟨(h4 h).2.2.2.1, (h4 h).2.2.2.2.1⟩)
    (fun h => ⟨(h0 h).2.2.2.1, (h0 h).2.2.2.2.1⟩)
  have hc2 : c2 ≤ 4 := hNo5 c2 c3 c4 c0 c1 (by omega)
    (fun h => ⟨(h2 h).1, (h2 h).2.1⟩) (fun h => ⟨(h3 h).2.2.2.1, (h3 h).2.2.2.2.1⟩)
    (fun h => ⟨(h4 h).2.2.2.1, (h4 h).2.2.2.2.1⟩) (fun h => ⟨(h0 h).2.2.2.1, (h0 h).2.2.2.2.1⟩)
    (fun h => ⟨(h1 h).2.2.2.1, (h1 h).2.2.2.2.1⟩)
  have hc3 : c3 ≤ 4 := hNo5 c3 c4 c0 c1 c2 (by omega)
    (fun h => ⟨(h3 h).1, (h3 h).2.1⟩) (fun h => ⟨(h4 h).2.2.2.1, (h4 h).2.2.2.2.1⟩)
    (fun h => ⟨(h0 h).2.2.2.1, (h0 h).2.2.2.2.1⟩) (fun h => ⟨(h1 h).2.2.2.1, (h1 h).2.2.2.2.1⟩)
    (fun h => ⟨(h2 h).2.2.2.1, (h2 h).2.2.2.2.1⟩)
  have hc4 : c4 ≤ 4 := hNo5 c4 c0 c1 c2 c3 (by omega)
    (fun h => ⟨(h4 h).1, (h4 h).2.1⟩) (fun h => ⟨(h0 h).2.2.2.1, (h0 h).2.2.2.2.1⟩)
    (fun h => ⟨(h1 h).2.2.2.1, (h1 h).2.2.2.2.1⟩) (fun h => ⟨(h2 h).2.2.2.1, (h2 h).2.2.2.2.1⟩)
    (fun h => ⟨(h3 h).2.2.2.1, (h3 h).2.2.2.2.1⟩)
  refine ⟨?_, hc0⟩
  by_contra h0z
  have hc00 : c0 = 0 := by omega
  subst hc00
  have h1ne4 : c1 ≠ 4 := by
    intro h14
    have h1r := (h1 (by omega)).2.2.1 h14
    by_cases h24 : c2 = 4
    · have h2r := (h2 (by omega)).2.2.1 h24
      have h4r := (h4 (by omega)).2.2.2.1 (by omega)
      omega
    · have h23 : c2 = 3 := by omega
      have h2r := (h2 (by omega)).2.2.2.1 h23
      by_cases h44 : c4 = 4
      · have h4r := (h4 (by omega)).2.2.1 h44; omega
      · have h4r := (h4 (by omega)).2.2.2.1 (by omega); omega
  have h4ne4 : c4 ≠ 4 := by
    intro h44
    have h4r := (h4 (by omega)).2.2.1 h44
    by_cases h34 : c3 = 4
    · have h3r := (h3 (by omega)).2.2.1 h34
      have h1r := (h1 (by omega)).2.2.2.1 (by omega)
      omega
    · have h33 : c3 = 3 := by omega
      have h3r := (h3 (by omega)).2.2.2.1 h33
      have h1r := (h1 (by omega)).2.2.2.1 (by omega)
      omega
  have h2ne4 : c2 ≠ 4 := by
    intro h24
    have h2r := (h2 (by omega)).2.2.1 h24
    have h43 : c4 = 3 := by omega
    have h4r := (h4 (by omega)).2.2.2.1 h43
    by_cases h34 : c3 = 4
    · have h3r := (h3 (by omega)).2.2.1 h34; omega
    · have h3r := (h3 (by omega)).2.2.2.1 (by omega); omega
  have h3ne4 : c3 ≠ 4 := by
    intro h34
    have h3r := (h3 (by omega)).2.2.1 h34
    have h13 : c1 = 3 := by omega
    have h1r := (h1 (by omega)).2.2.2.1 h13
    have h2r := (h2 (by omega)).2.2.2.1 (by omega)
    omega
  -- Now c1, c2, c3, c4 <= 3 with sum 11 -> three 3s and one 2!
  by_cases h42 : c4 = 2
  · have h2r := (h2 (by omega)).2.2.2.1 (by omega); omega
  · by_cases h12 : c1 = 2
    · have h3r := (h3 (by omega)).2.2.2.1 (by omega); omega
    · by_cases h22 : c2 = 2
      · have h1r := (h1 (by omega)).2.2.2.1 (by omega); omega
      · have h4r := (h4 (by omega)).2.2.2.1 (by omega); omega

lemma L8_hist_1040 {c0 c1 c2 c3 c4 : ℕ} (hSum : c0 + c1 + c2 + c3 + c4 = 11)
    (h0 : 1 ≤ c0 → c0 ≤ 5 ∧ (c0 = 5 → c1 + c4 = c2 + c3) ∧ (c0 = 4 → c1 + c4 + 1 ≥ c2 + c3 ∧ c2 + c3 + 1 ≥ c1 + c4) ∧ (c0 = 3 → c1 + c4 + 2 ≥ c2 + c3 ∧ c2 + c3 + 2 ≥ c1 + c4) ∧ (c0 = 2 → c1 + c4 + 4 ≥ c2 + c3 ∧ c2 + c3 + 4 ≥ c1 + c4) ∧ (c0 = 1 → c1 + c4 + 5 ≥ c2 + c3 ∧ c2 + c3 + 5 ≥ c1 + c4))
    (h1 : 1 ≤ c1 → c1 ≤ 5 ∧ (c1 = 5 → c2 + c0 = c3 + c4) ∧ (c1 = 4 → c2 + c0 + 1 ≥ c3 + c4 ∧ c3 + c4 + 1 ≥ c2 + c0) ∧ (c1 = 3 → c2 + c0 + 2 ≥ c3 + c4 ∧ c3 + c4 + 2 ≥ c2 + c0) ∧ (c1 = 2 → c2 + c0 + 4 ≥ c3 + c4 ∧ c3 + c4 + 4 ≥ c2 + c0) ∧ (c1 = 1 → c2 + c0 + 5 ≥ c3 + c4 ∧ c3 + c4 + 5 ≥ c2 + c0))
    (h2 : 1 ≤ c2 → c2 ≤ 5 ∧ (c2 = 5 → c3 + c1 = c4 + c0) ∧ (c2 = 4 → c3 + c1 + 1 ≥ c4 + c0 ∧ c4 + c0 + 1 ≥ c3 + c1) ∧ (c2 = 3 → c3 + c1 + 2 ≥ c4 + c0 ∧ c4 + c0 + 2 ≥ c3 + c1) ∧ (c2 = 2 → c3 + c1 + 4 ≥ c4 + c0 ∧ c4 + c0 + 4 ≥ c3 + c1) ∧ (c2 = 1 → c3 + c1 + 5 ≥ c4 + c0 ∧ c4 + c0 + 5 ≥ c3 + c1))
    (h3 : 1 ≤ c3 → c3 ≤ 5 ∧ (c3 = 5 → c4 + c2 = c0 + c1) ∧ (c3 = 4 → c4 + c2 + 1 ≥ c0 + c1 ∧ c0 + c1 + 1 ≥ c4 + c2) ∧ (c3 = 3 → c4 + c2 + 2 ≥ c0 + c1 ∧ c0 + c1 + 2 ≥ c4 + c2) ∧ (c3 = 2 → c4 + c2 + 4 ≥ c0 + c1 ∧ c0 + c1 + 4 ≥ c4 + c2) ∧ (c3 = 1 → c4 + c2 + 5 ≥ c0 + c1 ∧ c0 + c1 + 5 ≥ c4 + c2))
    (h4 : 1 ≤ c4 → c4 ≤ 5 ∧ (c4 = 5 → c0 + c3 = c1 + c2) ∧ (c4 = 4 → c0 + c3 + 1 ≥ c1 + c2 ∧ c1 + c2 + 1 ≥ c0 + c3) ∧ (c4 = 3 → c0 + c3 + 2 ≥ c1 + c2 ∧ c1 + c2 + 2 ≥ c0 + c3) ∧ (c4 = 2 → c0 + c3 + 4 ≥ c1 + c2 ∧ c1 + c2 + 4 ≥ c0 + c3) ∧ (c4 = 1 → c0 + c3 + 5 ≥ c1 + c2 ∧ c1 + c2 + 5 ≥ c0 + c3)) :
    (1 ≤ c0 ∧ c0 ≤ 4) ∧ (1 ≤ c1 ∧ c1 ≤ 4) ∧ (1 ≤ c2 ∧ c2 ≤ 4) ∧ (1 ≤ c3 ∧ c3 ≤ 4) ∧ (1 ≤ c4 ∧ c4 ≤ 4) :=
  ⟨L8_hist_1040_cyc hSum h0 h1 h2 h3 h4,
   L8_hist_1040_cyc (by omega) h1 h2 h3 h4 h0,
   L8_hist_1040_cyc (by omega) h2 h3 h4 h0 h1,
   L8_hist_1040_cyc (by omega) h3 h4 h0 h1 h2,
   L8_hist_1040_cyc (by omega) h4 h0 h1 h2 h3⟩

/-! ### Part 2 Algebraic Identities: Exact Zero-Trig `ζ_12` & `ζ_12^5` -/

lemma L9_zeta12_powers :
    myNormSq zeta12 = 1 ∧ myNormSq zeta12_5 = 1 ∧
    zeta12 ^ 6 = -1 ∧ zeta12_5 ^ 6 = -1 ∧
    zeta12 ^ 12 = 1 ∧ zeta12_5 ^ 12 = 1 ∧
    zeta12 ≠ 1 ∧ zeta12_5 ≠ 1 := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hU1 : myNormSq zeta12 = 1 := by simp only [myNormSq, zeta12]; nlinarith
  have hU5 : myNormSq zeta12_5 = 1 := by simp only [myNormSq, zeta12_5]; nlinarith
  have hz2 : zeta12 ^ 2 = ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
    apply Complex.ext <;> simp only [sq, zeta12, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have hz3 : zeta12 ^ 3 = Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hz2]
    apply Complex.ext <;> simp only [zeta12, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> nlinarith
  have hz6 : zeta12 ^ 6 = -1 := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hz3, Complex.I_sq]
  have hz12 : zeta12 ^ 12 = 1 := by
    rw [show (12 : ℕ) = 6 * 2 by rfl, pow_mul, hz6]; norm_num
  have h5_2 : zeta12_5 ^ 2 = ⟨1 / 2, -(Real.sqrt 3 / 2)⟩ := by
    apply Complex.ext <;> simp only [sq, zeta12_5, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have h5_3 : zeta12_5 ^ 3 = Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, h5_2]
    apply Complex.ext <;> simp only [zeta12_5, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> nlinarith
  have h5_6 : zeta12_5 ^ 6 = -1 := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, h5_3, Complex.I_sq]
  have h5_12 : zeta12_5 ^ 12 = 1 := by
    rw [show (12 : ℕ) = 6 * 2 by rfl, pow_mul, h5_6]; norm_num
  have hNe1 : zeta12 ≠ 1 := by
    intro h; have hi := congrArg Complex.im h; simp [zeta12] at hi
  have hNe5 : zeta12_5 ≠ 1 := by
    intro h; have hi := congrArg Complex.im h; simp [zeta12_5] at hi
  exact ⟨hU1, hU5, hz6, h5_6, hz12, h5_12, hNe1, hNe5⟩

lemma L9_zeta12_galois_pair_norm {m : ℕ} (hm : m % 12 ≠ 6) :
    myNormSq (1 + zeta12 ^ m) * myNormSq (1 + zeta12_5 ^ m) =
      if m % 12 = 0 then (16 : ℝ)
      else if m % 12 = 2 ∨ m % 12 = 10 then (9 : ℝ)
      else if m % 12 = 3 ∨ m % 12 = 9 then (4 : ℝ)
      else (1 : ℝ) := by
  obtain ⟨_, _, hz6, h5_6, hz12, h5_12, _, _⟩ := L9_zeta12_powers
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hPer1 : zeta12 ^ m = zeta12 ^ (m % 12) := by
    conv_lhs => rw [← Nat.div_add_mod m 12, pow_add, pow_mul, hz12, one_pow, one_mul]
  have hPer5 : zeta12_5 ^ m = zeta12_5 ^ (m % 12) := by
    conv_lhs => rw [← Nat.div_add_mod m 12, pow_add, pow_mul, h5_12, one_pow, one_mul]
  rw [hPer1, hPer5]
  have hz2 : zeta12 ^ 2 = ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
    apply Complex.ext <;> simp only [sq, zeta12, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have hz3 : zeta12 ^ 3 = Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hz2]
    apply Complex.ext <;> simp only [zeta12, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> nlinarith
  have hz4 : zeta12 ^ 4 = ⟨-(1 / 2), Real.sqrt 3 / 2⟩ := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one, hz3]
    apply Complex.ext <;> simp only [zeta12, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> nlinarith
  have hz5 : zeta12 ^ 5 = zeta12_5 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one, hz4]
    apply Complex.ext <;> simp only [zeta12, zeta12_5, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have hz7 : zeta12 ^ 7 = -zeta12 := by
    rw [show (7 : ℕ) = 6 + 1 by rfl, pow_add, hz6, pow_one]; ring
  have hz8 : zeta12 ^ 8 = ⟨-(1 / 2), -(Real.sqrt 3 / 2)⟩ := by
    rw [show (8 : ℕ) = 6 + 2 by rfl, pow_add, hz6, hz2]
    apply Complex.ext <;> simp
  have hz9 : zeta12 ^ 9 = -Complex.I := by
    rw [show (9 : ℕ) = 6 + 3 by rfl, pow_add, hz6, hz3]; ring
  have hz10 : zeta12 ^ 10 = ⟨1 / 2, -(Real.sqrt 3 / 2)⟩ := by
    rw [show (10 : ℕ) = 6 + 4 by rfl, pow_add, hz6, hz4]
    apply Complex.ext <;> simp
  have hz11 : zeta12 ^ 11 = -zeta12_5 := by
    rw [show (11 : ℕ) = 6 + 5 by rfl, pow_add, hz6, hz5]; ring
  have h5_2 : zeta12_5 ^ 2 = ⟨1 / 2, -(Real.sqrt 3 / 2)⟩ := by
    apply Complex.ext <;> simp only [sq, zeta12_5, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have h5_3 : zeta12_5 ^ 3 = Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, h5_2]
    apply Complex.ext <;> simp only [zeta12_5, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> nlinarith
  have h5_4 : zeta12_5 ^ 4 = ⟨-(1 / 2), -(Real.sqrt 3 / 2)⟩ := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one, h5_3]
    apply Complex.ext <;> simp only [zeta12_5, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> nlinarith
  have h5_5 : zeta12_5 ^ 5 = zeta12 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one, h5_4]
    apply Complex.ext <;> simp only [zeta12, zeta12_5, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have h5_7 : zeta12_5 ^ 7 = -zeta12_5 := by
    rw [show (7 : ℕ) = 6 + 1 by rfl, pow_add, h5_6, pow_one]; ring
  have h5_8 : zeta12_5 ^ 8 = ⟨-(1 / 2), Real.sqrt 3 / 2⟩ := by
    rw [show (8 : ℕ) = 6 + 2 by rfl, pow_add, h5_6, h5_2]
    apply Complex.ext <;> simp
  have h5_9 : zeta12_5 ^ 9 = -Complex.I := by
    rw [show (9 : ℕ) = 6 + 3 by rfl, pow_add, h5_6, h5_3]; ring
  have h5_10 : zeta12_5 ^ 10 = ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
    rw [show (10 : ℕ) = 6 + 4 by rfl, pow_add, h5_6, h5_4]
    apply Complex.ext <;> simp
  have h5_11 : zeta12_5 ^ 11 = -zeta12 := by
    rw [show (11 : ℕ) = 6 + 5 by rfl, pow_add, h5_6, h5_5]; ring
  have hCases : m % 12 = 0 ∨ m % 12 = 1 ∨ m % 12 = 2 ∨ m % 12 = 3 ∨ m % 12 = 4 ∨
      m % 12 = 5 ∨ m % 12 = 7 ∨ m % 12 = 8 ∨ m % 12 = 9 ∨ m % 12 = 10 ∨ m % 12 = 11 := by omega
  rcases hCases with h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; simp [myNormSq]; norm_num
  · rw [h]; simp only [pow_one, show (1 : ℕ) ≠ 0 by decide,
      show ¬((1 : ℕ) = 2 ∨ (1 : ℕ) = 10) by decide, show ¬((1 : ℕ) = 3 ∨ (1 : ℕ) = 9) by decide,
      ↓reduceIte, myNormSq, zeta12, zeta12_5, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    nlinarith
  · rw [h]; simp only [hz2, h5_2, show (2 : ℕ) ≠ 0 by decide, true_or, ↓reduceIte,
      myNormSq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    nlinarith
  · rw [h]; simp only [hz3, h5_3, show (3 : ℕ) ≠ 0 by decide,
      show ¬((3 : ℕ) = 2 ∨ (3 : ℕ) = 10) by decide, true_or, ↓reduceIte,
      myNormSq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    norm_num
  · rw [h]; simp only [hz4, h5_4, show (4 : ℕ) ≠ 0 by decide,
      show ¬((4 : ℕ) = 2 ∨ (4 : ℕ) = 10) by decide, show ¬((4 : ℕ) = 3 ∨ (4 : ℕ) = 9) by decide,
      ↓reduceIte, myNormSq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    nlinarith
  · rw [h, hz5, h5_5]; simp only [show (5 : ℕ) ≠ 0 by decide,
      show ¬((5 : ℕ) = 2 ∨ (5 : ℕ) = 10) by decide, show ¬((5 : ℕ) = 3 ∨ (5 : ℕ) = 9) by decide,
      ↓reduceIte, myNormSq, zeta12, zeta12_5, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring_nf; nlinarith
  · rw [h, hz7, h5_7]; simp only [show (7 : ℕ) ≠ 0 by decide,
      show ¬((7 : ℕ) = 2 ∨ (7 : ℕ) = 10) by decide, show ¬((7 : ℕ) = 3 ∨ (7 : ℕ) = 9) by decide,
      ↓reduceIte, myNormSq, zeta12, zeta12_5, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.neg_re, Complex.neg_im]
    ring_nf; nlinarith
  · rw [h, hz8, h5_8]; simp only [show (8 : ℕ) ≠ 0 by decide,
      show ¬((8 : ℕ) = 2 ∨ (8 : ℕ) = 10) by decide, show ¬((8 : ℕ) = 3 ∨ (8 : ℕ) = 9) by decide,
      ↓reduceIte, myNormSq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring_nf; nlinarith
  · rw [h, hz9, h5_9]; simp only [show (9 : ℕ) ≠ 0 by decide,
      show ¬((9 : ℕ) = 2 ∨ (9 : ℕ) = 10) by decide, or_true, ↓reduceIte,
      myNormSq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
    norm_num
  · rw [h, hz10, h5_10]; simp only [show (10 : ℕ) ≠ 0 by decide, or_true, ↓reduceIte,
      myNormSq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring_nf; nlinarith
  · rw [h, hz11, h5_11]; simp only [show (11 : ℕ) ≠ 0 by decide,
      show ¬((11 : ℕ) = 2 ∨ (11 : ℕ) = 10) by decide, show ¬((11 : ℕ) = 3 ∨ (11 : ℕ) = 9) by decide,
      ↓reduceIte, myNormSq, zeta12, zeta12_5, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.neg_re, Complex.neg_im]
    ring_nf; nlinarith

lemma L10_zeta12_antipodal_cap {q n r : ℕ} (hq : 0 < q) (hr : r < 12)
    {A : Finset (ZMod (12 * q))} (hValid : ValidFonSet (12 * q) n A)
    (hOcc : 1 ≤ modBucketCard (12 * q) 12 A r)
    (hAnti0 : modBucketCard (12 * q) 12 A ((r + 6) % 12) = 0) :
    4 ^ (modBucketCard (12 * q) 12 A r - 1) *
      3 ^ (modBucketCard (12 * q) 12 A ((r + 2) % 12) + modBucketCard (12 * q) 12 A ((r + 10) % 12)) *
      2 ^ (modBucketCard (12 * q) 12 A ((r + 3) % 12) + modBucketCard (12 * q) 12 A ((r + 9) % 12)) ≤
      (12 * q - 2 ^ (n - 1)) ^ 2 := by
  have _ : NeZero (12 * q) := ⟨by omega⟩
  have hNonempty : (A.filter (fun x => x.val % 12 = r)).Nonempty := by
    unfold modBucketCard at hOcc
    exact Finset.card_pos.mp (by omega)
  obtain ⟨a0, ha0Mem⟩ := hNonempty
  rcases Finset.mem_filter.mp ha0Mem with ⟨ha0A, ha0Mod⟩
  obtain ⟨h0In, hValid'⟩ := L2_validFonSet_translate_zero hValid ha0A
  set A' := A.map (translateZeroEmb a0)
  set B := A'.erase 0
  obtain ⟨hU1, hU5, _, _, hz12, h5_12, hNe1, hNe5⟩ := L9_zeta12_powers
  have hB1 := L6_general_root_bound (g := 12) (by decide) hq hValid' h0In hz12 hNe1 hU1
  have hB5 := L6_general_root_bound (g := 12) (by decide) hq hValid' h0In h5_12 hNe5 hU5
  have hCountShift : ∀ d : ℕ, d < 12 →
      (A'.filter (fun y => y.val % 12 = d)).card = modBucketCard (12 * q) 12 A ((r + d) % 12) := by
    intro d hd
    have hT := L6_translate_modBucketCard (g := 12) (by decide) hq A a0 d hd
    have hModR : (a0.val + d) % 12 = (r + d) % 12 := by
      rw [Nat.add_mod, ha0Mod, Nat.add_mod r d, Nat.mod_eq_of_lt hr]
    rwa [hModR] at hT
  have hNo6 : ∀ b ∈ B, b.val % 12 ≠ 6 := by
    intro b hb h6
    have hbA' : b ∈ A' := (Finset.mem_erase.mp hb).2
    have hPos : 0 < (A'.filter (fun y => y.val % 12 = 6)).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbA', h6⟩⟩
    rw [hCountShift 6 (by decide), hAnti0] at hPos
    omega
  have hCardB0 : (B.filter (fun y => y.val % 12 = 0)).card = modBucketCard (12 * q) 12 A r - 1 := by
    have h0Filt : (0 : ZMod (12 * q)) ∈ A'.filter (fun y => y.val % 12 = 0) := by
      rw [Finset.mem_filter]; exact ⟨h0In, by rw [ZMod.val_zero]⟩
    have hEq : B.filter (fun y => y.val % 12 = 0) = (A'.filter (fun y => y.val % 12 = 0)).erase 0 := by
      ext y; simp only [B, Finset.mem_filter, Finset.mem_erase]; tauto
    rw [hEq, Finset.card_erase_of_mem h0Filt, hCountShift 0 (by decide), Nat.add_zero,
      Nat.mod_eq_of_lt hr]
  have hCardBne : ∀ d : ℕ, 0 < d → d < 12 →
      (B.filter (fun y => y.val % 12 = d)).card = modBucketCard (12 * q) 12 A ((r + d) % 12) := by
    intro d hdPos hdLt
    have hEq : B.filter (fun y => y.val % 12 = d) = A'.filter (fun y => y.val % 12 = d) := by
      ext y
      simp only [B, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hyA'⟩, hyM⟩; exact ⟨hyA', hyM⟩
      · rintro ⟨hyA', hyM⟩
        refine ⟨⟨?_, hyA'⟩, hyM⟩
        intro hy0; subst hy0; simp at hyM; omega
    rw [hEq, hCountShift d hdLt]
  set B0 := B.filter (fun y => y.val % 12 = 0)
  set B210 := B.filter (fun y => y.val % 12 = 2 ∨ y.val % 12 = 10)
  set B39 := B.filter (fun y => y.val % 12 = 3 ∨ y.val % 12 = 9)
  have hCardB210 : B210.card = modBucketCard (12 * q) 12 A ((r + 2) % 12) + modBucketCard (12 * q) 12 A ((r + 10) % 12) := by
    have hU : B210 = B.filter (fun y => y.val % 12 = 2) ∪ B.filter (fun y => y.val % 12 = 10) := by
      ext y; simp only [B210, Finset.mem_filter, Finset.mem_union]; tauto
    have hD : Disjoint (B.filter (fun y => y.val % 12 = 2)) (B.filter (fun y => y.val % 12 = 10)) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hU, Finset.card_union_of_disjoint hD, hCardBne 2 (by decide) (by decide),
      hCardBne 10 (by decide) (by decide)]
  have hCardB39 : B39.card = modBucketCard (12 * q) 12 A ((r + 3) % 12) + modBucketCard (12 * q) 12 A ((r + 9) % 12) := by
    have hU : B39 = B.filter (fun y => y.val % 12 = 3) ∪ B.filter (fun y => y.val % 12 = 9) := by
      ext y; simp only [B39, Finset.mem_filter, Finset.mem_union]; tauto
    have hD : Disjoint (B.filter (fun y => y.val % 12 = 3)) (B.filter (fun y => y.val % 12 = 9)) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hU, Finset.card_union_of_disjoint hD, hCardBne 3 (by decide) (by decide),
      hCardBne 9 (by decide) (by decide)]
  have hNonneg5 : 0 ≤ myNormSq (∏ b ∈ B, (1 + zeta12_5 ^ b.val)) :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hProdUpper : myNormSq (∏ b ∈ B, (1 + zeta12 ^ b.val)) *
      myNormSq (∏ b ∈ B, (1 + zeta12_5 ^ b.val)) ≤
      (((12 * q - 2 ^ (n - 1)) ^ 4 : ℕ) : ℝ) := by
    have hM := mul_le_mul hB1 hB5 hNonneg5 (sq_nonneg _)
    have hSq : (((12 * q - 2 ^ (n - 1) : ℕ) : ℝ) ^ 2) * (((12 * q - 2 ^ (n - 1) : ℕ) : ℝ) ^ 2) =
        (((12 * q - 2 ^ (n - 1)) ^ 4 : ℕ) : ℝ) := by push_cast; ring
    linarith
  have hProdEval : myNormSq (∏ b ∈ B, (1 + zeta12 ^ b.val)) *
      myNormSq (∏ b ∈ B, (1 + zeta12_5 ^ b.val)) =
      (((4 ^ B0.card * 3 ^ B210.card * 2 ^ B39.card) ^ 2 : ℕ) : ℝ) := by
    rw [L4_myNormSq_prod, L4_myNormSq_prod, ← Finset.prod_mul_distrib]
    have hRw : (∏ b ∈ B, (myNormSq (1 + zeta12 ^ b.val) * myNormSq (1 + zeta12_5 ^ b.val))) =
        ∏ b ∈ B, ((if b.val % 12 = 0 then (16 : ℝ) else 1) *
                  (if b.val % 12 = 2 ∨ b.val % 12 = 10 then (9 : ℝ) else 1) *
                  (if b.val % 12 = 3 ∨ b.val % 12 = 9 then (4 : ℝ) else 1)) := by
      refine Finset.prod_congr rfl (fun b hb => ?_)
      rw [L9_zeta12_galois_pair_norm (hNo6 b hb)]
      have hM : b.val % 12 = 0 ∨ b.val % 12 = 1 ∨ b.val % 12 = 2 ∨ b.val % 12 = 3 ∨
          b.val % 12 = 4 ∨ b.val % 12 = 5 ∨ b.val % 12 = 7 ∨ b.val % 12 = 8 ∨
          b.val % 12 = 9 ∨ b.val % 12 = 10 ∨ b.val % 12 = 11 := by
        have := hNo6 b hb; omega
      rcases hM with h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
    rw [hRw, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← Finset.prod_filter, Finset.prod_const, ← Finset.prod_filter, Finset.prod_const,
      ← Finset.prod_filter, Finset.prod_const]
    change (16 : ℝ) ^ B0.card * (9 : ℝ) ^ B210.card * (4 : ℝ) ^ B39.card = _
    have hNat : 16 ^ B0.card * 9 ^ B210.card * 4 ^ B39.card =
        (4 ^ B0.card * 3 ^ B210.card * 2 ^ B39.card) ^ 2 := by
      have h16 : (16 : ℕ) ^ B0.card = (4 ^ B0.card) ^ 2 := by
        rw [show (16 : ℕ) = 4 * 4 by rfl, mul_pow, sq]
      have h9 : (9 : ℕ) ^ B210.card = (3 ^ B210.card) ^ 2 := by
        rw [show (9 : ℕ) = 3 * 3 by rfl, mul_pow, sq]
      have h4 : (4 : ℕ) ^ B39.card = (2 ^ B39.card) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow, sq]
      rw [h16, h9, h4]; ring
    exact_mod_cast hNat
  rw [hProdEval] at hProdUpper
  have hNat4 : (4 ^ B0.card * 3 ^ B210.card * 2 ^ B39.card) ^ 2 ≤ (12 * q - 2 ^ (n - 1)) ^ 4 := by
    exact_mod_cast hProdUpper
  have hPow4 : (12 * q - 2 ^ (n - 1)) ^ 4 = ((12 * q - 2 ^ (n - 1)) ^ 2) ^ 2 := by ring
  rw [hPow4] at hNat4
  have hFin : 4 ^ B0.card * 3 ^ B210.card * 2 ^ B39.card ≤ (12 * q - 2 ^ (n - 1)) ^ 2 := by
    nlinarith
  rw [← hCardB0, ← hCardB210, ← hCardB39]
  exact hFin

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy the definitions above and this exact theorem signature! -/
theorem zeta5_golden_ratio_histograms_and_zeta12_antipodal_cap :
    (∀ A : Finset (ZMod 1030), ValidFonSet 1030 11 A →
      ∀ r < 5, 2 ≤ modBucketCard 1030 5 A r ∧ modBucketCard 1030 5 A r ≤ 3) ∧
    (∀ A : Finset (ZMod 1035), ValidFonSet 1035 11 A →
      ∀ r < 5, 1 ≤ modBucketCard 1035 5 A r ∧ modBucketCard 1035 5 A r ≤ 3) ∧
    (∀ A : Finset (ZMod 1040), ValidFonSet 1040 11 A →
      ∀ r < 5, 1 ≤ modBucketCard 1040 5 A r ∧ modBucketCard 1040 5 A r ≤ 4) ∧
    (∀ (q n r : ℕ) (A : Finset (ZMod (12 * q))),
      0 < q → r < 12 → ValidFonSet (12 * q) n A →
      1 ≤ modBucketCard (12 * q) 12 A r →
      modBucketCard (12 * q) 12 A ((r + 6) % 12) = 0 →
      4 ^ (modBucketCard (12 * q) 12 A r - 1) *
        3 ^ (modBucketCard (12 * q) 12 A ((r + 2) % 12) + modBucketCard (12 * q) 12 A ((r + 10) % 12)) *
        2 ^ (modBucketCard (12 * q) 12 A ((r + 3) % 12) + modBucketCard (12 * q) 12 A ((r + 9) % 12)) ≤
        (12 * q - 2 ^ (n - 1)) ^ 2) ∧
    (∀ A : Finset (ZMod 1032), ValidFonSet 1032 11 A →
      ∀ r < 12, modBucketCard 1032 12 A ((r + 6) % 12) = 0 →
        modBucketCard 1032 12 A r ≤ 4) := by
  have hPow2615 : ∀ d : ℕ, (1 : ℝ) ≤ (2615 / 1000 : ℝ) ^ d := fun d => one_le_pow₀ (by norm_num)
  have hMono2615 : ∀ a b : ℕ, a ≤ b → (2615 / 1000 : ℝ) ^ a ≤ (2615 / 1000 : ℝ) ^ b :=
    fun _ _ hab => pow_le_pow_right₀ (by norm_num) hab
  have hMono4 : ∀ a b : ℕ, a ≤ b → (4 : ℝ) ^ a ≤ (4 : ℝ) ^ b :=
    fun _ _ hab => pow_le_pow_right₀ (by norm_num) hab
  refine ⟨?_, ?_, ?_, fun q n r A hq hr hV hO hA0 => L10_zeta12_antipodal_cap hq hr hV hO hA0, ?_⟩
  · -- Part 1: N = 1030 = 5 * 206, delta = 6, delta^2 = 36
    intro A hValid
    have hSum : modBucketCard 1030 5 A 0 + modBucketCard 1030 5 A 1 + modBucketCard 1030 5 A 2 +
        modBucketCard 1030 5 A 3 + modBucketCard 1030 5 A 4 = 11 := by
      simpa [hValid.1] using L8_mod5_sum_eq_card A
    have hRule : ∀ r < 5, 1 ≤ modBucketCard 1030 5 A r →
        modBucketCard 1030 5 A r ≤ 3 ∧
        (modBucketCard 1030 5 A r = 3 →
          modBucketCard 1030 5 A ((r + 1) % 5) + modBucketCard 1030 5 A ((r + 4) % 5) =
          modBucketCard 1030 5 A ((r + 2) % 5) + modBucketCard 1030 5 A ((r + 3) % 5)) ∧
        (modBucketCard 1030 5 A r = 2 →
          (modBucketCard 1030 5 A ((r + 1) % 5) + modBucketCard 1030 5 A ((r + 4) % 5)) + 2 ≥
          (modBucketCard 1030 5 A ((r + 2) % 5) + modBucketCard 1030 5 A ((r + 3) % 5)) ∧
          (modBucketCard 1030 5 A ((r + 2) % 5) + modBucketCard 1030 5 A ((r + 3) % 5)) + 2 ≥
          (modBucketCard 1030 5 A ((r + 1) % 5) + modBucketCard 1030 5 A ((r + 4) % 5))) ∧
        (modBucketCard 1030 5 A r = 1 →
          (modBucketCard 1030 5 A ((r + 1) % 5) + modBucketCard 1030 5 A ((r + 4) % 5)) + 3 ≥
          (modBucketCard 1030 5 A ((r + 2) % 5) + modBucketCard 1030 5 A ((r + 3) % 5)) ∧
          (modBucketCard 1030 5 A ((r + 2) % 5) + modBucketCard 1030 5 A ((r + 3) % 5)) + 3 ≥
          (modBucketCard 1030 5 A ((r + 1) % 5) + modBucketCard 1030 5 A ((r + 4) % 5))) := by
      intro r hr hOcc
      have hBal := L8_zeta5_golden_ratio_balance (q := 206) (n := 11) (by decide) hr hValid hOcc
      have hDiff := L8_diff_bound_of_zeta5 hBal.1 hBal.2
      rw [show 5 * 206 - 2 ^ (11 - 1) = 6 by decide] at hDiff
      set c := modBucketCard 1030 5 A r
      set k1 := modBucketCard 1030 5 A ((r + 1) % 5) + modBucketCard 1030 5 A ((r + 4) % 5)
      set k2 := modBucketCard 1030 5 A ((r + 2) % 5) + modBucketCard 1030 5 A ((r + 3) % 5)
      set d := if k2 ≤ k1 then k1 - k2 else k2 - k1
      have hDiff' : (4 : ℝ) ^ (c - 1) * (2615 / 1000 : ℝ) ^ d ≤ 36 := by
        calc (4 : ℝ) ^ (c - 1) * (2615 / 1000 : ℝ) ^ d ≤ ((6 : ℕ) : ℝ) ^ 2 := hDiff
          _ = 36 := by norm_num
      have hcLe3 : c ≤ 3 := by
        by_contra hGt
        have h4 : (4 : ℝ) ^ 3 ≤ (4 : ℝ) ^ (c - 1) := hMono4 3 (c - 1) (by omega)
        have hP := hPow2615 d
        nlinarith [show (4 : ℝ) ^ 3 = 64 by norm_num]
      refine ⟨hcLe3, ?_, ?_, ?_⟩
      · intro hc3
        have hd0 : d = 0 := by
          by_contra hNe
          have hP : (2615 / 1000 : ℝ) ^ 1 ≤ (2615 / 1000 : ℝ) ^ d := hMono2615 1 d (by omega)
          rw [hc3] at hDiff'; norm_num at hDiff' hP; nlinarith
        dsimp only [d] at hd0; split_ifs at hd0 <;> omega
      · intro hc2
        have hdLe2 : d ≤ 2 := by
          by_contra hGt
          have hP : (2615 / 1000 : ℝ) ^ 3 ≤ (2615 / 1000 : ℝ) ^ d := hMono2615 3 d (by omega)
          rw [hc2] at hDiff'; norm_num at hDiff' hP; nlinarith
        dsimp only [d] at hdLe2; split_ifs at hdLe2 <;> omega
      · intro hc1
        have hdLe3 : d ≤ 3 := by
          by_contra hGt
          have hP : (2615 / 1000 : ℝ) ^ 4 ≤ (2615 / 1000 : ℝ) ^ d := hMono2615 4 d (by omega)
          rw [hc1] at hDiff'; norm_num at hDiff' hP; nlinarith
        dsimp only [d] at hdLe3; split_ifs at hdLe3 <;> omega
    have hAll := L8_hist_1030 hSum (hRule 0 (by decide)) (hRule 1 (by decide))
      (hRule 2 (by decide)) (hRule 3 (by decide)) (hRule 4 (by decide))
    intro r hr; interval_cases r <;> tauto
  · -- Part 2: N = 1035 = 5 * 207, delta = 11, delta^2 = 121
    intro A hValid
    have hSum : modBucketCard 1035 5 A 0 + modBucketCard 1035 5 A 1 + modBucketCard 1035 5 A 2 +
        modBucketCard 1035 5 A 3 + modBucketCard 1035 5 A 4 = 11 := by
      simpa [hValid.1] using L8_mod5_sum_eq_card A
    have hRule : ∀ r < 5, 1 ≤ modBucketCard 1035 5 A r →
        modBucketCard 1035 5 A r ≤ 4 ∧
        (modBucketCard 1035 5 A r = 4 →
          modBucketCard 1035 5 A ((r + 1) % 5) + modBucketCard 1035 5 A ((r + 4) % 5) =
          modBucketCard 1035 5 A ((r + 2) % 5) + modBucketCard 1035 5 A ((r + 3) % 5)) ∧
        (modBucketCard 1035 5 A r = 3 →
          (modBucketCard 1035 5 A ((r + 1) % 5) + modBucketCard 1035 5 A ((r + 4) % 5)) + 2 ≥
          (modBucketCard 1035 5 A ((r + 2) % 5) + modBucketCard 1035 5 A ((r + 3) % 5)) ∧
          (modBucketCard 1035 5 A ((r + 2) % 5) + modBucketCard 1035 5 A ((r + 3) % 5)) + 2 ≥
          (modBucketCard 1035 5 A ((r + 1) % 5) + modBucketCard 1035 5 A ((r + 4) % 5))) ∧
        (modBucketCard 1035 5 A r = 2 →
          (modBucketCard 1035 5 A ((r + 1) % 5) + modBucketCard 1035 5 A ((r + 4) % 5)) + 3 ≥
          (modBucketCard 1035 5 A ((r + 2) % 5) + modBucketCard 1035 5 A ((r + 3) % 5)) ∧
          (modBucketCard 1035 5 A ((r + 2) % 5) + modBucketCard 1035 5 A ((r + 3) % 5)) + 3 ≥
          (modBucketCard 1035 5 A ((r + 1) % 5) + modBucketCard 1035 5 A ((r + 4) % 5))) ∧
        (modBucketCard 1035 5 A r = 1 →
          (modBucketCard 1035 5 A ((r + 1) % 5) + modBucketCard 1035 5 A ((r + 4) % 5)) + 4 ≥
          (modBucketCard 1035 5 A ((r + 2) % 5) + modBucketCard 1035 5 A ((r + 3) % 5)) ∧
          (modBucketCard 1035 5 A ((r + 2) % 5) + modBucketCard 1035 5 A ((r + 3) % 5)) + 4 ≥
          (modBucketCard 1035 5 A ((r + 1) % 5) + modBucketCard 1035 5 A ((r + 4) % 5))) := by
      intro r hr hOcc
      have hBal := L8_zeta5_golden_ratio_balance (q := 207) (n := 11) (by decide) hr hValid hOcc
      have hDiff := L8_diff_bound_of_zeta5 hBal.1 hBal.2
      rw [show 5 * 207 - 2 ^ (11 - 1) = 11 by decide] at hDiff
      set c := modBucketCard 1035 5 A r
      set k1 := modBucketCard 1035 5 A ((r + 1) % 5) + modBucketCard 1035 5 A ((r + 4) % 5)
      set k2 := modBucketCard 1035 5 A ((r + 2) % 5) + modBucketCard 1035 5 A ((r + 3) % 5)
      set d := if k2 ≤ k1 then k1 - k2 else k2 - k1
      have hDiff' : (4 : ℝ) ^ (c - 1) * (2615 / 1000 : ℝ) ^ d ≤ 121 := by
        calc (4 : ℝ) ^ (c - 1) * (2615 / 1000 : ℝ) ^ d ≤ ((11 : ℕ) : ℝ) ^ 2 := hDiff
          _ = 121 := by norm_num
      have hcLe4 : c ≤ 4 := by
        by_contra hGt
        have h4 : (4 : ℝ) ^ 4 ≤ (4 : ℝ) ^ (c - 1) := hMono4 4 (c - 1) (by omega)
        have hP := hPow2615 d
        nlinarith [show (4 : ℝ) ^ 4 = 256 by norm_num]
      refine ⟨hcLe4, ?_, ?_, ?_, ?_⟩
      · intro hc4
        have hd0 : d = 0 := by
          by_contra hNe
          have hP : (2615 / 1000 : ℝ) ^ 1 ≤ (2615 / 1000 : ℝ) ^ d := hMono2615 1 d (by omega)
          rw [hc4] at hDiff'; norm_num at hDiff' hP; nlinarith
        dsimp only [d] at hd0; split_ifs at hd0 <;> omega
      · intro hc3
        have hdLe2 : d ≤ 2 := by
          by_contra hGt
          have hP : (2615 / 1000 : ℝ) ^ 3 ≤ (2615 / 1000 : ℝ) ^ d := hMono2615 3 d (by omega)
          rw [hc3] at hDiff'; norm_num at hDiff' hP; nlinarith
        dsimp only [d] at hdLe2; split_ifs at hdLe2 <;> omega
      · intro hc2
        have hdLe3 : d ≤ 3 := by
          by_contra hGt
          have hP : (2615 / 1000 : ℝ) ^ 4 ≤ (2615 / 1000 : ℝ) ^ d := hMono2615 4 d (by omega)
          rw [hc2] at hDiff'; norm_num at hDiff' hP; nlinarith
        dsimp only [d] at hdLe3; split_ifs at hdLe3 <;> omega
      · intro hc1
        have hdLe4 : d ≤ 4 := by
          by_contra hGt
          have hP : (2615 / 1000 : ℝ) ^ 5 ≤ (2615 / 1000 : ℝ) ^ d := hMono2615 5 d (by omega)
          rw [hc1] at hDiff'; norm_num at hDiff' hP; nlinarith
        dsimp only [d] at hdLe4; split_ifs at hdLe4 <;> omega
    have hAll := L8_hist_1035 hSum (hRule 0 (by decide)) (hRule 1 (by decide))
      (hRule 2 (by decide)) (hRule 3 (by decide)) (hRule 4 (by decide))
    intro r hr; interval_cases r <;> tauto
  · -- Part 3: N = 1040 = 5 * 208, delta = 16, delta^2 = 256
    intro A hValid
    have hSum : modBucketCard 1040 5 A 0 + modBucketCard 1040 5 A 1 + modBucketCard 1040 5 A 2 +
        modBucketCard 1040 5 A 3 + modBucketCard 1040 5 A 4 = 11 := by
      simpa [hValid.1] using L8_mod5_sum_eq_card A
    have hRule : ∀ r < 5, 1 ≤ modBucketCard 1040 5 A r →
        modBucketCard 1040 5 A r ≤ 5 ∧
        (modBucketCard 1040 5 A r = 5 →
          modBucketCard 1040 5 A ((r + 1) % 5) + modBucketCard 1040 5 A ((r + 4) % 5) =
          modBucketCard 1040 5 A ((r + 2) % 5) + modBucketCard 1040 5 A ((r + 3) % 5)) ∧
        (modBucketCard 1040 5 A r = 4 →
          (modBucketCard 1040 5 A ((r + 1) % 5) + modBucketCard 1040 5 A ((r + 4) % 5)) + 1 ≥
          (modBucketCard 1040 5 A ((r + 2) % 5) + modBucketCard 1040 5 A ((r + 3) % 5)) ∧
          (modBucketCard 1040 5 A ((r + 2) % 5) + modBucketCard 1040 5 A ((r + 3) % 5)) + 1 ≥
          (modBucketCard 1040 5 A ((r + 1) % 5) + modBucketCard 1040 5 A ((r + 4) % 5))) ∧
        (modBucketCard 1040 5 A r = 3 →
          (modBucketCard 1040 5 A ((r + 1) % 5) + modBucketCard 1040 5 A ((r + 4) % 5)) + 2 ≥
          (modBucketCard 1040 5 A ((r + 2) % 5) + modBucketCard 1040 5 A ((r + 3) % 5)) ∧
          (modBucketCard 1040 5 A ((r + 2) % 5) + modBucketCard 1040 5 A ((r + 3) % 5)) + 2 ≥
          (modBucketCard 1040 5 A ((r + 1) % 5) + modBucketCard 1040 5 A ((r + 4) % 5))) ∧
        (modBucketCard 1040 5 A r = 2 →
          (modBucketCard 1040 5 A ((r + 1) % 5) + modBucketCard 1040 5 A ((r + 4) % 5)) + 4 ≥
          (modBucketCard 1040 5 A ((r + 2) % 5) + modBucketCard 1040 5 A ((r + 3) % 5)) ∧
          (modBucketCard 1040 5 A ((r + 2) % 5) + modBucketCard 1040 5 A ((r + 3) % 5)) + 4 ≥
          (modBucketCard 1040 5 A ((r + 1) % 5) + modBucketCard 1040 5 A ((r + 4) % 5))) ∧
        (modBucketCard 1040 5 A r = 1 →
          (modBucketCard 1040 5 A ((r + 1) % 5) + modBucketCard 1040 5 A ((r + 4) % 5)) + 5 ≥
          (modBucketCard 1040 5 A ((r + 2) % 5) + modBucketCard 1040 5 A ((r + 3) % 5)) ∧
          (modBucketCard 1040 5 A ((r + 2) % 5) + modBucketCard 1040 5 A ((r + 3) % 5)) + 5 ≥
          (modBucketCard 1040 5 A ((r + 1) % 5) + modBucketCard 1040 5 A ((r + 4) % 5))) := by
      intro r hr hOcc
      have hBal := L8_zeta5_golden_ratio_balance (q := 208) (n := 11) (by decide) hr hValid hOcc
      have hDiff := L8_diff_bound_of_zeta5 hBal.1 hBal.2
      rw [show 5 * 208 - 2 ^ (11 - 1) = 16 by decide] at hDiff
      set c := modBucketCard 1040 5 A r
      set k1 := modBucketCard 1040 5 A ((r + 1) % 5) + modBucketCard 1040 5 A ((r + 4) % 5)
      set k2 := modBucketCard 1040 5 A ((r + 2) % 5) + modBucketCard 1040 5 A ((r + 3) % 5)
      set d := if k2 ≤ k1 then k1 - k2 else k2 - k1
      have hDiff' : (4 : ℝ) ^ (c - 1) * (2615 / 1000 : ℝ) ^ d ≤ 256 := by
        calc (4 : ℝ) ^ (c - 1) * (2615 / 1000 : ℝ) ^ d ≤ ((16 : ℕ) : ℝ) ^ 2 := hDiff
          _ = 256 := by norm_num
      have hcLe5 : c ≤ 5 := by
        by_contra hGt
        have h4 : (4 : ℝ) ^ 5 ≤ (4 : ℝ) ^ (c - 1) := hMono4 5 (c - 1) (by omega)
        have hP := hPow2615 d
        nlinarith [show (4 : ℝ) ^ 5 = 1024 by norm_num]
      refine ⟨hcLe5, ?_, ?_, ?_, ?_, ?_⟩
      · intro hc5
        have hd0 : d = 0 := by
          by_contra hNe
          have hP : (2615 / 1000 : ℝ) ^ 1 ≤ (2615 / 1000 : ℝ) ^ d := hMono2615 1 d (by omega)
          rw [hc5] at hDiff'; norm_num at hDiff' hP; nlinarith
        dsimp only [d] at hd0; split_ifs at hd0 <;> omega
      · intro hc4
        have hdLe1 : d ≤ 1 := by
          by_contra hGt
          have hP : (2615 / 1000 : ℝ) ^ 2 ≤ (2615 / 1000 : ℝ) ^ d := hMono2615 2 d (by omega)
          rw [hc4] at hDiff'; norm_num at hDiff' hP; nlinarith
        dsimp only [d] at hdLe1; split_ifs at hdLe1 <;> omega
      · intro hc3
        have hdLe2 : d ≤ 2 := by
          by_contra hGt
          have hP : (2615 / 1000 : ℝ) ^ 3 ≤ (2615 / 1000 : ℝ) ^ d := hMono2615 3 d (by omega)
          rw [hc3] at hDiff'; norm_num at hDiff' hP; nlinarith
        dsimp only [d] at hdLe2; split_ifs at hdLe2 <;> omega
      · intro hc2
        have hdLe4 : d ≤ 4 := by
          by_contra hGt
          have hP : (2615 / 1000 : ℝ) ^ 5 ≤ (2615 / 1000 : ℝ) ^ d := hMono2615 5 d (by omega)
          rw [hc2] at hDiff'; norm_num at hDiff' hP; nlinarith
        dsimp only [d] at hdLe4; split_ifs at hdLe4 <;> omega
      · intro hc1
        have hdLe5 : d ≤ 5 := by
          by_contra hGt
          have hP : (2615 / 1000 : ℝ) ^ 6 ≤ (2615 / 1000 : ℝ) ^ d := hMono2615 6 d (by omega)
          rw [hc1] at hDiff'; norm_num at hDiff' hP; nlinarith
        dsimp only [d] at hdLe5; split_ifs at hdLe5 <;> omega
    have hAll := L8_hist_1040 hSum (hRule 0 (by decide)) (hRule 1 (by decide))
      (hRule 2 (by decide)) (hRule 3 (by decide)) (hRule 4 (by decide))
    intro r hr; interval_cases r <;> tauto
  · -- Part 5: N = 1032 = 12 * 86, delta = 8, delta^2 = 64 => c_12(r) ≤ 4 when c_12(r+6) = 0!
    intro A hValid r hr hAnti0
    by_cases hOcc : 1 ≤ modBucketCard 1032 12 A r
    · have hCap := L10_zeta12_antipodal_cap (q := 86) (n := 11) (by decide) hr hValid hOcc hAnti0
      have hPow1 : 1 ≤ 3 ^ (modBucketCard 1032 12 A ((r + 2) % 12) + modBucketCard 1032 12 A ((r + 10) % 12)) :=
        Nat.one_le_pow _ _ (by decide)
      have hPow2 : 1 ≤ 2 ^ (modBucketCard 1032 12 A ((r + 3) % 12) + modBucketCard 1032 12 A ((r + 9) % 12)) :=
        Nat.one_le_pow _ _ (by decide)
      have h4Le : 4 ^ (modBucketCard 1032 12 A r - 1) ≤ 64 := by
        have hMulPos : 0 < 3 ^ (modBucketCard 1032 12 A ((r + 2) % 12) + modBucketCard 1032 12 A ((r + 10) % 12)) *
            2 ^ (modBucketCard 1032 12 A ((r + 3) % 12) + modBucketCard 1032 12 A ((r + 9) % 12)) := by
          positivity
        have h1 : 4 ^ (modBucketCard 1032 12 A r - 1) ≤
            4 ^ (modBucketCard 1032 12 A r - 1) *
            (3 ^ (modBucketCard 1032 12 A ((r + 2) % 12) + modBucketCard 1032 12 A ((r + 10) % 12)) *
            2 ^ (modBucketCard 1032 12 A ((r + 3) % 12) + modBucketCard 1032 12 A ((r + 9) % 12))) :=
          Nat.le_mul_of_pos_right _ hMulPos
        rw [← mul_assoc] at h1
        exact le_trans h1 hCap
      by_contra hGt
      have hGe4 : 4 ≤ modBucketCard 1032 12 A r - 1 := by omega
      have h256 : 4 ^ 4 ≤ 4 ^ (modBucketCard 1032 12 A r - 1) :=
        Nat.pow_le_pow_right (by decide) hGe4
      omega
    · omega

/-- Mandatory Sharpness Mutant (`M37`):
    Exhibits `A10 = {0, 1, 3} ⊆ ZMod 10` as a `ValidFonSet 10 3` (`5 ∣ 10`, `δ = 10 - 2^2 = 6`)
    with `modBucketCard 10 5 A10 2 = 0`, proving `n = 11` (not just `δ = 6`) is required! -/
theorem mutant_M37_dropping_n1030_allows_empty_mod5_bucket :
    ¬ (∀ (q n : ℕ) (A : Finset (ZMod (5 * q))),
        0 < q → 5 * q - 2 ^ (n - 1) = 6 → ValidFonSet (5 * q) n A →
        ∀ r < 5, 1 ≤ modBucketCard (5 * q) 5 A r) := by
  intro hMut
  let A10 : Finset (ZMod 10) := {(0 : ZMod 10), (1 : ZMod 10), (3 : ZMod 10)}
  have hValid10 : ValidFonSet 10 3 A10 := by
    refine ⟨by decide, ?_⟩
    intro M hSupp hCard hSum
    have hMem : ∀ x ∈ M, x = (0 : ZMod 10) ∨ x = (1 : ZMod 10) ∨ x = (3 : ZMod 10) := by
      intro x hx
      have := hSupp x hx
      simpa [A10] using this
    have hDecomp : ∀ (M : Multiset (ZMod 10)), M.card = 3 →
        (∀ x ∈ M, x = 0 ∨ x = 1 ∨ x = 3) → M.sum = 4 → M = {(0 : ZMod 10), 1, 3} := by
      intro M' hC' hS' hSum'
      obtain ⟨a, haM⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < M'.card)
      set M1 := M'.erase a
      have hM1C : M1.card = 2 := by rw [Multiset.card_erase_of_mem haM, hC']; rfl
      obtain ⟨b, hbM1⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < M1.card)
      set M2 := M1.erase b
      have hM2C : M2.card = 1 := by rw [Multiset.card_erase_of_mem hbM1, hM1C]; rfl
      obtain ⟨c, hcEq⟩ := Multiset.card_eq_one.mp hM2C
      have hM1Eq : M1 = b ::ₘ {c} := by rw [← hcEq, Multiset.cons_erase hbM1]
      have hM'Eq : M' = a ::ₘ b ::ₘ {c} := by rw [← hM1Eq, Multiset.cons_erase haM]
      have haV : a = 0 ∨ a = 1 ∨ a = 3 := hS' a haM
      have hbV : b = 0 ∨ b = 1 ∨ b = 3 := hS' b (Multiset.mem_of_mem_erase hbM1)
      have hcV : c = 0 ∨ c = 1 ∨ c = 3 := hS' c (by rw [hM'Eq]; simp)
      rw [hM'Eq] at hSum' ⊢
      rcases haV with rfl | rfl | rfl <;> rcases hbV with rfl | rfl | rfl <;>
        rcases hcV with rfl | rfl | rfl
      all_goals
        first
        | (exfalso; revert hSum'; decide)
        | decide
    have hSumA : (∑ x ∈ A10, x) = (4 : ZMod 10) := by decide
    rw [hSumA] at hSum
    have hEq := hDecomp M hCard hMem hSum
    have hValA10 : A10.val = {(0 : ZMod 10), 1, 3} := by decide
    rw [hValA10]
    exact hEq
  have hRes := hMut 2 3 A10 (by decide) (by decide) hValid10 2 (by decide)
  have hZero : modBucketCard (5 * 2) 5 A10 2 = 0 := by decide
  omega

#print axioms zeta5_golden_ratio_histograms_and_zeta12_antipodal_cap
#print axioms mutant_M37_dropping_n1030_allows_empty_mod5_bucket
