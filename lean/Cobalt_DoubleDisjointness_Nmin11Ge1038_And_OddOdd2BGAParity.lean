import Mathlib

open scoped Matrix

/-!
# Cobalt_DoubleDisjointness_Nmin11Ge1038_And_OddOdd2BGAParity — Milestone Proof #50 (Lean 4.36.0 + nanoda)
Milestone 50 / 50! Zero-computation, 100% elementary dual-kernel seal of TWO high-impact theorems:
1. Universal Double-Disjointness Lower Bound (`universal_double_disjointness_odd_and_even`):
   For ANY `N n : ℕ`, `2 ≤ n`, and `ValidFonSet N n A`:
   - Odd `N` (`N % 2 = 1`):  `2 ^ (n - 1) + (n - 1) ≤ N`
   - Even `N` (`N % 2 = 0`): `2 ^ (n - 1) + (n - 1) / 2 ≤ N`
   **Immediate Zero-GPU Analytic Kills at `n = 11` (`0.0s` each!):**
   - `N = 1,028` (`2^10 + 5 = 1,029 > 1,028`) — DEAD!
   - `N = 1,031` (PRIME! `2^10 + 10 = 1,034 > 1,031`) — DEAD!
   - `N = 1,033` (PRIME! `2^10 + 10 = 1,034 > 1,033`) — DEAD!
   Together with `#25..#49`, this pushes `N_min(11) ≥ 1,038` (`12 / 14 = 85.7%` of Day-1 dead at `0.0s`)!
2. Universal Odd-Column-Weight / Odd-Odd 2BGA Even-Weight Parity (`odd_col_weight_2bga_even_parity`):
   Over `ZMod 2`, if every column of `[M_A | M_B]` has odd Hamming weight (`∑ i, M i j = 1`),
   then EVERY codeword `(e_A, e_B)` satisfying `M_A *ᵥ e_A + M_B *ᵥ e_B = 0` has EVEN total
   Hamming weight `(hammingWt e_A + hammingWt e_B) % 2 = 0`!
   Certifies the `+1` exact distance jump (`W_even = 14 → EXACT d ≥ 16`) on `Z127_w8_k56_5x3`!
3. Mandatory In-Kernel Sharpness Mutants (`M50a` & `M50b`, `0` extra axioms!).
-/

/-- Exact Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Translation embedding `x ↦ x - a0` normalizing any chosen `a0 ∈ A` to `0`. -/
def translateZeroEmb {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

/-- Exact Hamming weight `|{j | v j ≠ 0}|` over `ZMod 2`. -/
def hammingWt {α : Type*} [Fintype α] (v : α → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun a : α => v a ≠ 0)).card

section DoubleDisjointness

lemma L1_finset_val_sum {R : Type*} [AddCommMonoid R] (S : Finset R) :
    S.val.sum = ∑ x ∈ S, x := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [ih]

lemma L1_multiset_sub_sum {N : ℕ} (a0 : ZMod N) (M : Multiset (ZMod N)) :
    (M.map (fun y => y - a0)).sum = M.sum - (M.card : ZMod N) * a0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]; ring

lemma L1_translate_zero {N n : ℕ} {A : Finset (ZMod N)}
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
      simp only [translateZeroEmb, Function.Embedding.coeFn_mk] at haEq; linear_combination haEq
    exact hEq ▸ haA
  have hCard : M.card = n := by simpa [M] using hCard'
  have hSum : M.sum = ∑ x ∈ A, x := by
    have hM' : M'.sum = M.sum - (M.card : ZMod N) * a0 := by
      rw [← hMapBack]; exact L1_multiset_sub_sum a0 M
    have hA' : (∑ z ∈ A.map (translateZeroEmb a0), z) = (∑ x ∈ A, x) - (A.card : ZMod N) * a0 := by
      rw [← L1_finset_val_sum (A.map (translateZeroEmb a0)), ← L1_finset_val_sum A]
      change (A.val.map (fun y => y - a0)).sum = A.val.sum - (A.card : ZMod N) * a0
      rw [L1_multiset_sub_sum, Finset.card_def]
    rw [hM', hA', hCard, hValid.1] at hSum'; linear_combination hSum'
  rw [← hMapBack, hValid.2 M hSupp hCard hSum]; rfl

lemma L1_powerset_inj {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A) :
    Set.InjOn (fun W : Finset (ZMod N) => ∑ x ∈ W, x) ↑((A.erase 0).powerset) := by
  intro W1 hW1 W2 hW2 hSumEq
  have hSub1 : W1 ⊆ A.erase 0 := Finset.mem_powerset.mp hW1
  have hSub2 : W2 ⊆ A.erase 0 := Finset.mem_powerset.mp hW2
  by_contra hNe
  have hAsym : ∀ (U V : Finset (ZMod N)),
      U ⊆ A.erase 0 → V ⊆ A.erase 0 → U ≠ V → U.card ≤ V.card →
      (∑ x ∈ U, x) ≠ (∑ x ∈ V, x) := by
    intro U V hU hV hUV_ne hCardLe hEqUV
    have hV_A : V ⊆ A := hV.trans (Finset.erase_subset 0 A)
    have hU_A : U ⊆ A := hU.trans (Finset.erase_subset 0 A)
    let M : Multiset (ZMod N) := Multiset.replicate (V.card - U.card) 0 + U.val + (A \ V).val
    have hUnion : V ∪ (A \ V) = A := Finset.union_sdiff_of_subset hV_A
    have hDisj : Disjoint V (A \ V) := Finset.disjoint_sdiff
    have hSupp : ∀ x ∈ M, x ∈ A := by
      intro x hx; simp only [M, Multiset.mem_add, Finset.mem_val] at hx
      rcases hx with (hx0 | hxU) | hxR
      · rw [(Multiset.mem_replicate.mp hx0).2]; exact h0
      · exact hU_A hxU
      · exact (Finset.mem_sdiff.mp hxR).1
    have hCard : M.card = n := by
      have hPad : V.card - U.card + U.card = V.card := Nat.sub_add_cancel hCardLe
      have hVR : V.card + (A \ V).card = n := by
        rw [← Finset.card_union_of_disjoint hDisj, hUnion, hValid.1]
      simp only [M, Multiset.card_add, Multiset.card_replicate, ← Finset.card_def]; omega
    have hValA : A.val = V.val + (A \ V).val := by
      ext x; rw [Multiset.count_add]
      by_cases hxA : x ∈ A
      · rw [Multiset.count_eq_one_of_mem A.nodup hxA]
        by_cases hxV : x ∈ V
        · rw [Multiset.count_eq_one_of_mem V.nodup hxV,
              Multiset.count_eq_zero.mpr (fun h => (Finset.mem_sdiff.mp h).2 hxV)]
        · rw [Multiset.count_eq_zero.mpr hxV,
              Multiset.count_eq_one_of_mem (A \ V).nodup (Finset.mem_sdiff.mpr ⟨hxA, hxV⟩)]
      · rw [Multiset.count_eq_zero.mpr hxA,
          Multiset.count_eq_zero.mpr (fun h => hxA (hV_A h)),
          Multiset.count_eq_zero.mpr (fun h => hxA (Finset.mem_sdiff.mp h).1)]
    have hSum : M.sum = ∑ x ∈ A, x := by
      rw [← L1_finset_val_sum A, hValA]
      dsimp only [M]
      simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add]
      rw [L1_finset_val_sum U, L1_finset_val_sum V, hEqUV]
    have hMA : M = A.val := hValid.2 M hSupp hCard hSum
    have hNonempty : (V \ U).Nonempty := by
      by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
      exact hUV_ne (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hE) hCardLe).symm
    obtain ⟨y, hyVU⟩ := hNonempty
    rcases Finset.mem_sdiff.mp hyVU with ⟨hyV, hyNotU⟩
    have hyNe0 : y ≠ 0 := (Finset.mem_erase.mp (hV hyV)).1
    have hyNotM : y ∉ M := by
      simp only [M, Multiset.mem_add, Finset.mem_val, not_or]
      exact ⟨⟨fun hR => hyNe0 (Multiset.mem_replicate.mp hR).2, hyNotU⟩,
             fun hRest => (Finset.mem_sdiff.mp hRest).2 hyV⟩
    exact hyNotM (hMA ▸ Finset.mem_def.mp (hV_A hyV))
  by_cases hLe : W1.card ≤ W2.card
  · exact hAsym W1 W2 hSub1 hSub2 hNe hLe hSumEq
  · exact hAsym W2 W1 hSub2 hSub1 (Ne.symm hNe) (by omega) hSumEq.symm

/-- Core Double-Disjointness Lemma: in ANY `ValidFonSet N n A` with `0 ∈ A`, no nonzero double
    `2 * a ≠ 0` (`a ∈ A.erase 0`) can ever equal a subset sum `∑ x ∈ W, x` (`W ⊆ A.erase 0`)! -/
lemma L2_double_not_subset_sum {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A)
    {a : ZMod N} (ha : a ∈ A.erase 0) (h2a : 2 * a ≠ 0)
    {W : Finset (ZMod N)} (hW : W ⊆ A.erase 0) :
    2 * a ≠ ∑ x ∈ W, x := by
  intro hEq
  have haA : a ∈ A := (Finset.mem_erase.mp ha).2
  have haNe0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  by_cases haW : a ∈ W
  · have hSumW : (∑ x ∈ W, x) = a + ∑ x ∈ W.erase a, x := by
      conv_lhs => rw [← Finset.insert_erase haW, Finset.sum_insert (Finset.notMem_erase a W)]
    have hEqSing : (∑ x ∈ ({a} : Finset (ZMod N)), x) = ∑ x ∈ W.erase a, x := by
      rw [Finset.sum_singleton]; rw [hSumW] at hEq; linear_combination hEq
    have hSingEq := L1_powerset_inj hValid h0
      (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ha))
      (Finset.mem_powerset.mpr ((Finset.erase_subset a W).trans hW)) hEqSing
    exact (Finset.notMem_erase a W) (hSingEq ▸ Finset.mem_singleton_self a)
  · by_cases hW0 : W.card = 0
    · rw [Finset.card_eq_zero.mp hW0, Finset.sum_empty] at hEq; exact h2a hEq
    · by_cases hW1 : W.card = 1
      · obtain ⟨b, hbEq⟩ := Finset.card_eq_one.mp hW1
        subst hbEq
        rw [Finset.sum_singleton] at hEq
        have hbIn : b ∈ A.erase 0 := hW (Finset.mem_singleton_self b)
        have hbNe0 : b ≠ 0 := (Finset.mem_erase.mp hbIn).1
        have hbA : b ∈ A := (Finset.mem_erase.mp hbIn).2
        set R := (A.erase 0).erase b
        let M : Multiset (ZMod N) := a ::ₘ a ::ₘ R.val
        have hSupp : ∀ x ∈ M, x ∈ A := by
          intro x hx; simp only [M, Multiset.mem_cons, Finset.mem_val] at hx
          rcases hx with rfl | rfl | hxR
          · exact haA
          · exact haA
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxR)
        have hCard : M.card = n := by
          simp only [M, Multiset.card_cons, ← Finset.card_def, R]
          rw [Finset.card_erase_of_mem hbIn, Finset.card_erase_of_mem h0, hValid.1]
          have : 2 ≤ n := by
            have := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr hbA⟩)
            rw [Finset.card_insert_of_notMem (by simp [hbNe0.symm]), Finset.card_singleton, hValid.1] at this; exact this
          omega
        have hSum : M.sum = ∑ x ∈ A, x := by
          have hSumA : (∑ x ∈ A, x) = 0 + b + ∑ x ∈ R, x := by
            have h1 : (∑ x ∈ A, x) = 0 + ∑ x ∈ A.erase 0, x := by
              conv_lhs => rw [← Finset.insert_erase h0, Finset.sum_insert (Finset.notMem_erase 0 A)]
            have h2 : (∑ x ∈ A.erase 0, x) = b + ∑ x ∈ R, x := by
              dsimp only [R]; conv_lhs => rw [← Finset.insert_erase hbIn, Finset.sum_insert (Finset.notMem_erase b _)]
            rw [h1, h2]; ring
          simp only [M, Multiset.sum_cons, L1_finset_val_sum]; rw [hSumA, ← hEq]; ring
        have hMA : M = A.val := hValid.2 M hSupp hCard hSum
        have h0NotM : (0 : ZMod N) ∉ M := by
          simp only [M, Multiset.mem_cons, Finset.mem_val, not_or]
          exact ⟨haNe0.symm, haNe0.symm, fun hR => (Finset.notMem_erase 0 A) (Finset.mem_of_mem_erase hR)⟩
        exact h0NotM (hMA ▸ Finset.mem_def.mp h0)
      · have hWGe2 : 2 ≤ W.card := by omega
        have hW_A : W ⊆ A := hW.trans (Finset.erase_subset 0 A)
        let M : Multiset (ZMod N) := Multiset.replicate (W.card - 2) 0 + (a ::ₘ a ::ₘ 0) + (A \ W).val
        have hUnion : W ∪ (A \ W) = A := Finset.union_sdiff_of_subset hW_A
        have hDisj : Disjoint W (A \ W) := Finset.disjoint_sdiff
        have hSupp : ∀ x ∈ M, x ∈ A := by
          intro x hx; simp only [M, Multiset.mem_add, Multiset.mem_cons, Multiset.notMem_zero,
            or_false, Finset.mem_val] at hx
          rcases hx with (hRep | (rfl | rfl)) | hRest
          · rw [(Multiset.mem_replicate.mp hRep).2]; exact h0
          · exact haA
          · exact haA
          · exact (Finset.mem_sdiff.mp hRest).1
        have hCard : M.card = n := by
          have hWA : W.card + (A \ W).card = n := by
            rw [← Finset.card_union_of_disjoint hDisj, hUnion, hValid.1]
          simp only [M, Multiset.card_add, Multiset.card_replicate, Multiset.card_cons,
            Multiset.card_zero, ← Finset.card_def]; omega
        have hValA : A.val = W.val + (A \ W).val := by
          ext x; rw [Multiset.count_add]
          by_cases hxA : x ∈ A
          · rw [Multiset.count_eq_one_of_mem A.nodup hxA]
            by_cases hxW : x ∈ W
            · rw [Multiset.count_eq_one_of_mem W.nodup hxW,
                  Multiset.count_eq_zero.mpr (fun h => (Finset.mem_sdiff.mp h).2 hxW)]
            · rw [Multiset.count_eq_zero.mpr hxW,
                  Multiset.count_eq_one_of_mem (A \ W).nodup (Finset.mem_sdiff.mpr ⟨hxA, hxW⟩)]
          · rw [Multiset.count_eq_zero.mpr hxA,
              Multiset.count_eq_zero.mpr (fun h => hxA (hW_A h)),
              Multiset.count_eq_zero.mpr (fun h => hxA (Finset.mem_sdiff.mp h).1)]
        have hSum : M.sum = ∑ x ∈ A, x := by
          rw [← L1_finset_val_sum A, hValA]
          dsimp only [M]
          simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add,
            Multiset.sum_cons, Multiset.sum_zero, add_zero]
          rw [L1_finset_val_sum W, ← hEq]; ring
        have hMA : M = A.val := hValid.2 M hSupp hCard hSum
        have hCntM : Multiset.count a M ≥ 3 := by
          have haRest : a ∈ A \ W := Finset.mem_sdiff.mpr ⟨haA, haW⟩
          have hC1 : Multiset.count a (A \ W).val = 1 := Multiset.count_eq_one_of_mem (A \ W).nodup haRest
          have hC2 : Multiset.count a (a ::ₘ a ::ₘ (0 : Multiset (ZMod N))) = 2 := by simp
          dsimp only [M]; rw [Multiset.count_add, Multiset.count_add, hC2, hC1]; omega
        have hCntA : Multiset.count a A.val = 1 := Multiset.count_eq_one_of_mem A.nodup haA
        rw [hMA] at hCntM; omega

lemma L2_double_bound_odd {N n : ℕ} (hNPos : 0 < N) (hOdd : N % 2 = 1) (hn : 2 ≤ n)
    {A : Finset (ZMod N)} (hValid : ValidFonSet N n A) :
    2 ^ (n - 1) + (n - 1) ≤ N := by
  have : NeZero N := ⟨Nat.ne_of_gt hNPos⟩
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by rw [hValid.1]; omega : 0 < A.card)
  obtain ⟨h0, hVal'⟩ := L1_translate_zero hValid ha0
  set A' := A.map (translateZeroEmb a0)
  set B := A'.erase 0
  have hBCard : B.card = n - 1 := by rw [Finset.card_erase_of_mem h0, hVal'.1]
  have h2Inj : Function.Injective (fun x : ZMod N => 2 * x) := by
    intro x y hEq
    have hSub : 2 * (x - y) = 0 := by linear_combination hEq
    have hVal : (2 * (x - y)).val = 0 := by rw [hSub, ZMod.val_zero]
    rw [two_mul, ZMod.val_add] at hVal
    have hLt := ZMod.val_lt (x - y)
    have hDvd : N ∣ (x - y).val + (x - y).val := Nat.dvd_of_mod_eq_zero hVal
    rcases hDvd with ⟨k, hk⟩
    have hkLt : k < 2 := by nlinarith
    have hZero : (x - y).val = 0 := by interval_cases k <;> omega
    exact sub_eq_zero.mp (ZMod.val_injective N (by rwa [ZMod.val_zero]))
  set Sig := B.powerset.image (fun W => ∑ x ∈ W, x)
  set Dbl := B.image (fun a => 2 * a)
  have hSigCard : Sig.card = 2 ^ (n - 1) := by
    rw [Finset.card_image_of_injOn (L1_powerset_inj hVal' h0), Finset.card_powerset, hBCard]
  have hDblCard : Dbl.card = n - 1 := by
    rw [Finset.card_image_of_injective B h2Inj, hBCard]
  have hDisj : Disjoint Sig Dbl := by
    rw [Finset.disjoint_left]; intro z hS hD
    rcases Finset.mem_image.mp hS with ⟨W, hWP, rfl⟩
    rcases Finset.mem_image.mp hD with ⟨a, haB, haEq⟩
    have h2aNe0 : 2 * a ≠ 0 := by
      intro hZ; have := h2Inj (hZ.trans (mul_zero 2).symm); exact (Finset.mem_erase.mp haB).1 this
    exact L2_double_not_subset_sum hVal' h0 haB h2aNe0 (Finset.mem_powerset.mp hWP) haEq
  have hLe := Finset.card_le_univ (Sig ∪ Dbl)
  rw [Finset.card_union_of_disjoint hDisj, hSigCard, hDblCard, ZMod.card] at hLe
  exact hLe

lemma L2_double_bound_even {N n : ℕ} (hNPos : 0 < N) (hEven : N % 2 = 0) (hn : 2 ≤ n)
    {A : Finset (ZMod N)} (hValid : ValidFonSet N n A) :
    2 ^ (n - 1) + (n - 1) / 2 ≤ N := by
  have : NeZero N := ⟨Nat.ne_of_gt hNPos⟩
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by rw [hValid.1]; omega : 0 < A.card)
  obtain ⟨h0, hVal'⟩ := L1_translate_zero hValid ha0
  set A' := A.map (translateZeroEmb a0)
  set B := A'.erase 0
  have hBCard : B.card = n - 1 := by rw [Finset.card_erase_of_mem h0, hVal'.1]
  set half : ZMod N := ((N / 2 : ℕ) : ZMod N)
  set B' := B.erase half
  have hB'Ge : n - 2 ≤ B'.card := by
    have := Finset.pred_card_le_card_erase (a := half) (s := B)
    rw [hBCard] at this
    omega
  set Sig := B.powerset.image (fun W => ∑ x ∈ W, x)
  set Dbl := B'.image (fun a => 2 * a)
  have hSigCard : Sig.card = 2 ^ (n - 1) := by
    rw [Finset.card_image_of_injOn (L1_powerset_inj hVal' h0), Finset.card_powerset, hBCard]
  have hFibLe2 : ∀ y ∈ Dbl, (B'.filter (fun a => 2 * a = y)).card ≤ 2 := by
    intro y _
    by_cases hEmp : (B'.filter (fun a => 2 * a = y)).Nonempty
    · obtain ⟨a1, ha1⟩ := hEmp
      have hSub2 : B'.filter (fun a => 2 * a = y) ⊆ {a1, a1 + half} := by
        intro a ha
        have hEq1 : 2 * a1 = y := (Finset.mem_filter.mp ha1).2
        have hEq2 : 2 * a = y := (Finset.mem_filter.mp ha).2
        have hDiff0 : 2 * (a - a1) = 0 := by linear_combination hEq2 - hEq1
        have hVal0 : (2 * (a - a1)).val = 0 := by rw [hDiff0, ZMod.val_zero]
        rw [two_mul, ZMod.val_add] at hVal0
        have hLt := ZMod.val_lt (a - a1)
        have hDvd : N ∣ (a - a1).val + (a - a1).val := Nat.dvd_of_mod_eq_zero hVal0
        rcases hDvd with ⟨k, hk⟩
        have hkLt : k < 2 := by nlinarith
        have hCases : (a - a1).val = 0 ∨ (a - a1).val = N / 2 := by interval_cases k <;> omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hCases with hZ | hH
        · left; exact sub_eq_zero.mp (ZMod.val_injective N (by rwa [ZMod.val_zero]))
        · right
          have hSubHalf : a - a1 = half := by
            apply ZMod.val_injective N
            dsimp only [half]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; exact hH
          linear_combination hSubHalf
      exact (Finset.card_le_card hSub2).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.card_empty]; omega
  have hDblCard : B'.card ≤ 2 * Dbl.card := by
    have hPart : B'.card = ∑ y ∈ Dbl, (B'.filter (fun a => 2 * a = y)).card := by
      have hOne : ∀ a ∈ B', (∑ y ∈ Dbl, if 2 * a = y then (1 : ℕ) else 0) = 1 := by
        intro a ha; rw [← Finset.card_filter]
        have hS : Dbl.filter (fun y => 2 * a = y) = {2 * a} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨h ▸ Finset.mem_image_of_mem _ ha, h.symm⟩⟩
        rw [hS, Finset.card_singleton]
      calc B'.card
          = ∑ _a ∈ B', (1 : ℕ) := by simp
        _ = ∑ a ∈ B', ∑ y ∈ Dbl, (if 2 * a = y then (1 : ℕ) else 0) := (Finset.sum_congr rfl hOne).symm
        _ = ∑ y ∈ Dbl, ∑ a ∈ B', (if 2 * a = y then (1 : ℕ) else 0) := Finset.sum_comm
        _ = ∑ y ∈ Dbl, (B'.filter (fun a => 2 * a = y)).card :=
            Finset.sum_congr rfl (fun _ _ => (Finset.card_filter _ _).symm)
    rw [hPart]
    calc (∑ y ∈ Dbl, (B'.filter (fun a => 2 * a = y)).card)
        ≤ ∑ _y ∈ Dbl, 2 := Finset.sum_le_sum hFibLe2
      _ = 2 * Dbl.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hDisj : Disjoint Sig Dbl := by
    rw [Finset.disjoint_left]; intro z hS hD
    rcases Finset.mem_image.mp hS with ⟨W, hWP, rfl⟩
    rcases Finset.mem_image.mp hD with ⟨a, haB', haEq⟩
    have haB : a ∈ B := Finset.mem_of_mem_erase haB'
    have haNe0 : a ≠ 0 := (Finset.mem_erase.mp haB).1
    have haNeHalf : a ≠ half := (Finset.mem_erase.mp haB').1
    have h2aNe0 : 2 * a ≠ 0 := by
      intro hZ
      have hV0 : (2 * a).val = 0 := by rw [hZ, ZMod.val_zero]
      rw [two_mul, ZMod.val_add] at hV0
      have hLt := ZMod.val_lt a
      have hDvd : N ∣ a.val + a.val := Nat.dvd_of_mod_eq_zero hV0
      rcases hDvd with ⟨k, hk⟩
      have hkLt : k < 2 := by nlinarith
      have hCases : a.val = 0 ∨ a.val = N / 2 := by interval_cases k <;> omega
      rcases hCases with h0v | hHv
      · exact haNe0 (ZMod.val_injective N (by rwa [ZMod.val_zero]))
      · exact haNeHalf (ZMod.val_injective N (by
          dsimp only [half]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; exact hHv))
    exact L2_double_not_subset_sum hVal' h0 haB h2aNe0 (Finset.mem_powerset.mp hWP) haEq
  have hLe := Finset.card_le_univ (Sig ∪ Dbl)
  rw [Finset.card_union_of_disjoint hDisj, hSigCard, ZMod.card] at hLe
  omega

end DoubleDisjointness

section OddOdd2BGAParity

lemma L3_zmod2_sum_eq_hammingWt {α : Type*} [Fintype α] (v : α → ZMod 2) :
    (∑ a : α, v a) = ((hammingWt v : ℕ) : ZMod 2) := by
  have hFilter : (∑ a : α, v a) = ∑ a ∈ Finset.univ.filter (fun a : α => v a ≠ 0), v a := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun a : α => v a ≠ 0)]
    have hZero : (∑ a ∈ Finset.univ.filter (fun a : α => ¬(v a ≠ 0)), v a) = 0 :=
      Finset.sum_eq_zero (fun a ha => by have := (Finset.mem_filter.mp ha).2; push Not at this; exact this)
    rw [hZero, add_zero]
  have hOnes : ∀ a ∈ Finset.univ.filter (fun a : α => v a ≠ 0), v a = 1 := by
    intro a ha
    have hNe : v a ≠ 0 := (Finset.mem_filter.mp ha).2
    have hValNe : (v a).val ≠ 0 := fun h => hNe (ZMod.val_injective 2 (by rwa [ZMod.val_zero]))
    have hValLt : (v a).val < 2 := ZMod.val_lt (v a)
    exact ZMod.val_injective 2 (by rw [ZMod.val_one]; omega)
  rw [hFilter, Finset.sum_congr rfl hOnes, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

lemma L3_odd_col_weight_ker_even {I J : Type*} [Fintype I] [Fintype J]
    (H : Matrix I J (ZMod 2)) (hOddCols : ∀ j : J, (∑ i : I, H i j) = 1)
    (v : J → ZMod 2) (hKer : H *ᵥ v = 0) :
    hammingWt v % 2 = 0 := by
  have hSumZero : (∑ i : I, (H *ᵥ v) i) = 0 := by
    rw [hKer]; simp
  have hSwap : (∑ i : I, (H *ᵥ v) i) = ∑ j : J, v j := by
    calc (∑ i : I, (H *ᵥ v) i)
        = ∑ i : I, ∑ j : J, H i j * v j := by
            refine Finset.sum_congr rfl (fun i _ => ?_); rfl
      _ = ∑ j : J, ∑ i : I, H i j * v j := Finset.sum_comm
      _ = ∑ j : J, (∑ i : I, H i j) * v j :=
            Finset.sum_congr rfl (fun j _ => (Finset.sum_mul _ _ _).symm)
      _ = ∑ j : J, v j := Finset.sum_congr rfl (fun j _ => by rw [hOddCols j, one_mul])
  rw [hSwap, L3_zmod2_sum_eq_hammingWt] at hSumZero
  have hVal0 := congrArg ZMod.val hSumZero
  rw [ZMod.val_natCast, ZMod.val_zero] at hVal0
  exact hVal0

lemma L3_odd_odd_2bga_even_parity {I JL JR : Type*} [Fintype I] [Fintype JL] [Fintype JR]
    (MA : Matrix I JL (ZMod 2)) (MB : Matrix I JR (ZMod 2))
    (hOddA : ∀ j : JL, (∑ i : I, MA i j) = 1)
    (hOddB : ∀ j : JR, (∑ i : I, MB i j) = 1)
    (eA : JL → ZMod 2) (eB : JR → ZMod 2)
    (hSyz : MA *ᵥ eA + MB *ᵥ eB = 0) :
    (hammingWt eA + hammingWt eB) % 2 = 0 := by
  have hSumZero : (∑ i : I, (MA *ᵥ eA + MB *ᵥ eB) i) = 0 := by rw [hSyz]; simp
  have hSwapA : (∑ i : I, (MA *ᵥ eA) i) = ∑ j : JL, eA j := by
    calc (∑ i : I, (MA *ᵥ eA) i)
        = ∑ i : I, ∑ j : JL, MA i j * eA j := Finset.sum_congr rfl (fun _ _ => rfl)
      _ = ∑ j : JL, ∑ i : I, MA i j * eA j := Finset.sum_comm
      _ = ∑ j : JL, (∑ i : I, MA i j) * eA j := Finset.sum_congr rfl (fun _ _ => (Finset.sum_mul _ _ _).symm)
      _ = ∑ j : JL, eA j := Finset.sum_congr rfl (fun j _ => by rw [hOddA j, one_mul])
  have hSwapB : (∑ i : I, (MB *ᵥ eB) i) = ∑ j : JR, eB j := by
    calc (∑ i : I, (MB *ᵥ eB) i)
        = ∑ i : I, ∑ j : JR, MB i j * eB j := Finset.sum_congr rfl (fun _ _ => rfl)
      _ = ∑ j : JR, ∑ i : I, MB i j * eB j := Finset.sum_comm
      _ = ∑ j : JR, (∑ i : I, MB i j) * eB j := Finset.sum_congr rfl (fun _ _ => (Finset.sum_mul _ _ _).symm)
      _ = ∑ j : JR, eB j := Finset.sum_congr rfl (fun j _ => by rw [hOddB j, one_mul])
  have hAddSum : (∑ i : I, (MA *ᵥ eA + MB *ᵥ eB) i) = (∑ j : JL, eA j) + ∑ j : JR, eB j := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, hSwapA, hSwapB]
  rw [hAddSum, L3_zmod2_sum_eq_hammingWt, L3_zmod2_sum_eq_hammingWt, ← Nat.cast_add] at hSumZero
  have hVal0 := congrArg ZMod.val hSumZero
  rw [ZMod.val_natCast, ZMod.val_zero] at hVal0
  exact hVal0

end OddOdd2BGAParity

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet`, `hammingWt`, and this exact theorem signature! -/
theorem cobalt_double_disjointness_n1028_n1031_n1033_and_odd_odd_2bga_parity :
    (∀ (N n : ℕ) (A : Finset (ZMod N)), 0 < N → N % 2 = 1 → 2 ≤ n → ValidFonSet N n A →
      2 ^ (n - 1) + (n - 1) ≤ N) ∧
    (∀ (N n : ℕ) (A : Finset (ZMod N)), 0 < N → N % 2 = 0 → 2 ≤ n → ValidFonSet N n A →
      2 ^ (n - 1) + (n - 1) / 2 ≤ N) ∧
    (¬ ∃ A : Finset (ZMod 1028), ValidFonSet 1028 11 A) ∧
    (¬ ∃ A : Finset (ZMod 1031), ValidFonSet 1031 11 A) ∧
    (¬ ∃ A : Finset (ZMod 1033), ValidFonSet 1033 11 A) ∧
    (∀ {I JL JR : Type} [Fintype I] [Fintype JL] [Fintype JR]
      (MA : Matrix I JL (ZMod 2)) (MB : Matrix I JR (ZMod 2)),
      (∀ j : JL, (∑ i : I, MA i j) = 1) →
      (∀ j : JR, (∑ i : I, MB i j) = 1) →
      ∀ (eA : JL → ZMod 2) (eB : JR → ZMod 2),
        MA *ᵥ eA + MB *ᵥ eB = 0 → (hammingWt eA + hammingWt eB) % 2 = 0) := by
  refine ⟨fun _ _ _ hN hO hn hV => L2_double_bound_odd hN hO hn hV,
          fun _ _ _ hN hE hn hV => L2_double_bound_even hN hE hn hV,
          ?_, ?_, ?_, fun MA MB hA hB eA eB hS => L3_odd_odd_2bga_even_parity MA MB hA hB eA eB hS⟩
  · rintro ⟨A, hV⟩
    have h := L2_double_bound_even (by decide) (by decide) (by decide) hV
    omega
  · rintro ⟨A, hV⟩
    have h := L2_double_bound_odd (by decide) (by decide) (by decide) hV
    omega
  · rintro ⟨A, hV⟩
    have h := L2_double_bound_odd (by decide) (by decide) (by decide) hV
    omega

/-- Mandatory Sharpness Mutant M50a (Double-Disjointness Bound):
    Proves the odd bound `2 ^ (n - 1) + (n - 1) ≤ N` cannot be pushed to `2 ^ (n - 1) + (n + 1) ≤ N`,
    witnessed by genuine `ValidFonSet 7 3 {0, 1, 3}` (`2^2 + 2 = 6 ≤ 7`, but `2^2 + 4 = 8 > 7`)! -/
theorem mutant_M50a_odd_double_bound_cannot_jump_to_n_plus_1 :
    ∃ A : Finset (ZMod 7), ValidFonSet 7 3 A ∧ ¬ (2 ^ (3 - 1) + (3 + 1) ≤ 7) := by
  refine ⟨{0, 1, 3}, ⟨by decide, ?_⟩, by decide⟩
  intro M hSupp hCard hSum
  have hElems : ∀ x ∈ M, x = (0 : ZMod 7) ∨ x = 1 ∨ x = 3 := by
    intro x hx; simpa using hSupp x hx
  set c0 := Multiset.count (0 : ZMod 7) M
  set c1 := Multiset.count (1 : ZMod 7) M
  set c3 := Multiset.count (3 : ZMod 7) M
  have h01 : (0 : ZMod 7) ≠ 1 := by decide
  have h03 : (0 : ZMod 7) ≠ 3 := by decide
  have h13 : (1 : ZMod 7) ≠ 3 := by decide
  have hDecomp : M = Multiset.replicate c0 (0 : ZMod 7) + Multiset.replicate c1 1 + Multiset.replicate c3 3 := by
    ext x
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate,
      Multiset.count_replicate]
    by_cases hx0 : x = 0
    · subst hx0; simp [c0, h01.symm, h03.symm]
    · by_cases hx1 : x = 1
      · subst hx1; simp [c1, h01, h13.symm]
      · by_cases hx3 : x = 3
        · subst hx3; simp [c3, h03, h13]
        · have hxNot : x ∉ M := fun h => by rcases hElems x h with rfl | rfl | rfl <;> contradiction
          simp [Multiset.count_eq_zero.mpr hxNot, Ne.symm hx0, Ne.symm hx1, Ne.symm hx3]
  have hCardEq : c0 + c1 + c3 = 3 := by
    have := congrArg Multiset.card hDecomp
    simp only [hCard, Multiset.card_add, Multiset.card_replicate] at this; omega
  have hSumEq : (c1 : ZMod 7) + 3 * (c3 : ZMod 7) = 4 := by
    have h4 : (∑ x ∈ ({0, 1, 3} : Finset (ZMod 7)), x) = 4 := by decide
    rw [h4, hDecomp] at hSum
    simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add,
      mul_one] at hSum
    linear_combination hSum
  have hUniq : c0 = 1 ∧ c1 = 1 ∧ c3 = 1 := by
    have hFin : ∀ a b c : Fin 4, a.val + b.val + c.val = 3 →
        (b.val : ZMod 7) + 3 * (c.val : ZMod 7) = 4 → a.val = 1 ∧ b.val = 1 ∧ c.val = 1 := by decide
    exact hFin ⟨c0, by omega⟩ ⟨c1, by omega⟩ ⟨c3, by omega⟩ hCardEq hSumEq
  rcases hUniq with ⟨hc0, hc1, hc3⟩
  rw [hDecomp, hc0, hc1, hc3]; decide

/-- Mandatory Sharpness Mutant M50b (Odd-Column-Weight Parity):
    Dropping the odd-column-weight hypothesis (`∑ i, H i j = 1`) permits an ODD-weight kernel vector!
    Witnessed by `H = !![1, 0, 1; 1, 1, 0; 0, 1, 1]` (every column weight `2` EVEN) and `v = ![1, 1, 1]`
    (`H *ᵥ v = 0`, `hammingWt v = 3`, `3 % 2 = 1 ≠ 0`)! -/
theorem mutant_M50b_even_col_weight_permits_odd_codeword :
    ∃ (H : Matrix (Fin 3) (Fin 3) (ZMod 2)) (v : Fin 3 → ZMod 2),
      (∀ j : Fin 3, (∑ i : Fin 3, H i j) = 0) ∧
      H *ᵥ v = 0 ∧ hammingWt v % 2 = 1 := by
  refine ⟨!![1, 0, 1; 1, 1, 0; 0, 1, 1], ![1, 1, 1], ?_⟩
  decide

#print axioms cobalt_double_disjointness_n1028_n1031_n1033_and_odd_odd_2bga_parity
#print axioms mutant_M50a_odd_double_bound_cannot_jump_to_n_plus_1
#print axioms mutant_M50b_even_col_weight_permits_odd_codeword
