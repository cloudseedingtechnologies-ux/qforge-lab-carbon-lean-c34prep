import Mathlib

/-!
# Carbon_HereditaryExtAndSubsetSumPigeonhole — Tier-1 Dual-Kernel Proof #26 (Lean 4.36.0 + nanoda)
Machine-certifies ALL THREE Campaign 36 `v5.1` mathematical foundations:
1. Universal `2 ^ (n - 1)` Subset-Sum Pigeonhole (`N_min(n) ≥ 2 ^ (n - 1)`):
   For ANY `ValidFonSet N n A` with `0 < N`, `1 ≤ n`, and `(0 : ZMod N) ∈ A`, the subset-sum map
   `W ↦ ∑ x ∈ W, x` is strictly injective on `(A.erase 0).powerset`, proving `2 ^ (n - 1) ≤ N`
   (analytically sealing `N = 1016 .. 1023` as `EMPTY` for `n = 11` so C36 launches at `N = 1,024`!).
2. Hereditary `ValidExt` Restriction Theorem:
   For ANY `ValidFonSet N n A` and ANY subset `B ⊆ A` (in particular `B = insert z P_d` for any
   `z ∈ A \ P_d`), `ValidFonSet N B.card B` holds (`0` false prunes in `v5.1` `ValidExt` inheritance!).
3. Double-Shift `S - x` Pre-Push Inclusion:
   `shiftAdd (shiftAdd (ROld (d - 1)) x) x ⊆ RNext ROld x (d + 1)` for `1 ≤ d`, so
   `(S - x + w) ∈ ROld (d - 1) → (S + x + w) ∈ RNext ROld x (d + 1)` (`0` false prunes in `v5.1` 3rd shift!).
Includes mandatory in-kernel `mutant_M26_unpunctured_two_pow_n_fails` refuting `2 ^ n ≤ N` on
`A = {0, 1} ⊆ ZMod 2` (`0` extra axioms!).
-/

/-- Exact Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Additive right-translate `{u + x | u ∈ S}` of a `Finset`. -/
def shiftAdd {R : Type*} [Add R] [DecidableEq R] (S : Finset R) (x : R) : Finset R :=
  S.image (fun u => u + x)

/-- Chained `v5 / v5.1` multiset-sum transition `R_next[k]` upon pushing element `x`. -/
def RNext {R : Type*} [Add R] [DecidableEq R] (ROld : ℕ → Finset R) (x : R) : ℕ → Finset R
  | 0 => ROld 0 ∪ {x}
  | k + 1 => ROld (k + 1) ∪ shiftAdd (RNext ROld x k) x

section HelperLemmas

private lemma finset_sum_eq_val_sum {α : Type*} [AddCommMonoid α] (S : Finset α) :
    ∑ x ∈ S, x = S.val.sum := by
  rw [Finset.sum_eq_multiset_sum]
  simp only [Multiset.map_id']

/-- L1: Hereditary Subset Theorem — EVERY subset `B ⊆ A` of a `ValidFonSet N n A` is itself
    a `ValidFonSet N B.card B`! -/
lemma L1_hereditary_validFonSet {N n : ℕ} {A B : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (hSub : B ⊆ A) :
    ValidFonSet N B.card B := by
  refine ⟨rfl, ?_⟩
  intro M hSuppM hCardM hSumM
  set R_comp : Finset (ZMod N) := A \ B
  set M_full : Multiset (ZMod N) := M + R_comp.val
  have hUnion : B ∪ R_comp = A := Finset.union_sdiff_of_subset hSub
  have hDisj : Disjoint B R_comp := Finset.disjoint_sdiff
  have hSuppFull : ∀ x ∈ M_full, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hxM | hxR
    · exact hSub (hSuppM x hxM)
    · exact (Finset.mem_sdiff.mp hxR).1
  have hCardFull : M_full.card = n := by
    rw [Multiset.card_add, hCardM, ← Finset.card_def, ← Finset.card_union_of_disjoint hDisj,
      hUnion, hValid.1]
  have hValA : A.val = B.val + R_comp.val := by
    rw [← hUnion, ← Finset.disjUnion_eq_union B R_comp hDisj]
    rfl
  have hSumFull : M_full.sum = ∑ x ∈ A, x := by
    rw [finset_sum_eq_val_sum A, hValA, Multiset.sum_add]
    simp only [Multiset.sum_add, hSumM, finset_sum_eq_val_sum B]
  have hEqFull : M_full = A.val := hValid.2 M_full hSuppFull hCardFull hSumFull
  rw [hValA] at hEqFull
  exact add_right_cancel hEqFull

/-- L2: Subset-sum injectivity on `(A.erase 0).powerset` for ANY `ValidFonSet N n A` with `0 ∈ A`! -/
lemma L2_powerset_erase_zero_sum_injOn {N n : ℕ} {A : Finset (ZMod N)}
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
      · rw [(Multiset.mem_replicate.mp hx0).2]
        exact h0
      · exact hU_sub_A hxU
      · exact (Finset.mem_sdiff.mp hxR).1
    have hCard : M.card = n := by
      have hPadAdd : pad0 + U.card = V.card := Nat.sub_add_cancel hCardLe
      have hVR : V.card + R_rest.card = n := by
        rw [← Finset.card_union_of_disjoint hDisj, hUnion, hValid.1]
      simp only [M, Multiset.card_add, Multiset.card_replicate, ← Finset.card_def]
      omega
    have hValA : A.val = V.val + R_rest.val := by
      rw [← hUnion, ← Finset.disjUnion_eq_union V R_rest hDisj]
      rfl
    have hSum : M.sum = ∑ x ∈ A, x := by
      rw [finset_sum_eq_val_sum A, hValA, Multiset.sum_add]
      simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add]
      rw [← finset_sum_eq_val_sum U, ← finset_sum_eq_val_sum V, hEqUV]
    have hMA : M = A.val := hValid.2 M hSupp hCard hSum
    have hV_sdiff_nonempty : (V \ U).Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      have hVU : V ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hEmpty
      have hCardGe : V.card ≤ U.card := Finset.card_le_card hVU
      have hEqSet : V = U := Finset.eq_of_subset_of_card_le hVU (by omega)
      exact hUV_ne hEqSet.symm
    obtain ⟨y, hyVU⟩ := hV_sdiff_nonempty
    rcases Finset.mem_sdiff.mp hyVU with ⟨hyV, hyNotU⟩
    have hyNe0 : y ≠ 0 := (Finset.mem_erase.mp (hV hyV)).1
    have hyA : y ∈ A := hV_sub_A hyV
    have hyNotM : y ∉ M := by
      simp only [M, Multiset.mem_add, Finset.mem_val, not_or]
      refine ⟨⟨?_, hyNotU⟩, ?_⟩
      · intro hRep
        exact hyNe0 (Multiset.mem_replicate.mp hRep).2
      · intro hRest
        exact (Finset.mem_sdiff.mp hRest).2 hyV
    exact hyNotM (hMA ▸ Finset.mem_def.mp hyA)
  by_cases hLe : W1.card ≤ W2.card
  · exact hAsym W1 W2 hSub1 hSub2 hNe hLe hSumEq
  · exact hAsym W2 W1 hSub2 hSub1 (Ne.symm hNe) (by omega) hSumEq.symm

/-- L3: Universal `2 ^ (n - 1) ≤ N` Pigeonhole Bound whenever `0 < N`, `1 ≤ n`, and `0 ∈ A`. -/
lemma L3_two_pow_pred_le_N {N n : ℕ} (hN : 0 < N) (_hn : 1 ≤ n)
    {A : Finset (ZMod N)} (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A) :
    2 ^ (n - 1) ≤ N := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hInj := L2_powerset_erase_zero_sum_injOn hValid h0
  have hEraseCard : (A.erase 0).card = n - 1 := by
    rw [Finset.card_erase_of_mem h0, hValid.1]
  have hPowCard : ((A.erase 0).powerset).card = 2 ^ (n - 1) := by
    rw [Finset.card_powerset, hEraseCard]
  have hImgLe : (((A.erase 0).powerset).image (fun W : Finset (ZMod N) => ∑ x ∈ W, x)).card ≤ N := by
    calc (((A.erase 0).powerset).image (fun W : Finset (ZMod N) => ∑ x ∈ W, x)).card
        ≤ (Finset.univ : Finset (ZMod N)).card := Finset.card_le_univ _
      _ = N := ZMod.card N
  rw [Finset.card_image_of_injOn hInj, hPowCard] at hImgLe
  exact hImgLe

/-- L4: Two-step shifted inclusion `shiftAdd (shiftAdd (ROld (d - 1)) x) x ⊆ RNext ROld x (d + 1)`. -/
lemma L4_double_shiftAdd_subset_RNext {R : Type*} [CommRing R] [DecidableEq R]
    (ROld : ℕ → Finset R) (x : R) {d : ℕ} (hd : 1 ≤ d) :
    shiftAdd (shiftAdd (ROld (d - 1)) x) x ⊆ RNext ROld x (d + 1) := by
  have hMono : ∀ k : ℕ, ROld k ⊆ RNext ROld x k := by
    intro k
    cases k <;> exact Finset.subset_union_left
  have hStep : ∀ k : ℕ, shiftAdd (RNext ROld x k) x ⊆ RNext ROld x (k + 1) := by
    intro _
    exact Finset.subset_union_right
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  simp only [Nat.add_sub_cancel]
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
  have hu1 : u ∈ RNext ROld x m := hMono m hu
  have hy1 : u + x ∈ RNext ROld x (m + 1) :=
    hStep m (Finset.mem_image.mpr ⟨u, hu1, rfl⟩)
  exact hStep (m + 1) (Finset.mem_image.mpr ⟨u + x, hy1, rfl⟩)

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet`, `shiftAdd`, `RNext`, and this exact signature! -/
theorem hereditary_ext_and_subset_sum_pigeonhole_soundness
    (N n d : ℕ) (hN : 0 < N) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (A P : Finset (ZMod N)) (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A)
    (hPSub : P ⊆ A) (hPCard : P.card = d)
    (z : ZMod N) (hz : z ∈ A \ P)
    (ROld : ℕ → Finset (ZMod N)) (S x w : ZMod N) :
    (2 ^ (n - 1) ≤ N) ∧
    ValidFonSet N (d + 1) (insert z P) ∧
    (shiftAdd (shiftAdd (ROld (d - 1)) x) x ⊆ RNext ROld x (d + 1) ∧
      ((S - x + w) ∈ ROld (d - 1) → (S + x + w) ∈ RNext ROld x (d + 1))) := by
  refine ⟨L3_two_pow_pred_le_N hN hn hValid h0, ?_, ?_⟩
  · rcases Finset.mem_sdiff.mp hz with ⟨hzA, hzNotP⟩
    have hInsSub : insert z P ⊆ A := Finset.insert_subset_iff.mpr ⟨hzA, hPSub⟩
    have hInsCard : (insert z P).card = d + 1 := by
      rw [Finset.card_insert_of_notMem hzNotP, hPCard]
    rw [← hInsCard]
    exact L1_hereditary_validFonSet hValid hInsSub
  · have hSub2 := L4_double_shiftAdd_subset_RNext ROld x hd
    refine ⟨hSub2, ?_⟩
    intro hMem
    have h1 : (S - x + w) + x ∈ shiftAdd (ROld (d - 1)) x :=
      Finset.mem_image.mpr ⟨S - x + w, hMem, rfl⟩
    have h2 : ((S - x + w) + x) + x ∈ shiftAdd (shiftAdd (ROld (d - 1)) x) x :=
      Finset.mem_image.mpr ⟨(S - x + w) + x, h1, rfl⟩
    have hRing : ((S - x + w) + x) + x = S + x + w := by ring
    rw [hRing] at h2
    exact hSub2 h2

/-- Mandatory In-Kernel Non-Vacuity Mutant (`M26`):
    Asserting `2 ^ n ≤ N` (forgetting `- 1` from `0 ∈ A`!) FAILS on `A = {0, 1} ⊆ ZMod 2`
    (`ValidFonSet 2 2 A` holds, yet `2 ^ 2 = 4 > 2`)! -/
theorem mutant_M26_unpunctured_two_pow_n_fails :
    ¬ (∀ (N n : ℕ), 0 < N → 1 ≤ n → ∀ A : Finset (ZMod N),
        ValidFonSet N n A → (0 : ZMod N) ∈ A → 2 ^ n ≤ N) := by
  intro hMut
  let A2 : Finset (ZMod 2) := {0, 1}
  have hVal2 : ValidFonSet 2 2 A2 := by
    refine ⟨by decide, ?_⟩
    intro M hSupp hCard hSum
    induction M using Multiset.induction_on with
    | empty => simp at hCard
    | cons a M1 _ =>
      have h1 : M1.card = 1 := by simpa using hCard
      rcases Multiset.card_eq_one.mp h1 with ⟨b, rfl⟩
      have ha : a ∈ A2 := hSupp a (by simp)
      have hb : b ∈ A2 := hSupp b (by simp)
      revert hSum
      fin_cases ha <;> fin_cases hb <;> decide
  have hBad := hMut 2 2 (by decide) (by decide) A2 hVal2 (by decide)
  omega

#print axioms hereditary_ext_and_subset_sum_pigeonhole_soundness
#print axioms mutant_M26_unpunctured_two_pow_n_fails
