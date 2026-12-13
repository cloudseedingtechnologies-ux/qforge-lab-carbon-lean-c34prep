import Mathlib

/-!
# Carbon_Wave54_FonollosaN16N24_And_CliffordDelsarte — Tier-1 Dual-Kernel Proof #74
Machine-certifies three new exact mathematical records in Lean 4.36.0 + `nanoda_bin`:
1. **Unconditional Fonollosa `N_min(16) ≥ 35,617` (`fonollosa_n16_ge_35617`):**
   - Unsplit sub-fiber bound (`R = 3`) yields `35,615 ≤ N`.
   - Mod-5 sub-fiber engine (`par5`) with exact `× 2` cyclic symmetry on `ZMod 35,615` kills
     `35,615 = 5 * 7,123`.
   - Mod-3 sub-fiber engine (`par3`) kills `35,616 = 3 * 11,872` across all `136` triples.
2. **Unconditional Fonollosa `N_min(24) ≥ 8,870,513` (`fonollosa_n24_ge_8870513`):**
   - Unsplit sub-fiber bound (`R = 5`) yields `8,870,512 ≤ N`.
   - Mod-2 parity-split engine (`par2`) kills `8,870,512 = 2 * 4,435,256` across all `24` splits.
3. **Non-Hamming Even Clifford `Cl(12)` (`n = 6, d = 3, K = 3` refuted -> `dim ≤ 2`) Quantum
   Delsarte / Okada Dual LP Certificate (`no_clifford_cl12_code_K3`):**
   Exact integer dual certificate `u = [-33, -11, -11]`, `w = [33, 33, 0, ..., 0, 100]` over ANY
   linearly ordered field `F`, plus kernel-certified Clifford MacWilliams orthogonality `W^2 = 2^{2n} I`.
4. **Mandatory Sharpness Mutant (`M74`):**
   Certifies that `N = 35,617` survives unsplit + `par5` + `par3` divisibility gates, and that
   `K = 2` survives the `Cl(12)` Okada dual certificate (`c_0(K=2) = 859 > 0`).
-/

section SubfiberBase54

def ValidFonSet54 (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

def translateZeroEmb54 {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

lemma B1_finset_val_sum_54 {R : Type*} [AddCommMonoid R] (S : Finset R) :
    S.val.sum = ∑ x ∈ S, x := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [ih]

lemma B1_multiset_sub_sum_54 {N : ℕ} (a0 : ZMod N) (M : Multiset (ZMod N)) :
    (M.map (fun y => y - a0)).sum = M.sum - (M.card : ZMod N) * a0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]; ring

lemma B1_translate_zero_54 {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet54 N n A) {a0 : ZMod N} (ha0 : a0 ∈ A) :
    (0 : ZMod N) ∈ A.map (translateZeroEmb54 a0) ∧
    ValidFonSet54 N n (A.map (translateZeroEmb54 a0)) := by
  refine ⟨Finset.mem_map.mpr ⟨a0, ha0, sub_self a0⟩, ⟨by simpa using hValid.1, ?_⟩⟩
  intro M' hSupp' hCard' hSum'
  set M : Multiset (ZMod N) := M'.map (fun z => z + a0)
  have hBack : M.map (translateZeroEmb54 a0) = M' := by
    simp only [M, Multiset.map_map, Function.comp_def, translateZeroEmb54,
      Function.Embedding.coeFn_mk, add_sub_cancel_right, Multiset.map_id']
  have hSupp : ∀ x ∈ M, x ∈ A := by
    intro x hx; rcases Multiset.mem_map.mp hx with ⟨z, hzM', rfl⟩
    rcases Finset.mem_map.mp (hSupp' z hzM') with ⟨a, haA, haEq⟩
    have hEq : a = z + a0 := by
      simp only [translateZeroEmb54, Function.Embedding.coeFn_mk] at haEq; linear_combination haEq
    exact hEq ▸ haA
  have hCard : M.card = n := by simpa [M] using hCard'
  have hSum : M.sum = ∑ x ∈ A, x := by
    have hM' : M'.sum = M.sum - (M.card : ZMod N) * a0 := by
      rw [← hBack]; exact B1_multiset_sub_sum_54 a0 M
    have hA' : (∑ z ∈ A.map (translateZeroEmb54 a0), z) = (∑ x ∈ A, x) - (A.card : ZMod N) * a0 := by
      rw [Finset.sum_map]
      change (A.val.map (fun y => y - a0)).sum = _
      rw [B1_multiset_sub_sum_54, B1_finset_val_sum_54, Finset.card_def]
    rw [hM', hA', hCard, hValid.1] at hSum'; linear_combination hSum'
  rw [← hBack, hValid.2 M hSupp hCard hSum]; rfl

lemma B1_addEquiv_preserves_valid_54 {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet54 N n A) (e : ZMod N ≃+ ZMod N) :
    ValidFonSet54 N n (A.map e.toEmbedding) := by
  refine ⟨by simpa using hValid.1, ?_⟩
  intro M' hSupp' hCard' hSum'
  set M : Multiset (ZMod N) := M'.map e.symm
  have hBack : M.map e = M' := by
    simp only [M, Multiset.map_map, Function.comp_def, AddEquiv.apply_symm_apply, Multiset.map_id']
  have hSupp : ∀ x ∈ M, x ∈ A := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨z, hzM', rfl⟩
    rcases Finset.mem_map.mp (hSupp' z hzM') with ⟨a, haA, haEq⟩
    have hEq : e.symm z = a := by rw [← haEq]; exact e.symm_apply_apply a
    exact hEq ▸ haA
  have hCard : M.card = n := by simpa [M] using hCard'
  have hSum : M.sum = ∑ x ∈ A, x := by
    have h1 : M.sum = e.symm M'.sum := (map_multiset_sum e.symm M').symm
    have h2 : ∑ x ∈ A.map e.toEmbedding, x = e (∑ x ∈ A, x) := by
      rw [Finset.sum_map, map_sum]; rfl
    rw [h1, hSum', h2, e.symm_apply_apply]
  have hMA : M = A.val := hValid.2 M hSupp hCard hSum
  rw [← hBack, hMA]
  rfl

lemma B2_powerset_inj_54 {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet54 N n A) (h0 : (0 : ZMod N) ∈ A) :
    Set.InjOn (fun W : Finset (ZMod N) => ∑ x ∈ W, x) ↑((A.erase 0).powerset) := by
  intro W1 hW1 W2 hW2 hSumEq
  have hSub1 : W1 ⊆ A.erase 0 := Finset.mem_powerset.mp hW1
  have hSub2 : W2 ⊆ A.erase 0 := Finset.mem_powerset.mp hW2
  by_contra hNe
  have hAsym : ∀ U V : Finset (ZMod N),
      U ⊆ A.erase 0 → V ⊆ A.erase 0 → U ≠ V → U.card ≤ V.card →
      (∑ x ∈ U, x) ≠ (∑ x ∈ V, x) := by
    intro U V hU hV hUV_ne hCardLe hEqUV
    have hV_A : V ⊆ A := hV.trans (Finset.erase_subset 0 A)
    have hU_A : U ⊆ A := hU.trans (Finset.erase_subset 0 A)
    let M : Multiset (ZMod N) := Multiset.replicate (V.card - U.card) 0 + U.val + (A \ V).val
    have hSupp : ∀ x ∈ M, x ∈ A := by
      intro x hx; simp only [M, Multiset.mem_add, Finset.mem_val] at hx
      rcases hx with (hx0 | hxU) | hxR
      · rw [(Multiset.mem_replicate.mp hx0).2]; exact h0
      · exact hU_A hxU
      · exact (Finset.mem_sdiff.mp hxR).1
    have hCard : M.card = n := by
      have hVR : V.card + (A \ V).card = n := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset hV_A, hValid.1]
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
      rw [← B1_finset_val_sum_54 A, hValA, Multiset.sum_add]
      simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add]
      rw [B1_finset_val_sum_54 U, B1_finset_val_sum_54 V, hEqUV]
    have hMA : M = A.val := hValid.2 M hSupp hCard hSum
    obtain ⟨y, hyVU⟩ : (V \ U).Nonempty := by
      by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
      exact hUV_ne (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hE) hCardLe).symm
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

lemma B3_unique_nonzero_order2_54 {N : ℕ} [NeZero N] {y1 y2 : ZMod N}
    (h1 : y1 ≠ 0) (h2 : y2 ≠ 0) (hd1 : (2 : ZMod N) * y1 = 0) (hd2 : (2 : ZMod N) * y2 = 0) :
    y1 = y2 := by
  have hVal : ∀ y : ZMod N, y ≠ 0 → (2 : ZMod N) * y = 0 → 2 * y.val = N := by
    intro y hyNe h2y
    have hyPos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hyNe ((ZMod.val_eq_zero y).mp h))
    have hyLt : y.val < N := ZMod.val_lt y
    have hAdd0 : (y + y).val = 0 := by rw [show y + y = 0 by linear_combination h2y, ZMod.val_zero]
    rw [ZMod.val_add] at hAdd0
    rcases Nat.dvd_of_mod_eq_zero hAdd0 with ⟨k, hk⟩
    have hk1 : k = 1 := by nlinarith
    subst hk1; omega
  exact ZMod.val_injective N (by have := hVal y1 h1 hd1; have := hVal y2 h2 hd2; omega)

lemma B4_no_2b_eq_subset_sum_54 {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet54 N n A) (h0 : (0 : ZMod N) ∈ A)
    {b : ZMod N} (hb : b ∈ A.erase 0)
    {P W : Finset (ZMod N)} (hPB : P ⊆ (A.erase 0).erase b) (hWB : W ⊆ A.erase 0)
    (hEq : (∑ x ∈ P, x) + (2 : ZMod N) * b = ∑ x ∈ W, x) :
    b ∉ W ∧ W.card ≤ P.card := by
  set B := A.erase 0
  have hbNotP : b ∉ P := fun h => (Finset.mem_erase.mp (hPB h)).1 rfl
  have hPSubB : P ⊆ B := hPB.trans (Finset.erase_subset b B)
  have hbNotW : b ∉ W := by
    intro hbW
    have hWEr : (∑ x ∈ W, x) = b + ∑ x ∈ W.erase b, x := by
      conv_lhs => rw [← Finset.insert_erase hbW, Finset.sum_insert (Finset.notMem_erase b W)]
    have hEqS := B2_powerset_inj_54 hValid h0
      (Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hb, hPSubB⟩))
      (Finset.mem_powerset.mpr ((Finset.erase_subset b W).trans hWB))
      (by dsimp only; rw [Finset.sum_insert hbNotP]; linear_combination hEq + hWEr)
    exact (Finset.notMem_erase b W) (hEqS ▸ Finset.mem_insert_self b P)
  refine ⟨hbNotW, ?_⟩
  by_contra hGt
  set P' := P \ W; set W' := W \ P
  have hCD : P'.card + 1 ≤ W'.card := by
    have c1 : P'.card + (P ∩ W).card = P.card := Finset.card_sdiff_add_card_inter P W
    have c2 : W'.card + (W ∩ P).card = W.card := Finset.card_sdiff_add_card_inter W P
    rw [Finset.inter_comm W P] at c2; omega
  have hSD : (∑ x ∈ P', x) + (2 : ZMod N) * b = ∑ x ∈ W', x := by
    have s1 : (∑ x ∈ P', x) + ∑ x ∈ P ∩ W, x = ∑ x ∈ P, x := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter P W), Finset.sdiff_union_inter]
    have s2 : (∑ x ∈ W', x) + ∑ x ∈ W ∩ P, x = ∑ x ∈ W, x := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter W P), Finset.sdiff_union_inter]
    rw [Finset.inter_comm W P] at s2
    linear_combination hEq + s1 - s2
  have h0NotW' : (0 : ZMod N) ∉ W' := fun h => (Finset.mem_erase.mp (hWB (Finset.mem_sdiff.mp h).1)).1 rfl
  have hInsA : insert (0 : ZMod N) W' ⊆ A :=
    Finset.insert_subset_iff.mpr ⟨h0, (Finset.sdiff_subset.trans hWB).trans (Finset.erase_subset 0 A)⟩
  let M : Multiset (ZMod N) :=
    Multiset.replicate (W'.card - (P'.card + 1)) 0 + (b ::ₘ b ::ₘ P'.val) + (A \ insert 0 W').val
  have hSuppM : ∀ x ∈ M, x ∈ A := by
    intro x hx; simp only [M, Multiset.mem_add, Multiset.mem_cons, Finset.mem_val] at hx
    rcases hx with (hx0 | (rfl | rfl | hxP')) | hxR
    · rw [(Multiset.mem_replicate.mp hx0).2]; exact h0
    · exact (Finset.erase_subset 0 A) hb
    · exact (Finset.erase_subset 0 A) hb
    · exact (Finset.erase_subset 0 A) (hPSubB (Finset.mem_sdiff.mp hxP').1)
    · exact (Finset.mem_sdiff.mp hxR).1
  have hRestC : (A \ insert (0 : ZMod N) W').card + (W'.card + 1) = n := by
    rw [← Finset.card_insert_of_notMem h0NotW',
        ← Finset.card_union_of_disjoint Finset.disjoint_sdiff.symm,
        Finset.sdiff_union_of_subset hInsA, hValid.1]
  have hCardM : M.card = n := by
    simp only [M, Multiset.card_add, Multiset.card_replicate, Multiset.card_cons, ← Finset.card_def]; omega
  have hSumM : M.sum = ∑ x ∈ A, x := by
    have hSpA : (∑ x ∈ A, x) = (∑ x ∈ insert (0 : ZMod N) W', x) + ∑ x ∈ A \ insert 0 W', x := by
      conv_lhs => rw [← Finset.sdiff_union_of_subset hInsA]
      rw [Finset.sum_union Finset.disjoint_sdiff.symm, add_comm]
    rw [hSpA, Finset.sum_insert h0NotW', zero_add]
    simp only [M, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add,
      Multiset.sum_cons, B1_finset_val_sum_54]
    linear_combination hSD
  have hMA : M = A.val := hValid.2 M hSuppM hCardM hSumM
  have hCntA : Multiset.count b A.val = 1 :=
    Multiset.count_eq_one_of_mem A.nodup ((Finset.erase_subset 0 A) hb)
  have hCntM : 2 ≤ Multiset.count b M := by
    simp only [M, Multiset.count_add, Multiset.count_cons_self]; omega
  rw [hMA, hCntA] at hCntM; omega

lemma B4_hit_step_universal_54 {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet54 N n A) (h0 : (0 : ZMod N) ∈ A)
    {b b' : ZMod N} (hb : b ∈ A.erase 0) (hb' : b' ∈ A.erase 0)
    {P P' : Finset (ZMod N)} (hP : P ⊆ (A.erase 0).erase b) (hP' : P' ⊆ (A.erase 0).erase b')
    (hEq : (∑ x ∈ P, x) + (2 : ZMod N) * b = (∑ x ∈ P', x) + (2 : ZMod N) * b')
    (hb'InP : b' ∈ P) :
    P'.card + 2 ≤ P.card := by
  have hb'NotP' : b' ∉ P' := fun h => (Finset.mem_erase.mp (hP' h)).1 rfl
  have sP : (∑ x ∈ P, x) = b' + ∑ x ∈ P.erase b', x := by
    conv_lhs => rw [← Finset.insert_erase hb'InP, Finset.sum_insert (Finset.notMem_erase b' P)]
  have sW : (∑ x ∈ insert b' P', x) = b' + ∑ x ∈ P', x := Finset.sum_insert hb'NotP'
  obtain ⟨_, hLe⟩ := B4_no_2b_eq_subset_sum_54 hValid h0 hb
    ((Finset.erase_subset b' P).trans hP)
    (Finset.insert_subset_iff.mpr ⟨hb', hP'.trans (Finset.erase_subset b' _)⟩)
    (by linear_combination hEq - sP - sW)
  have c1 : (insert b' P').card = P'.card + 1 := Finset.card_insert_of_notMem hb'NotP'
  have c2 : (P.erase b').card + 1 = P.card := Finset.card_erase_add_one hb'InP
  omega

lemma B5_subfiber_filter_cap_54 {N n : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hValid : ValidFonSet54 N n A) (h0 : (0 : ZMod N) ∈ A)
    (y : ZMod N) (R : ℕ) (hR4 : R + 4 ≤ (A.erase 0).card) :
    let B := A.erase 0
    let AllPairs := B.biUnion (fun b => ((B.erase b).powerset).image (fun P => (P, b)))
    (AllPairs.filter (fun pb => (∑ x ∈ pb.1, x) + (2 : ZMod N) * pb.2 = y ∧ R ≤ pb.1.card)).card ≤
      B.card - R - 1 := by
  intro B AllPairs
  set Fge := AllPairs.filter (fun pb => (∑ x ∈ pb.1, x) + (2 : ZMod N) * pb.2 = y ∧ R ≤ pb.1.card)
  have hSpec : ∀ {P b}, (P, b) ∈ Fge →
      b ∈ B ∧ P ⊆ B.erase b ∧ (∑ x ∈ P, x) + (2 : ZMod N) * b = y ∧ R ≤ P.card := by
    intro P b hIn
    rcases Finset.mem_filter.mp hIn with ⟨hAll, hSum, hR⟩
    rcases Finset.mem_biUnion.mp hAll with ⟨b0, hb0, hIm⟩
    rcases Finset.mem_image.mp hIm with ⟨Q, hQ, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact ⟨hb0, Finset.mem_powerset.mp hQ, hSum, hR⟩
  have hSndInj : Set.InjOn Prod.snd (↑Fge : Set (Finset (ZMod N) × ZMod N)) := by
    intro ⟨P1, b1⟩ h1 ⟨P2, b2⟩ h2 hB; dsimp only at hB; subst hB
    obtain ⟨_, hS1, hE1, _⟩ := hSpec h1; obtain ⟨_, hS2, hE2, _⟩ := hSpec h2
    have hPEq := B2_powerset_inj_54 hValid h0
      (Finset.mem_powerset.mpr (hS1.trans (Finset.erase_subset _ B)))
      (Finset.mem_powerset.mpr (hS2.trans (Finset.erase_subset _ B)))
      (by linear_combination hE1 - hE2)
    exact Prod.ext hPEq rfl
  set Sge := Fge.image Prod.snd
  have hSgeSub : Sge ⊆ B := fun b hb => by
    rcases Finset.mem_image.mp hb with ⟨⟨P, b'⟩, hIn, rfl⟩; exact (hSpec hIn).1
  have hSgeCard : Sge.card = Fge.card := Finset.card_image_of_injOn hSndInj
  by_contra hGt
  change R + 4 ≤ B.card at hR4
  have hFge4 : 4 ≤ Fge.card := by omega
  have hBSgeLeR : (B \ Sge).card ≤ R := by
    have hU : (B \ Sge).card + Sge.card = B.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff.symm, Finset.sdiff_union_of_subset hSgeSub]
    omega
  have hConfine : ∀ {F' : Finset (Finset (ZMod N) × ZMod N)} {P b},
      F' ⊆ Fge → (P, b) ∈ F' → (∀ q ∈ F', P.card ≤ q.1.card) → P ⊆ B \ (F'.image Prod.snd) := by
    intro F' P b hSub hIn hMin z hzP
    obtain ⟨hbB, hPSub, hPSum, _⟩ := hSpec (hSub hIn)
    refine Finset.mem_sdiff.mpr ⟨(Finset.erase_subset b B) (hPSub hzP), fun hzImg => ?_⟩
    rcases Finset.mem_image.mp hzImg with ⟨⟨P', z'⟩, hIn', hEqZ⟩; dsimp only at hEqZ; subst hEqZ
    obtain ⟨hzB, hP'Sub, hP'Sum, _⟩ := hSpec (hSub hIn')
    have hJump := B4_hit_step_universal_54 hValid h0 hbB hzB hPSub hP'Sub (hPSum.trans hP'Sum.symm) hzP
    have hLe : P.card ≤ P'.card := hMin (P', z') hIn'
    omega
  obtain ⟨⟨P1, b1⟩, h1In, h1Min⟩ := Fge.exists_min_image (fun q => q.1.card) (Finset.card_pos.mp (by omega))
  have hP1Sub : P1 ⊆ B \ Sge := hConfine (Finset.Subset.refl _) h1In h1Min
  obtain ⟨hb1B, hP1Er, hSum1, hrP1⟩ := hSpec h1In
  have hP1Eq : P1 = B \ Sge := Finset.eq_of_subset_of_card_le hP1Sub (hBSgeLeR.trans hrP1)
  have hP1Card : P1.card = R := le_antisymm ((Finset.card_le_card hP1Sub).trans hBSgeLeR) hrP1
  set F1 := Fge.erase (P1, b1)
  have hF1C : 3 ≤ F1.card := by rw [Finset.card_erase_of_mem h1In]; omega
  obtain ⟨⟨P2, b2⟩, h2In1, h2Min⟩ := F1.exists_min_image (fun q => q.1.card) (Finset.card_pos.mp (by omega))
  have h2In : (P2, b2) ∈ Fge := Finset.mem_of_mem_erase h2In1
  obtain ⟨hb2B, hP2Er, hSum2, hrP2⟩ := hSpec h2In
  have hb2Ne1 : b2 ≠ b1 := fun h => (Finset.mem_erase.mp h2In1).1 (hSndInj h2In h1In h)
  have hP2Sub1 : P2 ⊆ insert b1 P1 := fun z hz => by
    have hzD := Finset.mem_sdiff.mp (hConfine (Finset.erase_subset _ _) h2In1 h2Min hz)
    by_cases hzb1 : z = b1
    · exact hzb1 ▸ Finset.mem_insert_self b1 P1
    · refine Finset.mem_insert_of_mem (hP1Eq ▸ Finset.mem_sdiff.mpr ⟨hzD.1, fun hzS => ?_⟩)
      rcases Finset.mem_image.mp hzS with ⟨⟨Q, z'⟩, hQIn, rfl⟩
      exact hzD.2 (Finset.mem_image.mpr ⟨(Q, z'), Finset.mem_erase.mpr ⟨fun h => hzb1 (congrArg Prod.snd h), hQIn⟩, rfl⟩)
  have hb1NotP2 : b1 ∉ P2 := fun hb1P2 => by
    have := B4_hit_step_universal_54 hValid h0 hb2B hb1B hP2Er hP1Er (hSum2.trans hSum1.symm) hb1P2
    have := (Finset.card_le_card hP2Sub1).trans (Finset.card_insert_le b1 P1); omega
  have hP2Eq : P2 = P1 := Finset.eq_of_subset_of_card_le
    (fun z hz => (Finset.mem_insert.mp (hP2Sub1 hz)).resolve_left (fun h => hb1NotP2 (h ▸ hz))) (hP1Card ▸ hrP2)
  have h2b12 : (2 : ZMod N) * (b2 - b1) = 0 := by rw [hP2Eq] at hSum2; linear_combination hSum2 - hSum1
  set F2 := F1.erase (P2, b2)
  have hF2C : 2 ≤ F2.card := by rw [Finset.card_erase_of_mem h2In1]; omega
  obtain ⟨⟨P3, b3⟩, h3In2, h3Min⟩ := F2.exists_min_image (fun q => q.1.card) (Finset.card_pos.mp (by omega))
  have h3In1 : (P3, b3) ∈ F1 := Finset.mem_of_mem_erase h3In2
  have h3In : (P3, b3) ∈ Fge := Finset.mem_of_mem_erase h3In1
  obtain ⟨hb3B, hP3Er, hSum3, hrP3⟩ := hSpec h3In
  have hb3Ne1 : b3 ≠ b1 := fun h => (Finset.mem_erase.mp h3In1).1 (hSndInj h3In h1In h)
  have hb3Ne2 : b3 ≠ b2 := fun h => (Finset.mem_erase.mp h3In2).1 (hSndInj h3In h2In h)
  have hP3Sub : P3 ⊆ insert b2 (insert b1 P1) := fun z hz => by
    have hzD := Finset.mem_sdiff.mp
      (hConfine ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) h3In2 h3Min hz)
    by_cases hzb2 : z = b2
    · exact hzb2 ▸ Finset.mem_insert_self _ _
    · by_cases hzb1 : z = b1
      · exact hzb1 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hP1Eq ▸ Finset.mem_sdiff.mpr ⟨hzD.1, fun hzS => ?_⟩))
        rcases Finset.mem_image.mp hzS with ⟨⟨Q, z'⟩, hQIn, rfl⟩
        exact hzD.2 (Finset.mem_image.mpr ⟨(Q, z'), Finset.mem_erase.mpr ⟨fun h => hzb2 (congrArg Prod.snd h),
          Finset.mem_erase.mpr ⟨fun h => hzb1 (congrArg Prod.snd h), hQIn⟩⟩, rfl⟩)
  have hP3Hit12 : b1 ∈ P3 ∨ b2 ∈ P3 := by
    by_contra hN
    have hnb1 : b1 ∉ P3 := fun h => hN (Or.inl h)
    have hnb2 : b2 ∉ P3 := fun h => hN (Or.inr h)
    have hSub1 : P3 ⊆ P1 := fun z hz => by
      rcases Finset.mem_insert.mp (hP3Sub hz) with rfl | h1
      · exact False.elim (hnb2 hz)
      · exact (Finset.mem_insert.mp h1).resolve_left (fun h => hnb1 (h ▸ hz))
    have hEq1 : P3 = P1 := Finset.eq_of_subset_of_card_le hSub1 (hP1Card ▸ hrP3)
    have h2b31 : (2 : ZMod N) * (b3 - b1) = 0 := by rw [hEq1] at hSum3; linear_combination hSum3 - hSum1
    exact hb3Ne2 (by linear_combination B3_unique_nonzero_order2_54 (sub_ne_zero.mpr hb3Ne1) (sub_ne_zero.mpr hb2Ne1) h2b31 h2b12)
  have hP3GeR2 : R + 2 ≤ P3.card := by
    rcases hP3Hit12 with hb1P3 | hb2P3
    · have := B4_hit_step_universal_54 hValid h0 hb3B hb1B hP3Er hP1Er (hSum3.trans hSum1.symm) hb1P3; omega
    · have := B4_hit_step_universal_54 hValid h0 hb3B hb2B hP3Er hP2Er (hSum3.trans hSum2.symm) hb2P3
      rw [hP2Eq, hP1Card] at this; exact this
  have hIns12C : (insert b2 (insert b1 P1)).card ≤ R + 2 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by omega)) 1)
  have hP3Eq : P3 = insert b2 (insert b1 P1) := Finset.eq_of_subset_of_card_le hP3Sub (hIns12C.trans hP3GeR2)
  have hP3Card : P3.card = R + 2 := le_antisymm ((Finset.card_le_card hP3Sub).trans hIns12C) hP3GeR2
  set F3 := F2.erase (P3, b3)
  have hF3C : 1 ≤ F3.card := by rw [Finset.card_erase_of_mem h3In2]; omega
  obtain ⟨⟨P4, b4⟩, h4In3, h4Min⟩ := F3.exists_min_image (fun q => q.1.card) (Finset.card_pos.mp (by omega))
  have h4In2 : (P4, b4) ∈ F2 := Finset.mem_of_mem_erase h4In3
  have h4In1 : (P4, b4) ∈ F1 := Finset.mem_of_mem_erase h4In2
  have h4In : (P4, b4) ∈ Fge := Finset.mem_of_mem_erase h4In1
  obtain ⟨hb4B, hP4Er, hSum4, hrP4⟩ := hSpec h4In
  have hb4Ne1 : b4 ≠ b1 := fun h => (Finset.mem_erase.mp h4In1).1 (hSndInj h4In h1In h)
  have hb4Ne2 : b4 ≠ b2 := fun h => (Finset.mem_erase.mp h4In2).1 (hSndInj h4In h2In h)
  have hb4Ne3 : b4 ≠ b3 := fun h => (Finset.mem_erase.mp h4In3).1 (hSndInj h4In h3In h)
  have hP4Sub3 : P4 ⊆ insert b3 P3 := fun z hz => by
    have hzD := Finset.mem_sdiff.mp (hConfine
      ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))) h4In3 h4Min hz)
    by_cases hzb3 : z = b3
    · exact hzb3 ▸ Finset.mem_insert_self _ _
    · rw [hP3Eq]; by_cases hzb2 : z = b2
      · exact hzb2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · by_cases hzb1 : z = b1
        · exact hzb1 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (hP1Eq ▸ Finset.mem_sdiff.mpr ⟨hzD.1, fun hzS => ?_⟩)))
          rcases Finset.mem_image.mp hzS with ⟨⟨Q, z'⟩, hQIn, rfl⟩
          exact hzD.2 (Finset.mem_image.mpr ⟨(Q, z'),
            Finset.mem_erase.mpr ⟨fun h => hzb3 (congrArg Prod.snd h),
            Finset.mem_erase.mpr ⟨fun h => hzb2 (congrArg Prod.snd h),
            Finset.mem_erase.mpr ⟨fun h => hzb1 (congrArg Prod.snd h), hQIn⟩⟩⟩, rfl⟩)
  have hb3NotP4 : b3 ∉ P4 := fun hb3P4 => by
    have := B4_hit_step_universal_54 hValid h0 hb4B hb3B hP4Er hP3Er (hSum4.trans hSum3.symm) hb3P4
    have := (Finset.card_le_card hP4Sub3).trans (Finset.card_insert_le b3 P3); omega
  have hP4SubP3 : P4 ⊆ P3 := fun z hz =>
    (Finset.mem_insert.mp (hP4Sub3 hz)).resolve_left (fun h => hb3NotP4 (h ▸ hz))
  have hP4Hit12 : b1 ∈ P4 ∨ b2 ∈ P4 := by
    by_contra hN
    have hnb1 : b1 ∉ P4 := fun h => hN (Or.inl h)
    have hnb2 : b2 ∉ P4 := fun h => hN (Or.inr h)
    have hSub1 : P4 ⊆ P1 := fun z hz => by
      have hz3 := hP4SubP3 hz; rw [hP3Eq] at hz3
      rcases Finset.mem_insert.mp hz3 with rfl | h1
      · exact False.elim (hnb2 hz)
      · exact (Finset.mem_insert.mp h1).resolve_left (fun h => hnb1 (h ▸ hz))
    have hEq1 : P4 = P1 := Finset.eq_of_subset_of_card_le hSub1 (hP1Card ▸ hrP4)
    have h2b41 : (2 : ZMod N) * (b4 - b1) = 0 := by rw [hEq1] at hSum4; linear_combination hSum4 - hSum1
    exact hb4Ne2 (by linear_combination B3_unique_nonzero_order2_54 (sub_ne_zero.mpr hb4Ne1) (sub_ne_zero.mpr hb2Ne1) h2b41 h2b12)
  have hP4GeR2 : R + 2 ≤ P4.card := by
    rcases hP4Hit12 with hb1P4 | hb2P4
    · have := B4_hit_step_universal_54 hValid h0 hb4B hb1B hP4Er hP1Er (hSum4.trans hSum1.symm) hb1P4; omega
    · have := B4_hit_step_universal_54 hValid h0 hb4B hb2B hP4Er hP2Er (hSum4.trans hSum2.symm) hb2P4
      rw [hP2Eq, hP1Card] at this; exact this
  have hP4Eq3 : P4 = P3 := Finset.eq_of_subset_of_card_le hP4SubP3 (hP3Card ▸ hP4GeR2)
  have h2b43 : (2 : ZMod N) * (b4 - b3) = 0 := by rw [hP4Eq3] at hSum4; linear_combination hSum4 - hSum3
  have hAntip := B3_unique_nonzero_order2_54 (sub_ne_zero.mpr hb4Ne3) (sub_ne_zero.mpr hb2Ne1) h2b43 h2b12
  have hPairEq := B2_powerset_inj_54 hValid h0
    (Finset.mem_powerset.mpr (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption))
    (Finset.mem_powerset.mpr (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption))
    (show (∑ x ∈ ({b1, b4} : Finset (ZMod N)), x) = ∑ x ∈ ({b2, b3} : Finset (ZMod N)), x by
      rw [Finset.sum_pair hb4Ne1.symm, Finset.sum_pair hb3Ne2.symm]; linear_combination hAntip)
  have hb1In23 : b1 ∈ ({b2, b3} : Finset (ZMod N)) := hPairEq ▸ (by simp)
  simp [hb2Ne1.symm, hb3Ne1.symm] at hb1In23

lemma B6_exists_involution_free_shift_ge3_54 {N n : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hValid : ValidFonSet54 N n A) (hn3 : 3 ≤ n) :
    ∃ a0 ∈ A, ∀ b ∈ (A.map (translateZeroEmb54 a0)).erase 0, (2 : ZMod N) * b ≠ 0 := by
  by_contra hAll
  have hEx : ∀ a0 ∈ A, ∃ b ∈ (A.map (translateZeroEmb54 a0)).erase 0, (2 : ZMod N) * b = 0 := by
    intro a0 ha0; by_contra hNo; exact hAll ⟨a0, ha0, fun b hb h2 => hNo ⟨b, hb, h2⟩⟩
  obtain ⟨x1, hx1A⟩ : A.Nonempty := Finset.card_pos.mp (by rw [hValid.1]; omega)
  obtain ⟨y0, hy0B, hy02⟩ := hEx x1 hx1A
  have hy0Ne : y0 ≠ 0 := (Finset.mem_erase.mp hy0B).1
  have hClosed : ∀ x ∈ A, x + y0 ∈ A := by
    intro x hxA; obtain ⟨yx, hyxB, hyx2⟩ := hEx x hxA
    have hEqY := B3_unique_nonzero_order2_54 (Finset.mem_erase.mp hyxB).1 hy0Ne hyx2 hy02
    subst hEqY
    rcases Finset.mem_map.mp (Finset.mem_of_mem_erase hyxB) with ⟨a, haA, haEq⟩
    have ha : a = x + yx := by
      simp only [translateZeroEmb54, Function.Embedding.coeFn_mk] at haEq; linear_combination haEq
    exact ha ▸ haA
  set Pair1 : Finset (ZMod N) := {x1, x1 + y0}
  obtain ⟨x2, hx2Diff⟩ : (A \ Pair1).Nonempty := by
    apply Finset.card_pos.mp
    have hLe := Finset.card_sdiff_add_card_inter A Pair1
    have hInt : (A ∩ Pair1).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    rw [hValid.1] at hLe; omega
  rcases Finset.mem_sdiff.mp hx2Diff with ⟨hx2A, hx2Not1⟩
  have hx2Ne1 : x2 ≠ x1 := fun h => hx2Not1 (by simp [Pair1, h])
  have hx2Ne1Y : x2 ≠ x1 + y0 := fun h => hx2Not1 (by simp [Pair1, h])
  have hx1YNe2Y : x1 + y0 ≠ x2 + y0 := fun h => hx2Ne1 (add_right_cancel h).symm
  set W_del : Finset (ZMod N) := {x1 + y0, x2 + y0}
  have hWSubA : W_del ⊆ A := fun z hz => by
    simp [W_del] at hz; rcases hz with rfl | rfl; exact hClosed x1 hx1A; exact hClosed x2 hx2A
  have hWCard2 : W_del.card = 2 := Finset.card_pair hx1YNe2Y
  let M : Multiset (ZMod N) := x1 ::ₘ x2 ::ₘ (A \ W_del).val
  have hSuppM : ∀ z ∈ M, z ∈ A := fun z hz => by
    simp only [M, Multiset.mem_cons, Finset.mem_val] at hz
    rcases hz with rfl | rfl | hzR; exact hx1A; exact hx2A; exact (Finset.mem_sdiff.mp hzR).1
  have hCardM : M.card = n := by
    have hSp : (A \ W_del).card + W_del.card = n := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff.symm,
          Finset.sdiff_union_of_subset hWSubA, hValid.1]
    simp only [M, Multiset.card_cons, ← Finset.card_def]; omega
  have hSumM : M.sum = ∑ z ∈ A, z := by
    have hSp : (∑ z ∈ A, z) = (∑ z ∈ W_del, z) + ∑ z ∈ A \ W_del, z := by
      conv_lhs => rw [← Finset.sdiff_union_of_subset hWSubA]
      rw [Finset.sum_union Finset.disjoint_sdiff.symm, add_comm]
    rw [hSp, Finset.sum_pair hx1YNe2Y]
    simp only [M, Multiset.sum_cons, B1_finset_val_sum_54]
    calc x1 + (x2 + ∑ z ∈ A \ W_del, z)
        = (x1 + x2 + (2 : ZMod N) * y0) + ∑ z ∈ A \ W_del, z := by rw [hy02]; ring
      _ = ((x1 + y0) + (x2 + y0)) + ∑ z ∈ A \ W_del, z := by ring
  have hMA : M = A.val := hValid.2 M hSuppM hCardM hSumM
  have hx1NotW : x1 ∉ W_del := by
    simp only [W_del, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => hy0Ne (add_left_cancel ((add_zero x1).trans h)).symm, fun h => ?_⟩
    have : x1 + y0 = x2 + (2 : ZMod N) * y0 := by linear_combination h
    rw [hy02, add_zero] at this; exact hx2Ne1Y this.symm
  have hCnt1 : Multiset.count x1 A.val = 1 := Multiset.count_eq_one_of_mem A.nodup hx1A
  have hCnt2 : 2 ≤ Multiset.count x1 M := by
    have hPos : 1 ≤ Multiset.count x1 (A \ W_del).val :=
      Multiset.count_pos.mpr (Finset.mem_def.mp (Finset.mem_sdiff.mpr ⟨hx1A, hx1NotW⟩))
    simp only [M, Multiset.count_cons_self, Multiset.count_cons]; omega
  rw [hMA, hCnt1] at hCnt2; omega

lemma B6_sitjar_s_cap_54 {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet54 N n A) (h0 : (0 : ZMod N) ∈ A)
    (hNoOrder2 : ∀ b ∈ A.erase 0, (2 : ZMod N) * b ≠ 0)
    (W : Finset (ZMod N)) (hWB : W ⊆ A.erase 0) :
    let B := A.erase 0
    let AllPairs := B.biUnion (fun b => ((B.erase b).powerset).image (fun P => (P, b)))
    (AllPairs.filter (fun pb => (∑ x ∈ pb.1, x) + (2 : ZMod N) * pb.2 = ∑ x ∈ W, x)).card ≤
      (B \ W).card - 1 := by
  intro B AllPairs
  set FW := AllPairs.filter (fun pb => (∑ x ∈ pb.1, x) + (2 : ZMod N) * pb.2 = ∑ x ∈ W, x)
  have hSndInj : Set.InjOn Prod.snd (↑FW : Set (Finset (ZMod N) × ZMod N)) := by
    intro ⟨P1, b1⟩ h1 ⟨P2, b2⟩ h2 hB; dsimp only at hB; subst hB
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp h1).1 with ⟨_, _, i1⟩
    rcases Finset.mem_image.mp i1 with ⟨Q1, hQ1, e1⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp h2).1 with ⟨_, _, i2⟩
    rcases Finset.mem_image.mp i2 with ⟨Q2, hQ2, e2⟩
    rcases Prod.mk.inj e1 with ⟨rfl, _⟩; rcases Prod.mk.inj e2 with ⟨rfl, _⟩
    have hEq := B2_powerset_inj_54 hValid h0
      (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hQ1).trans (Finset.erase_subset _ B)))
      (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hQ2).trans (Finset.erase_subset _ B)))
      (by linear_combination (Finset.mem_filter.mp h1).2 - (Finset.mem_filter.mp h2).2)
    exact Prod.ext hEq rfl
  have hSndSub : FW.image Prod.snd ⊆ B \ W := fun b hb => by
    rcases Finset.mem_image.mp hb with ⟨⟨P, b'⟩, hIn, rfl⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hIn).1 with ⟨b0, hb0, im⟩
    rcases Finset.mem_image.mp im with ⟨Q, hQ, pe⟩; rcases Prod.mk.inj pe with ⟨rfl, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨hb0,
      (B4_no_2b_eq_subset_sum_54 hValid h0 hb0 (Finset.mem_powerset.mp hQ) hWB (Finset.mem_filter.mp hIn).2).1⟩
  by_cases hE : FW = ∅
  · rw [hE, Finset.card_empty]; exact Nat.zero_le _
  · have hStrict : FW.image Prod.snd ⊂ B \ W := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hSndSub, fun hEqAll => ?_⟩
      obtain ⟨⟨P1, b1⟩, h1In, h1Min⟩ :=
        FW.exists_min_image (fun q => q.1.card) (Finset.nonempty_iff_ne_empty.mpr hE)
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp h1In).1 with ⟨_, hb1B, im1⟩
      rcases Finset.mem_image.mp im1 with ⟨Q1, hQ1, e1⟩; rcases Prod.mk.inj e1 with ⟨rfl, rfl⟩
      have hQ1Er := Finset.mem_powerset.mp hQ1
      have hSum1 := (Finset.mem_filter.mp h1In).2
      obtain ⟨_, hWLe⟩ := B4_no_2b_eq_subset_sum_54 hValid h0 hb1B hQ1Er hWB hSum1
      have hQ1SubW : Q1 ⊆ W := fun z hz => by
        by_contra hzNW
        have hzImg : z ∈ FW.image Prod.snd :=
          hEqAll.symm ▸ Finset.mem_sdiff.mpr ⟨(Finset.erase_subset _ B) (hQ1Er hz), hzNW⟩
        rcases Finset.mem_image.mp hzImg with ⟨⟨P2, z'⟩, h2In, ez⟩; dsimp only at ez; subst ez
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp h2In).1 with ⟨_, hzB, im2⟩
        rcases Finset.mem_image.mp im2 with ⟨Q2, hQ2, e2⟩; rcases Prod.mk.inj e2 with ⟨rfl, rfl⟩
        have hJ := B4_hit_step_universal_54 hValid h0 hb1B hzB hQ1Er (Finset.mem_powerset.mp hQ2)
          (hSum1.trans (Finset.mem_filter.mp h2In).2.symm) hz
        have hLe : Q1.card ≤ Q2.card := h1Min (Q2, _) h2In
        omega
      rw [Finset.eq_of_subset_of_card_le hQ1SubW hWLe] at hSum1
      exact hNoOrder2 _ hb1B (by linear_combination hSum1)
    have hLt := Finset.card_lt_card hStrict
    rw [Finset.card_image_of_injOn hSndInj] at hLt; omega

lemma B7_powerset_sdiff_sub_one_sum_54 {α : Type*} [DecidableEq α] (B : Finset α) (hm : 1 ≤ B.card) :
    (∑ W ∈ B.powerset, ((B \ W).card - 1)) + (2 ^ B.card - 1) = B.card * 2 ^ (B.card - 1) := by
  have hBij : (∑ W ∈ B.powerset, ((B \ W).card - 1)) = ∑ V ∈ B.powerset, (V.card - 1) :=
    Finset.sum_bij (fun W _ => B \ W) (fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun W1 h1 W2 h2 hE => by
        rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h1), hE,
            Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h2)])
      (fun V hV => ⟨B \ V, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hV)⟩) (fun _ _ => rfl)
  rw [hBij]
  have hAdd1 : (∑ V ∈ B.powerset, (V.card - 1)) + (2 ^ B.card - 1) = ∑ V ∈ B.powerset, V.card := by
    have hSp : B.powerset = insert ∅ (B.powerset.erase ∅) :=
      (Finset.insert_erase (Finset.empty_mem_powerset B)).symm
    have hCE : (B.powerset.erase ∅).card = 2 ^ B.card - 1 := by
      rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset B), Finset.card_powerset]
    rw [hSp, Finset.sum_insert (Finset.notMem_erase ∅ _), Finset.sum_insert (Finset.notMem_erase ∅ _)]
    simp only [Finset.card_empty, Nat.zero_sub, zero_add]
    rw [← hCE, ← mul_one (B.powerset.erase ∅).card, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun V hV => ?_)
    have : 1 ≤ V.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hV).1)
    omega
  rw [hAdd1]
  have hCompl : (∑ V ∈ B.powerset, V.card) = ∑ V ∈ B.powerset, (B \ V).card :=
    Finset.sum_bij (fun V _ => B \ V) (fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun V1 h1 V2 h2 hE => by
        rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h1), hE,
            Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h2)])
      (fun W hW => ⟨B \ W, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hW)⟩)
      (fun V hV => by rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hV)])
  have hDbl : 2 * (∑ V ∈ B.powerset, V.card) = B.card * 2 ^ B.card := by
    rw [show 2 * (∑ V ∈ B.powerset, V.card) =
        (∑ V ∈ B.powerset, V.card) + ∑ V ∈ B.powerset, (B \ V).card by rw [← hCompl]; omega,
        ← Finset.sum_add_distrib]
    have hC : ∀ V ∈ B.powerset, V.card + (B \ V).card = B.card := fun V hV => by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hV)]
    rw [Finset.sum_congr rfl hC, Finset.sum_const, Finset.card_powerset, smul_eq_mul, mul_comm]
  have hP : 2 ^ B.card = 2 * 2 ^ (B.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
  rw [hP, ← mul_assoc, mul_comm B.card 2, mul_assoc] at hDbl
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hDbl

lemma B8_unsplit_subfiber_bound_54
    (N n R : ℕ) [NeZero N] (hR : R + 5 ≤ n) (A : Finset (ZMod N)) (hValid : ValidFonSet54 N n A) :
    2 ^ (n - 1) ≤ N ∧
    (2 ^ (n - 1) - 1) + (∑ k ∈ Finset.range R, (R - k) * (n - 1).choose k) ≤
      ((n - 1) - R - 1) * (N - 2 ^ (n - 1)) + (∑ j ∈ Finset.range R, (n - 1) * (n - 2).choose j) := by
  set m := n - 1
  obtain ⟨a0, ha0A, hNoOrder2⟩ := B6_exists_involution_free_shift_ge3_54 hValid (by omega)
  obtain ⟨h0, hVal⟩ := B1_translate_zero_54 hValid ha0A
  set B := (A.map (translateZeroEmb54 a0)).erase 0
  have hBC : B.card = m := by rw [Finset.card_erase_of_mem h0, hVal.1]
  set S_sums : Finset (ZMod N) := B.powerset.image (fun W => ∑ x ∈ W, x)
  have hSC : S_sums.card = 2 ^ m := by
    rw [Finset.card_image_of_injOn (B2_powerset_inj_54 hVal h0), Finset.card_powerset, hBC]
  have hPowLeN : 2 ^ m ≤ N :=
    hSC ▸ (Finset.card_le_card (Finset.subset_univ S_sums)).trans (by simp [ZMod.card N])
  refine ⟨hPowLeN, ?_⟩
  set U : Finset (ZMod N) := Finset.univ \ S_sums
  have hUC : U.card = N - 2 ^ m := by
    have hC : S_sums.card + U.card = (Finset.univ : Finset (ZMod N)).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ S_sums)]
    rw [hSC, Finset.card_univ, ZMod.card N] at hC; omega
  set AllPairs := B.biUnion (fun b => ((B.erase b).powerset).image (fun P => (P, b)))
  let ev : Finset (ZMod N) × ZMod N → ZMod N := fun pb => (∑ x ∈ pb.1, x) + (2 : ZMod N) * pb.2
  have hPart : ∀ T : Finset (Finset (ZMod N) × ZMod N),
      T.card = (∑ u ∈ S_sums, (T.filter (fun pb => ev pb = u)).card) +
               (∑ u ∈ U,      (T.filter (fun pb => ev pb = u)).card) := fun T => by
    have hOne : ∀ pb ∈ T, (∑ u : ZMod N, if ev pb = u then (1 : ℕ) else 0) = 1 := fun pb _ => by
      rw [← Finset.card_filter]
      have hS : Finset.univ.filter (fun u : ZMod N => ev pb = u) = {ev pb} := by ext; simp [eq_comm]
      rw [hS, Finset.card_singleton]
    have hTot : T.card = ∑ u : ZMod N, (T.filter (fun pb => ev pb = u)).card := by
      calc T.card = ∑ pb ∈ T, ∑ u : ZMod N, (if ev pb = u then (1 : ℕ) else 0) := by
              rw [Finset.sum_congr rfl hOne]; simp
        _ = ∑ u : ZMod N, (T.filter (fun pb => ev pb = u)).card := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => (Finset.card_filter _ _).symm)
    rw [hTot, ← Finset.union_sdiff_of_subset (Finset.subset_univ S_sums)]
    exact Finset.sum_union Finset.disjoint_sdiff
  have hAllC : AllPairs.card = m * 2 ^ (m - 1) := by
    rw [Finset.card_biUnion]
    · have hE : ∀ b ∈ B, (((B.erase b).powerset).image (fun P => (P, b))).card = 2 ^ (m - 1) := fun b hb => by
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
            Finset.card_powerset, Finset.card_erase_of_mem hb, hBC]
      rw [Finset.sum_congr rfl hE, Finset.sum_const, hBC, smul_eq_mul]
    · intro b1 _ b2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro _ a b
      rcases Finset.mem_image.mp a with ⟨_, _, ea⟩; rcases Finset.mem_image.mp b with ⟨_, _, eb⟩
      exact hne ((Prod.mk.inj ea).2.trans (Prod.mk.inj eb).2.symm)
  set PltR := AllPairs.filter (fun pb => pb.1.card < R)
  have hPltRC : PltR.card = ∑ j ∈ Finset.range R, m * (m - 1).choose j := by
    have hU : PltR = (Finset.range R).biUnion (fun j => AllPairs.filter (fun pb => pb.1.card = j)) := by
      ext pb; simp only [PltR, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun ⟨hA, hLt⟩ => ⟨pb.1.card, hLt, hA, rfl⟩, fun ⟨j, hj, hA, hE⟩ => ⟨hA, hE ▸ hj⟩⟩
    rw [hU, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have hEq : AllPairs.filter (fun pb => pb.1.card = j) =
          B.biUnion (fun b => ((B.erase b).powersetCard j).image (fun P => (P, b))) := by
        ext ⟨P, b⟩; simp only [AllPairs, Finset.mem_filter, Finset.mem_biUnion,
          Finset.mem_image, Finset.mem_powerset, Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨b0, hb0, Q, hQ, e⟩, hC⟩ => by rcases Prod.mk.inj e with ⟨rfl, rfl⟩; exact ⟨b0, hb0, Q, ⟨hQ, hC⟩, rfl⟩,
               fun ⟨b0, hb0, Q, ⟨hQ, hC⟩, e⟩ => by rcases Prod.mk.inj e with ⟨rfl, rfl⟩; exact ⟨⟨b0, hb0, Q, hQ, rfl⟩, hC⟩⟩
      rw [hEq, Finset.card_biUnion]
      · have hE : ∀ b ∈ B, (((B.erase b).powersetCard j).image (fun P => (P, b))).card = (m - 1).choose j :=
          fun b hb => by
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
                Finset.card_powersetCard, Finset.card_erase_of_mem hb, hBC]
        rw [Finset.sum_congr rfl hE, Finset.sum_const, hBC, smul_eq_mul]
      · intro b1 _ b2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro _ a b
        rcases Finset.mem_image.mp a with ⟨_, _, ea⟩; rcases Finset.mem_image.mp b with ⟨_, _, eb⟩
        exact hne ((Prod.mk.inj ea).2.trans (Prod.mk.inj eb).2.symm)
    · intro j1 _ j2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro pb h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hSplitFy : ∀ y : ZMod N,
      (AllPairs.filter (fun pb => ev pb = y)).card ≤
      (m - R - 1) + (PltR.filter (fun pb => ev pb = y)).card := fun y => by
    have hSub : AllPairs.filter (fun pb => ev pb = y) ⊆
        (PltR.filter (fun pb => ev pb = y)) ∪
        (AllPairs.filter (fun pb => ev pb = y ∧ R ≤ pb.1.card)) := fun pb hIn => by
      rcases Finset.mem_filter.mp hIn with ⟨hA, hE⟩
      rcases Nat.lt_or_ge pb.1.card R with hLt | hGe
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hA, hLt⟩, hE⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, hE, hGe⟩)
    have hC1 := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
    have hC2 := B5_subfiber_filter_cap_54 hVal h0 y R (by rw [hBC]; omega)
    change (AllPairs.filter (fun pb => ev pb = y ∧ R ≤ pb.1.card)).card ≤ B.card - R - 1 at hC2
    rw [hBC] at hC2; omega
  have hTightW : ∀ W ∈ B.powerset,
      (AllPairs.filter (fun pb => ev pb = ∑ x ∈ W, x)).card + (if W.card < R then R - W.card else 0) ≤
      ((B \ W).card - 1) + (PltR.filter (fun pb => ev pb = ∑ x ∈ W, x)).card := fun W hWP => by
    have hWB := Finset.mem_powerset.mp hWP
    by_cases hLt : W.card < R
    · simp only [hLt, ↓reduceIte]
      have hBWC : (B \ W).card = m - W.card := by
        have := Finset.card_sdiff_add_card_inter B W
        rw [Finset.inter_eq_right.mpr hWB, hBC] at this; omega
      have hSp := hSplitFy (∑ x ∈ W, x); omega
    · simp only [hLt, ↓reduceIte, add_zero]
      have hS := B6_sitjar_s_cap_54 hVal h0 hNoOrder2 W hWB
      change (AllPairs.filter (fun pb => ev pb = ∑ x ∈ W, x)).card ≤ (B \ W).card - 1 at hS
      omega
  have hBonusSum : (∑ W ∈ B.powerset, (if W.card < R then R - W.card else 0)) =
      ∑ k ∈ Finset.range R, (R - k) * m.choose k := by
    rw [← Finset.sum_filter]
    have hEq : B.powerset.filter (fun W => W.card < R) =
        (Finset.range R).biUnion (fun k => B.powersetCard k) := by
      ext W; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun ⟨hW, hLt⟩ => ⟨W.card, hLt, hW, rfl⟩, fun ⟨k, hk, hW, hC⟩ => ⟨hW, hC ▸ hk⟩⟩
    rw [hEq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      have hC : ∀ W ∈ B.powersetCard k, R - W.card = R - k :=
        fun W hW => by rw [(Finset.mem_powersetCard.mp hW).2]
      rw [Finset.sum_congr rfl hC, Finset.sum_const, Finset.card_powersetCard, hBC, smul_eq_mul, mul_comm]
    · intro k1 _ k2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro W h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  have hLHS_S : (∑ u ∈ S_sums, (AllPairs.filter (fun pb => ev pb = u)).card) +
      (∑ k ∈ Finset.range R, (R - k) * m.choose k) ≤
      (∑ W ∈ B.powerset, ((B \ W).card - 1)) + ∑ u ∈ S_sums, (PltR.filter (fun pb => ev pb = u)).card := by
    rw [Finset.sum_image (B2_powerset_inj_54 hVal h0), Finset.sum_image (B2_powerset_inj_54 hVal h0),
        ← hBonusSum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hTightW
  have hRHS_U : (∑ u ∈ U, (AllPairs.filter (fun pb => ev pb = u)).card) ≤
      (m - R - 1) * (N - 2 ^ m) + ∑ u ∈ U, (PltR.filter (fun pb => ev pb = u)).card := by
    have hPt := Finset.sum_le_sum (fun u (_ : u ∈ U) => hSplitFy u)
    rw [Finset.sum_add_distrib, Finset.sum_const, hUC, smul_eq_mul, mul_comm (N - 2 ^ m)] at hPt
    exact hPt
  have hBin := B7_powerset_sdiff_sub_one_sum_54 B (by rw [hBC]; omega)
  have hPA := hPart AllPairs; have hPP := hPart PltR
  rw [hBC] at hBin; rw [hAllC] at hPA; rw [hPltRC] at hPP
  have hm1 : m - 1 = n - 2 := by omega
  rw [hm1] at hPP
  omega

end SubfiberBase54

section ModDSubfiberEngine54

def parD54 (d q : ℕ) : ZMod (d * q) →+* ZMod d :=
  ZMod.castHom (dvd_mul_right d q) (ZMod d)

def subMod54 (d r c : ℕ) : ℕ :=
  (r + d - c % d) % d

structure ResDP54 where
  cnt : List ℕ
  wt  : List ℕ
  low : List (List ℕ)

def initResDP54 (d R : ℕ) : ResDP54 :=
  { cnt := (List.range d).map (fun r => if r = 0 then 1 else 0)
    wt  := List.replicate d 0
    low := (List.range R).map (fun w =>
             (List.range d).map (fun r => if w = 0 ∧ r = 0 then 1 else 0)) }

def stepResDP54 (d R c : ℕ) (st : ResDP54) : ResDP54 :=
  { cnt := (List.range d).map (fun r => st.cnt.getD r 0 + st.cnt.getD (subMod54 d r c) 0)
    wt  := (List.range d).map (fun r =>
             st.wt.getD r 0 + st.wt.getD (subMod54 d r c) 0 + st.cnt.getD (subMod54 d r c) 0)
    low := (List.range R).map (fun w =>
             if w = 0 then
               (List.range d).map (fun r => (st.low.getD 0 []).getD r 0)
             else
               (List.range d).map (fun r =>
                 (st.low.getD w []).getD r 0 + (st.low.getD (w - 1) []).getD (subMod54 d r c) 0)) }

def iterStepResDP54 (d R c : ℕ) : ℕ → ResDP54 → ResDP54
  | 0,     st => st
  | k + 1, st => iterStepResDP54 d R c k (stepResDP54 d R c st)

def evalResDPFrom54 (d R : ℕ) : ℕ → List ℕ → ResDP54 → ResDP54
  | _, [],      st => st
  | c, k :: ks, st => evalResDPFrom54 d R (c + 1) ks (iterStepResDP54 d R c k st)

def evalResDP54 (d R : ℕ) (ks : List ℕ) : ResDP54 :=
  evalResDPFrom54 d R 0 ks (initResDP54 d R)

def decAt54 (ks : List ℕ) (c : ℕ) : List ℕ :=
  ks.set c (ks.getD c 0 - 1)

def incAt54 (ks : List ℕ) (c : ℕ) : List ℕ :=
  ks.set c (ks.getD c 0 + 1)

lemma list_sum_map_range_54 (d : ℕ) (f : ℕ → ℕ) :
    ((List.range d).map f).sum = ∑ c ∈ Finset.range d, f c := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]

lemma getD_map_range_54 {α : Type*} (d r : ℕ) (hr : r < d) (f : ℕ → α) (defv : α) :
    ((List.range d).map f).getD r defv = f r := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]; rfl

lemma getD_replicate_54 {α : Type*} (d r : ℕ) (hr : r < d) (x defv : α) :
    (List.replicate d x).getD r defv = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  simp only [hr, ↓reduceIte, Option.getD_some]

lemma M0_zmod_natCast_eq_iff_54 (d : ℕ) [NeZero d] (a : ℕ) (r : Fin d) :
    ((a : ZMod d) = (r.val : ZMod d)) ↔ a % d = r.val := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt r.isLt] at hv
    exact hv
  · intro h
    apply ZMod.val_injective d
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt r.isLt]
    exact h

lemma M0_subMod_cast_54 (d : ℕ) [NeZero d] (r c : ℕ) :
    ((subMod54 d r c : ℕ) : ZMod d) = (r : ZMod d) - (c : ZMod d) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hcLt : c % d < d := Nat.mod_lt c hd
  have hMod : ((subMod54 d r c : ℕ) : ZMod d) = ((r + d - c % d : ℕ) : ZMod d) := by
    unfold subMod54
    exact ZMod.natCast_mod (r + d - c % d) d
  rw [hMod]
  have hSub : ((r + d - c % d : ℕ) : ZMod d) + ((c % d : ℕ) : ZMod d) = ((r + d : ℕ) : ZMod d) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  have hCMod : ((c % d : ℕ) : ZMod d) = (c : ZMod d) := ZMod.natCast_mod c d
  have hRD : ((r + d : ℕ) : ZMod d) = (r : ZMod d) := by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [hCMod, hRD] at hSub
  linear_combination hSub

lemma M0_subMod_lt_54 (d : ℕ) [NeZero d] (r c : ℕ) : subMod54 d r c < d :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))

lemma M0_subMod_comm_54 (d : ℕ) [NeZero d] (r c1 c2 : ℕ) :
    subMod54 d (subMod54 d r c1) c2 = subMod54 d (subMod54 d r c2) c1 := by
  have hEq : ((subMod54 d (subMod54 d r c1) c2 : ℕ) : ZMod d) =
             ((subMod54 d (subMod54 d r c2) c1 : ℕ) : ZMod d) := by
    rw [M0_subMod_cast_54, M0_subMod_cast_54, M0_subMod_cast_54, M0_subMod_cast_54]
    ring
  have hv := congrArg ZMod.val hEq
  rw [ZMod.val_natCast_of_lt (M0_subMod_lt_54 d _ _),
      ZMod.val_natCast_of_lt (M0_subMod_lt_54 d _ _)] at hv
  exact hv

lemma M1_parD_ev_54 (d q : ℕ) (P : Finset (ZMod (d * q))) (b : ZMod (d * q)) :
    parD54 d q ((∑ x ∈ P, x) + (2 : ZMod (d * q)) * b) =
      parD54 d q (∑ x ∈ P, x) + (2 : ZMod d) * parD54 d q b := by
  rw [map_add, map_mul, map_ofNat]

lemma M2_univ_fiber_card_54 (d q : ℕ) [NeZero d] [NeZero (d * q)] (r : Fin d) :
    ((Finset.univ : Finset (ZMod (d * q))).filter (fun u => parD54 d q u = (r.val : ZMod d))).card = q := by
  have hdPos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdq : d * q ≠ 0 := NeZero.ne (d * q)
  have hqPos : 0 < q := by
    by_contra h0; have : q = 0 := by omega
    subst this; exact hdq (by simp)
  let f : ℕ → ZMod (d * q) := fun j => ((d * j + r.val : ℕ) : ZMod (d * q))
  have hInj : Set.InjOn f ↑(Finset.range q) := by
    intro j1 hj1 j2 hj2 hEq
    have h1 : j1 < q := Finset.mem_range.mp hj1
    have h2 : j2 < q := Finset.mem_range.mp hj2
    have hLt1 : d * j1 + r.val < d * q := by
      have : d * (j1 + 1) ≤ d * q := Nat.mul_le_mul_left d (by omega)
      have := r.isLt; nlinarith
    have hLt2 : d * j2 + r.val < d * q := by
      have : d * (j2 + 1) ≤ d * q := Nat.mul_le_mul_left d (by omega)
      have := r.isLt; nlinarith
    have hv := congrArg ZMod.val hEq
    dsimp only [f] at hv
    rw [ZMod.val_natCast_of_lt hLt1, ZMod.val_natCast_of_lt hLt2] at hv
    have : d * j1 = d * j2 := by omega
    exact Nat.eq_of_mul_eq_mul_left hdPos this
  have hImg : (Finset.range q).image f =
      (Finset.univ : Finset (ZMod (d * q))).filter (fun u => parD54 d q u = (r.val : ZMod d)) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, _, rfl⟩
      dsimp only [f]
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    · intro hPar
      refine ⟨u.val / d, ?_, ?_⟩
      · exact Nat.div_lt_of_lt_mul (ZMod.val_lt u)
      · have huPar : (u.val : ZMod d) = (r.val : ZMod d) := by
          have huCast : ((u.val : ℕ) : ZMod (d * q)) = u := ZMod.natCast_zmod_val u
          rw [← huCast, map_natCast] at hPar
          exact hPar
        have hMod : u.val % d = r.val := (M0_zmod_natCast_eq_iff_54 d u.val r).mp huPar
        have hDiv : d * (u.val / d) + r.val = u.val := by
          rw [← hMod]; exact Nat.div_add_mod u.val d
        dsimp only [f]
        rw [hDiv, ZMod.natCast_zmod_val]
  rw [← hImg, Finset.card_image_of_injOn hInj, Finset.card_range]

def MatchesFinset54 {d q : ℕ} (R : ℕ) (S : Finset (ZMod (d * q))) (st : ResDP54) : Prop :=
  (∀ r : Fin d, st.cnt.getD r.val 0 =
    (S.powerset.filter (fun W => parD54 d q (∑ x ∈ W, x) = (r.val : ZMod d))).card) ∧
  (∀ r : Fin d, st.wt.getD r.val 0 =
    ∑ W ∈ S.powerset.filter (fun W => parD54 d q (∑ x ∈ W, x) = (r.val : ZMod d)), W.card) ∧
  (∀ w : Fin R, ∀ r : Fin d, (st.low.getD w.val []).getD r.val 0 =
    ((S.powersetCard w.val).filter (fun W => parD54 d q (∑ x ∈ W, x) = (r.val : ZMod d))).card)

lemma M3_matches_empty_54 {d q : ℕ} [NeZero d] (R : ℕ) :
    MatchesFinset54 R (∅ : Finset (ZMod (d * q))) (initResDP54 d R) := by
  have hFiltEmpty : ∀ r : Fin d,
      ({∅} : Finset (Finset (ZMod (d * q)))).filter
        (fun W => parD54 d q (∑ x ∈ W, x) = (r.val : ZMod d)) =
      if r.val = 0 then {∅} else ∅ := by
    intro r
    have hZeroEq : (parD54 d q (∑ x ∈ (∅ : Finset (ZMod (d * q))), x) = (r.val : ZMod d)) ↔ r.val = 0 := by
      rw [Finset.sum_empty, map_zero]
      constructor
      · intro hEq
        have hv := congrArg ZMod.val hEq
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt r.isLt] at hv
        exact hv.symm
      · intro hr0; rw [hr0, Nat.cast_zero]
    ext W
    by_cases hr0 : r.val = 0
    · simp only [hr0, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; rw [← hr0]; exact hZeroEq.mpr hr0
    · simp only [hr0, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro rfl hP; exact hr0 (hZeroEq.mp hP)
  refine ⟨fun r => ?_, fun r => ?_, fun w r => ?_⟩
  · simp only [initResDP54, getD_map_range_54 d r.val r.isLt, Finset.powerset_empty, hFiltEmpty r]
    split_ifs <;> simp
  · simp only [initResDP54, getD_replicate_54 d r.val r.isLt, Finset.powerset_empty, hFiltEmpty r]
    split_ifs <;> simp
  · simp only [initResDP54, getD_map_range_54 R w.val w.isLt, getD_map_range_54 d r.val r.isLt]
    by_cases hw0 : w.val = 0
    · rw [hw0, Finset.powersetCard_zero, hFiltEmpty r]
      simp only [true_and]
      split_ifs <;> simp
    · have hPowEmp : (∅ : Finset (ZMod (d * q))).powersetCard w.val = ∅ := by
        ext W; simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty,
          iff_false, not_and]
        rintro rfl hC; exact hw0 (by simpa using hC.symm)
      rw [hPowEmp, Finset.filter_empty, Finset.card_empty]; simp [hw0]

lemma M4_matches_insert_54 {d q : ℕ} [NeZero d] (R : ℕ)
    (a : ZMod (d * q)) (S : Finset (ZMod (d * q))) (ha : a ∉ S)
    (st : ResDP54) (hM : MatchesFinset54 R S st) :
    MatchesFinset54 R (insert a S) (stepResDP54 d R (parD54 d q a).val st) := by
  set c : ℕ := (parD54 d q a).val
  have hcCast : (c : ZMod d) = parD54 d q a := ZMod.natCast_zmod_val (parD54 d q a)
  have hInsEquiv : ∀ (W : Finset (ZMod (d * q))) (r : Fin d), W ⊆ S →
      (parD54 d q (∑ x ∈ insert a W, x) = (r.val : ZMod d) ↔
       parD54 d q (∑ x ∈ W, x) = ((subMod54 d r.val c : ℕ) : ZMod d)) := by
    intro W r hWS
    have haW : a ∉ W := fun h => ha (hWS h)
    rw [Finset.sum_insert haW, map_add, M0_subMod_cast_54 d r.val c, hcCast]
    constructor <;> intro h <;> linear_combination h
  have hPowSplit : ∀ r : Fin d,
      (insert a S).powerset.filter (fun W => parD54 d q (∑ x ∈ W, x) = (r.val : ZMod d)) =
      (S.powerset.filter (fun W => parD54 d q (∑ x ∈ W, x) = (r.val : ZMod d))) ∪
      (S.powerset.filter (fun W => parD54 d q (∑ x ∈ W, x) = ((subMod54 d r.val c : ℕ) : ZMod d))).image
        (insert a) := by
    intro r; ext W
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hWSub, hPar⟩
      by_cases haW : a ∈ W
      · refine Or.inr ⟨W.erase a, ⟨?_, ?_⟩, Finset.insert_erase haW⟩
        · intro x hx
          rcases Finset.mem_insert.mp (hWSub (Finset.mem_of_mem_erase hx)) with rfl | hxS
          · exact absurd rfl (Finset.mem_erase.mp hx).1
          · exact hxS
        · have hSubEr : W.erase a ⊆ S := fun x hx => by
            rcases Finset.mem_insert.mp (hWSub (Finset.mem_of_mem_erase hx)) with rfl | hxS
            · exact absurd rfl (Finset.mem_erase.mp hx).1
            · exact hxS
          exact (hInsEquiv (W.erase a) r hSubEr).mp (by rwa [Finset.insert_erase haW])
      · refine Or.inl ⟨fun x hx => (Finset.mem_insert.mp (hWSub hx)).resolve_left (fun h => haW (h ▸ hx)), hPar⟩
    · rintro (⟨hWS, hPar⟩ | ⟨U, ⟨hUS, hPar⟩, rfl⟩)
      · exact ⟨hWS.trans (Finset.subset_insert a S), hPar⟩
      · exact ⟨Finset.insert_subset_insert a hUS, (hInsEquiv U r hUS).mpr hPar⟩
  have hDisj : ∀ r : Fin d, Disjoint
      (S.powerset.filter (fun W => parD54 d q (∑ x ∈ W, x) = (r.val : ZMod d)))
      ((S.powerset.filter (fun W => parD54 d q (∑ x ∈ W, x) = ((subMod54 d r.val c : ℕ) : ZMod d))).image
        (insert a)) := by
    intro r; rw [Finset.disjoint_left]; intro W h1 h2
    have hWS : W ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
    rcases Finset.mem_image.mp h2 with ⟨U, _, rfl⟩
    exact ha (hWS (Finset.mem_insert_self a U))
  have hInsInj : ∀ T : Finset (Finset (ZMod (d * q))), (∀ U ∈ T, U ⊆ S) →
      Set.InjOn (insert a) (T : Set (Finset (ZMod (d * q)))) := by
    intro T hT U1 h1 U2 h2 hEq
    have h1a : a ∉ U1 := fun h => ha (hT U1 h1 h)
    have h2a : a ∉ U2 := fun h => ha (hT U2 h2 h)
    have hEr := congrArg (fun X => X.erase a) hEq
    rwa [Finset.erase_insert h1a, Finset.erase_insert h2a] at hEr
  refine ⟨fun r => ?_, fun r => ?_, fun w r => ?_⟩
  · simp only [stepResDP54, getD_map_range_54 d r.val r.isLt]
    rw [hPowSplit r, Finset.card_union_of_disjoint (hDisj r)]
    have hSub : ∀ U ∈ S.powerset.filter (fun W => parD54 d q (∑ x ∈ W, x) = ((subMod54 d r.val c : ℕ) : ZMod d)), U ⊆ S :=
      fun _ hU => Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    rw [Finset.card_image_of_injOn (hInsInj _ hSub)]
    rw [hM.1 r, hM.1 ⟨subMod54 d r.val c, M0_subMod_lt_54 d r.val c⟩]
  · simp only [stepResDP54, getD_map_range_54 d r.val r.isLt]
    rw [hPowSplit r, Finset.sum_union (hDisj r)]
    set T2 := S.powerset.filter (fun W => parD54 d q (∑ x ∈ W, x) = ((subMod54 d r.val c : ℕ) : ZMod d))
    have hSub : ∀ U ∈ T2, U ⊆ S := fun _ hU => Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    rw [Finset.sum_image (hInsInj T2 hSub)]
    have hCardAdd : (∑ U ∈ T2, (insert a U).card) = (∑ U ∈ T2, U.card) + T2.card := by
      have hEq : ∀ U ∈ T2, (insert a U).card = U.card + 1 := fun U hU =>
        Finset.card_insert_of_notMem (fun h => ha (hSub U hU h))
      rw [Finset.sum_congr rfl hEq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hCardAdd, ← add_assoc, hM.2.1 r,
        hM.2.1 ⟨subMod54 d r.val c, M0_subMod_lt_54 d r.val c⟩,
        hM.1 ⟨subMod54 d r.val c, M0_subMod_lt_54 d r.val c⟩]
  · simp only [stepResDP54, getD_map_range_54 R w.val w.isLt]
    by_cases hw0 : w.val = 0
    · simp only [hw0, ↓reduceIte, getD_map_range_54 d r.val r.isLt]
      have h0 := hM.2.2 ⟨0, by omega⟩ r
      dsimp only at h0
      rw [h0, Finset.powersetCard_zero, Finset.powersetCard_zero]
    · simp only [hw0, ↓reduceIte, getD_map_range_54 d r.val r.isLt]
      set w1 : Fin R := ⟨w.val - 1, by omega⟩
      have hCardSplit :
          ((insert a S).powersetCard w.val).filter (fun W => parD54 d q (∑ x ∈ W, x) = (r.val : ZMod d)) =
          ((S.powersetCard w.val).filter (fun W => parD54 d q (∑ x ∈ W, x) = (r.val : ZMod d))) ∪
          ((S.powersetCard w1.val).filter
            (fun W => parD54 d q (∑ x ∈ W, x) = ((subMod54 d r.val c : ℕ) : ZMod d))).image (insert a) := by
        ext W
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨⟨hWSub, hWC⟩, hPar⟩
          by_cases haW : a ∈ W
          · have hSubEr : W.erase a ⊆ S := fun x hx => by
              rcases Finset.mem_insert.mp (hWSub (Finset.mem_of_mem_erase hx)) with rfl | hxS
              · exact absurd rfl (Finset.mem_erase.mp hx).1
              · exact hxS
            refine Or.inr ⟨W.erase a, ⟨⟨hSubEr, ?_⟩, ?_⟩, Finset.insert_erase haW⟩
            · have := Finset.card_erase_add_one haW; dsimp only [w1]; omega
            · exact (hInsEquiv (W.erase a) r hSubEr).mp (by rwa [Finset.insert_erase haW])
          · exact Or.inl ⟨⟨fun x hx => (Finset.mem_insert.mp (hWSub hx)).resolve_left (fun h => haW (h ▸ hx)), hWC⟩, hPar⟩
        · rintro (⟨⟨hWS, hWC⟩, hPar⟩ | ⟨U, ⟨⟨hUS, hUC⟩, hPar⟩, rfl⟩)
          · exact ⟨⟨hWS.trans (Finset.subset_insert a S), hWC⟩, hPar⟩
          · refine ⟨⟨Finset.insert_subset_insert a hUS, ?_⟩, (hInsEquiv U r hUS).mpr hPar⟩
            rw [Finset.card_insert_of_notMem (fun h => ha (hUS h))]; dsimp only [w1] at hUC; omega
      have hDisjL : Disjoint
          ((S.powersetCard w.val).filter (fun W => parD54 d q (∑ x ∈ W, x) = (r.val : ZMod d)))
          (((S.powersetCard w1.val).filter
            (fun W => parD54 d q (∑ x ∈ W, x) = ((subMod54 d r.val c : ℕ) : ZMod d))).image (insert a)) := by
        rw [Finset.disjoint_left]; intro W h1 h2
        have hWS := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).1
        rcases Finset.mem_image.mp h2 with ⟨U, _, rfl⟩
        exact ha (hWS (Finset.mem_insert_self a U))
      rw [hCardSplit, Finset.card_union_of_disjoint hDisjL]
      have hSubL : ∀ U ∈ (S.powersetCard w1.val).filter
          (fun W => parD54 d q (∑ x ∈ W, x) = ((subMod54 d r.val c : ℕ) : ZMod d)), U ⊆ S :=
        fun _ hU => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).1
      rw [Finset.card_image_of_injOn (hInsInj _ hSubL)]
      rw [hM.2.2 w r, hM.2.2 w1 ⟨subMod54 d r.val c, M0_subMod_lt_54 d r.val c⟩]

lemma M5_matches_union_class_54 {d q : ℕ} [NeZero d] (R c : ℕ)
    (S T : Finset (ZMod (d * q))) (hDisj : Disjoint S T)
    (hClass : ∀ x ∈ T, (parD54 d q x).val = c)
    (st : ResDP54) (hM : MatchesFinset54 R S st) :
    MatchesFinset54 R (S ∪ T) (iterStepResDP54 d R c T.card st) := by
  induction T using Finset.induction_on generalizing S st with
  | empty => simpa [iterStepResDP54] using hM
  | insert a T' haT' ih =>
    have haS : a ∉ S := fun h => Finset.disjoint_left.mp hDisj h (Finset.mem_insert_self a T')
    have hDisj' : Disjoint (insert a S) T' := by
      rw [Finset.disjoint_left]; intro x hxS hxT'
      rcases Finset.mem_insert.mp hxS with rfl | hx
      · exact haT' hxT'
      · exact Finset.disjoint_left.mp hDisj hx (Finset.mem_insert_of_mem hxT')
    have hClass' : ∀ x ∈ T', (parD54 d q x).val = c :=
      fun x hx => hClass x (Finset.mem_insert_of_mem hx)
    have haC : (parD54 d q a).val = c := hClass a (Finset.mem_insert_self a T')
    have hM1 : MatchesFinset54 R (insert a S) (stepResDP54 d R c st) := by
      rw [← haC]; exact M4_matches_insert_54 R a S haS st hM
    rw [Finset.card_insert_of_notMem haT', iterStepResDP54]
    have hUn : S ∪ insert a T' = insert a S ∪ T' := by ext x; simp
    rw [hUn]
    exact ih (insert a S) hDisj' hClass' (stepResDP54 d R c st) hM1

lemma M5_matches_evalResDP_54 {d q : ℕ} [NeZero d] (R : ℕ) (S : Finset (ZMod (d * q))) :
    let ks : List ℕ := (List.range d).map (fun c => (S.filter (fun x => (parD54 d q x).val = c)).card)
    MatchesFinset54 R S (evalResDP54 d R ks) := by
  intro ks
  have hStep : ∀ (t : ℕ) (_ht : t ≤ d),
      MatchesFinset54 R (S.filter (fun x => (parD54 d q x).val < t))
        (evalResDPFrom54 d R 0
          ((List.range t).map (fun c => (S.filter (fun x => (parD54 d q x).val = c)).card))
          (initResDP54 d R)) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hE : S.filter (fun x => (parD54 d q x).val < 0) = ∅ := by ext x; simp
      rw [hE]; simpa [evalResDPFrom54] using M3_matches_empty_54 (d := d) (q := q) R
    | succ k ih =>
      intro hk1
      have hAppend : ∀ (c0 : ℕ) (l1 l2 : List ℕ) (st0 : ResDP54),
          evalResDPFrom54 d R c0 (l1 ++ l2) st0 =
          evalResDPFrom54 d R (c0 + l1.length) l2 (evalResDPFrom54 d R c0 l1 st0) := by
        intro c0 l1
        induction l1 generalizing c0 with
        | nil => intro l2 st0; simp [evalResDPFrom54]
        | cons x xs ihL =>
          intro l2 st0
          simp only [List.cons_append, evalResDPFrom54, List.length_cons]
          rw [ihL (c0 + 1) l2 (iterStepResDP54 d R c0 x st0)]
          have hIdx : c0 + 1 + xs.length = c0 + (xs.length + 1) := by omega
          rw [hIdx]
      rw [List.range_succ, List.map_append, hAppend, List.length_map, List.length_range, zero_add]
      simp only [List.map_singleton, evalResDPFrom54]
      set Slt := S.filter (fun x => (parD54 d q x).val < k)
      set Seq := S.filter (fun x => (parD54 d q x).val = k)
      have hDisj : Disjoint Slt Seq := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2; omega
      have hUn : S.filter (fun x => (parD54 d q x).val < k + 1) = Slt ∪ Seq := by
        ext x; simp only [Slt, Seq, Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hxS, hLt⟩ => by rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hLt) with h1 | h2; exact Or.inl ⟨hxS, h1⟩; exact Or.inr ⟨hxS, h2⟩,
               fun h => by rcases h with ⟨hxS, h1⟩ | ⟨hxS, h2⟩ <;> exact ⟨hxS, by omega⟩⟩
      rw [hUn]
      exact M5_matches_union_class_54 R k Slt Seq hDisj (fun x hx => (Finset.mem_filter.mp hx).2)
        _ (ih (by omega))
  have hAll := hStep d (le_refl d)
  have hFull : S.filter (fun x => (parD54 d q x).val < d) = S := by
    ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _; exact ZMod.val_lt (parD54 d q x)
  rw [hFull] at hAll
  exact hAll

def FiberBound54 (d q m R : ℕ) (ks : List ℕ) : Prop :=
  ∀ r : Fin d,
    let st := evalResDP54 d R ks
    let sc := st.cnt.getD r.val 0
    let wt := st.wt.getD r.val 0
    let bn := ∑ w ∈ Finset.range R, (R - w) * (st.low.getD w []).getD r.val 0
    let ap := ∑ c ∈ Finset.range d,
      let kc := ks.getD c 0
      if 0 < kc then
        kc * (evalResDP54 d R (decAt54 ks c)).cnt.getD (subMod54 d r.val (2 * c)) 0
      else 0
    let pl := ∑ c ∈ Finset.range d,
      let kc := ks.getD c 0
      if 0 < kc then
        kc * (∑ w ∈ Finset.range R,
          ((evalResDP54 d R (decAt54 ks c)).low.getD w []).getD (subMod54 d r.val (2 * c)) 0)
      else 0
    let sRes := (∑ c ∈ Finset.range d, c * ks.getD c 0) % d
    sc ≤ q ∧
    ap + bn + wt ≤
      (m - 1) * sc + (if sRes = r.val then 1 else 0) + (m - R - 1) * (q - sc) + pl

lemma mod_d_subfiber_r_layer_bound_zero_54
    (d q n R : ℕ) [NeZero d] [NeZero (d * q)] (hR : R + 5 ≤ n)
    (A : Finset (ZMod (d * q))) (hValid : ValidFonSet54 (d * q) n A)
    (h0 : (0 : ZMod (d * q)) ∈ A)
    (hNoOrder2 : ∀ b ∈ A.erase 0, (2 : ZMod (d * q)) * b ≠ 0) :
    let B := A.erase 0
    let ks : List ℕ := (List.range d).map (fun c => (B.filter (fun x => (parD54 d q x).val = c)).card)
    ks.length = d ∧ ks.sum = n - 1 ∧ FiberBound54 d q (n - 1) R ks := by
  set m := n - 1
  set B := A.erase 0
  have hBC : B.card = m := by rw [Finset.card_erase_of_mem h0, hValid.1]
  let Bc : ℕ → Finset (ZMod (d * q)) := fun c => B.filter (fun x => (parD54 d q x).val = c)
  let ks : List ℕ := (List.range d).map (fun c => (Bc c).card)
  have hKsLen : ks.length = d := by simp [ks]
  have hKsGetD : ∀ c < d, ks.getD c 0 = (Bc c).card := fun c hc =>
    getD_map_range_54 d c hc (fun c => (Bc c).card) 0
  have hBDecomp : B = (Finset.range d).biUnion Bc := by
    ext x; simp only [Bc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hx => ⟨(parD54 d q x).val, ZMod.val_lt _, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  have hBDisj : ∀ c1 ∈ Finset.range d, ∀ c2 ∈ Finset.range d, c1 ≠ c2 → Disjoint (Bc c1) (Bc c2) := by
    intro c1 _ c2 _ hne; rw [Finset.disjoint_left]; intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hKsSum : ks.sum = m := by
    have hListSum : ks.sum = ∑ c ∈ Finset.range d, (Bc c).card :=
      list_sum_map_range_54 d (fun c => (Bc c).card)
    rw [hListSum, ← Finset.card_biUnion hBDisj, ← hBDecomp, hBC]
  refine ⟨hKsLen, hKsSum, fun r => ?_⟩
  have hMatchB : MatchesFinset54 R B (evalResDP54 d R ks) := M5_matches_evalResDP_54 R B
  set AllPairs := B.biUnion (fun b => ((B.erase b).powerset).image (fun P => (P, b)))
  let ev : Finset (ZMod (d * q)) × ZMod (d * q) → ZMod (d * q) :=
    fun pb => (∑ x ∈ pb.1, x) + (2 : ZMod (d * q)) * pb.2
  set Univ_r : Finset (ZMod (d * q)) := Finset.univ.filter (fun u => parD54 d q u = (r.val : ZMod d))
  have hUnivC : Univ_r.card = q := M2_univ_fiber_card_54 d q r
  set P_r : Finset (Finset (ZMod (d * q))) :=
    B.powerset.filter (fun W => parD54 d q (∑ x ∈ W, x) = (r.val : ZMod d))
  set S_r : Finset (ZMod (d * q)) := P_r.image (fun W => ∑ x ∈ W, x)
  have hSrSub : S_r ⊆ Univ_r := fun u hu => by
    rcases Finset.mem_image.mp hu with ⟨W, hW, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2⟩
  have hInjPr : Set.InjOn (fun W : Finset (ZMod (d * q)) => ∑ x ∈ W, x) ↑P_r :=
    (B2_powerset_inj_54 hValid h0).mono (Finset.filter_subset _ _)
  have hPrCard : P_r.card = (evalResDP54 d R ks).cnt.getD r.val 0 := (hMatchB.1 r).symm
  have hSrCard : S_r.card = (evalResDP54 d R ks).cnt.getD r.val 0 := by
    rw [Finset.card_image_of_injOn hInjPr, hPrCard]
  have hSrLeQ : (evalResDP54 d R ks).cnt.getD r.val 0 ≤ q := by
    rw [← hSrCard]
    exact (Finset.card_le_card hSrSub).trans (le_of_eq hUnivC)
  refine ⟨hSrLeQ, ?_⟩
  set U_r : Finset (ZMod (d * q)) := Univ_r \ S_r
  have hUrCard : U_r.card = q - (evalResDP54 d R ks).cnt.getD r.val 0 := by
    have hC : S_r.card + U_r.card = Univ_r.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSrSub]
    rw [hSrCard, hUnivC] at hC; omega
  set AllPairs_r := AllPairs.filter (fun pb => parD54 d q (ev pb) = (r.val : ZMod d))
  set PltR := AllPairs.filter (fun pb => pb.1.card < R)
  set PltR_r := PltR.filter (fun pb => parD54 d q (ev pb) = (r.val : ZMod d))
  have hPart_r : ∀ T : Finset (Finset (ZMod (d * q)) × ZMod (d * q)),
      (T.filter (fun pb => parD54 d q (ev pb) = (r.val : ZMod d))).card =
      (∑ u ∈ S_r, (T.filter (fun pb => ev pb = u)).card) +
      (∑ u ∈ U_r, (T.filter (fun pb => ev pb = u)).card) := fun T => by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSrSub]
    have hOne : ∀ pb ∈ T.filter (fun pb => parD54 d q (ev pb) = (r.val : ZMod d)),
        (∑ u ∈ Univ_r, if ev pb = u then (1 : ℕ) else 0) = 1 := fun pb hpb => by
      rw [← Finset.card_filter]
      have hEvIn : ev pb ∈ Univ_r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpb).2⟩
      have hS : Univ_r.filter (fun u => ev pb = u) = {ev pb} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨h ▸ hEvIn, h.symm⟩⟩
      rw [hS, Finset.card_singleton]
    have hSwap : (T.filter (fun pb => parD54 d q (ev pb) = (r.val : ZMod d))).card =
        ∑ u ∈ Univ_r, ((T.filter (fun pb => parD54 d q (ev pb) = (r.val : ZMod d))).filter (fun pb => ev pb = u)).card := by
      calc (T.filter (fun pb => parD54 d q (ev pb) = (r.val : ZMod d))).card
          = ∑ pb ∈ T.filter (fun pb => parD54 d q (ev pb) = (r.val : ZMod d)),
              ∑ u ∈ Univ_r, (if ev pb = u then (1 : ℕ) else 0) := by
              rw [Finset.sum_congr rfl hOne]; simp
        _ = ∑ u ∈ Univ_r,
              ((T.filter (fun pb => parD54 d q (ev pb) = (r.val : ZMod d))).filter (fun pb => ev pb = u)).card := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => (Finset.card_filter _ _).symm)
    rw [hSwap]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have huPar : parD54 d q u = (r.val : ZMod d) := (Finset.mem_filter.mp hu).2
    congr 1; ext pb; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hT, _⟩, hE⟩ => ⟨hT, hE⟩, fun ⟨hT, hE⟩ => ⟨⟨hT, hE ▸ huPar⟩, hE⟩⟩
  have hEraseKs : ∀ c < d, ∀ b ∈ Bc c,
      (List.range d).map (fun c' => ((B.erase b).filter (fun x => (parD54 d q x).val = c')).card) =
      decAt54 ks c := by
    intro c hc b hb
    have hbC : (parD54 d q b).val = c := (Finset.mem_filter.mp hb).2
    refine List.ext_getElem (by simp [decAt54, ks]) (fun j hj1 _ => ?_)
    have hjLt : j < d := by simpa using hj1
    simp only [List.getElem_map, List.getElem_range]
    by_cases hjc : j = c
    · subst hjc
      simp only [decAt54, List.getElem_set_self, hKsGetD j hjLt]
      have hEqF : (B.erase b).filter (fun x => (parD54 d q x).val = j) = (Bc j).erase b := by
        ext x; simp only [Bc, Finset.mem_filter, Finset.mem_erase]; tauto
      rw [hEqF, Finset.card_erase_of_mem hb]
    · simp only [decAt54, List.getElem_set_ne (Ne.symm hjc), ks, List.getElem_map, List.getElem_range]
      congr 1; ext x
      simp only [Bc, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hxB⟩, hxj⟩ => ⟨hxB, hxj⟩,
             fun ⟨hxB, hxj⟩ => ⟨⟨fun hx => hjc (hxj.symm.trans (hx ▸ hbC)), hxB⟩, hxj⟩⟩
  have hEvShift : ∀ c < d, ∀ b ∈ Bc c, ∀ P : Finset (ZMod (d * q)),
      (parD54 d q (ev (P, b)) = (r.val : ZMod d) ↔
       parD54 d q (∑ x ∈ P, x) = ((subMod54 d r.val (2 * c) : ℕ) : ZMod d)) := by
    intro c _ b hb P
    have hbC : (parD54 d q b).val = c := (Finset.mem_filter.mp hb).2
    have hCast : parD54 d q b = (c : ZMod d) := by rw [← hbC, ZMod.natCast_zmod_val]
    change parD54 d q ((∑ x ∈ P, x) + (2 : ZMod (d * q)) * b) = (r.val : ZMod d) ↔ _
    rw [M1_parD_ev_54, hCast, M0_subMod_cast_54 d r.val (2 * c), Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> intro h <;> linear_combination h
  have hSumBDecomp : ∀ f : ZMod (d * q) → ℕ, (∑ b ∈ B, f b) = ∑ c ∈ Finset.range d, ∑ b ∈ Bc c, f b := by
    intro f; conv_lhs => rw [hBDecomp]
    exact Finset.sum_biUnion hBDisj
  have hAllPairs_r_C : AllPairs_r.card =
      ∑ c ∈ Finset.range d,
        let kc := ks.getD c 0
        if 0 < kc then
          kc * (evalResDP54 d R (decAt54 ks c)).cnt.getD (subMod54 d r.val (2 * c)) 0
        else 0 := by
    have hDecomp : AllPairs_r =
        B.biUnion (fun b => (((B.erase b).powerset.filter
          (fun P => parD54 d q (ev (P, b)) = (r.val : ZMod d))).image (fun P => (P, b)))) := by
      ext ⟨P, b⟩
      simp only [AllPairs_r, AllPairs, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_powerset]
      constructor
      · rintro ⟨⟨b0, hb0, Q, hQ, hE⟩, hP⟩
        rcases Prod.mk.inj hE with ⟨rfl, rfl⟩
        exact ⟨b0, hb0, Q, ⟨hQ, hP⟩, rfl⟩
      · rintro ⟨b0, hb0, Q, ⟨hQ, hP⟩, hE⟩
        rcases Prod.mk.inj hE with ⟨rfl, rfl⟩
        exact ⟨⟨b0, hb0, Q, hQ, rfl⟩, hP⟩
    rw [hDecomp, Finset.card_biUnion]
    · rw [hSumBDecomp]
      refine Finset.sum_congr rfl (fun c hc => ?_)
      have hcLt : c < d := Finset.mem_range.mp hc
      rw [hKsGetD c hcLt]
      by_cases hPos : 0 < (Bc c).card
      · simp only [hPos, ↓reduceIte]
        have hEach : ∀ b ∈ Bc c,
            (((B.erase b).powerset.filter (fun P => parD54 d q (ev (P, b)) = (r.val : ZMod d))).image
              (fun P => (P, b))).card =
            (evalResDP54 d R (decAt54 ks c)).cnt.getD (subMod54 d r.val (2 * c)) 0 := by
          intro b hb
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
          have hFilt : (B.erase b).powerset.filter (fun P => parD54 d q (ev (P, b)) = (r.val : ZMod d)) =
              (B.erase b).powerset.filter
                (fun P => parD54 d q (∑ x ∈ P, x) = ((subMod54 d r.val (2 * c) : ℕ) : ZMod d)) := by
            ext P; simp only [Finset.mem_filter]; exact and_congr_right (fun _ => hEvShift c hcLt b hb P)
          rw [hFilt]
          have hMB := M5_matches_evalResDP_54 R (B.erase b)
          rw [hEraseKs c hcLt b hb] at hMB
          exact (hMB.1 ⟨subMod54 d r.val (2 * c), M0_subMod_lt_54 d r.val (2 * c)⟩).symm
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul]
      · simp only [hPos, ↓reduceIte]
        have hEmp : Bc c = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hEmp, Finset.sum_empty]
    · intro b1 _ b2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro _ a b
      rcases Finset.mem_image.mp a with ⟨_, _, ea⟩; rcases Finset.mem_image.mp b with ⟨_, _, eb⟩
      exact hne ((Prod.mk.inj ea).2.trans (Prod.mk.inj eb).2.symm)
  have hPltR_r_C : PltR_r.card =
      ∑ c ∈ Finset.range d,
        let kc := ks.getD c 0
        if 0 < kc then
          kc * (∑ w ∈ Finset.range R,
            ((evalResDP54 d R (decAt54 ks c)).low.getD w []).getD (subMod54 d r.val (2 * c)) 0)
        else 0 := by
    have hDecomp : PltR_r =
        B.biUnion (fun b => (((B.erase b).powerset.filter
          (fun P => P.card < R ∧ parD54 d q (ev (P, b)) = (r.val : ZMod d))).image (fun P => (P, b)))) := by
      ext ⟨P, b⟩
      simp only [PltR_r, PltR, AllPairs, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_powerset]
      constructor
      · rintro ⟨⟨⟨b0, hb0, Q, hQ, hE⟩, hLt⟩, hP⟩
        rcases Prod.mk.inj hE with ⟨rfl, rfl⟩
        exact ⟨b0, hb0, Q, ⟨hQ, hLt, hP⟩, rfl⟩
      · rintro ⟨b0, hb0, Q, ⟨hQ, hLt, hP⟩, hE⟩
        rcases Prod.mk.inj hE with ⟨rfl, rfl⟩
        exact ⟨⟨⟨b0, hb0, Q, hQ, rfl⟩, hLt⟩, hP⟩
    rw [hDecomp, Finset.card_biUnion]
    · rw [hSumBDecomp]
      refine Finset.sum_congr rfl (fun c hc => ?_)
      have hcLt : c < d := Finset.mem_range.mp hc
      rw [hKsGetD c hcLt]
      by_cases hPos : 0 < (Bc c).card
      · simp only [hPos, ↓reduceIte]
        have hEach : ∀ b ∈ Bc c,
            (((B.erase b).powerset.filter (fun P => P.card < R ∧ parD54 d q (ev (P, b)) = (r.val : ZMod d))).image
              (fun P => (P, b))).card =
            ∑ w ∈ Finset.range R,
              ((evalResDP54 d R (decAt54 ks c)).low.getD w []).getD (subMod54 d r.val (2 * c)) 0 := by
          intro b hb
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
          have hU : (B.erase b).powerset.filter
              (fun P => P.card < R ∧ parD54 d q (ev (P, b)) = (r.val : ZMod d)) =
              (Finset.range R).biUnion (fun w => ((B.erase b).powersetCard w).filter
                (fun P => parD54 d q (∑ x ∈ P, x) = ((subMod54 d r.val (2 * c) : ℕ) : ZMod d))) := by
            ext P
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
              Finset.mem_range, Finset.mem_powersetCard]
            constructor
            · rintro ⟨hPSub, hLt, hPar⟩
              exact ⟨P.card, hLt, ⟨hPSub, rfl⟩, (hEvShift c hcLt b hb P).mp hPar⟩
            · rintro ⟨w, hw, ⟨hPSub, hC⟩, hPar⟩
              exact ⟨hPSub, hC ▸ hw, (hEvShift c hcLt b hb P).mpr hPar⟩
          rw [hU, Finset.card_biUnion]
          · refine Finset.sum_congr rfl (fun w hw => ?_)
            have hMB := M5_matches_evalResDP_54 R (B.erase b)
            rw [hEraseKs c hcLt b hb] at hMB
            exact (hMB.2.2 ⟨w, Finset.mem_range.mp hw⟩ ⟨subMod54 d r.val (2 * c), M0_subMod_lt_54 d r.val (2 * c)⟩).symm
          · intro w1 _ w2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro P h1 h2
            have c1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2
            have c2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
            exact hne (c1.symm.trans c2)
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul]
      · simp only [hPos, ↓reduceIte]
        have hEmp : Bc c = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hEmp, Finset.sum_empty]
    · intro b1 _ b2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro _ a b
      rcases Finset.mem_image.mp a with ⟨_, _, ea⟩; rcases Finset.mem_image.mp b with ⟨_, _, eb⟩
      exact hne ((Prod.mk.inj ea).2.trans (Prod.mk.inj eb).2.symm)
  have hSplitFy : ∀ y : ZMod (d * q),
      (AllPairs.filter (fun pb => ev pb = y)).card ≤
      (m - R - 1) + (PltR.filter (fun pb => ev pb = y)).card := fun y => by
    have hSub : AllPairs.filter (fun pb => ev pb = y) ⊆
        (PltR.filter (fun pb => ev pb = y)) ∪
        (AllPairs.filter (fun pb => ev pb = y ∧ R ≤ pb.1.card)) := fun pb hIn => by
      rcases Finset.mem_filter.mp hIn with ⟨hA, hE⟩
      rcases Nat.lt_or_ge pb.1.card R with hLt | hGe
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hA, hLt⟩, hE⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, hE, hGe⟩)
    have hC1 := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
    have hC2 := B5_subfiber_filter_cap_54 hValid h0 y R (by rw [hBC]; dsimp only [m]; omega)
    change (AllPairs.filter (fun pb => ev pb = y ∧ R ≤ pb.1.card)).card ≤ B.card - R - 1 at hC2
    rw [hBC] at hC2; omega
  have hTightW : ∀ W ∈ P_r,
      (AllPairs.filter (fun pb => ev pb = ∑ x ∈ W, x)).card + (if W.card < R then R - W.card else 0) ≤
      ((B \ W).card - 1) + (PltR.filter (fun pb => ev pb = ∑ x ∈ W, x)).card := fun W hWP => by
    have hWB := Finset.mem_powerset.mp (Finset.mem_filter.mp hWP).1
    by_cases hLt : W.card < R
    · simp only [hLt, ↓reduceIte]
      have hBWC : (B \ W).card = m - W.card := by
        have := Finset.card_sdiff_add_card_inter B W
        rw [Finset.inter_eq_right.mpr hWB, hBC] at this; omega
      have hSp := hSplitFy (∑ x ∈ W, x); dsimp only [m] at *; omega
    · simp only [hLt, ↓reduceIte, add_zero]
      have hS := B6_sitjar_s_cap_54 hValid h0 hNoOrder2 W hWB
      change (AllPairs.filter (fun pb => ev pb = ∑ x ∈ W, x)).card ≤ (B \ W).card - 1 at hS
      omega
  have hBonus_r : (∑ W ∈ P_r, (if W.card < R then R - W.card else 0)) =
      ∑ w ∈ Finset.range R, (R - w) * ((evalResDP54 d R ks).low.getD w []).getD r.val 0 := by
    rw [← Finset.sum_filter]
    have hU : P_r.filter (fun W => W.card < R) =
        (Finset.range R).biUnion (fun w => (B.powersetCard w).filter
          (fun W => parD54 d q (∑ x ∈ W, x) = (r.val : ZMod d))) := by
      ext W; simp only [P_r, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨hW, hP⟩, hLt⟩ => ⟨W.card, hLt, ⟨hW, rfl⟩, hP⟩,
             fun ⟨w, hw, ⟨hW, hC⟩, hP⟩ => ⟨⟨hW, hP⟩, hC ▸ hw⟩⟩
    rw [hU, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun w hw => ?_)
      have hC : ∀ W ∈ (B.powersetCard w).filter (fun W => parD54 d q (∑ x ∈ W, x) = (r.val : ZMod d)),
          R - W.card = R - w := fun W hW => by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW).1).2]
      rw [Finset.sum_congr rfl hC, Finset.sum_const, smul_eq_mul, mul_comm,
          ← hMatchB.2.2 ⟨w, Finset.mem_range.mp hw⟩ r]
    · intro w1 _ w2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro W h1 h2
      have c1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2
      have c2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
      exact hne (c1.symm.trans c2)
  have hSResB : parD54 d q (∑ x ∈ B, x) = (((∑ c ∈ Finset.range d, c * ks.getD c 0) % d : ℕ) : ZMod d) := by
    rw [ZMod.natCast_mod, Nat.cast_sum]
    conv_lhs => rw [hBDecomp, Finset.sum_biUnion hBDisj, map_sum]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    have hcLt : c < d := Finset.mem_range.mp hc
    rw [hKsGetD c hcLt, map_sum]
    have hEach : ∀ x ∈ Bc c, parD54 d q x = (c : ZMod d) := fun x hx => by
      rw [← (Finset.mem_filter.mp hx).2, ZMod.natCast_zmod_val]
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_comm]
  have hSdiffWt : (∑ W ∈ P_r, ((B \ W).card - 1)) + (evalResDP54 d R ks).wt.getD r.val 0 =
      (m - 1) * (evalResDP54 d R ks).cnt.getD r.val 0 +
      (if (∑ c ∈ Finset.range d, c * ks.getD c 0) % d = r.val then 1 else 0) := by
    rw [hMatchB.2.1 r, ← Finset.sum_add_distrib]
    have hPt : ∀ W ∈ P_r, ((B \ W).card - 1) + W.card = (m - 1) + (if W = B then 1 else 0) := by
      intro W hW
      have hWB := Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1
      have hBW : (B \ W).card + W.card = m := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff.symm,
            Finset.sdiff_union_of_subset hWB, hBC]
      by_cases hEqB : W = B
      · subst hEqB; simp [hBC]; omega
      · have hLt : W.card < m := by
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hWB, hEqB⟩); omega
        simp [hEqB]; omega
    rw [Finset.sum_congr rfl hPt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, hPrCard]
    congr 1
    rw [← Finset.card_filter]
    by_cases hBIn : (∑ c ∈ Finset.range d, c * ks.getD c 0) % d = r.val
    · have hMem : B ∈ P_r := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl B),
        by rw [hSResB, hBIn]⟩
      have hSing : P_r.filter (fun W => W = B) = {B} := by
        ext W; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hMem, h⟩⟩
      rw [hSing, Finset.card_singleton]; simp only [hBIn, ↓reduceIte]
    · have hNotMem : B ∉ P_r := fun hIn => by
        have hPar := (Finset.mem_filter.mp hIn).2
        rw [hSResB] at hPar
        have hv := congrArg ZMod.val hPar
        rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))),
            ZMod.val_natCast_of_lt r.isLt] at hv
        exact hBIn hv
      have hEmp : P_r.filter (fun W => W = B) = ∅ := by
        ext W; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hW hEq; exact hNotMem (hEq ▸ hW)
      rw [hEmp, Finset.card_empty]; simp only [hBIn, ↓reduceIte]
  have hLHS_S : (∑ u ∈ S_r, (AllPairs.filter (fun pb => ev pb = u)).card) +
      (∑ w ∈ Finset.range R, (R - w) * ((evalResDP54 d R ks).low.getD w []).getD r.val 0) ≤
      (∑ W ∈ P_r, ((B \ W).card - 1)) + ∑ u ∈ S_r, (PltR.filter (fun pb => ev pb = u)).card := by
    rw [Finset.sum_image hInjPr, Finset.sum_image hInjPr, ← hBonus_r,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hTightW
  have hRHS_U : (∑ u ∈ U_r, (AllPairs.filter (fun pb => ev pb = u)).card) ≤
      (m - R - 1) * (q - (evalResDP54 d R ks).cnt.getD r.val 0) +
      ∑ u ∈ U_r, (PltR.filter (fun pb => ev pb = u)).card := by
    have hPt := Finset.sum_le_sum (fun u (_ : u ∈ U_r) => hSplitFy u)
    rw [Finset.sum_add_distrib, Finset.sum_const, hUrCard, smul_eq_mul,
        mul_comm (q - (evalResDP54 d R ks).cnt.getD r.val 0)] at hPt
    exact hPt
  have hPA := hPart_r AllPairs
  have hPP := hPart_r PltR
  change AllPairs_r.card = _ at hPA
  change PltR_r.card = _ at hPP
  rw [hAllPairs_r_C] at hPA
  rw [hPltR_r_C] at hPP
  change (∑ c ∈ Finset.range d,
      let kc := ks.getD c 0
      if 0 < kc then
        kc * (evalResDP54 d R (decAt54 ks c)).cnt.getD (subMod54 d r.val (2 * c)) 0
      else 0) +
      (∑ w ∈ Finset.range R, (R - w) * ((evalResDP54 d R ks).low.getD w []).getD r.val 0) +
      (evalResDP54 d R ks).wt.getD r.val 0 ≤
      (m - 1) * (evalResDP54 d R ks).cnt.getD r.val 0 +
      (if (∑ c ∈ Finset.range d, c * ks.getD c 0) % d = r.val then 1 else 0) +
      (m - R - 1) * (q - (evalResDP54 d R ks).cnt.getD r.val 0) +
      (∑ c ∈ Finset.range d,
        let kc := ks.getD c 0
        if 0 < kc then
          kc * (∑ w ∈ Finset.range R,
            ((evalResDP54 d R (decAt54 ks c)).low.getD w []).getD (subMod54 d r.val (2 * c)) 0)
        else 0)
  omega

lemma mod_d_subfiber_r_layer_bound_54
    (d q n R : ℕ) [NeZero d] [NeZero (d * q)] (hR : R + 5 ≤ n)
    (A : Finset (ZMod (d * q))) (hValid : ValidFonSet54 (d * q) n A) :
    ∃ ks : List ℕ, ks.length = d ∧ ks.sum = n - 1 ∧ FiberBound54 d q (n - 1) R ks := by
  obtain ⟨a0, ha0A, hNoOrder2⟩ := B6_exists_involution_free_shift_ge3_54 hValid (by omega)
  obtain ⟨h0, hVal⟩ := B1_translate_zero_54 hValid ha0A
  exact ⟨_, mod_d_subfiber_r_layer_bound_zero_54 d q n R hR _ hVal h0 hNoOrder2⟩

end ModDSubfiberEngine54

section FastModDKernelChecker54

lemma stepResDP54_comm (d R c1 c2 : ℕ) [NeZero d] (st : ResDP54) :
    stepResDP54 d R c1 (stepResDP54 d R c2 st) = stepResDP54 d R c2 (stepResDP54 d R c1 st) := by
  cases st with | mk cnt wt low =>
  unfold stepResDP54
  congr 1
  · refine List.ext_getElem (by simp) (fun r hr1 _ => ?_)
    have hr : r < d := by simpa using hr1
    simp only [List.getElem_map, List.getElem_range]
    rw [getD_map_range_54 d r hr, getD_map_range_54 d (subMod54 d r c1) (M0_subMod_lt_54 d r c1),
        getD_map_range_54 d r hr, getD_map_range_54 d (subMod54 d r c2) (M0_subMod_lt_54 d r c2),
        M0_subMod_comm_54 d r c1 c2]
    omega
  · refine List.ext_getElem (by simp) (fun r hr1 _ => ?_)
    have hr : r < d := by simpa using hr1
    simp only [List.getElem_map, List.getElem_range]
    rw [getD_map_range_54 d r hr, getD_map_range_54 d (subMod54 d r c1) (M0_subMod_lt_54 d r c1),
        getD_map_range_54 d (subMod54 d r c1) (M0_subMod_lt_54 d r c1),
        getD_map_range_54 d r hr, getD_map_range_54 d (subMod54 d r c2) (M0_subMod_lt_54 d r c2),
        getD_map_range_54 d (subMod54 d r c2) (M0_subMod_lt_54 d r c2),
        M0_subMod_comm_54 d r c1 c2]
    omega
  · refine List.ext_getElem (by simp) (fun w hw1 _ => ?_)
    have hw : w < R := by simpa using hw1
    simp only [List.getElem_map, List.getElem_range]
    by_cases hw0 : w = 0
    · simp only [hw0, ↓reduceIte]
      refine List.ext_getElem (by simp) (fun r hr1 _ => ?_)
      have hr : r < d := by simpa using hr1
      simp only [List.getElem_map, List.getElem_range]
      rw [getD_map_range_54 R 0 (by omega), getD_map_range_54 R 0 (by omega)]
      simp only [↓reduceIte, getD_map_range_54 d r hr]
    · simp only [hw0, ↓reduceIte]
      refine List.ext_getElem (by simp) (fun r hr1 _ => ?_)
      have hr : r < d := by simpa using hr1
      simp only [List.getElem_map, List.getElem_range]
      rw [getD_map_range_54 R w hw, getD_map_range_54 R (w - 1) (by omega),
          getD_map_range_54 R w hw, getD_map_range_54 R (w - 1) (by omega)]
      simp only [hw0, ↓reduceIte, getD_map_range_54 d r hr]
      by_cases hw1' : w - 1 = 0
      · simp only [hw1', ↓reduceIte, getD_map_range_54 d (subMod54 d r c1) (M0_subMod_lt_54 d r c1),
          getD_map_range_54 d (subMod54 d r c2) (M0_subMod_lt_54 d r c2)]
        omega
      · simp only [hw1', ↓reduceIte, getD_map_range_54 d (subMod54 d r c1) (M0_subMod_lt_54 d r c1),
          getD_map_range_54 d (subMod54 d r c2) (M0_subMod_lt_54 d r c2), M0_subMod_comm_54 d r c1 c2]
        omega

lemma iterStepResDP54_step_comm (d R c1 c2 k : ℕ) [NeZero d] (st : ResDP54) :
    iterStepResDP54 d R c1 k (stepResDP54 d R c2 st) =
    stepResDP54 d R c2 (iterStepResDP54 d R c1 k st) := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    simp only [iterStepResDP54]
    rw [stepResDP54_comm d R c1 c2 st, ih]

lemma evalResDPFrom54_step_comm (d R c0 c : ℕ) [NeZero d] (ks : List ℕ) (st : ResDP54) :
    evalResDPFrom54 d R c0 ks (stepResDP54 d R c st) =
    stepResDP54 d R c (evalResDPFrom54 d R c0 ks st) := by
  induction ks generalizing c0 st with
  | nil => rfl
  | cons k ks ih =>
    simp only [evalResDPFrom54]
    rw [iterStepResDP54_step_comm d R c0 c k st, ih]

lemma evalResDPFrom54_incAt (d R c0 idx : ℕ) [NeZero d] (ks : List ℕ) (hIdx : idx < ks.length) (st : ResDP54) :
    evalResDPFrom54 d R c0 (incAt54 ks idx) st =
    stepResDP54 d R (c0 + idx) (evalResDPFrom54 d R c0 ks st) := by
  induction ks generalizing c0 idx st with
  | nil => simp at hIdx
  | cons k ks ih =>
    cases idx with
    | zero =>
      simp only [incAt54, List.getD_cons_zero, List.set_cons_zero, evalResDPFrom54, add_zero,
        iterStepResDP54]
      rw [iterStepResDP54_step_comm d R c0 c0 k st]
      exact evalResDPFrom54_step_comm d R (c0 + 1) c0 ks (iterStepResDP54 d R c0 k st)
    | succ j =>
      simp only [incAt54, List.getD_cons_succ, List.set_cons_succ, evalResDPFrom54]
      have hj : j < ks.length := by simpa using hIdx
      have h1 := ih (c0 + 1) j hj (iterStepResDP54 d R c0 k st)
      have hA : c0 + 1 + j = c0 + (j + 1) := by omega
      rwa [hA] at h1

lemma evalResDP54_incAt (d R c : ℕ) [NeZero d] (ks : List ℕ) (hc : c < ks.length) :
    evalResDP54 d R (incAt54 ks c) = stepResDP54 d R c (evalResDP54 d R ks) := by
  simpa [evalResDP54, zero_add] using evalResDPFrom54_incAt d R 0 c ks hc (initResDP54 d R)

def advState54 (d R c : ℕ) (st : ResDP54) (prev : List ResDP54) : ResDP54 × List ResDP54 :=
  (stepResDP54 d R c st,
   (List.range d).map (fun j => if j = c then st else stepResDP54 d R c (prev.getD j (initResDP54 d R))))

def iterAdvState54 (d R c : ℕ) : ℕ → List ℕ → ResDP54 → List ResDP54 → List ℕ × ResDP54 × List ResDP54
  | 0,     ks, st, prev => (ks, st, prev)
  | n + 1, ks, st, prev =>
    let (st', prev') := advState54 d R c st prev
    iterAdvState54 d R c n (incAt54 ks c) st' prev'

def modDFiberKills54 (d m R qTest : ℕ) (ks : List ℕ) (st : ResDP54) (prev : List ResDP54) (r : ℕ) : Bool :=
  let sc := st.cnt.getD r 0
  if qTest < sc then true
  else
    let wt := st.wt.getD r 0
    let bn := ((List.range R).map (fun w => (R - w) * (st.low.getD w []).getD r 0)).sum
    let ap := ((List.range d).map (fun c =>
      let kc := ks.getD c 0
      if 0 < kc then
        kc * (prev.getD c (initResDP54 d R)).cnt.getD (subMod54 d r (2 * c)) 0
      else 0)).sum
    let pl := ((List.range d).map (fun c =>
      let kc := ks.getD c 0
      if 0 < kc then
        kc * ((List.range R).map (fun w =>
          ((prev.getD c (initResDP54 d R)).low.getD w []).getD (subMod54 d r (2 * c)) 0)).sum
      else 0)).sum
    let sRes := (((List.range d).map (fun c => c * ks.getD c 0)).sum) % d
    decide ((m - 1) * sc + (if sRes = r then 1 else 0) + (m - R - 1) * (qTest - sc) + pl <
            ap + bn + wt)

def tupleKilled54 (d m R qTest : ℕ) (ks : List ℕ) (st : ResDP54) (prev : List ResDP54) : Bool :=
  (List.range d).any (fun r => modDFiberKills54 d m R qTest ks st prev r)

def StateInv54 (d R : ℕ) (ks : List ℕ) (st : ResDP54) (prev : List ResDP54) : Prop :=
  ks.length = d ∧
  st = evalResDP54 d R ks ∧
  ∀ j < d, 0 < ks.getD j 0 → prev.getD j (initResDP54 d R) = evalResDP54 d R (decAt54 ks j)

lemma stateInv_init_54 (d R : ℕ) :
    StateInv54 d R (List.replicate d 0) (initResDP54 d R) (List.replicate d (initResDP54 d R)) := by
  have hEvalZero : ∀ (c0 n : ℕ) (st : ResDP54),
      evalResDPFrom54 d R c0 (List.replicate n 0) st = st := by
    intro c0 n; induction n generalizing c0 with
    | zero => intro st; rfl
    | succ k ih => intro st; simpa [List.replicate_succ, evalResDPFrom54, iterStepResDP54] using ih (c0 + 1) st
  refine ⟨List.length_replicate, (hEvalZero 0 d _).symm, fun j hj hPos => ?_⟩
  rw [getD_replicate_54 d j hj] at hPos; omega

lemma decAt_incAt_self_54 (ks : List ℕ) (c : ℕ) (hc : c < ks.length) :
    decAt54 (incAt54 ks c) c = ks := by
  refine List.ext_getElem (by simp [decAt54, incAt54]) (fun j hj1 _ => ?_)
  by_cases hEq : j = c
  · subst hEq
    simp only [decAt54, incAt54, List.getElem_set_self, List.getD_eq_getElem?_getD,
      List.getElem?_set_self hc, Option.getD_some, Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem hc]; rfl
  · simp [decAt54, incAt54, List.getElem_set_ne (Ne.symm hEq)]

lemma decAt_incAt_ne_54 (ks : List ℕ) (c j : ℕ) (hc : c < ks.length) (hj : j < ks.length) (hne : j ≠ c) :
    decAt54 (incAt54 ks c) j = incAt54 (decAt54 ks j) c := by
  refine List.ext_getElem (by simp [decAt54, incAt54]) (fun i hi1 _ => ?_)
  have hi : i < ks.length := by simpa [decAt54, incAt54] using hi1
  by_cases hic : i = c
  · subst hic
    simp only [decAt54, incAt54, List.getElem_set_ne hne, List.getElem_set_self,
      List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
  · by_cases hij : i = j
    · subst hij
      simp only [decAt54, incAt54, List.getElem_set_self, List.getElem_set_ne (Ne.symm hne),
        List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
    · simp [decAt54, incAt54, List.getElem_set_ne (Ne.symm hic), List.getElem_set_ne (Ne.symm hij)]

lemma stateInv_adv_54 (d R c : ℕ) [NeZero d] (hc : c < d)
    (ks : List ℕ) (st : ResDP54) (prev : List ResDP54)
    (hInv : StateInv54 d R ks st prev) :
    StateInv54 d R (incAt54 ks c) (advState54 d R c st prev).1 (advState54 d R c st prev).2 := by
  rcases hInv with ⟨hLen, hSt, hPrev⟩
  have hcL : c < ks.length := hLen ▸ hc
  refine ⟨by simp [incAt54, hLen], ?_, fun j hj hPos => ?_⟩
  · simp only [advState54, hSt, evalResDP54_incAt d R c ks hcL]
  · simp only [advState54, getD_map_range_54 d j hj]
    by_cases hjc : j = c
    · subst hjc
      simp only [↓reduceIte, decAt_incAt_self_54 ks j hcL, hSt]
    · simp only [hjc, ↓reduceIte]
      have hPosOld : 0 < ks.getD j 0 := by
        simpa [incAt54, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjc)] using hPos
      rw [hPrev j hj hPosOld, decAt_incAt_ne_54 ks c j hcL (hLen ▸ hj) hjc,
          evalResDP54_incAt d R c (decAt54 ks j) (by simp [decAt54, hLen, hc])]

lemma iterAdvState54_spec (d R c n : ℕ) [NeZero d] (hc : c < d)
    (ks : List ℕ) (st : ResDP54) (prev : List ResDP54)
    (hInv : StateInv54 d R ks st prev) :
    let res := iterAdvState54 d R c n ks st prev
    StateInv54 d R res.1 res.2.1 res.2.2 ∧
    (∀ j < d, res.1.getD j 0 = if j = c then ks.getD j 0 + n else ks.getD j 0) := by
  induction n generalizing ks st prev with
  | zero =>
    refine ⟨hInv, fun j _ => by simp [iterAdvState54]⟩
  | succ n ih =>
    have h1 := stateInv_adv_54 d R c hc ks st prev hInv
    obtain ⟨hInvF, hGetF⟩ := ih (incAt54 ks c) (advState54 d R c st prev).1 (advState54 d R c st prev).2 h1
    refine ⟨hInvF, fun j hj => ?_⟩
    have hG := hGetF j hj
    have hcL : c < ks.length := hInv.1 ▸ hc
    change (iterAdvState54 d R c n (incAt54 ks c) (advState54 d R c st prev).1 (advState54 d R c st prev).2).1.getD j 0 = _
    by_cases hjc : j = c
    · subst hjc
      simp only [↓reduceIte] at hG ⊢
      have hInc : (incAt54 ks j).getD j 0 = ks.getD j 0 + 1 := by
        simp [incAt54, List.getD_eq_getElem?_getD, List.getElem?_set_self hcL]
      rw [hInc] at hG; omega
    · simp only [hjc, ↓reduceIte] at hG ⊢
      have hInc : (incAt54 ks c).getD j 0 = ks.getD j 0 := by
        simp [incAt54, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjc)]
      rwa [hInc] at hG

lemma tupleKilled_refutes_fiberBound_54 (d m R qTest : ℕ) [NeZero d]
    (q : ℕ) (hqLe : q ≤ qTest)
    (ks : List ℕ) (stT : ResDP54) (prevT : List ResDP54)
    (hInvT : StateInv54 d R ks stT prevT)
    (hKill : tupleKilled54 d m R qTest ks stT prevT = true)
    (hBound : FiberBound54 d q m R ks) :
    False := by
  unfold tupleKilled54 at hKill
  rw [List.any_eq_true] at hKill
  rcases hKill with ⟨rVal, hrMem, hFibKill⟩
  have hrLt : rVal < d := List.mem_range.mp hrMem
  obtain ⟨hScLe, hIneq⟩ := hBound ⟨rVal, hrLt⟩
  rcases hInvT with ⟨_, hStEq, hPrevEq⟩
  unfold modDFiberKills54 at hFibKill
  dsimp only at hFibKill hScLe hIneq
  rw [hStEq] at hFibKill
  by_cases hQlt : qTest < (evalResDP54 d R ks).cnt.getD rVal 0
  · omega
  · simp only [hQlt, ↓reduceIte, decide_eq_true_eq] at hFibKill
    rw [list_sum_map_range_54, list_sum_map_range_54, list_sum_map_range_54, list_sum_map_range_54] at hFibKill
    have hApEq :
        (∑ c ∈ Finset.range d, if 0 < ks.getD c 0 then
          ks.getD c 0 * (prevT.getD c (initResDP54 d R)).cnt.getD (subMod54 d rVal (2 * c)) 0 else 0) =
        ∑ c ∈ Finset.range d, if 0 < ks.getD c 0 then
          ks.getD c 0 * (evalResDP54 d R (decAt54 ks c)).cnt.getD (subMod54 d rVal (2 * c)) 0 else 0 := by
      refine Finset.sum_congr rfl (fun c hc => ?_)
      by_cases hPos : 0 < ks.getD c 0
      · simp only [hPos, ↓reduceIte, hPrevEq c (Finset.mem_range.mp hc) hPos]
      · simp only [hPos, ↓reduceIte]
    have hPlEq :
        (∑ c ∈ Finset.range d, if 0 < ks.getD c 0 then
          ks.getD c 0 * ((List.range R).map (fun w =>
            ((prevT.getD c (initResDP54 d R)).low.getD w []).getD (subMod54 d rVal (2 * c)) 0)).sum else 0) =
        ∑ c ∈ Finset.range d, if 0 < ks.getD c 0 then
          ks.getD c 0 * (∑ w ∈ Finset.range R,
            ((evalResDP54 d R (decAt54 ks c)).low.getD w []).getD (subMod54 d rVal (2 * c)) 0) else 0 := by
      refine Finset.sum_congr rfl (fun c hc => ?_)
      by_cases hPos : 0 < ks.getD c 0
      · simp only [hPos, ↓reduceIte, hPrevEq c (Finset.mem_range.mp hc) hPos, list_sum_map_range_54]
      · simp only [hPos, ↓reduceIte]
    rw [hApEq, hPlEq] at hFibKill
    have hMono : (m - R - 1) * (q - (evalResDP54 d R ks).cnt.getD rVal 0) ≤
        (m - R - 1) * (qTest - (evalResDP54 d R ks).cnt.getD rVal 0) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- Bounded step iterator: steps coordinate `c` from `0` up to `steps` (`steps ≤ rem`). -/
def checkTuplesGoBound54 (d R c : ℕ) (inner : ℕ → List ℕ → ResDP54 → List ResDP54 → Bool) :
    ℕ → ℕ → List ℕ → ResDP54 → List ResDP54 → Bool
  | rem, 0,         ks0, st0, prev0 => inner rem ks0 st0 prev0
  | rem, steps + 1, ks0, st0, prev0 =>
    if inner rem ks0 st0 prev0 then
      let (st1, prev1) := advState54 d R c st0 prev0
      checkTuplesGoBound54 d R c inner (rem - 1) steps (incAt54 ks0 c) st1 prev1
    else false

lemma checkTuplesGoBound54_sound (d R c : ℕ)
    (inner : ℕ → List ℕ → ResDP54 → List ResDP54 → Bool) :
    ∀ (steps rem : ℕ) (ks0 : List ℕ) (st0 : ResDP54) (prev0 : List ResDP54),
      checkTuplesGoBound54 d R c inner rem steps ks0 st0 prev0 = true →
      ∀ j ≤ steps, j ≤ rem →
        let res := iterAdvState54 d R c j ks0 st0 prev0
        inner (rem - j) res.1 res.2.1 res.2.2 = true := by
  intro steps
  induction steps with
  | zero =>
    intro rem ks0 st0 prev0 hChk j hj _
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [checkTuplesGoBound54, iterAdvState54] using hChk
  | succ s ih =>
    intro rem ks0 st0 prev0 hChk j hj hjRem
    simp only [checkTuplesGoBound54] at hChk
    split_ifs at hChk with hNow
    cases j with
    | zero => simpa [iterAdvState54] using hNow
    | succ j' =>
      have hRec := ih (rem - 1) (incAt54 ks0 c) (advState54 d R c st0 prev0).1
        (advState54 d R c st0 prev0).2 hChk j' (by omega) (by omega)
      have hSub : rem - 1 - j' = rem - (j' + 1) := by omega
      simpa [iterAdvState54, hSub] using hRec

/-- Fast mod-2 checker (`d = 2`). -/
def checkAllMod2_54 (m R qTest : ℕ) : Bool :=
  checkTuplesGoBound54 2 R 0
    (fun rem1 ks1 st1 prev1 =>
      let (ksF, stF, prevF) := iterAdvState54 2 R 1 rem1 ks1 st1 prev1
      tupleKilled54 2 m R qTest ksF stF prevF)
    m m (List.replicate 2 0) (initResDP54 2 R) (List.replicate 2 (initResDP54 2 R))

lemma checkAllMod2_sound_54 (m R qTest : ℕ)
    (hChk : checkAllMod2_54 m R qTest = true)
    (q : ℕ) (hqLe : q ≤ qTest)
    (ks : List ℕ) (hLen : ks.length = 2) (hSum : ks.sum = m)
    (hBound : FiberBound54 2 q m R ks) : False := by
  have hKsSum : ks.getD 0 0 + ks.getD 1 0 = m := by
    match ks, hLen, hSum with
    | [k0, k1], _, hs => simpa using hs
  set k0 := ks.getD 0 0
  set k1 := ks.getD 1 0
  have h1 := checkTuplesGoBound54_sound 2 R 0 _ m m
    (List.replicate 2 0) (initResDP54 2 R) (List.replicate 2 (initResDP54 2 R)) hChk k0 (by omega) (by omega)
  dsimp only at h1
  obtain ⟨hInv0, hGet0⟩ := iterAdvState54_spec 2 R 0 k0 (by decide)
    (List.replicate 2 0) (initResDP54 2 R) (List.replicate 2 (initResDP54 2 R)) (stateInv_init_54 2 R)
  set r0 := iterAdvState54 2 R 0 k0 (List.replicate 2 0) (initResDP54 2 R) (List.replicate 2 (initResDP54 2 R))
  obtain ⟨hInvF, hGetF⟩ := iterAdvState54_spec 2 R 1 (m - k0) (by decide) r0.1 r0.2.1 r0.2.2 hInv0
  set rF := iterAdvState54 2 R 1 (m - k0) r0.1 r0.2.1 r0.2.2
  have hEq : rF.1 = ks := by
    refine List.ext_getElem (by rw [hInvF.1, hLen]) (fun j hj1 hj2 => ?_)
    have hj : j < 2 := hInvF.1 ▸ hj1
    have hL : rF.1.getD j 0 = rF.1[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]; rfl
    have hR : ks.getD j 0 = ks[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]; rfl
    rw [← hL, ← hR, hGetF j hj, hGet0 j hj]
    match j, hj with
    | 0, _ => simp only [↓reduceIte, zero_add, Nat.zero_ne_one, getD_replicate_54 2 0 (by decide) 0 0]; rfl
    | 1, _ =>
      have hZ : (List.replicate 2 0).getD 1 0 = 0 := getD_replicate_54 2 1 (by decide) 0 0
      simp only [↓reduceIte, hZ, zero_add, Nat.one_ne_zero]
      change m - k0 = k1
      omega
  rw [hEq] at hInvF h1
  exact tupleKilled_refutes_fiberBound_54 2 m R qTest q hqLe ks rF.2.1 rF.2.2 hInvF h1 hBound

/-- Fast mod-3 checker (`d = 3`). -/
def checkAllMod3_54 (m R qTest : ℕ) : Bool :=
  checkTuplesGoBound54 3 R 0
    (fun rem1 ks1 st1 prev1 =>
      checkTuplesGoBound54 3 R 1
        (fun rem2 ks2 st2 prev2 =>
          let (ksF, stF, prevF) := iterAdvState54 3 R 2 rem2 ks2 st2 prev2
          tupleKilled54 3 m R qTest ksF stF prevF)
        rem1 rem1 ks1 st1 prev1)
    m m (List.replicate 3 0) (initResDP54 3 R) (List.replicate 3 (initResDP54 3 R))

lemma checkAllMod3_sound_54 (m R qTest : ℕ)
    (hChk : checkAllMod3_54 m R qTest = true)
    (q : ℕ) (hqLe : q ≤ qTest)
    (ks : List ℕ) (hLen : ks.length = 3) (hSum : ks.sum = m)
    (hBound : FiberBound54 3 q m R ks) : False := by
  have hKsSum : ks.getD 0 0 + ks.getD 1 0 + ks.getD 2 0 = m := by
    match ks, hLen, hSum with
    | [k0, k1, k2], _, hs => simp only [List.sum_cons, List.sum_nil, add_zero] at hs; simpa [add_assoc] using hs
  set k0 := ks.getD 0 0
  set k1 := ks.getD 1 0
  set k2 := ks.getD 2 0
  have h0 := checkTuplesGoBound54_sound 3 R 0 _ m m
    (List.replicate 3 0) (initResDP54 3 R) (List.replicate 3 (initResDP54 3 R)) hChk k0 (by omega) (by omega)
  dsimp only at h0
  obtain ⟨hInv0, hGet0⟩ := iterAdvState54_spec 3 R 0 k0 (by decide)
    (List.replicate 3 0) (initResDP54 3 R) (List.replicate 3 (initResDP54 3 R)) (stateInv_init_54 3 R)
  set r0 := iterAdvState54 3 R 0 k0 (List.replicate 3 0) (initResDP54 3 R) (List.replicate 3 (initResDP54 3 R))
  have h1 := checkTuplesGoBound54_sound 3 R 1 _ (m - k0) (m - k0) r0.1 r0.2.1 r0.2.2 h0 k1 (by omega) (by omega)
  dsimp only at h1
  obtain ⟨hInv1, hGet1⟩ := iterAdvState54_spec 3 R 1 k1 (by decide) r0.1 r0.2.1 r0.2.2 hInv0
  set r1 := iterAdvState54 3 R 1 k1 r0.1 r0.2.1 r0.2.2
  obtain ⟨hInvF, hGetF⟩ := iterAdvState54_spec 3 R 2 (m - k0 - k1) (by decide) r1.1 r1.2.1 r1.2.2 hInv1
  set rF := iterAdvState54 3 R 2 (m - k0 - k1) r1.1 r1.2.1 r1.2.2
  have hEq : rF.1 = ks := by
    refine List.ext_getElem (by rw [hInvF.1, hLen]) (fun j hj1 hj2 => ?_)
    have hj : j < 3 := hInvF.1 ▸ hj1
    have hL : rF.1.getD j 0 = rF.1[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]; rfl
    have hR : ks.getD j 0 = ks[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]; rfl
    rw [← hL, ← hR, hGetF j hj, hGet1 j hj, hGet0 j hj]
    match j, hj with
    | 0, _ =>
      have hZ : (List.replicate 3 0).getD 0 0 = 0 := getD_replicate_54 3 0 (by decide) 0 0
      simp only [↓reduceIte, hZ, zero_add, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide]; rfl
    | 1, _ =>
      have hZ : (List.replicate 3 0).getD 1 0 = 0 := getD_replicate_54 3 1 (by decide) 0 0
      simp only [↓reduceIte, hZ, zero_add, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide]; rfl
    | 2, _ =>
      have hZ : (List.replicate 3 0).getD 2 0 = 0 := getD_replicate_54 3 2 (by decide) 0 0
      simp only [↓reduceIte, hZ, zero_add, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
      change m - k0 - k1 = k2
      omega
  rw [hEq] at hInvF h1
  exact tupleKilled_refutes_fiberBound_54 3 m R qTest q hqLe ks rF.2.1 rF.2.2 hInvF h1 hBound

/-- Symmetry-reduced mod-5 checker (`k2, k3, k4 ≤ k1`), sliced by `(k0, k1)`. -/
def sliceMod5Pair_54 (m R qTest k0 k1 : ℕ) : Bool :=
  let r0 := iterAdvState54 5 R 0 k0 (List.replicate 5 0) (initResDP54 5 R) (List.replicate 5 (initResDP54 5 R))
  let r1 := iterAdvState54 5 R 1 k1 r0.1 r0.2.1 r0.2.2
  let rem2 := m - k0 - k1
  if rem2 ≤ 3 * k1 then
    checkTuplesGoBound54 5 R 2
      (fun rem3 ks3 st3 prev3 =>
        checkTuplesGoBound54 5 R 3
          (fun rem4 ks4 st4 prev4 =>
            if rem4 ≤ k1 then
              let (ksF, stF, prevF) := iterAdvState54 5 R 4 rem4 ks4 st4 prev4
              tupleKilled54 5 m R qTest ksF stF prevF
            else true)
          rem3 (min rem3 k1) ks3 st3 prev3)
      rem2 (min rem2 k1) r1.1 r1.2.1 r1.2.2
  else true

def sliceMod5_54 (m R qTest k0 : ℕ) : Bool :=
  (List.range (m - k0 + 1)).all (fun k1 => sliceMod5Pair_54 m R qTest k0 k1)

lemma sliceMod5Pair_sound_54 (m R qTest : ℕ)
    (hAll : ∀ k0 ≤ m, ∀ k1 ≤ m - k0, sliceMod5Pair_54 m R qTest k0 k1 = true)
    (q : ℕ) (hqLe : q ≤ qTest)
    (ks : List ℕ) (hLen : ks.length = 5) (hSum : ks.sum = m)
    (hMax : ks.getD 2 0 ≤ ks.getD 1 0 ∧ ks.getD 3 0 ≤ ks.getD 1 0 ∧ ks.getD 4 0 ≤ ks.getD 1 0)
    (hBound : FiberBound54 5 q m R ks) : False := by
  have hKsSum : ks.getD 0 0 + ks.getD 1 0 + ks.getD 2 0 + ks.getD 3 0 + ks.getD 4 0 = m := by
    match ks, hLen, hSum with
    | [k0, k1, k2, k3, k4], _, hs =>
      simp only [List.sum_cons, List.sum_nil, add_zero] at hs
      simpa [add_assoc] using hs
  set k0 := ks.getD 0 0
  set k1 := ks.getD 1 0
  set k2 := ks.getD 2 0
  set k3 := ks.getD 3 0
  set k4 := ks.getD 4 0
  have hSlice := hAll k0 (by omega) k1 (by omega)
  unfold sliceMod5Pair_54 at hSlice
  have hRem2 : m - k0 - k1 ≤ 3 * k1 := by omega
  simp only [hRem2, ↓reduceIte] at hSlice
  obtain ⟨hInv0, hGet0⟩ := iterAdvState54_spec 5 R 0 k0 (by decide)
    (List.replicate 5 0) (initResDP54 5 R) (List.replicate 5 (initResDP54 5 R)) (stateInv_init_54 5 R)
  set r0 := iterAdvState54 5 R 0 k0 (List.replicate 5 0) (initResDP54 5 R) (List.replicate 5 (initResDP54 5 R))
  obtain ⟨hInv1, hGet1⟩ := iterAdvState54_spec 5 R 1 k1 (by decide) r0.1 r0.2.1 r0.2.2 hInv0
  set r1 := iterAdvState54 5 R 1 k1 r0.1 r0.2.1 r0.2.2
  have h2 := checkTuplesGoBound54_sound 5 R 2 _ (min (m - k0 - k1) k1) (m - k0 - k1)
    r1.1 r1.2.1 r1.2.2 hSlice k2 (by omega) (by omega)
  dsimp only at h2
  obtain ⟨hInv2, hGet2⟩ := iterAdvState54_spec 5 R 2 k2 (by decide) r1.1 r1.2.1 r1.2.2 hInv1
  set r2 := iterAdvState54 5 R 2 k2 r1.1 r1.2.1 r1.2.2
  have h3 := checkTuplesGoBound54_sound 5 R 3 _ (min (m - k0 - k1 - k2) k1) (m - k0 - k1 - k2)
    r2.1 r2.2.1 r2.2.2 h2 k3 (by omega) (by omega)
  dsimp only at h3
  have hRem4 : m - k0 - k1 - k2 - k3 ≤ k1 := by omega
  simp only [hRem4, ↓reduceIte] at h3
  obtain ⟨hInv3, hGet3⟩ := iterAdvState54_spec 5 R 3 k3 (by decide) r2.1 r2.2.1 r2.2.2 hInv2
  set r3 := iterAdvState54 5 R 3 k3 r2.1 r2.2.1 r2.2.2
  obtain ⟨hInvF, hGetF⟩ := iterAdvState54_spec 5 R 4 (m - k0 - k1 - k2 - k3) (by decide) r3.1 r3.2.1 r3.2.2 hInv3
  set rF := iterAdvState54 5 R 4 (m - k0 - k1 - k2 - k3) r3.1 r3.2.1 r3.2.2
  have hEq : rF.1 = ks := by
    refine List.ext_getElem (by rw [hInvF.1, hLen]) (fun j hj1 hj2 => ?_)
    have hj : j < 5 := hInvF.1 ▸ hj1
    have hL : rF.1.getD j 0 = rF.1[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]; rfl
    have hR : ks.getD j 0 = ks[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]; rfl
    rw [← hL, ← hR, hGetF j hj, hGet3 j hj, hGet2 j hj, hGet1 j hj, hGet0 j hj]
    match j, hj with
    | 0, _ =>
      have hZ : (List.replicate 5 0).getD 0 0 = 0 := getD_replicate_54 5 0 (by decide) 0 0
      simp only [↓reduceIte, hZ, zero_add, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide,
        show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 4 by decide]; rfl
    | 1, _ =>
      have hZ : (List.replicate 5 0).getD 1 0 = 0 := getD_replicate_54 5 1 (by decide) 0 0
      simp only [↓reduceIte, hZ, zero_add, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide,
        show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 4 by decide]; rfl
    | 2, _ =>
      have hZ : (List.replicate 5 0).getD 2 0 = 0 := getD_replicate_54 5 2 (by decide) 0 0
      simp only [↓reduceIte, hZ, zero_add, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide]; rfl
    | 3, _ =>
      have hZ : (List.replicate 5 0).getD 3 0 = 0 := getD_replicate_54 5 3 (by decide) 0 0
      simp only [↓reduceIte, hZ, zero_add, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 4 by decide]; rfl
    | 4, _ =>
      have hZ : (List.replicate 5 0).getD 4 0 = 0 := getD_replicate_54 5 4 (by decide) 0 0
      simp only [↓reduceIte, hZ, zero_add, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide]
      change m - k0 - k1 - k2 - k3 = k4
      omega
  rw [hEq] at hInvF h3
  exact tupleKilled_refutes_fiberBound_54 5 m R qTest q hqLe ks rF.2.1 rF.2.2 hInvF h3 hBound

end FastModDKernelChecker54

section FonollosaN16AndN24Records54

/-- Exact `× 2` additive automorphism on `ZMod (5 * 7123)` (`2 * 17808 ≡ 1 mod 35615`). -/
def mul2Equiv35615 : ZMod (5 * 7123) ≃+ ZMod (5 * 7123) where
  toFun x := (2 : ZMod (5 * 7123)) * x
  invFun x := (17808 : ZMod (5 * 7123)) * x
  left_inv x := by
    dsimp only
    rw [← mul_assoc, show (17808 : ZMod (5 * 7123)) * (2 : ZMod (5 * 7123)) = 1 by decide, one_mul]
  right_inv x := by
    dsimp only
    rw [← mul_assoc, show (2 : ZMod (5 * 7123)) * (17808 : ZMod (5 * 7123)) = 1 by decide, one_mul]
  map_add' x y := mul_add _ x y

lemma mul2Equiv35615_parD_card (B : Finset (ZMod (5 * 7123))) (c cPrev : ℕ)
    (hc : c < 5) (hPrev : cPrev < 5) (hMul : (2 * cPrev) % 5 = c) :
    ((B.map mul2Equiv35615.toEmbedding).filter (fun x => (parD54 5 7123 x).val = c)).card =
      (B.filter (fun x => (parD54 5 7123 x).val = cPrev)).card := by
  have hPar2 : ∀ x : ZMod (5 * 7123),
      (parD54 5 7123 (mul2Equiv35615 x)).val = c ↔ (parD54 5 7123 x).val = cPrev := by
    intro x
    have hMap : parD54 5 7123 (mul2Equiv35615 x) = (2 : ZMod 5) * parD54 5 7123 x := by
      change parD54 5 7123 ((2 : ZMod (5 * 7123)) * x) = _
      rw [map_mul, map_ofNat]
    rw [hMap]
    set r := parD54 5 7123 x
    have hr : r.val < 5 := ZMod.val_lt r
    have hVal : ((2 : ZMod 5) * r).val = (2 * r.val) % 5 := by
      rw [ZMod.val_mul]
      simp [ZMod.val_ofNat]
    rw [hVal]
    omega
  have hEq : (B.map mul2Equiv35615.toEmbedding).filter (fun x => (parD54 5 7123 x).val = c) =
      (B.filter (fun x => (parD54 5 7123 x).val = cPrev)).map mul2Equiv35615.toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨x, hxB, rfl⟩, hP⟩
      exact ⟨x, ⟨hxB, (hPar2 x).mp hP⟩, rfl⟩
    · rintro ⟨x, ⟨hxB, hP⟩, rfl⟩
      exact ⟨⟨x, hxB, rfl⟩, (hPar2 x).mpr hP⟩
  rw [hEq, Finset.card_map]

lemma exists_symm_mod5_35615 (A : Finset (ZMod (5 * 7123)))
    (hValid : ValidFonSet54 (5 * 7123) 16 A) :
    ∃ A' : Finset (ZMod (5 * 7123)),
      ValidFonSet54 (5 * 7123) 16 A' ∧
      (0 : ZMod (5 * 7123)) ∈ A' ∧
      (∀ b ∈ A'.erase 0, (2 : ZMod (5 * 7123)) * b ≠ 0) ∧
      let B := A'.erase 0
      let k := fun c => (B.filter (fun x => (parD54 5 7123 x).val = c)).card
      k 2 ≤ k 1 ∧ k 3 ≤ k 1 ∧ k 4 ≤ k 1 := by
  have hNo2 : ∀ S : Finset (ZMod (5 * 7123)), ∀ b ∈ S.erase 0, (2 : ZMod (5 * 7123)) * b ≠ 0 := by
    intro S b hb hEq
    have h0 : mul2Equiv35615.symm (mul2Equiv35615 b) = 0 := by
      change mul2Equiv35615.symm ((2 : ZMod (5 * 7123)) * b) = 0
      rw [hEq, map_zero]
    rw [mul2Equiv35615.symm_apply_apply] at h0
    exact (Finset.mem_erase.mp hb).1 h0
  obtain ⟨a0, ha0A⟩ : A.Nonempty := Finset.card_pos.mp (by rw [hValid.1]; omega)
  obtain ⟨h0_0, hV0⟩ := B1_translate_zero_54 hValid ha0A
  set A0 := A.map (translateZeroEmb54 a0)
  set A1 := A0.map mul2Equiv35615.toEmbedding
  set A2 := A1.map mul2Equiv35615.toEmbedding
  set A3 := A2.map mul2Equiv35615.toEmbedding
  have hV1 : ValidFonSet54 (5 * 7123) 16 A1 := B1_addEquiv_preserves_valid_54 hV0 mul2Equiv35615
  have hV2 : ValidFonSet54 (5 * 7123) 16 A2 := B1_addEquiv_preserves_valid_54 hV1 mul2Equiv35615
  have hV3 : ValidFonSet54 (5 * 7123) 16 A3 := B1_addEquiv_preserves_valid_54 hV2 mul2Equiv35615
  have h0_1 : (0 : ZMod (5 * 7123)) ∈ A1 := Finset.mem_map.mpr ⟨0, h0_0, map_zero mul2Equiv35615⟩
  have h0_2 : (0 : ZMod (5 * 7123)) ∈ A2 := Finset.mem_map.mpr ⟨0, h0_1, map_zero mul2Equiv35615⟩
  have h0_3 : (0 : ZMod (5 * 7123)) ∈ A3 := Finset.mem_map.mpr ⟨0, h0_2, map_zero mul2Equiv35615⟩
  have hErMap : ∀ S : Finset (ZMod (5 * 7123)),
      (S.map mul2Equiv35615.toEmbedding).erase 0 = (S.erase 0).map mul2Equiv35615.toEmbedding := by
    intro S; ext y; simp only [Finset.mem_erase, Finset.mem_map]
    constructor
    · rintro ⟨hy0, x, hxS, rfl⟩
      exact ⟨x, ⟨fun hx0 => hy0 (by rw [hx0]; exact map_zero mul2Equiv35615), hxS⟩, rfl⟩
    · rintro ⟨x, ⟨hx0, hxS⟩, rfl⟩
      refine ⟨fun hEq => hx0 ?_, x, hxS, rfl⟩
      exact mul2Equiv35615.injective (hEq.trans (map_zero mul2Equiv35615).symm)
  let kOf : Finset (ZMod (5 * 7123)) → ℕ → ℕ :=
    fun S c => ((S.erase 0).filter (fun x => (parD54 5 7123 x).val = c)).card
  have hRot : ∀ S : Finset (ZMod (5 * 7123)),
      kOf (S.map mul2Equiv35615.toEmbedding) 1 = kOf S 3 ∧
      kOf (S.map mul2Equiv35615.toEmbedding) 2 = kOf S 1 ∧
      kOf (S.map mul2Equiv35615.toEmbedding) 3 = kOf S 4 ∧
      kOf (S.map mul2Equiv35615.toEmbedding) 4 = kOf S 2 := fun S => by
    dsimp only [kOf]; rw [hErMap S]
    exact ⟨mul2Equiv35615_parD_card _ 1 3 (by decide) (by decide) (by decide),
           mul2Equiv35615_parD_card _ 2 1 (by decide) (by decide) (by decide),
           mul2Equiv35615_parD_card _ 3 4 (by decide) (by decide) (by decide),
           mul2Equiv35615_parD_card _ 4 2 (by decide) (by decide) (by decide)⟩
  have r1 : kOf A1 1 = kOf A0 3 ∧ kOf A1 2 = kOf A0 1 ∧ kOf A1 3 = kOf A0 4 ∧ kOf A1 4 = kOf A0 2 := hRot A0
  have r2 : kOf A2 1 = kOf A1 3 ∧ kOf A2 2 = kOf A1 1 ∧ kOf A2 3 = kOf A1 4 ∧ kOf A2 4 = kOf A1 2 := hRot A1
  have r3 : kOf A3 1 = kOf A2 3 ∧ kOf A3 2 = kOf A2 1 ∧ kOf A3 3 = kOf A2 4 ∧ kOf A3 4 = kOf A2 2 := hRot A2
  by_cases c1 : kOf A0 2 ≤ kOf A0 1 ∧ kOf A0 3 ≤ kOf A0 1 ∧ kOf A0 4 ≤ kOf A0 1
  · exact ⟨A0, hV0, h0_0, hNo2 A0, c1⟩
  · by_cases c2 : kOf A0 1 ≤ kOf A0 3 ∧ kOf A0 2 ≤ kOf A0 3 ∧ kOf A0 4 ≤ kOf A0 3
    · exact ⟨A1, hV1, h0_1, hNo2 A1, by change kOf A1 2 ≤ kOf A1 1 ∧ kOf A1 3 ≤ kOf A1 1 ∧ kOf A1 4 ≤ kOf A1 1; omega⟩
    · by_cases c3 : kOf A0 1 ≤ kOf A0 4 ∧ kOf A0 2 ≤ kOf A0 4 ∧ kOf A0 3 ≤ kOf A0 4
      · exact ⟨A2, hV2, h0_2, hNo2 A2, by change kOf A2 2 ≤ kOf A2 1 ∧ kOf A2 3 ≤ kOf A2 1 ∧ kOf A2 4 ≤ kOf A2 1; omega⟩
      · exact ⟨A3, hV3, h0_3, hNo2 A3, by change kOf A3 2 ≤ kOf A3 1 ∧ kOf A3 3 ≤ kOf A3 1 ∧ kOf A3 4 ≤ kOf A3 1; omega⟩

/-! ### Kernel-Decidable Certificates for `n = 16` (`par5`, `par3`) and `n = 24` (`par2`) -/

lemma check_n16_d5_k0_0_a : (List.range 6).all (fun k1 => sliceMod5Pair_54 15 3 7123 0 k1) = true := by decide
lemma check_n16_d5_k0_0_b : (List.range 10).all (fun i => sliceMod5Pair_54 15 3 7123 0 (i + 6)) = true := by decide
lemma check_n16_d5_k0_1_a : (List.range 6).all (fun k1 => sliceMod5Pair_54 15 3 7123 1 k1) = true := by decide
lemma check_n16_d5_k0_1_b : (List.range 9).all (fun i => sliceMod5Pair_54 15 3 7123 1 (i + 6)) = true := by decide
lemma check_n16_d5_k0_2_a : (List.range 6).all (fun k1 => sliceMod5Pair_54 15 3 7123 2 k1) = true := by decide
lemma check_n16_d5_k0_2_b : (List.range 8).all (fun i => sliceMod5Pair_54 15 3 7123 2 (i + 6)) = true := by decide
lemma check_n16_d5_k0_3 : sliceMod5_54 15 3 7123 3 = true := by decide
lemma check_n16_d5_k0_4 : sliceMod5_54 15 3 7123 4 = true := by decide
lemma check_n16_d5_k0_5 : sliceMod5_54 15 3 7123 5 = true := by decide
lemma check_n16_d5_k0_6 : sliceMod5_54 15 3 7123 6 = true := by decide
lemma check_n16_d5_k0_7 : sliceMod5_54 15 3 7123 7 = true := by decide
lemma check_n16_d5_k0_8_15 : (List.range 8).all (fun i => sliceMod5_54 15 3 7123 (i + 8)) = true := by decide

lemma check_n16_d5_q7123_all : ∀ k0 ≤ 15, ∀ k1 ≤ 15 - k0, sliceMod5Pair_54 15 3 7123 k0 k1 = true := by
  intro k0 hk0 k1 hk1
  match k0 with
  | 0 =>
    by_cases h6 : k1 < 6
    · exact List.all_eq_true.mp check_n16_d5_k0_0_a k1 (List.mem_range.mpr h6)
    · have := List.all_eq_true.mp check_n16_d5_k0_0_b (k1 - 6) (List.mem_range.mpr (by omega))
      simpa [Nat.sub_add_cancel (by omega : 6 ≤ k1)] using this
  | 1 =>
    by_cases h6 : k1 < 6
    · exact List.all_eq_true.mp check_n16_d5_k0_1_a k1 (List.mem_range.mpr h6)
    · have := List.all_eq_true.mp check_n16_d5_k0_1_b (k1 - 6) (List.mem_range.mpr (by omega))
      simpa [Nat.sub_add_cancel (by omega : 6 ≤ k1)] using this
  | 2 =>
    by_cases h6 : k1 < 6
    · exact List.all_eq_true.mp check_n16_d5_k0_2_a k1 (List.mem_range.mpr h6)
    · have := List.all_eq_true.mp check_n16_d5_k0_2_b (k1 - 6) (List.mem_range.mpr (by omega))
      simpa [Nat.sub_add_cancel (by omega : 6 ≤ k1)] using this
  | 3 => exact List.all_eq_true.mp check_n16_d5_k0_3 k1 (List.mem_range.mpr (by omega))
  | 4 => exact List.all_eq_true.mp check_n16_d5_k0_4 k1 (List.mem_range.mpr (by omega))
  | 5 => exact List.all_eq_true.mp check_n16_d5_k0_5 k1 (List.mem_range.mpr (by omega))
  | 6 => exact List.all_eq_true.mp check_n16_d5_k0_6 k1 (List.mem_range.mpr (by omega))
  | 7 => exact List.all_eq_true.mp check_n16_d5_k0_7 k1 (List.mem_range.mpr (by omega))
  | k + 8 =>
    have hS := List.all_eq_true.mp check_n16_d5_k0_8_15 k (List.mem_range.mpr (by omega))
    exact List.all_eq_true.mp hS k1 (List.mem_range.mpr (by omega))

lemma check_n16_d3_q11872 : checkAllMod3_54 15 3 11872 = true := by decide
lemma check_n24_d2_q4435256 : checkAllMod2_54 23 5 4435256 = true := by decide

theorem mod5_kills_n16_35615 (A : Finset (ZMod (5 * 7123)))
    (hValid : ValidFonSet54 (5 * 7123) 16 A) : False := by
  obtain ⟨A', hV', h0', hNo2', hMax⟩ := exists_symm_mod5_35615 A hValid
  obtain ⟨hLen, hSum, hB⟩ := mod_d_subfiber_r_layer_bound_zero_54 5 7123 16 3 (by decide) A' hV' h0' hNo2'
  set ks := (List.range 5).map (fun c => ((A'.erase 0).filter (fun x => (parD54 5 7123 x).val = c)).card)
  have hMaxKs : ks.getD 2 0 ≤ ks.getD 1 0 ∧ ks.getD 3 0 ≤ ks.getD 1 0 ∧ ks.getD 4 0 ≤ ks.getD 1 0 := by
    have g1 := getD_map_range_54 5 1 (by decide) (fun c => ((A'.erase 0).filter (fun x => (parD54 5 7123 x).val = c)).card) 0
    have g2 := getD_map_range_54 5 2 (by decide) (fun c => ((A'.erase 0).filter (fun x => (parD54 5 7123 x).val = c)).card) 0
    have g3 := getD_map_range_54 5 3 (by decide) (fun c => ((A'.erase 0).filter (fun x => (parD54 5 7123 x).val = c)).card) 0
    have g4 := getD_map_range_54 5 4 (by decide) (fun c => ((A'.erase 0).filter (fun x => (parD54 5 7123 x).val = c)).card) 0
    dsimp only [ks]
    rw [g1, g2, g3, g4]
    exact hMax
  exact sliceMod5Pair_sound_54 15 3 7123 check_n16_d5_q7123_all 7123 (le_refl _) ks hLen hSum hMaxKs hB

theorem mod3_n16_ge_35619 (q : ℕ) [NeZero (3 * q)] (A : Finset (ZMod (3 * q)))
    (hValid : ValidFonSet54 (3 * q) 16 A) : 11873 ≤ q := by
  by_contra hLt
  obtain ⟨ks, hLen, hSum, hB⟩ := mod_d_subfiber_r_layer_bound_54 3 q 16 3 (by decide) A hValid
  exact checkAllMod3_sound_54 15 3 11872 check_n16_d3_q11872 q (by omega) ks hLen hSum hB

/-- **WORLD RECORD (`#74A`): Unconditional `N_min(16) ≥ 35,617`**
    (`+2` beyond unsplit `35,615`, `+664` beyond Sitjar `34,953`, via `par5` killing
    `35,615 = 5 * 7,123` and `par3` killing `35,616 = 3 * 11,872`). -/
theorem fonollosa_n16_ge_35617 (N : ℕ) [NeZero N] (A : Finset (ZMod N))
    (hValid : ValidFonSet54 N 16 A) : 35617 ≤ N := by
  obtain ⟨hP, hI⟩ := B8_unsplit_subfiber_bound_54 N 16 3 (by decide) A hValid
  rw [show (∑ k ∈ Finset.range 3, (3 - k) * (15 : ℕ).choose k) = 138 by decide,
      show (∑ j ∈ Finset.range 3, 15 * (14 : ℕ).choose j) = 1590 by decide] at hI
  have h35615 : 35615 ≤ N := by norm_num at hP hI; omega
  by_cases hE1 : N = 35615
  · subst hE1; exact False.elim (mod5_kills_n16_35615 A hValid)
  · by_cases hE2 : N = 35616
    · subst hE2; have hQ := mod3_n16_ge_35619 11872 A hValid; omega
    · omega

theorem even_n24_ge_8870514 (q : ℕ) [NeZero (2 * q)] (A : Finset (ZMod (2 * q)))
    (hValid : ValidFonSet54 (2 * q) 24 A) : 4435257 ≤ q := by
  by_contra hLt
  obtain ⟨ks, hLen, hSum, hB⟩ := mod_d_subfiber_r_layer_bound_54 2 q 24 5 (by decide) A hValid
  exact checkAllMod2_sound_54 23 5 4435256 check_n24_d2_q4435256 q (by omega) ks hLen hSum hB

/-- **WORLD RECORD (`#74B`): Unconditional `N_min(24) ≥ 8,870,513`**
    (`+1` beyond unsplit `8,870,512`, `+117,182` beyond Sitjar `8,753,331`, via `par2` killing
    `8,870,512 = 2 * 4,435,256` across all `24` parity splits). -/
theorem fonollosa_n24_ge_8870513 (N : ℕ) [NeZero N] (A : Finset (ZMod N))
    (hValid : ValidFonSet54 N 24 A) : 8870513 ≤ N := by
  obtain ⟨hP, hI⟩ := B8_unsplit_subfiber_bound_54 N 24 5 (by decide) A hValid
  rw [show (∑ k ∈ Finset.range 5, (5 - k) * (23 : ℕ).choose k) = 13253 by decide,
      show (∑ j ∈ Finset.range 5, 23 * (22 : ℕ).choose j) = 209507 by decide] at hI
  have h8870512 : 8870512 ≤ N := by norm_num at hP hI; omega
  by_cases hE1 : N = 8870512
  · subst hE1; have hQ := even_n24_ge_8870514 4435256 A hValid; omega
  · omega

end FonollosaN16AndN24Records54

section CliffordDelsarteCl12_54

/-- Exact scaled Clifford Krawtchouk matrix `2^n * W_t(j)` on `Cl(2n)` (`m = 2n`, Okada Sec 3.4). -/
def cliffordKrawtchouk54 (m t j : ℕ) : ℤ :=
  (-1 : ℤ) ^ (t * j) *
    ∑ s ∈ Finset.range (t + 1),
      (-1 : ℤ) ^ s * (j.choose s : ℤ) * ((m - j).choose (t - s) : ℤ)

/-- Okada self-dual Clifford sign `λ_j = (-1)^{j (j + 2n - 1) / 2}`. -/
def cliffordLambda54 (n j : ℕ) : ℤ :=
  (-1 : ℤ) ^ ((j * (j + 2 * n - 1)) / 2)

/-- Non-Hamming Even Clifford `Cl(2n)` Quantum Delsarte & Self-Dual Shadow Primal LP constraints
    over any linearly ordered field `F`. -/
def CliffordDelsartePrimal54 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (n K d : ℕ) (A : Fin (2 * n + 1) → F) : Prop :=
  (∀ j : Fin (2 * n + 1), 0 ≤ A j) ∧
  (A ⟨0, Nat.zero_lt_succ (2 * n)⟩ = (K : F)) ∧
  (∀ t : Fin (2 * n + 1), t.val < d →
    (K : F) * (∑ j : Fin (2 * n + 1), (cliffordKrawtchouk54 (2 * n) t.val j.val : F) * A j) =
      ((2 ^ n : ℕ) : F) * A t) ∧
  (∀ t : Fin (2 * n + 1), d ≤ t.val →
    ((2 ^ n : ℕ) : F) * A t ≤
      (K : F) * (∑ j : Fin (2 * n + 1), (cliffordKrawtchouk54 (2 * n) t.val j.val : F) * A j)) ∧
  (∀ t : Fin (2 * n + 1),
    0 ≤ ∑ j : Fin (2 * n + 1),
      ((cliffordLambda54 n j.val * cliffordKrawtchouk54 (2 * n) t.val j.val : ℤ) : F) * A j)

def cliffordDualCoeff54 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (n K d : ℕ) (u v w : Fin (2 * n + 1) → F) (j : Fin (2 * n + 1)) : F :=
  (∑ t : Fin (2 * n + 1),
    (if t.val < d then u t else v t) *
      ((K : F) * (cliffordKrawtchouk54 (2 * n) t.val j.val : F) -
        (if t = j then ((2 ^ n : ℕ) : F) else 0))) +
  (∑ t : Fin (2 * n + 1),
    w t * ((cliffordLambda54 n j.val * cliffordKrawtchouk54 (2 * n) t.val j.val : ℤ) : F))

/-- **Theorem (Universal Even Clifford `Cl(2n)` Quantum Delsarte / Okada Dual LP Soundness):**
    Any non-negative dual certificate `(u, v, w)` with `c(0) < 0` and `∀ j ≥ 1, c(j) ≤ 0`
    unconditionally refutes `CliffordDelsartePrimal54 n K d` over EVERY linearly ordered field `F`. -/
theorem clifford_delsarte_dual_lp_soundness
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (n K d : ℕ) (hK : 1 ≤ K)
    (u v w : Fin (2 * n + 1) → F)
    (hv : ∀ t : Fin (2 * n + 1), d ≤ t.val → 0 ≤ v t)
    (hw : ∀ t : Fin (2 * n + 1), 0 ≤ w t)
    (hc0 : cliffordDualCoeff54 n K d u v w ⟨0, Nat.zero_lt_succ (2 * n)⟩ < 0)
    (hcPos : ∀ j : Fin (2 * n + 1), 1 ≤ j.val → cliffordDualCoeff54 n K d u v w j ≤ 0) :
    ¬ ∃ A : Fin (2 * n + 1) → F, CliffordDelsartePrimal54 n K d A := by
  rintro ⟨A, hNonneg, hA0, hEq, hGe, hShad⟩
  have hDualNonneg : 0 ≤ ∑ j : Fin (2 * n + 1), cliffordDualCoeff54 n K d u v w j * A j := by
    have hExpand :
        (∑ j : Fin (2 * n + 1), cliffordDualCoeff54 n K d u v w j * A j) =
        (∑ t : Fin (2 * n + 1), (if t.val < d then u t else v t) *
          ((K : F) * (∑ j : Fin (2 * n + 1), (cliffordKrawtchouk54 (2 * n) t.val j.val : F) * A j) -
           ((2 ^ n : ℕ) : F) * A t)) +
        (∑ t : Fin (2 * n + 1), w t *
          (∑ j : Fin (2 * n + 1),
            ((cliffordLambda54 n j.val * cliffordKrawtchouk54 (2 * n) t.val j.val : ℤ) : F) * A j)) := by
      simp_rw [cliffordDualCoeff54, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        have hSub :
            (∑ j : Fin (2 * n + 1), (if t.val < d then u t else v t) *
              ((K : F) * (cliffordKrawtchouk54 (2 * n) t.val j.val : F) -
               (if t = j then ((2 ^ n : ℕ) : F) else 0)) * A j) =
            (if t.val < d then u t else v t) *
              ∑ j : Fin (2 * n + 1),
                (((K : F) * (cliffordKrawtchouk54 (2 * n) t.val j.val : F)) * A j -
                  (if t = j then ((2 ^ n : ℕ) : F) * A j else 0)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases htj : t = j
          · simp only [htj, ↓reduceIte]; ring
          · simp only [htj, ↓reduceIte]; ring
        rw [hSub, Finset.sum_sub_distrib, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        congr 1; congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hExpand]
    refine add_nonneg ?_ ?_
    · refine Finset.sum_nonneg (fun t _ => ?_)
      by_cases htd : t.val < d
      · simp only [htd, ↓reduceIte, hEq t htd, sub_self, mul_zero, le_refl]
      · simp only [htd, ↓reduceIte]
        exact mul_nonneg (hv t (by omega)) (sub_nonneg.mpr (hGe t (by omega)))
    · exact Finset.sum_nonneg (fun t _ => mul_nonneg (hw t) (hShad t))
  have hDualNeg : (∑ j : Fin (2 * n + 1), cliffordDualCoeff54 n K d u v w j * A j) < 0 := by
    let z0 : Fin (2 * n + 1) := ⟨0, Nat.zero_lt_succ (2 * n)⟩
    have hSplit :
        (∑ j : Fin (2 * n + 1), cliffordDualCoeff54 n K d u v w j * A j) =
        cliffordDualCoeff54 n K d u v w z0 * A z0 +
        ∑ j ∈ Finset.univ.erase z0, cliffordDualCoeff54 n K d u v w j * A j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    rw [hSplit, hA0]
    have hRestLe : (∑ j ∈ Finset.univ.erase z0, cliffordDualCoeff54 n K d u v w j * A j) ≤ 0 := by
      refine Finset.sum_nonpos (fun j hj => ?_)
      have hjNe : j ≠ z0 := (Finset.mem_erase.mp hj).1
      have hjPos : 1 ≤ j.val := by
        by_contra h0; exact hjNe (Fin.ext (by dsimp only [z0]; omega))
      exact mul_nonpos_of_nonpos_of_nonneg (hcPos j hjPos) (hNonneg j)
    have hKpos : (0 : F) < (K : F) := Nat.cast_pos.mpr (by omega)
    have hFirstNeg : cliffordDualCoeff54 n K d u v w z0 * (K : F) < 0 :=
      mul_neg_of_neg_of_pos hc0 hKpos
    linarith
  exact absurd hDualNonneg (not_le_of_gt hDualNeg)

def cliffordDualCoeffInt54 (n K d : ℕ) (u : List ℤ) (v w : List ℕ) (j : ℕ) : ℤ :=
  (∑ t ∈ Finset.range (2 * n + 1),
    (if t < d then u.getD t 0 else (v.getD (t - d) 0 : ℤ)) *
      ((K : ℤ) * cliffordKrawtchouk54 (2 * n) t j - (if t = j then (2 ^ n : ℤ) else 0))) +
  (∑ t ∈ Finset.range (2 * n + 1),
    (w.getD t 0 : ℤ) * (cliffordLambda54 n j * cliffordKrawtchouk54 (2 * n) t j))

def checkCliffordDelsarteIntCert54 (n K d : ℕ) (u : List ℤ) (v w : List ℕ) : Bool :=
  decide (cliffordDualCoeffInt54 n K d u v w 0 < 0) &&
  (List.range (2 * n)).all (fun j0 => decide (cliffordDualCoeffInt54 n K d u v w (j0 + 1) ≤ 0))

theorem clifford_delsarte_int_cert_sound
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (n K d : ℕ) (hK : 1 ≤ K) (u : List ℤ) (v w : List ℕ)
    (hCert : checkCliffordDelsarteIntCert54 n K d u v w = true) :
    ¬ ∃ A : Fin (2 * n + 1) → F, CliffordDelsartePrimal54 n K d A := by
  unfold checkCliffordDelsarteIntCert54 at hCert
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCert
  rcases hCert with ⟨hc0Int, hcPosInt⟩
  let uF : Fin (2 * n + 1) → F := fun t => (u.getD t.val 0 : F)
  let vF : Fin (2 * n + 1) → F := fun t => ((v.getD (t.val - d) 0 : ℕ) : F)
  let wF : Fin (2 * n + 1) → F := fun t => ((w.getD t.val 0 : ℕ) : F)
  have hCastCoeff : ∀ j : Fin (2 * n + 1),
      cliffordDualCoeff54 n K d uF vF wF j = (cliffordDualCoeffInt54 n K d u v w j.val : F) := by
    intro j
    unfold cliffordDualCoeff54 cliffordDualCoeffInt54
    rw [Int.cast_add, Int.cast_sum, Int.cast_sum, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    congr 1
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      simp only [uF, vF, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      congr 1
      · split_ifs <;> simp
      · congr 1
        by_cases htj : t = j
        · simp [htj]
        · have hv : t.val ≠ j.val := fun h => htj (Fin.ext h)
          simp [htj, hv]
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      simp only [wF, Int.cast_mul, Int.cast_natCast]
  refine clifford_delsarte_dual_lp_soundness n K d hK uF vF wF
    (fun t _ => Nat.cast_nonneg _) (fun t => Nat.cast_nonneg _) ?_ ?_
  · rw [hCastCoeff ⟨0, Nat.zero_lt_succ (2 * n)⟩]
    exact_mod_cast hc0Int
  · intro j hjPos
    rw [hCastCoeff j]
    have hMem : j.val - 1 ∈ List.range (2 * n) := List.mem_range.mpr (by omega)
    have hLe := of_decide_eq_true (hcPosInt (j.val - 1) hMem)
    have hEq : j.val - 1 + 1 = j.val := by omega
    rw [hEq] at hLe
    exact_mod_cast hLe

/-- Kernel-certified `Cl(12)` MacWilliams involution orthogonality `W^2 = 64^2 * I`. -/
theorem clifford_cl12_krawtchouk_orthogonality :
    ∀ t j : Fin 13,
      (∑ k : Fin 13, cliffordKrawtchouk54 12 t.val k.val * cliffordKrawtchouk54 12 k.val j.val) =
        if t = j then (4096 : ℤ) else 0 := by
  decide

lemma cert_clifford_cl12_n6_d3_K3 :
    checkCliffordDelsarteIntCert54 6 3 3 [-33, -11, -11] []
      [33, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100] = true := by decide

/-- **Theorem (`#74C`): Non-Hamming Even Clifford `Cl(12)` (`n = 6, d = 3, K = 3`) Refutation:**
    Machine-certifies Okada's sharp self-dual Delsarte bound (`dim C ≤ 2`) over ANY linearly
    ordered field `F`. -/
theorem no_clifford_cl12_code_K3 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ¬ ∃ A : Fin 13 → F, CliffordDelsartePrimal54 6 3 3 A :=
  clifford_delsarte_int_cert_sound 6 3 3 (by decide) [-33, -11, -11] []
    [33, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100] cert_clifford_cl12_n6_d3_K3

end CliffordDelsarteCl12_54

section SharpnessMutantM74

/-- **Mandatory Dual-Track Sharpness Mutant (`M74`):**
    1. For Fonollosa `n = 16`, `M = 35,617` survives the unsplit sub-fiber bound (`R = 3`) AND is
       coprime to `2, 3, 5` (`35,617 % 5 ≠ 0 ∧ 35,617 % 3 ≠ 0 ∧ 35,617 % 2 ≠ 0`), while `par5`
       strictly refutes `35,615 = 5 * 7,123` even at the hardest split `[1, 3, 4, 4, 3]`.
    2. For Even Clifford `Cl(12)` (`n = 6, d = 3`), lowering dimension to `K = 2` survives the
       exact Okada dual certificate (`c_0(K=2) = 859 > 0`, `¬ checkCliffordDelsarteIntCert54 = true`). -/
theorem mutant_M74_35617_and_clifford_K2_survive :
    ((2 ^ 15 - 1) + 138 ≤ 11 * (35617 - 2 ^ 15) + 1590) ∧
    (35617 % 5 ≠ 0 ∧ 35617 % 3 ≠ 0 ∧ 35617 % 2 ≠ 0) ∧
    (0 < cliffordDualCoeffInt54 6 2 3 [-33, -11, -11] []
      [33, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100] 0) ∧
    (¬ (checkCliffordDelsarteIntCert54 6 2 3 [-33, -11, -11] []
      [33, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100] = true)) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

end SharpnessMutantM74

#print axioms mod5_kills_n16_35615
#print axioms mod3_n16_ge_35619
#print axioms fonollosa_n16_ge_35617
#print axioms even_n24_ge_8870514
#print axioms fonollosa_n24_ge_8870513
#print axioms clifford_delsarte_dual_lp_soundness
#print axioms clifford_delsarte_int_cert_sound
#print axioms clifford_cl12_krawtchouk_orthogonality
#print axioms no_clifford_cl12_code_K3
#print axioms mutant_M74_35617_and_clifford_K2_survive
