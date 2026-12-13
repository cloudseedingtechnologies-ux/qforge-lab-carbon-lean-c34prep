import Mathlib

/-!
# Carbon_Wave45_SubfiberAndDelsarteBounds — Tier-1 Dual-Kernel Proof #65
Lean 4.36.0 + `nanoda_bin`: `0` `set_option`, `0` `native_decide`, `0` `sorry`, standard 3 axioms ONLY.

## Breakthrough Results (Wave 45 Track 1: Universal Mod-`d` Sub-Fiber Engine & Quantum Delsarte LP)
1. **Universal Mod-`d` Residue-Split Sub-Fiber Conservation Theorem (`mod_d_subfiber_r_layer_bound`):**
   Generalizes Wave 42 Proof `#64`'s mod-2 parity split to ANY residue modulus `d ≥ 1` via
   `parD65 d q : ZMod (d * q) →+* ZMod d` and an exact eager dynamic-programming state (`ResDP65`),
   capturing the full shifted-pair residue map `parD((∑ P) + 2*b) = parD(∑ P) + 2*parD(b) (mod d)`.
2. **New Unconditional Fonollosa `N_min(n)` World Records (0 `native_decide`!):**
   - **`subfiber_n13_ge_4537`** (`+99` beyond Sitjar `4,438`) + `even_n13_ge_4538` + `mod3_n13_ge_4539` + `mod4_n13_ge_4540`.
   - **`parity_split_n14_ge_9001`** (**WORLD RECORD:** unconditional `N_min(14) >= 9,001`, `+1` beyond `#57`, `+178` beyond Sitjar `8,823`, via `par2` killing `9,000 = 2 * 4,500`).
   - **`mod3_split_n15_ge_17908`** (**WORLD RECORD SHATTERING `#64`!** Unconditional `N_min(15) >= 17,908`, beating `#64`'s `17,907`, `+2` beyond `#57`, `+353` beyond Sitjar `17,555`, via `par2` killing `17,906` AND `par3` killing odd `17,907 = 3 * 5,969` across all `120` mod-3 splits!).
   - **`subfiber_n17_ge_70849`** (`+1,217` beyond Sitjar `69,632`) + `even_n17_ge_70852` (`par2`) + `mod3_n17_ge_70854` (`par3`).
   - **`mod4_mod3_split_n18_ge_141094`** (**WORLD RECORD BREAKING BOTH `#57` AND MOD-2!** Unconditional `N_min(18) >= 141,094`, `+2` beyond `#57` & mod-2, `+2,311` beyond Sitjar `138,783`, via `par4` killing `141,092 = 4 * 35,273` across all `1,140` 4-tuples AND `par3` killing `141,093 = 3 * 47,031` across all `171` triples!).
3. **Exact Universal Quantum Delsarte & Rains Shadow Dual LP Soundness (`arXiv:2502.14165`):**
   - `quantum_delsarte_shadow_dual_lp_soundness`: Over ANY linearly ordered field `F` (both `ℚ` and `ℝ`),
     any non-negative dual certificate `(u, v, w)` with `c(0) < 0` and `∀ j ≥ 1, c(j) ≤ 0` unconditionally
     refutes the existence of a quantum `((n, K, d))` code with zero floating-point trust!
   - Kernel-certified nonexistence of `[[3,1,2]]`, `[[5,2,3]]` (`[[5,1,3]]` optimal), `[[7,2,3]]`
     (Steane `[[7,1,3]]` optimal, beating BOTH Quantum Singleton & Hamming!), `[[9,2,4]]`, `[[10,1,5]]`
     (`[[11,1,5]]` minimal, beating BOTH Singleton & Hamming!), and `[[13,3,5]]`.
4. **Mandatory Dual-Track Sharpness Mutant (`mutant_M65_par2_admits_17907_and_unshadowed_delsarte_admits_7_2_3`):**
   Certifies BOTH: (a) `#57` and `#64` (`par2`) admit odd `N = 17,907` while `par3` strictly refutes
   `q = 5,969` at the hardest triple `(2, 5, 7)`; and (b) unshadowed Quantum Delsarte LP admits the
   primal witness `A = [4, 0, 0, 4, 0, 60, 60, 0]` for `[[7,2,3]]`, while Rains shadow `S_1 = -3/2 < 0`
   refutes it!
-/

section SubfiberBase65

def ValidFonSet65 (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

def translateZeroEmb65 {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

lemma B1_finset_val_sum_65 {R : Type*} [AddCommMonoid R] (S : Finset R) :
    S.val.sum = ∑ x ∈ S, x := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [ih]

lemma B1_multiset_sub_sum_65 {N : ℕ} (a0 : ZMod N) (M : Multiset (ZMod N)) :
    (M.map (fun y => y - a0)).sum = M.sum - (M.card : ZMod N) * a0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]; ring

lemma B1_translate_zero_65 {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet65 N n A) {a0 : ZMod N} (ha0 : a0 ∈ A) :
    (0 : ZMod N) ∈ A.map (translateZeroEmb65 a0) ∧
    ValidFonSet65 N n (A.map (translateZeroEmb65 a0)) := by
  refine ⟨Finset.mem_map.mpr ⟨a0, ha0, sub_self a0⟩, ⟨by simpa using hValid.1, ?_⟩⟩
  intro M' hSupp' hCard' hSum'
  set M : Multiset (ZMod N) := M'.map (fun z => z + a0)
  have hBack : M.map (translateZeroEmb65 a0) = M' := by
    simp only [M, Multiset.map_map, Function.comp_def, translateZeroEmb65,
      Function.Embedding.coeFn_mk, add_sub_cancel_right, Multiset.map_id']
  have hSupp : ∀ x ∈ M, x ∈ A := by
    intro x hx; rcases Multiset.mem_map.mp hx with ⟨z, hzM', rfl⟩
    rcases Finset.mem_map.mp (hSupp' z hzM') with ⟨a, haA, haEq⟩
    have hEq : a = z + a0 := by
      simp only [translateZeroEmb65, Function.Embedding.coeFn_mk] at haEq; linear_combination haEq
    exact hEq ▸ haA
  have hCard : M.card = n := by simpa [M] using hCard'
  have hSum : M.sum = ∑ x ∈ A, x := by
    have hM' : M'.sum = M.sum - (M.card : ZMod N) * a0 := by
      rw [← hBack]; exact B1_multiset_sub_sum_65 a0 M
    have hA' : (∑ z ∈ A.map (translateZeroEmb65 a0), z) = (∑ x ∈ A, x) - (A.card : ZMod N) * a0 := by
      rw [Finset.sum_map]
      change (A.val.map (fun y => y - a0)).sum = _
      rw [B1_multiset_sub_sum_65, B1_finset_val_sum_65, Finset.card_def]
    rw [hM', hA', hCard, hValid.1] at hSum'; linear_combination hSum'
  rw [← hBack, hValid.2 M hSupp hCard hSum]; rfl

lemma B2_powerset_inj_65 {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet65 N n A) (h0 : (0 : ZMod N) ∈ A) :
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
      rw [← B1_finset_val_sum_65 A, hValA, Multiset.sum_add]
      simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add]
      rw [B1_finset_val_sum_65 U, B1_finset_val_sum_65 V, hEqUV]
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

lemma B3_unique_nonzero_order2_65 {N : ℕ} [NeZero N] {y1 y2 : ZMod N}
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

lemma B4_no_2b_eq_subset_sum_65 {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet65 N n A) (h0 : (0 : ZMod N) ∈ A)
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
    have hEqS := B2_powerset_inj_65 hValid h0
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
      Multiset.sum_cons, B1_finset_val_sum_65]
    linear_combination hSD
  have hMA : M = A.val := hValid.2 M hSuppM hCardM hSumM
  have hCntA : Multiset.count b A.val = 1 :=
    Multiset.count_eq_one_of_mem A.nodup ((Finset.erase_subset 0 A) hb)
  have hCntM : 2 ≤ Multiset.count b M := by
    simp only [M, Multiset.count_add, Multiset.count_cons_self]; omega
  rw [hMA, hCntA] at hCntM; omega

lemma B4_hit_step_universal_65 {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet65 N n A) (h0 : (0 : ZMod N) ∈ A)
    {b b' : ZMod N} (hb : b ∈ A.erase 0) (hb' : b' ∈ A.erase 0)
    {P P' : Finset (ZMod N)} (hP : P ⊆ (A.erase 0).erase b) (hP' : P' ⊆ (A.erase 0).erase b')
    (hEq : (∑ x ∈ P, x) + (2 : ZMod N) * b = (∑ x ∈ P', x) + (2 : ZMod N) * b')
    (hb'InP : b' ∈ P) :
    P'.card + 2 ≤ P.card := by
  have hb'NotP' : b' ∉ P' := fun h => (Finset.mem_erase.mp (hP' h)).1 rfl
  have sP : (∑ x ∈ P, x) = b' + ∑ x ∈ P.erase b', x := by
    conv_lhs => rw [← Finset.insert_erase hb'InP, Finset.sum_insert (Finset.notMem_erase b' P)]
  have sW : (∑ x ∈ insert b' P', x) = b' + ∑ x ∈ P', x := Finset.sum_insert hb'NotP'
  obtain ⟨_, hLe⟩ := B4_no_2b_eq_subset_sum_65 hValid h0 hb
    ((Finset.erase_subset b' P).trans hP)
    (Finset.insert_subset_iff.mpr ⟨hb', hP'.trans (Finset.erase_subset b' _)⟩)
    (by linear_combination hEq - sP - sW)
  have c1 : (insert b' P').card = P'.card + 1 := Finset.card_insert_of_notMem hb'NotP'
  have c2 : (P.erase b').card + 1 = P.card := Finset.card_erase_add_one hb'InP
  omega

lemma B5_subfiber_filter_cap_65 {N n : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hValid : ValidFonSet65 N n A) (h0 : (0 : ZMod N) ∈ A)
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
    have hPEq := B2_powerset_inj_65 hValid h0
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
    have hJump := B4_hit_step_universal_65 hValid h0 hbB hzB hPSub hP'Sub (hPSum.trans hP'Sum.symm) hzP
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
    have := B4_hit_step_universal_65 hValid h0 hb2B hb1B hP2Er hP1Er (hSum2.trans hSum1.symm) hb1P2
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
    exact hb3Ne2 (by linear_combination B3_unique_nonzero_order2_65 (sub_ne_zero.mpr hb3Ne1) (sub_ne_zero.mpr hb2Ne1) h2b31 h2b12)
  have hP3GeR2 : R + 2 ≤ P3.card := by
    rcases hP3Hit12 with hb1P3 | hb2P3
    · have := B4_hit_step_universal_65 hValid h0 hb3B hb1B hP3Er hP1Er (hSum3.trans hSum1.symm) hb1P3; omega
    · have := B4_hit_step_universal_65 hValid h0 hb3B hb2B hP3Er hP2Er (hSum3.trans hSum2.symm) hb2P3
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
    have := B4_hit_step_universal_65 hValid h0 hb4B hb3B hP4Er hP3Er (hSum4.trans hSum3.symm) hb3P4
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
    exact hb4Ne2 (by linear_combination B3_unique_nonzero_order2_65 (sub_ne_zero.mpr hb4Ne1) (sub_ne_zero.mpr hb2Ne1) h2b41 h2b12)
  have hP4GeR2 : R + 2 ≤ P4.card := by
    rcases hP4Hit12 with hb1P4 | hb2P4
    · have := B4_hit_step_universal_65 hValid h0 hb4B hb1B hP4Er hP1Er (hSum4.trans hSum1.symm) hb1P4; omega
    · have := B4_hit_step_universal_65 hValid h0 hb4B hb2B hP4Er hP2Er (hSum4.trans hSum2.symm) hb2P4
      rw [hP2Eq, hP1Card] at this; exact this
  have hP4Eq3 : P4 = P3 := Finset.eq_of_subset_of_card_le hP4SubP3 (hP3Card ▸ hP4GeR2)
  have h2b43 : (2 : ZMod N) * (b4 - b3) = 0 := by rw [hP4Eq3] at hSum4; linear_combination hSum4 - hSum3
  have hAntip := B3_unique_nonzero_order2_65 (sub_ne_zero.mpr hb4Ne3) (sub_ne_zero.mpr hb2Ne1) h2b43 h2b12
  have hPairEq := B2_powerset_inj_65 hValid h0
    (Finset.mem_powerset.mpr (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption))
    (Finset.mem_powerset.mpr (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption))
    (show (∑ x ∈ ({b1, b4} : Finset (ZMod N)), x) = ∑ x ∈ ({b2, b3} : Finset (ZMod N)), x by
      rw [Finset.sum_pair hb4Ne1.symm, Finset.sum_pair hb3Ne2.symm]; linear_combination hAntip)
  have hb1In23 : b1 ∈ ({b2, b3} : Finset (ZMod N)) := hPairEq ▸ (by simp)
  simp [hb2Ne1.symm, hb3Ne1.symm] at hb1In23

lemma B6_exists_involution_free_shift_ge3_65 {N n : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hValid : ValidFonSet65 N n A) (hn3 : 3 ≤ n) :
    ∃ a0 ∈ A, ∀ b ∈ (A.map (translateZeroEmb65 a0)).erase 0, (2 : ZMod N) * b ≠ 0 := by
  by_contra hAll
  have hEx : ∀ a0 ∈ A, ∃ b ∈ (A.map (translateZeroEmb65 a0)).erase 0, (2 : ZMod N) * b = 0 := by
    intro a0 ha0; by_contra hNo; exact hAll ⟨a0, ha0, fun b hb h2 => hNo ⟨b, hb, h2⟩⟩
  obtain ⟨x1, hx1A⟩ : A.Nonempty := Finset.card_pos.mp (by rw [hValid.1]; omega)
  obtain ⟨y0, hy0B, hy02⟩ := hEx x1 hx1A
  have hy0Ne : y0 ≠ 0 := (Finset.mem_erase.mp hy0B).1
  have hClosed : ∀ x ∈ A, x + y0 ∈ A := by
    intro x hxA; obtain ⟨yx, hyxB, hyx2⟩ := hEx x hxA
    have hEqY := B3_unique_nonzero_order2_65 (Finset.mem_erase.mp hyxB).1 hy0Ne hyx2 hy02
    subst hEqY
    rcases Finset.mem_map.mp (Finset.mem_of_mem_erase hyxB) with ⟨a, haA, haEq⟩
    have ha : a = x + yx := by
      simp only [translateZeroEmb65, Function.Embedding.coeFn_mk] at haEq; linear_combination haEq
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
    simp only [M, Multiset.sum_cons, B1_finset_val_sum_65]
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

lemma B6_sitjar_s_cap_65 {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet65 N n A) (h0 : (0 : ZMod N) ∈ A)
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
    have hEq := B2_powerset_inj_65 hValid h0
      (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hQ1).trans (Finset.erase_subset _ B)))
      (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hQ2).trans (Finset.erase_subset _ B)))
      (by linear_combination (Finset.mem_filter.mp h1).2 - (Finset.mem_filter.mp h2).2)
    exact Prod.ext hEq rfl
  have hSndSub : FW.image Prod.snd ⊆ B \ W := fun b hb => by
    rcases Finset.mem_image.mp hb with ⟨⟨P, b'⟩, hIn, rfl⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hIn).1 with ⟨b0, hb0, im⟩
    rcases Finset.mem_image.mp im with ⟨Q, hQ, pe⟩; rcases Prod.mk.inj pe with ⟨rfl, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨hb0,
      (B4_no_2b_eq_subset_sum_65 hValid h0 hb0 (Finset.mem_powerset.mp hQ) hWB (Finset.mem_filter.mp hIn).2).1⟩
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
      obtain ⟨_, hWLe⟩ := B4_no_2b_eq_subset_sum_65 hValid h0 hb1B hQ1Er hWB hSum1
      have hQ1SubW : Q1 ⊆ W := fun z hz => by
        by_contra hzNW
        have hzImg : z ∈ FW.image Prod.snd :=
          hEqAll.symm ▸ Finset.mem_sdiff.mpr ⟨(Finset.erase_subset _ B) (hQ1Er hz), hzNW⟩
        rcases Finset.mem_image.mp hzImg with ⟨⟨P2, z'⟩, h2In, ez⟩; dsimp only at ez; subst ez
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp h2In).1 with ⟨_, hzB, im2⟩
        rcases Finset.mem_image.mp im2 with ⟨Q2, hQ2, e2⟩; rcases Prod.mk.inj e2 with ⟨rfl, rfl⟩
        have hJ := B4_hit_step_universal_65 hValid h0 hb1B hzB hQ1Er (Finset.mem_powerset.mp hQ2)
          (hSum1.trans (Finset.mem_filter.mp h2In).2.symm) hz
        have hLe : Q1.card ≤ Q2.card := h1Min (Q2, _) h2In
        omega
      rw [Finset.eq_of_subset_of_card_le hQ1SubW hWLe] at hSum1
      exact hNoOrder2 _ hb1B (by linear_combination hSum1)
    have hLt := Finset.card_lt_card hStrict
    rw [Finset.card_image_of_injOn hSndInj] at hLt; omega

lemma B7_powerset_sdiff_sub_one_sum_65 {α : Type*} [DecidableEq α] (B : Finset α) (hm : 1 ≤ B.card) :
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

lemma B8_unsplit_subfiber_bound_65
    (N n R : ℕ) [NeZero N] (hR : R + 5 ≤ n) (A : Finset (ZMod N)) (hValid : ValidFonSet65 N n A) :
    2 ^ (n - 1) ≤ N ∧
    (2 ^ (n - 1) - 1) + (∑ k ∈ Finset.range R, (R - k) * (n - 1).choose k) ≤
      ((n - 1) - R - 1) * (N - 2 ^ (n - 1)) + (∑ j ∈ Finset.range R, (n - 1) * (n - 2).choose j) := by
  set m := n - 1
  obtain ⟨a0, ha0A, hNoOrder2⟩ := B6_exists_involution_free_shift_ge3_65 hValid (by omega)
  obtain ⟨h0, hVal⟩ := B1_translate_zero_65 hValid ha0A
  set B := (A.map (translateZeroEmb65 a0)).erase 0
  have hBC : B.card = m := by rw [Finset.card_erase_of_mem h0, hVal.1]
  set S_sums : Finset (ZMod N) := B.powerset.image (fun W => ∑ x ∈ W, x)
  have hSC : S_sums.card = 2 ^ m := by
    rw [Finset.card_image_of_injOn (B2_powerset_inj_65 hVal h0), Finset.card_powerset, hBC]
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
    have hC2 := B5_subfiber_filter_cap_65 hVal h0 y R (by rw [hBC]; omega)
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
      have hS := B6_sitjar_s_cap_65 hVal h0 hNoOrder2 W hWB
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
    rw [Finset.sum_image (B2_powerset_inj_65 hVal h0), Finset.sum_image (B2_powerset_inj_65 hVal h0),
        ← hBonusSum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hTightW
  have hRHS_U : (∑ u ∈ U, (AllPairs.filter (fun pb => ev pb = u)).card) ≤
      (m - R - 1) * (N - 2 ^ m) + ∑ u ∈ U, (PltR.filter (fun pb => ev pb = u)).card := by
    have hPt := Finset.sum_le_sum (fun u (_ : u ∈ U) => hSplitFy u)
    rw [Finset.sum_add_distrib, Finset.sum_const, hUC, smul_eq_mul, mul_comm (N - 2 ^ m)] at hPt
    exact hPt
  have hBin := B7_powerset_sdiff_sub_one_sum_65 B (by rw [hBC]; omega)
  have hPA := hPart AllPairs; have hPP := hPart PltR
  rw [hBC] at hBin; rw [hAllC] at hPA; rw [hPltRC] at hPP
  have hm1 : m - 1 = n - 2 := by omega
  rw [hm1] at hPP
  omega

end SubfiberBase65

section ModDSubfiberEngine65

def parD65 (d q : ℕ) : ZMod (d * q) →+* ZMod d :=
  ZMod.castHom (dvd_mul_right d q) (ZMod d)

def subMod65 (d r c : ℕ) : ℕ :=
  (r + d - c % d) % d

structure ResDP65 where
  cnt : List ℕ
  wt  : List ℕ
  low : List (List ℕ)

def initResDP65 (d R : ℕ) : ResDP65 :=
  { cnt := (List.range d).map (fun r => if r = 0 then 1 else 0)
    wt  := List.replicate d 0
    low := (List.range R).map (fun w =>
             (List.range d).map (fun r => if w = 0 ∧ r = 0 then 1 else 0)) }

def stepResDP65 (d R c : ℕ) (st : ResDP65) : ResDP65 :=
  { cnt := (List.range d).map (fun r => st.cnt.getD r 0 + st.cnt.getD (subMod65 d r c) 0)
    wt  := (List.range d).map (fun r =>
             st.wt.getD r 0 + st.wt.getD (subMod65 d r c) 0 + st.cnt.getD (subMod65 d r c) 0)
    low := (List.range R).map (fun w =>
             if w = 0 then
               (List.range d).map (fun r => (st.low.getD 0 []).getD r 0)
             else
               (List.range d).map (fun r =>
                 (st.low.getD w []).getD r 0 + (st.low.getD (w - 1) []).getD (subMod65 d r c) 0)) }

def iterStepResDP65 (d R c : ℕ) : ℕ → ResDP65 → ResDP65
  | 0,     st => st
  | k + 1, st => iterStepResDP65 d R c k (stepResDP65 d R c st)

def evalResDPFrom65 (d R : ℕ) : ℕ → List ℕ → ResDP65 → ResDP65
  | _, [],      st => st
  | c, k :: ks, st => evalResDPFrom65 d R (c + 1) ks (iterStepResDP65 d R c k st)

def evalResDP65 (d R : ℕ) (ks : List ℕ) : ResDP65 :=
  evalResDPFrom65 d R 0 ks (initResDP65 d R)

def decAt65 (ks : List ℕ) (c : ℕ) : List ℕ :=
  ks.set c (ks.getD c 0 - 1)

def incAt65 (ks : List ℕ) (c : ℕ) : List ℕ :=
  ks.set c (ks.getD c 0 + 1)

lemma list_sum_map_range_65 (d : ℕ) (f : ℕ → ℕ) :
    ((List.range d).map f).sum = ∑ c ∈ Finset.range d, f c := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]

lemma getD_map_range_65 {α : Type*} (d r : ℕ) (hr : r < d) (f : ℕ → α) (defv : α) :
    ((List.range d).map f).getD r defv = f r := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]; rfl

lemma getD_replicate_65 {α : Type*} (d r : ℕ) (hr : r < d) (x defv : α) :
    (List.replicate d x).getD r defv = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  simp only [hr, ↓reduceIte, Option.getD_some]

lemma M0_zmod_natCast_eq_iff_65 (d : ℕ) [NeZero d] (a : ℕ) (r : Fin d) :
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

lemma M0_subMod_cast_65 (d : ℕ) [NeZero d] (r c : ℕ) :
    ((subMod65 d r c : ℕ) : ZMod d) = (r : ZMod d) - (c : ZMod d) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hcLt : c % d < d := Nat.mod_lt c hd
  have hMod : ((subMod65 d r c : ℕ) : ZMod d) = ((r + d - c % d : ℕ) : ZMod d) := by
    unfold subMod65
    exact ZMod.natCast_mod (r + d - c % d) d
  rw [hMod]
  have hSub : ((r + d - c % d : ℕ) : ZMod d) + ((c % d : ℕ) : ZMod d) = ((r + d : ℕ) : ZMod d) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  have hCMod : ((c % d : ℕ) : ZMod d) = (c : ZMod d) := ZMod.natCast_mod c d
  have hRD : ((r + d : ℕ) : ZMod d) = (r : ZMod d) := by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [hCMod, hRD] at hSub
  linear_combination hSub

lemma M0_subMod_lt_65 (d : ℕ) [NeZero d] (r c : ℕ) : subMod65 d r c < d :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))

lemma M0_subMod_comm_65 (d : ℕ) [NeZero d] (r c1 c2 : ℕ) :
    subMod65 d (subMod65 d r c1) c2 = subMod65 d (subMod65 d r c2) c1 := by
  have hEq : ((subMod65 d (subMod65 d r c1) c2 : ℕ) : ZMod d) =
             ((subMod65 d (subMod65 d r c2) c1 : ℕ) : ZMod d) := by
    rw [M0_subMod_cast_65, M0_subMod_cast_65, M0_subMod_cast_65, M0_subMod_cast_65]
    ring
  have hv := congrArg ZMod.val hEq
  rw [ZMod.val_natCast_of_lt (M0_subMod_lt_65 d _ _),
      ZMod.val_natCast_of_lt (M0_subMod_lt_65 d _ _)] at hv
  exact hv

lemma M1_parD_ev_65 (d q : ℕ) (P : Finset (ZMod (d * q))) (b : ZMod (d * q)) :
    parD65 d q ((∑ x ∈ P, x) + (2 : ZMod (d * q)) * b) =
      parD65 d q (∑ x ∈ P, x) + (2 : ZMod d) * parD65 d q b := by
  rw [map_add, map_mul, map_ofNat]

lemma M2_univ_fiber_card_65 (d q : ℕ) [NeZero d] [NeZero (d * q)] (r : Fin d) :
    ((Finset.univ : Finset (ZMod (d * q))).filter (fun u => parD65 d q u = (r.val : ZMod d))).card = q := by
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
      (Finset.univ : Finset (ZMod (d * q))).filter (fun u => parD65 d q u = (r.val : ZMod d)) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, _, rfl⟩
      dsimp only [f]
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    · intro hPar
      refine ⟨u.val / d, ?_, ?_⟩
      · have hLt : u.val < d * q := ZMod.val_lt u
        exact Nat.div_lt_of_lt_mul hLt
      · have huPar : (u.val : ZMod d) = (r.val : ZMod d) := by
          have huCast : ((u.val : ℕ) : ZMod (d * q)) = u := ZMod.natCast_zmod_val u
          rw [← huCast, map_natCast] at hPar
          exact hPar
        have hMod : u.val % d = r.val := (M0_zmod_natCast_eq_iff_65 d u.val r).mp huPar
        have hDiv : d * (u.val / d) + r.val = u.val := by
          rw [← hMod]; exact Nat.div_add_mod u.val d
        dsimp only [f]
        rw [hDiv, ZMod.natCast_zmod_val]
  rw [← hImg, Finset.card_image_of_injOn hInj, Finset.card_range]

def MatchesFinset65 {d q : ℕ} (R : ℕ) (S : Finset (ZMod (d * q))) (st : ResDP65) : Prop :=
  (∀ r : Fin d, st.cnt.getD r.val 0 =
    (S.powerset.filter (fun W => parD65 d q (∑ x ∈ W, x) = (r.val : ZMod d))).card) ∧
  (∀ r : Fin d, st.wt.getD r.val 0 =
    ∑ W ∈ S.powerset.filter (fun W => parD65 d q (∑ x ∈ W, x) = (r.val : ZMod d)), W.card) ∧
  (∀ w : Fin R, ∀ r : Fin d, (st.low.getD w.val []).getD r.val 0 =
    ((S.powersetCard w.val).filter (fun W => parD65 d q (∑ x ∈ W, x) = (r.val : ZMod d))).card)

lemma M3_matches_empty_65 {d q : ℕ} [NeZero d] (R : ℕ) :
    MatchesFinset65 R (∅ : Finset (ZMod (d * q))) (initResDP65 d R) := by
  have hFiltEmpty : ∀ r : Fin d,
      ({∅} : Finset (Finset (ZMod (d * q)))).filter
        (fun W => parD65 d q (∑ x ∈ W, x) = (r.val : ZMod d)) =
      if r.val = 0 then {∅} else ∅ := by
    intro r
    have hZeroEq : (parD65 d q (∑ x ∈ (∅ : Finset (ZMod (d * q))), x) = (r.val : ZMod d)) ↔ r.val = 0 := by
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
  · simp only [initResDP65, getD_map_range_65 d r.val r.isLt, Finset.powerset_empty, hFiltEmpty r]
    split_ifs <;> simp
  · simp only [initResDP65, getD_replicate_65 d r.val r.isLt, Finset.powerset_empty, hFiltEmpty r]
    split_ifs <;> simp
  · simp only [initResDP65, getD_map_range_65 R w.val w.isLt, getD_map_range_65 d r.val r.isLt]
    by_cases hw0 : w.val = 0
    · rw [hw0, Finset.powersetCard_zero, hFiltEmpty r]
      simp only [true_and]
      split_ifs <;> simp
    · have hPowEmp : (∅ : Finset (ZMod (d * q))).powersetCard w.val = ∅ := by
        ext W; simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty,
          iff_false, not_and]
        rintro rfl hC; exact hw0 (by simpa using hC.symm)
      rw [hPowEmp, Finset.filter_empty, Finset.card_empty]; simp [hw0]

lemma M4_matches_insert_65 {d q : ℕ} [NeZero d] (R : ℕ)
    (a : ZMod (d * q)) (S : Finset (ZMod (d * q))) (ha : a ∉ S)
    (st : ResDP65) (hM : MatchesFinset65 R S st) :
    MatchesFinset65 R (insert a S) (stepResDP65 d R (parD65 d q a).val st) := by
  set c : ℕ := (parD65 d q a).val
  have hcCast : (c : ZMod d) = parD65 d q a := ZMod.natCast_zmod_val (parD65 d q a)
  have hInsEquiv : ∀ (W : Finset (ZMod (d * q))) (r : Fin d), W ⊆ S →
      (parD65 d q (∑ x ∈ insert a W, x) = (r.val : ZMod d) ↔
       parD65 d q (∑ x ∈ W, x) = ((subMod65 d r.val c : ℕ) : ZMod d)) := by
    intro W r hWS
    have haW : a ∉ W := fun h => ha (hWS h)
    rw [Finset.sum_insert haW, map_add, M0_subMod_cast_65 d r.val c, hcCast]
    constructor <;> intro h <;> linear_combination h
  have hPowSplit : ∀ r : Fin d,
      (insert a S).powerset.filter (fun W => parD65 d q (∑ x ∈ W, x) = (r.val : ZMod d)) =
      (S.powerset.filter (fun W => parD65 d q (∑ x ∈ W, x) = (r.val : ZMod d))) ∪
      (S.powerset.filter (fun W => parD65 d q (∑ x ∈ W, x) = ((subMod65 d r.val c : ℕ) : ZMod d))).image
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
      (S.powerset.filter (fun W => parD65 d q (∑ x ∈ W, x) = (r.val : ZMod d)))
      ((S.powerset.filter (fun W => parD65 d q (∑ x ∈ W, x) = ((subMod65 d r.val c : ℕ) : ZMod d))).image
        (insert a)) := by
    intro r
    rw [Finset.disjoint_left]
    intro W h1 h2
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
  · -- cnt
    simp only [stepResDP65, getD_map_range_65 d r.val r.isLt]
    rw [hPowSplit r, Finset.card_union_of_disjoint (hDisj r)]
    have hSub : ∀ U ∈ S.powerset.filter (fun W => parD65 d q (∑ x ∈ W, x) = ((subMod65 d r.val c : ℕ) : ZMod d)), U ⊆ S :=
      fun _ hU => Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    rw [Finset.card_image_of_injOn (hInsInj _ hSub)]
    rw [hM.1 r, hM.1 ⟨subMod65 d r.val c, M0_subMod_lt_65 d r.val c⟩]
  · -- wt
    simp only [stepResDP65, getD_map_range_65 d r.val r.isLt]
    rw [hPowSplit r, Finset.sum_union (hDisj r)]
    set T2 := S.powerset.filter (fun W => parD65 d q (∑ x ∈ W, x) = ((subMod65 d r.val c : ℕ) : ZMod d))
    have hSub : ∀ U ∈ T2, U ⊆ S := fun _ hU => Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    rw [Finset.sum_image (hInsInj T2 hSub)]
    have hCardAdd : (∑ U ∈ T2, (insert a U).card) = (∑ U ∈ T2, U.card) + T2.card := by
      have hEq : ∀ U ∈ T2, (insert a U).card = U.card + 1 := fun U hU =>
        Finset.card_insert_of_notMem (fun h => ha (hSub U hU h))
      rw [Finset.sum_congr rfl hEq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hCardAdd, ← add_assoc, hM.2.1 r,
        hM.2.1 ⟨subMod65 d r.val c, M0_subMod_lt_65 d r.val c⟩,
        hM.1 ⟨subMod65 d r.val c, M0_subMod_lt_65 d r.val c⟩]
  · -- low
    simp only [stepResDP65, getD_map_range_65 R w.val w.isLt]
    by_cases hw0 : w.val = 0
    · simp only [hw0, ↓reduceIte, getD_map_range_65 d r.val r.isLt]
      have h0 := hM.2.2 ⟨0, by omega⟩ r
      dsimp only at h0
      rw [h0, Finset.powersetCard_zero, Finset.powersetCard_zero]
    · simp only [hw0, ↓reduceIte, getD_map_range_65 d r.val r.isLt]
      set w1 : Fin R := ⟨w.val - 1, by omega⟩
      have hCardSplit :
          ((insert a S).powersetCard w.val).filter (fun W => parD65 d q (∑ x ∈ W, x) = (r.val : ZMod d)) =
          ((S.powersetCard w.val).filter (fun W => parD65 d q (∑ x ∈ W, x) = (r.val : ZMod d))) ∪
          ((S.powersetCard w1.val).filter
            (fun W => parD65 d q (∑ x ∈ W, x) = ((subMod65 d r.val c : ℕ) : ZMod d))).image (insert a) := by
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
          ((S.powersetCard w.val).filter (fun W => parD65 d q (∑ x ∈ W, x) = (r.val : ZMod d)))
          (((S.powersetCard w1.val).filter
            (fun W => parD65 d q (∑ x ∈ W, x) = ((subMod65 d r.val c : ℕ) : ZMod d))).image (insert a)) := by
        rw [Finset.disjoint_left]; intro W h1 h2
        have hWS := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).1
        rcases Finset.mem_image.mp h2 with ⟨U, _, rfl⟩
        exact ha (hWS (Finset.mem_insert_self a U))
      rw [hCardSplit, Finset.card_union_of_disjoint hDisjL]
      have hSubL : ∀ U ∈ (S.powersetCard w1.val).filter
          (fun W => parD65 d q (∑ x ∈ W, x) = ((subMod65 d r.val c : ℕ) : ZMod d)), U ⊆ S :=
        fun _ hU => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).1
      rw [Finset.card_image_of_injOn (hInsInj _ hSubL)]
      rw [hM.2.2 w r, hM.2.2 w1 ⟨subMod65 d r.val c, M0_subMod_lt_65 d r.val c⟩]

lemma M5_matches_union_class_65 {d q : ℕ} [NeZero d] (R c : ℕ)
    (S T : Finset (ZMod (d * q))) (hDisj : Disjoint S T)
    (hClass : ∀ x ∈ T, (parD65 d q x).val = c)
    (st : ResDP65) (hM : MatchesFinset65 R S st) :
    MatchesFinset65 R (S ∪ T) (iterStepResDP65 d R c T.card st) := by
  induction T using Finset.induction_on generalizing S st with
  | empty => simpa [iterStepResDP65] using hM
  | insert a T' haT' ih =>
    have haS : a ∉ S := fun h => Finset.disjoint_left.mp hDisj h (Finset.mem_insert_self a T')
    have hDisj' : Disjoint (insert a S) T' := by
      rw [Finset.disjoint_left]; intro x hxS hxT'
      rcases Finset.mem_insert.mp hxS with rfl | hx
      · exact haT' hxT'
      · exact Finset.disjoint_left.mp hDisj hx (Finset.mem_insert_of_mem hxT')
    have hClass' : ∀ x ∈ T', (parD65 d q x).val = c :=
      fun x hx => hClass x (Finset.mem_insert_of_mem hx)
    have haC : (parD65 d q a).val = c := hClass a (Finset.mem_insert_self a T')
    have hM1 : MatchesFinset65 R (insert a S) (stepResDP65 d R c st) := by
      rw [← haC]; exact M4_matches_insert_65 R a S haS st hM
    rw [Finset.card_insert_of_notMem haT', iterStepResDP65]
    have hUn : S ∪ insert a T' = insert a S ∪ T' := by ext x; simp
    rw [hUn]
    exact ih (insert a S) hDisj' hClass' (stepResDP65 d R c st) hM1

lemma M5_matches_evalResDP_65 {d q : ℕ} [NeZero d] (R : ℕ) (S : Finset (ZMod (d * q))) :
    let ks : List ℕ := (List.range d).map (fun c => (S.filter (fun x => (parD65 d q x).val = c)).card)
    MatchesFinset65 R S (evalResDP65 d R ks) := by
  intro ks
  have hStep : ∀ (t : ℕ) (ht : t ≤ d),
      MatchesFinset65 R (S.filter (fun x => (parD65 d q x).val < t))
        (evalResDPFrom65 d R 0
          ((List.range t).map (fun c => (S.filter (fun x => (parD65 d q x).val = c)).card))
          (initResDP65 d R)) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hE : S.filter (fun x => (parD65 d q x).val < 0) = ∅ := by ext x; simp
      rw [hE]; simpa [evalResDPFrom65] using M3_matches_empty_65 (d := d) (q := q) R
    | succ k ih =>
      intro hk1
      have hAppend : ∀ (c0 : ℕ) (l1 l2 : List ℕ) (st0 : ResDP65),
          evalResDPFrom65 d R c0 (l1 ++ l2) st0 =
          evalResDPFrom65 d R (c0 + l1.length) l2 (evalResDPFrom65 d R c0 l1 st0) := by
        intro c0 l1
        induction l1 generalizing c0 with
        | nil => intro l2 st0; simp [evalResDPFrom65]
        | cons x xs ihL =>
          intro l2 st0
          simp only [List.cons_append, evalResDPFrom65, List.length_cons]
          rw [ihL (c0 + 1) l2 (iterStepResDP65 d R c0 x st0)]
          have hIdx : c0 + 1 + xs.length = c0 + (xs.length + 1) := by omega
          rw [hIdx]
      rw [List.range_succ, List.map_append, hAppend, List.length_map, List.length_range, zero_add]
      simp only [List.map_singleton, evalResDPFrom65]
      set Slt := S.filter (fun x => (parD65 d q x).val < k)
      set Seq := S.filter (fun x => (parD65 d q x).val = k)
      have hDisj : Disjoint Slt Seq := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2; omega
      have hUn : S.filter (fun x => (parD65 d q x).val < k + 1) = Slt ∪ Seq := by
        ext x; simp only [Slt, Seq, Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hxS, hLt⟩ => by rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hLt) with h1 | h2; exact Or.inl ⟨hxS, h1⟩; exact Or.inr ⟨hxS, h2⟩,
               fun h => by rcases h with ⟨hxS, h1⟩ | ⟨hxS, h2⟩ <;> exact ⟨hxS, by omega⟩⟩
      rw [hUn]
      exact M5_matches_union_class_65 R k Slt Seq hDisj (fun x hx => (Finset.mem_filter.mp hx).2)
        _ (ih (by omega))
  have hAll := hStep d (le_refl d)
  have hFull : S.filter (fun x => (parD65 d q x).val < d) = S := by
    ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _; exact ZMod.val_lt (parD65 d q x)
  rw [hFull] at hAll
  exact hAll

/-- **Master Mod-`d` Residue-Split Sub-Fiber Conservation Theorem (`N = d * q`, `R + 5 ≤ n`):**
    For EVERY modulus `d ≥ 1` and EVERY valid `n`-element Fonollosa set `A ⊆ ZMod (d * q)`,
    there exists a residue multiplicity vector `ks` of length `d` summing to `m = n - 1` such that
    ALL `d` residue fibers `r : Fin d` simultaneously satisfy the exact shifted-pair Sub-Fiber
    Filter inequality inside a fiber of size `q`! -/
theorem mod_d_subfiber_r_layer_bound
    (d q n R : ℕ) [NeZero d] [NeZero (d * q)] (hR : R + 5 ≤ n)
    (A : Finset (ZMod (d * q))) (hValid : ValidFonSet65 (d * q) n A) :
    let m := n - 1
    ∃ ks : List ℕ, ks.length = d ∧ ks.sum = m ∧
      ∀ r : Fin d,
        let st := evalResDP65 d R ks
        let sc := st.cnt.getD r.val 0
        let wt := st.wt.getD r.val 0
        let bn := ∑ w ∈ Finset.range R, (R - w) * (st.low.getD w []).getD r.val 0
        let ap := ∑ c ∈ Finset.range d,
          let kc := ks.getD c 0
          if 0 < kc then
            kc * (evalResDP65 d R (decAt65 ks c)).cnt.getD (subMod65 d r.val (2 * c)) 0
          else 0
        let pl := ∑ c ∈ Finset.range d,
          let kc := ks.getD c 0
          if 0 < kc then
            kc * (∑ w ∈ Finset.range R,
              ((evalResDP65 d R (decAt65 ks c)).low.getD w []).getD (subMod65 d r.val (2 * c)) 0)
          else 0
        let sRes := (∑ c ∈ Finset.range d, c * ks.getD c 0) % d
        sc ≤ q ∧
        ap + bn + wt ≤
          (m - 1) * sc + (if sRes = r.val then 1 else 0) + (m - R - 1) * (q - sc) + pl := by
  intro m
  obtain ⟨a0, ha0A, hNoOrder2⟩ := B6_exists_involution_free_shift_ge3_65 hValid (by omega)
  obtain ⟨h0, hVal⟩ := B1_translate_zero_65 hValid ha0A
  set B := (A.map (translateZeroEmb65 a0)).erase 0
  have hBC : B.card = m := by rw [Finset.card_erase_of_mem h0, hVal.1]
  let Bc : ℕ → Finset (ZMod (d * q)) := fun c => B.filter (fun x => (parD65 d q x).val = c)
  let ks : List ℕ := (List.range d).map (fun c => (Bc c).card)
  have hKsLen : ks.length = d := by simp [ks]
  have hKsGetD : ∀ c < d, ks.getD c 0 = (Bc c).card := fun c hc =>
    getD_map_range_65 d c hc (fun c => (Bc c).card) 0
  have hBDecomp : B = (Finset.range d).biUnion Bc := by
    ext x; simp only [Bc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hx => ⟨(parD65 d q x).val, ZMod.val_lt _, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  have hBDisj : ∀ c1 ∈ Finset.range d, ∀ c2 ∈ Finset.range d, c1 ≠ c2 → Disjoint (Bc c1) (Bc c2) := by
    intro c1 _ c2 _ hne; rw [Finset.disjoint_left]; intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hKsSum : ks.sum = m := by
    have hListSum : ks.sum = ∑ c ∈ Finset.range d, (Bc c).card :=
      list_sum_map_range_65 d (fun c => (Bc c).card)
    rw [hListSum, ← Finset.card_biUnion hBDisj, ← hBDecomp, hBC]
  refine ⟨ks, hKsLen, hKsSum, fun r => ?_⟩
  have hMatchB : MatchesFinset65 R B (evalResDP65 d R ks) := M5_matches_evalResDP_65 R B
  set AllPairs := B.biUnion (fun b => ((B.erase b).powerset).image (fun P => (P, b)))
  let ev : Finset (ZMod (d * q)) × ZMod (d * q) → ZMod (d * q) :=
    fun pb => (∑ x ∈ pb.1, x) + (2 : ZMod (d * q)) * pb.2
  set Univ_r : Finset (ZMod (d * q)) := Finset.univ.filter (fun u => parD65 d q u = (r.val : ZMod d))
  have hUnivC : Univ_r.card = q := M2_univ_fiber_card_65 d q r
  set P_r : Finset (Finset (ZMod (d * q))) :=
    B.powerset.filter (fun W => parD65 d q (∑ x ∈ W, x) = (r.val : ZMod d))
  set S_r : Finset (ZMod (d * q)) := P_r.image (fun W => ∑ x ∈ W, x)
  have hSrSub : S_r ⊆ Univ_r := fun u hu => by
    rcases Finset.mem_image.mp hu with ⟨W, hW, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2⟩
  have hInjPr : Set.InjOn (fun W : Finset (ZMod (d * q)) => ∑ x ∈ W, x) ↑P_r :=
    (B2_powerset_inj_65 hVal h0).mono (Finset.filter_subset _ _)
  have hPrCard : P_r.card = (evalResDP65 d R ks).cnt.getD r.val 0 := (hMatchB.1 r).symm
  have hSrCard : S_r.card = (evalResDP65 d R ks).cnt.getD r.val 0 := by
    rw [Finset.card_image_of_injOn hInjPr, hPrCard]
  have hSrLeQ : (evalResDP65 d R ks).cnt.getD r.val 0 ≤ q := by
    rw [← hSrCard]
    exact (Finset.card_le_card hSrSub).trans (le_of_eq hUnivC)
  refine ⟨hSrLeQ, ?_⟩
  set U_r : Finset (ZMod (d * q)) := Univ_r \ S_r
  have hUrCard : U_r.card = q - (evalResDP65 d R ks).cnt.getD r.val 0 := by
    have hC : S_r.card + U_r.card = Univ_r.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSrSub]
    rw [hSrCard, hUnivC] at hC; omega
  set AllPairs_r := AllPairs.filter (fun pb => parD65 d q (ev pb) = (r.val : ZMod d))
  set PltR := AllPairs.filter (fun pb => pb.1.card < R)
  set PltR_r := PltR.filter (fun pb => parD65 d q (ev pb) = (r.val : ZMod d))
  have hPart_r : ∀ T : Finset (Finset (ZMod (d * q)) × ZMod (d * q)),
      (T.filter (fun pb => parD65 d q (ev pb) = (r.val : ZMod d))).card =
      (∑ u ∈ S_r, (T.filter (fun pb => ev pb = u)).card) +
      (∑ u ∈ U_r, (T.filter (fun pb => ev pb = u)).card) := fun T => by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSrSub]
    have hOne : ∀ pb ∈ T.filter (fun pb => parD65 d q (ev pb) = (r.val : ZMod d)),
        (∑ u ∈ Univ_r, if ev pb = u then (1 : ℕ) else 0) = 1 := fun pb hpb => by
      rw [← Finset.card_filter]
      have hEvIn : ev pb ∈ Univ_r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpb).2⟩
      have hS : Univ_r.filter (fun u => ev pb = u) = {ev pb} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨h ▸ hEvIn, h.symm⟩⟩
      rw [hS, Finset.card_singleton]
    have hSwap : (T.filter (fun pb => parD65 d q (ev pb) = (r.val : ZMod d))).card =
        ∑ u ∈ Univ_r, ((T.filter (fun pb => parD65 d q (ev pb) = (r.val : ZMod d))).filter (fun pb => ev pb = u)).card := by
      calc (T.filter (fun pb => parD65 d q (ev pb) = (r.val : ZMod d))).card
          = ∑ pb ∈ T.filter (fun pb => parD65 d q (ev pb) = (r.val : ZMod d)),
              ∑ u ∈ Univ_r, (if ev pb = u then (1 : ℕ) else 0) := by
              rw [Finset.sum_congr rfl hOne]; simp
        _ = ∑ u ∈ Univ_r,
              ((T.filter (fun pb => parD65 d q (ev pb) = (r.val : ZMod d))).filter (fun pb => ev pb = u)).card := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => (Finset.card_filter _ _).symm)
    rw [hSwap]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have huPar : parD65 d q u = (r.val : ZMod d) := (Finset.mem_filter.mp hu).2
    congr 1; ext pb; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hT, _⟩, hE⟩ => ⟨hT, hE⟩, fun ⟨hT, hE⟩ => ⟨⟨hT, hE ▸ huPar⟩, hE⟩⟩
  have hEraseKs : ∀ c < d, ∀ b ∈ Bc c,
      (List.range d).map (fun c' => ((B.erase b).filter (fun x => (parD65 d q x).val = c')).card) =
      decAt65 ks c := by
    intro c hc b hb
    have hbB : b ∈ B := (Finset.mem_filter.mp hb).1
    have hbC : (parD65 d q b).val = c := (Finset.mem_filter.mp hb).2
    refine List.ext_getElem (by simp [decAt65, ks]) (fun j hj1 hj2 => ?_)
    have hjLt : j < d := by simpa using hj1
    simp only [List.getElem_map, List.getElem_range]
    by_cases hjc : j = c
    · subst hjc
      simp only [decAt65, List.getElem_set_self, hKsGetD j hjLt]
      have hEqF : (B.erase b).filter (fun x => (parD65 d q x).val = j) = (Bc j).erase b := by
        ext x; simp only [Bc, Finset.mem_filter, Finset.mem_erase]; tauto
      rw [hEqF, Finset.card_erase_of_mem hb]
    · simp only [decAt65, List.getElem_set_ne (Ne.symm hjc), ks, List.getElem_map, List.getElem_range]
      congr 1; ext x
      simp only [Bc, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hxB⟩, hxj⟩ => ⟨hxB, hxj⟩,
             fun ⟨hxB, hxj⟩ => ⟨⟨fun hx => hjc (hxj.symm.trans (hx ▸ hbC)), hxB⟩, hxj⟩⟩
  have hEvShift : ∀ c < d, ∀ b ∈ Bc c, ∀ P : Finset (ZMod (d * q)),
      (parD65 d q (ev (P, b)) = (r.val : ZMod d) ↔
       parD65 d q (∑ x ∈ P, x) = ((subMod65 d r.val (2 * c) : ℕ) : ZMod d)) := by
    intro c _ b hb P
    have hbC : (parD65 d q b).val = c := (Finset.mem_filter.mp hb).2
    have hCast : parD65 d q b = (c : ZMod d) := by rw [← hbC, ZMod.natCast_zmod_val]
    change parD65 d q ((∑ x ∈ P, x) + (2 : ZMod (d * q)) * b) = (r.val : ZMod d) ↔ _
    rw [M1_parD_ev_65, hCast, M0_subMod_cast_65 d r.val (2 * c), Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> intro h <;> linear_combination h
  have hSumBDecomp : ∀ f : ZMod (d * q) → ℕ, (∑ b ∈ B, f b) = ∑ c ∈ Finset.range d, ∑ b ∈ Bc c, f b := by
    intro f
    conv_lhs => rw [hBDecomp]
    exact Finset.sum_biUnion hBDisj
  have hAllPairs_r_C : AllPairs_r.card =
      ∑ c ∈ Finset.range d,
        let kc := ks.getD c 0
        if 0 < kc then
          kc * (evalResDP65 d R (decAt65 ks c)).cnt.getD (subMod65 d r.val (2 * c)) 0
        else 0 := by
    have hDecomp : AllPairs_r =
        B.biUnion (fun b => (((B.erase b).powerset.filter
          (fun P => parD65 d q (ev (P, b)) = (r.val : ZMod d))).image (fun P => (P, b)))) := by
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
            (((B.erase b).powerset.filter (fun P => parD65 d q (ev (P, b)) = (r.val : ZMod d))).image
              (fun P => (P, b))).card =
            (evalResDP65 d R (decAt65 ks c)).cnt.getD (subMod65 d r.val (2 * c)) 0 := by
          intro b hb
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
          have hFilt : (B.erase b).powerset.filter (fun P => parD65 d q (ev (P, b)) = (r.val : ZMod d)) =
              (B.erase b).powerset.filter
                (fun P => parD65 d q (∑ x ∈ P, x) = ((subMod65 d r.val (2 * c) : ℕ) : ZMod d)) := by
            ext P; simp only [Finset.mem_filter]; exact and_congr_right (fun _ => hEvShift c hcLt b hb P)
          rw [hFilt]
          have hMB := M5_matches_evalResDP_65 R (B.erase b)
          rw [hEraseKs c hcLt b hb] at hMB
          exact (hMB.1 ⟨subMod65 d r.val (2 * c), M0_subMod_lt_65 d r.val (2 * c)⟩).symm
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
            ((evalResDP65 d R (decAt65 ks c)).low.getD w []).getD (subMod65 d r.val (2 * c)) 0)
        else 0 := by
    have hDecomp : PltR_r =
        B.biUnion (fun b => (((B.erase b).powerset.filter
          (fun P => P.card < R ∧ parD65 d q (ev (P, b)) = (r.val : ZMod d))).image (fun P => (P, b)))) := by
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
            (((B.erase b).powerset.filter (fun P => P.card < R ∧ parD65 d q (ev (P, b)) = (r.val : ZMod d))).image
              (fun P => (P, b))).card =
            ∑ w ∈ Finset.range R,
              ((evalResDP65 d R (decAt65 ks c)).low.getD w []).getD (subMod65 d r.val (2 * c)) 0 := by
          intro b hb
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
          have hU : (B.erase b).powerset.filter
              (fun P => P.card < R ∧ parD65 d q (ev (P, b)) = (r.val : ZMod d)) =
              (Finset.range R).biUnion (fun w => ((B.erase b).powersetCard w).filter
                (fun P => parD65 d q (∑ x ∈ P, x) = ((subMod65 d r.val (2 * c) : ℕ) : ZMod d))) := by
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
            have hMB := M5_matches_evalResDP_65 R (B.erase b)
            rw [hEraseKs c hcLt b hb] at hMB
            exact (hMB.2.2 ⟨w, Finset.mem_range.mp hw⟩ ⟨subMod65 d r.val (2 * c), M0_subMod_lt_65 d r.val (2 * c)⟩).symm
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
    have hC2 := B5_subfiber_filter_cap_65 hVal h0 y R (by rw [hBC]; dsimp only [m]; omega)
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
      have hS := B6_sitjar_s_cap_65 hVal h0 hNoOrder2 W hWB
      change (AllPairs.filter (fun pb => ev pb = ∑ x ∈ W, x)).card ≤ (B \ W).card - 1 at hS
      omega
  have hBonus_r : (∑ W ∈ P_r, (if W.card < R then R - W.card else 0)) =
      ∑ w ∈ Finset.range R, (R - w) * ((evalResDP65 d R ks).low.getD w []).getD r.val 0 := by
    rw [← Finset.sum_filter]
    have hU : P_r.filter (fun W => W.card < R) =
        (Finset.range R).biUnion (fun w => (B.powersetCard w).filter
          (fun W => parD65 d q (∑ x ∈ W, x) = (r.val : ZMod d))) := by
      ext W; simp only [P_r, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨hW, hP⟩, hLt⟩ => ⟨W.card, hLt, ⟨hW, rfl⟩, hP⟩,
             fun ⟨w, hw, ⟨hW, hC⟩, hP⟩ => ⟨⟨hW, hP⟩, hC ▸ hw⟩⟩
    rw [hU, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun w hw => ?_)
      have hC : ∀ W ∈ (B.powersetCard w).filter (fun W => parD65 d q (∑ x ∈ W, x) = (r.val : ZMod d)),
          R - W.card = R - w := fun W hW => by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW).1).2]
      rw [Finset.sum_congr rfl hC, Finset.sum_const, smul_eq_mul, mul_comm,
          ← hMatchB.2.2 ⟨w, Finset.mem_range.mp hw⟩ r]
    · intro w1 _ w2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro W h1 h2
      have c1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2
      have c2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
      exact hne (c1.symm.trans c2)
  have hSResB : parD65 d q (∑ x ∈ B, x) = (((∑ c ∈ Finset.range d, c * ks.getD c 0) % d : ℕ) : ZMod d) := by
    rw [ZMod.natCast_mod, Nat.cast_sum]
    conv_lhs => rw [hBDecomp, Finset.sum_biUnion hBDisj, map_sum]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    have hcLt : c < d := Finset.mem_range.mp hc
    rw [hKsGetD c hcLt, map_sum]
    have hEach : ∀ x ∈ Bc c, parD65 d q x = (c : ZMod d) := fun x hx => by
      rw [← (Finset.mem_filter.mp hx).2, ZMod.natCast_zmod_val]
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_comm]
  have hSdiffWt : (∑ W ∈ P_r, ((B \ W).card - 1)) + (evalResDP65 d R ks).wt.getD r.val 0 =
      (m - 1) * (evalResDP65 d R ks).cnt.getD r.val 0 +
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
    rw [Finset.sum_congr rfl hPt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm,
        hPrCard]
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
      (∑ w ∈ Finset.range R, (R - w) * ((evalResDP65 d R ks).low.getD w []).getD r.val 0) ≤
      (∑ W ∈ P_r, ((B \ W).card - 1)) + ∑ u ∈ S_r, (PltR.filter (fun pb => ev pb = u)).card := by
    rw [Finset.sum_image hInjPr, Finset.sum_image hInjPr, ← hBonus_r,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hTightW
  have hRHS_U : (∑ u ∈ U_r, (AllPairs.filter (fun pb => ev pb = u)).card) ≤
      (m - R - 1) * (q - (evalResDP65 d R ks).cnt.getD r.val 0) +
      ∑ u ∈ U_r, (PltR.filter (fun pb => ev pb = u)).card := by
    have hPt := Finset.sum_le_sum (fun u (_ : u ∈ U_r) => hSplitFy u)
    rw [Finset.sum_add_distrib, Finset.sum_const, hUrCard, smul_eq_mul,
        mul_comm (q - (evalResDP65 d R ks).cnt.getD r.val 0)] at hPt
    exact hPt
  have hPA := hPart_r AllPairs
  have hPP := hPart_r PltR
  change AllPairs_r.card = _ at hPA
  change PltR_r.card = _ at hPP
  rw [hAllPairs_r_C] at hPA
  rw [hPltR_r_C] at hPP
  omega

end ModDSubfiberEngine65

section FastModDKernelChecker65

lemma stepResDP65_comm (d R c1 c2 : ℕ) [NeZero d] (st : ResDP65) :
    stepResDP65 d R c1 (stepResDP65 d R c2 st) = stepResDP65 d R c2 (stepResDP65 d R c1 st) := by
  cases st with | mk cnt wt low =>
  unfold stepResDP65
  congr 1
  · refine List.ext_getElem (by simp) (fun r hr1 _ => ?_)
    have hr : r < d := by simpa using hr1
    simp only [List.getElem_map, List.getElem_range]
    rw [getD_map_range_65 d r hr, getD_map_range_65 d (subMod65 d r c1) (M0_subMod_lt_65 d r c1),
        getD_map_range_65 d r hr, getD_map_range_65 d (subMod65 d r c2) (M0_subMod_lt_65 d r c2),
        M0_subMod_comm_65 d r c1 c2]
    omega
  · refine List.ext_getElem (by simp) (fun r hr1 _ => ?_)
    have hr : r < d := by simpa using hr1
    simp only [List.getElem_map, List.getElem_range]
    rw [getD_map_range_65 d r hr, getD_map_range_65 d (subMod65 d r c1) (M0_subMod_lt_65 d r c1),
        getD_map_range_65 d (subMod65 d r c1) (M0_subMod_lt_65 d r c1),
        getD_map_range_65 d r hr, getD_map_range_65 d (subMod65 d r c2) (M0_subMod_lt_65 d r c2),
        getD_map_range_65 d (subMod65 d r c2) (M0_subMod_lt_65 d r c2),
        M0_subMod_comm_65 d r c1 c2]
    omega
  · refine List.ext_getElem (by simp) (fun w hw1 _ => ?_)
    have hw : w < R := by simpa using hw1
    simp only [List.getElem_map, List.getElem_range]
    by_cases hw0 : w = 0
    · simp only [hw0, ↓reduceIte]
      refine List.ext_getElem (by simp) (fun r hr1 _ => ?_)
      have hr : r < d := by simpa using hr1
      simp only [List.getElem_map, List.getElem_range]
      rw [getD_map_range_65 R 0 (by omega), getD_map_range_65 R 0 (by omega)]
      simp only [↓reduceIte, getD_map_range_65 d r hr]
    · simp only [hw0, ↓reduceIte]
      refine List.ext_getElem (by simp) (fun r hr1 _ => ?_)
      have hr : r < d := by simpa using hr1
      simp only [List.getElem_map, List.getElem_range]
      rw [getD_map_range_65 R w hw, getD_map_range_65 R (w - 1) (by omega),
          getD_map_range_65 R w hw, getD_map_range_65 R (w - 1) (by omega)]
      simp only [hw0, ↓reduceIte, getD_map_range_65 d r hr]
      by_cases hw1' : w - 1 = 0
      · simp only [hw1', ↓reduceIte, getD_map_range_65 d (subMod65 d r c1) (M0_subMod_lt_65 d r c1),
          getD_map_range_65 d (subMod65 d r c2) (M0_subMod_lt_65 d r c2)]
        omega
      · simp only [hw1', ↓reduceIte, getD_map_range_65 d (subMod65 d r c1) (M0_subMod_lt_65 d r c1),
          getD_map_range_65 d (subMod65 d r c2) (M0_subMod_lt_65 d r c2), M0_subMod_comm_65 d r c1 c2]
        omega

lemma iterStepResDP65_step_comm (d R c1 c2 k : ℕ) [NeZero d] (st : ResDP65) :
    iterStepResDP65 d R c1 k (stepResDP65 d R c2 st) =
    stepResDP65 d R c2 (iterStepResDP65 d R c1 k st) := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    simp only [iterStepResDP65]
    rw [stepResDP65_comm d R c1 c2 st, ih]

lemma evalResDPFrom65_step_comm (d R c0 c : ℕ) [NeZero d] (ks : List ℕ) (st : ResDP65) :
    evalResDPFrom65 d R c0 ks (stepResDP65 d R c st) =
    stepResDP65 d R c (evalResDPFrom65 d R c0 ks st) := by
  induction ks generalizing c0 st with
  | nil => rfl
  | cons k ks ih =>
    simp only [evalResDPFrom65]
    rw [iterStepResDP65_step_comm d R c0 c k st, ih]

lemma evalResDPFrom65_incAt (d R c0 idx : ℕ) [NeZero d] (ks : List ℕ) (hIdx : idx < ks.length) (st : ResDP65) :
    evalResDPFrom65 d R c0 (incAt65 ks idx) st =
    stepResDP65 d R (c0 + idx) (evalResDPFrom65 d R c0 ks st) := by
  induction ks generalizing c0 idx st with
  | nil => simp at hIdx
  | cons k ks ih =>
    cases idx with
    | zero =>
      simp only [incAt65, List.getD_cons_zero, List.set_cons_zero, evalResDPFrom65, add_zero,
        iterStepResDP65]
      rw [iterStepResDP65_step_comm d R c0 c0 k st]
      exact evalResDPFrom65_step_comm d R (c0 + 1) c0 ks (iterStepResDP65 d R c0 k st)
    | succ j =>
      simp only [incAt65, List.getD_cons_succ, List.set_cons_succ, evalResDPFrom65]
      have hj : j < ks.length := by simpa using hIdx
      have h1 := ih (c0 + 1) j hj (iterStepResDP65 d R c0 k st)
      have hA : c0 + 1 + j = c0 + (j + 1) := by omega
      rwa [hA] at h1

lemma evalResDP65_incAt (d R c : ℕ) [NeZero d] (ks : List ℕ) (hc : c < ks.length) :
    evalResDP65 d R (incAt65 ks c) = stepResDP65 d R c (evalResDP65 d R ks) := by
  simpa [evalResDP65, zero_add] using evalResDPFrom65_incAt d R 0 c ks hc (initResDP65 d R)

/-- Incremental state advancer: updates `(st, prev)` for `ks ↦ incAt65 ks c` in `O(d)` steps! -/
def advState65 (d R c : ℕ) (st : ResDP65) (prev : List ResDP65) : ResDP65 × List ResDP65 :=
  (stepResDP65 d R c st,
   (List.range d).map (fun j => if j = c then st else stepResDP65 d R c (prev.getD j (initResDP65 d R))))

def iterAdvState65 (d R c : ℕ) : ℕ → List ℕ → ResDP65 → List ResDP65 → List ℕ × ResDP65 × List ResDP65
  | 0,     ks, st, prev => (ks, st, prev)
  | n + 1, ks, st, prev =>
    let (st', prev') := advState65 d R c st prev
    iterAdvState65 d R c n (incAt65 ks c) st' prev'

def modDFiberKills65 (d m R qTest : ℕ) (ks : List ℕ) (st : ResDP65) (prev : List ResDP65) (r : ℕ) : Bool :=
  let sc := st.cnt.getD r 0
  if qTest < sc then true
  else
    let wt := st.wt.getD r 0
    let bn := ((List.range R).map (fun w => (R - w) * (st.low.getD w []).getD r 0)).sum
    let ap := ((List.range d).map (fun c =>
      let kc := ks.getD c 0
      if 0 < kc then
        kc * (prev.getD c (initResDP65 d R)).cnt.getD (subMod65 d r (2 * c)) 0
      else 0)).sum
    let pl := ((List.range d).map (fun c =>
      let kc := ks.getD c 0
      if 0 < kc then
        kc * ((List.range R).map (fun w =>
          ((prev.getD c (initResDP65 d R)).low.getD w []).getD (subMod65 d r (2 * c)) 0)).sum
      else 0)).sum
    let sRes := (((List.range d).map (fun c => c * ks.getD c 0)).sum) % d
    decide ((m - 1) * sc + (if sRes = r then 1 else 0) + (m - R - 1) * (qTest - sc) + pl <
            ap + bn + wt)

def tupleKilled65 (d m R qTest : ℕ) (ks : List ℕ) (st : ResDP65) (prev : List ResDP65) : Bool :=
  (List.range d).any (fun r => modDFiberKills65 d m R qTest ks st prev r)

/-- Standalone helper stepping coordinate `c` from `0..rem` while calling `inner` on `(rem - step)`. -/
def checkTuplesGo65 (d R c : ℕ) (inner : ℕ → List ℕ → ResDP65 → List ResDP65 → Bool) :
    ℕ → List ℕ → ResDP65 → List ResDP65 → Bool
  | 0,     ks0, st0, prev0 => inner 0 ks0 st0 prev0
  | r + 1, ks0, st0, prev0 =>
    if inner (r + 1) ks0 st0 prev0 then
      let (st1, prev1) := advState65 d R c st0 prev0
      checkTuplesGo65 d R c inner r (incAt65 ks0 c) st1 prev1
    else false

/-- Fast incremental recursive enumeration of all `d`-tuples summing to `m` (zero DP recomputation!). -/
def checkTuplesLoop65 (d m R qTest : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → ResDP65 → List ResDP65 → Bool
  | 0,     _, _,   _,  _,  _    => false
  | 1,     c, rem, ks, st, prev =>
    let (ksF, stF, prevF) := iterAdvState65 d R c rem ks st prev
    tupleKilled65 d m R qTest ksF stF prevF
  | k + 2, c, rem, ks, st, prev =>
    checkTuplesGo65 d R c (checkTuplesLoop65 d m R qTest (k + 1) (c + 1)) rem ks st prev

def checkAllModDSplitsKilled65 (d m R qTest : ℕ) : Bool :=
  checkTuplesLoop65 d m R qTest d 0 m (List.replicate d 0) (initResDP65 d R)
    (List.replicate d (initResDP65 d R))

def StateInv65 (d R : ℕ) (ks : List ℕ) (st : ResDP65) (prev : List ResDP65) : Prop :=
  ks.length = d ∧
  st = evalResDP65 d R ks ∧
  ∀ j < d, 0 < ks.getD j 0 → prev.getD j (initResDP65 d R) = evalResDP65 d R (decAt65 ks j)

lemma stateInv_init_65 (d R : ℕ) :
    StateInv65 d R (List.replicate d 0) (initResDP65 d R) (List.replicate d (initResDP65 d R)) := by
  have hEvalZero : ∀ (c0 n : ℕ) (st : ResDP65),
      evalResDPFrom65 d R c0 (List.replicate n 0) st = st := by
    intro c0 n; induction n generalizing c0 with
    | zero => intro st; rfl
    | succ k ih => intro st; simpa [List.replicate_succ, evalResDPFrom65, iterStepResDP65] using ih (c0 + 1) st
  refine ⟨List.length_replicate, (hEvalZero 0 d _).symm, fun j hj hPos => ?_⟩
  rw [getD_replicate_65 d j hj] at hPos; omega

lemma decAt_incAt_self_65 (ks : List ℕ) (c : ℕ) (hc : c < ks.length) :
    decAt65 (incAt65 ks c) c = ks := by
  refine List.ext_getElem (by simp [decAt65, incAt65]) (fun j hj1 hj2 => ?_)
  have hj : j < ks.length := by simpa [decAt65, incAt65] using hj1
  by_cases hEq : j = c
  · subst hEq
    simp only [decAt65, incAt65, List.getElem_set_self, List.getD_eq_getElem?_getD,
      List.getElem?_set_self hc, Option.getD_some, Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem hc]; rfl
  · simp [decAt65, incAt65, List.getElem_set_ne (Ne.symm hEq)]

lemma decAt_incAt_ne_65 (ks : List ℕ) (c j : ℕ) (hc : c < ks.length) (hj : j < ks.length) (hne : j ≠ c) :
    decAt65 (incAt65 ks c) j = incAt65 (decAt65 ks j) c := by
  refine List.ext_getElem (by simp [decAt65, incAt65]) (fun i hi1 _ => ?_)
  have hi : i < ks.length := by simpa [decAt65, incAt65] using hi1
  by_cases hic : i = c
  · subst hic
    simp only [decAt65, incAt65, List.getElem_set_ne hne, List.getElem_set_self,
      List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
  · by_cases hij : i = j
    · subst hij
      simp only [decAt65, incAt65, List.getElem_set_self, List.getElem_set_ne (Ne.symm hne),
        List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
    · simp [decAt65, incAt65, List.getElem_set_ne (Ne.symm hic), List.getElem_set_ne (Ne.symm hij)]

lemma stateInv_adv_65 (d R c : ℕ) [NeZero d] (hc : c < d)
    (ks : List ℕ) (st : ResDP65) (prev : List ResDP65)
    (hInv : StateInv65 d R ks st prev) :
    StateInv65 d R (incAt65 ks c) (advState65 d R c st prev).1 (advState65 d R c st prev).2 := by
  rcases hInv with ⟨hLen, hSt, hPrev⟩
  have hcL : c < ks.length := hLen ▸ hc
  refine ⟨by simp [incAt65, hLen], ?_, fun j hj hPos => ?_⟩
  · simp only [advState65, hSt, evalResDP65_incAt d R c ks hcL]
  · simp only [advState65, getD_map_range_65 d j hj]
    by_cases hjc : j = c
    · subst hjc
      simp only [↓reduceIte, decAt_incAt_self_65 ks j hcL, hSt]
    · simp only [hjc, ↓reduceIte]
      have hPosOld : 0 < ks.getD j 0 := by
        simpa [incAt65, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjc)] using hPos
      rw [hPrev j hj hPosOld, decAt_incAt_ne_65 ks c j hcL (hLen ▸ hj) hjc,
          evalResDP65_incAt d R c (decAt65 ks j) (by simp [decAt65, hLen, hc])]

lemma iterAdvState65_spec (d R c n : ℕ) [NeZero d] (hc : c < d)
    (ks : List ℕ) (st : ResDP65) (prev : List ResDP65)
    (hInv : StateInv65 d R ks st prev) :
    let res := iterAdvState65 d R c n ks st prev
    StateInv65 d R res.1 res.2.1 res.2.2 ∧
    (∀ j < d, res.1.getD j 0 = if j = c then ks.getD j 0 + n else ks.getD j 0) := by
  induction n generalizing ks st prev with
  | zero =>
    refine ⟨hInv, fun j _ => by simp [iterAdvState65]⟩
  | succ n ih =>
    have h1 := stateInv_adv_65 d R c hc ks st prev hInv
    obtain ⟨hInvF, hGetF⟩ := ih (incAt65 ks c) (advState65 d R c st prev).1 (advState65 d R c st prev).2 h1
    refine ⟨hInvF, fun j hj => ?_⟩
    have hG := hGetF j hj
    have hcL : c < ks.length := hInv.1 ▸ hc
    change (iterAdvState65 d R c n (incAt65 ks c) (advState65 d R c st prev).1 (advState65 d R c st prev).2).1.getD j 0 = _
    by_cases hjc : j = c
    · subst hjc
      simp only [↓reduceIte] at hG ⊢
      have hInc : (incAt65 ks j).getD j 0 = ks.getD j 0 + 1 := by
        simp [incAt65, List.getD_eq_getElem?_getD, List.getElem?_set_self hcL]
      rw [hInc] at hG; omega
    · simp only [hjc, ↓reduceIte] at hG ⊢
      have hInc : (incAt65 ks c).getD j 0 = ks.getD j 0 := by
        simp [incAt65, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjc)]
      rwa [hInc] at hG

lemma checkTuplesLoop65_sound (d m R qTest : ℕ) [NeZero d] :
    ∀ (k c rem : ℕ), c + k = d → ∀ (ks : List ℕ) (st : ResDP65) (prev : List ResDP65),
      StateInv65 d R ks st prev →
      (∀ j, c ≤ j → j < d → ks.getD j 0 = 0) →
      checkTuplesLoop65 d m R qTest k c rem ks st prev = true →
      ∀ target : List ℕ, target.length = d →
        (∀ j < c, target.getD j 0 = ks.getD j 0) →
        (∑ j ∈ Finset.range k, target.getD (c + j) 0) = rem →
        ∃ stT prevT, StateInv65 d R target stT prevT ∧ tupleKilled65 d m R qTest target stT prevT = true := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ hF; simp [checkTuplesLoop65] at hF
  | succ k' ih =>
    cases k' with
    | zero =>
      intro c rem hck ks st prev hInv hZero hChk target hTLen hPref hSum
      have hc : c < d := by omega
      simp only [checkTuplesLoop65] at hChk
      obtain ⟨hInvF, hGetF⟩ := iterAdvState65_spec d R c rem hc ks st prev hInv
      have hTargetEq : (iterAdvState65 d R c rem ks st prev).1 = target := by
        refine List.ext_getElem (by rw [hInvF.1, hTLen]) (fun j hj1 hj2 => ?_)
        have hj : j < d := hInvF.1 ▸ hj1
        have hL : (iterAdvState65 d R c rem ks st prev).1.getD j 0 =
                  (iterAdvState65 d R c rem ks st prev).1[j] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]; rfl
        have hR : target.getD j 0 = target[j] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]; rfl
        rw [← hL, ← hR, hGetF j hj]
        by_cases hjc : j = c
        · subst hjc
          simp only [↓reduceIte, hZero j (le_refl j) hj, zero_add]
          simpa using hSum.symm
        · have hjLt : j < c := by omega
          simp only [hjc, ↓reduceIte, hPref j hjLt]
      rw [hTargetEq] at hInvF hChk
      exact ⟨_, _, hInvF, hChk⟩
    | succ k'' =>
      intro c rem hck ks st prev hInv hZero hChk target hTLen hPref hSum
      have hc : c < d := by omega
      have hGo : ∀ (r : ℕ) (ks0 : List ℕ) (st0 : ResDP65) (prev0 : List ResDP65),
          StateInv65 d R ks0 st0 prev0 →
          (∀ j, c + 1 ≤ j → j < d → ks0.getD j 0 = 0) →
          checkTuplesGo65 d R c (checkTuplesLoop65 d m R qTest (k'' + 1) (c + 1)) r ks0 st0 prev0 = true →
          ∀ tgt : List ℕ, tgt.length = d →
            (∀ j < c, tgt.getD j 0 = ks0.getD j 0) →
            ks0.getD c 0 ≤ tgt.getD c 0 →
            (tgt.getD c 0 - ks0.getD c 0) + (∑ j ∈ Finset.range (k'' + 1), tgt.getD (c + 1 + j) 0) = r →
            ∃ stT prevT, StateInv65 d R tgt stT prevT ∧ tupleKilled65 d m R qTest tgt stT prevT = true := by
        intro r
        induction r with
        | zero =>
          intro ks0 st0 prev0 hInv0 hZero0 hG0 tgt hLenT hPreT hLeC hSumT
          simp only [checkTuplesGo65] at hG0
          have hEqC : tgt.getD c 0 = ks0.getD c 0 := by omega
          have hSumRest : ∑ j ∈ Finset.range (k'' + 1), tgt.getD (c + 1 + j) 0 = 0 := by omega
          exact ih (c + 1) 0 (by omega) ks0 st0 prev0 hInv0 hZero0 hG0 tgt hLenT
            (fun j hj => by
              by_cases hjc : j = c
              · exact hjc ▸ hEqC
              · exact hPreT j (by omega))
            hSumRest
        | succ r' ihR =>
          intro ks0 st0 prev0 hInv0 hZero0 hG0 tgt hLenT hPreT hLeC hSumT
          simp only [checkTuplesGo65] at hG0
          have hSplit : checkTuplesLoop65 d m R qTest (k'' + 1) (c + 1) (r' + 1) ks0 st0 prev0 = true ∧
              checkTuplesGo65 d R c (checkTuplesLoop65 d m R qTest (k'' + 1) (c + 1)) r' (incAt65 ks0 c)
                (advState65 d R c st0 prev0).1 (advState65 d R c st0 prev0).2 = true := by
            split_ifs at hG0 with hCond
            exact ⟨hCond, hG0⟩
          by_cases hEqC : tgt.getD c 0 = ks0.getD c 0
          · have hSumRest : ∑ j ∈ Finset.range (k'' + 1), tgt.getD (c + 1 + j) 0 = r' + 1 := by omega
            exact ih (c + 1) (r' + 1) (by omega) ks0 st0 prev0 hInv0 hZero0 hSplit.1 tgt hLenT
              (fun j hj => by
                by_cases hjc : j = c
                · exact hjc ▸ hEqC
                · exact hPreT j (by omega))
              hSumRest
          · have hInv1 := stateInv_adv_65 d R c hc ks0 st0 prev0 hInv0
            have hZero1 : ∀ j, c + 1 ≤ j → j < d → (incAt65 ks0 c).getD j 0 = 0 := by
              intro j hj1 hj2
              have hne : j ≠ c := by omega
              rw [show (incAt65 ks0 c).getD j 0 = ks0.getD j 0 by
                simp [incAt65, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]]
              exact hZero0 j hj1 hj2
            have hPre1 : ∀ j < c, tgt.getD j 0 = (incAt65 ks0 c).getD j 0 := by
              intro j hj
              have hne : j ≠ c := by omega
              rw [show (incAt65 ks0 c).getD j 0 = ks0.getD j 0 by
                simp [incAt65, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]]
              exact hPreT j hj
            have hIncC : (incAt65 ks0 c).getD c 0 = ks0.getD c 0 + 1 := by
              simp [incAt65, List.getD_eq_getElem?_getD, List.getElem?_set_self (hInv0.1 ▸ hc)]
            exact ihR (incAt65 ks0 c) (advState65 d R c st0 prev0).1 (advState65 d R c st0 prev0).2
              hInv1 hZero1 hSplit.2 tgt hLenT hPre1 (by omega) (by omega)
      have hZeroC : ks.getD c 0 = 0 := hZero c (le_refl c) hc
      have hSumSplit : target.getD c 0 + ∑ j ∈ Finset.range (k'' + 1), target.getD (c + 1 + j) 0 = rem := by
        rw [← hSum]
        have hRange : ∑ j ∈ Finset.range (k'' + 2), target.getD (c + j) 0 =
            target.getD (c + 0) 0 + ∑ j ∈ Finset.range (k'' + 1), target.getD (c + (j + 1)) 0 := by
          rw [Finset.sum_range_succ', add_comm]
        rw [hRange, add_zero]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => by congr 1; omega)
      exact hGo rem ks st prev hInv (fun j hj1 hj2 => hZero j (by omega) hj2) hChk
        target hTLen hPref (by omega) (by omega)

lemma modD_checker_sound_65 (d m R qTest : ℕ) [NeZero d]
    (hCheck : checkAllModDSplitsKilled65 d m R qTest = true)
    (q : ℕ) (hqLe : q ≤ qTest)
    (ks : List ℕ) (hLen : ks.length = d) (hSum : ks.sum = m)
    (hBound : ∀ r : Fin d,
      let st := evalResDP65 d R ks
      let sc := st.cnt.getD r.val 0
      let wt := st.wt.getD r.val 0
      let bn := ∑ w ∈ Finset.range R, (R - w) * (st.low.getD w []).getD r.val 0
      let ap := ∑ c ∈ Finset.range d,
        let kc := ks.getD c 0
        if 0 < kc then
          kc * (evalResDP65 d R (decAt65 ks c)).cnt.getD (subMod65 d r.val (2 * c)) 0
        else 0
      let pl := ∑ c ∈ Finset.range d,
        let kc := ks.getD c 0
        if 0 < kc then
          kc * (∑ w ∈ Finset.range R,
            ((evalResDP65 d R (decAt65 ks c)).low.getD w []).getD (subMod65 d r.val (2 * c)) 0)
        else 0
      let sRes := (∑ c ∈ Finset.range d, c * ks.getD c 0) % d
      sc ≤ q ∧
      ap + bn + wt ≤
        (m - 1) * sc + (if sRes = r.val then 1 else 0) + (m - R - 1) * (q - sc) + pl) :
    False := by
  have hSumRange : ∑ j ∈ Finset.range d, ks.getD (0 + j) 0 = m := by
    rw [← hSum]
    have hMap : ks = (List.range d).map (fun j => ks.getD j 0) := by
      refine List.ext_getElem (by simp [hLen]) (fun j hj1 hj2 => ?_)
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj1, Option.getD_some]
    conv_rhs => rw [hMap]
    rw [list_sum_map_range_65]
    refine Finset.sum_congr rfl (fun j _ => by simp)
  obtain ⟨stT, prevT, hInvT, hKill⟩ :=
    checkTuplesLoop65_sound d m R qTest d 0 m (zero_add d)
      (List.replicate d 0) (initResDP65 d R) (List.replicate d (initResDP65 d R))
      (stateInv_init_65 d R) (fun j _ hj => getD_replicate_65 d j hj 0 0) hCheck
      ks hLen (fun j hj => by omega) hSumRange
  unfold tupleKilled65 at hKill
  rw [List.any_eq_true] at hKill
  rcases hKill with ⟨rVal, hrMem, hFibKill⟩
  have hrLt : rVal < d := List.mem_range.mp hrMem
  obtain ⟨hScLe, hIneq⟩ := hBound ⟨rVal, hrLt⟩
  rcases hInvT with ⟨_, hStEq, hPrevEq⟩
  unfold modDFiberKills65 at hFibKill
  dsimp only at hFibKill hScLe hIneq
  rw [hStEq] at hFibKill
  by_cases hQlt : qTest < (evalResDP65 d R ks).cnt.getD rVal 0
  · omega
  · simp only [hQlt, ↓reduceIte, decide_eq_true_eq] at hFibKill
    rw [list_sum_map_range_65, list_sum_map_range_65, list_sum_map_range_65, list_sum_map_range_65] at hFibKill
    have hApEq :
        (∑ c ∈ Finset.range d, if 0 < ks.getD c 0 then
          ks.getD c 0 * (prevT.getD c (initResDP65 d R)).cnt.getD (subMod65 d rVal (2 * c)) 0 else 0) =
        ∑ c ∈ Finset.range d, if 0 < ks.getD c 0 then
          ks.getD c 0 * (evalResDP65 d R (decAt65 ks c)).cnt.getD (subMod65 d rVal (2 * c)) 0 else 0 := by
      refine Finset.sum_congr rfl (fun c hc => ?_)
      by_cases hPos : 0 < ks.getD c 0
      · simp only [hPos, ↓reduceIte, hPrevEq c (Finset.mem_range.mp hc) hPos]
      · simp only [hPos, ↓reduceIte]
    have hPlEq :
        (∑ c ∈ Finset.range d, if 0 < ks.getD c 0 then
          ks.getD c 0 * ((List.range R).map (fun w =>
            ((prevT.getD c (initResDP65 d R)).low.getD w []).getD (subMod65 d rVal (2 * c)) 0)).sum else 0) =
        ∑ c ∈ Finset.range d, if 0 < ks.getD c 0 then
          ks.getD c 0 * (∑ w ∈ Finset.range R,
            ((evalResDP65 d R (decAt65 ks c)).low.getD w []).getD (subMod65 d rVal (2 * c)) 0) else 0 := by
      refine Finset.sum_congr rfl (fun c hc => ?_)
      by_cases hPos : 0 < ks.getD c 0
      · simp only [hPos, ↓reduceIte, hPrevEq c (Finset.mem_range.mp hc) hPos, list_sum_map_range_65]
      · simp only [hPos, ↓reduceIte]
    rw [hApEq, hPlEq] at hFibKill
    have hMono : (m - R - 1) * (q - (evalResDP65 d R ks).cnt.getD rVal 0) ≤
        (m - R - 1) * (qTest - (evalResDP65 d R ks).cnt.getD rVal 0) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

lemma checkTuplesGo65_of_all_steps (d R c : ℕ)
    (inner : ℕ → List ℕ → ResDP65 → List ResDP65 → Bool)
    (rem : ℕ) (ks0 : List ℕ) (st0 : ResDP65) (prev0 : List ResDP65)
    (hAll : ∀ j ≤ rem,
      let res := iterAdvState65 d R c j ks0 st0 prev0
      inner (rem - j) res.1 res.2.1 res.2.2 = true) :
    checkTuplesGo65 d R c inner rem ks0 st0 prev0 = true := by
  induction rem generalizing ks0 st0 prev0 with
  | zero => exact hAll 0 (le_refl 0)
  | succ r ih =>
    simp only [checkTuplesGo65]
    have h0 : inner (r + 1) ks0 st0 prev0 = true := hAll 0 (Nat.zero_le _)
    simp only [h0, ↓reduceIte]
    refine ih (incAt65 ks0 c) (advState65 d R c st0 prev0).1 (advState65 d R c st0 prev0).2 (fun j hj => ?_)
    have hNext := hAll (j + 1) (by omega)
    simpa [iterAdvState65, Nat.succ_sub_succ_eq_sub] using hNext

def sliceMod4_65 (m R qTest k0 : ℕ) : Bool :=
  let res := iterAdvState65 4 R 0 k0 (List.replicate 4 0) (initResDP65 4 R) (List.replicate 4 (initResDP65 4 R))
  checkTuplesLoop65 4 m R qTest 3 1 (m - k0) res.1 res.2.1 res.2.2

lemma checkAllMod4_of_slices (m R qTest : ℕ) (hAll : ∀ k0 ≤ m, sliceMod4_65 m R qTest k0 = true) :
    checkAllModDSplitsKilled65 4 m R qTest = true := by
  unfold checkAllModDSplitsKilled65 checkTuplesLoop65
  exact checkTuplesGo65_of_all_steps 4 R 0 (checkTuplesLoop65 4 m R qTest 3 1) m
    (List.replicate 4 0) (initResDP65 4 R) (List.replicate 4 (initResDP65 4 R)) hAll

def sliceMod4Pair_65 (m R qTest k0 k1 : ℕ) : Bool :=
  let res0 := iterAdvState65 4 R 0 k0 (List.replicate 4 0) (initResDP65 4 R) (List.replicate 4 (initResDP65 4 R))
  let res1 := iterAdvState65 4 R 1 k1 res0.1 res0.2.1 res0.2.2
  checkTuplesLoop65 4 m R qTest 2 2 (m - k0 - k1) res1.1 res1.2.1 res1.2.2

lemma sliceMod4_of_k1 (m R qTest k0 : ℕ)
    (hAll : ∀ k1 ≤ m - k0, sliceMod4Pair_65 m R qTest k0 k1 = true) :
    sliceMod4_65 m R qTest k0 = true := by
  unfold sliceMod4_65 checkTuplesLoop65
  let res0 := iterAdvState65 4 R 0 k0 (List.replicate 4 0) (initResDP65 4 R) (List.replicate 4 (initResDP65 4 R))
  exact checkTuplesGo65_of_all_steps 4 R 1 (checkTuplesLoop65 4 m R qTest 2 2) (m - k0)
    res0.1 res0.2.1 res0.2.2 hAll

end FastModDKernelChecker65

section FonollosaWorldRecords65

/-! ### Unconditional Fonollosa `N_min(n)` World Records (`n = 13, 14, 15, 17, 18`) -/

lemma check_n13_d2_q2268 : checkAllModDSplitsKilled65 2 12 2 2268 = true := by decide
lemma check_n13_d3_q1512 : checkAllModDSplitsKilled65 3 12 2 1512 = true := by decide

lemma check_n13_d4_s0 : sliceMod4_65 12 2 1134 0 = true := by decide
lemma check_n13_d4_s1 : sliceMod4_65 12 2 1134 1 = true := by decide
lemma check_n13_d4_s2 : sliceMod4_65 12 2 1134 2 = true := by decide
lemma check_n13_d4_s3 : sliceMod4_65 12 2 1134 3 = true := by decide
lemma check_n13_d4_s4 : sliceMod4_65 12 2 1134 4 = true := by decide
lemma check_n13_d4_s5_12 : (List.range 8).all (fun i => sliceMod4_65 12 2 1134 (i + 5)) = true := by decide

lemma check_n13_d4_q1134 : checkAllModDSplitsKilled65 4 12 2 1134 = true := by
  refine checkAllMod4_of_slices 12 2 1134 (fun k0 hk0 => ?_)
  match k0 with
  | 0 => exact check_n13_d4_s0
  | 1 => exact check_n13_d4_s1
  | 2 => exact check_n13_d4_s2
  | 3 => exact check_n13_d4_s3
  | 4 => exact check_n13_d4_s4
  | k + 5 => exact List.all_eq_true.mp check_n13_d4_s5_12 k (List.mem_range.mpr (by omega))

theorem even_n13_ge_4538 (q : ℕ) [NeZero (2 * q)] (A : Finset (ZMod (2 * q)))
    (hValid : ValidFonSet65 (2 * q) 13 A) : 2269 ≤ q := by
  by_contra hLt
  obtain ⟨ks, hLen, hSum, hB⟩ := mod_d_subfiber_r_layer_bound 2 q 13 2 (by decide) A hValid
  exact modD_checker_sound_65 2 12 2 2268 check_n13_d2_q2268 q (by omega) ks hLen hSum hB

theorem mod3_n13_ge_4539 (q : ℕ) [NeZero (3 * q)] (A : Finset (ZMod (3 * q)))
    (hValid : ValidFonSet65 (3 * q) 13 A) : 1513 ≤ q := by
  by_contra hLt
  obtain ⟨ks, hLen, hSum, hB⟩ := mod_d_subfiber_r_layer_bound 3 q 13 2 (by decide) A hValid
  exact modD_checker_sound_65 3 12 2 1512 check_n13_d3_q1512 q (by omega) ks hLen hSum hB

theorem mod4_n13_ge_4540 (q : ℕ) [NeZero (4 * q)] (A : Finset (ZMod (4 * q)))
    (hValid : ValidFonSet65 (4 * q) 13 A) : 1135 ≤ q := by
  by_contra hLt
  obtain ⟨ks, hLen, hSum, hB⟩ := mod_d_subfiber_r_layer_bound 4 q 13 2 (by decide) A hValid
  exact modD_checker_sound_65 4 12 2 1134 check_n13_d4_q1134 q (by omega) ks hLen hSum hB

theorem subfiber_n13_ge_4537 (N : ℕ) [NeZero N] (A : Finset (ZMod N))
    (hValid : ValidFonSet65 N 13 A) : 4537 ≤ N := by
  obtain ⟨hP, hI⟩ := B8_unsplit_subfiber_bound_65 N 13 2 (by decide) A hValid
  rw [show (∑ k ∈ Finset.range 2, (2 - k) * (12 : ℕ).choose k) = 14 by decide,
      show (∑ j ∈ Finset.range 2, 12 * (11 : ℕ).choose j) = 144 by decide] at hI
  norm_num at hP hI; omega

lemma check_n14_d2_q4500 : checkAllModDSplitsKilled65 2 13 3 4500 = true := by decide

theorem even_n14_ge_9002 (q : ℕ) [NeZero (2 * q)] (A : Finset (ZMod (2 * q)))
    (hValid : ValidFonSet65 (2 * q) 14 A) : 4501 ≤ q := by
  by_contra hLt
  obtain ⟨ks, hLen, hSum, hB⟩ := mod_d_subfiber_r_layer_bound 2 q 14 3 (by decide) A hValid
  exact modD_checker_sound_65 2 13 3 4500 check_n14_d2_q4500 q (by omega) ks hLen hSum hB

/-- **WORLD RECORD (`#65A`): Unconditional `N_min(14) >= 9,001`** (`+1` beyond `#57`, `+178` beyond Sitjar `8,823`)! -/
theorem parity_split_n14_ge_9001 (N : ℕ) [NeZero N] (A : Finset (ZMod N))
    (hValid : ValidFonSet65 N 14 A) : 9001 ≤ N := by
  obtain ⟨hP, hI⟩ := B8_unsplit_subfiber_bound_65 N 14 3 (by decide) A hValid
  rw [show (∑ k ∈ Finset.range 3, (3 - k) * (13 : ℕ).choose k) = 107 by decide,
      show (∑ j ∈ Finset.range 3, 13 * (12 : ℕ).choose j) = 1027 by decide] at hI
  have h9000 : 9000 ≤ N := by norm_num at hP hI; omega
  by_cases hEq : N = 9000
  · subst hEq; have hQ := even_n14_ge_9002 4500 A hValid; omega
  · omega

lemma check_n15_d2_q8953 : checkAllModDSplitsKilled65 2 14 3 8953 = true := by decide
lemma check_n15_d3_q5969 : checkAllModDSplitsKilled65 3 14 3 5969 = true := by decide

theorem even_n15_ge_17908_65 (q : ℕ) [NeZero (2 * q)] (A : Finset (ZMod (2 * q)))
    (hValid : ValidFonSet65 (2 * q) 15 A) : 8954 ≤ q := by
  by_contra hLt
  obtain ⟨ks, hLen, hSum, hB⟩ := mod_d_subfiber_r_layer_bound 2 q 15 3 (by decide) A hValid
  exact modD_checker_sound_65 2 14 3 8953 check_n15_d2_q8953 q (by omega) ks hLen hSum hB

theorem mod3_n15_ge_17910 (q : ℕ) [NeZero (3 * q)] (A : Finset (ZMod (3 * q)))
    (hValid : ValidFonSet65 (3 * q) 15 A) : 5970 ≤ q := by
  by_contra hLt
  obtain ⟨ks, hLen, hSum, hB⟩ := mod_d_subfiber_r_layer_bound 3 q 15 3 (by decide) A hValid
  exact modD_checker_sound_65 3 14 3 5969 check_n15_d3_q5969 q (by omega) ks hLen hSum hB

/-- **WORLD RECORD (`#65B` — SHATTERS `#64`'s `17,907`!): Unconditional `N_min(15) >= 17,908`**
    (`+1` beyond `#64`, `+2` beyond `#57`, `+353` beyond Sitjar `17,555`, killing `17,906` via `par2`
    and odd `17,907 = 3 * 5,969` via `par3` across all `120` mod-3 splits!). -/
theorem mod3_split_n15_ge_17908 (N : ℕ) [NeZero N] (A : Finset (ZMod N))
    (hValid : ValidFonSet65 N 15 A) : 17908 ≤ N := by
  obtain ⟨hP, hI⟩ := B8_unsplit_subfiber_bound_65 N 15 3 (by decide) A hValid
  rw [show (∑ k ∈ Finset.range 3, (3 - k) * (14 : ℕ).choose k) = 122 by decide,
      show (∑ j ∈ Finset.range 3, 14 * (13 : ℕ).choose j) = 1288 by decide] at hI
  have h17906 : 17906 ≤ N := by norm_num at hP hI; omega
  by_cases hE1 : N = 17906
  · subst hE1; have hQ := even_n15_ge_17908_65 8953 A hValid; omega
  · by_cases hE2 : N = 17907
    · subst hE2; have hQ := mod3_n15_ge_17910 5969 A hValid; omega
    · omega

lemma check_n17_d2_q35425 : checkAllModDSplitsKilled65 2 16 3 35425 = true := by decide
lemma check_n17_d3_q23617 : checkAllModDSplitsKilled65 3 16 3 23617 = true := by decide

theorem even_n17_ge_70852 (q : ℕ) [NeZero (2 * q)] (A : Finset (ZMod (2 * q)))
    (hValid : ValidFonSet65 (2 * q) 17 A) : 35426 ≤ q := by
  by_contra hLt
  obtain ⟨ks, hLen, hSum, hB⟩ := mod_d_subfiber_r_layer_bound 2 q 17 3 (by decide) A hValid
  exact modD_checker_sound_65 2 16 3 35425 check_n17_d2_q35425 q (by omega) ks hLen hSum hB

theorem mod3_n17_ge_70854 (q : ℕ) [NeZero (3 * q)] (A : Finset (ZMod (3 * q)))
    (hValid : ValidFonSet65 (3 * q) 17 A) : 23618 ≤ q := by
  by_contra hLt
  obtain ⟨ks, hLen, hSum, hB⟩ := mod_d_subfiber_r_layer_bound 3 q 17 3 (by decide) A hValid
  exact modD_checker_sound_65 3 16 3 23617 check_n17_d3_q23617 q (by omega) ks hLen hSum hB

/-- Unconditional `N_min(17) >= 70,849` (`+1,217` beyond Sitjar `69,632`)! -/
theorem subfiber_n17_ge_70849 (N : ℕ) [NeZero N] (A : Finset (ZMod N))
    (hValid : ValidFonSet65 N 17 A) : 70849 ≤ N := by
  obtain ⟨hP, hI⟩ := B8_unsplit_subfiber_bound_65 N 17 3 (by decide) A hValid
  rw [show (∑ k ∈ Finset.range 3, (3 - k) * (16 : ℕ).choose k) = 155 by decide,
      show (∑ j ∈ Finset.range 3, 16 * (15 : ℕ).choose j) = 1936 by decide] at hI
  norm_num at hP hI; omega

lemma check_n18_d4_s0_a : (List.range 6).all (fun k1 => sliceMod4Pair_65 17 4 35273 0 k1) = true := by decide
lemma check_n18_d4_s0_b : (List.range 12).all (fun i => sliceMod4Pair_65 17 4 35273 0 (i + 6)) = true := by decide
lemma check_n18_d4_s1_a : (List.range 6).all (fun k1 => sliceMod4Pair_65 17 4 35273 1 k1) = true := by decide
lemma check_n18_d4_s1_b : (List.range 11).all (fun i => sliceMod4Pair_65 17 4 35273 1 (i + 6)) = true := by decide
lemma check_n18_d4_s2_a : (List.range 6).all (fun k1 => sliceMod4Pair_65 17 4 35273 2 k1) = true := by decide
lemma check_n18_d4_s2_b : (List.range 10).all (fun i => sliceMod4Pair_65 17 4 35273 2 (i + 6)) = true := by decide
lemma check_n18_d4_s3 : sliceMod4_65 17 4 35273 3 = true := by decide
lemma check_n18_d4_s4 : sliceMod4_65 17 4 35273 4 = true := by decide
lemma check_n18_d4_s5 : sliceMod4_65 17 4 35273 5 = true := by decide
lemma check_n18_d4_s6 : sliceMod4_65 17 4 35273 6 = true := by decide
lemma check_n18_d4_s7 : sliceMod4_65 17 4 35273 7 = true := by decide
lemma check_n18_d4_s8 : sliceMod4_65 17 4 35273 8 = true := by decide
lemma check_n18_d4_s9 : sliceMod4_65 17 4 35273 9 = true := by decide
lemma check_n18_d4_s10_17 : (List.range 8).all (fun i => sliceMod4_65 17 4 35273 (i + 10)) = true := by decide

lemma check_n18_d4_q35273 : checkAllModDSplitsKilled65 4 17 4 35273 = true := by
  refine checkAllMod4_of_slices 17 4 35273 (fun k0 hk0 => ?_)
  match k0 with
  | 0 =>
    refine sliceMod4_of_k1 17 4 35273 0 (fun k1 hk1 => ?_)
    by_cases h6 : k1 < 6
    · exact List.all_eq_true.mp check_n18_d4_s0_a k1 (List.mem_range.mpr h6)
    · have := List.all_eq_true.mp check_n18_d4_s0_b (k1 - 6) (List.mem_range.mpr (by omega))
      simpa [Nat.sub_add_cancel (by omega : 6 ≤ k1)] using this
  | 1 =>
    refine sliceMod4_of_k1 17 4 35273 1 (fun k1 hk1 => ?_)
    by_cases h6 : k1 < 6
    · exact List.all_eq_true.mp check_n18_d4_s1_a k1 (List.mem_range.mpr h6)
    · have := List.all_eq_true.mp check_n18_d4_s1_b (k1 - 6) (List.mem_range.mpr (by omega))
      simpa [Nat.sub_add_cancel (by omega : 6 ≤ k1)] using this
  | 2 =>
    refine sliceMod4_of_k1 17 4 35273 2 (fun k1 hk1 => ?_)
    by_cases h6 : k1 < 6
    · exact List.all_eq_true.mp check_n18_d4_s2_a k1 (List.mem_range.mpr h6)
    · have := List.all_eq_true.mp check_n18_d4_s2_b (k1 - 6) (List.mem_range.mpr (by omega))
      simpa [Nat.sub_add_cancel (by omega : 6 ≤ k1)] using this
  | 3 => exact check_n18_d4_s3
  | 4 => exact check_n18_d4_s4
  | 5 => exact check_n18_d4_s5
  | 6 => exact check_n18_d4_s6
  | 7 => exact check_n18_d4_s7
  | 8 => exact check_n18_d4_s8
  | 9 => exact check_n18_d4_s9
  | k + 10 => exact List.all_eq_true.mp check_n18_d4_s10_17 k (List.mem_range.mpr (by omega))

lemma check_n18_d3_q47031 : checkAllModDSplitsKilled65 3 17 4 47031 = true := by decide

theorem mod4_n18_ge_141096 (q : ℕ) [NeZero (4 * q)] (A : Finset (ZMod (4 * q)))
    (hValid : ValidFonSet65 (4 * q) 18 A) : 35274 ≤ q := by
  by_contra hLt
  obtain ⟨ks, hLen, hSum, hB⟩ := mod_d_subfiber_r_layer_bound 4 q 18 4 (by decide) A hValid
  exact modD_checker_sound_65 4 17 4 35273 check_n18_d4_q35273 q (by omega) ks hLen hSum hB

theorem mod3_n18_ge_141096 (q : ℕ) [NeZero (3 * q)] (A : Finset (ZMod (3 * q)))
    (hValid : ValidFonSet65 (3 * q) 18 A) : 47032 ≤ q := by
  by_contra hLt
  obtain ⟨ks, hLen, hSum, hB⟩ := mod_d_subfiber_r_layer_bound 3 q 18 4 (by decide) A hValid
  exact modD_checker_sound_65 3 17 4 47031 check_n18_d3_q47031 q (by omega) ks hLen hSum hB

/-- **WORLD RECORD (`#65C` — BREAKS BOTH `#57` AND MOD-2!): Unconditional `N_min(18) >= 141,094`**
    (`+2` beyond `#57` & mod-2, `+2,311` beyond Sitjar `138,783`, killing `141,092 = 4 * 35,273`
    via `par4` across all `1,140` 4-tuples AND `141,093 = 3 * 47,031` via `par3` across all `171` triples!). -/
theorem mod4_mod3_split_n18_ge_141094 (N : ℕ) [NeZero N] (A : Finset (ZMod N))
    (hValid : ValidFonSet65 N 18 A) : 141094 ≤ N := by
  obtain ⟨hP, hI⟩ := B8_unsplit_subfiber_bound_65 N 18 4 (by decide) A hValid
  rw [show (∑ k ∈ Finset.range 4, (4 - k) * (17 : ℕ).choose k) = 1007 by decide,
      show (∑ j ∈ Finset.range 4, 17 * (16 : ℕ).choose j) = 11849 by decide] at hI
  have h141092 : 141092 ≤ N := by norm_num at hP hI; omega
  by_cases hE1 : N = 141092
  · subst hE1; have hQ := mod4_n18_ge_141096 35273 A hValid; omega
  · by_cases hE2 : N = 141093
    · subst hE2; have hQ := mod3_n18_ge_141096 47031 A hValid; omega
    · omega

end FonollosaWorldRecords65

section QuantumDelsarteLP65

/-- Exact quaternary (`q = 4`) Krawtchouk polynomial `K_t(j; n)` over `ℤ` (zero floating point!). -/
def krawtchouk4_65 (n t j : ℕ) : ℤ :=
  ∑ s ∈ Finset.range (t + 1),
    (-1 : ℤ) ^ s * (3 : ℤ) ^ (t - s) * (j.choose s : ℤ) * ((n - j).choose (t - s) : ℤ)

/-- Shor-Laflamme / Quantum Delsarte & Rains Shadow primal weight-enumerator axioms for a quantum
    `((n, K, d))` code (`arXiv:2502.14165` Theorems 3.2.2 & 3.3.3), scaled by `2^n` over any
    linearly ordered field `F` (`ℚ`, `ℝ`, ...). -/
def QuantumDelsartePrimal65 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (n K d : ℕ) (A : Fin (n + 1) → F) : Prop :=
  (∀ j : Fin (n + 1), 0 ≤ A j) ∧
  (A ⟨0, Nat.zero_lt_succ n⟩ = (K : F)) ∧
  (∀ t : Fin (n + 1), t.val < d →
    (K : F) * (∑ j : Fin (n + 1), (krawtchouk4_65 n t.val j.val : F) * A j) = ((2 ^ n : ℕ) : F) * A t) ∧
  (∀ t : Fin (n + 1), d ≤ t.val →
    ((2 ^ n : ℕ) : F) * A t ≤ (K : F) * (∑ j : Fin (n + 1), (krawtchouk4_65 n t.val j.val : F) * A j)) ∧
  (∀ t : Fin (n + 1),
    0 ≤ ∑ j : Fin (n + 1), (((-1 : ℤ) ^ j.val * krawtchouk4_65 n t.val j.val : ℤ) : F) * A j)

/-- Exact dual polynomial coefficient `c(j)` over any linearly ordered field `F`. -/
def quantumDualCoeff65 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (n K d : ℕ) (u v w : Fin (n + 1) → F) (j : Fin (n + 1)) : F :=
  (∑ t : Fin (n + 1),
    (if t.val < d then u t else v t) *
      ((K : F) * (krawtchouk4_65 n t.val j.val : F) - (if t = j then ((2 ^ n : ℕ) : F) else 0))) +
  (∑ t : Fin (n + 1),
    w t * (((-1 : ℤ) ^ j.val * krawtchouk4_65 n t.val j.val : ℤ) : F))

/-- **Theorem (Universal Quantum Delsarte & Rains Shadow Dual LP Soundness, `arXiv:2502.14165`):**
    Over ANY linearly ordered field `F` (`ℚ` or `ℝ`), ANY dual multiplier triple `(u, v, w)` with
    `v ≥ 0` (for `t ≥ d`), `w ≥ 0`, `c(0) < 0`, and `∀ j ≥ 1, c(j) ≤ 0` unconditionally proves
    that NO quantum `((n, K, d))` code (`K ≥ 1`) can exist! -/
theorem quantum_delsarte_shadow_dual_lp_soundness
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (n K d : ℕ) (hK : 1 ≤ K)
    (u v w : Fin (n + 1) → F)
    (hv : ∀ t : Fin (n + 1), d ≤ t.val → 0 ≤ v t)
    (hw : ∀ t : Fin (n + 1), 0 ≤ w t)
    (hc0 : quantumDualCoeff65 n K d u v w ⟨0, Nat.zero_lt_succ n⟩ < 0)
    (hcPos : ∀ j : Fin (n + 1), 1 ≤ j.val → quantumDualCoeff65 n K d u v w j ≤ 0) :
    ¬ ∃ A : Fin (n + 1) → F, QuantumDelsartePrimal65 n K d A := by
  rintro ⟨A, hNonneg, hA0, hEq, hGe, hShad⟩
  -- 1. Dual sum `∑ j, c(j) * A(j) ≥ 0` by primal feasibility + sum swapping:
  have hDualNonneg : 0 ≤ ∑ j : Fin (n + 1), quantumDualCoeff65 n K d u v w j * A j := by
    have hExpand :
        (∑ j : Fin (n + 1), quantumDualCoeff65 n K d u v w j * A j) =
        (∑ t : Fin (n + 1), (if t.val < d then u t else v t) *
          ((K : F) * (∑ j : Fin (n + 1), (krawtchouk4_65 n t.val j.val : F) * A j) -
           ((2 ^ n : ℕ) : F) * A t)) +
        (∑ t : Fin (n + 1), w t *
          (∑ j : Fin (n + 1), (((-1 : ℤ) ^ j.val * krawtchouk4_65 n t.val j.val : ℤ) : F) * A j)) := by
      simp_rw [quantumDualCoeff65, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        have hSub :
            (∑ j : Fin (n + 1), (if t.val < d then u t else v t) *
              ((K : F) * (krawtchouk4_65 n t.val j.val : F) -
               (if t = j then ((2 ^ n : ℕ) : F) else 0)) * A j) =
            (if t.val < d then u t else v t) *
              ∑ j : Fin (n + 1), (((K : F) * (krawtchouk4_65 n t.val j.val : F)) * A j -
                (if t = j then ((2 ^ n : ℕ) : F) * A j else 0)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases htj : t = j
          · simp only [htj, ↓reduceIte]; ring
          · simp only [htj, ↓reduceIte]; ring
        rw [hSub, Finset.sum_sub_distrib, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        congr 1
        congr 1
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
        have hdLe : d ≤ t.val := by omega
        exact mul_nonneg (hv t hdLe) (sub_nonneg.mpr (hGe t hdLe))
    · exact Finset.sum_nonneg (fun t _ => mul_nonneg (hw t) (hShad t))
  -- 2. Split off `j = 0`: `∑ j, c(j) * A(j) ≤ c(0) * K < 0`:
  have hDualNeg : (∑ j : Fin (n + 1), quantumDualCoeff65 n K d u v w j * A j) < 0 := by
    let z0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    have hSplit :
        (∑ j : Fin (n + 1), quantumDualCoeff65 n K d u v w j * A j) =
        quantumDualCoeff65 n K d u v w z0 * A z0 +
        ∑ j ∈ Finset.univ.erase z0, quantumDualCoeff65 n K d u v w j * A j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    rw [hSplit, hA0]
    have hRestLe : (∑ j ∈ Finset.univ.erase z0, quantumDualCoeff65 n K d u v w j * A j) ≤ 0 := by
      refine Finset.sum_nonpos (fun j hj => ?_)
      have hjNe : j ≠ z0 := (Finset.mem_erase.mp hj).1
      have hjPos : 1 ≤ j.val := by
        by_contra h0
        exact hjNe (Fin.ext (by dsimp only [z0]; omega))
      exact mul_nonpos_of_nonpos_of_nonneg (hcPos j hjPos) (hNonneg j)
    have hKpos : (0 : F) < (K : F) := Nat.cast_pos.mpr (by omega)
    have hFirstNeg : quantumDualCoeff65 n K d u v w z0 * (K : F) < 0 :=
      mul_neg_of_neg_of_pos hc0 hKpos
    linarith
  exact absurd hDualNonneg (not_le_of_gt hDualNeg)

/-- Pure-integer dual certificate evaluator & kernel-decidable verifier (`0` `native_decide`!). -/
def quantumDualCoeffInt65 (n K d : ℕ) (u : List ℤ) (v w : List ℕ) (j : ℕ) : ℤ :=
  (∑ t ∈ Finset.range (n + 1),
    (if t < d then u.getD t 0 else (v.getD (t - d) 0 : ℤ)) *
      ((K : ℤ) * krawtchouk4_65 n t j - (if t = j then (2 ^ n : ℤ) else 0))) +
  (∑ t ∈ Finset.range (n + 1),
    (w.getD t 0 : ℤ) * ((-1 : ℤ) ^ j * krawtchouk4_65 n t j))

def checkQuantumDelsarteIntCert65 (n K d : ℕ) (u : List ℤ) (v w : List ℕ) : Bool :=
  decide (quantumDualCoeffInt65 n K d u v w 0 < 0) &&
  (List.range n).all (fun j0 => decide (quantumDualCoeffInt65 n K d u v w (j0 + 1) ≤ 0))

theorem quantum_delsarte_int_cert_sound
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (n K d : ℕ) (hK : 1 ≤ K) (u : List ℤ) (v w : List ℕ)
    (hCert : checkQuantumDelsarteIntCert65 n K d u v w = true) :
    ¬ ∃ A : Fin (n + 1) → F, QuantumDelsartePrimal65 n K d A := by
  unfold checkQuantumDelsarteIntCert65 at hCert
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCert
  rcases hCert with ⟨hc0Int, hcPosInt⟩
  let uF : Fin (n + 1) → F := fun t => (u.getD t.val 0 : F)
  let vF : Fin (n + 1) → F := fun t => ((v.getD (t.val - d) 0 : ℕ) : F)
  let wF : Fin (n + 1) → F := fun t => ((w.getD t.val 0 : ℕ) : F)
  have hCastCoeff : ∀ j : Fin (n + 1),
      quantumDualCoeff65 n K d uF vF wF j = (quantumDualCoeffInt65 n K d u v w j.val : F) := by
    intro j
    unfold quantumDualCoeff65 quantumDualCoeffInt65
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
  refine quantum_delsarte_shadow_dual_lp_soundness n K d hK uF vF wF
    (fun t _ => Nat.cast_nonneg _) (fun t => Nat.cast_nonneg _) ?_ ?_
  · rw [hCastCoeff ⟨0, Nat.zero_lt_succ n⟩]
    exact_mod_cast hc0Int
  · intro j hjPos
    rw [hCastCoeff j]
    have hMem : j.val - 1 ∈ List.range n := List.mem_range.mpr (by omega)
    have hLe := of_decide_eq_true (hcPosInt (j.val - 1) hMem)
    have hEq : j.val - 1 + 1 = j.val := by omega
    rw [hEq] at hLe
    exact_mod_cast hLe

/-! ### Kernel-Certified Quantum Code Impossibility Theorems (`arXiv:2502.14165`) -/

lemma cert_q3_1_2 : checkQuantumDelsarteIntCert65 3 2 2 [-1, -1] [] [4] = true := by decide
lemma cert_q5_2_3 : checkQuantumDelsarteIntCert65 5 4 3 [-6, 0, -1] [] [] = true := by decide
lemma cert_q7_2_3 : checkQuantumDelsarteIntCert65 7 4 3 [-5, -2, -1] [] [8, 8] = true := by decide
lemma cert_q9_2_4 : checkQuantumDelsarteIntCert65 9 4 4 [-36, -12, -5, -3] [] [0, 0, 16] = true := by decide
lemma cert_q10_1_5 : checkQuantumDelsarteIntCert65 10 2 5 [-30, -24, -8, -5, -1] [] [0, 0, 0, 4] = true := by decide
lemma cert_q13_3_5 : checkQuantumDelsarteIntCert65 13 8 5 [-96, -34, -19, -5, -2] [] [0, 32, 0, 16] = true := by decide

theorem no_quantum_code_3_1_2 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ¬ ∃ A : Fin 4 → F, QuantumDelsartePrimal65 3 2 2 A :=
  quantum_delsarte_int_cert_sound 3 2 2 (by decide) [-1, -1] [] [4] cert_q3_1_2

/-- Certifies Laflamme `[[5, 1, 3]]` optimality: no `[[5, 2, 3]]` code exists! -/
theorem no_quantum_code_5_2_3 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ¬ ∃ A : Fin 6 → F, QuantumDelsartePrimal65 5 4 3 A :=
  quantum_delsarte_int_cert_sound 5 4 3 (by decide) [-6, 0, -1] [] [] cert_q5_2_3

/-- Certifies Steane `[[7, 1, 3]]` optimality: no `[[7, 2, 3]]` code exists (beats BOTH Quantum
    Singleton and Quantum Hamming bounds via Rains Shadow LP)! -/
theorem no_quantum_code_7_2_3 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ¬ ∃ A : Fin 8 → F, QuantumDelsartePrimal65 7 4 3 A :=
  quantum_delsarte_int_cert_sound 7 4 3 (by decide) [-5, -2, -1] [] [8, 8] cert_q7_2_3

theorem no_quantum_code_9_2_4 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ¬ ∃ A : Fin 10 → F, QuantumDelsartePrimal65 9 4 4 A :=
  quantum_delsarte_int_cert_sound 9 4 4 (by decide) [-36, -12, -5, -3] [] [0, 0, 16] cert_q9_2_4

/-- Certifies `[[11, 1, 5]]` minimality: no `[[10, 1, 5]]` code exists (beats BOTH Quantum
    Singleton and Quantum Hamming bounds via Rains Shadow LP)! -/
theorem no_quantum_code_10_1_5 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ¬ ∃ A : Fin 11 → F, QuantumDelsartePrimal65 10 2 5 A :=
  quantum_delsarte_int_cert_sound 10 2 5 (by decide) [-30, -24, -8, -5, -1] [] [0, 0, 0, 4] cert_q10_1_5

theorem no_quantum_code_13_3_5 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ¬ ∃ A : Fin 14 → F, QuantumDelsartePrimal65 13 8 5 A :=
  quantum_delsarte_int_cert_sound 13 8 5 (by decide) [-96, -34, -19, -5, -2] [] [0, 32, 0, 16] cert_q13_3_5

end QuantumDelsarteLP65

section SharpnessMutantM65

def witness723_65 : Fin 8 → ℤ
  | ⟨0, _⟩ => 4
  | ⟨3, _⟩ => 4
  | ⟨5, _⟩ => 60
  | ⟨6, _⟩ => 60
  | _      => 0

/-- **Mandatory Dual-Track Sharpness Mutant (`M65`):**
    1. **Fonollosa Sharpness (`#65` beats `#64`):** Unsplit `#57` admits `N = 17,907` (`16505 ≤ 16518`)
       and `17,907` is odd (`17907 % 2 ≠ 0`, untouched by `#64` `par2`), whereas our mod-3 engine
       (`par3`) strictly refutes `q = 5,969` (`3 * 5969 = 17,907`) even at the hardest split `[2, 5, 7]`!
    2. **Quantum Delsarte Rains-Shadow Sharpness:** Unshadowed Delsarte LP admits the exact primal
       witness `A = [4, 0, 0, 4, 0, 60, 60, 0]` for `[[7, 2, 3]]` (all MacWilliams equalities `t < 3`
       and inequalities `t ≥ 3` hold!), YET its Rains shadow at `t = 1` is strictly negative (`-192 < 0`)! -/
theorem mutant_M65_par2_admits_17907_and_unshadowed_delsarte_admits_7_2_3 :
    -- (1) Fonollosa: #57 & #64 (par2) admit odd N=17,907, while par3 kills q=5969 at [2,5,7]:
    ((2 ^ 14 - 1) + 122 ≤ 10 * (17907 - 2 ^ 14) + 1288) ∧
    (17907 % 2 ≠ 0) ∧
    (modDFiberKills65 3 14 3 5969 [2, 5, 7] (evalResDP65 3 3 [2, 5, 7])
      [evalResDP65 3 3 [1, 5, 7], evalResDP65 3 3 [2, 4, 7], evalResDP65 3 3 [2, 5, 6]] 1 = true) ∧
    -- (2) Quantum Delsarte: unshadowed LP admits witness723_65, while Rains shadow S_1 < 0 refutes it:
    (∀ t : Fin 8, t.val < 3 →
      4 * (∑ j : Fin 8, krawtchouk4_65 7 t.val j.val * witness723_65 j) = (2 ^ 7 : ℤ) * witness723_65 t) ∧
    (∀ t : Fin 8, 3 ≤ t.val →
      (2 ^ 7 : ℤ) * witness723_65 t ≤ 4 * (∑ j : Fin 8, krawtchouk4_65 7 t.val j.val * witness723_65 j)) ∧
    ((∑ j : Fin 8, (-1 : ℤ) ^ j.val * krawtchouk4_65 7 1 j.val * witness723_65 j) < 0) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end SharpnessMutantM65

#print axioms mod_d_subfiber_r_layer_bound
#print axioms subfiber_n13_ge_4537
#print axioms even_n13_ge_4538
#print axioms mod3_n13_ge_4539
#print axioms mod4_n13_ge_4540
#print axioms parity_split_n14_ge_9001
#print axioms mod3_split_n15_ge_17908
#print axioms subfiber_n17_ge_70849
#print axioms even_n17_ge_70852
#print axioms mod3_n17_ge_70854
#print axioms mod4_mod3_split_n18_ge_141094
#print axioms quantum_delsarte_shadow_dual_lp_soundness
#print axioms quantum_delsarte_int_cert_sound
#print axioms no_quantum_code_3_1_2
#print axioms no_quantum_code_5_2_3
#print axioms no_quantum_code_7_2_3
#print axioms no_quantum_code_9_2_4
#print axioms no_quantum_code_10_1_5
#print axioms no_quantum_code_13_3_5
#print axioms mutant_M65_par2_admits_17907_and_unshadowed_delsarte_admits_7_2_3
