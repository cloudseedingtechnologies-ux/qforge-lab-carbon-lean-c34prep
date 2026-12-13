import Mathlib

/-!
# Carbon_SingletonConservation_Nmin11Ge1157_And_2OverN — Tier-1 Dual-Kernel Proof #56
Lean 4.36.0 + `nanoda_bin`: `0` `set_option`, `0` `native_decide`, `0` `sorry`, standard 3 axioms ONLY.
1. `L6_exists_involution_free_shift_ge3`: Proves EVERY `ValidFonSet N n A` (`n ≥ 3`, even OR odd `N`!)
   contains AT MOST ONE order-2 antipodal pair `{x, x + y0}`, so `∃ a0 ∈ A` with `∀ b ∈ (A - a0) \ {0}, 2 * b ≠ 0`!
2. `L5_universal_fiber_cap`: Unified 4-step `(P1..P4)` + single-antipodal-pair (`{b1,b4} ≠ {b2,b3}`)
   proof that ANY fiber `Fy` (`y ∈ ZMod N`, in `U` OR `S_sums`!) with `min |P| ≥ r` (`r + 4 ≤ m`) satisfies
   `Fy.card ≤ m - r - 1`!
3. `singleton_conservation_r_layer_bound` (Cobalt+Carbon generalization for ALL `R ≥ 2, R + 4 ≤ m`):
   Exact LHS–RHS weight-1 pair conservation (`c1S + (R-1)*c1U ≤ (R-1)*m*(m-1)`) shaves `m + 2` units off `#54`:
   - `singleton_conservation_n11_ge_1157`: `N_min(11) >= 1,157` (`+30` beyond Sitjar `1,127`, kills `1,155` & `1,156`!)
   - `singleton_conservation_n12_ge_2289`: `N_min(12) >= 2,289` (`+54` beyond Sitjar `2,235`, ALL even & odd `N`!)
   - `singleton_conservation_n13_ge_4536`: `N_min(13) >= 4,536` (`+98` beyond Sitjar `4,438`, `+2` beyond `#54`!)
   - `singleton_conservation_n15_ge_17875`: `N_min(15) >= 17,875` (`+320` beyond Sitjar `17,555`, `+2` beyond `#54`!)
4. `asymptotic_two_over_n_excess`: Unconditional `(2 - ε)/n * 2^{n-1}` excess for ALL `n ≥ N0(ε)` via
   exact 6th central binomial moment Pascal induction (`M6(k) ≤ 15 * k^3 * 2^k`) — doubles Sitjar's `1/n`!
5. Mandatory Non-Vacuity & Sharpness Mutants:
   - `mutant_M56_lhs_plus_two_refuted_by_n4_N12`: non-vacuity + `n = 4` (`m = 3`) equality-boundary check
     (`{0, 1, 3, 7} ⊆ ZMod 12`, where `m - 3 = 0` cancels `N - 8`, verifying `12 = 12` holds while `13 ≰ 12`;
     explicitly NOT a sharpness claim for `n ≥ 7` or `N_min(11) ≥ 1,157`).
   - `mutant_M56b_involution_free_shift_fails_at_n2_N2`: genuine, non-degenerate threshold sharpness mutant
     proving `3 ≤ n` in `L6_exists_involution_free_shift_ge3` is strictly sharp (fails at `n = 2, N = 2`,
     witnessed by `ValidFonSet 2 2 {0, 1}` where EVERY shift has `b = 1` satisfying `2 * b = 0`!). -/

def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

def translateZeroEmb {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

section UniversalFiberEngine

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
  have hBack : M.map (translateZeroEmb a0) = M' := by
    simp only [M, Multiset.map_map, Function.comp_def, translateZeroEmb,
      Function.Embedding.coeFn_mk, add_sub_cancel_right, Multiset.map_id']
  have hSupp : ∀ x ∈ M, x ∈ A := by
    intro x hx; rcases Multiset.mem_map.mp hx with ⟨z, hzM', rfl⟩
    rcases Finset.mem_map.mp (hSupp' z hzM') with ⟨a, haA, haEq⟩
    have hEq : a = z + a0 := by
      simp only [translateZeroEmb, Function.Embedding.coeFn_mk] at haEq; linear_combination haEq
    exact hEq ▸ haA
  have hCard : M.card = n := by simpa [M] using hCard'
  have hSum : M.sum = ∑ x ∈ A, x := by
    have hM' : M'.sum = M.sum - (M.card : ZMod N) * a0 := by
      rw [← hBack]; exact L1_multiset_sub_sum a0 M
    have hA' : (∑ z ∈ A.map (translateZeroEmb a0), z) = (∑ x ∈ A, x) - (A.card : ZMod N) * a0 := by
      rw [Finset.sum_map]
      change (A.val.map (fun y => y - a0)).sum = _
      rw [L1_multiset_sub_sum, L1_finset_val_sum, Finset.card_def]
    rw [hM', hA', hCard, hValid.1] at hSum'; linear_combination hSum'
  rw [← hBack, hValid.2 M hSupp hCard hSum]; rfl

lemma L2_powerset_inj {N n : ℕ} {A : Finset (ZMod N)}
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
      rw [← L1_finset_val_sum A, hValA, Multiset.sum_add]
      simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add]
      rw [L1_finset_val_sum U, L1_finset_val_sum V, hEqUV]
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

lemma L3_unique_nonzero_order2 {N : ℕ} [NeZero N] {y1 y2 : ZMod N}
    (h1 : y1 ≠ 0) (h2 : y2 ≠ 0) (hd1 : (2 : ZMod N) * y1 = 0) (hd2 : (2 : ZMod N) * y2 = 0) :
    y1 = y2 := by
  have hVal : ∀ y : ZMod N, y ≠ 0 → (2 : ZMod N) * y = 0 → 2 * y.val = N := by
    intro y hyNe h2y
    have hyPos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hyNe ((ZMod.val_eq_zero y).mp h))
    have hyLt : y.val < N := ZMod.val_lt y
    have hAdd0 : (y + y).val = 0 := by
      rw [show y + y = 0 by linear_combination h2y, ZMod.val_zero]
    rw [ZMod.val_add] at hAdd0
    rcases Nat.dvd_of_mod_eq_zero hAdd0 with ⟨k, hk⟩
    have hk1 : k = 1 := by nlinarith
    subst hk1; omega
  exact ZMod.val_injective N (by have := hVal y1 h1 hd1; have := hVal y2 h2 hd2; omega)

lemma L4_no_2b_eq_subset_sum {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A)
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
    have hEqS := L2_powerset_inj hValid h0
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
      Multiset.sum_cons, L1_finset_val_sum]
    linear_combination hSD
  have hMA : M = A.val := hValid.2 M hSuppM hCardM hSumM
  have hCntA : Multiset.count b A.val = 1 :=
    Multiset.count_eq_one_of_mem A.nodup ((Finset.erase_subset 0 A) hb)
  have hCntM : 2 ≤ Multiset.count b M := by
    simp only [M, Multiset.count_add, Multiset.count_cons_self]; omega
  rw [hMA, hCntA] at hCntM; omega

/-- Master 2-Step Jump Lemma (`L4_hit_step_universal`):
    Whenever `S(P) + 2*b = S(P') + 2*b'` (`b, b' ∈ B`, `P ⊆ B.erase b`, `P' ⊆ B.erase b'`)
    and `b' ∈ P`, we MUST have `P'.card + 2 ≤ P.card`! -/
lemma L4_hit_step_universal {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A)
    {b b' : ZMod N} (hb : b ∈ A.erase 0) (hb' : b' ∈ A.erase 0)
    {P P' : Finset (ZMod N)} (hP : P ⊆ (A.erase 0).erase b) (hP' : P' ⊆ (A.erase 0).erase b')
    (hEq : (∑ x ∈ P, x) + (2 : ZMod N) * b = (∑ x ∈ P', x) + (2 : ZMod N) * b')
    (hb'InP : b' ∈ P) :
    P'.card + 2 ≤ P.card := by
  have hb'NotP' : b' ∉ P' := fun h => (Finset.mem_erase.mp (hP' h)).1 rfl
  have sP : (∑ x ∈ P, x) = b' + ∑ x ∈ P.erase b', x := by
    conv_lhs => rw [← Finset.insert_erase hb'InP, Finset.sum_insert (Finset.notMem_erase b' P)]
  have sW : (∑ x ∈ insert b' P', x) = b' + ∑ x ∈ P', x := Finset.sum_insert hb'NotP'
  have hSubEq : (∑ x ∈ P.erase b', x) + (2 : ZMod N) * b = ∑ x ∈ insert b' P', x := by
    linear_combination hEq - sP - sW
  obtain ⟨_, hLe⟩ := L4_no_2b_eq_subset_sum hValid h0 hb
    ((Finset.erase_subset b' P).trans hP)
    (Finset.insert_subset_iff.mpr ⟨hb', hP'.trans (Finset.erase_subset b' _)⟩) hSubEq
  have c1 : (insert b' P').card = P'.card + 1 := Finset.card_insert_of_notMem hb'NotP'
  have c2 : (P.erase b').card + 1 = P.card := Finset.card_erase_add_one hb'InP
  omega

/-- Unified `r`-Layer Universal Fiber Cap (`L5_universal_fiber_cap`):
    For ANY `y : ZMod N` (in `U` OR `S_sums`!) and ANY `r : ℕ` with `r + 4 ≤ B.card`,
    if every `(P, b) ∈ Fy` satisfies `r ≤ P.card`, then `Fy.card ≤ B.card - r - 1`! -/
lemma L5_universal_fiber_cap {N n : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A)
    (y : ZMod N) (r : ℕ) (hr4 : r + 4 ≤ (A.erase 0).card)
    (hMinR : ∀ pb ∈ (A.erase 0).biUnion (fun b => (((A.erase 0).erase b).powerset).image (fun P => (P, b))),
      (∑ x ∈ pb.1, x) + (2 : ZMod N) * pb.2 = y → r ≤ pb.1.card) :
    let B := A.erase 0
    let AllPairs := B.biUnion (fun b => ((B.erase b).powerset).image (fun P => (P, b)))
    (AllPairs.filter (fun pb => (∑ x ∈ pb.1, x) + (2 : ZMod N) * pb.2 = y)).card ≤ B.card - r - 1 := by
  intro B AllPairs
  set Fy := AllPairs.filter (fun pb => (∑ x ∈ pb.1, x) + (2 : ZMod N) * pb.2 = y)
  have hMemSpec : ∀ {P b}, (P, b) ∈ Fy →
      b ∈ B ∧ P ⊆ B.erase b ∧ (∑ x ∈ P, x) + (2 : ZMod N) * b = y ∧ r ≤ P.card := by
    intro P b hIn
    rcases Finset.mem_filter.mp hIn with ⟨hAll, hSum⟩
    rcases Finset.mem_biUnion.mp hAll with ⟨b0, hb0, hIm⟩
    rcases Finset.mem_image.mp hIm with ⟨Q, hQ, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact ⟨hb0, Finset.mem_powerset.mp hQ, hSum, hMinR (Q, b0) hAll hSum⟩
  have hSndInj : Set.InjOn Prod.snd (↑Fy : Set (Finset (ZMod N) × ZMod N)) := by
    intro ⟨P1, b1⟩ h1 ⟨P2, b2⟩ h2 hB; dsimp only at hB; subst hB
    obtain ⟨_, hS1, hE1, _⟩ := hMemSpec h1
    obtain ⟨_, hS2, hE2, _⟩ := hMemSpec h2
    have hPEq := L2_powerset_inj hValid h0
      (Finset.mem_powerset.mpr (hS1.trans (Finset.erase_subset _ B)))
      (Finset.mem_powerset.mpr (hS2.trans (Finset.erase_subset _ B)))
      (by linear_combination hE1 - hE2)
    exact Prod.ext hPEq rfl
  set Sy := Fy.image Prod.snd
  have hSySub : Sy ⊆ B := by
    intro b hb; rcases Finset.mem_image.mp hb with ⟨⟨P, b'⟩, hIn, rfl⟩
    exact (hMemSpec hIn).1
  have hSyCard : Sy.card = Fy.card := Finset.card_image_of_injOn hSndInj
  by_contra hGt
  change r + 4 ≤ B.card at hr4
  have hFyGe4 : 4 ≤ Fy.card := by omega
  have hBSyLeR : (B \ Sy).card ≤ r := by
    have hU : (B \ Sy).card + Sy.card = B.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff.symm, Finset.sdiff_union_of_subset hSySub]
    omega
  have hConfine : ∀ {F' : Finset (Finset (ZMod N) × ZMod N)} {P b},
      F' ⊆ Fy → (P, b) ∈ F' → (∀ q ∈ F', P.card ≤ q.1.card) →
      P ⊆ B \ (F'.image Prod.snd) := by
    intro F' P b hSub hIn hMin z hzP
    obtain ⟨hbB, hPSub, hPSum, _⟩ := hMemSpec (hSub hIn)
    refine Finset.mem_sdiff.mpr ⟨(Finset.erase_subset b B) (hPSub hzP), ?_⟩
    intro hzImg; rcases Finset.mem_image.mp hzImg with ⟨⟨P', z'⟩, hIn', hEqZ⟩
    dsimp only at hEqZ; subst hEqZ
    obtain ⟨hzB, hP'Sub, hP'Sum, _⟩ := hMemSpec (hSub hIn')
    have hJump := L4_hit_step_universal hValid h0 hbB hzB hPSub hP'Sub (hPSum.trans hP'Sum.symm) hzP
    have hLe : P.card ≤ P'.card := hMin (P', z') hIn'
    omega
  -- Step 1 (`(P1, b1)`): `P1 = B \ Sy`, `P1.card = r`:
  obtain ⟨⟨P1, b1⟩, h1In, h1Min⟩ :=
    Fy.exists_min_image (fun q => q.1.card) (Finset.card_pos.mp (by omega))
  have hP1Sub : P1 ⊆ B \ Sy := hConfine (Finset.Subset.refl Fy) h1In h1Min
  obtain ⟨hb1B, hP1Er, hSum1, hrP1⟩ := hMemSpec h1In
  have hP1Eq : P1 = B \ Sy :=
    Finset.eq_of_subset_of_card_le hP1Sub (hBSyLeR.trans hrP1)
  have hP1Card : P1.card = r := le_antisymm ((Finset.card_le_card hP1Sub).trans hBSyLeR) hrP1
  -- Step 2 (`(P2, b2)` in `Fy1 = Fy.erase (P1, b1)`): `P2 = P1` and `2 * b1 = 2 * b2`:
  set Fy1 := Fy.erase (P1, b1)
  have hFy1Card : 3 ≤ Fy1.card := by rw [Finset.card_erase_of_mem h1In]; omega
  obtain ⟨⟨P2, b2⟩, h2In1, h2Min⟩ :=
    Fy1.exists_min_image (fun q => q.1.card) (Finset.card_pos.mp (by omega))
  have h2In : (P2, b2) ∈ Fy := Finset.mem_of_mem_erase h2In1
  obtain ⟨hb2B, hP2Er, hSum2, hrP2⟩ := hMemSpec h2In
  have hb2Ne1 : b2 ≠ b1 := fun h => (Finset.mem_erase.mp h2In1).1 (hSndInj h2In h1In h)
  have hP2Sub1 : P2 ⊆ insert b1 P1 := by
    intro z hz
    have hzDiff := Finset.mem_sdiff.mp (hConfine (Finset.erase_subset _ Fy) h2In1 h2Min hz)
    by_cases hzb1 : z = b1
    · exact hzb1 ▸ Finset.mem_insert_self b1 P1
    · refine Finset.mem_insert_of_mem (hP1Eq ▸ Finset.mem_sdiff.mpr ⟨hzDiff.1, ?_⟩)
      intro hzSy; rcases Finset.mem_image.mp hzSy with ⟨⟨Q, z'⟩, hQIn, rfl⟩
      have hNePair : (Q, z') ≠ (P1, b1) := fun h => hzb1 (congrArg Prod.snd h)
      exact hzDiff.2 (Finset.mem_image.mpr ⟨(Q, z'), Finset.mem_erase.mpr ⟨hNePair, hQIn⟩, rfl⟩)
  have hb1NotP2 : b1 ∉ P2 := by
    intro hb1P2
    have hJump := L4_hit_step_universal hValid h0 hb2B hb1B hP2Er hP1Er (hSum2.trans hSum1.symm) hb1P2
    have hLe := (Finset.card_le_card hP2Sub1).trans (Finset.card_insert_le b1 P1)
    omega
  have hP2Eq : P2 = P1 := Finset.eq_of_subset_of_card_le
    (fun z hz => (Finset.mem_insert.mp (hP2Sub1 hz)).resolve_left (fun h => hb1NotP2 (h ▸ hz)))
    (hP1Card ▸ hrP2)
  have h2b12 : (2 : ZMod N) * (b2 - b1) = 0 := by rw [hP2Eq] at hSum2; linear_combination hSum2 - hSum1
  -- Step 3 (`(P3, b3)` in `Fy2 = Fy1.erase (P2, b2)`): `P3 = insert b2 (insert b1 P1)`, `P3.card = r + 2`:
  set Fy2 := Fy1.erase (P2, b2)
  have hFy2Card : 2 ≤ Fy2.card := by rw [Finset.card_erase_of_mem h2In1]; omega
  obtain ⟨⟨P3, b3⟩, h3In2, h3Min⟩ :=
    Fy2.exists_min_image (fun q => q.1.card) (Finset.card_pos.mp (by omega))
  have h3In1 : (P3, b3) ∈ Fy1 := Finset.mem_of_mem_erase h3In2
  have h3In : (P3, b3) ∈ Fy := Finset.mem_of_mem_erase h3In1
  obtain ⟨hb3B, hP3Er, hSum3, _⟩ := hMemSpec h3In
  have hb3Ne1 : b3 ≠ b1 := fun h => (Finset.mem_erase.mp h3In1).1 (hSndInj h3In h1In h)
  have hb3Ne2 : b3 ≠ b2 := fun h => (Finset.mem_erase.mp h3In2).1 (hSndInj h3In h2In h)
  have hP3Sub : P3 ⊆ insert b2 (insert b1 P1) := by
    intro z hz
    have hzDiff := Finset.mem_sdiff.mp
      (hConfine ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) h3In2 h3Min hz)
    by_cases hzb2 : z = b2
    · exact hzb2 ▸ Finset.mem_insert_self _ _
    · by_cases hzb1 : z = b1
      · exact hzb1 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hP1Eq ▸ Finset.mem_sdiff.mpr ⟨hzDiff.1, ?_⟩))
        intro hzSy; rcases Finset.mem_image.mp hzSy with ⟨⟨Q, z'⟩, hQIn, rfl⟩
        exact hzDiff.2 (Finset.mem_image.mpr ⟨(Q, z'),
          Finset.mem_erase.mpr ⟨fun h => hzb2 (congrArg Prod.snd h),
          Finset.mem_erase.mpr ⟨fun h => hzb1 (congrArg Prod.snd h), hQIn⟩⟩, rfl⟩)
  have hP3Hit12 : b1 ∈ P3 ∨ b2 ∈ P3 := by
    by_contra hNeither
    have hnb1 : b1 ∉ P3 := fun h => hNeither (Or.inl h)
    have hnb2 : b2 ∉ P3 := fun h => hNeither (Or.inr h)
    have hP3SubP1 : P3 ⊆ P1 := fun z hz => by
      rcases Finset.mem_insert.mp (hP3Sub hz) with rfl | h1
      · exact False.elim (hnb2 hz)
      · exact (Finset.mem_insert.mp h1).resolve_left (fun h => hnb1 (h ▸ hz))
    have hP3Eq1 : P3 = P1 := Finset.eq_of_subset_of_card_le hP3SubP1 (hP1Card ▸ (hMemSpec h3In).2.2.2)
    have h2b31 : (2 : ZMod N) * (b3 - b1) = 0 := by rw [hP3Eq1] at hSum3; linear_combination hSum3 - hSum1
    have hEqDiff := L3_unique_nonzero_order2 (sub_ne_zero.mpr hb3Ne1) (sub_ne_zero.mpr hb2Ne1) h2b31 h2b12
    exact hb3Ne2 (by linear_combination hEqDiff)
  have hP3GeR2 : r + 2 ≤ P3.card := by
    rcases hP3Hit12 with hb1P3 | hb2P3
    · have := L4_hit_step_universal hValid h0 hb3B hb1B hP3Er hP1Er (hSum3.trans hSum1.symm) hb1P3; omega
    · have := L4_hit_step_universal hValid h0 hb3B hb2B hP3Er hP2Er (hSum3.trans hSum2.symm) hb2P3
      rw [hP2Eq, hP1Card] at this; exact this
  have hIns12Card : (insert b2 (insert b1 P1)).card ≤ r + 2 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by omega)) 1)
  have hP3Eq : P3 = insert b2 (insert b1 P1) :=
    Finset.eq_of_subset_of_card_le hP3Sub (hIns12Card.trans hP3GeR2)
  have hP3Card : P3.card = r + 2 := le_antisymm ((Finset.card_le_card hP3Sub).trans hIns12Card) hP3GeR2
  -- Step 4 (`(P4, b4)` in `Fy3 = Fy2.erase (P3, b3)`): `P4 = P3 => 2 * b3 = 2 * b4 => {b1, b4} = {b2, b3}`!
  set Fy3 := Fy2.erase (P3, b3)
  have hFy3Card : 1 ≤ Fy3.card := by rw [Finset.card_erase_of_mem h3In2]; omega
  obtain ⟨⟨P4, b4⟩, h4In3, h4Min⟩ :=
    Fy3.exists_min_image (fun q => q.1.card) (Finset.card_pos.mp (by omega))
  have h4In2 : (P4, b4) ∈ Fy2 := Finset.mem_of_mem_erase h4In3
  have h4In1 : (P4, b4) ∈ Fy1 := Finset.mem_of_mem_erase h4In2
  have h4In : (P4, b4) ∈ Fy := Finset.mem_of_mem_erase h4In1
  obtain ⟨hb4B, hP4Er, hSum4, _⟩ := hMemSpec h4In
  have hb4Ne1 : b4 ≠ b1 := fun h => (Finset.mem_erase.mp h4In1).1 (hSndInj h4In h1In h)
  have hb4Ne2 : b4 ≠ b2 := fun h => (Finset.mem_erase.mp h4In2).1 (hSndInj h4In h2In h)
  have hb4Ne3 : b4 ≠ b3 := fun h => (Finset.mem_erase.mp h4In3).1 (hSndInj h4In h3In h)
  have hP4Sub3 : P4 ⊆ insert b3 P3 := by
    intro z hz
    have hzDiff := Finset.mem_sdiff.mp (hConfine
      ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
      h4In3 h4Min hz)
    by_cases hzb3 : z = b3
    · exact hzb3 ▸ Finset.mem_insert_self _ _
    · rw [hP3Eq]
      by_cases hzb2 : z = b2
      · exact hzb2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · by_cases hzb1 : z = b1
        · exact hzb1 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (hP1Eq ▸ Finset.mem_sdiff.mpr ⟨hzDiff.1, ?_⟩)))
          intro hzSy; rcases Finset.mem_image.mp hzSy with ⟨⟨Q, z'⟩, hQIn, rfl⟩
          exact hzDiff.2 (Finset.mem_image.mpr ⟨(Q, z'),
            Finset.mem_erase.mpr ⟨fun h => hzb3 (congrArg Prod.snd h),
            Finset.mem_erase.mpr ⟨fun h => hzb2 (congrArg Prod.snd h),
            Finset.mem_erase.mpr ⟨fun h => hzb1 (congrArg Prod.snd h), hQIn⟩⟩⟩, rfl⟩)
  have hb3NotP4 : b3 ∉ P4 := by
    intro hb3P4
    have hJump := L4_hit_step_universal hValid h0 hb4B hb3B hP4Er hP3Er (hSum4.trans hSum3.symm) hb3P4
    have hLe := (Finset.card_le_card hP4Sub3).trans (Finset.card_insert_le b3 P3)
    omega
  have hP4SubP3 : P4 ⊆ P3 := fun z hz =>
    (Finset.mem_insert.mp (hP4Sub3 hz)).resolve_left (fun h => hb3NotP4 (h ▸ hz))
  have hP4Hit12 : b1 ∈ P4 ∨ b2 ∈ P4 := by
    by_contra hNeither
    have hnb1 : b1 ∉ P4 := fun h => hNeither (Or.inl h)
    have hnb2 : b2 ∉ P4 := fun h => hNeither (Or.inr h)
    have hP4SubP1 : P4 ⊆ P1 := fun z hz => by
      have hz3 := hP4SubP3 hz; rw [hP3Eq] at hz3
      rcases Finset.mem_insert.mp hz3 with rfl | h1
      · exact False.elim (hnb2 hz)
      · exact (Finset.mem_insert.mp h1).resolve_left (fun h => hnb1 (h ▸ hz))
    have hP4Eq1 : P4 = P1 := Finset.eq_of_subset_of_card_le hP4SubP1 (hP1Card ▸ (hMemSpec h4In).2.2.2)
    have h2b41 : (2 : ZMod N) * (b4 - b1) = 0 := by rw [hP4Eq1] at hSum4; linear_combination hSum4 - hSum1
    have hEqDiff := L3_unique_nonzero_order2 (sub_ne_zero.mpr hb4Ne1) (sub_ne_zero.mpr hb2Ne1) h2b41 h2b12
    exact hb4Ne2 (by linear_combination hEqDiff)
  have hP4GeR2 : r + 2 ≤ P4.card := by
    rcases hP4Hit12 with hb1P4 | hb2P4
    · have := L4_hit_step_universal hValid h0 hb4B hb1B hP4Er hP1Er (hSum4.trans hSum1.symm) hb1P4; omega
    · have := L4_hit_step_universal hValid h0 hb4B hb2B hP4Er hP2Er (hSum4.trans hSum2.symm) hb2P4
      rw [hP2Eq, hP1Card] at this; exact this
  have hP4Eq3 : P4 = P3 := Finset.eq_of_subset_of_card_le hP4SubP3 (hP3Card ▸ hP4GeR2)
  have h2b43 : (2 : ZMod N) * (b4 - b3) = 0 := by rw [hP4Eq3] at hSum4; linear_combination hSum4 - hSum3
  have hAntipEq := L3_unique_nonzero_order2 (sub_ne_zero.mpr hb4Ne3) (sub_ne_zero.mpr hb2Ne1) h2b43 h2b12
  have hPairSumEq : (∑ x ∈ ({b1, b4} : Finset (ZMod N)), x) = ∑ x ∈ ({b2, b3} : Finset (ZMod N)), x := by
    rw [Finset.sum_pair hb4Ne1.symm, Finset.sum_pair hb3Ne2.symm]
    linear_combination hAntipEq
  have hPairEq := L2_powerset_inj hValid h0
    (Finset.mem_powerset.mpr (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption))
    (Finset.mem_powerset.mpr (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption))
    hPairSumEq
  have hb1In23 : b1 ∈ ({b2, b3} : Finset (ZMod N)) := hPairEq ▸ (by simp)
  simp [hb2Ne1.symm, hb3Ne1.symm] at hb1In23

end UniversalFiberEngine

section AllNGe3ShiftAndConservation

/-- Upgraded Universal Involution-Free Shift (`n ≥ 3`, ANY `N` — Even OR Odd!):
    `A` can contain AT MOST ONE order-2 pair `{x, x + y0}` (`2 * y0 = 0`), because two disjoint pairs
    `{x1, x1 + y0}` and `{x2, x2 + y0}` collide via `{x1, x1, x2, x2}` (`(x1+y0)+(x2+y0) = x1+x2`)!
    Hence for ALL `n ≥ 3`, `∃ a0 ∈ A` with `∀ b ∈ (A.map (· - a0)).erase 0, 2 * b ≠ 0`! -/
lemma L6_exists_involution_free_shift_ge3 {N n : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (hn3 : 3 ≤ n) :
    ∃ a0 ∈ A, ∀ b ∈ (A.map (translateZeroEmb a0)).erase 0, (2 : ZMod N) * b ≠ 0 := by
  by_contra hAll
  have hEx : ∀ a0 ∈ A, ∃ b ∈ (A.map (translateZeroEmb a0)).erase 0, (2 : ZMod N) * b = 0 := by
    intro a0 ha0
    by_contra hNo
    exact hAll ⟨a0, ha0, fun b hb h2 => hNo ⟨b, hb, h2⟩⟩
  obtain ⟨x1, hx1A⟩ : A.Nonempty := Finset.card_pos.mp (by rw [hValid.1]; omega)
  obtain ⟨y0, hy0B, hy02⟩ := hEx x1 hx1A
  have hy0Ne : y0 ≠ 0 := (Finset.mem_erase.mp hy0B).1
  have hClosed : ∀ x ∈ A, x + y0 ∈ A := by
    intro x hxA; obtain ⟨yx, hyxB, hyx2⟩ := hEx x hxA
    have hEqY := L3_unique_nonzero_order2 (Finset.mem_erase.mp hyxB).1 hy0Ne hyx2 hy02
    subst hEqY
    rcases Finset.mem_map.mp (Finset.mem_of_mem_erase hyxB) with ⟨a, haA, haEq⟩
    have ha : a = x + yx := by
      simp only [translateZeroEmb, Function.Embedding.coeFn_mk] at haEq; linear_combination haEq
    exact ha ▸ haA
  set Pair1 : Finset (ZMod N) := {x1, x1 + y0}
  have hP1Card : Pair1.card ≤ 2 := Finset.card_le_two
  obtain ⟨x2, hx2Diff⟩ : (A \ Pair1).Nonempty := by
    apply Finset.card_pos.mp
    have hLe := Finset.card_sdiff_add_card_inter A Pair1
    have hInt : (A ∩ Pair1).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans hP1Card
    rw [hValid.1] at hLe; omega
  rcases Finset.mem_sdiff.mp hx2Diff with ⟨hx2A, hx2Not1⟩
  have hx2Ne1 : x2 ≠ x1 := fun h => hx2Not1 (by simp [Pair1, h])
  have hx2Ne1Y : x2 ≠ x1 + y0 := fun h => hx2Not1 (by simp [Pair1, h])
  have hx1YNe2Y : x1 + y0 ≠ x2 + y0 := fun h => hx2Ne1 (add_right_cancel h).symm
  set W_del : Finset (ZMod N) := {x1 + y0, x2 + y0}
  have hWSubA : W_del ⊆ A := by
    intro z hz; simp [W_del] at hz
    rcases hz with rfl | rfl
    · exact hClosed x1 hx1A
    · exact hClosed x2 hx2A
  have hWCard2 : W_del.card = 2 := Finset.card_pair hx1YNe2Y
  let M : Multiset (ZMod N) := x1 ::ₘ x2 ::ₘ (A \ W_del).val
  have hSuppM : ∀ z ∈ M, z ∈ A := by
    intro z hz; simp only [M, Multiset.mem_cons, Finset.mem_val] at hz
    rcases hz with rfl | rfl | hzR
    · exact hx1A
    · exact hx2A
    · exact (Finset.mem_sdiff.mp hzR).1
  have hCardM : M.card = n := by
    have hSplit : (A \ W_del).card + W_del.card = n := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff.symm,
          Finset.sdiff_union_of_subset hWSubA, hValid.1]
    simp only [M, Multiset.card_cons, ← Finset.card_def]; omega
  have hSumM : M.sum = ∑ z ∈ A, z := by
    have hSp : (∑ z ∈ A, z) = (∑ z ∈ W_del, z) + ∑ z ∈ A \ W_del, z := by
      conv_lhs => rw [← Finset.sdiff_union_of_subset hWSubA]
      rw [Finset.sum_union Finset.disjoint_sdiff.symm, add_comm]
    rw [hSp, Finset.sum_pair hx1YNe2Y]
    simp only [M, Multiset.sum_cons, L1_finset_val_sum]
    calc x1 + (x2 + ∑ z ∈ A \ W_del, z)
        = (x1 + x2 + (2 : ZMod N) * y0) + ∑ z ∈ A \ W_del, z := by rw [hy02]; ring
      _ = ((x1 + y0) + (x2 + y0)) + ∑ z ∈ A \ W_del, z := by ring
  have hMA : M = A.val := hValid.2 M hSuppM hCardM hSumM
  have hx1NotW : x1 ∉ W_del := by
    simp only [W_del, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => hy0Ne (add_left_cancel ((add_zero x1).trans h)).symm, ?_⟩
    intro h
    have : x1 + y0 = x2 + (2 : ZMod N) * y0 := by linear_combination h
    rw [hy02, add_zero] at this; exact hx2Ne1Y this.symm
  have hx1InRest : x1 ∈ A \ W_del := Finset.mem_sdiff.mpr ⟨hx1A, hx1NotW⟩
  have hCnt1 : Multiset.count x1 A.val = 1 := Multiset.count_eq_one_of_mem A.nodup hx1A
  have hCnt2 : 2 ≤ Multiset.count x1 M := by
    have hPos : 1 ≤ Multiset.count x1 (A \ W_del).val :=
      Multiset.count_pos.mpr (Finset.mem_def.mp hx1InRest)
    simp only [M, Multiset.count_cons_self, Multiset.count_cons]; omega
  rw [hMA, hCnt1] at hCnt2; omega

/-- Sitjar Collision Cap on `S_sums` when `∀ b ∈ B, 2 * b ≠ 0`: -/
lemma L6_sitjar_s_cap {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A)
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
    have hEq := L2_powerset_inj hValid h0
      (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hQ1).trans (Finset.erase_subset _ B)))
      (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hQ2).trans (Finset.erase_subset _ B)))
      (by linear_combination (Finset.mem_filter.mp h1).2 - (Finset.mem_filter.mp h2).2)
    exact Prod.ext hEq rfl
  have hSndSub : FW.image Prod.snd ⊆ B \ W := by
    intro b hb; rcases Finset.mem_image.mp hb with ⟨⟨P, b'⟩, hIn, rfl⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hIn).1 with ⟨b0, hb0, im⟩
    rcases Finset.mem_image.mp im with ⟨Q, hQ, pe⟩; rcases Prod.mk.inj pe with ⟨rfl, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨hb0,
      (L4_no_2b_eq_subset_sum hValid h0 hb0 (Finset.mem_powerset.mp hQ) hWB (Finset.mem_filter.mp hIn).2).1⟩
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
      obtain ⟨_, hWLe⟩ := L4_no_2b_eq_subset_sum hValid h0 hb1B hQ1Er hWB hSum1
      have hQ1SubW : Q1 ⊆ W := by
        intro z hz; by_contra hzNW
        have hzImg : z ∈ FW.image Prod.snd :=
          hEqAll.symm ▸ Finset.mem_sdiff.mpr ⟨(Finset.erase_subset _ B) (hQ1Er hz), hzNW⟩
        rcases Finset.mem_image.mp hzImg with ⟨⟨P2, z'⟩, h2In, ez⟩; dsimp only at ez; subst ez
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp h2In).1 with ⟨_, hzB, im2⟩
        rcases Finset.mem_image.mp im2 with ⟨Q2, hQ2, e2⟩; rcases Prod.mk.inj e2 with ⟨rfl, rfl⟩
        have hJ := L4_hit_step_universal hValid h0 hb1B hzB hQ1Er (Finset.mem_powerset.mp hQ2)
          (hSum1.trans (Finset.mem_filter.mp h2In).2.symm) hz
        have hLe : Q1.card ≤ Q2.card := h1Min (Q2, _) h2In
        omega
      rw [Finset.eq_of_subset_of_card_le hQ1SubW hWLe] at hSum1
      exact hNoOrder2 _ hb1B (by linear_combination hSum1)
    have hLt := Finset.card_lt_card hStrict
    rw [Finset.card_image_of_injOn hSndInj] at hLt; omega

/-- Pointwise `R`-Layer Fiber Excess Inequality (`R + 4 ≤ B.card`):
    For EVERY `u : ZMod N`, `|F_u| ≤ (m - R - 1) + ∑ j ∈ range R, (R - j) * |{pb ∈ F_u : |pb.1| = j}|`! -/
lemma L6_pointwise_r_layer_bound {N n : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A)
    (R : ℕ) (hR4 : R + 4 ≤ (A.erase 0).card) (u : ZMod N) :
    let B := A.erase 0
    let AllPairs := B.biUnion (fun b => ((B.erase b).powerset).image (fun P => (P, b)))
    let Fu := AllPairs.filter (fun pb => (∑ x ∈ pb.1, x) + (2 : ZMod N) * pb.2 = u)
    Fu.card ≤ (B.card - R - 1) +
      ∑ j ∈ Finset.range R, (R - j) * (Fu.filter (fun pb => pb.1.card = j)).card := by
  intro B AllPairs Fu
  by_cases hAllGeR : ∀ pb ∈ AllPairs, (∑ x ∈ pb.1, x) + (2 : ZMod N) * pb.2 = u → R ≤ pb.1.card
  · exact (L5_universal_fiber_cap hValid h0 u R hR4 hAllGeR).trans (Nat.le_add_right _ _)
  · have hExLt : ∃ pb0 ∈ AllPairs, (∑ x ∈ pb0.1, x) + (2 : ZMod N) * pb0.2 = u ∧ pb0.1.card < R := by
      by_contra hNo
      exact hAllGeR fun pb hA hS => by
        by_contra hLt; exact hNo ⟨pb, hA, hS, by omega⟩
    rcases hExLt with ⟨pb0, hpb0A, hpb0S, hpb0Lt⟩
    have hFuNE : Fu.Nonempty := ⟨pb0, Finset.mem_filter.mpr ⟨hpb0A, hpb0S⟩⟩
    obtain ⟨pbMin, hMinIn, hMinLe⟩ := Fu.exists_min_image (fun q => q.1.card) hFuNE
    set j0 := pbMin.1.card
    have hj0LtR : j0 < R := lt_of_le_of_lt (hMinLe pb0 (Finset.mem_filter.mpr ⟨hpb0A, hpb0S⟩)) hpb0Lt
    have hCapJ0 : Fu.card ≤ B.card - j0 - 1 := L5_universal_fiber_cap hValid h0 u j0 (by omega)
      (fun q hqA hqS => hMinLe q (Finset.mem_filter.mpr ⟨hqA, hqS⟩))
    have hOneInJ0 : 1 ≤ (Fu.filter (fun pb => pb.1.card = j0)).card :=
      Finset.card_pos.mpr ⟨pbMin, Finset.mem_filter.mpr ⟨hMinIn, rfl⟩⟩
    have hTermLeSum : (R - j0) * 1 ≤
        ∑ j ∈ Finset.range R, (R - j) * (Fu.filter (fun pb => pb.1.card = j)).card :=
      (Nat.mul_le_mul_left (R - j0) hOneInJ0).trans
        (Finset.single_le_sum (f := fun j => (R - j) * (Fu.filter (fun pb => pb.1.card = j)).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj0LtR))
    omega

lemma L7_powerset_sdiff_sub_one_sum {α : Type*} [DecidableEq α] (B : Finset α) (hm : 1 ≤ B.card) :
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
    have h2 : 2 * (∑ V ∈ B.powerset, V.card) =
        (∑ V ∈ B.powerset, V.card) + ∑ V ∈ B.powerset, (B \ V).card := by rw [← hCompl]; omega
    rw [h2, ← Finset.sum_add_distrib]
    have hC : ∀ V ∈ B.powerset, V.card + (B \ V).card = B.card := fun V hV => by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hV)]
    rw [Finset.sum_congr rfl hC, Finset.sum_const, Finset.card_powerset, smul_eq_mul, mul_comm]
  have hP : 2 ^ B.card = 2 * 2 ^ (B.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
  rw [hP, ← mul_assoc, mul_comm B.card 2, mul_assoc] at hDbl
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hDbl

/-- **Unified Parametric `R`-Layer Singleton Conservation Theorem (`2 ≤ R`, `R + 5 ≤ n`, ALL Even & Odd `N`!):**
    Combines Carbon's `L6_exists_involution_free_shift_ge3` + `L5_universal_fiber_cap` + `c1` LHS–RHS
    conservation with Cobalt's `#54` parametric `R`-layer hierarchy, shaving `m + 2` units for EVERY `R ≥ 2`!
    `2 ^ m + m + 1 ≤ (m - R - 1) * (N - 2 ^ m) + ∑ j ∈ Finset.range R, (R - j) * m * (m - 1).choose j`. -/
theorem singleton_conservation_r_layer_bound
    (N n R : ℕ) [NeZero N] (hR2 : 2 ≤ R) (hR5 : R + 5 ≤ n)
    (A : Finset (ZMod N)) (hValid : ValidFonSet N n A) :
    let m := n - 1
    2 ^ m ≤ N ∧
    2 ^ m + m + 1 ≤ (m - R - 1) * (N - 2 ^ m) +
      ∑ j ∈ Finset.range R, (R - j) * m * (m - 1).choose j := by
  intro m
  have hm6 : 6 ≤ m := by dsimp only [m]; omega
  obtain ⟨a0, ha0A, hNoOrder2⟩ := L6_exists_involution_free_shift_ge3 hValid (by omega)
  obtain ⟨h0, hVal⟩ := L1_translate_zero hValid ha0A
  set A' := A.map (translateZeroEmb a0)
  set B := A'.erase 0
  have hBC : B.card = m := by rw [Finset.card_erase_of_mem h0, hVal.1]
  have hErC : (A'.erase 0).card = m := hBC
  set S_sums : Finset (ZMod N) := B.powerset.image (fun W => ∑ x ∈ W, x)
  have hSC : S_sums.card = 2 ^ m := by
    rw [Finset.card_image_of_injOn (L2_powerset_inj hVal h0), Finset.card_powerset, hBC]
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
               (∑ u ∈ U,      (T.filter (fun pb => ev pb = u)).card) := by
    intro T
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
  have hAllCard : AllPairs.card = m * 2 ^ (m - 1) := by
    rw [Finset.card_biUnion]
    · have hE : ∀ b ∈ B, (((B.erase b).powerset).image (fun P => (P, b))).card = 2 ^ (m - 1) := fun b hb => by
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
            Finset.card_powerset, Finset.card_erase_of_mem hb, hBC]
      rw [Finset.sum_congr rfl hE, Finset.sum_const, hBC, smul_eq_mul]
    · intro b1 _ b2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro _ a b
      rcases Finset.mem_image.mp a with ⟨_, _, ea⟩; rcases Finset.mem_image.mp b with ⟨_, _, eb⟩
      exact hne ((Prod.mk.inj ea).2.trans (Prod.mk.inj eb).2.symm)
  have hPjCard : ∀ j : ℕ, (AllPairs.filter (fun pb => pb.1.card = j)).card = m * (m - 1).choose j := by
    intro j
    set Pj := AllPairs.filter (fun pb => pb.1.card = j)
    have hEq : Pj = B.biUnion (fun b => ((B.erase b).powersetCard j).image (fun P => (P, b))) := by
      ext ⟨P, b⟩; simp only [Pj, AllPairs, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨b0, hb0, Q, hQ, e⟩, hC⟩; rcases Prod.mk.inj e with ⟨rfl, rfl⟩
        exact ⟨b0, hb0, Q, ⟨hQ, hC⟩, rfl⟩
      · rintro ⟨b0, hb0, Q, ⟨hQ, hC⟩, e⟩; rcases Prod.mk.inj e with ⟨rfl, rfl⟩
        exact ⟨⟨b0, hb0, Q, hQ, rfl⟩, hC⟩
    rw [hEq, Finset.card_biUnion]
    · have hE : ∀ b ∈ B, (((B.erase b).powersetCard j).image (fun P => (P, b))).card = (m - 1).choose j :=
        fun b hb => by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
              Finset.card_powersetCard, Finset.card_erase_of_mem hb, hBC]
      rw [Finset.sum_congr rfl hE, Finset.sum_const, hBC, smul_eq_mul]
    · intro b1 _ b2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro _ a b
      rcases Finset.mem_image.mp a with ⟨_, _, ea⟩; rcases Finset.mem_image.mp b with ⟨_, _, eb⟩
      exact hne ((Prod.mk.inj ea).2.trans (Prod.mk.inj eb).2.symm)
  set P1All := AllPairs.filter (fun pb => pb.1.card = 1)
  have hTightW : ∀ W ∈ B.powerset,
      let FW := AllPairs.filter (fun pb => ev pb = ∑ x ∈ W, x)
      let c1W := (P1All.filter (fun pb => ev pb = ∑ x ∈ W, x)).card
      FW.card + (if W = ∅ then 2 else if W.card = 1 then 1 else 0) ≤
        ((B \ W).card - 1) + c1W := by
    intro W hWPow FW c1W
    have hWB : W ⊆ B := Finset.mem_powerset.mp hWPow
    have hBase : FW.card ≤ (B \ W).card - 1 := L6_sitjar_s_cap hVal h0 hNoOrder2 W hWB
    have hc1Eq : c1W = (FW.filter (fun pb => pb.1.card = 1)).card := by
      dsimp only [c1W, P1All, FW]; congr 1; ext pb; simp only [Finset.mem_filter]; tauto
    by_cases hWE : W = ∅
    · subst hWE; simp only [↓reduceIte, Finset.sdiff_empty, hBC]
      have hGe1 : ∀ pb ∈ AllPairs, ev pb = 0 → 1 ≤ pb.1.card := by
        intro ⟨P, b⟩ hIn hS
        rcases Finset.mem_biUnion.mp hIn with ⟨b0, hb0, im⟩
        rcases Finset.mem_image.mp im with ⟨Q, _, pe⟩; rcases Prod.mk.inj pe with ⟨rfl, rfl⟩
        by_contra h0C
        have hQE : Q = ∅ := Finset.card_eq_zero.mp (by dsimp only at h0C; omega)
        rw [hQE] at hS; simp [ev] at hS; exact hNoOrder2 b0 hb0 hS
      have hCap1 : FW.card ≤ m - 2 := by
        have hC := L5_universal_fiber_cap hVal h0 0 1 (by omega) (fun pb hIn hS => hGe1 pb hIn hS)
        change FW.card ≤ B.card - 1 - 1 at hC; omega
      by_cases hc1Pos : 1 ≤ c1W
      · omega
      · have hc10 : (FW.filter (fun pb => pb.1.card = 1)).card = 0 := by omega
        have hGe2 : ∀ pb ∈ AllPairs, ev pb = 0 → 2 ≤ pb.1.card := by
          intro pb hIn hS
          have h1 := hGe1 pb hIn hS
          by_contra hLt2
          have hEq1 : pb.1.card = 1 := by omega
          have hInF1 : pb ∈ FW.filter (fun q => q.1.card = 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hIn, by simpa using hS⟩, hEq1⟩
          rw [Finset.card_eq_zero.mp hc10] at hInF1; exact Finset.notMem_empty pb hInF1
        have hCap2 : FW.card ≤ m - 3 := by
          have hC := L5_universal_fiber_cap hVal h0 0 2 (by omega) (fun pb hIn hS => hGe2 pb hIn hS)
          change FW.card ≤ B.card - 2 - 1 at hC; omega
        omega
    · simp only [hWE, ↓reduceIte]
      by_cases hWC1 : W.card = 1
      · simp only [hWC1, ↓reduceIte]
        have hBWCard : (B \ W).card = m - 1 := by
          have := Finset.card_sdiff_add_card_inter B W
          rw [Finset.inter_eq_right.mpr hWB, hWC1, hBC] at this; omega
        by_cases hc1Pos : 1 ≤ c1W
        · omega
        · have hc10 : (FW.filter (fun pb => pb.1.card = 1)).card = 0 := by omega
          have hGe2 : ∀ pb ∈ AllPairs, ev pb = ∑ x ∈ W, x → 2 ≤ pb.1.card := by
            intro ⟨P, b⟩ hIn hS
            rcases Finset.mem_biUnion.mp hIn with ⟨b0, hb0, im⟩
            rcases Finset.mem_image.mp im with ⟨Q, hQ, pe⟩; rcases Prod.mk.inj pe with ⟨rfl, rfl⟩
            have h1 : 1 ≤ Q.card := hWC1 ▸ (L4_no_2b_eq_subset_sum hVal h0 hb0 (Finset.mem_powerset.mp hQ) hWB hS).2
            by_contra hLt2
            have hQ1 : Q.card = 1 := by dsimp only at hLt2; omega
            have hInF1 : (Q, b0) ∈ FW.filter (fun q => q.1.card = 1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hIn, hS⟩, hQ1⟩
            rw [Finset.card_eq_zero.mp hc10] at hInF1; exact Finset.notMem_empty _ hInF1
          have hCap2 : FW.card ≤ m - 3 := by
            have hC := L5_universal_fiber_cap hVal h0 (∑ x ∈ W, x) 2 (by omega) (fun pb hIn hS => hGe2 pb hIn hS)
            change FW.card ≤ B.card - 2 - 1 at hC; omega
          omega
      · simp only [hWC1, ↓reduceIte, add_zero]; omega
  have hBonusSum : (∑ W ∈ B.powerset, (if W = ∅ then 2 else if W.card = 1 then 1 else 0)) = m + 2 := by
    have hSp0 : B.powerset = insert ∅ (B.powerset.erase ∅) :=
      (Finset.insert_erase (Finset.empty_mem_powerset B)).symm
    rw [hSp0, Finset.sum_insert (Finset.notMem_erase ∅ _)]
    simp only [↓reduceIte]
    have hErEq : (∑ W ∈ B.powerset.erase ∅, (if W = ∅ then 2 else if W.card = 1 then 1 else 0)) =
        ∑ W ∈ B.powerset.erase ∅, (if W.card = 1 then 1 else 0) :=
      Finset.sum_congr rfl (fun W hW => by simp [(Finset.mem_erase.mp hW).1])
    rw [hErEq, ← Finset.card_filter]
    have hF1 : (B.powerset.erase ∅).filter (fun W => W.card = 1) = B.image (fun x => {x}) := by
      ext W; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
        Finset.card_eq_one, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, hWB⟩, x, rfl⟩; exact ⟨x, hWB (Finset.mem_singleton_self x), rfl⟩
      · rintro ⟨x, hxB, rfl⟩; exact ⟨⟨Finset.singleton_ne_empty x, Finset.singleton_subset_iff.mpr hxB⟩, x, rfl⟩
    rw [hF1, Finset.card_image_of_injective _ Finset.singleton_injective, hBC]; omega
  set c1S := ∑ u ∈ S_sums, (P1All.filter (fun pb => ev pb = u)).card
  set c1U := ∑ u ∈ U,      (P1All.filter (fun pb => ev pb = u)).card
  have hc1Tot : c1S + c1U = m * (m - 1).choose 1 := by
    rw [← hPart P1All]; exact hPjCard 1
  have hLHS_S : (∑ u ∈ S_sums, (AllPairs.filter (fun pb => ev pb = u)).card) + (m + 2) ≤
      (∑ W ∈ B.powerset, ((B \ W).card - 1)) + c1S := by
    rw [Finset.sum_image (L2_powerset_inj hVal h0)]
    have hC1Img : c1S = ∑ W ∈ B.powerset, (P1All.filter (fun pb => ev pb = ∑ x ∈ W, x)).card :=
      Finset.sum_image (L2_powerset_inj hVal h0)
    rw [hC1Img, ← hBonusSum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hTightW
  -- Sum `L6_pointwise_r_layer_bound` over `u ∈ U`, isolating `j = 1` (`c1U`) cleanly!
  have hPt : (∑ u ∈ U, (AllPairs.filter (fun pb => ev pb = u)).card) ≤
      (m - R - 1) * (N - 2 ^ m) +
      ∑ j ∈ Finset.range R, ∑ u ∈ U, (R - j) * ((AllPairs.filter (fun pb => ev pb = u)).filter (fun pb => pb.1.card = j)).card := by
    have hRaw := Finset.sum_le_sum (fun u (_ : u ∈ U) =>
      L6_pointwise_r_layer_bound hVal h0 R (by omega) u)
    rw [Finset.sum_add_distrib, Finset.sum_const, hBC, hUC, smul_eq_mul, mul_comm (N - 2 ^ m),
        Finset.sum_comm] at hRaw
    exact hRaw
  have hSwapF : ∀ j u,
      ((AllPairs.filter (fun pb => ev pb = u)).filter (fun pb => pb.1.card = j)).card =
      ((AllPairs.filter (fun pb => pb.1.card = j)).filter (fun pb => ev pb = u)).card := fun j u => by
    congr 1; ext pb; simp only [Finset.mem_filter]; tauto
  have hSumPen :
      (∑ j ∈ Finset.range R, ∑ u ∈ U, (R - j) * ((AllPairs.filter (fun pb => ev pb = u)).filter (fun pb => pb.1.card = j)).card) + c1S ≤
      ∑ j ∈ Finset.range R, (R - j) * m * (m - 1).choose j := by
    have h1InR : (1 : ℕ) ∈ Finset.range R := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h1InR, ← Finset.add_sum_erase _ _ h1InR]
    have hTerm1 :
        (∑ u ∈ U, (R - 1) * ((AllPairs.filter (fun pb => ev pb = u)).filter (fun pb => pb.1.card = 1)).card) + c1S ≤
        (R - 1) * m * (m - 1).choose 1 := by
      simp_rw [hSwapF 1]
      rw [← Finset.mul_sum]
      change (R - 1) * c1U + c1S ≤ (R - 1) * m * (m - 1).choose 1
      have hR1 : 1 ≤ R - 1 := by omega
      have h1 : c1S ≤ (R - 1) * c1S := Nat.le_mul_of_pos_left c1S hR1
      calc (R - 1) * c1U + c1S
          ≤ (R - 1) * c1U + (R - 1) * c1S := Nat.add_le_add_left h1 _
        _ = (R - 1) * (c1S + c1U) := by ring
        _ = (R - 1) * (m * (m - 1).choose 1) := by rw [hc1Tot]
        _ = (R - 1) * m * (m - 1).choose 1 := by ring
    have hRest : ∀ j ∈ (Finset.range R).erase 1,
        (∑ u ∈ U, (R - j) * ((AllPairs.filter (fun pb => ev pb = u)).filter (fun pb => pb.1.card = j)).card) ≤
        (R - j) * m * (m - 1).choose j := by
      intro j _
      simp_rw [hSwapF j]
      rw [← Finset.mul_sum, mul_assoc]
      refine Nat.mul_le_mul_left (R - j) ?_
      have := hPart (AllPairs.filter (fun pb => pb.1.card = j))
      rw [hPjCard j] at this; omega
    have hRestSum := Finset.sum_le_sum hRest
    omega
  have hSplitAll := hPart AllPairs
  have hBin := L7_powerset_sdiff_sub_one_sum B (by omega)
  have hPowPos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  rw [hBC] at hBin; rw [hAllCard] at hSplitAll
  omega

/-- General `R`-Layer Bound for ALL `n ≥ R + 5` (Used for the `2/n` Asymptotic Theorem!): -/
lemma L8_general_r_layer_bound
    (N n R : ℕ) [NeZero N] (hR : R + 5 ≤ n) (A : Finset (ZMod N)) (hValid : ValidFonSet N n A) :
    let m := n - 1
    2 ^ m ≤ N ∧
    2 ^ m - 1 ≤ (m - R - 1) * (N - 2 ^ m) +
      ∑ j ∈ Finset.range R, (R - j) * m * (m - 1).choose j := by
  intro m
  obtain ⟨a0, ha0A, hNoOrder2⟩ := L6_exists_involution_free_shift_ge3 hValid (by omega)
  obtain ⟨h0, hVal⟩ := L1_translate_zero hValid ha0A
  set B := (A.map (translateZeroEmb a0)).erase 0
  have hBC : B.card = m := by rw [Finset.card_erase_of_mem h0, hVal.1]
  have hErC : ((A.map (translateZeroEmb a0)).erase 0).card = m := hBC
  set S_sums : Finset (ZMod N) := B.powerset.image (fun W => ∑ x ∈ W, x)
  have hSC : S_sums.card = 2 ^ m := by
    rw [Finset.card_image_of_injOn (L2_powerset_inj hVal h0), Finset.card_powerset, hBC]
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
               (∑ u ∈ U,      (T.filter (fun pb => ev pb = u)).card) := by
    intro T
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
  have hSumS : (∑ u ∈ S_sums, (AllPairs.filter (fun pb => ev pb = u)).card) ≤
      ∑ W ∈ B.powerset, ((B \ W).card - 1) := by
    rw [Finset.sum_image (L2_powerset_inj hVal h0)]
    exact Finset.sum_le_sum (fun W hW => L6_sitjar_s_cap hVal h0 hNoOrder2 W (Finset.mem_powerset.mp hW))
  have hBin := L7_powerset_sdiff_sub_one_sum B (by omega)
  rw [hBC] at hBin
  have hU_ge : 2 ^ m - 1 ≤ ∑ u ∈ U, (AllPairs.filter (fun pb => ev pb = u)).card := by
    have := hPart AllPairs; rw [hAllC] at this; omega
  have hPt : (∑ u ∈ U, (AllPairs.filter (fun pb => ev pb = u)).card) ≤
      (m - R - 1) * (N - 2 ^ m) +
      ∑ j ∈ Finset.range R, ∑ u ∈ U, (R - j) * ((AllPairs.filter (fun pb => ev pb = u)).filter (fun pb => pb.1.card = j)).card := by
    have hRaw := Finset.sum_le_sum (fun u (_ : u ∈ U) =>
      L6_pointwise_r_layer_bound hVal h0 R (by omega) u)
    rw [Finset.sum_add_distrib, Finset.sum_const, hBC, hUC, smul_eq_mul, mul_comm (N - 2 ^ m),
        Finset.sum_comm] at hRaw
    exact hRaw
  have hEachJ : ∀ j ∈ Finset.range R,
      (∑ u ∈ U, (R - j) * ((AllPairs.filter (fun pb => ev pb = u)).filter (fun pb => pb.1.card = j)).card) ≤
      (R - j) * m * (m - 1).choose j := by
    intro j _
    rw [← Finset.mul_sum, mul_assoc]
    refine Nat.mul_le_mul_left (R - j) ?_
    set Pj := AllPairs.filter (fun pb => pb.1.card = j)
    have hSwap : ∀ u, ((AllPairs.filter (fun pb => ev pb = u)).filter (fun pb => pb.1.card = j)).card =
        (Pj.filter (fun pb => ev pb = u)).card := fun u => by
      congr 1; ext pb; simp only [Pj, Finset.mem_filter]; tauto
    simp_rw [hSwap]
    have hSubTot : (∑ u ∈ U, (Pj.filter (fun pb => ev pb = u)).card) ≤ Pj.card := by
      have := hPart Pj; omega
    have hPjCard : Pj.card = m * (m - 1).choose j := by
      have hEq : Pj = B.biUnion (fun b => ((B.erase b).powersetCard j).image (fun P => (P, b))) := by
        ext ⟨P, b⟩; simp only [Pj, AllPairs, Finset.mem_filter, Finset.mem_biUnion,
          Finset.mem_image, Finset.mem_powerset, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨b0, hb0, Q, hQ, e⟩, hC⟩; rcases Prod.mk.inj e with ⟨rfl, rfl⟩
          exact ⟨b0, hb0, Q, ⟨hQ, hC⟩, rfl⟩
        · rintro ⟨b0, hb0, Q, ⟨hQ, hC⟩, e⟩; rcases Prod.mk.inj e with ⟨rfl, rfl⟩
          exact ⟨⟨b0, hb0, Q, hQ, rfl⟩, hC⟩
      rw [hEq, Finset.card_biUnion]
      · have hE : ∀ b ∈ B, (((B.erase b).powersetCard j).image (fun P => (P, b))).card = (m - 1).choose j :=
          fun b hb => by
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
                Finset.card_powersetCard, Finset.card_erase_of_mem hb, hBC]
        rw [Finset.sum_congr rfl hE, Finset.sum_const, hBC, smul_eq_mul]
      · intro b1 _ b2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro _ a b
        rcases Finset.mem_image.mp a with ⟨_, _, ea⟩; rcases Finset.mem_image.mp b with ⟨_, _, eb⟩
        exact hne ((Prod.mk.inj ea).2.trans (Prod.mk.inj eb).2.symm)
    exact hSubTot.trans (le_of_eq hPjCard)
  exact hU_ge.trans (hPt.trans (Nat.add_le_add_left (Finset.sum_le_sum hEachJ) _))

/-- 6th Central Binomial Moment Pascal Bound (`M6(k) ≤ 15 * k^3 * 2^k` in `ℤ`, 0 probability imports!): -/
lemma L9_pascal_M6_bound (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), ((k : ℤ) - 2 * (j : ℤ)) ^ 6 * (k.choose j : ℤ)) ≤
      15 * (k : ℤ) ^ 3 * (2 : ℤ) ^ k := by
  have hAll :
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ)) = (2 : ℤ) ^ k ∧
      (∑ j ∈ Finset.range (k + 1), ((k : ℤ) - 2 * (j : ℤ)) ^ 2 * (k.choose j : ℤ)) ≤ (k : ℤ) * (2 : ℤ) ^ k ∧
      (∑ j ∈ Finset.range (k + 1), ((k : ℤ) - 2 * (j : ℤ)) ^ 4 * (k.choose j : ℤ)) ≤ 3 * (k : ℤ) ^ 2 * (2 : ℤ) ^ k ∧
      (∑ j ∈ Finset.range (k + 1), ((k : ℤ) - 2 * (j : ℤ)) ^ 6 * (k.choose j : ℤ)) ≤ 15 * (k : ℤ) ^ 3 * (2 : ℤ) ^ k := by
    induction k with
    | zero => simp
    | succ m ih =>
      obtain ⟨h0, h2, h4, h6⟩ := ih
      have hPascal : ∀ f : ℤ → ℤ,
          (∑ j ∈ Finset.range (m + 2), f ((m + 1 : ℕ) - 2 * (j : ℤ)) * ((m + 1).choose j : ℤ)) =
          ∑ j ∈ Finset.range (m + 1),
            (f ((m : ℤ) - 2 * (j : ℤ) + 1) + f ((m : ℤ) - 2 * (j : ℤ) - 1)) * (m.choose j : ℤ) := by
        intro f
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, sub_zero]
        have hSplit : (∑ i ∈ Finset.range (m + 1),
            f ((m + 1 : ℕ) - 2 * ((i + 1 : ℕ) : ℤ)) * ((m + 1).choose (i + 1) : ℤ)) =
            (∑ i ∈ Finset.range (m + 1), f ((m : ℤ) - 2 * (i : ℤ) - 1) * (m.choose i : ℤ)) +
            (∑ i ∈ Finset.range (m + 1), f ((m : ℤ) - 2 * (i : ℤ) - 1) * (m.choose (i + 1) : ℤ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Nat.choose_succ_succ]
          push_cast
          have hArg : ((m : ℤ) + 1 - 2 * ((i : ℤ) + 1)) = (m : ℤ) - 2 * (i : ℤ) - 1 := by ring
          rw [hArg]; ring
        rw [hSplit]
        have hSecond : (∑ i ∈ Finset.range (m + 1), f ((m : ℤ) - 2 * (i : ℤ) - 1) * (m.choose (i + 1) : ℤ)) +
            f ((m + 1 : ℕ) : ℤ) =
            ∑ j ∈ Finset.range (m + 1), f ((m : ℤ) - 2 * (j : ℤ) + 1) * (m.choose j : ℤ) := by
          rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, mul_zero, add_zero]
          conv_rhs => rw [Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, sub_zero]
          push_cast
          congr 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hArg2 : (m : ℤ) - 2 * (i : ℤ) - 1 = (m : ℤ) - 2 * ((i : ℤ) + 1) + 1 := by ring
          rw [hArg2]
        have hDist : (∑ j ∈ Finset.range (m + 1),
            (f ((m : ℤ) - 2 * (j : ℤ) + 1) + f ((m : ℤ) - 2 * (j : ℤ) - 1)) * (m.choose j : ℤ)) =
            (∑ j ∈ Finset.range (m + 1), f ((m : ℤ) - 2 * (j : ℤ) + 1) * (m.choose j : ℤ)) +
            (∑ j ∈ Finset.range (m + 1), f ((m : ℤ) - 2 * (j : ℤ) - 1) * (m.choose j : ℤ)) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        linarith
      have p0 := hPascal (fun _ => 1)
      have p2 := hPascal (fun x => x ^ 2)
      have p4 := hPascal (fun x => x ^ 4)
      have p6 := hPascal (fun x => x ^ 6)
      have hPow2Pos : (0 : ℤ) ≤ (2 : ℤ) ^ m := pow_nonneg (by decide) m
      have hmPos : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
      refine ⟨?_, ?_, ?_, ?_⟩
      · have p0' : (∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℤ)) =
            2 * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℤ) := by
          have := p0
          simp only [one_mul] at this
          rw [this, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [p0', h0, pow_succ]; ring
      · have hAlg2 : (∑ j ∈ Finset.range (m + 1),
            (((m : ℤ) - 2 * (j : ℤ) + 1) ^ 2 + ((m : ℤ) - 2 * (j : ℤ) - 1) ^ 2) * (m.choose j : ℤ)) =
            2 * (∑ j ∈ Finset.range (m + 1), ((m : ℤ) - 2 * (j : ℤ)) ^ 2 * (m.choose j : ℤ)) +
            2 * (∑ j ∈ Finset.range (m + 1), (m.choose j : ℤ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [p2, hAlg2, h0, Nat.cast_succ, pow_succ]
        have hEq2 : ((m : ℤ) + 1) * ((2 : ℤ) ^ m * 2) =
            2 * ((m : ℤ) * (2 : ℤ) ^ m) + 2 * (2 : ℤ) ^ m := by ring
        linarith
      · have hAlg4 : (∑ j ∈ Finset.range (m + 1),
            (((m : ℤ) - 2 * (j : ℤ) + 1) ^ 4 + ((m : ℤ) - 2 * (j : ℤ) - 1) ^ 4) * (m.choose j : ℤ)) =
            2 * (∑ j ∈ Finset.range (m + 1), ((m : ℤ) - 2 * (j : ℤ)) ^ 4 * (m.choose j : ℤ)) +
            12 * (∑ j ∈ Finset.range (m + 1), ((m : ℤ) - 2 * (j : ℤ)) ^ 2 * (m.choose j : ℤ)) +
            2 * (∑ j ∈ Finset.range (m + 1), (m.choose j : ℤ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [p4, hAlg4, h0, Nat.cast_succ, pow_succ (2 : ℤ) m]
        have hGap4 : (0 : ℤ) ≤ 4 * (2 : ℤ) ^ m := by linarith
        have hEq4 : 3 * ((m : ℤ) + 1) ^ 2 * ((2 : ℤ) ^ m * 2) -
            (2 * (3 * (m : ℤ) ^ 2 * (2 : ℤ) ^ m) + 12 * ((m : ℤ) * (2 : ℤ) ^ m) + 2 * (2 : ℤ) ^ m) =
            4 * (2 : ℤ) ^ m := by ring
        linarith
      · have hAlg6 : (∑ j ∈ Finset.range (m + 1),
            (((m : ℤ) - 2 * (j : ℤ) + 1) ^ 6 + ((m : ℤ) - 2 * (j : ℤ) - 1) ^ 6) * (m.choose j : ℤ)) =
            2 * (∑ j ∈ Finset.range (m + 1), ((m : ℤ) - 2 * (j : ℤ)) ^ 6 * (m.choose j : ℤ)) +
            30 * (∑ j ∈ Finset.range (m + 1), ((m : ℤ) - 2 * (j : ℤ)) ^ 4 * (m.choose j : ℤ)) +
            30 * (∑ j ∈ Finset.range (m + 1), ((m : ℤ) - 2 * (j : ℤ)) ^ 2 * (m.choose j : ℤ)) +
            2 * (∑ j ∈ Finset.range (m + 1), (m.choose j : ℤ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [p6, hAlg6, h0, Nat.cast_succ, pow_succ (2 : ℤ) m]
        have hGap6 : (0 : ℤ) ≤ (60 * (m : ℤ) + 28) * (2 : ℤ) ^ m :=
          mul_nonneg (by linarith) hPow2Pos
        have hEq6 : 15 * ((m : ℤ) + 1) ^ 3 * ((2 : ℤ) ^ m * 2) -
            (2 * (15 * (m : ℤ) ^ 3 * (2 : ℤ) ^ m) + 30 * (3 * (m : ℤ) ^ 2 * (2 : ℤ) ^ m) +
             30 * ((m : ℤ) * (2 : ℤ) ^ m) + 2 * (2 : ℤ) ^ m) =
            (60 * (m : ℤ) + 28) * (2 : ℤ) ^ m := by ring
        linarith
  exact hAll.2.2.2

end AllNGe3ShiftAndConservation

/-- 1. Single-Theorem Closure of `[1,024 .. 1,156]` (`N_min(11) >= 1,157` — `+30` beyond Sitjar `1,127`!): -/
theorem singleton_conservation_n11_ge_1157
    (N : ℕ) [NeZero N] (A : Finset (ZMod N)) (hValid : ValidFonSet N 11 A) :
    1157 ≤ N := by
  obtain ⟨h1024, hIneq⟩ := singleton_conservation_r_layer_bound N 11 2 (by decide) (by decide) A hValid
  norm_num [Finset.sum_range_succ] at h1024 hIneq
  omega

/-- 2. Upgraded `n = 12` Bound (`N_min(12) >= 2,289` for ALL Even & Odd `N`, `+54` beyond Sitjar!): -/
theorem singleton_conservation_n12_ge_2289
    (N : ℕ) [NeZero N] (A : Finset (ZMod N)) (hValid : ValidFonSet N 12 A) :
    2289 ≤ N := by
  obtain ⟨h2048, hIneq⟩ := singleton_conservation_r_layer_bound N 12 2 (by decide) (by decide) A hValid
  norm_num [Finset.sum_range_succ] at h2048 hIneq
  omega

/-- 3. Upgraded `n = 13` Bound (`N_min(13) >= 4,536` — `+98` beyond Sitjar `4,438`, `+2` beyond `#54`!): -/
theorem singleton_conservation_n13_ge_4536
    (N : ℕ) [NeZero N] (A : Finset (ZMod N)) (hValid : ValidFonSet N 13 A) :
    4536 ≤ N := by
  obtain ⟨h4096, hIneq⟩ := singleton_conservation_r_layer_bound N 13 2 (by decide) (by decide) A hValid
  norm_num [Finset.sum_range_succ] at h4096 hIneq
  omega

/-- 4. Upgraded `n = 15` Bound (`N_min(15) >= 17,875` at `R = 3` — `+320` beyond Sitjar `17,555`, `+2` beyond `#54`!): -/
theorem singleton_conservation_n15_ge_17875
    (N : ℕ) [NeZero N] (A : Finset (ZMod N)) (hValid : ValidFonSet N 15 A) :
    17875 ≤ N := by
  obtain ⟨h16384, hIneq⟩ := singleton_conservation_r_layer_bound N 15 3 (by decide) (by decide) A hValid
  norm_num [Finset.sum_range_succ] at h16384 hIneq
  have hc2 : Nat.choose 13 2 = 78 := by decide
  rw [hc2] at hIneq
  omega

/-- 5. Unconditional `2/n` Asymptotic Excess Theorem (Doubles Sitjar's `1/n` Asymptotic Slope!): -/
theorem asymptotic_two_over_n_excess (ε : ℚ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
      ValidFonSet N n A →
      (2 - ε) * ((2 : ℚ) ^ (n - 1)) ≤ (n : ℚ) * ((N : ℚ) - (2 : ℚ) ^ (n - 1)) := by
  by_cases hεGe2 : 2 ≤ ε
  · refine ⟨5, fun n hn N _ A hVal => ?_⟩
    obtain ⟨hPow, _⟩ := L8_general_r_layer_bound N n 0 (by omega) A hVal
    have hNonpos : (2 - ε) * ((2 : ℚ) ^ (n - 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg (by norm_num) _)
    have hNonneg : (0 : ℚ) ≤ (n : ℚ) * ((N : ℚ) - (2 : ℚ) ^ (n - 1)) :=
      mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (by exact_mod_cast hPow))
    exact hNonpos.trans hNonneg
  · have hεLt2 : ε < 2 := lt_of_not_ge hεGe2
    obtain ⟨q, hqGe⟩ := exists_nat_gt (4 / ε)
    have hqGe2 : 2 ≤ q := by
      have hGt2 : (2 : ℚ) < (q : ℚ) := by
        have h4 : (2 : ℚ) < 4 / ε := (lt_div_iff₀ hε).mpr (by linarith)
        exact h4.trans hqGe
      have : (2 : ℕ) < q := by exact_mod_cast hGt2
      omega
    have hqPos : 0 < q := by omega
    let N0 : ℕ := 20 * (q + 2) ^ 6 + 30
    refine ⟨N0, fun n hn N _ A hVal => ?_⟩
    set m := n - 1
    set k := m - 1
    set a := k / q + 1
    set R := (k - a) / 2
    have hkGe : 20 * (q + 2) ^ 6 + 20 ≤ k := by dsimp only [k, m, N0] at hn ⊢; omega
    have haPos : 1 ≤ a := Nat.succ_le_succ (Nat.zero_le _)
    have haLeK : a ≤ k := by
      have hLt : k / q < k := Nat.div_lt_self (by omega) hqGe2
      change k / q + 1 ≤ k; omega
    have hkaGe : a + 2 * R ≤ k := by
      change a + 2 * ((k - a) / 2) ≤ k; omega
    have hR5 : R + 5 ≤ n := by
      change (k - a) / 2 + 5 ≤ n
      dsimp only [k, m] at hn ⊢; omega
    obtain ⟨hPow, hRLayer⟩ := L8_general_r_layer_bound N n R hR5 A hVal
    set Pen : ℕ := ∑ j ∈ Finset.range R, (R - j) * m * k.choose j
    have hPenM6 : (12 : ℤ) * (a : ℤ) ^ 5 * (Pen : ℤ) ≤ 15 * (m : ℤ) * (k : ℤ) ^ 3 * (2 : ℤ) ^ k := by
      have hTerm : ∀ j ∈ Finset.range R,
          (12 : ℤ) * (a : ℤ) ^ 5 * (((R - j) * m * k.choose j : ℕ) : ℤ) ≤
          (m : ℤ) * (((k : ℤ) - 2 * (j : ℤ)) ^ 6 * (k.choose j : ℤ)) := by
        intro j hj
        have hjLt : j < R := Finset.mem_range.mp hj
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjLt.le]
        set u : ℤ := (k : ℤ) - 2 * (R : ℤ)
        set v : ℤ := 2 * ((R : ℤ) - (j : ℤ))
        have huGeA : (a : ℤ) ≤ u := by
          have hZ : (a : ℤ) + 2 * (R : ℤ) ≤ (k : ℤ) := by exact_mod_cast hkaGe
          dsimp only [u]; omega
        have haNN : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
        have hvNN : (0 : ℤ) ≤ v := by dsimp only [v]; omega
        have huNN : (0 : ℤ) ≤ u := haNN.trans huGeA
        have huv : (k : ℤ) - 2 * (j : ℤ) = u + v := by dsimp only [u, v]; ring
        have hPow5 : (a : ℤ) ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ haNN huGeA 5
        have hBin6 : 6 * u ^ 5 * v ≤ (u + v) ^ 6 := by
          have t1 : (0 : ℤ) ≤ u ^ 6 := pow_nonneg huNN 6
          have t2 : (0 : ℤ) ≤ v ^ 6 := pow_nonneg hvNN 6
          have t3 : (0 : ℤ) ≤ 15 * u ^ 4 * v ^ 2 :=
            mul_nonneg (mul_nonneg (by decide) (pow_nonneg huNN 4)) (pow_nonneg hvNN 2)
          have t4 : (0 : ℤ) ≤ 20 * u ^ 3 * v ^ 3 :=
            mul_nonneg (mul_nonneg (by decide) (pow_nonneg huNN 3)) (pow_nonneg hvNN 3)
          have t5 : (0 : ℤ) ≤ 15 * u ^ 2 * v ^ 4 :=
            mul_nonneg (mul_nonneg (by decide) (pow_nonneg huNN 2)) (pow_nonneg hvNN 4)
          have t6 : (0 : ℤ) ≤ 6 * u * v ^ 5 :=
            mul_nonneg (mul_nonneg (by decide) huNN) (pow_nonneg hvNN 5)
          have hExp : (u + v) ^ 6 = u ^ 6 + 6 * u ^ 5 * v + 15 * u ^ 4 * v ^ 2 +
            20 * u ^ 3 * v ^ 3 + 15 * u ^ 2 * v ^ 4 + 6 * u * v ^ 5 + v ^ 6 := by ring
          linarith
        have h12 : 12 * (a : ℤ) ^ 5 * ((R : ℤ) - (j : ℤ)) ≤ ((k : ℤ) - 2 * (j : ℤ)) ^ 6 := by
          rw [huv]; calc 12 * (a : ℤ) ^ 5 * ((R : ℤ) - (j : ℤ))
              ≤ 12 * u ^ 5 * ((R : ℤ) - (j : ℤ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow5 (by decide)) (by omega)
            _ = 6 * u ^ 5 * v := by dsimp only [v]; ring
            _ ≤ (u + v) ^ 6 := hBin6
        have hMC : (0 : ℤ) ≤ (m : ℤ) * (k.choose j : ℤ) :=
          mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg _)
        calc (12 : ℤ) * (a : ℤ) ^ 5 * ((((R : ℤ) - (j : ℤ)) * (m : ℤ)) * (k.choose j : ℤ))
            = (12 * (a : ℤ) ^ 5 * ((R : ℤ) - (j : ℤ))) * ((m : ℤ) * (k.choose j : ℤ)) := by ring
          _ ≤ ((k : ℤ) - 2 * (j : ℤ)) ^ 6 * ((m : ℤ) * (k.choose j : ℤ)) := mul_le_mul_of_nonneg_right h12 hMC
          _ = (m : ℤ) * (((k : ℤ) - 2 * (j : ℤ)) ^ 6 * (k.choose j : ℤ)) := by ring
      have hSubRange : Finset.range R ⊆ Finset.range (k + 1) :=
        Finset.range_mono (by omega)
      calc (12 : ℤ) * (a : ℤ) ^ 5 * (Pen : ℤ)
          = ∑ j ∈ Finset.range R, (12 : ℤ) * (a : ℤ) ^ 5 * (((R - j) * m * k.choose j : ℕ) : ℤ) := by
              dsimp only [Pen]; push_cast; rw [Finset.mul_sum]
        _ ≤ ∑ j ∈ Finset.range R, (m : ℤ) * (((k : ℤ) - 2 * (j : ℤ)) ^ 6 * (k.choose j : ℤ)) :=
              Finset.sum_le_sum hTerm
        _ ≤ ∑ j ∈ Finset.range (k + 1), (m : ℤ) * (((k : ℤ) - 2 * (j : ℤ)) ^ 6 * (k.choose j : ℤ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hSubRange (fun j _ _ =>
                mul_nonneg (Nat.cast_nonneg m) (mul_nonneg (Even.pow_nonneg ⟨3, rfl⟩ _) (Nat.cast_nonneg _)))
        _ = (m : ℤ) * ∑ j ∈ Finset.range (k + 1), ((k : ℤ) - 2 * (j : ℤ)) ^ 6 * (k.choose j : ℤ) := by
              rw [← Finset.mul_sum]
        _ ≤ (m : ℤ) * (15 * (k : ℤ) ^ 3 * (2 : ℤ) ^ k) :=
              mul_le_mul_of_nonneg_left (L9_pascal_M6_bound k) (Nat.cast_nonneg m)
        _ = 15 * (m : ℤ) * (k : ℤ) ^ 3 * (2 : ℤ) ^ k := by ring
    have hqPenLt : (q : ℤ) * (Pen : ℤ) + (q : ℤ) ≤ (2 : ℤ) ^ k := by
      have hqaGt : k < q * a := by
        dsimp only [a]; rw [mul_add, mul_one]
        have := Nat.mod_lt k hqPos
        have hDivMod := Nat.div_add_mod k q; omega
      have hqaZ : (k : ℤ) ≤ (q : ℤ) * (a : ℤ) := by exact_mod_cast hqaGt.le
      have hCoeffLe : 15 * (q : ℤ) * (m : ℤ) * (k : ℤ) ^ 3 ≤ 6 * (a : ℤ) ^ 5 := by
        have hq5 : (k : ℤ) ^ 5 ≤ ((q : ℤ) * (a : ℤ)) ^ 5 :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) hqaZ 5
        rw [mul_pow] at hq5
        have hmEq : (m : ℤ) = (k : ℤ) + 1 := by dsimp only [k, m] at hn ⊢; omega
        have hkBound : 20 * ((q : ℤ) + 2) ^ 6 + 20 ≤ (k : ℤ) := by exact_mod_cast hkGe
        have hqNN : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
        have hq5Pos : (0 : ℤ) < (q : ℤ) ^ 5 := pow_pos (by exact_mod_cast hqPos) 5
        have hq6NN : (0 : ℤ) ≤ (q : ℤ) ^ 6 := pow_nonneg hqNN 6
        have hk3NN : (0 : ℤ) ≤ (k : ℤ) ^ 3 := pow_nonneg (Nat.cast_nonneg k) 3
        have hk4NN : (0 : ℤ) ≤ (k : ℤ) ^ 4 := pow_nonneg (Nat.cast_nonneg k) 4
        have hqLe : (q : ℤ) ^ 6 ≤ ((q : ℤ) + 2) ^ 6 := pow_le_pow_left₀ hqNN (by omega) 6
        have h1 : 16 * (q : ℤ) ^ 6 ≤ 6 * (k : ℤ) := by linarith
        have h2 : 15 * (q : ℤ) ^ 6 * ((k : ℤ) + 1) ≤ 16 * (q : ℤ) ^ 6 * (k : ℤ) := by
          have hk15 : (15 : ℤ) * ((k : ℤ) + 1) ≤ 16 * (k : ℤ) := by omega
          calc 15 * (q : ℤ) ^ 6 * ((k : ℤ) + 1)
              = (q : ℤ) ^ 6 * (15 * ((k : ℤ) + 1)) := by ring
            _ ≤ (q : ℤ) ^ 6 * (16 * (k : ℤ)) := mul_le_mul_of_nonneg_left hk15 hq6NN
            _ = 16 * (q : ℤ) ^ 6 * (k : ℤ) := by ring
        have hPoly : 15 * (q : ℤ) ^ 6 * ((k : ℤ) + 1) * (k : ℤ) ^ 3 ≤ 6 * (k : ℤ) ^ 5 := by
          calc 15 * (q : ℤ) ^ 6 * ((k : ℤ) + 1) * (k : ℤ) ^ 3
              ≤ (16 * (q : ℤ) ^ 6 * (k : ℤ)) * (k : ℤ) ^ 3 := mul_le_mul_of_nonneg_right h2 hk3NN
            _ = (16 * (q : ℤ) ^ 6) * (k : ℤ) ^ 4 := by ring
            _ ≤ (6 * (k : ℤ)) * (k : ℤ) ^ 4 := mul_le_mul_of_nonneg_right h1 hk4NN
            _ = 6 * (k : ℤ) ^ 5 := by ring
        rw [hmEq]
        have hMulQ5 : (q : ℤ) ^ 5 * (15 * (q : ℤ) * ((k : ℤ) + 1) * (k : ℤ) ^ 3) ≤
            (q : ℤ) ^ 5 * (6 * (a : ℤ) ^ 5) := by
          calc (q : ℤ) ^ 5 * (15 * (q : ℤ) * ((k : ℤ) + 1) * (k : ℤ) ^ 3)
              = 15 * (q : ℤ) ^ 6 * ((k : ℤ) + 1) * (k : ℤ) ^ 3 := by ring
            _ ≤ 6 * (k : ℤ) ^ 5 := hPoly
            _ ≤ 6 * ((q : ℤ) ^ 5 * (a : ℤ) ^ 5) := mul_le_mul_of_nonneg_left hq5 (by decide)
            _ = (q : ℤ) ^ 5 * (6 * (a : ℤ) ^ 5) := by ring
        exact le_of_mul_le_mul_left hMulQ5 hq5Pos
      have h2kGe : 2 * (q : ℤ) ≤ (2 : ℤ) ^ k := by
        have hk2q : 2 * q ≤ k := by
          have : q ≤ (q + 2) ^ 6 := le_trans (by omega : q ≤ q + 2) (Nat.le_self_pow (by decide) _)
          omega
        have hLin : 2 * q ≤ 2 ^ (2 * q) := (Nat.lt_two_pow_self (n := 2 * q)).le
        exact_mod_cast hLin.trans (Nat.pow_le_pow_right (by decide) hk2q)
      have ha5NN : (0 : ℤ) ≤ (a : ℤ) ^ 5 := pow_nonneg (Nat.cast_nonneg a) 5
      have ha5Pos : (0 : ℤ) < 12 * (a : ℤ) ^ 5 :=
        mul_pos (by decide) (pow_pos (by exact_mod_cast haPos) 5)
      have hMul12 : 12 * (a : ℤ) ^ 5 * ((q : ℤ) * (Pen : ℤ) + (q : ℤ)) ≤
          12 * (a : ℤ) ^ 5 * (2 : ℤ) ^ k := by
        have h1 : (q : ℤ) * (12 * (a : ℤ) ^ 5 * (Pen : ℤ)) ≤
            (q : ℤ) * (15 * (m : ℤ) * (k : ℤ) ^ 3 * (2 : ℤ) ^ k) :=
          mul_le_mul_of_nonneg_left hPenM6 (Nat.cast_nonneg q)
        have h2 : (15 * (q : ℤ) * (m : ℤ) * (k : ℤ) ^ 3) * (2 : ℤ) ^ k ≤
            (6 * (a : ℤ) ^ 5) * (2 : ℤ) ^ k :=
          mul_le_mul_of_nonneg_right hCoeffLe (pow_nonneg (by decide) k)
        have h3 : 6 * (a : ℤ) ^ 5 * (2 * (q : ℤ)) ≤ 6 * (a : ℤ) ^ 5 * (2 : ℤ) ^ k :=
          mul_le_mul_of_nonneg_left h2kGe (mul_nonneg (by decide) ha5NN)
        linarith
      exact le_of_mul_le_mul_left hMul12 ha5Pos
    have hPowM : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ k := by
      have hmK : m = k + 1 := by dsimp only [k, m] at hn ⊢; omega
      rw [hmK, pow_succ, mul_comm]
    have hRLayerZ : (2 : ℤ) ^ m - 1 ≤ ((m - R - 1 : ℕ) : ℤ) * ((N : ℤ) - (2 : ℤ) ^ m) + (Pen : ℤ) := by
      have hCast : ((2 ^ m - 1 : ℕ) : ℤ) ≤
          (((m - R - 1) * (N - 2 ^ m) + Pen : ℕ) : ℤ) := by exact_mod_cast hRLayer
      have h1 : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_two, Nat.cast_add, Nat.cast_mul,
          Nat.cast_sub hPow, Nat.cast_pow, Nat.cast_two] at hCast
      exact hCast
    have hLHS_q : (2 * (q : ℤ) - 1) * (2 : ℤ) ^ k ≤
        (q : ℤ) * ((m - R - 1 : ℕ) : ℤ) * ((N : ℤ) - (2 : ℤ) ^ m) := by
      have hMulQ := mul_le_mul_of_nonneg_left hRLayerZ (Nat.cast_nonneg q)
      rw [hPowM] at hMulQ ⊢
      linarith
    have hSlopeLe : 2 * q * (m - R - 1) ≤ n * (q + 1) := by
      have h2R : k ≤ 2 * R + a + 1 := by change k ≤ 2 * ((k - a) / 2) + a + 1; omega
      have hDiv : q * (k / q) ≤ k := Nat.mul_div_le k q
      have hMR : 2 * (m - R - 1) ≤ k + a + 1 := by
        have hmK : m = k + 1 := by dsimp only [k, m] at hn ⊢; omega
        omega
      have hQMR : 2 * q * (m - R - 1) ≤ q * (k + a + 1) := by
        calc 2 * q * (m - R - 1) = q * (2 * (m - R - 1)) := by ring
          _ ≤ q * (k + a + 1) := Nat.mul_le_mul_left q hMR
      have hQA : q * a ≤ k + q := by
        change q * (k / q + 1) ≤ k + q; rw [mul_add, mul_one]; omega
      have hRHS : q * (k + a + 1) ≤ (k + 2) * (q + 1) := by
        have hAlg : q * k + (k + q) + q + 2 = (k + 2) * (q + 1) := by ring
        calc q * (k + a + 1) = q * k + q * a + q := by ring
          _ ≤ q * k + (k + q) + q := by omega
          _ ≤ (k + 2) * (q + 1) := by omega
      have hN : k + 2 = n := by dsimp only [k, m] at hn ⊢; omega
      rw [hN] at hRHS
      exact hQMR.trans hRHS
    have hUZ_NN : (0 : ℤ) ≤ (N : ℤ) - (2 : ℤ) ^ m := sub_nonneg.mpr (by exact_mod_cast hPow)
    have hFinalZ : 2 * (2 * (q : ℤ) - 1) * (2 : ℤ) ^ k ≤
        (n : ℤ) * ((q : ℤ) + 1) * ((N : ℤ) - (2 : ℤ) ^ m) := by
      calc 2 * (2 * (q : ℤ) - 1) * (2 : ℤ) ^ k
          ≤ (2 * (q : ℤ) * ((m - R - 1 : ℕ) : ℤ)) * ((N : ℤ) - (2 : ℤ) ^ m) := by linarith
        _ ≤ ((n : ℤ) * ((q : ℤ) + 1)) * ((N : ℤ) - (2 : ℤ) ^ m) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hSlopeLe) hUZ_NN
    have hFinalQ : (2 * (2 * (q : ℚ) - 1)) * ((2 : ℚ) ^ k) ≤
        (n : ℚ) * ((q : ℚ) + 1) * ((N : ℚ) - (2 : ℚ) ^ m) := by
      have hC : ((2 * (2 * (q : ℤ) - 1) * (2 : ℤ) ^ k : ℤ) : ℚ) ≤
          (((n : ℤ) * ((q : ℤ) + 1) * ((N : ℤ) - (2 : ℤ) ^ m) : ℤ) : ℚ) := by exact_mod_cast hFinalZ
      simpa using hC
    have hPowMQ : (2 : ℚ) ^ m = 2 * (2 : ℚ) ^ k := by
      have hmK : m = k + 1 := by dsimp only [k, m] at hn ⊢; omega
      rw [hmK, pow_succ, mul_comm]
    have hq1Pos : (0 : ℚ) < (q : ℚ) + 1 := by
      have : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q; linarith
    have hEpsQ : (2 - ε) * ((q : ℚ) + 1) ≤ 2 * (q : ℚ) - 1 := by
      have h4 : 4 < (q : ℚ) * ε := (div_lt_iff₀ hε).mp hqGe
      linarith
    have hStepQ : (2 - ε) * ((q : ℚ) + 1) * ((2 : ℚ) ^ m) ≤
        (n : ℚ) * ((q : ℚ) + 1) * ((N : ℚ) - (2 : ℚ) ^ m) := by
      conv_lhs => rw [hPowMQ]
      calc (2 - ε) * ((q : ℚ) + 1) * (2 * (2 : ℚ) ^ k)
          ≤ (2 * (q : ℚ) - 1) * (2 * (2 : ℚ) ^ k) :=
            mul_le_mul_of_nonneg_right hEpsQ (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) k))
        _ = (2 * (2 * (q : ℚ) - 1)) * ((2 : ℚ) ^ k) := by ring
        _ ≤ (n : ℚ) * ((q : ℚ) + 1) * ((N : ℚ) - (2 : ℚ) ^ m) := hFinalQ
    exact le_of_mul_le_mul_right (by linarith : ((2 - ε) * (2 : ℚ) ^ m) * ((q : ℚ) + 1) ≤
      ((n : ℚ) * ((N : ℚ) - (2 : ℚ) ^ m)) * ((q : ℚ) + 1)) hq1Pos

/-- Computable 4-element witness list for `ValidFonSet 12 4 {0, 1, 3, 7}`. -/
def L4_12 : List (ZMod 12) := [0, 1, 3, 7]

/-- Fast computable verifier for `ValidFonSet 12 4 {0, 1, 3, 7}` (0 `noncomputable`, 0 `native_decide`). -/
def checkAllM4_12 : Bool :=
  L4_12.all (fun x1 => L4_12.all (fun x2 => L4_12.all (fun x3 => L4_12.all (fun x4 =>
    let M : Multiset (ZMod 12) := x1 ::ₘ x2 ::ₘ x3 ::ₘ x4 ::ₘ 0
    let A4val : Multiset (ZMod 12) := (0 : ZMod 12) ::ₘ 1 ::ₘ 3 ::ₘ 7 ::ₘ 0
    decide (M.sum = A4val.sum → M = A4val)))))

/-- Non-Vacuity & `n = 4` Equality-Boundary Mutant (`M56`):
    Witnesses genuine `ValidFonSet 12 4 {0, 1, 3, 7}` where the `R = 2` formula's `(m - 3)` slope
    vanishes (`3 - 3 = 0`, cancelling `12 - 8`), verifying the `n = 4` boundary `12 = 12` while
    refuting `+ 2` (`13 ≰ 12`). Explicitly scoped as an `n = 4` non-vacuity/boundary check, NOT sharpness
    of `n ≥ 7` or `N_min(11) ≥ 1,157`. -/
theorem mutant_M56_lhs_plus_two_refuted_by_n4_N12 :
    ∃ A : Finset (ZMod 12),
      ValidFonSet 12 4 A ∧
      ¬ (2 ^ (4 - 1) + (4 - 1) + 2 ≤ ((4 - 1) - 3) * (12 - 2 ^ (4 - 1)) + (4 - 1) * ((4 - 1) + 1)) := by
  let A4 : Finset (ZMod 12) := {0, 1, 3, 7}
  have hCard : A4.card = 4 := by decide
  have hChk : checkAllM4_12 = true := by decide
  have hA4Val : A4.val = ((0 : ZMod 12) ::ₘ 1 ::ₘ 3 ::ₘ 7 ::ₘ 0) := by decide
  have hA4Sum : (∑ x ∈ A4, x) = ((0 : ZMod 12) ::ₘ 1 ::ₘ 3 ::ₘ 7 ::ₘ 0).sum := by decide
  refine ⟨A4, ⟨hCard, ?_⟩, by decide⟩
  intro M hSupp hMC hMS
  have hMemL : ∀ x ∈ M, x ∈ L4_12 := fun x hx => by
    have hInA : x ∈ A4 := hSupp x hx
    simpa [A4, L4_12] using hInA
  obtain ⟨x1, hx1⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < M.card)
  set M1 := M.erase x1
  have hE1 : x1 ::ₘ M1 = M := Multiset.cons_erase hx1
  have c1 : M1.card = 3 := by
    have := congrArg Multiset.card hE1; simp only [Multiset.card_cons] at this; omega
  obtain ⟨x2, hx2⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < M1.card)
  set M2 := M1.erase x2
  have hE2 : x2 ::ₘ M2 = M1 := Multiset.cons_erase hx2
  have c2 : M2.card = 2 := by
    have := congrArg Multiset.card hE2; simp only [Multiset.card_cons] at this; omega
  obtain ⟨x3, hx3⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < M2.card)
  set M3 := M2.erase x3
  have hE3 : x3 ::ₘ M3 = M2 := Multiset.cons_erase hx3
  have c3 : M3.card = 1 := by
    have := congrArg Multiset.card hE3; simp only [Multiset.card_cons] at this; omega
  obtain ⟨x4, hE4⟩ := Multiset.card_eq_one.mp c3
  have hMEq : M = x1 ::ₘ x2 ::ₘ x3 ::ₘ x4 ::ₘ 0 := by
    rw [← hE1, ← hE2, ← hE3, hE4]; rfl
  have i1 : x1 ∈ L4_12 := hMemL x1 (hMEq ▸ by simp)
  have i2 : x2 ∈ L4_12 := hMemL x2 (hMEq ▸ by simp)
  have i3 : x3 ∈ L4_12 := hMemL x3 (hMEq ▸ by simp)
  have i4 : x4 ∈ L4_12 := hMemL x4 (hMEq ▸ by simp)
  have hImp := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hChk x1 i1) x2 i2) x3 i3) x4 i4)
  rw [hA4Val, hMEq]
  exact hImp (by rw [← hMEq, ← hA4Sum]; exact hMS)

/-- Genuine Threshold-Sharpness Mutant (`M56b`):
    Proves `3 ≤ n` in `L6_exists_involution_free_shift_ge3` is strictly sharp and cannot be relaxed
    to `2 ≤ n`: on `N = 2, n = 2`, `A = {0, 1} ⊆ ZMod 2` satisfies `ValidFonSet 2 2 A`, yet for
    EVERY `a0 ∈ A` the unique nonzero translated element `b = 1` satisfies `2 * b = 0`! -/
theorem mutant_M56b_involution_free_shift_fails_at_n2_N2 :
    ∃ A : Finset (ZMod 2),
      ValidFonSet 2 2 A ∧
      ∀ a0 ∈ A, ∃ b ∈ (A.map (translateZeroEmb a0)).erase 0, (2 : ZMod 2) * b = 0 := by
  let A2 : Finset (ZMod 2) := {0, 1}
  refine ⟨A2, ⟨by decide, ?_⟩, ?_⟩
  · intro M _ hMC hMS
    obtain ⟨x1, hx1⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < M.card)
    set M1 := M.erase x1
    have hE1 : x1 ::ₘ M1 = M := Multiset.cons_erase hx1
    have c1 : M1.card = 1 := by
      have := congrArg Multiset.card hE1; simp only [Multiset.card_cons] at this; omega
    obtain ⟨x2, hE2⟩ := Multiset.card_eq_one.mp c1
    have hMEq : M = x1 ::ₘ x2 ::ₘ 0 := by rw [← hE1, hE2]; rfl
    have hA2Val : A2.val = ((0 : ZMod 2) ::ₘ 1 ::ₘ 0) := by decide
    have hA2Sum : (∑ x ∈ A2, x) = (1 : ZMod 2) := by decide
    rw [hMEq, hA2Sum] at hMS
    rw [hMEq, hA2Val]
    revert hMS
    fin_cases x1 <;> fin_cases x2 <;> decide
  · intro a0 ha0
    fin_cases a0
    · refine ⟨(1 : ZMod 2), ?_, by decide⟩
      exact Finset.mem_erase.mpr ⟨by decide, Finset.mem_map.mpr ⟨1, by decide, by decide⟩⟩
    · refine ⟨(1 : ZMod 2), ?_, by decide⟩
      exact Finset.mem_erase.mpr ⟨by decide, Finset.mem_map.mpr ⟨0, by decide, by decide⟩⟩

#print axioms singleton_conservation_r_layer_bound
#print axioms singleton_conservation_n11_ge_1157
#print axioms singleton_conservation_n12_ge_2289
#print axioms singleton_conservation_n13_ge_4536
#print axioms singleton_conservation_n15_ge_17875
#print axioms asymptotic_two_over_n_excess
#print axioms mutant_M56_lhs_plus_two_refuted_by_n4_N12
#print axioms mutant_M56b_involution_free_shift_fails_at_n2_N2
