import Mathlib

/-!
# Carbon_ParitySplitSubfiber_Nmin11Ge1159 — Tier-1 Dual-Kernel Proof #64
Lean 4.36.0 + `nanoda_bin`: `0` `set_option`, `0` `native_decide`, `0` `sorry`, standard 3 axioms ONLY.

## Breakthrough (Breaking Wave 39's Claimed `N_min(11) = 1,158` Single-Doubling `G_2` Ceiling!)
For any even modulus `N = 2 * q`, the ring homomorphism `par2 q : ZMod (2 * q) →+* ZMod 2`
satisfies `par2 q ((∑ x ∈ P, x) + 2 * b) = ∑ x ∈ P, par2 q x` because `2 = 0` in `ZMod 2`.
Splitting the `#57` Sub-Fiber Filter conservation inequality into the two disjoint mod-2 fibers
`r = 0` (even) and `r = 1` (odd) — each of exact universe size `q` — puts ALL `m` empty-`P` pairs
`(∅, b)` into the even fiber `r = 0` (`0` in the odd fiber `r = 1`), creating a strict parity
asymmetry across ALL `m + 1` parity splits `k1 = |{x ∈ B : par2 q x = 1}| ∈ {0..m}`:
1. `parity_split_subfiber_r_layer_bound`: Master theorem for arbitrary `(q, n, R, r : Fin 2)` (`R + 5 ≤ n`).
2. `even_n11_ge_1160`: `ValidFonSet (2 * q) 11 A → 580 ≤ q` (kills `N = 1,158 = 2 × 579` across all 11 splits!).
3. **`parity_split_n11_ge_1159`**: Unconditional **`N_min(11) >= 1,159`** (ALL even & odd `N`, `+32` beyond Sitjar `1,127`!).
4. **`parity_split_n15_ge_17907`**: Unconditional **`N_min(15) >= 17,907`** (ALL even & odd `N`, `+352` beyond Sitjar `17,555`!).
5. Mandatory Sharpness Mutant (`mutant_M64_unsplit_g2_admits_1158_while_odd_fiber_kills_579`):
   Certifies that unsplit `#57` (`1035 ≤ 1038`) ADMITS `N = 1,158`, whereas our `r = 1` odd-fiber
   parity split strictly refutes `q = 579` at the hardest split `k1 = 5` (`2565 > 2563`)!
-/

def ValidFonSet64 (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

def translateZeroEmb64 {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

def par2 (q : ℕ) : ZMod (2 * q) →+* ZMod 2 :=
  ZMod.castHom (dvd_mul_right 2 q) (ZMod 2)

/-- Exact closed-form weighted binomial parity-`r` sum over subsets of a `(k0, k1)`-split set. -/
def parBinomSum (k0 k1 r : ℕ) (g : ℕ → ℕ) : ℕ :=
  ∑ j1 ∈ Finset.range (k1 + 1),
    if j1 % 2 = r then
      ∑ j0 ∈ Finset.range (k0 + 1), k1.choose j1 * k0.choose j0 * g (j0 + j1)
    else 0

def sCardPar (m k1 r : ℕ) : ℕ :=
  parBinomSum (m - k1) k1 r (fun _ => 1)

def sdiffSub1Par (m k1 r : ℕ) : ℕ :=
  parBinomSum (m - k1) k1 r (fun w => (m - w) - 1)

def bonusPar (m R k1 r : ℕ) : ℕ :=
  parBinomSum (m - k1) k1 r (fun w => if w < R then R - w else 0)

def allPairsPar (m k1 r : ℕ) : ℕ :=
  (m - k1) * parBinomSum (m - k1 - 1) k1 r (fun _ => 1) +
  k1 * parBinomSum (m - k1) (k1 - 1) r (fun _ => 1)

def pltRPar (m R k1 r : ℕ) : ℕ :=
  (m - k1) * parBinomSum (m - k1 - 1) k1 r (fun w => if w < R then 1 else 0) +
  k1 * parBinomSum (m - k1) (k1 - 1) r (fun w => if w < R then 1 else 0)

def fiberKills (m R qTest k1 r : ℕ) : Bool :=
  decide (qTest < sCardPar m k1 r) ||
  decide (sdiffSub1Par m k1 r + (m - R - 1) * (qTest - sCardPar m k1 r) + pltRPar m R k1 r <
          allPairsPar m k1 r + bonusPar m R k1 r)

def checkAllParitySplitsKilled (m R qTest : ℕ) : Bool :=
  (List.range (m + 1)).all (fun k1 => fiberKills m R qTest k1 0 || fiberKills m R qTest k1 1)

section SubfiberBase64

lemma B1_finset_val_sum {R : Type*} [AddCommMonoid R] (S : Finset R) :
    S.val.sum = ∑ x ∈ S, x := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [ih]

lemma B1_multiset_sub_sum {N : ℕ} (a0 : ZMod N) (M : Multiset (ZMod N)) :
    (M.map (fun y => y - a0)).sum = M.sum - (M.card : ZMod N) * a0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]; ring

lemma B1_translate_zero {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet64 N n A) {a0 : ZMod N} (ha0 : a0 ∈ A) :
    (0 : ZMod N) ∈ A.map (translateZeroEmb64 a0) ∧
    ValidFonSet64 N n (A.map (translateZeroEmb64 a0)) := by
  refine ⟨Finset.mem_map.mpr ⟨a0, ha0, sub_self a0⟩, ⟨by simpa using hValid.1, ?_⟩⟩
  intro M' hSupp' hCard' hSum'
  set M : Multiset (ZMod N) := M'.map (fun z => z + a0)
  have hBack : M.map (translateZeroEmb64 a0) = M' := by
    simp only [M, Multiset.map_map, Function.comp_def, translateZeroEmb64,
      Function.Embedding.coeFn_mk, add_sub_cancel_right, Multiset.map_id']
  have hSupp : ∀ x ∈ M, x ∈ A := by
    intro x hx; rcases Multiset.mem_map.mp hx with ⟨z, hzM', rfl⟩
    rcases Finset.mem_map.mp (hSupp' z hzM') with ⟨a, haA, haEq⟩
    have hEq : a = z + a0 := by
      simp only [translateZeroEmb64, Function.Embedding.coeFn_mk] at haEq; linear_combination haEq
    exact hEq ▸ haA
  have hCard : M.card = n := by simpa [M] using hCard'
  have hSum : M.sum = ∑ x ∈ A, x := by
    have hM' : M'.sum = M.sum - (M.card : ZMod N) * a0 := by
      rw [← hBack]; exact B1_multiset_sub_sum a0 M
    have hA' : (∑ z ∈ A.map (translateZeroEmb64 a0), z) = (∑ x ∈ A, x) - (A.card : ZMod N) * a0 := by
      rw [Finset.sum_map]
      change (A.val.map (fun y => y - a0)).sum = _
      rw [B1_multiset_sub_sum, B1_finset_val_sum, Finset.card_def]
    rw [hM', hA', hCard, hValid.1] at hSum'; linear_combination hSum'
  rw [← hBack, hValid.2 M hSupp hCard hSum]; rfl

lemma B2_powerset_inj {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet64 N n A) (h0 : (0 : ZMod N) ∈ A) :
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
      rw [← B1_finset_val_sum A, hValA, Multiset.sum_add]
      simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add]
      rw [B1_finset_val_sum U, B1_finset_val_sum V, hEqUV]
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

lemma B3_unique_nonzero_order2 {N : ℕ} [NeZero N] {y1 y2 : ZMod N}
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

lemma B4_no_2b_eq_subset_sum {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet64 N n A) (h0 : (0 : ZMod N) ∈ A)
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
    have hEqS := B2_powerset_inj hValid h0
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
      Multiset.sum_cons, B1_finset_val_sum]
    linear_combination hSD
  have hMA : M = A.val := hValid.2 M hSuppM hCardM hSumM
  have hCntA : Multiset.count b A.val = 1 :=
    Multiset.count_eq_one_of_mem A.nodup ((Finset.erase_subset 0 A) hb)
  have hCntM : 2 ≤ Multiset.count b M := by
    simp only [M, Multiset.count_add, Multiset.count_cons_self]; omega
  rw [hMA, hCntA] at hCntM; omega

lemma B4_hit_step_universal {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet64 N n A) (h0 : (0 : ZMod N) ∈ A)
    {b b' : ZMod N} (hb : b ∈ A.erase 0) (hb' : b' ∈ A.erase 0)
    {P P' : Finset (ZMod N)} (hP : P ⊆ (A.erase 0).erase b) (hP' : P' ⊆ (A.erase 0).erase b')
    (hEq : (∑ x ∈ P, x) + (2 : ZMod N) * b = (∑ x ∈ P', x) + (2 : ZMod N) * b')
    (hb'InP : b' ∈ P) :
    P'.card + 2 ≤ P.card := by
  have hb'NotP' : b' ∉ P' := fun h => (Finset.mem_erase.mp (hP' h)).1 rfl
  have sP : (∑ x ∈ P, x) = b' + ∑ x ∈ P.erase b', x := by
    conv_lhs => rw [← Finset.insert_erase hb'InP, Finset.sum_insert (Finset.notMem_erase b' P)]
  have sW : (∑ x ∈ insert b' P', x) = b' + ∑ x ∈ P', x := Finset.sum_insert hb'NotP'
  obtain ⟨_, hLe⟩ := B4_no_2b_eq_subset_sum hValid h0 hb
    ((Finset.erase_subset b' P).trans hP)
    (Finset.insert_subset_iff.mpr ⟨hb', hP'.trans (Finset.erase_subset b' _)⟩)
    (by linear_combination hEq - sP - sW)
  have c1 : (insert b' P').card = P'.card + 1 := Finset.card_insert_of_notMem hb'NotP'
  have c2 : (P.erase b').card + 1 = P.card := Finset.card_erase_add_one hb'InP
  omega

lemma B5_subfiber_filter_cap {N n : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hValid : ValidFonSet64 N n A) (h0 : (0 : ZMod N) ∈ A)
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
    have hPEq := B2_powerset_inj hValid h0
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
    have hJump := B4_hit_step_universal hValid h0 hbB hzB hPSub hP'Sub (hPSum.trans hP'Sum.symm) hzP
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
    have := B4_hit_step_universal hValid h0 hb2B hb1B hP2Er hP1Er (hSum2.trans hSum1.symm) hb1P2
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
    exact hb3Ne2 (by linear_combination B3_unique_nonzero_order2 (sub_ne_zero.mpr hb3Ne1) (sub_ne_zero.mpr hb2Ne1) h2b31 h2b12)
  have hP3GeR2 : R + 2 ≤ P3.card := by
    rcases hP3Hit12 with hb1P3 | hb2P3
    · have := B4_hit_step_universal hValid h0 hb3B hb1B hP3Er hP1Er (hSum3.trans hSum1.symm) hb1P3; omega
    · have := B4_hit_step_universal hValid h0 hb3B hb2B hP3Er hP2Er (hSum3.trans hSum2.symm) hb2P3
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
    have := B4_hit_step_universal hValid h0 hb4B hb3B hP4Er hP3Er (hSum4.trans hSum3.symm) hb3P4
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
    exact hb4Ne2 (by linear_combination B3_unique_nonzero_order2 (sub_ne_zero.mpr hb4Ne1) (sub_ne_zero.mpr hb2Ne1) h2b41 h2b12)
  have hP4GeR2 : R + 2 ≤ P4.card := by
    rcases hP4Hit12 with hb1P4 | hb2P4
    · have := B4_hit_step_universal hValid h0 hb4B hb1B hP4Er hP1Er (hSum4.trans hSum1.symm) hb1P4; omega
    · have := B4_hit_step_universal hValid h0 hb4B hb2B hP4Er hP2Er (hSum4.trans hSum2.symm) hb2P4
      rw [hP2Eq, hP1Card] at this; exact this
  have hP4Eq3 : P4 = P3 := Finset.eq_of_subset_of_card_le hP4SubP3 (hP3Card ▸ hP4GeR2)
  have h2b43 : (2 : ZMod N) * (b4 - b3) = 0 := by rw [hP4Eq3] at hSum4; linear_combination hSum4 - hSum3
  have hAntip := B3_unique_nonzero_order2 (sub_ne_zero.mpr hb4Ne3) (sub_ne_zero.mpr hb2Ne1) h2b43 h2b12
  have hPairEq := B2_powerset_inj hValid h0
    (Finset.mem_powerset.mpr (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption))
    (Finset.mem_powerset.mpr (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption))
    (show (∑ x ∈ ({b1, b4} : Finset (ZMod N)), x) = ∑ x ∈ ({b2, b3} : Finset (ZMod N)), x by
      rw [Finset.sum_pair hb4Ne1.symm, Finset.sum_pair hb3Ne2.symm]; linear_combination hAntip)
  have hb1In23 : b1 ∈ ({b2, b3} : Finset (ZMod N)) := hPairEq ▸ (by simp)
  simp [hb2Ne1.symm, hb3Ne1.symm] at hb1In23

lemma B6_exists_involution_free_shift_ge3 {N n : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hValid : ValidFonSet64 N n A) (hn3 : 3 ≤ n) :
    ∃ a0 ∈ A, ∀ b ∈ (A.map (translateZeroEmb64 a0)).erase 0, (2 : ZMod N) * b ≠ 0 := by
  by_contra hAll
  have hEx : ∀ a0 ∈ A, ∃ b ∈ (A.map (translateZeroEmb64 a0)).erase 0, (2 : ZMod N) * b = 0 := by
    intro a0 ha0; by_contra hNo; exact hAll ⟨a0, ha0, fun b hb h2 => hNo ⟨b, hb, h2⟩⟩
  obtain ⟨x1, hx1A⟩ : A.Nonempty := Finset.card_pos.mp (by rw [hValid.1]; omega)
  obtain ⟨y0, hy0B, hy02⟩ := hEx x1 hx1A
  have hy0Ne : y0 ≠ 0 := (Finset.mem_erase.mp hy0B).1
  have hClosed : ∀ x ∈ A, x + y0 ∈ A := by
    intro x hxA; obtain ⟨yx, hyxB, hyx2⟩ := hEx x hxA
    have hEqY := B3_unique_nonzero_order2 (Finset.mem_erase.mp hyxB).1 hy0Ne hyx2 hy02
    subst hEqY
    rcases Finset.mem_map.mp (Finset.mem_of_mem_erase hyxB) with ⟨a, haA, haEq⟩
    have ha : a = x + yx := by
      simp only [translateZeroEmb64, Function.Embedding.coeFn_mk] at haEq; linear_combination haEq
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
    simp only [M, Multiset.sum_cons, B1_finset_val_sum]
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

lemma B6_sitjar_s_cap {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet64 N n A) (h0 : (0 : ZMod N) ∈ A)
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
    have hEq := B2_powerset_inj hValid h0
      (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hQ1).trans (Finset.erase_subset _ B)))
      (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hQ2).trans (Finset.erase_subset _ B)))
      (by linear_combination (Finset.mem_filter.mp h1).2 - (Finset.mem_filter.mp h2).2)
    exact Prod.ext hEq rfl
  have hSndSub : FW.image Prod.snd ⊆ B \ W := fun b hb => by
    rcases Finset.mem_image.mp hb with ⟨⟨P, b'⟩, hIn, rfl⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hIn).1 with ⟨b0, hb0, im⟩
    rcases Finset.mem_image.mp im with ⟨Q, hQ, pe⟩; rcases Prod.mk.inj pe with ⟨rfl, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨hb0,
      (B4_no_2b_eq_subset_sum hValid h0 hb0 (Finset.mem_powerset.mp hQ) hWB (Finset.mem_filter.mp hIn).2).1⟩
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
      obtain ⟨_, hWLe⟩ := B4_no_2b_eq_subset_sum hValid h0 hb1B hQ1Er hWB hSum1
      have hQ1SubW : Q1 ⊆ W := fun z hz => by
        by_contra hzNW
        have hzImg : z ∈ FW.image Prod.snd :=
          hEqAll.symm ▸ Finset.mem_sdiff.mpr ⟨(Finset.erase_subset _ B) (hQ1Er hz), hzNW⟩
        rcases Finset.mem_image.mp hzImg with ⟨⟨P2, z'⟩, h2In, ez⟩; dsimp only at ez; subst ez
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp h2In).1 with ⟨_, hzB, im2⟩
        rcases Finset.mem_image.mp im2 with ⟨Q2, hQ2, e2⟩; rcases Prod.mk.inj e2 with ⟨rfl, rfl⟩
        have hJ := B4_hit_step_universal hValid h0 hb1B hzB hQ1Er (Finset.mem_powerset.mp hQ2)
          (hSum1.trans (Finset.mem_filter.mp h2In).2.symm) hz
        have hLe : Q1.card ≤ Q2.card := h1Min (Q2, _) h2In
        omega
      rw [Finset.eq_of_subset_of_card_le hQ1SubW hWLe] at hSum1
      exact hNoOrder2 _ hb1B (by linear_combination hSum1)
    have hLt := Finset.card_lt_card hStrict
    rw [Finset.card_image_of_injOn hSndInj] at hLt; omega

lemma B7_powerset_sdiff_sub_one_sum {α : Type*} [DecidableEq α] (B : Finset α) (hm : 1 ≤ B.card) :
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

lemma B8_unsplit_subfiber_bound
    (N n R : ℕ) [NeZero N] (hR : R + 5 ≤ n) (A : Finset (ZMod N)) (hValid : ValidFonSet64 N n A) :
    2 ^ (n - 1) ≤ N ∧
    (2 ^ (n - 1) - 1) + (∑ k ∈ Finset.range R, (R - k) * (n - 1).choose k) ≤
      ((n - 1) - R - 1) * (N - 2 ^ (n - 1)) + (∑ j ∈ Finset.range R, (n - 1) * (n - 2).choose j) := by
  set m := n - 1
  obtain ⟨a0, ha0A, hNoOrder2⟩ := B6_exists_involution_free_shift_ge3 hValid (by omega)
  obtain ⟨h0, hVal⟩ := B1_translate_zero hValid ha0A
  set B := (A.map (translateZeroEmb64 a0)).erase 0
  have hBC : B.card = m := by rw [Finset.card_erase_of_mem h0, hVal.1]
  set S_sums : Finset (ZMod N) := B.powerset.image (fun W => ∑ x ∈ W, x)
  have hSC : S_sums.card = 2 ^ m := by
    rw [Finset.card_image_of_injOn (B2_powerset_inj hVal h0), Finset.card_powerset, hBC]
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
    have hC2 := B5_subfiber_filter_cap hVal h0 y R (by rw [hBC]; omega)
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
      have hS := B6_sitjar_s_cap hVal h0 hNoOrder2 W hWB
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
    rw [Finset.sum_image (B2_powerset_inj hVal h0), Finset.sum_image (B2_powerset_inj hVal h0),
        ← hBonusSum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hTightW
  have hRHS_U : (∑ u ∈ U, (AllPairs.filter (fun pb => ev pb = u)).card) ≤
      (m - R - 1) * (N - 2 ^ m) + ∑ u ∈ U, (PltR.filter (fun pb => ev pb = u)).card := by
    have hPt := Finset.sum_le_sum (fun u (_ : u ∈ U) => hSplitFy u)
    rw [Finset.sum_add_distrib, Finset.sum_const, hUC, smul_eq_mul, mul_comm (N - 2 ^ m)] at hPt
    exact hPt
  have hBin := B7_powerset_sdiff_sub_one_sum B (by rw [hBC]; omega)
  have hPA := hPart AllPairs; have hPP := hPart PltR
  rw [hBC] at hBin; rw [hAllC] at hPA; rw [hPltRC] at hPP
  have hm1 : m - 1 = n - 2 := by omega
  rw [hm1] at hPP
  omega

end SubfiberBase64

section ParitySplitEngine

lemma P0_zmod2_natCast_eq_iff (a : ℕ) (r : Fin 2) :
    ((a : ZMod 2) = (r.val : ZMod 2)) ↔ a % 2 = r.val := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt r.isLt] at hv
    exact hv
  · intro h
    apply ZMod.val_injective 2
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt r.isLt]
    exact h

lemma P1_par2_ev (q : ℕ) (P : Finset (ZMod (2 * q))) (b : ZMod (2 * q)) :
    par2 q ((∑ x ∈ P, x) + (2 : ZMod (2 * q)) * b) = par2 q (∑ x ∈ P, x) := by
  rw [map_add, map_mul, map_ofNat]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, add_zero]

lemma P2_univ_fiber_card (q : ℕ) [NeZero (2 * q)] (r : Fin 2) :
    ((Finset.univ : Finset (ZMod (2 * q))).filter (fun u => par2 q u = (r.val : ZMod 2))).card = q := by
  have h2q : 2 * q ≠ 0 := NeZero.ne (2 * q)
  have hqPos : 0 < q := by omega
  let f : ℕ → ZMod (2 * q) := fun j => ((2 * j + r.val : ℕ) : ZMod (2 * q))
  have hInj : Set.InjOn f ↑(Finset.range q) := by
    intro j1 hj1 j2 hj2 hEq
    have h1 : j1 < q := Finset.mem_range.mp hj1
    have h2 : j2 < q := Finset.mem_range.mp hj2
    have hv := congrArg ZMod.val hEq
    dsimp only [f] at hv
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have hImg : (Finset.range q).image f =
      (Finset.univ : Finset (ZMod (2 * q))).filter (fun u => par2 q u = (r.val : ZMod 2)) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, _, rfl⟩
      dsimp only [f]
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, zero_add]
    · intro hPar
      refine ⟨u.val / 2, ?_, ?_⟩
      · have hLt : u.val < 2 * q := ZMod.val_lt u
        omega
      · have huPar : (u.val : ZMod 2) = (r.val : ZMod 2) := by
          have huCast : ((u.val : ℕ) : ZMod (2 * q)) = u := ZMod.natCast_zmod_val u
          rw [← huCast, map_natCast] at hPar
          exact hPar
        have hMod : u.val % 2 = r.val := (P0_zmod2_natCast_eq_iff u.val r).mp huPar
        have hDiv : 2 * (u.val / 2) + r.val = u.val := by omega
        dsimp only [f]
        rw [hDiv, ZMod.natCast_zmod_val]
  rw [← hImg, Finset.card_image_of_injOn hInj, Finset.card_range]

lemma P3_powerset_parity_weighted_sum {q : ℕ} (S : Finset (ZMod (2 * q)))
    (r : Fin 2) (g : ℕ → ℕ) :
    (∑ W ∈ S.powerset.filter (fun W => par2 q (∑ x ∈ W, x) = (r.val : ZMod 2)), g W.card) =
    parBinomSum (S.filter (fun x => par2 q x = 0)).card
                (S.filter (fun x => par2 q x = 1)).card r.val g := by
  set S0 := S.filter (fun x => par2 q x = 0)
  set S1 := S.filter (fun x => par2 q x = 1)
  have hDisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    have e0 := (Finset.mem_filter.mp h0).2
    have e1 := (Finset.mem_filter.mp h1).2
    rw [e0] at e1
    exact (by decide : (0 : ZMod 2) ≠ 1) e1
  have hUnion : S0 ∪ S1 = S := by
    ext x
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have h2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
      rcases h2 (par2 q x) with h0 | h1
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, h1⟩
  have hSumPar : ∀ W0 W1 : Finset (ZMod (2 * q)),
      W0 ⊆ S0 → W1 ⊆ S1 →
      par2 q (∑ x ∈ W0 ∪ W1, x) = (W1.card : ZMod 2) := by
    intro W0 W1 hW0 hW1
    have hDW : Disjoint W0 W1 := Disjoint.mono hW0 hW1 hDisj
    rw [Finset.sum_union hDW, map_add, map_sum, map_sum]
    have hZ : (∑ x ∈ W0, par2 q x) = 0 :=
      Finset.sum_eq_zero (fun x hx => (Finset.mem_filter.mp (hW0 hx)).2)
    have hO : (∑ x ∈ W1, par2 q x) = (W1.card : ZMod 2) := by
      rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp (hW1 hx)).2),
          Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hZ, hO, zero_add]
  have hBij :
      (∑ W ∈ S.powerset.filter (fun W => par2 q (∑ x ∈ W, x) = (r.val : ZMod 2)), g W.card) =
      ∑ p ∈ S0.powerset ×ˢ (S1.powerset.filter (fun W1 => W1.card % 2 = r.val)),
        g (p.1.card + p.2.card) := by
    symm
    refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro ⟨W0, W1⟩ hp
      rcases Finset.mem_product.mp hp with ⟨h0, h1⟩
      rcases Finset.mem_filter.mp h1 with ⟨h1P, hMod⟩
      have hW0 : W0 ⊆ S0 := Finset.mem_powerset.mp h0
      have hW1 : W1 ⊆ S1 := Finset.mem_powerset.mp h1P
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · rw [← hUnion]; exact Finset.union_subset_union hW0 hW1
      · rw [hSumPar W0 W1 hW0 hW1]
        exact (P0_zmod2_natCast_eq_iff W1.card r).mpr hMod
    · intro ⟨W0, W1⟩ hp ⟨U0, U1⟩ hq hEq
      dsimp only at hEq
      have hW0 : W0 ⊆ S0 := Finset.mem_powerset.mp (Finset.mem_product.mp hp).1
      have hW1 : W1 ⊆ S1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
      have hU0 : U0 ⊆ S0 := Finset.mem_powerset.mp (Finset.mem_product.mp hq).1
      have hU1 : U1 ⊆ S1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).1
      have e0 : W0 = U0 := by
        ext x
        have hx : x ∈ W0 ∪ W1 ↔ x ∈ U0 ∪ U1 := by rw [hEq]
        simp only [Finset.mem_union] at hx
        constructor
        · intro h
          rcases hx.mp (Or.inl h) with h' | h'
          · exact h'
          · exact False.elim (Finset.disjoint_left.mp hDisj (hW0 h) (hU1 h'))
        · intro h
          rcases hx.mpr (Or.inl h) with h' | h'
          · exact h'
          · exact False.elim (Finset.disjoint_left.mp hDisj (hU0 h) (hW1 h'))
      have e1 : W1 = U1 := by
        ext x
        have hx : x ∈ W0 ∪ W1 ↔ x ∈ U0 ∪ U1 := by rw [hEq]
        simp only [Finset.mem_union] at hx
        constructor
        · intro h
          rcases hx.mp (Or.inr h) with h' | h'
          · exact False.elim (Finset.disjoint_left.mp hDisj (hU0 h') (hW1 h))
          · exact h'
        · intro h
          rcases hx.mpr (Or.inr h) with h' | h'
          · exact False.elim (Finset.disjoint_left.mp hDisj (hW0 h') (hU1 h))
          · exact h'
      exact Prod.ext e0 e1
    · intro W hW
      rcases Finset.mem_filter.mp hW with ⟨hWP, hPar⟩
      have hWS : W ⊆ S := Finset.mem_powerset.mp hWP
      refine ⟨(W ∩ S0, W ∩ S1), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩⟩, ?_⟩
      · have hWUn : (W ∩ S0) ∪ (W ∩ S1) = W := by
          rw [← Finset.inter_union_distrib_left, hUnion, Finset.inter_eq_left.mpr hWS]
        have hP := hSumPar (W ∩ S0) (W ∩ S1) Finset.inter_subset_right Finset.inter_subset_right
        rw [hWUn, hPar] at hP
        exact (P0_zmod2_natCast_eq_iff (W ∩ S1).card r).mp hP.symm
      · dsimp only
        rw [← Finset.inter_union_distrib_left, hUnion, Finset.inter_eq_left.mpr hWS]
    · intro ⟨W0, W1⟩ hp
      have hW0 : W0 ⊆ S0 := Finset.mem_powerset.mp (Finset.mem_product.mp hp).1
      have hW1 : W1 ⊆ S1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
      rw [Finset.card_union_of_disjoint (Disjoint.mono hW0 hW1 hDisj)]
  rw [hBij, Finset.sum_product_right]
  have hPowDecomp : ∀ (T : Finset (ZMod (2 * q))) (h : Finset (ZMod (2 * q)) → ℕ),
      (∑ W ∈ T.powerset, h W) = ∑ j ∈ Finset.range (T.card + 1), ∑ W ∈ T.powersetCard j, h W := by
    intro T h
    have hEq : T.powerset = (Finset.range (T.card + 1)).biUnion (fun j => T.powersetCard j) := by
      ext W; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun hW => ⟨W.card, Nat.lt_succ_of_le (Finset.card_le_card hW), hW, rfl⟩,
             fun ⟨_, _, hW, _⟩ => hW⟩
    rw [hEq, Finset.sum_biUnion]
    intro j1 _ j2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro W h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [Finset.sum_filter, hPowDecomp S1]
  unfold parBinomSum
  refine Finset.sum_congr rfl (fun j1 _ => ?_)
  by_cases hj1 : j1 % 2 = r.val
  · simp only [hj1, ↓reduceIte]
    have hInner : ∀ W1 ∈ S1.powersetCard j1,
        (if W1.card % 2 = r.val then ∑ W0 ∈ S0.powerset, g (W0.card + W1.card) else 0) =
        ∑ j0 ∈ Finset.range (S0.card + 1), S0.card.choose j0 * g (j0 + j1) := by
      intro W1 hW1
      have hC1 : W1.card = j1 := (Finset.mem_powersetCard.mp hW1).2
      simp only [hC1, hj1, ↓reduceIte]
      rw [hPowDecomp S0]
      refine Finset.sum_congr rfl (fun j0 _ => ?_)
      rw [Finset.sum_congr rfl (fun W0 hW0 => by rw [(Finset.mem_powersetCard.mp hW0).2]),
          Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    rw [Finset.sum_congr rfl hInner, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
        Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j0 _ => ?_)
    ring
  · simp only [hj1, ↓reduceIte]
    exact Finset.sum_eq_zero (fun W1 hW1 => by simp only [(Finset.mem_powersetCard.mp hW1).2, hj1, ↓reduceIte])

/-- **Master Parity-Split Sub-Fiber Conservation Theorem (`N = 2 * q`, `R + 5 ≤ n`):**
    For EVERY valid `n`-element Fonollosa set `A ⊆ ZMod (2 * q)`, there exists a parity split
    `k1 ≤ n - 1` such that BOTH mod-2 fibers (`r = 0` and `r = 1`) simultaneously satisfy the
    exact parity-restricted Sub-Fiber Filter inequality inside a fiber of size `q`! -/
theorem parity_split_subfiber_r_layer_bound
    (q n R : ℕ) [NeZero (2 * q)] (hR : R + 5 ≤ n)
    (A : Finset (ZMod (2 * q))) (hValid : ValidFonSet64 (2 * q) n A) :
    let m := n - 1
    ∃ k1 ≤ m, ∀ r : Fin 2,
      sCardPar m k1 r.val ≤ q ∧
      allPairsPar m k1 r.val + bonusPar m R k1 r.val ≤
        sdiffSub1Par m k1 r.val + (m - R - 1) * (q - sCardPar m k1 r.val) + pltRPar m R k1 r.val := by
  intro m
  obtain ⟨a0, ha0A, hNoOrder2⟩ := B6_exists_involution_free_shift_ge3 hValid (by omega)
  obtain ⟨h0, hVal⟩ := B1_translate_zero hValid ha0A
  set B := (A.map (translateZeroEmb64 a0)).erase 0
  have hBC : B.card = m := by rw [Finset.card_erase_of_mem h0, hVal.1]
  set B0 := B.filter (fun x => par2 q x = 0)
  set B1 := B.filter (fun x => par2 q x = 1)
  have hBDisj : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]; intro x h0' h1'
    have e0 := (Finset.mem_filter.mp h0').2; have e1 := (Finset.mem_filter.mp h1').2
    rw [e0] at e1; exact (by decide : (0 : ZMod 2) ≠ 1) e1
  have hBUnion : B0 ∪ B1 = B := by
    ext x; simp only [B0, B1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have h2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
      rcases h2 (par2 q x) with h0' | h1'
      · exact Or.inl ⟨h, h0'⟩
      · exact Or.inr ⟨h, h1'⟩
  have hB01C : B0.card + B1.card = m := by
    rw [← Finset.card_union_of_disjoint hBDisj, hBUnion, hBC]
  have hB1Le : B1.card ≤ m := by omega
  have hB0Eq : B0.card = m - B1.card := by omega
  refine ⟨B1.card, hB1Le, fun r => ?_⟩
  set AllPairs := B.biUnion (fun b => ((B.erase b).powerset).image (fun P => (P, b)))
  let ev : Finset (ZMod (2 * q)) × ZMod (2 * q) → ZMod (2 * q) :=
    fun pb => (∑ x ∈ pb.1, x) + (2 : ZMod (2 * q)) * pb.2
  set Univ_r : Finset (ZMod (2 * q)) := Finset.univ.filter (fun u => par2 q u = (r.val : ZMod 2))
  have hUnivC : Univ_r.card = q := P2_univ_fiber_card q r
  set P_r : Finset (Finset (ZMod (2 * q))) :=
    B.powerset.filter (fun W => par2 q (∑ x ∈ W, x) = (r.val : ZMod 2))
  set S_r : Finset (ZMod (2 * q)) := P_r.image (fun W => ∑ x ∈ W, x)
  have hSrSub : S_r ⊆ Univ_r := fun u hu => by
    rcases Finset.mem_image.mp hu with ⟨W, hW, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2⟩
  have hInjPr : Set.InjOn (fun W : Finset (ZMod (2 * q)) => ∑ x ∈ W, x) ↑P_r :=
    (B2_powerset_inj hVal h0).mono (Finset.filter_subset _ _)
  have hPrCard : P_r.card = sCardPar m B1.card r.val := by
    have hS := P3_powerset_parity_weighted_sum B r (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hS
    rw [hS]; unfold sCardPar; rw [← hB0Eq]
  have hSrCard : S_r.card = sCardPar m B1.card r.val := by
    rw [Finset.card_image_of_injOn hInjPr, hPrCard]
  have hSrLeQ : sCardPar m B1.card r.val ≤ q := by
    rw [← hSrCard]
    exact (Finset.card_le_card hSrSub).trans (le_of_eq hUnivC)
  refine ⟨hSrLeQ, ?_⟩
  set U_r : Finset (ZMod (2 * q)) := Univ_r \ S_r
  have hUrCard : U_r.card = q - sCardPar m B1.card r.val := by
    have hC : S_r.card + U_r.card = Univ_r.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSrSub]
    rw [hSrCard, hUnivC] at hC; omega
  set AllPairs_r := AllPairs.filter (fun pb => par2 q (ev pb) = (r.val : ZMod 2))
  set PltR := AllPairs.filter (fun pb => pb.1.card < R)
  set PltR_r := PltR.filter (fun pb => par2 q (ev pb) = (r.val : ZMod 2))
  have hPart_r : ∀ T : Finset (Finset (ZMod (2 * q)) × ZMod (2 * q)),
      (T.filter (fun pb => par2 q (ev pb) = (r.val : ZMod 2))).card =
      (∑ u ∈ S_r, (T.filter (fun pb => ev pb = u)).card) +
      (∑ u ∈ U_r, (T.filter (fun pb => ev pb = u)).card) := fun T => by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSrSub]
    have hOne : ∀ pb ∈ T.filter (fun pb => par2 q (ev pb) = (r.val : ZMod 2)),
        (∑ u ∈ Univ_r, if ev pb = u then (1 : ℕ) else 0) = 1 := fun pb hpb => by
      rw [← Finset.card_filter]
      have hEvIn : ev pb ∈ Univ_r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpb).2⟩
      have hS : Univ_r.filter (fun u => ev pb = u) = {ev pb} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨h ▸ hEvIn, h.symm⟩⟩
      rw [hS, Finset.card_singleton]
    have hSwap : (T.filter (fun pb => par2 q (ev pb) = (r.val : ZMod 2))).card =
        ∑ u ∈ Univ_r, ((T.filter (fun pb => par2 q (ev pb) = (r.val : ZMod 2))).filter (fun pb => ev pb = u)).card := by
      calc (T.filter (fun pb => par2 q (ev pb) = (r.val : ZMod 2))).card
          = ∑ pb ∈ T.filter (fun pb => par2 q (ev pb) = (r.val : ZMod 2)),
              ∑ u ∈ Univ_r, (if ev pb = u then (1 : ℕ) else 0) := by
              rw [Finset.sum_congr rfl hOne]; simp
        _ = ∑ u ∈ Univ_r,
              ((T.filter (fun pb => par2 q (ev pb) = (r.val : ZMod 2))).filter (fun pb => ev pb = u)).card := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => (Finset.card_filter _ _).symm)
    rw [hSwap]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have huPar : par2 q u = (r.val : ZMod 2) := (Finset.mem_filter.mp hu).2
    congr 1; ext pb; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hT, _⟩, hE⟩ => ⟨hT, hE⟩, fun ⟨hT, hE⟩ => ⟨⟨hT, hE ▸ huPar⟩, hE⟩⟩
  have hPairWtSum : ∀ (g : ℕ → ℕ),
      (∑ pb ∈ AllPairs_r, g pb.1.card) =
      (m - B1.card) * parBinomSum (m - B1.card - 1) B1.card r.val g +
      B1.card * parBinomSum (m - B1.card) (B1.card - 1) r.val g := fun g => by
    have hDecomp : AllPairs_r =
        B.biUnion (fun b => (((B.erase b).powerset.filter
          (fun P => par2 q (∑ x ∈ P, x) = (r.val : ZMod 2))).image (fun P => (P, b)))) := by
      ext ⟨P, b⟩
      simp only [AllPairs_r, AllPairs, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_powerset]
      constructor
      · rintro ⟨⟨b0, hb0, Q, hQ, hE⟩, hP⟩
        rcases Prod.mk.inj hE with ⟨rfl, rfl⟩
        rw [show ev (Q, b0) = (∑ x ∈ Q, x) + (2 : ZMod (2 * q)) * b0 from rfl, P1_par2_ev] at hP
        exact ⟨b0, hb0, Q, ⟨hQ, hP⟩, rfl⟩
      · rintro ⟨b0, hb0, Q, ⟨hQ, hP⟩, hE⟩
        rcases Prod.mk.inj hE with ⟨rfl, rfl⟩
        refine ⟨⟨b0, hb0, Q, hQ, rfl⟩, ?_⟩
        rw [show ev (Q, b0) = (∑ x ∈ Q, x) + (2 : ZMod (2 * q)) * b0 from rfl, P1_par2_ev]
        exact hP
    rw [hDecomp, Finset.sum_biUnion]
    · have hPerB : ∀ b ∈ B,
          (∑ pb ∈ ((B.erase b).powerset.filter (fun P => par2 q (∑ x ∈ P, x) = (r.val : ZMod 2))).image
              (fun P => (P, b)), g pb.1.card) =
          parBinomSum ((B.erase b).filter (fun x => par2 q x = 0)).card
                      ((B.erase b).filter (fun x => par2 q x = 1)).card r.val g := by
        intro b _
        rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
        exact P3_powerset_parity_weighted_sum (B.erase b) r g
      have hSumSplit :
          (∑ b ∈ B, parBinomSum ((B.erase b).filter (fun x => par2 q x = 0)).card
                                ((B.erase b).filter (fun x => par2 q x = 1)).card r.val g) =
          (∑ b ∈ B0, parBinomSum ((B.erase b).filter (fun x => par2 q x = 0)).card
                                 ((B.erase b).filter (fun x => par2 q x = 1)).card r.val g) +
          (∑ b ∈ B1, parBinomSum ((B.erase b).filter (fun x => par2 q x = 0)).card
                                 ((B.erase b).filter (fun x => par2 q x = 1)).card r.val g) := by
        rw [← Finset.sum_union hBDisj, hBUnion]
      rw [Finset.sum_congr rfl hPerB, hSumSplit]
      have hOnB0 : ∀ b ∈ B0,
          parBinomSum ((B.erase b).filter (fun x => par2 q x = 0)).card
                      ((B.erase b).filter (fun x => par2 q x = 1)).card r.val g =
          parBinomSum (m - B1.card - 1) B1.card r.val g := by
        intro b hb0
        have hbPar0 : par2 q b = 0 := (Finset.mem_filter.mp hb0).2
        have hF0 : (B.erase b).filter (fun x => par2 q x = 0) = B0.erase b := by
          ext x; simp only [B0, Finset.mem_filter, Finset.mem_erase]; tauto
        have hF1 : (B.erase b).filter (fun x => par2 q x = 1) = B1 := by
          ext x; simp only [B1, Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hB⟩, h1⟩ => ⟨hB, h1⟩, fun ⟨hB, h1⟩ => ⟨⟨fun hx => by rw [hx, hbPar0] at h1; exact (by decide : (0 : ZMod 2) ≠ 1) h1, hB⟩, h1⟩⟩
        rw [hF0, hF1, Finset.card_erase_of_mem hb0, hB0Eq]
      have hOnB1 : ∀ b ∈ B1,
          parBinomSum ((B.erase b).filter (fun x => par2 q x = 0)).card
                      ((B.erase b).filter (fun x => par2 q x = 1)).card r.val g =
          parBinomSum (m - B1.card) (B1.card - 1) r.val g := by
        intro b hb1
        have hbPar1 : par2 q b = 1 := (Finset.mem_filter.mp hb1).2
        have hF0 : (B.erase b).filter (fun x => par2 q x = 0) = B0 := by
          ext x; simp only [B0, Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hB⟩, h0'⟩ => ⟨hB, h0'⟩, fun ⟨hB, h0'⟩ => ⟨⟨fun hx => by rw [hx, hbPar1] at h0'; exact (by decide : (1 : ZMod 2) ≠ 0) h0', hB⟩, h0'⟩⟩
        have hF1 : (B.erase b).filter (fun x => par2 q x = 1) = B1.erase b := by
          ext x; simp only [B1, Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hF0, hF1, Finset.card_erase_of_mem hb1, hB0Eq]
      rw [Finset.sum_congr rfl hOnB0, Finset.sum_congr rfl hOnB1,
          Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hB0Eq]
    · intro b1 _ b2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro _ a b
      rcases Finset.mem_image.mp a with ⟨_, _, ea⟩; rcases Finset.mem_image.mp b with ⟨_, _, eb⟩
      exact hne ((Prod.mk.inj ea).2.trans (Prod.mk.inj eb).2.symm)
  have hAllPairs_r_C : AllPairs_r.card = allPairsPar m B1.card r.val := by
    have h1 := hPairWtSum (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
    exact h1
  have hPltR_r_C : PltR_r.card = pltRPar m R B1.card r.val := by
    have h1 := hPairWtSum (fun w => if w < R then 1 else 0)
    have hEq : PltR_r = AllPairs_r.filter (fun pb => pb.1.card < R) := by
      ext pb; simp only [PltR_r, PltR, AllPairs_r, Finset.mem_filter]; tauto
    rw [hEq, Finset.card_filter]
    exact h1
  have hSplitFy : ∀ y : ZMod (2 * q),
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
    have hC2 := B5_subfiber_filter_cap hVal h0 y R (by rw [hBC]; dsimp only [m]; omega)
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
      have hS := B6_sitjar_s_cap hVal h0 hNoOrder2 W hWB
      change (AllPairs.filter (fun pb => ev pb = ∑ x ∈ W, x)).card ≤ (B \ W).card - 1 at hS
      omega
  have hBonus_r : (∑ W ∈ P_r, (if W.card < R then R - W.card else 0)) = bonusPar m R B1.card r.val := by
    have hP := P3_powerset_parity_weighted_sum B r (fun w => if w < R then R - w else 0)
    rw [hP]; unfold bonusPar; rw [← hB0Eq]
  have hSdiff_r : (∑ W ∈ P_r, ((B \ W).card - 1)) = sdiffSub1Par m B1.card r.val := by
    have hEqC : ∀ W ∈ P_r, (B \ W).card - 1 = (m - W.card) - 1 := fun W hW => by
      have hWB := Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1
      have := Finset.card_sdiff_add_card_inter B W
      rw [Finset.inter_eq_right.mpr hWB, hBC] at this; omega
    rw [Finset.sum_congr rfl hEqC]
    have hP := P3_powerset_parity_weighted_sum B r (fun w => (m - w) - 1)
    rw [hP]; unfold sdiffSub1Par; rw [← hB0Eq]
  have hLHS_S : (∑ u ∈ S_r, (AllPairs.filter (fun pb => ev pb = u)).card) + bonusPar m R B1.card r.val ≤
      sdiffSub1Par m B1.card r.val + ∑ u ∈ S_r, (PltR.filter (fun pb => ev pb = u)).card := by
    rw [Finset.sum_image hInjPr, Finset.sum_image hInjPr, ← hBonus_r, ← hSdiff_r,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hTightW
  have hRHS_U : (∑ u ∈ U_r, (AllPairs.filter (fun pb => ev pb = u)).card) ≤
      (m - R - 1) * (q - sCardPar m B1.card r.val) + ∑ u ∈ U_r, (PltR.filter (fun pb => ev pb = u)).card := by
    have hPt := Finset.sum_le_sum (fun u (_ : u ∈ U_r) => hSplitFy u)
    rw [Finset.sum_add_distrib, Finset.sum_const, hUrCard, smul_eq_mul, mul_comm (q - sCardPar m B1.card r.val)] at hPt
    exact hPt
  have hPA := hPart_r AllPairs
  have hPP := hPart_r PltR
  change AllPairs_r.card = _ at hPA
  change PltR_r.card = _ at hPP
  rw [hAllPairs_r_C] at hPA
  rw [hPltR_r_C] at hPP
  omega

lemma P4_check_killed_sound (m R qTest : ℕ)
    (hCheck : checkAllParitySplitsKilled m R qTest = true)
    (q : ℕ) (hqLe : q ≤ qTest) (k1 : ℕ) (hk1 : k1 ≤ m)
    (hBound : ∀ r : Fin 2,
      sCardPar m k1 r.val ≤ q ∧
      allPairsPar m k1 r.val + bonusPar m R k1 r.val ≤
        sdiffSub1Par m k1 r.val + (m - R - 1) * (q - sCardPar m k1 r.val) + pltRPar m R k1 r.val) :
    False := by
  unfold checkAllParitySplitsKilled at hCheck
  have hk1Mem : k1 ∈ List.range (m + 1) := List.mem_range.mpr (by omega)
  have hKill := List.all_eq_true.mp hCheck k1 hk1Mem
  rw [Bool.or_eq_true] at hKill
  have hOne : ∀ r : Fin 2, fiberKills m R qTest k1 r.val = true → False := by
    intro r hKr
    obtain ⟨hS, hI⟩ := hBound r
    unfold fiberKills at hKr
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hKr
    rcases hKr with hGt | hIneq
    · omega
    · have hMono : (m - R - 1) * (q - sCardPar m k1 r.val) ≤ (m - R - 1) * (qTest - sCardPar m k1 r.val) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  rcases hKill with h0 | h1
  · exact hOne ⟨0, by decide⟩ h0
  · exact hOne ⟨1, by decide⟩ h1

end ParitySplitEngine

/-- Kernel-checked all-11-split refutation for `n = 11, R = 2, N = 2 * 579 = 1,158` (`0` `native_decide`!). -/
lemma check_n11_q579_killed : checkAllParitySplitsKilled 10 2 579 = true := by decide

/-- Even-modulus `N_min(11)` bound: NO valid `11`-element Fonollosa set exists in `ZMod (2 * q)` for `q ≤ 579`! -/
theorem even_n11_ge_1160
    (q : ℕ) [NeZero (2 * q)] (A : Finset (ZMod (2 * q))) (hValid : ValidFonSet64 (2 * q) 11 A) :
    580 ≤ q := by
  by_contra hLt
  obtain ⟨k1, hk1, hBound⟩ := parity_split_subfiber_r_layer_bound q 11 2 (by decide) A hValid
  exact P4_check_killed_sound 10 2 579 check_n11_q579_killed q (by omega) k1 hk1 hBound

/-- **WORLD RECORD (`#64`): Unconditional `N_min(11) >= 1,159`** (ALL even & odd `N`, `+32` beyond Sitjar `1,127`,
    breaking Wave 39's claimed `1,158` single-doubling `G_2` ceiling!). -/
theorem parity_split_n11_ge_1159
    (N : ℕ) [NeZero N] (A : Finset (ZMod N)) (hValid : ValidFonSet64 N 11 A) :
    1159 ≤ N := by
  obtain ⟨hP, hI⟩ := B8_unsplit_subfiber_bound N 11 2 (by decide) A hValid
  rw [show (∑ k ∈ Finset.range 2, (2 - k) * (10 : ℕ).choose k) = 12 by decide,
      show (∑ j ∈ Finset.range 2, 10 * (9 : ℕ).choose j) = 100 by decide] at hI
  have h1158 : 1158 ≤ N := by norm_num at hP hI; omega
  by_cases hEq : N = 1158
  · subst hEq
    have hQ := even_n11_ge_1160 579 A hValid
    omega
  · omega

/-- Kernel-checked all-15-split refutation for `n = 15, R = 3, N = 2 * 8953 = 17,906` (`0` `native_decide`!). -/
lemma check_n15_q8953_killed : checkAllParitySplitsKilled 14 3 8953 = true := by decide

/-- Even-modulus `N_min(15)` bound: NO valid `15`-element Fonollosa set exists in `ZMod (2 * q)` for `q ≤ 8,953`! -/
theorem even_n15_ge_17908
    (q : ℕ) [NeZero (2 * q)] (A : Finset (ZMod (2 * q))) (hValid : ValidFonSet64 (2 * q) 15 A) :
    8954 ≤ q := by
  by_contra hLt
  obtain ⟨k1, hk1, hBound⟩ := parity_split_subfiber_r_layer_bound q 15 3 (by decide) A hValid
  exact P4_check_killed_sound 14 3 8953 check_n15_q8953_killed q (by omega) k1 hk1 hBound

/-- **WORLD RECORD (`#64B`): Unconditional `N_min(15) >= 17,907`** (ALL even & odd `N`, `+352` beyond Sitjar `17,555`!). -/
theorem parity_split_n15_ge_17907
    (N : ℕ) [NeZero N] (A : Finset (ZMod N)) (hValid : ValidFonSet64 N 15 A) :
    17907 ≤ N := by
  obtain ⟨hP, hI⟩ := B8_unsplit_subfiber_bound N 15 3 (by decide) A hValid
  rw [show (∑ k ∈ Finset.range 3, (3 - k) * (14 : ℕ).choose k) = 122 by decide,
      show (∑ j ∈ Finset.range 3, 14 * (13 : ℕ).choose j) = 1288 by decide] at hI
  have h17906 : 17906 ≤ N := by norm_num at hP hI; omega
  by_cases hEq : N = 17906
  · subst hEq
    have hQ := even_n15_ge_17908 8953 A hValid
    omega
  · omega

/-- Mandatory Sharpness Mutant (`M64`):
    Proves that unsplit `#57` ADMITS `N = 1,158` (`1023 + 12 = 1035 ≤ 1038 = 7 * (1158 - 1024) + 100`),
    whereas our mod-2 odd-fiber split (`r = 1`) STRICTLY REFUTES `q = 579` even at the hardest split
    `k1 = 5` (`allPairsPar 10 5 1 + bonusPar 10 2 5 1 = 2565 > 2563`)! -/
theorem mutant_M64_unsplit_g2_admits_1158_while_odd_fiber_kills_579 :
    ((2 ^ 10 - 1) + 12 ≤ 7 * (1158 - 2 ^ 10) + 100) ∧
    ¬ (allPairsPar 10 5 1 + bonusPar 10 2 5 1 ≤
        sdiffSub1Par 10 5 1 + 7 * (579 - sCardPar 10 5 1) + pltRPar 10 2 5 1) := by
  exact ⟨by decide, by decide⟩

#print axioms parity_split_subfiber_r_layer_bound
#print axioms even_n11_ge_1160
#print axioms parity_split_n11_ge_1159
#print axioms even_n15_ge_17908
#print axioms parity_split_n15_ge_17907
#print axioms mutant_M64_unsplit_g2_admits_1158_while_odd_fiber_kills_579
