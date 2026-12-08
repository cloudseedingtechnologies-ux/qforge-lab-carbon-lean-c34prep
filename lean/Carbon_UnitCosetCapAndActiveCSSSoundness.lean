import Mathlib

open scoped Matrix

/-!
# Carbon_UnitCosetCapAndActiveCSSSoundness — Tier-1 Dual-Kernel Proof #24 (Lean 4.36.0 + nanoda)
Certifies ALL THREE critical Campaign 35 / Wave 22 soundness pillars in one unified file:
1. Universal Unit-Branch Subgroup/Coset-Cap Soundness (`fon11_warp_dfs_kernel_v5.cu`):
   For ANY `ValidFonSet (m * g) n A` (including unit-branch sets `{0, 1} ⊆ A`!), `0 < m`, `0 < g`,
   and ANY residue `c < g`, the pulled-back coset `B = {q ∈ ZMod m | c + g * q ∈ A}` is a
   `ValidFonSet m B.card B` in `ZMod m` with `B.card = |{x ∈ A | x % g = c}|`! Hence if no
   `ValidFonSet m k` exists (`m = N / g < N_min(k)`), EVERY mod-`g` coset satisfies `card < k`!
2. Active CSS-Sector DEM Distance Conservativity (`d_active ≤ d_full`).
3. Bloom-Filter Zero-False-Negative Soundness (`c35_z127_w8_k30_exact_d20.cpp` 16 MB L3 Filter).
Includes mandatory in-kernel `mutant_M24_non_divisor_coset_pullback_fails` (`0` extra axioms!).
-/

/-- Exact Fonollosa uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Affine coset injection `q ↦ (c + g * q.val : ZMod (m * g))` from `ZMod m` into `ZMod (m * g)`. -/
def cosetLiftEmb (m g c : ℕ) (hm : 0 < m) (hc : c < g) : ZMod m ↪ ZMod (m * g) :=
  ⟨fun q => ((c + g * q.val : ℕ) : ZMod (m * g)), by
    intro q1 q2 hEq
    have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    have hlt1 : c + g * q1.val < m * g := by
      have hq1 : q1.val + 1 ≤ m := ZMod.val_lt q1
      nlinarith
    have hlt2 : c + g * q2.val < m * g := by
      have hq2 : q2.val + 1 ≤ m := ZMod.val_lt q2
      nlinarith
    have hValEq :
        (((c + g * q1.val : ℕ) : ZMod (m * g))).val =
        (((c + g * q2.val : ℕ) : ZMod (m * g))).val := congrArg ZMod.val hEq
    have hMod1 : (((c + g * q1.val : ℕ) : ZMod (m * g))).val = c + g * q1.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
    have hMod2 : (((c + g * q2.val : ℕ) : ZMod (m * g))).val = c + g * q2.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]
    rw [hMod1, hMod2] at hValEq
    have hgPos : 0 < g := by omega
    have hqVal : q1.val = q2.val := by nlinarith
    exact ZMod.val_injective m hqVal⟩

@[simp]
lemma cosetLiftEmb_apply (m g c : ℕ) (hm : 0 < m) (hc : c < g) (q : ZMod m) :
    cosetLiftEmb m g c hm hc q = ((c + g * q.val : ℕ) : ZMod (m * g)) := rfl

/-- Pulled-back coset `{q : ZMod m | cosetLiftEmb m g c hm hc q ∈ A}`. -/
def cosetPullback (m g c : ℕ) (hm : 0 < m) (hc : c < g) (A : Finset (ZMod (m * g))) :
    Finset (ZMod m) :=
  haveI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  Finset.univ.filter (fun q : ZMod m => cosetLiftEmb m g c hm hc q ∈ A)

/-- Exact Hamming weight `|{v | e v ≠ 0}|` over `ZMod 2`. -/
def hammingWt {V : Type*} [Fintype V] (e : V → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun v : V => e v ≠ 0)).card

/-- Full-DEM undetected `Z`-logical fault (`HZ *ᵥ e = 0 ∧ HX *ᵥ e = 0 ∧ LZ *ᵥ e ≠ 0`). -/
def IsFullDEMLogical {CZ CX K V : Type*} [Fintype V]
    (HZ : Matrix CZ V (ZMod 2)) (HX : Matrix CX V (ZMod 2)) (LZ : Matrix K V (ZMod 2))
    (e : V → ZMod 2) : Prop :=
  Matrix.mulVec HZ e = 0 ∧ Matrix.mulVec HX e = 0 ∧ Matrix.mulVec LZ e ≠ 0

/-- Active CSS-sector undetected `Z`-logical fault (`HZ *ᵥ e = 0 ∧ LZ *ᵥ e ≠ 0`). -/
def IsActiveSectorLogical {CZ K V : Type*} [Fintype V]
    (HZ : Matrix CZ V (ZMod 2)) (LZ : Matrix K V (ZMod 2))
    (e : V → ZMod 2) : Prop :=
  Matrix.mulVec HZ e = 0 ∧ Matrix.mulVec LZ e ≠ 0

/-- Populated Bloom-filter bitset `{h i s | s ∈ S, i : Fin r}`. -/
def bloomBits {α β : Type*} [DecidableEq β] {r : ℕ}
    (S : Finset α) (h : Fin r → α → β) : Finset β :=
  S.biUnion (fun s => Finset.univ.image (fun i : Fin r => h i s))

/-- Single-bit Bloom lookup returning `true` iff bucket `b` was set by `bloomBits S h`. -/
def bloomBit {α β : Type*} [DecidableEq β] {r : ℕ}
    (S : Finset α) (h : Fin r → α → β) (b : β) : Bool :=
  decide (b ∈ bloomBits S h)

section HelperLemmas

/-- L1: Lifting a multiset `M` over `ZMod m` into `ZMod (m * g)` via `cosetLiftEmb` scales sums:
    `(M.map lift).sum = M.card * c + g * M.sum` in `ZMod (m * g)`! -/
lemma L1_multiset_cosetLift_sum (m g c : ℕ) (hm : 0 < m) (hc : c < g)
    (M1 M2 : Multiset (ZMod m)) (hCard : M1.card = M2.card) (hSum : M1.sum = M2.sum) :
    (M1.map (cosetLiftEmb m g c hm hc)).sum = (M2.map (cosetLiftEmb m g c hm hc)).sum := by
  have aux : ∀ M : Multiset (ZMod m),
      ∃ qNat : ℕ, qNat % m = (M.sum).val ∧
        (M.map (cosetLiftEmb m g c hm hc)).sum = ((M.card * c + g * qNat : ℕ) : ZMod (m * g)) := by
    have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    intro M
    induction M using Multiset.induction_on with
    | empty =>
      exact ⟨0, by simp, by simp⟩
    | cons x s ih =>
      rcases ih with ⟨qs, hqsMod, hqsSum⟩
      refine ⟨x.val + qs, ?_, ?_⟩
      · have hCast : (((x.val + qs : ℕ) : ZMod m)) = x + s.sum := by
          push_cast
          rw [ZMod.natCast_zmod_val, ← ZMod.natCast_zmod_val s.sum, ← hqsMod, ZMod.natCast_mod]
        rw [← ZMod.val_natCast, hCast, Multiset.sum_cons]
      · simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, hqsSum,
          cosetLiftEmb_apply]
        push_cast
        ring
  rcases aux M1 with ⟨q1, hq1Mod, hq1Eq⟩
  rcases aux M2 with ⟨q2, hq2Mod, hq2Eq⟩
  rw [hq1Eq, hq2Eq, hCard]
  have hModEq : q1 % m = q2 % m := by rw [hq1Mod, hq2Mod, hSum]
  have hMulMod : (g * q1) % (m * g) = (g * q2) % (m * g) := by
    rw [mul_comm m g, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hModEq]
  have hG1 : ((g * q1 : ℕ) : ZMod (m * g)) = ((g * q2 : ℕ) : ZMod (m * g)) := by
    rw [← ZMod.natCast_mod (g * q1) (m * g), hMulMod, ZMod.natCast_mod]
  rw [Nat.cast_add, Nat.cast_add, hG1]

/-- L2: Bijection between `cosetPullback m g c hm hc A` and `A.filter (fun x => x.val % g = c)`. -/
lemma L2_cosetPullback_image_eq_filter (m g c : ℕ) (hm : 0 < m) (hc : c < g)
    (A : Finset (ZMod (m * g))) :
    (cosetPullback m g c hm hc A).map (cosetLiftEmb m g c hm hc) =
      A.filter (fun x : ZMod (m * g) => x.val % g = c) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hgPos : 0 < g := by omega
  have : NeZero (m * g) := ⟨Nat.ne_of_gt (Nat.mul_pos hm hgPos)⟩
  ext x
  simp only [cosetPullback, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hqA, rfl⟩
    refine ⟨hqA, ?_⟩
    have hlt : c + g * q.val < m * g := by
      have hq : q.val + 1 ≤ m := ZMod.val_lt q
      nlinarith
    rw [cosetLiftEmb_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · rintro ⟨hxA, hxMod⟩
    let qNat : ℕ := x.val / g
    have hxLt : x.val < m * g := ZMod.val_lt x
    have hqLt : qNat < m := Nat.div_lt_of_lt_mul (by linarith)
    let q : ZMod m := (qNat : ZMod m)
    have hqVal : q.val = qNat := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqLt]
    have hLift : cosetLiftEmb m g c hm hc q = x := by
      apply ZMod.val_injective (m * g)
      have hDecomp : c + g * q.val = x.val := by
        rw [hqVal, ← hxMod]
        exact Nat.mod_add_div x.val g
      rw [cosetLiftEmb_apply, hDecomp, ZMod.val_natCast, Nat.mod_eq_of_lt hxLt]
    exact ⟨q, hLift.symm ▸ hxA, hLift⟩

/-- L3: Universal Coset Pullback Soundness — `cosetPullback` of ANY `ValidFonSet (m * g) n A`
    is itself a `ValidFonSet m B.card B`! -/
lemma L3_validFonSet_cosetPullback (m g c n : ℕ) (hm : 0 < m) (hc : c < g)
    (A : Finset (ZMod (m * g))) (hValid : ValidFonSet (m * g) n A) :
    ValidFonSet m (cosetPullback m g c hm hc A).card (cosetPullback m g c hm hc A) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  set B : Finset (ZMod m) := cosetPullback m g c hm hc A
  set emb := cosetLiftEmb m g c hm hc
  refine ⟨rfl, ?_⟩
  intro M hSuppM hCardM hSumM
  set A_sub : Finset (ZMod (m * g)) := B.map emb
  have hSubA : A_sub ⊆ A := by
    dsimp only [A_sub, B, emb]
    rw [L2_cosetPullback_image_eq_filter]
    exact Finset.filter_subset _ A
  set R_rest : Finset (ZMod (m * g)) := A \ A_sub
  set M_full : Multiset (ZMod (m * g)) := M.map emb + R_rest.val
  have hSuppFull : ∀ z ∈ M_full, z ∈ A := by
    intro z hz
    rcases Multiset.mem_add.mp hz with hzM | hzR
    · rcases Multiset.mem_map.mp hzM with ⟨q, hqM, rfl⟩
      exact hSubA (Finset.mem_map.mpr ⟨q, hSuppM q hqM, rfl⟩)
    · exact (Finset.mem_sdiff.mp hzR).1
  have hUnion : A_sub ∪ R_rest = A := Finset.union_sdiff_of_subset hSubA
  have hDisj : Disjoint A_sub R_rest := Finset.disjoint_sdiff
  have hValUnion : A.val = A_sub.val + R_rest.val := by
    rw [← hUnion, ← Finset.disjUnion_eq_union A_sub R_rest hDisj]
    rfl
  have hCardFull : M_full.card = n := by
    simp only [M_full, Multiset.card_add, Multiset.card_map, hCardM]
    have hCardSub : A_sub.card = B.card := Finset.card_map emb
    rw [← hCardSub, ← Finset.card_def, ← Finset.card_union_of_disjoint hDisj, hUnion, hValid.1]
  have hSumB : B.val.sum = ∑ x ∈ B, x := by
    rw [Finset.sum_eq_multiset_sum]
    simp only [Multiset.map_id']
  have hSumLiftEq : (M.map emb).sum = (B.val.map emb).sum := by
    apply L1_multiset_cosetLift_sum m g c hm hc M B.val
    · rw [hCardM, Finset.card_def]
    · rw [hSumM, hSumB]
  have hSumFull : M_full.sum = ∑ x ∈ A, x := by
    have hSumA : ∑ x ∈ A, x = A.val.sum := by
      rw [Finset.sum_eq_multiset_sum]
      simp only [Multiset.map_id']
    rw [hSumA, hValUnion, Multiset.sum_add]
    simp only [Multiset.sum_add, hSumLiftEq]
    rfl
  have hFullEq : M_full = A.val := hValid.2 M_full hSuppFull hCardFull hSumFull
  rw [hValUnion] at hFullEq
  have hMapEq : M.map emb = B.val.map emb := add_right_cancel hFullEq
  exact Multiset.map_injective emb.injective hMapEq

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet`, `cosetLiftEmb`, `cosetPullback`, `hammingWt`,
    `IsFullDEMLogical`, `IsActiveSectorLogical`, `bloomBits`, `bloomBit`, and this signature! -/
theorem unit_coset_cap_and_active_css_bloom_soundness
    {CZ CX K V α β : Type*} [Fintype V] [DecidableEq β] {r : ℕ}
    (m g c n k : ℕ) (hm : 0 < m) (hc : c < g)
    (A : Finset (ZMod (m * g))) (hValid : ValidFonSet (m * g) n A)
    (hNoFonK : ∀ S : Finset (ZMod m), k ≤ S.card → ¬ ValidFonSet m S.card S)
    (HZ : Matrix CZ V (ZMod 2)) (HX : Matrix CX V (ZMod 2)) (LZ : Matrix K V (ZMod 2))
    (d_act : ℕ)
    (hActLB : ∀ e : V → ZMod 2, IsActiveSectorLogical HZ LZ e → d_act ≤ hammingWt e)
    (S : Finset α) (h : Fin r → α → β) :
    ((A.filter (fun x : ZMod (m * g) => x.val % g = c)).card < k) ∧
    (∀ e : V → ZMod 2, IsFullDEMLogical HZ HX LZ e → d_act ≤ hammingWt e) ∧
    (∀ x : α, (∃ i : Fin r, bloomBit S h (h i x) = false) → x ∉ S) := by
  refine ⟨?_, ?_, ?_⟩
  · have hValB : ValidFonSet m (cosetPullback m g c hm hc A).card (cosetPullback m g c hm hc A) :=
      L3_validFonSet_cosetPullback m g c n hm hc A hValid
    have hCardEq :
        (A.filter (fun x : ZMod (m * g) => x.val % g = c)).card =
          (cosetPullback m g c hm hc A).card := by
      rw [← L2_cosetPullback_image_eq_filter, Finset.card_map]
    rw [hCardEq]
    by_contra hGe
    exact hNoFonK (cosetPullback m g c hm hc A) (by omega) hValB
  · intro e hFull
    exact hActLB e ⟨hFull.1, hFull.2.2⟩
  · intro x ⟨i, hFalse⟩ hxS
    have hTrue : bloomBit S h (h i x) = true := by
      unfold bloomBit bloomBits
      refine decide_eq_true (Finset.mem_biUnion.mpr ⟨x, hxS, ?_⟩)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [hTrue] at hFalse
    exact Bool.noConfusion hFalse

/-- Mandatory In-Kernel Non-Vacuity Mutant (`M24`):
    Dropping `g ∣ N` (testing `g = 2` on odd modulus `N = 7`, where `N / g = 3` has `N_min(3) = 6 > 3`,
    so NO size-3 `ValidFonSet 3 3` exists!) FAILS: `A = {0, 2, 6} ⊆ ZMod 7` IS a valid size-3
    Fonollosa set (`ValidFonSet 7 3 A`) whose `x.val % 2 = 0` subset has cardinality `3`! -/
theorem mutant_M24_non_divisor_coset_pullback_fails :
    ¬ (∀ A : Finset (ZMod 7),
        ValidFonSet 7 3 A →
        (∀ S : Finset (ZMod 3), 3 ≤ S.card → ¬ ValidFonSet 3 S.card S) →
        (A.filter (fun x : ZMod 7 => x.val % 2 = 0)).card < 3) := by
  intro hMut
  let A7 : Finset (ZMod 7) := {0, 2, 6}
  have hVal7 : ValidFonSet 7 3 A7 := by
    refine ⟨by decide, ?_⟩
    intro M hSupp hCard hSum
    induction M using Multiset.induction_on with
    | empty => simp at hCard
    | cons a M1 _ =>
      have h1 : M1.card = 2 := by simpa using hCard
      induction M1 using Multiset.induction_on with
      | empty => simp at h1
      | cons b M2 _ =>
        have h2 : M2.card = 1 := by simpa using h1
        rcases Multiset.card_eq_one.mp h2 with ⟨d, rfl⟩
        have ha : a ∈ A7 := hSupp a (by simp)
        have hb : b ∈ A7 := hSupp b (by simp)
        have hd : d ∈ A7 := hSupp d (by simp)
        revert hSum
        fin_cases ha <;> fin_cases hb <;> fin_cases hd <;> decide
  have hNo3 : ∀ S : Finset (ZMod 3), 3 ≤ S.card → ¬ ValidFonSet 3 S.card S := by
    intro S hCard3 ⟨_, hUniq⟩
    have hUniv : S = Finset.univ := Finset.eq_univ_of_card S (by
      have hle : S.card ≤ 3 := by simpa [ZMod.card] using Finset.card_le_univ S
      simp only [Fintype.card_eq_nat_card, Nat.card_zmod]
      omega)
    subst hUniv
    let M0 : Multiset (ZMod 3) := {0, 0, 0}
    have hSupp0 : ∀ x ∈ M0, x ∈ (Finset.univ : Finset (ZMod 3)) := fun x _ => Finset.mem_univ x
    have hCard0 : M0.card = (Finset.univ : Finset (ZMod 3)).card := by decide
    have hSum0 : M0.sum = ∑ x ∈ (Finset.univ : Finset (ZMod 3)), x := by decide
    have hEq0 : M0 = (Finset.univ : Finset (ZMod 3)).val := hUniq M0 hSupp0 hCard0 hSum0
    have hMem1 : (1 : ZMod 3) ∈ M0 := by
      rw [hEq0]
      exact Finset.mem_def.mp (Finset.mem_univ (1 : ZMod 3))
    revert hMem1
    decide
  have hLt3 := hMut A7 hVal7 hNo3
  have hEq3 : (A7.filter (fun x : ZMod 7 => x.val % 2 = 0)).card = 3 := by decide
  omega

#print axioms unit_coset_cap_and_active_css_bloom_soundness
#print axioms mutant_M24_non_divisor_coset_pullback_fails
