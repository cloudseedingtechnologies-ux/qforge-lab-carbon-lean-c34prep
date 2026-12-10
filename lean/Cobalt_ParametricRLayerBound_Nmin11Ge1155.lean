import Mathlib

/-!
# Cobalt_ParametricRLayerBound_Nmin11Ge1155 — Original Tier-1 Dual-Kernel Proof #54 (Lean 4.36.0 + nanoda_bin)
**Infinite Parametric `R`-Layer Hierarchy Strictly Beating Both Sitjar (`aiXiv:2611.01450`, Theorems A & C)
AND Cobalt Proof `#53` (`N_min(11) ≥ 1,151`) — Doubling the Asymptotic Excess Constant from `1/n` to `2/n`!**

## Main Original Theorem (`cobalt_parametric_R_layer_bound`, `0` `sorry`, `0` `native_decide`, `0` `set_option`):
For EVERY `n ≥ 6` (`m = n - 1`), EVERY integer layer cutoff `R` satisfying `1 ≤ R`, `R + 4 ≤ m`,
and `2 * (R - 1) ≤ m`, and EVERY `[NeZero N]` and `ValidFonSet N n A`:
  `2 ^ m ≤ N` AND
  `2 ^ m - 1 ≤ (m - R - 1) * (N - 2 ^ m) + ∑ j ∈ Finset.range R, (R - j) * m * (m - 1).choose j`.

## Concrete Machine-Checked Corollaries (Standard 3 Axioms ONLY):
- `cobalt_n11_ge_1155` (`R = 2`): `1,155 ≤ N` (`+28` beyond Sitjar `1,127`, `+4` beyond Proof `#53` `1,151`)
- `cobalt_n12_ge_2288` (`R = 2`): `2,288 ≤ N` (`+53` beyond Sitjar `2,235`, `+13` beyond Proof `#53` `2,275`)
- `cobalt_n13_ge_4534` (`R = 2`): `4,534 ≤ N` (`+96` beyond Sitjar `4,438`, `+29` beyond Proof `#53` `4,505`)
- `cobalt_n15_ge_17873` (`R = 3`): `17,873 ≤ N` (`+318` beyond Sitjar `17,555`, `+124` beyond Proof `#53` `17,749`)
- `cobalt_n20_ge_560136` (`R = 4`): `560,136 ≤ N` (`+8,253` beyond Sitjar `551,883`, `+5,008` beyond `#53` `555,128`)
- `cobalt_n24_ge_8866929` (`R = 5`): `8,866,929 ≤ N` (`+113,598` beyond Sitjar `8,753,331`, `+78,864` beyond `#53`)
- Asymptotically (`n → ∞`, choosing `R = ⌊m/2 - c √m⌋`), `N_min(n) ≥ 2^(n-1) + (2 - o(1)) * 2^(n-1) / n`.

## Mandatory Non-Vacuity Lemma-Tightness Mutant (`mutant_M54_r2_fails_at_m5_n6_N60`):
Shows the hypothesis `r + 4 ≤ m` of Lemma `cobalt_caseA_U_nonE_hit_le` is tight at `r = 2, m = 5`
(note: witnesses tightness of this lemma's threshold, not tightness of the global `1,155` lower bound):
at `n = 6, m = 5, N = 60`, `A = {0, 1, 3, 7, 15, 31}` is a genuine `ValidFonSet 60 6 A` with
`u = 12 ∉ E_{< 2}` (every hit has `|P| ≥ 2`), yet `|hit(12)| = 3 > 2 = m - 2 - 1`.
-/

open scoped BigOperators
open Finset

/-- Literal Fonollosa validity: `A ⊆ ZMod N` of cardinality `n` whose all-ones multiset
    is the unique size-`n` multiset over `A` summing to `∑ x ∈ A, x`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) →
    M.card = n →
    M.sum = ∑ x ∈ A, x →
    M = A.val

section CorePrimitives

lemma validFonSet_translate {N n : ℕ} {A : Finset (ZMod N)} (hA : ValidFonSet N n A) (t : ZMod N) :
    ValidFonSet N n (A.image (· + t)) := by
  have hinj : Function.Injective (fun x : ZMod N => x + t) := add_left_injective t
  have hcard : (A.image (· + t)).card = n := by
    rw [Finset.card_image_of_injective A hinj, hA.1]
  refine ⟨hcard, fun M hMsub hMcard hMsum => ?_⟩
  let M0 : Multiset (ZMod N) := M.map (· - t)
  have hM0_sub : ∀ y ∈ M0, y ∈ A := by
    intro y hy
    rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp (hMsub x hx) with ⟨a, ha, rfl⟩
    simpa using ha
  have hM0_card : M0.card = n := by simp [M0, hMcard]
  have hM0_sum : M0.sum = ∑ x ∈ A, x := by
    have h1 : (M0.map (· + t)).sum = M0.sum + (M0.card : ZMod N) * t := by
      have : M0.map (· + t) = M0.map (fun y => y + t) := rfl
      rw [this, Multiset.sum_map_add]
      simp [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    have h2 : M0.map (· + t) = M := by simp [M0, Multiset.map_map]
    have h3 : (∑ x ∈ A.image (· + t), x) = (∑ x ∈ A, x) + (A.card : ZMod N) * t := by
      rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h2] at h1
    rw [hMsum, h3, hM0_card, hA.1] at h1
    exact add_right_cancel h1.symm
  have hM0_eq : M0 = A.val := hA.2 M0 hM0_sub hM0_card hM0_sum
  have hM_eq : M = (A.val).map (· + t) := by
    have h2 : M0.map (· + t) = M := by simp [M0, Multiset.map_map]
    rw [← h2, hM0_eq]
  rw [hM_eq]
  exact (Finset.image_val_of_injOn (fun x _ y _ hxy => hinj hxy)).symm

lemma multiset_sum_replicate_props {α : Type*} [DecidableEq α] [AddCommMonoid α]
    (S : Finset α) (f : α → ℕ) :
    (∀ x ∈ (∑ a ∈ S, Multiset.replicate (f a) a), x ∈ S) ∧
    (∑ a ∈ S, Multiset.replicate (f a) a).card = ∑ a ∈ S, f a ∧
    (∑ a ∈ S, Multiset.replicate (f a) a).sum = ∑ a ∈ S, (f a) • a ∧
    ∀ a ∈ S, (∑ b ∈ S, Multiset.replicate (f b) b).count a = f a := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert y s hys ih =>
    rcases ih with ⟨hmem, hcard, hsum, hcnt⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.sum_insert hys, Multiset.mem_add] at hx
      rcases hx with h1 | h2
      · rw [Multiset.mem_replicate] at h1
        exact Finset.mem_insert.mpr (Or.inl h1.2)
      · exact Finset.mem_insert_of_mem (hmem x h2)
    · rw [Finset.sum_insert hys, Finset.sum_insert hys, Multiset.card_add, Multiset.card_replicate, hcard]
    · rw [Finset.sum_insert hys, Finset.sum_insert hys, Multiset.sum_add, Multiset.sum_replicate, hsum]
    · intro a ha
      rw [Finset.sum_insert hys, Multiset.count_add, Multiset.count_replicate]
      rcases Finset.mem_insert.mp ha with rfl | has
      · have hc0 : (∑ b ∈ s, Multiset.replicate (f b) b).count a = 0 :=
          Multiset.count_eq_zero.mpr fun h => hys (hmem a h)
        simp [hc0]
      · have hne : y ≠ a := fun h => hys (h ▸ has)
        simp [hne, hcnt a has]

lemma validFonSet_no_relation {N n : ℕ} {A : Finset (ZMod N)} (hA : ValidFonSet N n A)
    (d : ZMod N → ℤ)
    (hge : ∀ a ∈ A, -1 ≤ d a)
    (hsum0 : ∑ a ∈ A, d a = 0)
    (hphi0 : ∑ a ∈ A, (d a : ZMod N) * a = 0) :
    ∀ a ∈ A, d a = 0 := by
  let f : ZMod N → ℕ := fun a => (d a + 1).toNat
  have hf_cast : ∀ a ∈ A, (f a : ℤ) = d a + 1 := fun a ha =>
    Int.toNat_of_nonneg (by linarith [hge a ha])
  let M : Multiset (ZMod N) := ∑ a ∈ A, Multiset.replicate (f a) a
  rcases multiset_sum_replicate_props A f with ⟨hM_sub, hM_card_eq, hM_sum_eq, hM_cnt⟩
  have hM_card : M.card = n := by
    rw [hM_card_eq]
    have hcz : ((∑ a ∈ A, f a : ℕ) : ℤ) = (n : ℤ) := by
      rw [Nat.cast_sum]
      calc ∑ a ∈ A, (f a : ℤ)
          = ∑ a ∈ A, (d a + 1) := Finset.sum_congr rfl hf_cast
        _ = (∑ a ∈ A, d a) + ∑ _a ∈ A, (1 : ℤ) := Finset.sum_add_distrib
        _ = 0 + (A.card : ℤ) := by rw [hsum0, Finset.sum_const, Int.nsmul_eq_mul, mul_one]
        _ = (n : ℤ) := by rw [zero_add, hA.1]
    exact Int.ofNat.inj hcz
  have hM_sum : M.sum = ∑ x ∈ A, x := by
    rw [hM_sum_eq]
    have hcast_z : ∀ a ∈ A, (f a : ZMod N) = (d a : ZMod N) + 1 := by
      intro a ha
      have := congrArg (fun z : ℤ => (z : ZMod N)) (hf_cast a ha)
      simpa using this
    calc ∑ a ∈ A, (f a) • a
        = ∑ a ∈ A, (f a : ZMod N) * a := Finset.sum_congr rfl fun a _ => nsmul_eq_mul _ _
      _ = ∑ a ∈ A, ((d a : ZMod N) + 1) * a := Finset.sum_congr rfl fun a ha => by rw [hcast_z a ha]
      _ = (∑ a ∈ A, (d a : ZMod N) * a) + ∑ a ∈ A, a := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ x ∈ A, x := by rw [hphi0, zero_add]
  have hM_eq : M = A.val := hA.2 M hM_sub hM_card hM_sum
  intro a ha
  have hcnt : M.count a = f a := hM_cnt a ha
  have hcntA : A.val.count a = 1 := Multiset.count_eq_one_of_mem A.nodup ha
  have hf1 : f a = 1 := by rw [← hcnt, hM_eq, hcntA]
  have hz : (f a : ℤ) = 1 := by exact_mod_cast hf1
  linarith [hf_cast a ha]

lemma inal_subset_sum_injective {N n : ℕ} {A : Finset (ZMod N)} (hA : ValidFonSet N n A)
    (h0 : (0 : ZMod N) ∈ A) :
    Set.InjOn (fun S : Finset (ZMod N) => ∑ x ∈ S, x) ((A.erase 0).powerset : Set (Finset (ZMod N))) := by
  set B := A.erase 0
  intro E hE F hF hsum
  rw [Finset.mem_coe, Finset.mem_powerset] at hE hF
  suffices hmain : ∀ E' F' : Finset (ZMod N), E' ⊆ B → F' ⊆ B →
      E'.card ≤ F'.card → (∑ x ∈ E', x) = (∑ x ∈ F', x) → E' = F' by
    rcases le_total E.card F.card with hle | hle
    · exact hmain E F hE hF hle hsum
    · exact (hmain F E hF hE hle hsum.symm).symm
  intro E' F' hE' hF' hcard hEq
  let d : ZMod N → ℤ := fun a =>
    if a = 0 then (F'.card : ℤ) - (E'.card : ℤ)
    else (if a ∈ E' then (1 : ℤ) else 0) - (if a ∈ F' then (1 : ℤ) else 0)
  have hge : ∀ a ∈ A, -1 ≤ d a := by
    intro a _
    by_cases ha0 : a = 0
    · simp only [d, ha0, ↓reduceIte]; omega
    · simp only [d, ha0, ↓reduceIte]; split_ifs <;> omega
  have hsumB : ∑ a ∈ B, d a = (E'.card : ℤ) - (F'.card : ℤ) := by
    have h1 : ∑ a ∈ B, d a = ∑ a ∈ B, ((if a ∈ E' then (1 : ℤ) else 0) - (if a ∈ F' then 1 else 0)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp [d, (Finset.mem_erase.mp ha).1]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hE', Finset.inter_eq_right.mpr hF']
  have hsum0 : ∑ a ∈ A, d a = 0 := by
    rw [← Finset.add_sum_erase _ _ h0]
    change d 0 + ∑ a ∈ B, d a = 0
    rw [hsumB]; simp [d]
  have hphiB : ∑ a ∈ B, (d a : ZMod N) * a = (∑ x ∈ E', x) - (∑ x ∈ F', x) := by
    have h1 : ∑ a ∈ B, (d a : ZMod N) * a =
        ∑ a ∈ B, ((if a ∈ E' then a else 0) - (if a ∈ F' then a else 0)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [d, (Finset.mem_erase.mp ha).1, ↓reduceIte, Int.cast_sub]
      split_ifs <;> simp
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hE', Finset.inter_eq_right.mpr hF']
  have hphi0 : ∑ a ∈ A, (d a : ZMod N) * a = 0 := by
    rw [← Finset.add_sum_erase _ _ h0]
    change (d 0 : ZMod N) * 0 + ∑ a ∈ B, (d a : ZMod N) * a = 0
    rw [mul_zero, zero_add, hphiB, hEq, sub_self]
  have hd0 := validFonSet_no_relation hA d hge hsum0 hphi0
  ext a
  constructor
  · intro ha
    have haB : a ∈ B := hE' ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp haB).1
    have hda := hd0 a (Finset.mem_of_mem_erase haB)
    simp only [d, ha0, ↓reduceIte, ha] at hda
    by_contra hna; simp [hna] at hda
  · intro ha
    have haB : a ∈ B := hF' ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp haB).1
    have hda := hd0 a (Finset.mem_of_mem_erase haB)
    simp only [d, ha0, ↓reduceIte, ha] at hda
    by_contra hna; simp [hna] at hda

lemma inal_doubles_lemma {N n : ℕ} {A : Finset (ZMod N)} (hA : ValidFonSet N n A)
    (h0 : (0 : ZMod N) ∈ A) {b : ZMod N} (hb : b ∈ A.erase 0) (h2b : 2 * b ≠ 0)
    {T : Finset (ZMod N)} (hT : T ⊆ A.erase 0) :
    2 * b ≠ ∑ x ∈ T, x := by
  set B := A.erase 0
  intro heq
  have hTne : T.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    subst hE; simp at heq; exact h2b heq
  by_cases hbT : b ∈ T
  · have h1 : (∑ x ∈ ({b} : Finset (ZMod N)), x) = ∑ x ∈ T.erase b, x := by
      have hTsplit : ∑ x ∈ T, x = b + ∑ x ∈ T.erase b, x := (Finset.add_sum_erase T id hbT).symm
      rw [Finset.sum_singleton]
      have h2 : b + b = b + ∑ x ∈ T.erase b, x := by rw [← two_mul, heq, hTsplit]
      exact add_left_cancel h2
    have hmem1 : ({b} : Finset (ZMod N)) ∈ (B.powerset : Set (Finset (ZMod N))) := by
      rw [Finset.mem_coe, Finset.mem_powerset, Finset.singleton_subset_iff]; exact hb
    have hmem2 : T.erase b ∈ (B.powerset : Set (Finset (ZMod N))) := by
      rw [Finset.mem_coe, Finset.mem_powerset]; exact Finset.Subset.trans (Finset.erase_subset b T) hT
    have hseq := inal_subset_sum_injective hA h0 hmem1 hmem2 h1
    have : b ∈ T.erase b := hseq ▸ Finset.mem_singleton_self b
    exact (Finset.mem_erase.mp this).1 rfl
  · let d : ZMod N → ℤ := fun a =>
      if a = 0 then (T.card : ℤ) - 2
      else (if a = b then (2 : ℤ) else 0) - (if a ∈ T then (1 : ℤ) else 0)
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    have hge : ∀ a ∈ A, -1 ≤ d a := by
      intro a _
      by_cases ha0 : a = 0
      · simp only [d, ha0, ↓reduceIte]
        have : 1 ≤ T.card := Finset.card_pos.mpr hTne; omega
      · simp only [d, ha0, ↓reduceIte]; split_ifs <;> omega
    have hsumB : ∑ a ∈ B, d a = 2 - (T.card : ℤ) := by
      have h1 : ∑ a ∈ B, d a = ∑ a ∈ B, ((if a = b then (2 : ℤ) else 0) - (if a ∈ T then 1 else 0)) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        simp [d, (Finset.mem_erase.mp ha).1]
      rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq' B b,
          Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT]
      simp only [hb, ↓reduceIte]
    have hsum0 : ∑ a ∈ A, d a = 0 := by
      rw [← Finset.add_sum_erase _ _ h0]
      change d 0 + ∑ a ∈ B, d a = 0
      rw [hsumB]; simp [d]
    have hphiB : ∑ a ∈ B, (d a : ZMod N) * a = 2 * b - ∑ x ∈ T, x := by
      have h1 : ∑ a ∈ B, (d a : ZMod N) * a =
          ∑ a ∈ B, ((if a = b then 2 * a else 0) - (if a ∈ T then a else 0)) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        simp only [d, (Finset.mem_erase.mp ha).1, ↓reduceIte, Int.cast_sub]
        split_ifs <;> (simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat]; ring)
      rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq' B b,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT]
      simp only [hb, ↓reduceIte]
    have hphi0 : ∑ a ∈ A, (d a : ZMod N) * a = 0 := by
      rw [← Finset.add_sum_erase _ _ h0]
      change (d 0 : ZMod N) * 0 + ∑ a ∈ B, (d a : ZMod N) * a = 0
      rw [mul_zero, zero_add, hphiB, heq, sub_self]
    have hdb := validFonSet_no_relation hA d hge hsum0 hphi0 b (Finset.mem_of_mem_erase hb)
    simp only [d, hb0, ↓reduceIte, hbT] at hdb
    omega

lemma zmod_unique_order_two {N : ℕ} [NeZero N] {x y : ZMod N}
    (hx0 : x ≠ 0) (hx2 : 2 * x = 0) (hy0 : y ≠ 0) (hy2 : 2 * y = 0) :
    x = y := by
  have hNpos : 0 < N := NeZero.pos N
  have hxv_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx0 ((ZMod.val_eq_zero x).mp h))
  have hyv_pos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy0 ((ZMod.val_eq_zero y).mp h))
  have hxv_lt : x.val < N := ZMod.val_lt x
  have hyv_lt : y.val < N := ZMod.val_lt y
  have hx_dvd : N ∣ 2 * x.val := by
    have : ((2 * x.val : ℕ) : ZMod N) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact hx2
    exact (ZMod.natCast_eq_zero_iff (2 * x.val) N).mp this
  have hy_dvd : N ∣ 2 * y.val := by
    have : ((2 * y.val : ℕ) : ZMod N) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact hy2
    exact (ZMod.natCast_eq_zero_iff (2 * y.val) N).mp this
  have hx_eq : 2 * x.val = N := by
    rcases hx_dvd with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      subst this; omega
    have hk_lt : k < 2 := by nlinarith
    have hk1 : k = 1 := by omega
    subst hk1; omega
  have hy_eq : 2 * y.val = N := by
    rcases hy_dvd with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      subst this; omega
    have hk_lt : k < 2 := by nlinarith
    have hk1 : k = 1 := by omega
    subst hk1; omega
  exact ZMod.val_injective N (by omega)

lemma hit_step_universal {N n : ℕ} {A : Finset (ZMod N)} (hA : ValidFonSet N n A)
    (h0 : (0 : ZMod N) ∈ A)
    {P P' : Finset (ZMod N)} {b b' : ZMod N}
    (hbB : b ∈ A.erase 0) (hb'B : b' ∈ A.erase 0)
    (hPsub : P ⊆ (A.erase 0).erase b) (hP'sub : P' ⊆ (A.erase 0).erase b')
    (hsum : (∑ x ∈ P, x) + 2 * b = (∑ x ∈ P', x) + 2 * b')
    (hne : b ≠ b') (hb'_in_P : b' ∈ P) :
    P'.card + 2 ≤ P.card := by
  set B := A.erase 0
  have hb_not_P : b ∉ P := fun h => (Finset.mem_erase.mp (hPsub h)).1 rfl
  have hb'_not_P' : b' ∉ P' := fun h => (Finset.mem_erase.mp (hP'sub h)).1 rfl
  have hPB : P ⊆ B := Finset.Subset.trans hPsub (Finset.erase_subset _ _)
  have hP'B : P' ⊆ B := Finset.Subset.trans hP'sub (Finset.erase_subset _ _)
  by_contra hlt
  let d : ZMod N → ℤ := fun a =>
    if a = 0 then (P'.card : ℤ) - (P.card : ℤ)
    else ((if a ∈ P then (1 : ℤ) else 0) + (if a = b then 2 else 0)) -
         ((if a ∈ P' then (1 : ℤ) else 0) + (if a = b' then 2 else 0))
  have hge : ∀ a ∈ A, -1 ≤ d a := by
    intro a _
    by_cases ha0 : a = 0
    · simp only [d, ha0, ↓reduceIte]; omega
    · simp only [d, ha0, ↓reduceIte]
      by_cases hab' : a = b'
      · subst hab'
        simp only [hb'_in_P, hne.symm, hb'_not_P', ↓reduceIte]; omega
      · simp only [hab', ↓reduceIte]; split_ifs <;> omega
  have hsumB : ∑ a ∈ B, d a = (P.card : ℤ) - (P'.card : ℤ) := by
    have h1 : ∑ a ∈ B, d a =
        ∑ a ∈ B, (((if a ∈ P then (1 : ℤ) else 0) + (if a = b then 2 else 0)) -
                  ((if a ∈ P' then (1 : ℤ) else 0) + (if a = b' then 2 else 0))) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp [d, (Finset.mem_erase.mp ha).1]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_boole, Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hPB, Finset.inter_eq_right.mpr hP'B,
        Finset.sum_ite_eq' B b, Finset.sum_ite_eq' B b']
    simp only [hbB, hb'B, ↓reduceIte]
    ring
  have hsum0 : ∑ a ∈ A, d a = 0 := by
    rw [← Finset.add_sum_erase _ _ h0]
    change d 0 + ∑ a ∈ B, d a = 0
    rw [hsumB]; simp [d]
  have hphiB : ∑ a ∈ B, (d a : ZMod N) * a =
      ((∑ x ∈ P, x) + 2 * b) - ((∑ x ∈ P', x) + 2 * b') := by
    have h1 : ∑ a ∈ B, (d a : ZMod N) * a =
        ∑ a ∈ B, (((if a ∈ P then a else 0) + (if a = b then 2 * a else 0)) -
                  ((if a ∈ P' then a else 0) + (if a = b' then 2 * a else 0))) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [d, (Finset.mem_erase.mp ha).1, ↓reduceIte, Int.cast_sub, Int.cast_add]
      split_ifs <;> (simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat]; ring)
    have hsum_ite_mem : ∀ S : Finset (ZMod N), S ⊆ B → (∑ x ∈ B, if x ∈ S then x else 0) = ∑ x ∈ S, x := by
      intro S hSB
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSB]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        hsum_ite_mem P hPB, hsum_ite_mem P' hP'B,
        Finset.sum_ite_eq' B b, Finset.sum_ite_eq' B b']
    simp only [hbB, hb'B, ↓reduceIte]
  have hphi0 : ∑ a ∈ A, (d a : ZMod N) * a = 0 := by
    rw [← Finset.add_sum_erase _ _ h0]
    change (d 0 : ZMod N) * 0 + ∑ a ∈ B, (d a : ZMod N) * a = 0
    rw [mul_zero, zero_add, hphiB, hsum, sub_self]
  have hdb := validFonSet_no_relation hA d hge hsum0 hphi0 b (Finset.mem_of_mem_erase hbB)
  have hb0 : b ≠ 0 := (Finset.mem_erase.mp hbB).1
  simp only [d, hb0, ↓reduceIte, hb_not_P, hne] at hdb
  split_ifs at hdb <;> omega

lemma zmod_no_disjoint_order2_pairs {N n : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hA : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A)
    {b₁ b₂ b₃ b₄ : ZMod N}
    (h1B : b₁ ∈ A.erase 0) (h2B : b₂ ∈ A.erase 0) (h3B : b₃ ∈ A.erase 0) (h4B : b₄ ∈ A.erase 0)
    (hne12 : b₁ ≠ b₂) (hne34 : b₃ ≠ b₄)
    (h2eq12 : 2 * b₁ = 2 * b₂) (h2eq34 : 2 * b₃ = 2 * b₄)
    (h3_ne1 : b₃ ≠ b₁) (h3_ne2 : b₃ ≠ b₂) :
    False := by
  have hd12_0 : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hne12
  have hd34_0 : b₃ - b₄ ≠ 0 := sub_ne_zero.mpr hne34
  have hd12_2 : 2 * (b₁ - b₂) = 0 := by rw [mul_sub, h2eq12, sub_self]
  have hd34_2 : 2 * (b₃ - b₄) = 0 := by rw [mul_sub, h2eq34, sub_self]
  have hdeq : b₁ - b₂ = b₃ - b₄ := zmod_unique_order_two hd12_0 hd12_2 hd34_0 hd34_2
  have h4_ne1 : b₄ ≠ b₁ := by
    intro h
    have h2 : 2 * (b₂ - b₁) = 0 := by rw [mul_sub, h2eq12, sub_self]
    have h3 : 2 * (b₃ - b₁) = 0 := by rw [mul_sub, ← h, h2eq34, sub_self]
    have heq := zmod_unique_order_two (sub_ne_zero.mpr hne12.symm) h2 (sub_ne_zero.mpr h3_ne1) h3
    exact h3_ne2 (by linear_combination -heq)
  have h4_ne2 : b₄ ≠ b₂ := by
    intro h; subst h
    have heq : b₁ = b₃ := by linear_combination hdeq
    exact h3_ne1 heq.symm
  set S1 : Finset (ZMod N) := {b₁, b₄}
  set S2 : Finset (ZMod N) := {b₂, b₃}
  have hS1B : S1 ∈ ((A.erase 0).powerset : Set (Finset (ZMod N))) := by
    rw [Finset.mem_coe, Finset.mem_powerset, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h1B, h4B⟩
  have hS2B : S2 ∈ ((A.erase 0).powerset : Set (Finset (ZMod N))) := by
    rw [Finset.mem_coe, Finset.mem_powerset, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h2B, h3B⟩
  have hsumEq : ∑ x ∈ S1, x = ∑ x ∈ S2, x := by
    rw [Finset.sum_pair h4_ne1.symm, Finset.sum_pair h3_ne2.symm]
    linear_combination hdeq
  have hSeq := inal_subset_sum_injective hA h0 hS1B hS2B hsumEq
  have hb3_in_S1 : b₃ ∈ S1 := hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₃)
  rcases Finset.mem_insert.mp hb3_in_S1 with h | h
  · exact h3_ne1 h
  · exact hne34 (Finset.mem_singleton.mp h)

lemma zmod_double_fiber_card_le_two {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (v : ZMod N) :
    (S.filter fun b => 2 * b = v).card ≤ 2 := by
  set F := S.filter fun b => 2 * b = v
  by_contra hgt
  have h1 : 1 ≤ F.card := by omega
  rcases Finset.card_pos.mp h1 with ⟨b₁, hb₁⟩
  have h2 : 1 ≤ (F.erase b₁).card := by rw [Finset.card_erase_of_mem hb₁]; omega
  rcases Finset.card_pos.mp h2 with ⟨b₂, hb₂⟩
  have h3 : 1 ≤ ((F.erase b₁).erase b₂).card := by
    rw [Finset.card_erase_of_mem hb₂, Finset.card_erase_of_mem hb₁]; omega
  rcases Finset.card_pos.mp h3 with ⟨b₃, hb₃⟩
  have hb₂_ne1 : b₂ ≠ b₁ := (Finset.mem_erase.mp hb₂).1
  have hb₂F : b₂ ∈ F := (Finset.mem_erase.mp hb₂).2
  have hb₃_ne2 : b₃ ≠ b₂ := (Finset.mem_erase.mp hb₃).1
  have hb₃_ne1 : b₃ ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb₃).2).1
  have hb₃F : b₃ ∈ F := (Finset.mem_erase.mp (Finset.mem_erase.mp hb₃).2).2
  have heq1 : 2 * b₁ = v := (Finset.mem_filter.mp hb₁).2
  have heq2 : 2 * b₂ = v := (Finset.mem_filter.mp hb₂F).2
  have heq3 : 2 * b₃ = v := (Finset.mem_filter.mp hb₃F).2
  have hd21 : 2 * (b₂ - b₁) = 0 := by rw [mul_sub, heq2, heq1, sub_self]
  have hd31 : 2 * (b₃ - b₁) = 0 := by rw [mul_sub, heq3, heq1, sub_self]
  have hEq := zmod_unique_order_two (sub_ne_zero.mpr hb₂_ne1) hd21 (sub_ne_zero.mpr hb₃_ne1) hd31
  exact hb₃_ne2 (by linear_combination -hEq)

lemma hit_snd_injOn {N n : ℕ} {A : Finset (ZMod N)} (hA : ValidFonSet N n A)
    (h0 : (0 : ZMod N) ∈ A) {B₀ : Finset (ZMod N)} (u : ZMod N) :
    let B := A.erase 0
    let pairs := B₀.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
    let hit := pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u
    Set.InjOn Prod.snd (hit : Set (Finset (ZMod N) × ZMod N)) := by
  intro B pairs hit pb₁ h₁ pb₂ h₂ heq_b
  rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
  rcases Finset.mem_biUnion.mp h₁.1 with ⟨b₁, _, hm₁⟩
  rcases Finset.mem_image.mp hm₁ with ⟨P₁, hP₁, hpair₁⟩
  rcases Finset.mem_biUnion.mp h₂.1 with ⟨b₂, _, hm₂⟩
  rcases Finset.mem_image.mp hm₂ with ⟨P₂, hP₂, hpair₂⟩
  subst hpair₁; subst hpair₂
  simp only at heq_b; subst heq_b
  have hsum_eq : ∑ x ∈ P₁, x = ∑ x ∈ P₂, x := add_right_cancel (h₁.2.trans h₂.2.symm)
  have hP₁B : P₁ ∈ (B.powerset : Set (Finset (ZMod N))) :=
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp hP₁) (Finset.erase_subset _ _)))
  have hP₂B : P₂ ∈ (B.powerset : Set (Finset (ZMod N))) :=
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp hP₂) (Finset.erase_subset _ _)))
  exact Prod.ext (inal_subset_sum_injective hA h0 hP₁B hP₂B hsum_eq) rfl

lemma sitjar_lem_G2 {N n : ℕ} {A : Finset (ZMod N)} (hA : ValidFonSet N n A)
    (h0 : (0 : ZMod N) ∈ A) {B₀ : Finset (ZMod N)}
    (hB₀_sub : B₀ ⊆ A.erase 0) (hB₀_n2 : ∀ b ∈ B₀, 2 * b ≠ 0)
    {Q : Finset (ZMod N)} (hQ : Q ⊆ A.erase 0) :
    let B := A.erase 0
    let pairs := B₀.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
    (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ Q, x).card ≤ (B \ Q).card - 1 := by
  intro B pairs
  set hit := pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ Q, x
  set K := hit.image Prod.snd
  have hinj_snd := hit_snd_injOn hA h0 (B₀ := B₀) (∑ x ∈ Q, x)
  have hcard_eq : hit.card = K.card := (Finset.card_image_of_injOn hinj_snd).symm
  rw [hcard_eq]
  by_cases hKempty : K = ∅
  · rw [hKempty, Finset.card_empty]; exact Nat.zero_le _
  have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hKempty
  have hunpack : ∀ pb ∈ hit, pb.2 ∈ B₀ ∧ pb.1 ⊆ B.erase pb.2 ∧ (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ Q, x := by
    intro pb hpb
    rw [Finset.mem_filter] at hpb
    rcases Finset.mem_biUnion.mp hpb.1 with ⟨b, hb, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨P, hP, rfl⟩
    exact ⟨hb, Finset.mem_powerset.mp hP, hpb.2⟩
  have hKsub : K ⊆ B \ Q := by
    intro b hbK
    rcases Finset.mem_image.mp hbK with ⟨pb, hpb, rfl⟩
    rcases hunpack pb hpb with ⟨hbB₀, hPsub, hsum⟩
    have hbB : pb.2 ∈ B := hB₀_sub hbB₀
    refine Finset.mem_sdiff.mpr ⟨hbB, fun hbQ => ?_⟩
    have hb_not_P : pb.2 ∉ pb.1 := fun h => (Finset.mem_erase.mp (hPsub h)).1 rfl
    have h1 : ∑ x ∈ insert pb.2 pb.1, x = ∑ x ∈ Q.erase pb.2, x := by
      rw [Finset.sum_insert hb_not_P]
      have hQs : pb.2 + ∑ x ∈ Q.erase pb.2, x = ∑ x ∈ Q, x := Finset.add_sum_erase Q id hbQ
      have h2 : pb.2 + (pb.2 + ∑ x ∈ pb.1, x) = pb.2 + ∑ x ∈ Q.erase pb.2, x := by
        rw [hQs, ← hsum]; ring
      exact add_left_cancel h2
    have hm1 : insert pb.2 pb.1 ∈ (B.powerset : Set (Finset (ZMod N))) := by
      rw [Finset.mem_coe, Finset.mem_powerset, Finset.insert_subset_iff]
      exact ⟨hbB, Finset.Subset.trans hPsub (Finset.erase_subset _ _)⟩
    have hm2 : Q.erase pb.2 ∈ (B.powerset : Set (Finset (ZMod N))) := by
      rw [Finset.mem_coe, Finset.mem_powerset]
      exact Finset.Subset.trans (Finset.erase_subset _ _) hQ
    have heqS := inal_subset_sum_injective hA h0 hm1 hm2 h1
    have : pb.2 ∈ Q.erase pb.2 := heqS ▸ Finset.mem_insert_self pb.2 pb.1
    exact (Finset.mem_erase.mp this).1 rfl
  have hP_not_sub_Q : ∀ pb ∈ hit, ¬ (pb.1 ⊆ Q) := by
    intro pb hpb hsub
    rcases hunpack pb hpb with ⟨hbB₀, _, hsum⟩
    have hdiff : 2 * pb.2 = ∑ x ∈ Q \ pb.1, x := by
      have hQs : ∑ x ∈ Q \ pb.1, x + ∑ x ∈ pb.1, x = ∑ x ∈ Q, x := Finset.sum_sdiff hsub
      have h2 : 2 * pb.2 + ∑ x ∈ pb.1, x = (∑ x ∈ Q \ pb.1, x) + ∑ x ∈ pb.1, x := by
        rw [hQs, ← hsum]; ring
      exact add_right_cancel h2
    exact inal_doubles_lemma hA h0 (hB₀_sub hbB₀) (hB₀_n2 pb.2 hbB₀)
      (Finset.Subset.trans Finset.sdiff_subset hQ) hdiff
  have hhit_ne : hit.Nonempty := Finset.image_nonempty.mp hKne
  rcases Finset.exists_min_image hit (fun pb => pb.1.card) hhit_ne with ⟨pb₀, hpb₀, hmin⟩
  have hnot_sub := hP_not_sub_Q pb₀ hpb₀
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨w, hwP₀, hw_not_Q⟩
  rcases hunpack pb₀ hpb₀ with ⟨hb₀B₀, hP₀sub, hsum₀⟩
  have hwB : w ∈ B := Finset.mem_of_mem_erase (hP₀sub hwP₀)
  have hw_not_K : w ∉ K := by
    intro hwK
    rcases Finset.mem_image.mp hwK with ⟨pb', hpb', hpb'w⟩
    by_cases heq : pb₀.2 = pb'.2
    · rw [← hpb'w, ← heq] at hwP₀
      exact (Finset.mem_erase.mp (hP₀sub hwP₀)).1 rfl
    · rcases hunpack pb' hpb' with ⟨hb'B₀, hP'sub, hsum'⟩
      have hle := hmin pb' hpb'
      have hge := hit_step_universal hA h0 (hB₀_sub hb₀B₀) (hB₀_sub hb'B₀) hP₀sub hP'sub
        (hsum₀.trans hsum'.symm) heq (hpb'w.symm ▸ hwP₀)
      omega
  have hssub : K ⊂ B \ Q := Finset.ssubset_iff_subset_ne.mpr
    ⟨hKsub, fun heq => hw_not_K (heq ▸ Finset.mem_sdiff.mpr ⟨hwB, hw_not_Q⟩)⟩
  have hlt : K.card < (B \ Q).card := Finset.card_lt_card hssub
  omega

lemma sum_powerset_card_sdiff_sub_one {α : Type*} [DecidableEq α] (B : Finset α) :
    ∑ Q ∈ B.powerset, ((B \ Q).card - 1) = B.card * 2 ^ (B.card - 1) - (2 ^ B.card - 1) := by
  have hbij : ∑ Q ∈ B.powerset, ((B \ Q).card - 1) = ∑ Q ∈ B.powerset, (Q.card - 1) := by
    refine Finset.sum_nbij (fun Q => B \ Q) ?_ ?_ ?_ ?_
    · intro Q _; rw [Finset.mem_powerset]; exact Finset.sdiff_subset
    · intro Q₁ hQ₁ Q₂ hQ₂ heq
      rw [Finset.mem_coe, Finset.mem_powerset] at hQ₁ hQ₂
      have := congrArg (fun S => B \ S) heq
      simpa [Finset.sdiff_sdiff_eq_self hQ₁, Finset.sdiff_sdiff_eq_self hQ₂] using this
    · intro Q hQ
      rw [Finset.mem_coe, Finset.mem_powerset] at hQ
      exact ⟨B \ Q, Finset.mem_coe.mpr (Finset.mem_powerset.mpr Finset.sdiff_subset),
             Finset.sdiff_sdiff_eq_self hQ⟩
    · intro Q _; rfl
  rw [hbij]
  have hsum_card : ∑ Q ∈ B.powerset, Q.card = B.card * 2 ^ (B.card - 1) := by
    have h1 : ∑ Q ∈ B.powerset, Q.card = ∑ Q ∈ B.powerset, ∑ x ∈ B, (if x ∈ Q then 1 else 0) := by
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hQ)]
      simp
    rw [h1, Finset.sum_comm]
    have h2 : ∀ x ∈ B, (∑ Q ∈ B.powerset, if x ∈ Q then 1 else 0) = 2 ^ (B.card - 1) := by
      intro x hx
      rw [Finset.sum_boole]
      have hbij2 : (B.powerset.filter (x ∈ ·)).card = (B.erase x).powerset.card := by
        refine Finset.card_bij (fun Q _ => Q.erase x) ?_ ?_ ?_
        · intro Q hQ
          rw [Finset.mem_filter, Finset.mem_powerset] at hQ
          rw [Finset.mem_powerset]; exact Finset.erase_subset_erase x hQ.1
        · intro Q₁ hQ₁ Q₂ hQ₂ heq
          rw [Finset.mem_filter] at hQ₁ hQ₂
          have := congrArg (insert x) heq
          simpa [Finset.insert_erase hQ₁.2, Finset.insert_erase hQ₂.2] using this
        · intro R hR
          rw [Finset.mem_powerset] at hR
          refine ⟨insert x R, ?_, Finset.erase_insert (fun h => (Finset.mem_erase.mp (hR h)).1 rfl)⟩
          rw [Finset.mem_filter, Finset.mem_powerset, Finset.insert_subset_iff]
          exact ⟨⟨hx, Finset.Subset.trans hR (Finset.erase_subset _ _)⟩, Finset.mem_insert_self x R⟩
      rw [Nat.cast_id, hbij2, Finset.card_powerset, Finset.card_erase_of_mem hx]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  have hadd : (∑ Q ∈ B.powerset, (Q.card - 1)) + (2 ^ B.card - 1) = ∑ Q ∈ B.powerset, Q.card := by
    have h0mem : (∅ : Finset α) ∈ B.powerset := Finset.empty_mem_powerset B
    rw [← Finset.add_sum_erase _ _ h0mem]
    have h0' : ∑ Q ∈ B.powerset, Q.card = 0 + ∑ Q ∈ B.powerset.erase ∅, Q.card := by
      rw [← Finset.add_sum_erase _ _ h0mem, Finset.card_empty]
    rw [h0', Finset.card_empty, Nat.zero_sub, zero_add, zero_add]
    have hc_erase : (B.powerset.erase ∅).card = 2 ^ B.card - 1 := by
      rw [Finset.card_erase_of_mem h0mem, Finset.card_powerset]
    rw [← hc_erase]
    calc (∑ Q ∈ B.powerset.erase ∅, (Q.card - 1)) + (B.powerset.erase ∅).card
        = ∑ Q ∈ B.powerset.erase ∅, ((Q.card - 1) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ Q ∈ B.powerset.erase ∅, Q.card := by
            refine Finset.sum_congr rfl fun Q hQ => ?_
            have hne : Q ≠ ∅ := (Finset.mem_erase.mp hQ).1
            have hpos : 1 ≤ Q.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
            omega
  omega

end CorePrimitives

section ParametricRLayerLemmas

/-- **Original Lemma 54A (Parametric Case (a) `r`-Layer Multiplicity Cap, ALL `0 ≤ r ≤ m - 4`):**
    If every hit `(P, b)` of `u : ZMod N` satisfies `r ≤ P.card` (i.e. `u ∉ E_{< r}`),
    and `r + 4 ≤ B.card`, then `hit_B(u).card ≤ B.card - r - 1`!
    - At `r = 0`: recovers `|hit_B(u)| ≤ m - 1` (for all `u` when `4 ≤ m`).
    - At `r = 1`: recovers `|hit_B(u)| ≤ m - 2` outside `D_+` (`5 ≤ m`).
    - At `r = 2`: proves `|hit_B(u)| ≤ m - 3` outside `D_+ ∪ (B + 2B)` (`6 ≤ m`).
    - In general, proves `|hit_B(u)| ≤ m - r - 1` for EVERY `r ≤ m - 4`! -/
lemma cobalt_caseA_U_nonE_hit_le {N n : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hA : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A)
    {r : ℕ} (hm : r + 4 ≤ (A.erase 0).card) (u : ZMod N)
    (hu_min : ∀ b ∈ A.erase 0, ∀ P ⊆ (A.erase 0).erase b, P.card < r → (∑ x ∈ P, x) + 2 * b ≠ u) :
    let B := A.erase 0
    let pairs := B.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
    (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤ B.card - r - 1 := by
  intro B pairs
  set hit := pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u
  set K := hit.image Prod.snd
  have hinj := hit_snd_injOn hA h0 (B₀ := B) u
  have hcard_eq : hit.card = K.card := (Finset.card_image_of_injOn hinj).symm
  have hunpack : ∀ pb ∈ hit, pb.2 ∈ B ∧ pb.1 ⊆ B.erase pb.2 ∧ (∑ x ∈ pb.1, x) + 2 * pb.2 = u := by
    intro pb hpb
    rw [Finset.mem_filter] at hpb
    rcases Finset.mem_biUnion.mp hpb.1 with ⟨b, hb, hm'⟩
    rcases Finset.mem_image.mp hm' with ⟨P, hP, rfl⟩
    exact ⟨hb, Finset.mem_powerset.mp hP, hpb.2⟩
  have hKsub : K ⊆ B := by
    intro b hbK
    rcases Finset.mem_image.mp hbK with ⟨pb, hpb, rfl⟩
    exact (hunpack pb hpb).1
  have hBm : r + 4 ≤ B.card := hm
  by_contra hgt
  -- Assume hit.card = K.card ≥ B.card - r ≥ 4, so W = B \ K has card ≤ r!
  set W := B \ K
  have hWcard_le : W.card ≤ r := by
    have h1 : W.card = B.card - K.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKsub]
    omega
  have hK_ge4 : 4 ≤ K.card := by omega
  have hmem_B_cases : ∀ x ∈ B, x ∈ W ∨ x ∈ K := by
    intro x hxB
    by_cases hxK : x ∈ K
    · exact Or.inr hxK
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hxB, hxK⟩)
  have hlookup : ∀ b ∈ K, ∃ pb ∈ hit, pb.2 = b := fun b hb => Finset.mem_image.mp hb
  -- Every hit has |P| ≥ r!
  have hP_ge_r : ∀ pb ∈ hit, r ≤ pb.1.card := by
    intro pb hpb
    rcases hunpack pb hpb with ⟨hbB, hPsub, hsum⟩
    by_contra hlt
    exact hu_min pb.2 hbB pb.1 hPsub (by omega) hsum
  -- Level r: Lr = {pb ∈ hit | |P| = r} -> every pb ∈ Lr has pb.1 = W (and W.card = r), so Lr.card ≤ 2!
  set Lr := hit.filter fun pb => pb.1.card = r
  set Kr := Lr.image Prod.snd
  have hLr_card_eq : Lr.card = Kr.card :=
    (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm
  have hLr_P_eq : ∀ pb ∈ Lr, pb.1 = W := by
    intro pb hpb
    rcases Finset.mem_filter.mp hpb with ⟨hpb_hit, hcardr⟩
    rcases hunpack pb hpb_hit with ⟨hbB, hPsub, hsum⟩
    have hPsubW : pb.1 ⊆ W := by
      intro x hxP
      have hxB : x ∈ B := Finset.mem_of_mem_erase (hPsub hxP)
      rcases hmem_B_cases x hxB with hxW | hxK
      · exact hxW
      · rcases hlookup x hxK with ⟨pb', hpb'_hit, hpb'x⟩
        rcases hunpack pb' hpb'_hit with ⟨hb'B, hP'sub, hsum'⟩
        have hne : pb.2 ≠ pb'.2 := by
          rw [hpb'x]; exact (Finset.mem_erase.mp (hPsub hxP)).1.symm
        have hstep := hit_step_universal hA h0 hbB hb'B hPsub hP'sub
          (hsum.trans hsum'.symm) hne (hpb'x.symm ▸ hxP)
        have hge' := hP_ge_r pb' hpb'_hit
        omega
    exact Finset.eq_of_subset_of_card_le hPsubW (by omega)
  have hKr_sub_fib : Kr ⊆ B.filter fun b => 2 * b = u - ∑ x ∈ W, x := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨pb, hpb, rfl⟩
    have hPeq := hLr_P_eq pb hpb
    rcases hunpack pb (Finset.mem_filter.mp hpb).1 with ⟨hbB, _, hsum⟩
    rw [hPeq] at hsum
    exact Finset.mem_filter.mpr ⟨hbB, by linear_combination hsum⟩
  have hKr_le2 : Kr.card ≤ 2 :=
    (Finset.card_le_card hKr_sub_fib).trans (zmod_double_fiber_card_le_two B (u - ∑ x ∈ W, x))
  -- Level r + 1 is EMPTY!
  have hLr1_empty : ∀ pb ∈ hit, pb.1.card ≠ r + 1 := by
    intro pb hpb hcard1
    rcases hunpack pb hpb with ⟨hbB, hPsub, hsum⟩
    have hPsubW : pb.1 ⊆ W := by
      intro x hxP
      have hxB : x ∈ B := Finset.mem_of_mem_erase (hPsub hxP)
      rcases hmem_B_cases x hxB with hxW | hxK
      · exact hxW
      · rcases hlookup x hxK with ⟨pb', hpb'_hit, hpb'x⟩
        rcases hunpack pb' hpb'_hit with ⟨hb'B, hP'sub, hsum'⟩
        have hne : pb.2 ≠ pb'.2 := by
          rw [hpb'x]; exact (Finset.mem_erase.mp (hPsub hxP)).1.symm
        have hstep := hit_step_universal hA h0 hbB hb'B hPsub hP'sub
          (hsum.trans hsum'.symm) hne (hpb'x.symm ▸ hxP)
        have hge' := hP_ge_r pb' hpb'_hit
        omega
    have := Finset.card_le_card hPsubW
    omega
  -- Level r + 2: Lr2 = {pb ∈ hit | |P| = r + 2} -> pb.1 ⊆ W ∪ Kr, and Lr2.card ≤ 1!
  set Lr2 := hit.filter fun pb => pb.1.card = r + 2
  set Kr2 := Lr2.image Prod.snd
  have hLr2_card_eq : Lr2.card = Kr2.card :=
    (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm
  have hLr2_sub : ∀ pb ∈ Lr2, pb.1 ⊆ W ∪ Kr := by
    intro pb hpb x hxP
    rcases Finset.mem_filter.mp hpb with ⟨hpb_hit, hcard2⟩
    rcases hunpack pb hpb_hit with ⟨hbB, hPsub, hsum⟩
    have hxB : x ∈ B := Finset.mem_of_mem_erase (hPsub hxP)
    rcases hmem_B_cases x hxB with hxW | hxK
    · exact Finset.mem_union_left Kr hxW
    · rcases hlookup x hxK with ⟨pb', hpb'_hit, hpb'x⟩
      rcases hunpack pb' hpb'_hit with ⟨hb'B, hP'sub, hsum'⟩
      have hne : pb.2 ≠ pb'.2 := by
        rw [hpb'x]; exact (Finset.mem_erase.mp (hPsub hxP)).1.symm
      have hstep := hit_step_universal hA h0 hbB hb'B hPsub hP'sub
        (hsum.trans hsum'.symm) hne (hpb'x.symm ▸ hxP)
      have hge' := hP_ge_r pb' hpb'_hit
      have hcardr' : pb'.1.card = r := by omega
      exact Finset.mem_union_right W (Finset.mem_image.mpr ⟨pb', Finset.mem_filter.mpr ⟨hpb'_hit, hcardr'⟩, hpb'x⟩)
  have hLr2_le1 : Lr2.card ≤ 1 := by
    by_contra hgt2
    rcases Finset.one_lt_card.mp (by omega : 1 < Lr2.card) with ⟨pb₁, hpb₁_L2, pb₂, hpb₂_L2, hne12⟩
    have hsub1 := hLr2_sub pb₁ hpb₁_L2
    have hsub2 := hLr2_sub pb₂ hpb₂_L2
    have hc1 : pb₁.1.card = r + 2 := (Finset.mem_filter.mp hpb₁_L2).2
    have hc2 : pb₂.1.card = r + 2 := (Finset.mem_filter.mp hpb₂_L2).2
    have hUn_le : (W ∪ Kr).card ≤ W.card + Kr.card := Finset.card_union_le W Kr
    have hKr_eq2 : Kr.card = 2 := by
      have := Finset.card_le_card hsub1; omega
    have hP1_eq : pb₁.1 = W ∪ Kr := Finset.eq_of_subset_of_card_le hsub1 (by omega)
    have hP2_eq : pb₂.1 = W ∪ Kr := Finset.eq_of_subset_of_card_le hsub2 (by omega)
    rcases hunpack pb₁ (Finset.mem_filter.mp hpb₁_L2).1 with ⟨hb₁B, hP₁sub, hsum₁⟩
    rcases hunpack pb₂ (Finset.mem_filter.mp hpb₂_L2).1 with ⟨hb₂B, _, hsum₂⟩
    have hb₁_ne_b₂ : pb₁.2 ≠ pb₂.2 :=
      fun heq => hne12 (hinj (Finset.mem_filter.mp hpb₁_L2).1 (Finset.mem_filter.mp hpb₂_L2).1 heq)
    have h2_12 : 2 * pb₁.2 = 2 * pb₂.2 := by
      have hEq := hsum₁.trans hsum₂.symm
      rw [hP1_eq, hP2_eq] at hEq
      exact add_left_cancel hEq
    rcases Finset.card_eq_two.mp hKr_eq2 with ⟨b_a, b_b, hba_ne_bb, hKr_pair⟩
    have hba_Kr : b_a ∈ Kr := hKr_pair ▸ Finset.mem_insert_self _ _
    have hbb_Kr : b_b ∈ Kr := hKr_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hbaB : b_a ∈ B := (Finset.mem_filter.mp (hKr_sub_fib hba_Kr)).1
    have hbbB : b_b ∈ B := (Finset.mem_filter.mp (hKr_sub_fib hbb_Kr)).1
    have h2ab : 2 * b_a = 2 * b_b :=
      (Finset.mem_filter.mp (hKr_sub_fib hba_Kr)).2.trans (Finset.mem_filter.mp (hKr_sub_fib hbb_Kr)).2.symm
    have hb₁_ne_a : pb₁.2 ≠ b_a := by
      intro h; rw [← h] at hba_Kr
      have : pb₁.2 ∈ pb₁.1 := hP1_eq ▸ Finset.mem_union_right W hba_Kr
      exact (Finset.mem_erase.mp (hP₁sub this)).1 rfl
    have hb₁_ne_b : pb₁.2 ≠ b_b := by
      intro h; rw [← h] at hbb_Kr
      have : pb₁.2 ∈ pb₁.1 := hP1_eq ▸ Finset.mem_union_right W hbb_Kr
      exact (Finset.mem_erase.mp (hP₁sub this)).1 rfl
    exact zmod_no_disjoint_order2_pairs hA h0 hbaB hbbB hb₁B hb₂B hba_ne_bb hb₁_ne_b₂ h2ab h2_12 hb₁_ne_a hb₁_ne_b
  -- Remaining hits hit_ge = {pb ∈ hit | r + 3 ≤ |P|} is NONEMPTY (since hit.card ≥ 4 > 2 + 1)!
  set hit_ge := hit.filter fun pb => r + 3 ≤ pb.1.card
  have hhit_part : hit = Lr ∪ Lr2 ∪ hit_ge := by
    ext pb
    simp only [Lr, Lr2, hit_ge, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hpb
      have hge := hP_ge_r pb hpb
      have hne1 := hLr1_empty pb hpb
      by_cases h0' : pb.1.card = r
      · exact Or.inl (Or.inl ⟨hpb, h0'⟩)
      · by_cases h2' : pb.1.card = r + 2
        · exact Or.inl (Or.inr ⟨hpb, h2'⟩)
        · exact Or.inr ⟨hpb, by omega⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hhit_ge_ne : hit_ge.Nonempty := by
    apply Finset.card_pos.mp
    have hcu : hit.card ≤ Lr.card + Lr2.card + hit_ge.card := by
      rw [hhit_part]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  rcases Finset.exists_min_image hit_ge (fun pb => pb.1.card) hhit_ge_ne with ⟨pbS, hpbS_ge, hminS⟩
  rcases Finset.mem_filter.mp hpbS_ge with ⟨hpbS_hit, hPS_ge⟩
  rcases hunpack pbS hpbS_hit with ⟨hbSB, hPSsub, hsumS⟩
  by_cases hPS3 : pbS.1.card = r + 3
  · have hPS_sub : pbS.1 ⊆ W ∪ Kr := by
      intro x hxP
      have hxB : x ∈ B := Finset.mem_of_mem_erase (hPSsub hxP)
      rcases hmem_B_cases x hxB with hxW | hxK
      · exact Finset.mem_union_left Kr hxW
      · rcases hlookup x hxK with ⟨pb', hpb'_hit, hpb'x⟩
        rcases hunpack pb' hpb'_hit with ⟨hb'B, hP'sub, hsum'⟩
        have hne : pbS.2 ≠ pb'.2 := by
          rw [hpb'x]; exact (Finset.mem_erase.mp (hPSsub hxP)).1.symm
        have hstep := hit_step_universal hA h0 hbSB hb'B hPSsub hP'sub
          (hsumS.trans hsum'.symm) hne (hpb'x.symm ▸ hxP)
        have hge' := hP_ge_r pb' hpb'_hit
        have hne1' := hLr1_empty pb' hpb'_hit
        have hcr' : pb'.1.card = r := by omega
        exact Finset.mem_union_right W (Finset.mem_image.mpr ⟨pb', Finset.mem_filter.mpr ⟨hpb'_hit, hcr'⟩, hpb'x⟩)
    have hle := (Finset.card_le_card hPS_sub).trans (Finset.card_union_le W Kr)
    omega
  · have hPS_sub : pbS.1 ⊆ W ∪ (Kr ∪ Kr2) := by
      intro x hxP
      have hxB : x ∈ B := Finset.mem_of_mem_erase (hPSsub hxP)
      rcases hmem_B_cases x hxB with hxW | hxK
      · exact Finset.mem_union_left _ hxW
      · rcases hlookup x hxK with ⟨pb', hpb'_hit, hpb'x⟩
        rcases hunpack pb' hpb'_hit with ⟨hb'B, hP'sub, hsum'⟩
        have hne : pbS.2 ≠ pb'.2 := by
          rw [hpb'x]; exact (Finset.mem_erase.mp (hPSsub hxP)).1.symm
        have hstep := hit_step_universal hA h0 hbSB hb'B hPSsub hP'sub
          (hsumS.trans hsum'.symm) hne (hpb'x.symm ▸ hxP)
        have hge' := hP_ge_r pb' hpb'_hit
        have hne1' := hLr1_empty pb' hpb'_hit
        by_cases h3' : r + 3 ≤ pb'.1.card
        · have hle := hminS pb' (Finset.mem_filter.mpr ⟨hpb'_hit, h3'⟩)
          omega
        · by_cases hr' : pb'.1.card = r
          · exact Finset.mem_union_right W (Finset.mem_union_left Kr2 (Finset.mem_image.mpr ⟨pb', Finset.mem_filter.mpr ⟨hpb'_hit, hr'⟩, hpb'x⟩))
          · have hr2' : pb'.1.card = r + 2 := by omega
            exact Finset.mem_union_right W (Finset.mem_union_right Kr (Finset.mem_image.mpr ⟨pb', Finset.mem_filter.mpr ⟨hpb'_hit, hr2'⟩, hpb'x⟩))
    have hle1 := (Finset.card_le_card hPS_sub).trans (Finset.card_union_le W (Kr ∪ Kr2))
    have hle2 := Finset.card_union_le Kr Kr2
    omega

/-- **Original Lemma 54B (Parametric Case (b) `r`-Layer Multiplicity Cap, ALL `0 ≤ r ≤ m - 4`):**
    When `bstar ∈ B` satisfies `2 * bstar = 0` (`B' = B.erase bstar`, `|B'| = m - 1`),
    if neither `u` nor `u + bstar` lies in `E'_{< r}` (pairs from `B'` of size `< r`),
    and `r + 4 ≤ B.card`, then `hit_{B'}(u).card ≤ B.card - r - 2` (`= |B'| - r - 1`)! -/
lemma cobalt_caseB_U_nonE_hit_le {N n : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hA : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A)
    {r : ℕ} (hm : r + 4 ≤ (A.erase 0).card)
    {bstar : ZMod N} (hbstarB : bstar ∈ A.erase 0) (hbstar2 : 2 * bstar = 0)
    (u : ZMod N)
    (hu_min : ∀ b ∈ (A.erase 0).erase bstar, ∀ P ⊆ ((A.erase 0).erase bstar).erase b, P.card < r →
      (∑ x ∈ P, x) + 2 * b ≠ u ∧ (∑ x ∈ P, x) + 2 * b ≠ u + bstar) :
    let B := A.erase 0
    let B' := B.erase bstar
    let pairs := B'.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
    (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤ B.card - r - 2 := by
  intro B B' pairs
  have hBm : r + 4 ≤ B.card := hm
  have hB'card : B'.card = B.card - 1 := Finset.card_erase_of_mem hbstarB
  have h2_inj_B' : ∀ b₁ ∈ B', ∀ b₂ ∈ B', 2 * b₁ = 2 * b₂ → b₁ = b₂ := by
    intro b₁ hb₁ b₂ hb₂ h2eq
    by_contra hne
    have hd0 : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hne
    have hd2 : 2 * (b₁ - b₂) = 0 := by rw [mul_sub, h2eq, sub_self]
    have hbs0 : bstar ≠ 0 := (Finset.mem_erase.mp hbstarB).1
    have hEq := zmod_unique_order_two hd0 hd2 hbs0 hbstar2
    have hb₁_eq : b₁ = b₂ + bstar := by linear_combination hEq
    have hb₂_ne_bs : b₂ ≠ bstar := (Finset.mem_erase.mp hb₂).1
    set S1 : Finset (ZMod N) := {b₁}
    set S2 : Finset (ZMod N) := {b₂, bstar}
    have hS1B : S1 ∈ (B.powerset : Set (Finset (ZMod N))) := by
      rw [Finset.mem_coe, Finset.mem_powerset, Finset.singleton_subset_iff]
      exact Finset.mem_of_mem_erase hb₁
    have hS2B : S2 ∈ (B.powerset : Set (Finset (ZMod N))) := by
      rw [Finset.mem_coe, Finset.mem_powerset, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨Finset.mem_of_mem_erase hb₂, hbstarB⟩
    have hsumEq : ∑ x ∈ S1, x = ∑ x ∈ S2, x := by
      rw [Finset.sum_singleton, Finset.sum_pair hb₂_ne_bs]; exact hb₁_eq
    have hSeq := inal_subset_sum_injective hA h0 hS1B hS2B hsumEq
    have : b₂ ∈ S1 := hSeq ▸ Finset.mem_insert_self _ _
    exact hne (Finset.mem_singleton.mp this).symm
  let toggle : Finset (ZMod N) × ZMod N → Finset (ZMod N) × ZMod N := fun pb =>
    (if bstar ∈ pb.1 then pb.1.erase bstar else insert bstar pb.1, pb.2)
  have htoggle_sum : ∀ P : Finset (ZMod N),
      (∑ x ∈ (if bstar ∈ P then P.erase bstar else insert bstar P), x) = (∑ x ∈ P, x) + bstar := by
    intro P
    by_cases h : bstar ∈ P
    · simp only [h, ↓reduceIte]
      have hadd : bstar + ∑ x ∈ P.erase bstar, x = ∑ x ∈ P, x := Finset.add_sum_erase P id h
      have h2 : bstar + bstar = 0 := by rw [← two_mul]; exact hbstar2
      calc ∑ x ∈ P.erase bstar, x
          = (bstar + bstar) + ∑ x ∈ P.erase bstar, x := by rw [h2, zero_add]
        _ = (bstar + ∑ x ∈ P.erase bstar, x) + bstar := by ring
        _ = (∑ x ∈ P, x) + bstar := by rw [hadd]
    · simp only [h, ↓reduceIte]; rw [Finset.sum_insert h, add_comm]
  have htoggle_mem : ∀ pb ∈ pairs, toggle pb ∈ pairs := by
    intro pb hpb
    rcases Finset.mem_biUnion.mp hpb with ⟨b, hbB', hm'⟩
    rcases Finset.mem_image.mp hm' with ⟨P, hP, rfl⟩
    have hbne : bstar ≠ b := (Finset.mem_erase.mp hbB').1.symm
    have hbs_in_Bb : bstar ∈ B.erase b := Finset.mem_erase.mpr ⟨hbne, hbstarB⟩
    refine Finset.mem_biUnion.mpr ⟨b, hbB', Finset.mem_image.mpr ⟨_, ?_, rfl⟩⟩
    rw [Finset.mem_powerset] at hP ⊢
    by_cases h : bstar ∈ P
    · simp only [h, ↓reduceIte]; exact Finset.Subset.trans (Finset.erase_subset _ _) hP
    · simp only [h, ↓reduceIte]; rw [Finset.insert_subset_iff]; exact ⟨hbs_in_Bb, hP⟩
  have htoggle_val : ∀ pb, (∑ x ∈ (toggle pb).1, x) + 2 * (toggle pb).2 =
      ((∑ x ∈ pb.1, x) + 2 * pb.2) + bstar := by
    intro pb; dsimp only [toggle]; rw [htoggle_sum]; ring
  set hit := pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u
  set K := hit.image Prod.snd
  have hinj := hit_snd_injOn hA h0 (B₀ := B') u
  have hcard_eq : hit.card = K.card := (Finset.card_image_of_injOn hinj).symm
  have hunpack : ∀ pb ∈ hit, pb.2 ∈ B' ∧ pb.1 ⊆ B.erase pb.2 ∧ (∑ x ∈ pb.1, x) + 2 * pb.2 = u := by
    intro pb hpb
    rw [Finset.mem_filter] at hpb
    rcases Finset.mem_biUnion.mp hpb.1 with ⟨b, hb, hm'⟩
    rcases Finset.mem_image.mp hm' with ⟨P, hP, rfl⟩
    exact ⟨hb, Finset.mem_powerset.mp hP, hpb.2⟩
  have hKsub : K ⊆ B' := by
    intro b hbK
    rcases Finset.mem_image.mp hbK with ⟨pb, hpb, rfl⟩
    exact (hunpack pb hpb).1
  by_contra hgt
  -- Assume hit.card = K.card ≥ B'.card - r ≥ 3, so W = B' \ K has card ≤ r!
  set W := B' \ K
  have hWcard_le : W.card ≤ r := by
    have h1 : W.card = B'.card - K.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKsub]
    omega
  have hK_ge3 : 3 ≤ K.card := by omega
  have hmem_B'_cases : ∀ x ∈ B', x ∈ W ∨ x ∈ K := by
    intro x hx
    by_cases hxK : x ∈ K
    · exact Or.inr hxK
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxK⟩)
  have hlookup : ∀ b ∈ K, ∃ pb ∈ hit, pb.2 = b := fun b hb => Finset.mem_image.mp hb
  -- Every pb ∈ hit satisfies: r ≤ (pb.1.erase bstar).card (so r ≤ pb.1.card AND bstar ∈ pb.1 → r + 1 ≤ pb.1.card)!
  have hP_erase_ge : ∀ pb ∈ hit, r ≤ (pb.1.erase bstar).card := by
    intro pb hpb
    rcases hunpack pb hpb with ⟨hbB', hPsub, hsum⟩
    have hsub' : pb.1.erase bstar ⊆ B'.erase pb.2 := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxbs, hxP⟩
      rcases Finset.mem_erase.mp (hPsub hxP) with ⟨hxb, hxB⟩
      exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxbs, hxB⟩⟩
    by_contra hlt
    have hlt' : (pb.1.erase bstar).card < r := by omega
    rcases hu_min pb.2 hbB' (pb.1.erase bstar) hsub' hlt' with ⟨hneU, hneUb⟩
    by_cases hbs : bstar ∈ pb.1
    · have hadd : bstar + ∑ x ∈ pb.1.erase bstar, x = ∑ x ∈ pb.1, x := Finset.add_sum_erase pb.1 id hbs
      have h2 : bstar + bstar = 0 := by rw [← two_mul]; exact hbstar2
      apply hneUb
      calc (∑ x ∈ pb.1.erase bstar, x) + 2 * pb.2
          = (bstar + bstar) + ((∑ x ∈ pb.1.erase bstar, x) + 2 * pb.2) := by rw [h2, zero_add]
        _ = ((bstar + ∑ x ∈ pb.1.erase bstar, x) + 2 * pb.2) + bstar := by ring
        _ = ((∑ x ∈ pb.1, x) + 2 * pb.2) + bstar := by rw [hadd]
        _ = u + bstar := by rw [hsum]
    · rw [Finset.erase_eq_of_notMem hbs] at hneU
      exact hneU hsum
  have hP_ge_r : ∀ pb ∈ hit, r ≤ pb.1.card := fun pb hpb =>
    (hP_erase_ge pb hpb).trans (Finset.card_le_card (Finset.erase_subset _ _))
  have hP_ge_r1_of_bs : ∀ pb ∈ hit, bstar ∈ pb.1 → r + 1 ≤ pb.1.card := by
    intro pb hpb hbs
    have := hP_erase_ge pb hpb
    have := Finset.card_erase_of_mem hbs
    have : 1 ≤ pb.1.card := Finset.card_pos.mpr ⟨bstar, hbs⟩
    omega
  -- Level r: Lr = {pb ∈ hit | |P| = r} -> pb.1 = W and Lr.card ≤ 1!
  set Lr := hit.filter fun pb => pb.1.card = r
  set Kr := Lr.image Prod.snd
  have hLr_card_eq : Lr.card = Kr.card :=
    (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm
  have hLr_P_eq : ∀ pb ∈ Lr, pb.1 = W := by
    intro pb hpb
    rcases Finset.mem_filter.mp hpb with ⟨hpb_hit, hcr⟩
    rcases hunpack pb hpb_hit with ⟨hbB', hPsub, hsum⟩
    have hbs_not : bstar ∉ pb.1 := fun hbs => by have := hP_ge_r1_of_bs pb hpb_hit hbs; omega
    have hPsubW : pb.1 ⊆ W := by
      intro x hxP
      have hxB : x ∈ B := Finset.mem_of_mem_erase (hPsub hxP)
      have hxbs : x ≠ bstar := fun h => hbs_not (h ▸ hxP)
      have hxB' : x ∈ B' := Finset.mem_erase.mpr ⟨hxbs, hxB⟩
      rcases hmem_B'_cases x hxB' with hxW | hxK
      · exact hxW
      · rcases hlookup x hxK with ⟨pb', hpb'_hit, hpb'x⟩
        rcases hunpack pb' hpb'_hit with ⟨hb'B', hP'sub, hsum'⟩
        have hne : pb.2 ≠ pb'.2 := by
          rw [hpb'x]; exact (Finset.mem_erase.mp (hPsub hxP)).1.symm
        have hstep := hit_step_universal hA h0 (Finset.mem_of_mem_erase hbB') (Finset.mem_of_mem_erase hb'B')
          hPsub hP'sub (hsum.trans hsum'.symm) hne (hpb'x.symm ▸ hxP)
        have hge' := hP_ge_r pb' hpb'_hit
        omega
    exact Finset.eq_of_subset_of_card_le hPsubW (by omega)
  have hLr_le1 : Lr.card ≤ 1 := by
    by_contra hgt1
    rcases Finset.one_lt_card.mp (by omega : 1 < Lr.card) with ⟨pb₁, h1, pb₂, h2, hne⟩
    have hP1 := hLr_P_eq pb₁ h1
    have hP2 := hLr_P_eq pb₂ h2
    rcases hunpack pb₁ (Finset.mem_filter.mp h1).1 with ⟨hb₁B', _, hsum₁⟩
    rcases hunpack pb₂ (Finset.mem_filter.mp h2).1 with ⟨hb₂B', _, hsum₂⟩
    have h2eq : 2 * pb₁.2 = 2 * pb₂.2 := by
      have h := hsum₁.trans hsum₂.symm; rw [hP1, hP2] at h; exact add_left_cancel h
    have hbEq := h2_inj_B' pb₁.2 hb₁B' pb₂.2 hb₂B' h2eq
    exact hne (hinj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hbEq)
  -- Level r + 1: Lr1 = {pb ∈ hit | |P| = r + 1} -> pb.1 = insert bstar W and Lr1.card ≤ 1!
  set Lr1 := hit.filter fun pb => pb.1.card = r + 1
  set Kr1 := Lr1.image Prod.snd
  have hLr1_card_eq : Lr1.card = Kr1.card :=
    (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm
  have hLr1_P_eq : ∀ pb ∈ Lr1, pb.1 = insert bstar W := by
    intro pb hpb
    rcases Finset.mem_filter.mp hpb with ⟨hpb_hit, hcr1⟩
    rcases hunpack pb hpb_hit with ⟨hbB', hPsub, hsum⟩
    have hPsubIns : pb.1 ⊆ insert bstar W := by
      intro x hxP
      have hxB : x ∈ B := Finset.mem_of_mem_erase (hPsub hxP)
      by_cases hxbs : x = bstar
      · rw [hxbs]; exact Finset.mem_insert_self _ _
      · have hxB' : x ∈ B' := Finset.mem_erase.mpr ⟨hxbs, hxB⟩
        rcases hmem_B'_cases x hxB' with hxW | hxK
        · exact Finset.mem_insert_of_mem hxW
        · rcases hlookup x hxK with ⟨pb', hpb'_hit, hpb'x⟩
          rcases hunpack pb' hpb'_hit with ⟨hb'B', hP'sub, hsum'⟩
          have hne : pb.2 ≠ pb'.2 := by
            rw [hpb'x]; exact (Finset.mem_erase.mp (hPsub hxP)).1.symm
          have hstep := hit_step_universal hA h0 (Finset.mem_of_mem_erase hbB') (Finset.mem_of_mem_erase hb'B')
            hPsub hP'sub (hsum.trans hsum'.symm) hne (hpb'x.symm ▸ hxP)
          have hge' := hP_ge_r pb' hpb'_hit
          omega
    have hcard_ins : (insert bstar W).card ≤ r + 1 := (Finset.card_insert_le bstar W).trans (by omega)
    exact Finset.eq_of_subset_of_card_le hPsubIns (by omega)
  have hLr1_le1 : Lr1.card ≤ 1 := by
    by_contra hgt1
    rcases Finset.one_lt_card.mp (by omega : 1 < Lr1.card) with ⟨pb₁, h1, pb₂, h2, hne⟩
    have hP1 := hLr1_P_eq pb₁ h1
    have hP2 := hLr1_P_eq pb₂ h2
    rcases hunpack pb₁ (Finset.mem_filter.mp h1).1 with ⟨hb₁B', _, hsum₁⟩
    rcases hunpack pb₂ (Finset.mem_filter.mp h2).1 with ⟨hb₂B', _, hsum₂⟩
    have h2eq : 2 * pb₁.2 = 2 * pb₂.2 := by
      have h := hsum₁.trans hsum₂.symm; rw [hP1, hP2] at h; exact add_left_cancel h
    have hbEq := h2_inj_B' pb₁.2 hb₁B' pb₂.2 hb₂B' h2eq
    exact hne (hinj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hbEq)
  -- Remaining hits hit_ge = {pb ∈ hit | r + 2 ≤ |P|} is NONEMPTY (since hit.card ≥ 3 > 1 + 1)!
  set hit_ge := hit.filter fun pb => r + 2 ≤ pb.1.card
  have hhit_part : hit = Lr ∪ Lr1 ∪ hit_ge := by
    ext pb
    simp only [Lr, Lr1, hit_ge, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hpb
      have hge := hP_ge_r pb hpb
      by_cases h0' : pb.1.card = r
      · exact Or.inl (Or.inl ⟨hpb, h0'⟩)
      · by_cases h1' : pb.1.card = r + 1
        · exact Or.inl (Or.inr ⟨hpb, h1'⟩)
        · exact Or.inr ⟨hpb, by omega⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hhit_ge_ne : hit_ge.Nonempty := by
    apply Finset.card_pos.mp
    have hcu : hit.card ≤ Lr.card + Lr1.card + hit_ge.card := by
      rw [hhit_part]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  rcases Finset.exists_min_image hit_ge (fun pb => pb.1.card) hhit_ge_ne with ⟨pbS, hpbS_ge, hminS⟩
  rcases Finset.mem_filter.mp hpbS_ge with ⟨hpbS_hit, hPS_ge⟩
  rcases hunpack pbS hpbS_hit with ⟨hbSB', hPSsub, hsumS⟩
  -- Every x ∈ pbS.1 lies in insert bstar (W ∪ (Kr ∪ Kr1))!
  have hPS_sub_all : pbS.1 ⊆ insert bstar (W ∪ (Kr ∪ Kr1)) := by
    intro x hxP
    have hxB : x ∈ B := Finset.mem_of_mem_erase (hPSsub hxP)
    by_cases hxbs : x = bstar
    · rw [hxbs]; exact Finset.mem_insert_self _ _
    · have hxB' : x ∈ B' := Finset.mem_erase.mpr ⟨hxbs, hxB⟩
      rcases hmem_B'_cases x hxB' with hxW | hxK
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hxW)
      · rcases hlookup x hxK with ⟨pb', hpb'_hit, hpb'x⟩
        rcases hunpack pb' hpb'_hit with ⟨hb'B', hP'sub, hsum'⟩
        have hne : pbS.2 ≠ pb'.2 := by
          rw [hpb'x]; exact (Finset.mem_erase.mp (hPSsub hxP)).1.symm
        have hstep := hit_step_universal hA h0 (Finset.mem_of_mem_erase hbSB') (Finset.mem_of_mem_erase hb'B')
          hPSsub hP'sub (hsumS.trans hsum'.symm) hne (hpb'x.symm ▸ hxP)
        have hge' := hP_ge_r pb' hpb'_hit
        by_cases h2' : r + 2 ≤ pb'.1.card
        · have hle := hminS pb' (Finset.mem_filter.mpr ⟨hpb'_hit, h2'⟩); omega
        · by_cases hr' : pb'.1.card = r
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right W (Finset.mem_union_left Kr1
              (Finset.mem_image.mpr ⟨pb', Finset.mem_filter.mpr ⟨hpb'_hit, hr'⟩, hpb'x⟩)))
          · have hr1' : pb'.1.card = r + 1 := by omega
            exact Finset.mem_insert_of_mem (Finset.mem_union_right W (Finset.mem_union_right Kr
              (Finset.mem_image.mpr ⟨pb', Finset.mem_filter.mpr ⟨hpb'_hit, hr1'⟩, hpb'x⟩)))
  -- Card of insert bstar (W ∪ (Kr ∪ Kr1)) is ≤ r + 3, so pbS.1.card ∈ {r + 2, r + 3}!
  have hPS_le3 : pbS.1.card ≤ r + 3 := by
    have h1 := (Finset.card_le_card hPS_sub_all).trans (Finset.card_insert_le _ _)
    have h2 := Finset.card_union_le W (Kr ∪ Kr1)
    have h3 := Finset.card_union_le Kr Kr1
    omega
  -- Helper: if bstar ∈ pbS.1 AND ∃ pb0 ∈ Lr with pb0.2 ∈ pbS.1, toggling BOTH kills pbS via hit_step_universal!
  have hkill_toggle : bstar ∈ pbS.1 → (∃ pb0 ∈ Lr, pb0.2 ∈ pbS.1) → False := by
    rintro hbs_in ⟨pb0, hpb0_Lr, hb0_in_PS⟩
    rcases Finset.mem_filter.mp hpb0_Lr with ⟨hpb0_hit, hP0_card⟩
    rcases hunpack pb0 hpb0_hit with ⟨hb0B', _, hsum0⟩
    have hneS0 : pbS.2 ≠ pb0.2 := (Finset.mem_erase.mp (hPSsub hb0_in_PS)).1.symm
    have hbs_not_P0 : bstar ∉ pb0.1 := fun hbs => by have := hP_ge_r1_of_bs pb0 hpb0_hit hbs; omega
    have htS_mem := htoggle_mem pbS (Finset.mem_filter.mp hpbS_hit).1
    have ht0_mem := htoggle_mem pb0 (Finset.mem_filter.mp hpb0_hit).1
    have htS_P : (toggle pbS).1 = pbS.1.erase bstar := by
      simp only [toggle, hbs_in, ↓reduceIte]
    have ht0_P : (toggle pb0).1 = insert bstar pb0.1 := by
      simp only [toggle, hbs_not_P0, ↓reduceIte]
    have htS_sub : (toggle pbS).1 ⊆ B.erase pbS.2 := by
      rcases Finset.mem_biUnion.mp htS_mem with ⟨b, _, hm'⟩
      rcases Finset.mem_image.mp hm' with ⟨P, hP, hEq⟩
      have h1 : P = (toggle pbS).1 := congrArg Prod.fst hEq
      have h2 : b = pbS.2 := congrArg Prod.snd hEq
      rw [← h1, ← h2]; exact Finset.mem_powerset.mp hP
    have ht0_sub : (toggle pb0).1 ⊆ B.erase pb0.2 := by
      rcases Finset.mem_biUnion.mp ht0_mem with ⟨b, _, hm'⟩
      rcases Finset.mem_image.mp hm' with ⟨P, hP, hEq⟩
      have h1 : P = (toggle pb0).1 := congrArg Prod.fst hEq
      have h2 : b = pb0.2 := congrArg Prod.snd hEq
      rw [← h1, ← h2]; exact Finset.mem_powerset.mp hP
    have htsum : (∑ x ∈ (toggle pbS).1, x) + 2 * pbS.2 = (∑ x ∈ (toggle pb0).1, x) + 2 * pb0.2 := by
      have h1 := htoggle_val pbS
      have h2 := htoggle_val pb0
      dsimp only [toggle] at h1 h2 ⊢
      rw [h1, h2, hsumS, hsum0]
    have hb0_in_tS : pb0.2 ∈ (toggle pbS).1 := by
      rw [htS_P]; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb0B').1, hb0_in_PS⟩
    have hstepT := hit_step_universal hA h0 (Finset.mem_of_mem_erase hbSB') (Finset.mem_of_mem_erase hb0B')
      htS_sub ht0_sub htsum hneS0 hb0_in_tS
    rw [htS_P, ht0_P, Finset.card_erase_of_mem hbs_in, Finset.card_insert_of_notMem hbs_not_P0] at hstepT
    omega
  -- Now prove both bstar ∈ pbS.1 AND ∃ pb0 ∈ Lr, pb0.2 ∈ pbS.1 in BOTH cases |P*| = r + 2 and |P*| = r + 3!
  by_cases hPS2 : pbS.1.card = r + 2
  · -- When |P*| = r + 2, P* cannot contain any x ∈ Kr1 ((r+1)+2 = r+3 > r+2), so P* ⊆ insert bstar (W ∪ Kr)!
    have hPS_sub2 : pbS.1 ⊆ insert bstar (W ∪ Kr) := by
      intro x hxP
      have hxB : x ∈ B := Finset.mem_of_mem_erase (hPSsub hxP)
      by_cases hxbs : x = bstar
      · rw [hxbs]; exact Finset.mem_insert_self _ _
      · have hxB' : x ∈ B' := Finset.mem_erase.mpr ⟨hxbs, hxB⟩
        rcases hmem_B'_cases x hxB' with hxW | hxK
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hxW)
        · rcases hlookup x hxK with ⟨pb', hpb'_hit, hpb'x⟩
          rcases hunpack pb' hpb'_hit with ⟨hb'B', hP'sub, hsum'⟩
          have hne : pbS.2 ≠ pb'.2 := by
            rw [hpb'x]; exact (Finset.mem_erase.mp (hPSsub hxP)).1.symm
          have hstep := hit_step_universal hA h0 (Finset.mem_of_mem_erase hbSB') (Finset.mem_of_mem_erase hb'B')
            hPSsub hP'sub (hsumS.trans hsum'.symm) hne (hpb'x.symm ▸ hxP)
          have hge' := hP_ge_r pb' hpb'_hit
          have hcr' : pb'.1.card = r := by omega
          exact Finset.mem_insert_of_mem (Finset.mem_union_right W
            (Finset.mem_image.mpr ⟨pb', Finset.mem_filter.mpr ⟨hpb'_hit, hcr'⟩, hpb'x⟩))
    have hbs_in : bstar ∈ pbS.1 := by
      by_contra hnb
      have hsub : pbS.1 ⊆ W ∪ Kr := fun x hx => by
        rcases Finset.mem_insert.mp (hPS_sub2 hx) with hEq | hRest
        · exact False.elim (hnb (hEq ▸ hx))
        · exact hRest
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le W Kr)
      omega
    have hKr_in : ∃ pb0 ∈ Lr, pb0.2 ∈ pbS.1 := by
      by_contra hno
      have hsub : pbS.1 ⊆ insert bstar W := fun x hx => by
        rcases Finset.mem_insert.mp (hPS_sub2 hx) with hEq | hRest
        · rw [hEq]; exact Finset.mem_insert_self _ _
        · rcases Finset.mem_union.mp hRest with hxW | hxKr
          · exact Finset.mem_insert_of_mem hxW
          · rcases Finset.mem_image.mp hxKr with ⟨pb0, hpb0, rfl⟩
            exact False.elim (hno ⟨pb0, hpb0, hx⟩)
      have := (Finset.card_le_card hsub).trans (Finset.card_insert_le bstar W)
      omega
    exact hkill_toggle hbs_in hKr_in
  · -- When |P*| = r + 3, P* ⊆ insert bstar (W ∪ (Kr ∪ Kr1)) of card ≤ r + 3 forces bstar ∈ P* AND Kr ∩ P* ≠ ∅!
    have hPS3 : pbS.1.card = r + 3 := by omega
    have hbs_in : bstar ∈ pbS.1 := by
      by_contra hnb
      have hsub : pbS.1 ⊆ W ∪ (Kr ∪ Kr1) := fun x hx => by
        rcases Finset.mem_insert.mp (hPS_sub_all hx) with hEq | hRest
        · exact False.elim (hnb (hEq ▸ hx))
        · exact hRest
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le W (Kr ∪ Kr1))
      have h2 := Finset.card_union_le Kr Kr1
      omega
    have hKr_in : ∃ pb0 ∈ Lr, pb0.2 ∈ pbS.1 := by
      by_contra hno
      have hsub : pbS.1 ⊆ insert bstar (W ∪ Kr1) := fun x hx => by
        rcases Finset.mem_insert.mp (hPS_sub_all hx) with hEq | hRest
        · rw [hEq]; exact Finset.mem_insert_self _ _
        · rcases Finset.mem_union.mp hRest with hxW | hxKK
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hxW)
          · rcases Finset.mem_union.mp hxKK with hxKr | hxKr1
            · rcases Finset.mem_image.mp hxKr with ⟨pb0, hpb0, rfl⟩
              exact False.elim (hno ⟨pb0, hpb0, hx⟩)
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hxKr1)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have h2 := Finset.card_union_le W Kr1
      omega
    exact hkill_toggle hbs_in hKr_in

/-- Exact `j`-layer residue set: `{∑ P + 2*b : b ∈ B₀, P ⊆ B₀ \ {b}, |P| = j}`. -/
def layerSet {N : ℕ} (B₀ : Finset (ZMod N)) (j : ℕ) : Finset (ZMod N) :=
  B₀.biUnion fun b => ((B₀.erase b).powersetCard j).image fun P => (∑ x ∈ P, x) + 2 * b

/-- Cumulative `< r` residue set: `⋃_{j < r} layerSet B₀ j`. -/
def cumLayerSet {N : ℕ} (B₀ : Finset (ZMod N)) (r : ℕ) : Finset (ZMod N) :=
  (Finset.range r).biUnion (layerSet B₀)

lemma layerSet_card_le {N : ℕ} (B₀ : Finset (ZMod N)) (j : ℕ) :
    (layerSet B₀ j).card ≤ B₀.card * (B₀.card - 1).choose j := by
  unfold layerSet
  calc (B₀.biUnion fun b => ((B₀.erase b).powersetCard j).image fun P => (∑ x ∈ P, x) + 2 * b).card
      ≤ ∑ b ∈ B₀, (((B₀.erase b).powersetCard j).image fun P => (∑ x ∈ P, x) + 2 * b).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ b ∈ B₀, ((B₀.erase b).powersetCard j).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = ∑ _b ∈ B₀, (B₀.card - 1).choose j := Finset.sum_congr rfl fun b hb => by
          rw [Finset.card_powersetCard, Finset.card_erase_of_mem hb]
    _ = B₀.card * (B₀.card - 1).choose j := by rw [Finset.sum_const, smul_eq_mul]

lemma cumLayerSet_card_le {N : ℕ} (B₀ : Finset (ZMod N)) (r : ℕ) :
    (cumLayerSet B₀ r).card ≤ ∑ j ∈ Finset.range r, B₀.card * (B₀.card - 1).choose j := by
  unfold cumLayerSet
  calc ((Finset.range r).biUnion (layerSet B₀)).card
      ≤ ∑ j ∈ Finset.range r, (layerSet B₀ j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range r, B₀.card * (B₀.card - 1).choose j :=
          Finset.sum_le_sum fun j _ => layerSet_card_le B₀ j

/-- Double-sum identity: `∑ r ∈ range R, ∑ j ∈ range (r + 1), f j = ∑ j ∈ range R, (R - j) * f j`. -/
lemma sum_range_triangular (R : ℕ) (f : ℕ → ℕ) :
    (∑ r ∈ Finset.range R, ∑ j ∈ Finset.range (r + 1), f j) =
    ∑ j ∈ Finset.range R, (R - j) * f j := by
  induction R with
  | zero => simp
  | succ k ih =>
    have h1 : k + 1 - k = 1 := by omega
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, h1, one_mul]
    have hshift : (∑ j ∈ Finset.range k, (k - j) * f j) + (∑ j ∈ Finset.range k, f j) =
        ∑ j ∈ Finset.range k, (k + 1 - j) * f j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, add_mul, one_mul]
    omega

/-- Self-contained absorption identity `(b + 1) * (a + 1).choose (b + 1) = (a + 1) * a.choose b`. -/
lemma succ_mul_choose_succ : ∀ a b : ℕ, (b + 1) * (a + 1).choose (b + 1) = (a + 1) * a.choose b
  | 0, 0 => by decide
  | 0, b + 1 => by
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < b + 1),
          Nat.choose_eq_zero_of_lt (by omega : 1 < b + 1 + 1), mul_zero, mul_zero]
  | a + 1, 0 => by simp
  | a + 1, b + 1 => by
      have h1 := succ_mul_choose_succ a b
      have h2 := succ_mul_choose_succ a (b + 1)
      have h3 : (a + 1).choose (b + 1) = a.choose b + a.choose (b + 1) := Nat.choose_succ_succ a b
      have h4 : (a + 1 + 1).choose (b + 1 + 1) = (a + 1).choose (b + 1) + (a + 1).choose (b + 1 + 1) :=
        Nat.choose_succ_succ (a + 1) (b + 1)
      calc (b + 1 + 1) * (a + 1 + 1).choose (b + 1 + 1)
          = (b + 1 + 1) * ((a + 1).choose (b + 1) + (a + 1).choose (b + 1 + 1)) := by rw [h4]
        _ = (b + 1) * (a + 1).choose (b + 1) + (a + 1).choose (b + 1) +
            (b + 1 + 1) * (a + 1).choose (b + 1 + 1) := by ring
        _ = (a + 1) * a.choose b + (a + 1).choose (b + 1) + (a + 1) * a.choose (b + 1) := by rw [h1, h2]
        _ = (a + 1) * (a.choose b + a.choose (b + 1)) + (a + 1).choose (b + 1) := by ring
        _ = (a + 1) * (a + 1).choose (b + 1) + (a + 1).choose (b + 1) := by rw [← h3]
        _ = (a + 1 + 1) * (a + 1).choose (b + 1) := by ring

/-- Binomial term comparison powering Case (b) → Case (a) unification:
    Whenever `2 * (j + 1) ≤ m`, `2 * (m - 1) * (m - 2).choose j ≤ m * (m - 1).choose (j + 1)`! -/
lemma caseB_layer_le_caseA_shifted {m j : ℕ} (h2 : 2 * (j + 1) ≤ m) :
    2 * (m - 1) * (m - 2).choose j ≤ m * (m - 1).choose (j + 1) := by
  have hm2 : 2 ≤ m := by omega
  have hrec : (j + 1) * (m - 1).choose (j + 1) = (m - 1) * (m - 2).choose j := by
    have h1 := succ_mul_choose_succ (m - 2) j
    have hm1 : m - 2 + 1 = m - 1 := by omega
    rw [hm1] at h1
    exact h1
  calc 2 * (m - 1) * (m - 2).choose j
      = 2 * ((m - 1) * (m - 2).choose j) := by ring
    _ = 2 * ((j + 1) * (m - 1).choose (j + 1)) := by rw [← hrec]
    _ = (2 * (j + 1)) * (m - 1).choose (j + 1) := by ring
    _ ≤ m * (m - 1).choose (j + 1) := Nat.mul_le_mul_right _ h2

end ParametricRLayerLemmas

/-- **MAIN ORIGINAL THEOREM 54 (Cobalt Universal Parametric `R`-Layer Lower Bound):**
    For EVERY `n ≥ 6` (`m = n - 1`), EVERY integer cutoff `R` with `1 ≤ R`, `R + 4 ≤ m`, and
    `2 * (R - 1) ≤ m`, and EVERY `[NeZero N]` and `ValidFonSet N n A`:
      `2 ^ m ≤ N` AND
      `2 ^ m - 1 ≤ (m - R - 1) * (N - 2 ^ m) + ∑ j ∈ Finset.range R, (R - j) * m * (m - 1).choose j`! -/
theorem cobalt_parametric_R_layer_bound {N n R : ℕ} [NeZero N]
    (hR1 : 1 ≤ R) (hRm : R + 4 ≤ n - 1) (h2R : 2 * (R - 1) ≤ n - 1)
    {A : Finset (ZMod N)} (hA : ValidFonSet N n A) :
    let m := n - 1
    2 ^ m ≤ N ∧
    2 ^ m - 1 ≤ (m - R - 1) * (N - 2 ^ m) +
      ∑ j ∈ Finset.range R, (R - j) * m * (m - 1).choose j := by
  intro m
  have hm5 : 5 ≤ m := by dsimp only [m]; omega
  have hne : A.Nonempty := Finset.card_pos.mp (by rw [hA.1]; omega)
  rcases hne with ⟨a₀, ha₀⟩
  let A' := A.image (· + (-a₀))
  have hA' : ValidFonSet N n A' := validFonSet_translate hA (-a₀)
  have h0 : (0 : ZMod N) ∈ A' := Finset.mem_image.mpr ⟨a₀, ha₀, add_neg_cancel a₀⟩
  set B := A'.erase 0
  have hBm : B.card = m := by rw [Finset.card_erase_of_mem h0, hA'.1]
  have hinj := inal_subset_sum_injective hA' h0
  set C : Finset (ZMod N) := B.powerset.image (fun Q => ∑ x ∈ Q, x)
  have hCcard : C.card = 2 ^ m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_powerset, hBm]
  set U : Finset (ZMod N) := Finset.univ \ C
  have hUN : 2 ^ m + U.card = N := by
    have h1 : U.card + C.card = (Finset.univ : Finset (ZMod N)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
    rw [Finset.card_univ, ZMod.card, hCcard] at h1
    omega
  have h2m_le_N : 2 ^ m ≤ N := by omega
  have hU_eq : U.card = N - 2 ^ m := by omega
  refine ⟨h2m_le_N, ?_⟩
  rw [← hU_eq]
  -- Helper: pairs(B₀).card and C/U split
  have hpairs_split : ∀ B₀ : Finset (ZMod N), B₀ ⊆ B →
      let pairs := B₀.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
      pairs.card = B₀.card * 2 ^ (m - 1) ∧
      pairs.card =
        (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card +
        (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ U).card ∧
      (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ U).card =
        ∑ u ∈ U, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card := by
    intro B₀ hB₀_sub pairs
    have hdisj : Set.PairwiseDisjoint (B₀ : Set (ZMod N))
        (fun b => (B.erase b).powerset.image fun P => (P, b)) := by
      intro b₁ _ b₂ _ hne'
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨P₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨P₂, _, h2⟩
      exact hne' (congrArg Prod.snd h2).symm
    have hcard_p : pairs.card = B₀.card * 2 ^ (m - 1) := by
      rw [Finset.card_biUnion hdisj]
      have hterm : ∀ b ∈ B₀, ((B.erase b).powerset.image fun P => (P, b)).card = 2 ^ (m - 1) := by
        intro b hb
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
            Finset.card_powerset, Finset.card_erase_of_mem (hB₀_sub hb), hBm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hsplit : pairs.card =
        (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card +
        (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ U).card := by
      have hfilt : pairs.filter (fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ U) =
          pairs.filter (fun pb => ¬ ((∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C)) :=
        Finset.filter_congr fun pb _ => by simp [U]
      rw [hfilt]; exact (Finset.card_filter_add_card_filter_not _).symm
    have hfibU : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ U).card =
        ∑ u ∈ U, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext pb; simp [and_comm]
      · intro u₁ _ u₂ _ hne'
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro pb h₁ h₂
        rw [Finset.mem_filter] at h₁ h₂
        exact hne' (h₁.2.symm.trans h₂.2)
    exact ⟨hcard_p, hsplit, hfibU⟩
  -- Dichotomy: Case (a) ∀ b ∈ B, 2*b ≠ 0; Case (b) ∃ b* ∈ B, 2*b* = 0!
  by_cases hcaseA : ∀ b ∈ B, 2 * b ≠ 0
  · -- CASE (a): B₀ = B
    rcases hpairs_split B (Finset.Subset.refl B) with ⟨hcard_p, hsplit, hfibU⟩
    set pairs := B.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
    have hC_bound : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card ≤
        m * 2 ^ (m - 1) - (2 ^ m - 1) := by
      have hfibC : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card =
          ∑ Q ∈ B.powerset, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ Q, x).card := by
        have h1 : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card =
            ∑ c ∈ C, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = c).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext pb; simp [and_comm]
          · intro c₁ _ c₂ _ hne'
            change Disjoint _ _; rw [Finset.disjoint_left]
            intro pb h₁ h₂; rw [Finset.mem_filter] at h₁ h₂
            exact hne' (h₁.2.symm.trans h₂.2)
        rw [h1, Finset.sum_image hinj]
      rw [hfibC]
      calc ∑ Q ∈ B.powerset, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ Q, x).card
          ≤ ∑ Q ∈ B.powerset, ((B \ Q).card - 1) :=
              Finset.sum_le_sum fun Q hQ => sitjar_lem_G2 hA' h0 (Finset.Subset.refl B) hcaseA (Finset.mem_powerset.mp hQ)
        _ = B.card * 2 ^ (B.card - 1) - (2 ^ B.card - 1) := sum_powerset_card_sdiff_sub_one B
        _ = m * 2 ^ (m - 1) - (2 ^ m - 1) := by rw [hBm]
    -- Pointwise telescopic bound on EVERY u ∈ U:
    --   |hit(u)| ≤ (m - R - 1) + ∑ r ∈ range R, if u ∈ cumLayerSet B (r + 1) then 1 else 0
    have hpt_u : ∀ u ∈ U,
        (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤
          (m - R - 1) + ∑ r ∈ Finset.range R, if u ∈ cumLayerSet B (r + 1) then 1 else 0 := by
      intro u _
      -- Induction on K = 0..R? Even cleaner: case split on whether ∃ j < R with u ∈ layerSet B j!
      by_cases hex : ∃ j ∈ Finset.range R, u ∈ layerSet B j
      · -- Pick minimum j0 < R such that u ∈ layerSet B j0!
        set Jset := (Finset.range R).filter fun j => u ∈ layerSet B j
        have hJne : Jset.Nonempty := by
          rcases hex with ⟨j, hjR, hju⟩
          exact ⟨j, Finset.mem_filter.mpr ⟨hjR, hju⟩⟩
        rcases Finset.exists_min_image Jset id hJne with ⟨j0, hj0_in, hj0_min⟩
        rcases Finset.mem_filter.mp hj0_in with ⟨hj0R, hj0u⟩
        have hj0_lt : j0 < R := Finset.mem_range.mp hj0R
        -- u ∉ E_{< j0} by minimality of j0!
        have hu_min_j0 : ∀ b ∈ A'.erase 0, ∀ P ⊆ (A'.erase 0).erase b, P.card < j0 → (∑ x ∈ P, x) + 2 * b ≠ u := by
          intro b hbB P hPsub hPlt hsum
          have hu_in : u ∈ layerSet B P.card := by
            unfold layerSet
            exact Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨hPsub, rfl⟩, hsum⟩⟩
          have hP_in_J : P.card ∈ Jset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hu_in⟩
          have hle_j : j0 ≤ P.card := hj0_min P.card hP_in_J
          omega
        have hhit_j0 : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤ m - j0 - 1 := by
          have h := cobalt_caseA_U_nonE_hit_le hA' h0 (r := j0) (by rw [hBm]; omega) u hu_min_j0
          simpa [B, pairs, hBm] using h
        -- For every r ∈ [j0 .. R - 1], u ∈ cumLayerSet B (r + 1), contributing ≥ R - j0 to the sum!
        have hsum_ge : R - j0 ≤ ∑ r ∈ Finset.range R, if u ∈ cumLayerSet B (r + 1) then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hsub : Finset.Ico j0 R ⊆ (Finset.range R).filter fun r => u ∈ cumLayerSet B (r + 1) := by
            intro r hr
            rcases Finset.mem_Ico.mp hr with ⟨hj0r, hrR⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrR, ?_⟩
            unfold cumLayerSet
            exact Finset.mem_biUnion.mpr ⟨j0, Finset.mem_range.mpr (by omega), hj0u⟩
          have hle := Finset.card_le_card hsub
          rwa [Nat.card_Ico] at hle
        omega
      · -- u ∉ layerSet B j for ALL j < R => u ∉ E_{< R} => |hit(u)| ≤ m - R - 1!
        have hu_min_R : ∀ b ∈ A'.erase 0, ∀ P ⊆ (A'.erase 0).erase b, P.card < R → (∑ x ∈ P, x) + 2 * b ≠ u := by
          intro b hbB P hPsub hPlt hsum
          apply hex
          refine ⟨P.card, Finset.mem_range.mpr hPlt, ?_⟩
          unfold layerSet
          exact Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨hPsub, rfl⟩, hsum⟩⟩
        have hhit_R : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤ m - R - 1 := by
          have h := cobalt_caseA_U_nonE_hit_le hA' h0 (r := R) (by rw [hBm]; omega) u hu_min_R
          simpa [B, pairs, hBm] using h
        omega
    -- Sum hpt_u over u ∈ U and swap summation order!
    have hU_upper : ∑ u ∈ U, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤
        (m - R - 1) * U.card + ∑ j ∈ Finset.range R, (R - j) * m * (m - 1).choose j := by
      calc ∑ u ∈ U, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card
          ≤ ∑ u ∈ U, ((m - R - 1) + ∑ r ∈ Finset.range R, if u ∈ cumLayerSet B (r + 1) then 1 else 0) :=
              Finset.sum_le_sum hpt_u
        _ = U.card * (m - R - 1) + ∑ u ∈ U, ∑ r ∈ Finset.range R, if u ∈ cumLayerSet B (r + 1) then 1 else 0 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ = (m - R - 1) * U.card + ∑ r ∈ Finset.range R, ∑ u ∈ U, if u ∈ cumLayerSet B (r + 1) then 1 else 0 := by
              rw [mul_comm U.card, Finset.sum_comm]
        _ ≤ (m - R - 1) * U.card + ∑ r ∈ Finset.range R, (cumLayerSet B (r + 1)).card := by
              refine Nat.add_le_add_left (Finset.sum_le_sum fun r _ => ?_) _
              rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
              exact Finset.card_le_card Finset.inter_subset_right
        _ ≤ (m - R - 1) * U.card + ∑ r ∈ Finset.range R, ∑ j ∈ Finset.range (r + 1), m * (m - 1).choose j := by
              refine Nat.add_le_add_left (Finset.sum_le_sum fun r _ => ?_) _
              have h := cumLayerSet_card_le B (r + 1)
              rwa [hBm] at h
        _ = (m - R - 1) * U.card + ∑ j ∈ Finset.range R, (R - j) * m * (m - 1).choose j := by
              rw [sum_range_triangular R (fun j => m * (m - 1).choose j)]
              congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    have hpow_le : 2 ^ m - 1 ≤ m * 2 ^ (m - 1) := by
      have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have hge2 : 2 * 2 ^ (m - 1) ≤ m * 2 ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [hBm] at hcard_p
    omega
  · -- CASE (b): ∃ b* ∈ B with 2*b* = 0; take B' = B.erase b* and cutoff R_B = R - 1!
    have hexB : ∃ b ∈ B, 2 * b = 0 := by
      by_contra hno
      exact hcaseA fun b hb h2 => hno ⟨b, hb, h2⟩
    rcases hexB with ⟨bstar, hbstarB, hbstar2⟩
    set B' := B.erase bstar
    have hB'card : B'.card = m - 1 := by rw [Finset.card_erase_of_mem hbstarB, hBm]
    have hB'n2 : ∀ b ∈ B', 2 * b ≠ 0 := by
      intro b hb h2b
      have hneq : b ≠ bstar := (Finset.mem_erase.mp hb).1
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb)).1
      have hbs0 : bstar ≠ 0 := (Finset.mem_erase.mp hbstarB).1
      exact hneq (zmod_unique_order_two hb0 h2b hbs0 hbstar2)
    rcases hpairs_split B' (Finset.erase_subset _ _) with ⟨hcard_p, hsplit, hfibU⟩
    set pairs := B'.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
    -- Toggle symmetry on C (exact same as Sitjar Case b)
    have hsym_k : ∀ Q : Finset (ZMod N), Q ⊆ B' →
        (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ Q, x).card =
        (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ insert bstar Q, x).card := by
      intro Q hQB'
      have hbs_not_Q : bstar ∉ Q := fun h => (Finset.mem_erase.mp (hQB' h)).1 rfl
      let toggle : Finset (ZMod N) × ZMod N → Finset (ZMod N) × ZMod N := fun pb =>
        (if bstar ∈ pb.1 then pb.1.erase bstar else insert bstar pb.1, pb.2)
      have htoggle_sum : ∀ P : Finset (ZMod N),
          (∑ x ∈ (if bstar ∈ P then P.erase bstar else insert bstar P), x) = (∑ x ∈ P, x) + bstar := by
        intro P
        by_cases h : bstar ∈ P
        · simp only [h, ↓reduceIte]
          have hadd : bstar + ∑ x ∈ P.erase bstar, x = ∑ x ∈ P, x := Finset.add_sum_erase P id h
          have h2 : bstar + bstar = 0 := by rw [← two_mul]; exact hbstar2
          calc ∑ x ∈ P.erase bstar, x
              = (bstar + bstar) + ∑ x ∈ P.erase bstar, x := by rw [h2, zero_add]
            _ = (bstar + ∑ x ∈ P.erase bstar, x) + bstar := by ring
            _ = (∑ x ∈ P, x) + bstar := by rw [hadd]
        · simp only [h, ↓reduceIte]; rw [Finset.sum_insert h, add_comm]
      have htoggle_invol : ∀ pb, toggle (toggle pb) = pb := by
        intro pb; dsimp only [toggle]
        by_cases h : bstar ∈ pb.1
        · simp only [h, Finset.notMem_erase, ↓reduceIte, Finset.insert_erase h]
        · simp only [h, Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert h]
      have htoggle_mem : ∀ pb ∈ pairs, toggle pb ∈ pairs := by
        intro pb hpb
        rcases Finset.mem_biUnion.mp hpb with ⟨b, hbB', hm'⟩
        rcases Finset.mem_image.mp hm' with ⟨P, hP, rfl⟩
        have hbne : bstar ≠ b := (Finset.mem_erase.mp hbB').1.symm
        have hbs_in_Bb : bstar ∈ B.erase b := Finset.mem_erase.mpr ⟨hbne, hbstarB⟩
        refine Finset.mem_biUnion.mpr ⟨b, hbB', Finset.mem_image.mpr ⟨_, ?_, rfl⟩⟩
        rw [Finset.mem_powerset] at hP ⊢
        by_cases h : bstar ∈ P
        · simp only [h, ↓reduceIte]; exact Finset.Subset.trans (Finset.erase_subset _ _) hP
        · simp only [h, ↓reduceIte]; rw [Finset.insert_subset_iff]; exact ⟨hbs_in_Bb, hP⟩
      refine Finset.card_bij (fun pb _ => toggle pb) ?_ ?_ ?_
      · intro pb hpb
        rw [Finset.mem_filter] at hpb ⊢
        refine ⟨htoggle_mem pb hpb.1, ?_⟩
        dsimp only [toggle]; rw [htoggle_sum, Finset.sum_insert hbs_not_Q]
        calc ((∑ x ∈ pb.1, x) + bstar) + 2 * pb.2
            = ((∑ x ∈ pb.1, x) + 2 * pb.2) + bstar := by ring
          _ = (∑ x ∈ Q, x) + bstar := by rw [hpb.2]
          _ = bstar + ∑ x ∈ Q, x := add_comm _ _
      · intro pb₁ _ pb₂ _ heq
        have := congrArg toggle heq; simpa [htoggle_invol] using this
      · intro pb hpb
        refine ⟨toggle pb, ?_, htoggle_invol pb⟩
        rw [Finset.mem_filter] at hpb ⊢
        refine ⟨htoggle_mem pb hpb.1, ?_⟩
        dsimp only [toggle]; rw [htoggle_sum, Finset.sum_insert hbs_not_Q] at *
        have h2 : bstar + bstar = 0 := by rw [← two_mul]; exact hbstar2
        calc ((∑ x ∈ pb.1, x) + bstar) + 2 * pb.2
            = ((∑ x ∈ pb.1, x) + 2 * pb.2) + bstar := by ring
          _ = (bstar + ∑ x ∈ Q, x) + bstar := by rw [hpb.2]
          _ = (bstar + bstar) + ∑ x ∈ Q, x := by ring
          _ = ∑ x ∈ Q, x := by rw [h2, zero_add]
    have hC_bound : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card ≤
        (m - 1) * 2 ^ (m - 1) - (2 ^ m - 2) := by
      have hfibC : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card =
          ∑ Q ∈ B.powerset, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ Q, x).card := by
        have h1 : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card =
            ∑ c ∈ C, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = c).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext pb; simp [and_comm]
          · intro c₁ _ c₂ _ hne'
            change Disjoint _ _; rw [Finset.disjoint_left]
            intro pb h₁ h₂; rw [Finset.mem_filter] at h₁ h₂
            exact hne' (h₁.2.symm.trans h₂.2)
        rw [h1, Finset.sum_image hinj]
      rw [hfibC]
      have hpart : B.powerset = B'.powerset ∪ (B'.powerset.image (insert bstar)) := by
        ext Q; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hQB
          by_cases h : bstar ∈ Q
          · right; exact ⟨Q.erase bstar, Finset.erase_subset_erase bstar hQB, Finset.insert_erase h⟩
          · left; intro x hx; exact Finset.mem_erase.mpr ⟨fun hxb => h (hxb ▸ hx), hQB hx⟩
        · rintro (hQB' | ⟨R', hRB', rfl⟩)
          · exact Finset.Subset.trans hQB' (Finset.erase_subset _ _)
          · rw [Finset.insert_subset_iff]; exact ⟨hbstarB, Finset.Subset.trans hRB' (Finset.erase_subset _ _)⟩
      have hdisj_p : Disjoint B'.powerset (B'.powerset.image (insert bstar)) := by
        rw [Finset.disjoint_left]; intro Q h1 h2
        rcases Finset.mem_image.mp h2 with ⟨R', _, rfl⟩
        exact (Finset.mem_erase.mp (Finset.mem_powerset.mp h1 (Finset.mem_insert_self bstar R'))).1 rfl
      have hinj_ins : Set.InjOn (insert bstar) (B'.powerset : Set (Finset (ZMod N))) := by
        intro R₁ h₁ R₂ h₂ heq
        rw [Finset.mem_coe, Finset.mem_powerset] at h₁ h₂
        have hn₁ : bstar ∉ R₁ := fun h => (Finset.mem_erase.mp (h₁ h)).1 rfl
        have hn₂ : bstar ∉ R₂ := fun h => (Finset.mem_erase.mp (h₂ h)).1 rfl
        have := congrArg (fun S => S.erase bstar) heq
        simpa [Finset.erase_insert hn₁, Finset.erase_insert hn₂] using this
      rw [hpart, Finset.sum_union hdisj_p, Finset.sum_image hinj_ins]
      have hsum_eq2 :
          (∑ Q ∈ B'.powerset, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ Q, x).card) +
          (∑ Q ∈ B'.powerset, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ insert bstar Q, x).card) =
          2 * ∑ Q ∈ B'.powerset, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ insert bstar Q, x).card := by
        have h1 := Finset.sum_congr rfl fun Q (hQ : Q ∈ B'.powerset) => hsym_k Q (Finset.mem_powerset.mp hQ)
        rw [h1, two_mul]
      rw [hsum_eq2]
      have hle_each : ∀ Q ∈ B'.powerset,
          (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ insert bstar Q, x).card ≤ (B' \ Q).card - 1 := by
        intro Q hQ
        have hQB' := Finset.mem_powerset.mp hQ
        have hinsB : insert bstar Q ⊆ B := by
          rw [Finset.insert_subset_iff]; exact ⟨hbstarB, Finset.Subset.trans hQB' (Finset.erase_subset _ _)⟩
        have hg2 := sitjar_lem_G2 hA' h0 (Finset.erase_subset _ _) hB'n2 hinsB
        have hsdiff_eq : B \ insert bstar Q = B' \ Q := by
          ext x; simp [B', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
        change (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ insert bstar Q, x).card ≤
          (B \ insert bstar Q).card - 1 at hg2
        rw [hsdiff_eq] at hg2
        exact hg2
      have hsum_le : ∑ Q ∈ B'.powerset,
          (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ insert bstar Q, x).card ≤
          (m - 1) * 2 ^ (m - 2) - (2 ^ (m - 1) - 1) := by
        calc ∑ Q ∈ B'.powerset, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ insert bstar Q, x).card
            ≤ ∑ Q ∈ B'.powerset, ((B' \ Q).card - 1) := Finset.sum_le_sum hle_each
          _ = B'.card * 2 ^ (B'.card - 1) - (2 ^ B'.card - 1) := sum_powerset_card_sdiff_sub_one B'
          _ = (m - 1) * 2 ^ (m - 2) - (2 ^ (m - 1) - 1) := by rw [hB'card]; congr 2
      have h2pow : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by
        conv_rhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
      have h2powm : 2 * 2 ^ (m - 1) = 2 ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have hmul_sub : 2 * ((m - 1) * 2 ^ (m - 2) - (2 ^ (m - 1) - 1)) = (m - 1) * 2 ^ (m - 1) - (2 ^ m - 2) := by
        rw [Nat.mul_sub]
        have h1 : 2 * ((m - 1) * 2 ^ (m - 2)) = (m - 1) * 2 ^ (m - 1) := by
          calc 2 * ((m - 1) * 2 ^ (m - 2)) = (m - 1) * (2 * 2 ^ (m - 2)) := by ring
            _ = (m - 1) * 2 ^ (m - 1) := by rw [h2pow]
        have h2 : 2 * (2 ^ (m - 1) - 1) = 2 ^ m - 2 := by
          have : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
          omega
        rw [h1, h2]
      calc 2 * ∑ Q ∈ B'.powerset, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ insert bstar Q, x).card
          ≤ 2 * ((m - 1) * 2 ^ (m - 2) - (2 ^ (m - 1) - 1)) := Nat.mul_le_mul_left 2 hsum_le
        _ = (m - 1) * 2 ^ (m - 1) - (2 ^ m - 2) := hmul_sub
    -- Now apply Lemma 54B with R_B = R - 1 cumulative doubled sets E*_r = cumLayerSet B' r ∪ (cumLayerSet B' r + bstar)!
    set RB := R - 1
    let cumB : ℕ → Finset (ZMod N) := fun r =>
      cumLayerSet B' r ∪ (cumLayerSet B' r).image (· + bstar)
    have hpt_uB : ∀ u ∈ U,
        (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤
          (m - R - 1) + ∑ r ∈ Finset.range RB, if u ∈ cumB (r + 1) then 1 else 0 := by
      intro u _
      have h2bs : bstar + bstar = 0 := by rw [← two_mul]; exact hbstar2
      have hmem_cumB : ∀ (r : ℕ), u ∈ cumB r ↔ u ∈ cumLayerSet B' r ∨ u + bstar ∈ cumLayerSet B' r := by
        intro r; simp only [cumB, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (h | ⟨v, hv, hEq⟩)
          · exact Or.inl h
          · right
            have : u + bstar = v := by
              calc u + bstar = (v + bstar) + bstar := by rw [← hEq]
                _ = v + (bstar + bstar) := by ring
                _ = v := by rw [h2bs, add_zero]
            rwa [this]
        · rintro (h | h)
          · exact Or.inl h
          · right; refine ⟨u + bstar, h, ?_⟩
            calc (u + bstar) + bstar = u + (bstar + bstar) := by ring
              _ = u := by rw [h2bs, add_zero]
      by_cases hex : ∃ j ∈ Finset.range RB, u ∈ layerSet B' j ∨ u + bstar ∈ layerSet B' j
      · set Jset := (Finset.range RB).filter fun j => u ∈ layerSet B' j ∨ u + bstar ∈ layerSet B' j
        have hJne : Jset.Nonempty := by
          rcases hex with ⟨j, hjR, hju⟩; exact ⟨j, Finset.mem_filter.mpr ⟨hjR, hju⟩⟩
        rcases Finset.exists_min_image Jset id hJne with ⟨j0, hj0_in, hj0_min⟩
        rcases Finset.mem_filter.mp hj0_in with ⟨hj0R, hj0u⟩
        have hj0_lt : j0 < RB := Finset.mem_range.mp hj0R
        have hu_min_j0 : ∀ b ∈ (A'.erase 0).erase bstar, ∀ P ⊆ ((A'.erase 0).erase bstar).erase b, P.card < j0 →
            (∑ x ∈ P, x) + 2 * b ≠ u ∧ (∑ x ∈ P, x) + 2 * b ≠ u + bstar := by
          intro b hbB' P hPsub hPlt
          constructor <;> intro hsum
          · have hmemL : u ∈ layerSet B' P.card :=
              Finset.mem_biUnion.mpr ⟨b, hbB', Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨hPsub, rfl⟩, hsum⟩⟩
            have hle_j : j0 ≤ P.card := hj0_min P.card (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl hmemL⟩)
            omega
          · have hmemL : u + bstar ∈ layerSet B' P.card :=
              Finset.mem_biUnion.mpr ⟨b, hbB', Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨hPsub, rfl⟩, hsum⟩⟩
            have hle_j : j0 ≤ P.card := hj0_min P.card (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inr hmemL⟩)
            omega
        have hhit_j0 : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤ m - j0 - 2 := by
          have h := cobalt_caseB_U_nonE_hit_le hA' h0 (r := j0) (by rw [hBm]; omega) hbstarB hbstar2 u hu_min_j0
          simpa [B, B', pairs, hBm] using h
        have hsum_ge : RB - j0 ≤ ∑ r ∈ Finset.range RB, if u ∈ cumB (r + 1) then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hsub : Finset.Ico j0 RB ⊆ (Finset.range RB).filter fun r => u ∈ cumB (r + 1) := by
            intro r hr
            rcases Finset.mem_Ico.mp hr with ⟨hj0r, hrR⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrR, (hmem_cumB (r + 1)).mpr ?_⟩
            rcases hj0u with h1 | h2
            · exact Or.inl (Finset.mem_biUnion.mpr ⟨j0, Finset.mem_range.mpr (by omega), h1⟩)
            · exact Or.inr (Finset.mem_biUnion.mpr ⟨j0, Finset.mem_range.mpr (by omega), h2⟩)
          have hle := Finset.card_le_card hsub
          rwa [Nat.card_Ico] at hle
        omega
      · have hu_min_RB : ∀ b ∈ (A'.erase 0).erase bstar, ∀ P ⊆ ((A'.erase 0).erase bstar).erase b, P.card < RB →
            (∑ x ∈ P, x) + 2 * b ≠ u ∧ (∑ x ∈ P, x) + 2 * b ≠ u + bstar := by
          intro b hbB' P hPsub hPlt
          constructor <;> intro hsum <;> apply hex
          · exact ⟨P.card, Finset.mem_range.mpr hPlt, Or.inl (Finset.mem_biUnion.mpr ⟨b, hbB', Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨hPsub, rfl⟩, hsum⟩⟩)⟩
          · exact ⟨P.card, Finset.mem_range.mpr hPlt, Or.inr (Finset.mem_biUnion.mpr ⟨b, hbB', Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨hPsub, rfl⟩, hsum⟩⟩)⟩
        have hhit_RB : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤ m - RB - 2 := by
          have h := cobalt_caseB_U_nonE_hit_le hA' h0 (r := RB) (by rw [hBm]; omega) hbstarB hbstar2 u hu_min_RB
          simpa [B, B', pairs, hBm] using h
        omega
    -- Sum hpt_uB over u ∈ U and compare penalty to Case (a)'s shifted sum!
    have hU_upperB : ∑ u ∈ U, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤
        (m - R - 1) * U.card + ∑ j ∈ Finset.range RB, (RB - j) * (2 * (m - 1) * (m - 2).choose j) := by
      calc ∑ u ∈ U, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card
          ≤ ∑ u ∈ U, ((m - R - 1) + ∑ r ∈ Finset.range RB, if u ∈ cumB (r + 1) then 1 else 0) :=
              Finset.sum_le_sum hpt_uB
        _ = (m - R - 1) * U.card + ∑ r ∈ Finset.range RB, ∑ u ∈ U, if u ∈ cumB (r + 1) then 1 else 0 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm U.card, Finset.sum_comm]
        _ ≤ (m - R - 1) * U.card + ∑ r ∈ Finset.range RB, (cumB (r + 1)).card := by
              refine Nat.add_le_add_left (Finset.sum_le_sum fun r _ => ?_) _
              rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
              exact Finset.card_le_card Finset.inter_subset_right
        _ ≤ (m - R - 1) * U.card + ∑ r ∈ Finset.range RB, 2 * (cumLayerSet B' (r + 1)).card := by
              refine Nat.add_le_add_left (Finset.sum_le_sum fun r _ => ?_) _
              dsimp only [cumB]
              have h1 := Finset.card_union_le (cumLayerSet B' (r + 1)) ((cumLayerSet B' (r + 1)).image (· + bstar))
              have h2 : ((cumLayerSet B' (r + 1)).image (· + bstar)).card ≤ (cumLayerSet B' (r + 1)).card :=
                Finset.card_image_le
              omega
        _ ≤ (m - R - 1) * U.card + ∑ r ∈ Finset.range RB, ∑ j ∈ Finset.range (r + 1), (2 * (m - 1) * (m - 2).choose j) := by
              refine Nat.add_le_add_left (Finset.sum_le_sum fun r _ => ?_) _
              have h := cumLayerSet_card_le B' (r + 1)
              rw [hB'card] at h
              have hmul : 2 * (cumLayerSet B' (r + 1)).card ≤ 2 * ∑ j ∈ Finset.range (r + 1), (m - 1) * (m - 1 - 1).choose j :=
                Nat.mul_le_mul_left 2 h
              rw [Finset.mul_sum] at hmul
              refine hmul.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
              have hm2 : m - 1 - 1 = m - 2 := by omega
              rw [hm2]; ring
        _ = (m - R - 1) * U.card + ∑ j ∈ Finset.range RB, (RB - j) * (2 * (m - 1) * (m - 2).choose j) := by
              rw [sum_range_triangular RB (fun j => 2 * (m - 1) * (m - 2).choose j)]
    -- Compare penB(RB) + 1 ≤ penA(R)!
    have hPen_cmp : (∑ j ∈ Finset.range RB, (RB - j) * (2 * (m - 1) * (m - 2).choose j)) + 1 ≤
        ∑ j ∈ Finset.range R, (R - j) * m * (m - 1).choose j := by
      have hR_succ : R = RB + 1 := by omega
      rw [hR_succ, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, mul_one, Nat.succ_sub_succ_eq_sub]
      have hShift_le : ∑ j ∈ Finset.range RB, (RB - j) * (2 * (m - 1) * (m - 2).choose j) ≤
          ∑ j ∈ Finset.range RB, (RB - j) * m * (m - 1).choose (j + 1) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjlt : j < RB := Finset.mem_range.mp hj
        have hstep := caseB_layer_le_caseA_shifted (m := m) (j := j) (by omega)
        calc (RB - j) * (2 * (m - 1) * (m - 2).choose j)
            ≤ (RB - j) * (m * (m - 1).choose (j + 1)) := Nat.mul_le_mul_left _ hstep
          _ = (RB - j) * m * (m - 1).choose (j + 1) := by ring
      have hHead : 1 ≤ (RB + 1) * m := by
        have : 1 ≤ RB + 1 := by omega
        nlinarith
      omega
    have hpow_le : 2 ^ m - 2 ≤ (m - 1) * 2 ^ (m - 1) := by
      have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have hge2 : 2 * 2 ^ (m - 1) ≤ (m - 1) * 2 ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [hB'card] at hcard_p
    omega

/-- **COROLLARY 54.1 (`N_min(11) ≥ 1,155` — `+28` beyond Sitjar `1,127`, `+4` beyond Proof `#53` `1,151`!):** -/
theorem cobalt_n11_ge_1155 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : ValidFonSet N 11 A) :
    1155 ≤ N := by
  have h := cobalt_parametric_R_layer_bound (n := 11) (R := 2) (by decide) (by decide) (by decide) hA
  dsimp only at h
  norm_num [Finset.sum_range_succ] at h
  omega

/-- **COROLLARY 54.2 (`N_min(12) ≥ 2,288` — `+53` beyond Sitjar `2,235`, `+13` beyond Proof `#53` `2,275`!):** -/
theorem cobalt_n12_ge_2288 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : ValidFonSet N 12 A) :
    2288 ≤ N := by
  have h := cobalt_parametric_R_layer_bound (n := 12) (R := 2) (by decide) (by decide) (by decide) hA
  dsimp only at h
  norm_num [Finset.sum_range_succ] at h
  omega

/-- **COROLLARY 54.3 (`N_min(13) ≥ 4,534` — `+96` beyond Sitjar `4,438`, `+29` beyond Proof `#53` `4,505`!):** -/
theorem cobalt_n13_ge_4534 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : ValidFonSet N 13 A) :
    4534 ≤ N := by
  have h := cobalt_parametric_R_layer_bound (n := 13) (R := 2) (by decide) (by decide) (by decide) hA
  dsimp only at h
  norm_num [Finset.sum_range_succ] at h
  omega

/-- **COROLLARY 54.4 (`N_min(15) ≥ 17,873`, `R = 3` — `+318` beyond Sitjar `17,555`, `+124` beyond `#53`!):** -/
theorem cobalt_n15_ge_17873 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : ValidFonSet N 15 A) :
    17873 ≤ N := by
  have h := cobalt_parametric_R_layer_bound (n := 15) (R := 3) (by decide) (by decide) (by decide) hA
  dsimp only at h
  norm_num [Finset.sum_range_succ] at h
  have hc2 : Nat.choose 13 2 = 78 := by decide
  rw [hc2] at h
  omega

/-- **COROLLARY 54.5 (`N_min(20) ≥ 560,136`, `R = 4` — `+8,253` beyond Sitjar `551,883`, `+5,008` beyond `#53`!):** -/
theorem cobalt_n20_ge_560136 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : ValidFonSet N 20 A) :
    560136 ≤ N := by
  have h := cobalt_parametric_R_layer_bound (n := 20) (R := 4) (by decide) (by decide) (by decide) hA
  dsimp only at h
  norm_num [Finset.sum_range_succ] at h
  have hc2 : Nat.choose 18 2 = 153 := by decide
  have hc3 : Nat.choose 18 3 = 816 := by decide
  rw [hc2, hc3] at h
  omega

/-- **COROLLARY 54.6 (`N_min(24) ≥ 8,866,929`, `R = 5` — `+113,598` beyond Sitjar `8,753,331`, `+78,864` beyond `#53`!):** -/
theorem cobalt_n24_ge_8866929 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : ValidFonSet N 24 A) :
    8866929 ≤ N := by
  have h := cobalt_parametric_R_layer_bound (n := 24) (R := 5) (by decide) (by decide) (by decide) hA
  dsimp only at h
  norm_num [Finset.sum_range_succ] at h
  have hc2 : Nat.choose 22 2 = 231 := by decide
  have hc3 : Nat.choose 22 3 = 1540 := by decide
  have hc4 : Nat.choose 22 4 = 7315 := by decide
  rw [hc2, hc3, hc4] at h
  omega

/-- Fast budget-bounded uniqueness checker for `(c1, c3, c7, c15, c31)` on `{0,1,3,7,15,31} ⊆ ZMod 60` (`462` states!). -/
def checkUniqueN60 : Bool :=
  (List.range 7).all fun c1 =>
    (List.range (7 - c1)).all fun c3 =>
      (List.range (7 - c1 - c3)).all fun c7 =>
        (List.range (7 - c1 - c3 - c7)).all fun c15 =>
          (List.range (7 - c1 - c3 - c7 - c15)).all fun c31 =>
            if (c1 + 3 * c3 + 7 * c7 + 15 * c15 + 31 * c31) % 60 = 57 then
              c1 == 1 && c3 == 1 && c7 == 1 && c15 == 1 && c31 == 1
            else true

lemma checkUniqueN60_true : checkUniqueN60 = true := by decide

lemma unique_n60_counts {c1 c3 c7 c15 c31 : ℕ}
    (hle : c1 + c3 + c7 + c15 + c31 ≤ 6)
    (hmod : (c1 + 3 * c3 + 7 * c7 + 15 * c15 + 31 * c31) % 60 = 57) :
    c1 = 1 ∧ c3 = 1 ∧ c7 = 1 ∧ c15 = 1 ∧ c31 = 1 := by
  have hAll := checkUniqueN60_true
  unfold checkUniqueN60 at hAll
  have h1 := List.all_eq_true.mp hAll c1 (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h1 c3 (List.mem_range.mpr (by omega))
  have h7 := List.all_eq_true.mp h3 c7 (List.mem_range.mpr (by omega))
  have h15 := List.all_eq_true.mp h7 c15 (List.mem_range.mpr (by omega))
  have h31 := List.all_eq_true.mp h15 c31 (List.mem_range.mpr (by omega))
  simp only [hmod, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h31
  exact ⟨h31.1.1.1.1, h31.1.1.1.2, h31.1.1.2, h31.1.2, h31.2⟩

/-- **Mandatory Non-Vacuity Lemma-Tightness Mutant (`M54`):**
    Shows the `r + 4 ≤ m` threshold of Lemma `cobalt_caseA_U_nonE_hit_le` is tight at `r = 2, m = 5`
    (`2 + 4 = 6 > 5`): at `n = 6, N = 60`, `A = {0, 1, 3, 7, 15, 31}` is a genuine `ValidFonSet 60 6 A`,
    `u = 12 ∉ E_{< 2}` (no hit has `|P| < 2`), yet `|hit(12)| = 3 > 2 = m - 2 - 1`! -/
theorem mutant_M54_r2_fails_at_m5_n6_N60 :
    ∃ A : Finset (ZMod 60),
      let B := A.erase 0
      let pairs := B.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
      (0 : ZMod 60) ∈ A ∧
      ValidFonSet 60 6 A ∧
      (∀ b ∈ B, ∀ P ⊆ B.erase b, P.card < 2 → (∑ x ∈ P, x) + 2 * b ≠ (12 : ZMod 60)) ∧
      ¬ ((pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = (12 : ZMod 60)).card ≤ B.card - 2 - 1) := by
  let A : Finset (ZMod 60) := {0, 1, 3, 7, 15, 31}
  refine ⟨A, by decide, ⟨by decide, ?_⟩, ?_, ?_⟩
  · intro M hSupp hCard hSum
    set f : ZMod 60 → ℕ := fun a => M.count a
    rcases multiset_sum_replicate_props A f with ⟨hR_sub, hR_card, hR_sum, hR_cnt⟩
    have hMrep : M = ∑ a ∈ A, Multiset.replicate (f a) a := by
      ext x
      by_cases hx : x ∈ A
      · exact (hR_cnt x hx).symm
      · have h0M : M.count x = 0 := Multiset.count_eq_zero.mpr (fun h => hx (hSupp x h))
        have h0R : (∑ a ∈ A, Multiset.replicate (f a) a).count x = 0 :=
          Multiset.count_eq_zero.mpr (fun h => hx (hR_sub x h))
        exact h0M.trans h0R.symm
    have hCardEq : f 0 + f 1 + f 3 + f 7 + f 15 + f 31 = 6 := by
      have h1 := congrArg Multiset.card hMrep
      rw [hCard, hR_card] at h1
      have hA_exp : ∑ a ∈ A, f a = f 0 + f 1 + f 3 + f 7 + f 15 + f 31 := by
        have hA_def : A = insert 0 (insert 1 (insert 3 (insert 7 (insert 15 {31})))) := rfl
        rw [hA_def,
          Finset.sum_insert (by decide : (0 : ZMod 60) ∉ ({1, 3, 7, 15, 31} : Finset (ZMod 60))),
          Finset.sum_insert (by decide : (1 : ZMod 60) ∉ ({3, 7, 15, 31} : Finset (ZMod 60))),
          Finset.sum_insert (by decide : (3 : ZMod 60) ∉ ({7, 15, 31} : Finset (ZMod 60))),
          Finset.sum_insert (by decide : (7 : ZMod 60) ∉ ({15, 31} : Finset (ZMod 60))),
          Finset.sum_insert (by decide : (15 : ZMod 60) ∉ ({31} : Finset (ZMod 60))),
          Finset.sum_singleton]
        ring
      omega
    have hSumZ : ((f 1 + 3 * f 3 + 7 * f 7 + 15 * f 15 + 31 * f 31 : ℕ) : ZMod 60) = (57 : ZMod 60) := by
      have h1 := congrArg Multiset.sum hMrep
      have hAsum : ∑ x ∈ A, x = (57 : ZMod 60) := by decide
      rw [hSum, hAsum, hR_sum] at h1
      have hA_exp : ∑ a ∈ A, f a • a =
          f 0 • (0 : ZMod 60) + f 1 • (1 : ZMod 60) + f 3 • (3 : ZMod 60) +
          f 7 • (7 : ZMod 60) + f 15 • (15 : ZMod 60) + f 31 • (31 : ZMod 60) := by
        have hA_def : A = insert 0 (insert 1 (insert 3 (insert 7 (insert 15 {31})))) := rfl
        rw [hA_def,
          Finset.sum_insert (by decide : (0 : ZMod 60) ∉ ({1, 3, 7, 15, 31} : Finset (ZMod 60))),
          Finset.sum_insert (by decide : (1 : ZMod 60) ∉ ({3, 7, 15, 31} : Finset (ZMod 60))),
          Finset.sum_insert (by decide : (3 : ZMod 60) ∉ ({7, 15, 31} : Finset (ZMod 60))),
          Finset.sum_insert (by decide : (7 : ZMod 60) ∉ ({15, 31} : Finset (ZMod 60))),
          Finset.sum_insert (by decide : (15 : ZMod 60) ∉ ({31} : Finset (ZMod 60))),
          Finset.sum_singleton]
        abel
      rw [hA_exp] at h1
      have h2 : (f 1 : ZMod 60) + 3 * (f 3 : ZMod 60) + 7 * (f 7 : ZMod 60) +
          15 * (f 15 : ZMod 60) + 31 * (f 31 : ZMod 60) = (57 : ZMod 60) := by
        simpa [nsmul_eq_mul, mul_comm] using h1.symm
      rw [← h2]; push_cast; rfl
    have hMod : (f 1 + 3 * f 3 + 7 * f 7 + 15 * f 15 + 31 * f 31) % 60 = 57 := by
      have hv := congrArg ZMod.val hSumZ
      rw [ZMod.val_natCast] at hv
      have hv57 : (57 : ZMod 60).val = 57 := by decide
      rw [hv57] at hv; exact hv
    rcases unique_n60_counts (by omega) hMod with ⟨h1, h3, h7, h15, h31⟩
    have h0' : f 0 = 1 := by omega
    ext x
    by_cases hx : x ∈ A
    · have hA_cnt : A.val.count x = 1 := Multiset.count_eq_one_of_mem A.nodup hx
      rw [hA_cnt]
      have hA_mem : x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 7 ∨ x = 15 ∨ x = 31 := by simpa [A] using hx
      rcases hA_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · have h0M : M.count x = 0 := Multiset.count_eq_zero.mpr (fun h => hx (hSupp x h))
      have h0A : A.val.count x = 0 := Multiset.count_eq_zero.mpr (fun h => hx h)
      exact h0M.trans h0A.symm
  · intro b hb P hPsub hPlt
    have hb_mem : b = 1 ∨ b = 3 ∨ b = 7 ∨ b = 15 ∨ b = 31 := by
      have : b ∈ ({1, 3, 7, 15, 31} : Finset (ZMod 60)) := by
        have hEq : A.erase 0 = {1, 3, 7, 15, 31} := by decide
        rwa [hEq] at hb
      simpa using this
    by_cases h0P : P.card = 0
    · rw [Finset.card_eq_zero.mp h0P, Finset.sum_empty, zero_add]
      rcases hb_mem with rfl | rfl | rfl | rfl | rfl <;> decide
    · have h1P : P.card = 1 := by omega
      rcases Finset.card_eq_one.mp h1P with ⟨x, rfl⟩
      rw [Finset.sum_singleton]
      have hx_in : x ∈ (A.erase 0).erase b := hPsub (Finset.mem_singleton_self x)
      have hxne : x ≠ b := (Finset.mem_erase.mp hx_in).1
      have hx_mem : x = 1 ∨ x = 3 ∨ x = 7 ∨ x = 15 ∨ x = 31 := by
        have : x ∈ ({1, 3, 7, 15, 31} : Finset (ZMod 60)) := by
          have hEq : A.erase 0 = {1, 3, 7, 15, 31} := by decide
          rw [← hEq]; exact Finset.mem_of_mem_erase hx_in
        simpa using this
      rcases hb_mem with rfl | rfl | rfl | rfl | rfl <;>
        rcases hx_mem with rfl | rfl | rfl | rfl | rfl <;>
        first | exact False.elim (hxne rfl) | decide
  · set B := A.erase 0
    set pairs := B.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
    set hit := pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = (12 : ZMod 60)
    have hBcard : B.card = 5 := by decide
    let p1 : Finset (ZMod 60) × ZMod 60 := ({3, 7}, 1)
    let p2 : Finset (ZMod 60) × ZMod 60 := ({3, 7}, 31)
    let p3 : Finset (ZMod 60) × ZMod 60 := ({1, 3, 7, 31}, 15)
    let W3 : Finset (Finset (ZMod 60) × ZMod 60) := {p1, p2, p3}
    have hW3card : W3.card = 3 := by decide
    have hmem_hit : ∀ (P : Finset (ZMod 60)) (b : ZMod 60),
        b ∈ B → P ⊆ B.erase b → (∑ x ∈ P, x) + 2 * b = (12 : ZMod 60) → (P, b) ∈ hit := by
      intro P b hbB hPsub hsum
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_image.mpr ⟨P, Finset.mem_powerset.mpr hPsub, rfl⟩⟩, hsum⟩
    have hp1 : p1 ∈ hit := hmem_hit {3, 7} 1 (by decide) (by decide) (by decide)
    have hp2 : p2 ∈ hit := hmem_hit {3, 7} 31 (by decide) (by decide) (by decide)
    have hp3 : p3 ∈ hit := hmem_hit {1, 3, 7, 31} 15 (by decide) (by decide) (by decide)
    have hW3sub : W3 ⊆ hit := by
      intro p hp
      have : p = p1 ∨ p = p2 ∨ p = p3 := by simpa [W3] using hp
      rcases this with rfl | rfl | rfl
      · exact hp1
      · exact hp2
      · exact hp3
    have h3le : 3 ≤ hit.card := hW3card ▸ Finset.card_le_card hW3sub
    omega

#print axioms cobalt_parametric_R_layer_bound
#print axioms cobalt_n11_ge_1155
#print axioms cobalt_n12_ge_2288
#print axioms cobalt_n13_ge_4534
#print axioms cobalt_n15_ge_17873
#print axioms cobalt_n20_ge_560136
#print axioms cobalt_n24_ge_8866929
#print axioms mutant_M54_r2_fails_at_m5_n6_N60
