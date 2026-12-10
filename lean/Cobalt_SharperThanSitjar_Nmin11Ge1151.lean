import Mathlib

/-!
# Cobalt_SharperThanSitjar_Nmin11Ge1151 — Original Tier-1 Dual-Kernel Proof #53 (Lean 4.36.0 + nanoda_bin)
**Original Mathematical Improvement Strictly Beating Sitjar's Cyclic Bound (Theorem 3.3, `aiXiv:2611.01450` /
Zenodo `10.5281/zenodo.24228247`) for EVERY `n ≥ 6` and Sitjar's Full Combined Bound for EVERY `n ≥ 7`
(`N_min(11) ≥ 1,151` vs Sitjar `1,127`, `N_min(12) ≥ 2,275` vs `2,235`, `N_min(10) ≥ 584` vs `569`)!**

## Proof Overview (`0` `sorry`, `0` `native_decide`, `0` `set_option`, standard 3 axioms ONLY):
Sitjar's Theorem 3.3 bounds the uncovered-residue multiplicity `hit(u) = {(P, b) : b ∈ B₀, P ⊆ B \ {b}, ∑ P + 2b = u}`
on `u ∈ U = ZMod N \ C` by the trivial `|hit(u)| ≤ |B₀| ≤ m = n - 1`, giving `m * |U| ≥ 2^m - 1` (`N_min(11) ≥ 1,127`).
We observe that Sitjar's cardinality-jump relation (`b' ∈ P → |P'| + 2 ≤ |P|`) holds **universally on all `u ∈ ZMod N`**
(not only `u ∈ C`), and combine it with uniqueness of order-2 elements (`2*x = 0`) and `b*`-toggling:
1. **Case (a) (`∀ b ∈ B, 2*b ≠ 0`):**
   - For every `u ∈ ZMod N` (`m ≥ 4`): `|hit_B(u)| ≤ m - 1` (`cobalt_caseA_U_hit_le_m_sub_1`).
   - For every `u ∉ D_+ = {2*b : b ∈ B}` (`m ≥ 5`): `|hit_B(u)| ≤ m - 2` (`cobalt_caseA_U_nonDp_hit_le_m_sub_2`).
   - Since `D_+ ⊆ U` (`inal_doubles_lemma`) and `|D_+| ≤ m`,
     `2^m - 1 ≤ ∑_{u ∈ U} |hit_B(u)| ≤ (m - 2) * |U| + |D_+| ≤ (m - 2) * |U| + m`.
2. **Case (b) (`∃ b* ∈ B, 2*b* = 0`, `B' = B \ {b*}`):**
   - Toggling `b*` maps `hit_{B'}(u)` bijectively onto `hit_{B'}(u + b*)`; combined with `hit_step_universal` and
     injectivity of `b ↦ 2*b` on `B'`, every `u ∈ ZMod N` (`m ≥ 4`) satisfies `|hit_{B'}(u)| ≤ m - 2`
     (`cobalt_caseB_U_hit_le_m_sub_2`), yielding `2^m - 2 ≤ (m - 2) * |U|`.
3. **Unified Universal Bound (`cobalt_sharper_cyclic_lower_bound`, ALL `n ≥ 6`):**
     `(n - 3) * (N - 2^(n - 1)) ≥ 2^(n - 1) - n`,
     i.e. `2^(n - 1) + ⌈(2^(n - 1) - n) / (n - 3)⌉ ≤ N`!
   - `n = 10`: `584 ≤ N` (vs Sitjar `569`, `+15`)
   - `n = 11`: `1,151 ≤ N` (vs Sitjar `1,127`, `+24`!)
   - `n = 12`: `2,275 ≤ N` (vs Sitjar `2,235`, `+40`!)
4. **Mandatory Non-Vacuity Sharpness Mutant (`mutant_M53_n5_N28_hits_m_sub_1_outside_Dp`):**
   Proves the `m ≥ 5` (`n ≥ 6`) threshold in `cobalt_caseA_U_nonDp_hit_le_m_sub_2` is EXACTLY SHARP:
   at `n = 5` (`m = 4`), `N = 28`, `A = {0, 1, 3, 7, 15}` is a genuine `ValidFonSet 28 5 A`, `5 ∉ D_+`,
   yet `u = 5` achieves `3 = m - 1 > m - 2 = 2` hits `({3}, 1), ({3}, 15), ({1, 3, 15}, 7)`!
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
      split_ifs <;> simp <;> ring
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
      rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq' B b, if_pos hb,
          Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT]
    have hsum0 : ∑ a ∈ A, d a = 0 := by
      rw [← Finset.add_sum_erase _ _ h0]
      change d 0 + ∑ a ∈ B, d a = 0
      rw [hsumB]; simp [d]
    have hphiB : ∑ a ∈ B, (d a : ZMod N) * a = 2 * b - ∑ x ∈ T, x := by
      have h1 : ∑ a ∈ B, (d a : ZMod N) * a =
          ∑ a ∈ B, ((if a = b then 2 * a else 0) - (if a ∈ T then a else 0)) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        simp only [d, (Finset.mem_erase.mp ha).1, ↓reduceIte, Int.cast_sub]
        split_ifs <;> simp <;> ring
      rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq' B b, if_pos hb,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT]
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
      by_contra h0; push_neg at h0
      have : k = 0 := by omega
      subst this; omega
    have hk_lt : k < 2 := by nlinarith
    have hk1 : k = 1 := by omega
    subst hk1; omega
  have hy_eq : 2 * y.val = N := by
    rcases hy_dvd with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      by_contra h0; push_neg at h0
      have : k = 0 := by omega
      subst this; omega
    have hk_lt : k < 2 := by nlinarith
    have hk1 : k = 1 := by omega
    subst hk1; omega
  exact ZMod.val_injective N (by omega)

/-- **Universal Cardinality-Jump Relation:** Holds for EVERY residue `u : ZMod N` (in `C` OR `U`!)
    and ANY two valid pairs `(P, b), (P', b')` with `P.sum + 2*b = P'.sum + 2*b'`:
    if `b ≠ b'` and `b' ∈ P`, then `P'.card + 2 ≤ P.card`! -/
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
  push_neg at hlt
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
        Finset.sum_ite_eq' B b, if_pos hbB,
        Finset.sum_ite_eq' B b', if_pos hb'B]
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
      split_ifs <;> simp <;> ring
    have hsum_ite_mem : ∀ S : Finset (ZMod N), S ⊆ B → (∑ x ∈ B, if x ∈ S then x else 0) = ∑ x ∈ S, x := by
      intro S hSB
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSB]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        hsum_ite_mem P hPB, hsum_ite_mem P' hP'B,
        Finset.sum_ite_eq' B b, if_pos hbB,
        Finset.sum_ite_eq' B b', if_pos hb'B]
  have hphi0 : ∑ a ∈ A, (d a : ZMod N) * a = 0 := by
    rw [← Finset.add_sum_erase _ _ h0]
    change (d 0 : ZMod N) * 0 + ∑ a ∈ B, (d a : ZMod N) * a = 0
    rw [mul_zero, zero_add, hphiB, hsum, sub_self]
  have hdb := validFonSet_no_relation hA d hge hsum0 hphi0 b (Finset.mem_of_mem_erase hbB)
  have hb0 : b ≠ 0 := (Finset.mem_erase.mp hbB).1
  simp only [d, hb0, ↓reduceIte, hb_not_P, hne] at hdb
  split_ifs at hdb <;> omega

/-- At most ONE unordered pair `{b₁, b₂} ⊆ B` can satisfy `2 * b₁ = 2 * b₂` (`b₁ ≠ b₂`)!
    In particular, two disjoint pairs with `2 * b₁ = 2 * b₂` and `2 * b₃ = 2 * b₄` violate Inal's lemma. -/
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
  -- First note b₄ ∉ {b₁, b₂} too (else b₃ ∈ {b₁, b₂}!)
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
  -- Now {b₁, b₄} and {b₂, b₃} are DISTINCT 2-subsets of B with equal sum!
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

/-- For any fixed target `v : ZMod N`, at most TWO elements `b ∈ S` satisfy `2 * b = v`. -/
lemma zmod_double_fiber_card_le_two {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (v : ZMod N) :
    (S.filter fun b => 2 * b = v).card ≤ 2 := by
  set F := S.filter fun b => 2 * b = v
  by_contra hgt
  push_neg at hgt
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
  have hinj_snd : Set.InjOn Prod.snd (hit : Set (Finset (ZMod N) × ZMod N)) := by
    intro pb₁ h₁ pb₂ h₂ heq_b
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    rcases Finset.mem_biUnion.mp h₁.1 with ⟨b₁, _, hmem₁⟩
    rcases Finset.mem_image.mp hmem₁ with ⟨P₁, hP₁, hpair₁⟩
    rcases Finset.mem_biUnion.mp h₂.1 with ⟨b₂, _, hmem₂⟩
    rcases Finset.mem_image.mp hmem₂ with ⟨P₂, hP₂, hpair₂⟩
    subst hpair₁; subst hpair₂
    simp only at heq_b; subst heq_b
    have hsum_eq : ∑ x ∈ P₁, x = ∑ x ∈ P₂, x := add_right_cancel (h₁.2.trans h₂.2.symm)
    have hP₁B : P₁ ∈ (B.powerset : Set (Finset (ZMod N))) :=
      Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp hP₁) (Finset.erase_subset _ _)))
    have hP₂B : P₂ ∈ (B.powerset : Set (Finset (ZMod N))) :=
      Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp hP₂) (Finset.erase_subset _ _)))
    exact Prod.ext (inal_subset_sum_injective hA h0 hP₁B hP₂B hsum_eq) rfl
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

lemma sum_powerset_card_sdiff_sub_one {α : Type*} [DecidableEq α] (B : Finset α) (hB : 1 ≤ B.card) :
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

section CobaltOriginalUpperBounds

/-- Helper: injectivity of `Prod.snd` on any residue fiber `hit(u)` (via `inal_subset_sum_injective`). -/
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

/-- **Original Lemma 53A (Case (a) Universal `|hit(u)| ≤ m - 1` for `m ≥ 4`):**
    For EVERY `u : ZMod N` (in `C` OR `U`, even when `u ∈ D_+`), if `B.card ≥ 4` then
    `hit_B(u).card ≤ B.card - 1`! -/
lemma cobalt_caseA_U_hit_le_m_sub_1 {N n : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hA : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A)
    (hm4 : 4 ≤ (A.erase 0).card) (u : ZMod N) :
    let B := A.erase 0
    let pairs := B.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
    (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤ B.card - 1 := by
  intro B pairs
  set hit := pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u
  set K := hit.image Prod.snd
  have hinj := hit_snd_injOn hA h0 (B₀ := B) u
  have hcard_eq : hit.card = K.card := (Finset.card_image_of_injOn hinj).symm
  have hunpack : ∀ pb ∈ hit, pb.2 ∈ B ∧ pb.1 ⊆ B.erase pb.2 ∧ (∑ x ∈ pb.1, x) + 2 * pb.2 = u := by
    intro pb hpb
    rw [Finset.mem_filter] at hpb
    rcases Finset.mem_biUnion.mp hpb.1 with ⟨b, hb, hm⟩
    rcases Finset.mem_image.mp hm with ⟨P, hP, rfl⟩
    exact ⟨hb, Finset.mem_powerset.mp hP, hpb.2⟩
  have hKsub : K ⊆ B := by
    intro b hbK
    rcases Finset.mem_image.mp hbK with ⟨pb, hpb, rfl⟩
    exact (hunpack pb hpb).1
  by_contra hgt
  push_neg at hgt
  have hKcard : K.card = B.card := by
    have hle := Finset.card_le_card hKsub
    omega
  have hKB : K = B := Finset.eq_of_subset_of_card_le hKsub (by omega)
  have hlookup : ∀ b ∈ B, ∃ pb ∈ hit, pb.2 = b := by
    intro b hb
    have : b ∈ K := hKB ▸ hb
    exact Finset.mem_image.mp this
  -- Split off level 0: L0 = {pb ∈ hit | pb.1 = ∅}
  set L0 := hit.filter fun pb => pb.1 = ∅
  set K0 := L0.image Prod.snd
  have hK0_sub : K0 ⊆ B.filter fun b => 2 * b = u := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨pb, hpb, rfl⟩
    rcases Finset.mem_filter.mp hpb with ⟨hpb_hit, hP0⟩
    rcases hunpack pb hpb_hit with ⟨hbB, _, hsum⟩
    rw [hP0, Finset.sum_empty, zero_add] at hsum
    exact Finset.mem_filter.mpr ⟨hbB, hsum⟩
  have hL0_card_eq : L0.card = K0.card :=
    (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm
  have hK0_le2 : K0.card ≤ 2 :=
    (Finset.card_le_card hK0_sub).trans (zmod_double_fiber_card_le_two B u)
  -- Remaining hits with nonempty P: hit1 = hit \ L0
  set hit1 := hit.filter fun pb => pb.1 ≠ ∅
  have hhit1_card : hit1.card + L0.card = hit.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := hit) (p := fun pb => pb.1 = ∅)
    simpa [hit1, L0, add_comm] using h1
  have hBcard4 : 4 ≤ B.card := hm4
  have hhit1_ge2 : 2 ≤ hit1.card := by omega
  have hhit1_ne : hit1.Nonempty := Finset.card_pos.mp (by omega)
  rcases Finset.exists_min_image hit1 (fun pb => pb.1.card) hhit1_ne with ⟨pb₁, hpb₁, hmin₁⟩
  rcases Finset.mem_filter.mp hpb₁ with ⟨hpb₁_hit, hP₁_ne0⟩
  rcases hunpack pb₁ hpb₁_hit with ⟨hb₁B, hP₁sub, hsum₁⟩
  -- Every w ∈ pb₁.1 MUST belong to K0!
  have hP₁_sub_K0 : pb₁.1 ⊆ K0 := by
    intro w hwP₁
    have hwB : w ∈ B := Finset.mem_of_mem_erase (hP₁sub hwP₁)
    have hw_ne : pb₁.2 ≠ w := (Finset.mem_erase.mp (hP₁sub hwP₁)).1.symm
    rcases hlookup w hwB with ⟨pb', hpb'_hit, hpb'w⟩
    by_cases hP'0 : pb'.1 = ∅
    · exact Finset.mem_image.mpr ⟨pb', Finset.mem_filter.mpr ⟨hpb'_hit, hP'0⟩, hpb'w⟩
    · have hpb'1 : pb' ∈ hit1 := Finset.mem_filter.mpr ⟨hpb'_hit, hP'0⟩
      rcases hunpack pb' hpb'_hit with ⟨hb'B, hP'sub, hsum'⟩
      have hle := hmin₁ pb' hpb'1
      have hge := hit_step_universal hA h0 hb₁B hb'B hP₁sub hP'sub
        (hsum₁.trans hsum'.symm) (hpb'w ▸ hw_ne) (hpb'w.symm ▸ hwP₁)
      omega
  -- Since P₁ ≠ ∅, pick c ∈ P₁ ⊆ K0 -> by hit_step_universal against (∅, c), 2 ≤ P₁.card!
  rcases Finset.nonempty_iff_ne_empty.mpr hP₁_ne0 with ⟨c, hcP₁⟩
  have hP₁_ge2 : 2 ≤ pb₁.1.card := by
    rcases Finset.mem_image.mp (hP₁_sub_K0 hcP₁) with ⟨pbc, hpbc_L0, hpbc_snd⟩
    rcases Finset.mem_filter.mp hpbc_L0 with ⟨hpbc_hit, hPc0⟩
    rcases hunpack pbc hpbc_hit with ⟨hbcB, hPcsub, hsumc⟩
    have hne_c : pb₁.2 ≠ pbc.2 := by
      rw [hpbc_snd]; exact (Finset.mem_erase.mp (hP₁sub hcP₁)).1.symm
    have hstep := hit_step_universal hA h0 hb₁B hbcB hP₁sub hPcsub
      (hsum₁.trans hsumc.symm) hne_c (hpbc_snd.symm ▸ hcP₁)
    rw [hPc0, Finset.card_empty] at hstep
    omega
  -- Hence K0.card = 2 AND pb₁.1 = K0!
  have hK0_eq2 : K0.card = 2 := by
    have hle := Finset.card_le_card hP₁_sub_K0
    omega
  have hP₁_eq_K0 : pb₁.1 = K0 := Finset.eq_of_subset_of_card_le hP₁_sub_K0 (by omega)
  -- Now look at hit2 = hit1.erase pb₁ (still nonempty since hit1.card ≥ 2!)
  set hit2 := hit1.erase pb₁
  have hhit2_ne : hit2.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hpb₁]; omega
  rcases Finset.exists_min_image hit2 (fun pb => pb.1.card) hhit2_ne with ⟨pb₂, hpb₂, hmin₂⟩
  have hpb₂_ne1 : pb₂ ≠ pb₁ := (Finset.mem_erase.mp hpb₂).1
  have hpb₂_1 : pb₂ ∈ hit1 := (Finset.mem_erase.mp hpb₂).2
  rcases Finset.mem_filter.mp hpb₂_1 with ⟨hpb₂_hit, hP₂_ne0⟩
  rcases hunpack pb₂ hpb₂_hit with ⟨hb₂B, hP₂sub, hsum₂⟩
  have hb₂_ne_b₁ : pb₂.2 ≠ pb₁.2 := fun heq => hpb₂_ne1 (hinj hpb₂_hit hpb₁_hit heq)
  -- Every w ∈ pb₂.1 must lie in insert pb₁.2 K0!
  have hP₂_sub : pb₂.1 ⊆ insert pb₁.2 K0 := by
    intro w hwP₂
    have hwB : w ∈ B := Finset.mem_of_mem_erase (hP₂sub hwP₂)
    have hw_ne : pb₂.2 ≠ w := (Finset.mem_erase.mp (hP₂sub hwP₂)).1.symm
    rcases hlookup w hwB with ⟨pb', hpb'_hit, hpb'w⟩
    by_cases hP'0 : pb'.1 = ∅
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨pb', Finset.mem_filter.mpr ⟨hpb'_hit, hP'0⟩, hpb'w⟩)
    · by_cases hEq1 : pb' = pb₁
      · rw [← hpb'w, hEq1]; exact Finset.mem_insert_self _ _
      · have hpb'2 : pb' ∈ hit2 := Finset.mem_erase.mpr ⟨hEq1, Finset.mem_filter.mpr ⟨hpb'_hit, hP'0⟩⟩
        rcases hunpack pb' hpb'_hit with ⟨hb'B, hP'sub, hsum'⟩
        have hle := hmin₂ pb' hpb'2
        have hge := hit_step_universal hA h0 hb₂B hb'B hP₂sub hP'sub
          (hsum₂.trans hsum'.symm) (hpb'w ▸ hw_ne) (hpb'w.symm ▸ hwP₂)
        omega
  -- Check whether pb₁.2 ∈ pb₂.1: if so, hit_step_universal gives 2 + 2 = 4 ≤ pb₂.1.card ≤ 3, impossible!
  have hb₁_not_P₂ : pb₁.2 ∉ pb₂.1 := by
    intro hmem
    have hstep := hit_step_universal hA h0 hb₂B hb₁B hP₂sub hP₁sub
      (hsum₂.trans hsum₁.symm) hb₂_ne_b₁ hmem
    have hcard_le : pb₂.1.card ≤ (insert pb₁.2 K0).card := Finset.card_le_card hP₂_sub
    have hins_le : (insert pb₁.2 K0).card ≤ K0.card + 1 := Finset.card_insert_le _ _
    omega
  -- Therefore pb₂.1 ⊆ K0, and since pb₂.1 ≠ ∅, by hit_step_universal against K0 we get pb₂.1.card ≥ 2, so pb₂.1 = K0 = pb₁.1!
  have hP₂_sub_K0 : pb₂.1 ⊆ K0 := by
    intro w hw
    rcases Finset.mem_insert.mp (hP₂_sub hw) with rfl | hK0
    · exact False.elim (hb₁_not_P₂ hw)
    · exact hK0
  rcases Finset.nonempty_iff_ne_empty.mpr hP₂_ne0 with ⟨c₂, hc₂P₂⟩
  have hP₂_ge2 : 2 ≤ pb₂.1.card := by
    rcases Finset.mem_image.mp (hP₂_sub_K0 hc₂P₂) with ⟨pbc, hpbc_L0, hpbc_snd⟩
    rcases Finset.mem_filter.mp hpbc_L0 with ⟨hpbc_hit, hPc0⟩
    rcases hunpack pbc hpbc_hit with ⟨hbcB, hPcsub, hsumc⟩
    have hne_c : pb₂.2 ≠ pbc.2 := by
      rw [hpbc_snd]; exact (Finset.mem_erase.mp (hP₂sub hc₂P₂)).1.symm
    have hstep := hit_step_universal hA h0 hb₂B hbcB hP₂sub hPcsub
      (hsum₂.trans hsumc.symm) hne_c (hpbc_snd.symm ▸ hc₂P₂)
    rw [hPc0, Finset.card_empty] at hstep
    omega
  have hP₂_eq_K0 : pb₂.1 = K0 := Finset.eq_of_subset_of_card_le hP₂_sub_K0 (by omega)
  -- Now extract the two distinct elements b_a ≠ b_b of K0, and apply zmod_no_disjoint_order2_pairs!
  rcases Finset.card_eq_two.mp hK0_eq2 with ⟨b_a, b_b, hba_ne_bb, hK0_pair⟩
  have hba_K0 : b_a ∈ K0 := hK0_pair ▸ Finset.mem_insert_self _ _
  have hbb_K0 : b_b ∈ K0 := hK0_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hbaB : b_a ∈ B := (Finset.mem_filter.mp (hK0_sub hba_K0)).1
  have hbbB : b_b ∈ B := (Finset.mem_filter.mp (hK0_sub hbb_K0)).1
  have h2ab : 2 * b_a = 2 * b_b :=
    (Finset.mem_filter.mp (hK0_sub hba_K0)).2.trans (Finset.mem_filter.mp (hK0_sub hbb_K0)).2.symm
  have h2_12 : 2 * pb₁.2 = 2 * pb₂.2 := by
    have hEq := hsum₁.trans hsum₂.symm
    rw [hP₁_eq_K0, hP₂_eq_K0] at hEq
    exact add_left_cancel hEq
  have hb₁_ne_a : pb₁.2 ≠ b_a := by
    intro h; rw [← h] at hba_K0; rw [← hP₁_eq_K0] at hba_K0
    exact (Finset.mem_erase.mp (hP₁sub hba_K0)).1 rfl
  have hb₁_ne_b : pb₁.2 ≠ b_b := by
    intro h; rw [← h] at hbb_K0; rw [← hP₁_eq_K0] at hbb_K0
    exact (Finset.mem_erase.mp (hP₁sub hbb_K0)).1 rfl
  exact zmod_no_disjoint_order2_pairs hA h0 hbaB hbbB hb₁B hb₂B hba_ne_bb hb₂_ne_b₁.symm h2ab h2_12 hb₁_ne_a hb₁_ne_b

/-- **Original Lemma 53B (Case (a) Sharper `|hit(u)| ≤ m - 2` Outside `D_+` for `m ≥ 5`):**
    For EVERY `u : ZMod N` NOT in `D_+ = {2 * b : b ∈ B}` (i.e. `∀ b ∈ B, 2 * b ≠ u`),
    if `5 ≤ B.card` (`n ≥ 6`), then `hit_B(u).card ≤ B.card - 2`! -/
lemma cobalt_caseA_U_nonDp_hit_le_m_sub_2 {N n : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hA : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A)
    (hm5 : 5 ≤ (A.erase 0).card) (u : ZMod N) (hu_not_Dp : ∀ b ∈ A.erase 0, 2 * b ≠ u) :
    let B := A.erase 0
    let pairs := B.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
    (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤ B.card - 2 := by
  intro B pairs
  set hit := pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u
  set K := hit.image Prod.snd
  have hinj := hit_snd_injOn hA h0 (B₀ := B) u
  have hcard_eq : hit.card = K.card := (Finset.card_image_of_injOn hinj).symm
  have hunpack : ∀ pb ∈ hit, pb.2 ∈ B ∧ pb.1 ⊆ B.erase pb.2 ∧ (∑ x ∈ pb.1, x) + 2 * pb.2 = u := by
    intro pb hpb
    rw [Finset.mem_filter] at hpb
    rcases Finset.mem_biUnion.mp hpb.1 with ⟨b, hb, hm⟩
    rcases Finset.mem_image.mp hm with ⟨P, hP, rfl⟩
    exact ⟨hb, Finset.mem_powerset.mp hP, hpb.2⟩
  have hKsub : K ⊆ B := by
    intro b hbK
    rcases Finset.mem_image.mp hbK with ⟨pb, hpb, rfl⟩
    exact (hunpack pb hpb).1
  have hBcard5 : 5 ≤ B.card := hm5
  have hle_m1 : hit.card ≤ B.card - 1 := cobalt_caseA_U_hit_le_m_sub_1 hA h0 (by omega) u
  by_contra hgt
  push_neg at hgt
  have hKcard : K.card = B.card - 1 := by omega
  have hdiff_card : (B \ K).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKsub]; omega
  rcases Finset.card_eq_one.mp hdiff_card with ⟨w, hBK_eq⟩
  have hwB : w ∈ B := (Finset.mem_sdiff.mp (hBK_eq ▸ Finset.mem_singleton_self w)).1
  have hw_not_K : w ∉ K := (Finset.mem_sdiff.mp (hBK_eq ▸ Finset.mem_singleton_self w)).2
  have hmem_B_cases : ∀ x ∈ B, x = w ∨ x ∈ K := by
    intro x hxB
    by_cases hxK : x ∈ K
    · exact Or.inr hxK
    · left
      have : x ∈ B \ K := Finset.mem_sdiff.mpr ⟨hxB, hxK⟩
      rw [hBK_eq, Finset.mem_singleton] at this
      exact this
  have hlookup : ∀ b ∈ K, ∃ pb ∈ hit, pb.2 = b := fun b hb => Finset.mem_image.mp hb
  -- Level 0 is EMPTY because u ∉ D_+!
  have hP_ge1 : ∀ pb ∈ hit, 1 ≤ pb.1.card := by
    intro pb hpb
    rcases hunpack pb hpb with ⟨hbB, _, hsum⟩
    by_contra hlt
    have h0c : pb.1.card = 0 := by omega
    rw [Finset.card_eq_zero.mp h0c, Finset.sum_empty, zero_add] at hsum
    exact hu_not_Dp pb.2 hbB hsum
  -- Level 1: L1 = {pb ∈ hit | pb.1.card = 1} -> every pb ∈ L1 has pb.1 = {w}, so L1.card ≤ 2!
  set L1 := hit.filter fun pb => pb.1.card = 1
  set K1 := L1.image Prod.snd
  have hL1_card_eq : L1.card = K1.card :=
    (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm
  have hL1_P_eq : ∀ pb ∈ L1, pb.1 = {w} := by
    intro pb hpb
    rcases Finset.mem_filter.mp hpb with ⟨hpb_hit, hcard1⟩
    rcases hunpack pb hpb_hit with ⟨hbB, hPsub, hsum⟩
    rcases Finset.card_eq_one.mp hcard1 with ⟨x, hPx⟩
    have hxP : x ∈ pb.1 := hPx ▸ Finset.mem_singleton_self x
    have hxB : x ∈ B := Finset.mem_of_mem_erase (hPsub hxP)
    rcases hmem_B_cases x hxB with rfl | hxK
    · exact hPx
    · rcases hlookup x hxK with ⟨pb', hpb'_hit, hpb'x⟩
      rcases hunpack pb' hpb'_hit with ⟨hb'B, hP'sub, hsum'⟩
      have hne : pb.2 ≠ pb'.2 := by
        rw [hpb'x]; exact (Finset.mem_erase.mp (hPsub hxP)).1.symm
      have hstep := hit_step_universal hA h0 hbB hb'B hPsub hP'sub
        (hsum.trans hsum'.symm) hne (hpb'x.symm ▸ hxP)
      have h1' := hP_ge1 pb' hpb'_hit
      omega
  have hK1_sub_fib : K1 ⊆ B.filter fun b => 2 * b = u - w := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨pb, hpb, rfl⟩
    have hPeq := hL1_P_eq pb hpb
    rcases hunpack pb (Finset.mem_filter.mp hpb).1 with ⟨hbB, _, hsum⟩
    rw [hPeq, Finset.sum_singleton] at hsum
    exact Finset.mem_filter.mpr ⟨hbB, by linear_combination hsum⟩
  have hK1_le2 : K1.card ≤ 2 :=
    (Finset.card_le_card hK1_sub_fib).trans (zmod_double_fiber_card_le_two B (u - w))
  -- Level 2 is EMPTY! (Any pb with card 2 cannot contain any x ∈ K since 1 + 2 = 3 > 2, so pb.1 ⊆ {w}, impossible!)
  have hL2_empty : ∀ pb ∈ hit, pb.1.card ≠ 2 := by
    intro pb hpb hcard2
    rcases hunpack pb hpb with ⟨hbB, hPsub, hsum⟩
    have hPsub_w : pb.1 ⊆ {w} := by
      intro x hxP
      have hxB : x ∈ B := Finset.mem_of_mem_erase (hPsub hxP)
      rcases hmem_B_cases x hxB with hxw | hxK
      · rw [hxw]; exact Finset.mem_singleton_self w
      · rcases hlookup x hxK with ⟨pb', hpb'_hit, hpb'x⟩
        rcases hunpack pb' hpb'_hit with ⟨hb'B, hP'sub, hsum'⟩
        have hne : pb.2 ≠ pb'.2 := by
          rw [hpb'x]; exact (Finset.mem_erase.mp (hPsub hxP)).1.symm
        have hstep := hit_step_universal hA h0 hbB hb'B hPsub hP'sub
          (hsum.trans hsum'.symm) hne (hpb'x.symm ▸ hxP)
        have h1' := hP_ge1 pb' hpb'_hit
        omega
    have := Finset.card_le_card hPsub_w
    rw [Finset.card_singleton] at this
    omega
  -- Level 3: L3 = {pb ∈ hit | pb.1.card = 3} -> every pb ∈ L3 has pb.1 = insert w K1 (so K1.card = 2) AND L3.card ≤ 1!
  set L3 := hit.filter fun pb => pb.1.card = 3
  set K3 := L3.image Prod.snd
  have hL3_card_eq : L3.card = K3.card :=
    (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm
  have hL3_sub : ∀ pb ∈ L3, pb.1 ⊆ insert w K1 := by
    intro pb hpb x hxP
    rcases Finset.mem_filter.mp hpb with ⟨hpb_hit, hcard3⟩
    rcases hunpack pb hpb_hit with ⟨hbB, hPsub, hsum⟩
    have hxB : x ∈ B := Finset.mem_of_mem_erase (hPsub hxP)
    rcases hmem_B_cases x hxB with hxw | hxK
    · rw [hxw]; exact Finset.mem_insert_self w K1
    · rcases hlookup x hxK with ⟨pb', hpb'_hit, hpb'x⟩
      rcases hunpack pb' hpb'_hit with ⟨hb'B, hP'sub, hsum'⟩
      have hne : pb.2 ≠ pb'.2 := by
        rw [hpb'x]; exact (Finset.mem_erase.mp (hPsub hxP)).1.symm
      have hstep := hit_step_universal hA h0 hbB hb'B hPsub hP'sub
        (hsum.trans hsum'.symm) hne (hpb'x.symm ▸ hxP)
      have h1' := hP_ge1 pb' hpb'_hit
      have hcard1' : pb'.1.card = 1 := by omega
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨pb', Finset.mem_filter.mpr ⟨hpb'_hit, hcard1'⟩, hpb'x⟩)
  have hL3_le1 : L3.card ≤ 1 := by
    by_contra hgt3
    push_neg at hgt3
    rcases Finset.one_lt_card.mp hgt3 with ⟨pb₁, hpb₁_L3, pb₂, hpb₂_L3, hne12⟩
    have hsub1 := hL3_sub pb₁ hpb₁_L3
    have hsub2 := hL3_sub pb₂ hpb₂_L3
    have hc1 : pb₁.1.card = 3 := (Finset.mem_filter.mp hpb₁_L3).2
    have hc2 : pb₂.1.card = 3 := (Finset.mem_filter.mp hpb₂_L3).2
    have hw_not_K1 : w ∉ K1 := fun h => hw_not_K (Finset.image_subset_image (Finset.filter_subset _ _) h)
    have hins_card : (insert w K1).card = K1.card + 1 := Finset.card_insert_of_notMem hw_not_K1
    have hK1_eq2 : K1.card = 2 := by
      have := Finset.card_le_card hsub1; omega
    have hP1_eq : pb₁.1 = insert w K1 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
    have hP2_eq : pb₂.1 = insert w K1 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
    rcases hunpack pb₁ (Finset.mem_filter.mp hpb₁_L3).1 with ⟨hb₁B, hP₁sub, hsum₁⟩
    rcases hunpack pb₂ (Finset.mem_filter.mp hpb₂_L3).1 with ⟨hb₂B, _, hsum₂⟩
    have hb₁_ne_b₂ : pb₁.2 ≠ pb₂.2 := fun heq => hne12 (hinj (Finset.mem_filter.mp hpb₁_L3).1 (Finset.mem_filter.mp hpb₂_L3).1 heq)
    have h2_12 : 2 * pb₁.2 = 2 * pb₂.2 := by
      have hEq := hsum₁.trans hsum₂.symm
      rw [hP1_eq, hP2_eq] at hEq
      exact add_left_cancel hEq
    rcases Finset.card_eq_two.mp hK1_eq2 with ⟨b_a, b_b, hba_ne_bb, hK1_pair⟩
    have hba_K1 : b_a ∈ K1 := hK1_pair ▸ Finset.mem_insert_self _ _
    have hbb_K1 : b_b ∈ K1 := hK1_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hbaB : b_a ∈ B := (Finset.mem_filter.mp (hK1_sub_fib hba_K1)).1
    have hbbB : b_b ∈ B := (Finset.mem_filter.mp (hK1_sub_fib hbb_K1)).1
    have h2ab : 2 * b_a = 2 * b_b :=
      (Finset.mem_filter.mp (hK1_sub_fib hba_K1)).2.trans (Finset.mem_filter.mp (hK1_sub_fib hbb_K1)).2.symm
    have hb₁_ne_a : pb₁.2 ≠ b_a := by
      intro h; rw [← h] at hba_K1
      have : pb₁.2 ∈ pb₁.1 := hP1_eq ▸ Finset.mem_insert_of_mem hba_K1
      exact (Finset.mem_erase.mp (hP₁sub this)).1 rfl
    have hb₁_ne_b : pb₁.2 ≠ b_b := by
      intro h; rw [← h] at hbb_K1
      have : pb₁.2 ∈ pb₁.1 := hP1_eq ▸ Finset.mem_insert_of_mem hbb_K1
      exact (Finset.mem_erase.mp (hP₁sub this)).1 rfl
    exact zmod_no_disjoint_order2_pairs hA h0 hbaB hbbB hb₁B hb₂B hba_ne_bb hb₁_ne_b₂ h2ab h2_12 hb₁_ne_a hb₁_ne_b
  -- Remaining hits with |P| ≥ 4: hit_ge4 = hit.filter (4 ≤ |P|) is NONEMPTY since hit.card = m - 1 ≥ 4 > 2 + 1!
  set hit4 := hit.filter fun pb => 4 ≤ pb.1.card
  have hhit_part : hit = L1 ∪ L3 ∪ hit4 := by
    ext pb
    simp only [L1, L3, hit4, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hpb
      have hge1 := hP_ge1 pb hpb
      have hne2 := hL2_empty pb hpb
      by_cases h1 : pb.1.card = 1
      · exact Or.inl (Or.inl ⟨hpb, h1⟩)
      · by_cases h3 : pb.1.card = 3
        · exact Or.inl (Or.inr ⟨hpb, h3⟩)
        · exact Or.inr ⟨hpb, by omega⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hhit4_ne : hit4.Nonempty := by
    apply Finset.card_pos.mp
    have hcu : hit.card ≤ L1.card + L3.card + hit4.card := by
      rw [hhit_part]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  -- Pick pb* ∈ hit4 minimizing pb*.1.card!
  rcases Finset.exists_min_image hit4 (fun pb => pb.1.card) hhit4_ne with ⟨pbS, hpbS_4, hminS⟩
  rcases Finset.mem_filter.mp hpbS_4 with ⟨hpbS_hit, hPS_ge4⟩
  rcases hunpack pbS hpbS_hit with ⟨hbSB, hPSsub, hsumS⟩
  -- Check cases |P*| = 4 vs |P*| ≥ 5:
  by_cases hPS4 : pbS.1.card = 4
  · -- If |P*| = 4, P* CANNOT contain any x ∈ K3 (3+2 = 5 > 4) nor x ∈ hit4 (min!), so P* ⊆ insert w K1 (card ≤ 3 < 4)!
    have hPS_sub : pbS.1 ⊆ insert w K1 := by
      intro x hxP
      have hxB : x ∈ B := Finset.mem_of_mem_erase (hPSsub hxP)
      rcases hmem_B_cases x hxB with hxw | hxK
      · rw [hxw]; exact Finset.mem_insert_self w K1
      · rcases hlookup x hxK with ⟨pb', hpb'_hit, hpb'x⟩
        rcases hunpack pb' hpb'_hit with ⟨hb'B, hP'sub, hsum'⟩
        have hne : pbS.2 ≠ pb'.2 := by
          rw [hpb'x]; exact (Finset.mem_erase.mp (hPSsub hxP)).1.symm
        have hstep := hit_step_universal hA h0 hbSB hb'B hPSsub hP'sub
          (hsumS.trans hsum'.symm) hne (hpb'x.symm ▸ hxP)
        have hge1' := hP_ge1 pb' hpb'_hit
        have hne2' := hL2_empty pb' hpb'_hit
        have hc1' : pb'.1.card = 1 := by omega
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨pb', Finset.mem_filter.mpr ⟨hpb'_hit, hc1'⟩, hpb'x⟩)
    have hle := (Finset.card_le_card hPS_sub).trans (Finset.card_insert_le w K1)
    omega
  · -- If |P*| ≥ 5, P* CANNOT contain any x ∈ hit4 (min!), so P* ⊆ insert w (K1 ∪ K3) (card ≤ 1 + 2 + 1 = 4 < 5)!
    have hPS_sub : pbS.1 ⊆ insert w (K1 ∪ K3) := by
      intro x hxP
      have hxB : x ∈ B := Finset.mem_of_mem_erase (hPSsub hxP)
      rcases hmem_B_cases x hxB with hxw | hxK
      · rw [hxw]; exact Finset.mem_insert_self w _
      · rcases hlookup x hxK with ⟨pb', hpb'_hit, hpb'x⟩
        rcases hunpack pb' hpb'_hit with ⟨hb'B, hP'sub, hsum'⟩
        have hne : pbS.2 ≠ pb'.2 := by
          rw [hpb'x]; exact (Finset.mem_erase.mp (hPSsub hxP)).1.symm
        have hstep := hit_step_universal hA h0 hbSB hb'B hPSsub hP'sub
          (hsumS.trans hsum'.symm) hne (hpb'x.symm ▸ hxP)
        have hge1' := hP_ge1 pb' hpb'_hit
        have hne2' := hL2_empty pb' hpb'_hit
        by_cases h4' : 4 ≤ pb'.1.card
        · have hle := hminS pb' (Finset.mem_filter.mpr ⟨hpb'_hit, h4'⟩)
          omega
        · by_cases h1' : pb'.1.card = 1
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left K3 (Finset.mem_image.mpr ⟨pb', Finset.mem_filter.mpr ⟨hpb'_hit, h1'⟩, hpb'x⟩))
          · have h3' : pb'.1.card = 3 := by omega
            exact Finset.mem_insert_of_mem (Finset.mem_union_right K1 (Finset.mem_image.mpr ⟨pb', Finset.mem_filter.mpr ⟨hpb'_hit, h3'⟩, hpb'x⟩))
    have hle1 := (Finset.card_le_card hPS_sub).trans (Finset.card_insert_le w (K1 ∪ K3))
    have hle2 := Finset.card_union_le K1 K3
    omega

/-- **Original Lemma 53C (Case (b) Universal `|hit_{B'}(u)| ≤ m - 2` for `m ≥ 4`):**
    When `bstar ∈ B` satisfies `2 * bstar = 0` (`B' = B.erase bstar`, `|B'| = m - 1`),
    toggling `bstar` maps `hit_{B'}(u)` bijectively onto `hit_{B'}(u + bstar)`, and EVERY `u : ZMod N`
    satisfies `hit_{B'}(u).card ≤ m - 2` (`|B'| - 1`) whenever `4 ≤ B.card`! -/
lemma cobalt_caseB_U_hit_le_m_sub_2 {N n : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hA : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A)
    (hm4 : 4 ≤ (A.erase 0).card)
    {bstar : ZMod N} (hbstarB : bstar ∈ A.erase 0) (hbstar2 : 2 * bstar = 0)
    (u : ZMod N) :
    let B := A.erase 0
    let B' := B.erase bstar
    let pairs := B'.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
    (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤ B.card - 2 := by
  intro B B' pairs
  have hBcard4 : 4 ≤ B.card := hm4
  have hB'card : B'.card = B.card - 1 := Finset.card_erase_of_mem hbstarB
  have hB'ge3 : 3 ≤ B'.card := by omega
  -- Injectivity of b ↦ 2 * b on B' (if 2*b₁ = 2*b₂ with b₁ ≠ b₂, then b₁ - b₂ = bstar → b₁ = b₂ + bstar, violating Inal!)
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
  -- Toggle bijection between hit(v) and hit(v + bstar) for ANY v : ZMod N
  let toggle : Finset (ZMod N) × ZMod N → Finset (ZMod N) × ZMod N := fun pb =>
    (if bstar ∈ pb.1 then pb.1.erase bstar else insert bstar pb.1, pb.2)
  have htoggle_sum : ∀ P : Finset (ZMod N),
      (∑ x ∈ (if bstar ∈ P then P.erase bstar else insert bstar P), x) = (∑ x ∈ P, x) + bstar := by
    intro P
    by_cases h : bstar ∈ P
    · rw [if_pos h]
      have hadd : bstar + ∑ x ∈ P.erase bstar, x = ∑ x ∈ P, x := Finset.add_sum_erase P id h
      have h2 : bstar + bstar = 0 := by rw [← two_mul]; exact hbstar2
      calc ∑ x ∈ P.erase bstar, x
          = (bstar + bstar) + ∑ x ∈ P.erase bstar, x := by rw [h2, zero_add]
        _ = (bstar + ∑ x ∈ P.erase bstar, x) + bstar := by ring
        _ = (∑ x ∈ P, x) + bstar := by rw [hadd]
    · rw [if_neg h, Finset.sum_insert h, add_comm]
  have htoggle_mem : ∀ pb ∈ pairs, toggle pb ∈ pairs := by
    intro pb hpb
    rcases Finset.mem_biUnion.mp hpb with ⟨b, hbB', hm⟩
    rcases Finset.mem_image.mp hm with ⟨P, hP, rfl⟩
    have hbne : bstar ≠ b := (Finset.mem_erase.mp hbB').1.symm
    have hbs_in_Bb : bstar ∈ B.erase b := Finset.mem_erase.mpr ⟨hbne, hbstarB⟩
    refine Finset.mem_biUnion.mpr ⟨b, hbB', Finset.mem_image.mpr ⟨_, ?_, rfl⟩⟩
    rw [Finset.mem_powerset] at hP ⊢
    by_cases h : bstar ∈ P
    · rw [if_pos h]; exact Finset.Subset.trans (Finset.erase_subset _ _) hP
    · rw [if_neg h, Finset.insert_subset_iff]; exact ⟨hbs_in_Bb, hP⟩
  have htoggle_val : ∀ pb, (∑ x ∈ (toggle pb).1, x) + 2 * (toggle pb).2 =
      ((∑ x ∈ pb.1, x) + 2 * pb.2) + bstar := by
    intro pb; dsimp only [toggle]; rw [htoggle_sum]; ring
  -- Assume for contradiction that hit(u).card = B'.card = B.card - 1!
  set hitU := pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u
  have hinjU := hit_snd_injOn hA h0 (B₀ := B') u
  have hU_sub : hitU.image Prod.snd ⊆ B' := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨pb, hpb, rfl⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hpb).1 with ⟨b', hb', hm⟩
    rcases Finset.mem_image.mp hm with ⟨P, _, rfl⟩
    exact hb'
  by_contra hgt
  push_neg at hgt
  have hUcard_eq : hitU.card = (hitU.image Prod.snd).card := (Finset.card_image_of_injOn hinjU).symm
  have hU_full : hitU.image Prod.snd = B' :=
    Finset.eq_of_subset_of_card_le hU_sub (by omega)
  -- Helper: given ANY v with hit(v).image Prod.snd = B' and ∃ b₀ ∈ B', 2*b₀ = v, derive False!
  have hkill_anchored : ∀ v : ZMod N,
      (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = v).image Prod.snd = B' →
      ∀ b₀ ∈ B', 2 * b₀ = v → False := by
    intro v hv_full b₀ hb₀B' h2b₀
    set hitV := pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = v
    have hinjV := hit_snd_injOn hA h0 (B₀ := B') v
    have hunpV : ∀ pb ∈ hitV, pb.2 ∈ B' ∧ pb.1 ⊆ B.erase pb.2 ∧ (∑ x ∈ pb.1, x) + 2 * pb.2 = v := by
      intro pb hpb
      rw [Finset.mem_filter] at hpb
      rcases Finset.mem_biUnion.mp hpb.1 with ⟨b, hb, hm⟩
      rcases Finset.mem_image.mp hm with ⟨P, hP, rfl⟩
      exact ⟨hb, Finset.mem_powerset.mp hP, hpb.2⟩
    have hlookV : ∀ b ∈ B', ∃ pb ∈ hitV, pb.2 = b := fun b hb => Finset.mem_image.mp (hv_full ▸ hb)
    have hpb₀_in : ((∅ : Finset (ZMod N)), b₀) ∈ hitV := by
      refine Finset.mem_filter.mpr ⟨?_, by simp [h2b₀]⟩
      exact Finset.mem_biUnion.mpr ⟨b₀, hb₀B', Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset _, rfl⟩⟩
    have hP_ne0_of_ne : ∀ pb ∈ hitV, pb.2 ≠ b₀ → pb.1 ≠ ∅ := by
      intro pb hpb hne hP0
      rcases hunpV pb hpb with ⟨hbB', _, hsum⟩
      rw [hP0, Finset.sum_empty, zero_add] at hsum
      exact hne (h2_inj_B' pb.2 hbB' b₀ hb₀B' (hsum.trans h2b₀.symm))
    -- Pick pb₁ ∈ hitV with pb₁.2 ≠ b₀ minimizing pb₁.1.card!
    set hitV1 := hitV.filter fun pb => pb.2 ≠ b₀
    have hV1_ne : hitV1.Nonempty := by
      have hcardV : hitV.card = B'.card := by
        rw [(Finset.card_image_of_injOn hinjV).symm, hv_full]
      have hsub : hitV1 = hitV.erase (∅, b₀) := by
        ext pb; simp only [hitV1, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hpb, hne⟩; exact ⟨fun h => hne (congrArg Prod.snd h), hpb⟩
        · rintro ⟨hne, hpb⟩; exact ⟨hpb, fun hsnd => hne (hinjV hpb hpb₀_in hsnd)⟩
      apply Finset.card_pos.mp
      rw [hsub, Finset.card_erase_of_mem hpb₀_in]; omega
    rcases Finset.exists_min_image hitV1 (fun pb => pb.1.card) hV1_ne with ⟨pb₁, hpb₁_V1, hmin₁⟩
    rcases Finset.mem_filter.mp hpb₁_V1 with ⟨hpb₁_V, hb₁_ne_b₀⟩
    rcases hunpV pb₁ hpb₁_V with ⟨hb₁B', hP₁sub, hsum₁⟩
    -- Every x ∈ pb₁.1 must lie in {bstar, b₀}!
    have hP₁_sub_pair : pb₁.1 ⊆ {bstar, b₀} := by
      intro x hxP₁
      have hxB : x ∈ B := Finset.mem_of_mem_erase (hP₁sub hxP₁)
      by_cases hxbs : x = bstar
      · rw [hxbs]; exact Finset.mem_insert_self _ _
      · by_cases hxb0 : x = b₀
        · rw [hxb0]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · have hxB' : x ∈ B' := Finset.mem_erase.mpr ⟨hxbs, hxB⟩
          rcases hlookV x hxB' with ⟨pb', hpb'_V, hpb'x⟩
          rcases hunpV pb' hpb'_V with ⟨hb'B', hP'sub, hsum'⟩
          have hpb'1 : pb' ∈ hitV1 := Finset.mem_filter.mpr ⟨hpb'_V, hpb'x.symm ▸ hxb0⟩
          have hle := hmin₁ pb' hpb'1
          have hne_x : pb₁.2 ≠ pb'.2 := by
            rw [hpb'x]; exact (Finset.mem_erase.mp (hP₁sub hxP₁)).1.symm
          have hstep := hit_step_universal hA h0 (Finset.mem_of_mem_erase hb₁B') (Finset.mem_of_mem_erase hb'B')
            hP₁sub hP'sub (hsum₁.trans hsum'.symm) hne_x (hpb'x.symm ▸ hxP₁)
          omega
    -- Check b₀ ∈ pb₁.1: if so, toggle BOTH (∅, b₀) and pb₁ -> ({bstar}, b₀) and ({b₀}, b₁) violate hit_step_universal!
    have hb₀_not_P₁ : b₀ ∉ pb₁.1 := by
      intro hb₀P₁
      have hstep0 := hit_step_universal hA h0 (Finset.mem_of_mem_erase hb₁B') (Finset.mem_of_mem_erase hb₀B')
        hP₁sub (Finset.empty_subset _) (hsum₁.trans (by simp [h2b₀])) hb₁_ne_b₀ hb₀P₁
      rw [Finset.card_empty] at hstep0
      have hbs_ne_b₀ : bstar ≠ b₀ := (Finset.mem_erase.mp hb₀B').1.symm
      have hP₁_eq : pb₁.1 = {bstar, b₀} :=
        Finset.eq_of_subset_of_card_le hP₁_sub_pair (by rw [Finset.card_pair hbs_ne_b₀]; omega)
      -- Toggle pb₁ gives ({b₀}, pb₁.2) and toggle (∅, b₀) gives ({bstar}, b₀), BOTH with value v + bstar!
      have ht1_mem := htoggle_mem pb₁ (Finset.mem_filter.mp hpb₁_V).1
      have ht0_mem := htoggle_mem (∅, b₀) (Finset.mem_filter.mp hpb₀_in).1
      have ht1_P : (toggle pb₁).1 = {b₀} := by
        dsimp only [toggle]; rw [hP₁_eq, if_pos (Finset.mem_insert_self _ _)]
        ext y; simp [hbs_ne_b₀, eq_comm]
      have ht0_P : (toggle (∅, b₀)).1 = {bstar} := by
        dsimp only [toggle]; simp
      have ht1_sub : (toggle pb₁).1 ⊆ B.erase pb₁.2 := by
        rcases Finset.mem_biUnion.mp ht1_mem with ⟨b, _, hm⟩
        rcases Finset.mem_image.mp hm with ⟨P, hP, hEq⟩
        have hbEq : b = pb₁.2 := congrArg Prod.snd hEq
        have hPEq : P = (toggle pb₁).1 := congrArg Prod.fst hEq
        rw [← hPEq, ← hbEq]; exact Finset.mem_powerset.mp hP
      have ht0_sub : (toggle (∅, b₀)).1 ⊆ B.erase b₀ := by
        rcases Finset.mem_biUnion.mp ht0_mem with ⟨b, _, hm⟩
        rcases Finset.mem_image.mp hm with ⟨P, hP, hEq⟩
        have hbEq : b = b₀ := congrArg Prod.snd hEq
        have hPEq : P = (toggle (∅, b₀)).1 := congrArg Prod.fst hEq
        rw [← hPEq, ← hbEq]; exact Finset.mem_powerset.mp hP
      have htsum : (∑ x ∈ (toggle pb₁).1, x) + 2 * pb₁.2 = (∑ x ∈ (toggle (∅, b₀)).1, x) + 2 * b₀ := by
        have h1 := htoggle_val pb₁
        have h2 := htoggle_val (∅, b₀)
        dsimp only [toggle] at h1 h2 ⊢
        rw [h1, h2, hsum₁]; simp [h2b₀]
      have hstepT := hit_step_universal hA h0 (Finset.mem_of_mem_erase hb₁B') (Finset.mem_of_mem_erase hb₀B')
        ht1_sub ht0_sub htsum hb₁_ne_b₀ (ht1_P ▸ Finset.mem_singleton_self b₀)
      rw [ht1_P, ht0_P, Finset.card_singleton, Finset.card_singleton] at hstepT
      omega
    -- Therefore pb₁.1 = {bstar}!
    have hP₁_ne0 := hP_ne0_of_ne pb₁ hpb₁_V hb₁_ne_b₀
    have hP₁_eq_bs : pb₁.1 = {bstar} := by
      have hsub_bs : pb₁.1 ⊆ {bstar} := by
        intro x hx
        rcases Finset.mem_insert.mp (hP₁_sub_pair hx) with hx_bs | hb0
        · rw [hx_bs]; exact Finset.mem_singleton_self bstar
        · exact False.elim (hb₀_not_P₁ (Finset.mem_singleton.mp hb0 ▸ hx))
      have hc1 : 1 ≤ pb₁.1.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP₁_ne0)
      exact Finset.eq_of_subset_of_card_le hsub_bs (by rw [Finset.card_singleton]; omega)
    -- Now pick pb₂ ∈ hitV with pb₂.2 ∉ {b₀, pb₁.2} (nonempty since B'.card ≥ 3!) minimizing pb₂.1.card!
    set hitV2 := hitV1.erase pb₁
    have hV2_ne : hitV2.Nonempty := by
      have hcardV : hitV.card = B'.card := by
        rw [(Finset.card_image_of_injOn hinjV).symm, hv_full]
      have hsub1 : hitV1 = hitV.erase (∅, b₀) := by
        ext pb; simp only [hitV1, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hpb, hne⟩; exact ⟨fun h => hne (congrArg Prod.snd h), hpb⟩
        · rintro ⟨hne, hpb⟩; exact ⟨hpb, fun hsnd => hne (hinjV hpb hpb₀_in hsnd)⟩
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hpb₁_V1, hsub1, Finset.card_erase_of_mem hpb₀_in]; omega
    rcases Finset.exists_min_image hitV2 (fun pb => pb.1.card) hV2_ne with ⟨pb₂, hpb₂_V2, hmin₂⟩
    have hpb₂_ne1 : pb₂ ≠ pb₁ := (Finset.mem_erase.mp hpb₂_V2).1
    have hpb₂_V1 : pb₂ ∈ hitV1 := (Finset.mem_erase.mp hpb₂_V2).2
    rcases Finset.mem_filter.mp hpb₂_V1 with ⟨hpb₂_V, hb₂_ne_b₀⟩
    rcases hunpV pb₂ hpb₂_V with ⟨hb₂B', hP₂sub, hsum₂⟩
    have hb₂_ne_b₁ : pb₂.2 ≠ pb₁.2 := fun heq => hpb₂_ne1 (hinjV hpb₂_V hpb₁_V heq)
    -- Every x ∈ pb₂.1 must lie in {bstar, b₀, pb₁.2}!
    have hP₂_sub3 : pb₂.1 ⊆ {bstar, b₀, pb₁.2} := by
      intro x hxP₂
      have hxB : x ∈ B := Finset.mem_of_mem_erase (hP₂sub hxP₂)
      by_cases hxbs : x = bstar
      · rw [hxbs]; exact Finset.mem_insert_self _ _
      · by_cases hxb0 : x = b₀
        · rw [hxb0]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · by_cases hxb1 : x = pb₁.2
          · rw [hxb1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · have hxB' : x ∈ B' := Finset.mem_erase.mpr ⟨hxbs, hxB⟩
            rcases hlookV x hxB' with ⟨pb', hpb'_V, hpb'x⟩
            rcases hunpV pb' hpb'_V with ⟨hb'B', hP'sub, hsum'⟩
            have hpb'2 : pb' ∈ hitV2 :=
              Finset.mem_erase.mpr ⟨fun h => hxb1 (hpb'x.symm.trans (congrArg Prod.snd h)),
                Finset.mem_filter.mpr ⟨hpb'_V, hpb'x.symm ▸ hxb0⟩⟩
            have hle := hmin₂ pb' hpb'2
            have hne_x : pb₂.2 ≠ pb'.2 := by
              rw [hpb'x]; exact (Finset.mem_erase.mp (hP₂sub hxP₂)).1.symm
            have hstep := hit_step_universal hA h0 (Finset.mem_of_mem_erase hb₂B') (Finset.mem_of_mem_erase hb'B')
              hP₂sub hP'sub (hsum₂.trans hsum'.symm) hne_x (hpb'x.symm ▸ hxP₂)
            omega
    -- Check that b₀ ∈ pb₂.1 AND bstar ∈ pb₂.1 (else contradiction), THEN toggle pb₂ vs toggle (∅, b₀)!
    have hP₂_ne0 := hP_ne0_of_ne pb₂ hpb₂_V hb₂_ne_b₀
    have hP₂_ne_bs : pb₂.1 ≠ {bstar} := by
      intro hEq
      have h2eq : 2 * pb₂.2 = 2 * pb₁.2 := by
        have h := hsum₂.trans hsum₁.symm
        rw [hEq, hP₁_eq_bs] at h
        exact add_left_cancel h
      exact hb₂_ne_b₁ (h2_inj_B' pb₂.2 hb₂B' pb₁.2 hb₁B' h2eq)
    have hP₂_card_ge : (b₀ ∈ pb₂.1 ∧ bstar ∈ pb₂.1) ∧ pb₂.1.card ≤ 3 := by
      have hc_le3 : pb₂.1.card ≤ 3 := by
        have h1 := Finset.card_le_card hP₂_sub3
        have h2 := Finset.card_insert_le bstar ({b₀, pb₁.2} : Finset (ZMod N))
        have h3 := Finset.card_insert_le b₀ ({pb₁.2} : Finset (ZMod N))
        rw [Finset.card_singleton] at h3; omega
      by_cases hb1_in : pb₁.2 ∈ pb₂.1
      · have hstep1 := hit_step_universal hA h0 (Finset.mem_of_mem_erase hb₂B') (Finset.mem_of_mem_erase hb₁B')
          hP₂sub hP₁sub (hsum₂.trans hsum₁.symm) hb₂_ne_b₁ hb1_in
        rw [hP₁_eq_bs, Finset.card_singleton] at hstep1
        have hbs_ne0 : bstar ≠ b₀ := (Finset.mem_erase.mp hb₀B').1.symm
        have hbs_ne1 : bstar ≠ pb₁.2 := (Finset.mem_erase.mp hb₁B').1.symm
        have h3eq : ({bstar, b₀, pb₁.2} : Finset (ZMod N)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hb₁_ne_b₀.symm]
          simp [hbs_ne0, hbs_ne1]
        have hP₂_eq3 : pb₂.1 = {bstar, b₀, pb₁.2} := Finset.eq_of_subset_of_card_le hP₂_sub3 (by omega)
        exact ⟨⟨hP₂_eq3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                hP₂_eq3 ▸ Finset.mem_insert_self _ _⟩, hc_le3⟩
      · have hP₂_sub2 : pb₂.1 ⊆ {bstar, b₀} := by
          intro x hx
          rcases Finset.mem_insert.mp (hP₂_sub3 hx) with rfl | hx2
          · exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp hx2 with rfl | hx1
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · exact False.elim (hb1_in (Finset.mem_singleton.mp hx1 ▸ hx))
        have hb0_in : b₀ ∈ pb₂.1 := by
          by_contra hnb0
          have hsub_bs : pb₂.1 ⊆ {bstar} := by
            intro x hx
            rcases Finset.mem_insert.mp (hP₂_sub2 hx) with rfl | hx0
            · exact Finset.mem_singleton_self _
            · exact False.elim (hnb0 (Finset.mem_singleton.mp hx0 ▸ hx))
          have hc1 : 1 ≤ pb₂.1.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP₂_ne0)
          exact hP₂_ne_bs (Finset.eq_of_subset_of_card_le hsub_bs (by rw [Finset.card_singleton]; omega))
        have hstep0 := hit_step_universal hA h0 (Finset.mem_of_mem_erase hb₂B') (Finset.mem_of_mem_erase hb₀B')
          hP₂sub (Finset.empty_subset _) (hsum₂.trans (by simp [h2b₀])) hb₂_ne_b₀ hb0_in
        rw [Finset.card_empty] at hstep0
        have hbs_ne0 : bstar ≠ b₀ := (Finset.mem_erase.mp hb₀B').1.symm
        have hP₂_eq2 : pb₂.1 = {bstar, b₀} :=
          Finset.eq_of_subset_of_card_le hP₂_sub2 (by rw [Finset.card_pair hbs_ne0]; omega)
        exact ⟨⟨hb0_in, hP₂_eq2 ▸ Finset.mem_insert_self _ _⟩, hc_le3⟩
    -- NOW toggle pb₂ AND toggle (∅, b₀):
    -- Since bstar ∈ pb₂.1, |(toggle pb₂).1| = pb₂.1.card - 1 ≤ 2, AND b₀ ∈ (toggle pb₂).1!
    -- Meanwhile |(toggle (∅, b₀)).1| = |{bstar}| = 1!
    -- Apply hit_step_universal to (toggle pb₂) and (toggle (∅, b₀)): 1 + 2 = 3 ≤ 2, CONTRADICTION!
    rcases hP₂_card_ge with ⟨⟨hb0_in_P₂, hbs_in_P₂⟩, hc_le3⟩
    have ht2_mem := htoggle_mem pb₂ (Finset.mem_filter.mp hpb₂_V).1
    have ht0_mem := htoggle_mem (∅, b₀) (Finset.mem_filter.mp hpb₀_in).1
    have ht2_P : (toggle pb₂).1 = pb₂.1.erase bstar := by dsimp only [toggle]; rw [if_pos hbs_in_P₂]
    have ht0_P : (toggle (∅, b₀)).1 = {bstar} := by dsimp only [toggle]; simp
    have ht2_sub : (toggle pb₂).1 ⊆ B.erase pb₂.2 := by
      rcases Finset.mem_biUnion.mp ht2_mem with ⟨b, _, hm⟩
      rcases Finset.mem_image.mp hm with ⟨P, hP, hEq⟩
      rw [← congrArg Prod.fst hEq, ← congrArg Prod.snd hEq]; exact Finset.mem_powerset.mp hP
    have ht0_sub : (toggle (∅, b₀)).1 ⊆ B.erase b₀ := by
      rcases Finset.mem_biUnion.mp ht0_mem with ⟨b, _, hm⟩
      rcases Finset.mem_image.mp hm with ⟨P, hP, hEq⟩
      have h1 : P = (toggle (∅, b₀)).1 := congrArg Prod.fst hEq
      have h2 : b = b₀ := congrArg Prod.snd hEq
      rw [← h1, ← h2]; exact Finset.mem_powerset.mp hP
    have htsum : (∑ x ∈ (toggle pb₂).1, x) + 2 * pb₂.2 = (∑ x ∈ (toggle (∅, b₀)).1, x) + 2 * b₀ := by
      have h1 := htoggle_val pb₂
      have h2 := htoggle_val (∅, b₀)
      dsimp only [toggle] at h1 h2 ⊢
      rw [h1, h2, hsum₂]; simp [h2b₀]
    have hb0_in_t2 : b₀ ∈ (toggle pb₂).1 := by
      rw [ht2_P]; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb₀B').1, hb0_in_P₂⟩
    have hstepT := hit_step_universal hA h0 (Finset.mem_of_mem_erase hb₂B') (Finset.mem_of_mem_erase hb₀B')
      ht2_sub ht0_sub htsum hb₂_ne_b₀ hb0_in_t2
    rw [ht2_P, ht0_P, Finset.card_erase_of_mem hbs_in_P₂, Finset.card_singleton] at hstepT
    omega
  -- Finally, pick pb₀ ∈ hitU minimizing pb₀.1.card: its P must lie in {bstar} (so P = ∅ OR P = {bstar})!
  have hhitU_ne : hitU.Nonempty := Finset.card_pos.mp (by omega)
  rcases Finset.exists_min_image hitU (fun pb => pb.1.card) hhitU_ne with ⟨pb₀, hpb₀_U, hmin₀⟩
  have hunpU : ∀ pb ∈ hitU, pb.2 ∈ B' ∧ pb.1 ⊆ B.erase pb.2 ∧ (∑ x ∈ pb.1, x) + 2 * pb.2 = u := by
    intro pb hpb
    rw [Finset.mem_filter] at hpb
    rcases Finset.mem_biUnion.mp hpb.1 with ⟨b, hb, hm⟩
    rcases Finset.mem_image.mp hm with ⟨P, hP, rfl⟩
    exact ⟨hb, Finset.mem_powerset.mp hP, hpb.2⟩
  rcases hunpU pb₀ hpb₀_U with ⟨hb₀B', hP₀sub, hsum₀⟩
  have hP₀_sub_bs : pb₀.1 ⊆ {bstar} := by
    intro x hxP₀
    have hxB : x ∈ B := Finset.mem_of_mem_erase (hP₀sub hxP₀)
    by_cases hxbs : x = bstar
    · rw [hxbs]; exact Finset.mem_singleton_self _
    · have hxB' : x ∈ B' := Finset.mem_erase.mpr ⟨hxbs, hxB⟩
      rcases Finset.mem_image.mp (hU_full ▸ hxB') with ⟨pb', hpb'_U, hpb'x⟩
      rcases hunpU pb' hpb'_U with ⟨hb'B', hP'sub, hsum'⟩
      have hle := hmin₀ pb' hpb'_U
      have hne_x : pb₀.2 ≠ pb'.2 := by
        rw [hpb'x]; exact (Finset.mem_erase.mp (hP₀sub hxP₀)).1.symm
      have hstep := hit_step_universal hA h0 (Finset.mem_of_mem_erase hb₀B') (Finset.mem_of_mem_erase hb'B')
        hP₀sub hP'sub (hsum₀.trans hsum'.symm) hne_x (hpb'x.symm ▸ hxP₀)
      omega
  by_cases hP₀0 : pb₀.1 = ∅
  · rw [hP₀0, Finset.sum_empty, zero_add] at hsum₀
    exact hkill_anchored u hU_full pb₀.2 hb₀B' hsum₀
  · have hc1 : 1 ≤ pb₀.1.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP₀0)
    have hP₀_eq_bs : pb₀.1 = {bstar} :=
      Finset.eq_of_subset_of_card_le hP₀_sub_bs (by rw [Finset.card_singleton]; omega)
    rw [hP₀_eq_bs, Finset.sum_singleton] at hsum₀
    have h2b₀ : 2 * pb₀.2 = u + bstar := by
      have h2 : bstar + bstar = 0 := by rw [← two_mul]; exact hbstar2
      calc 2 * pb₀.2 = (bstar + bstar) + 2 * pb₀.2 := by rw [h2, zero_add]
        _ = (bstar + 2 * pb₀.2) + bstar := by ring
        _ = u + bstar := by rw [hsum₀]
    have hUb_full : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u + bstar).image Prod.snd = B' := by
      apply Finset.eq_of_subset_of_card_le
      · intro b hb
        rcases Finset.mem_image.mp hb with ⟨pb, hpb, rfl⟩
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hpb).1 with ⟨b', hb', hm⟩
        rcases Finset.mem_image.mp hm with ⟨P, _, rfl⟩
        exact hb'
      · have hsub_img : B' ⊆ (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u + bstar).image Prod.snd := by
          intro b hb
          rcases Finset.mem_image.mp (hU_full ▸ hb) with ⟨pb, hpb, rfl⟩
          refine Finset.mem_image.mpr ⟨toggle pb, Finset.mem_filter.mpr ⟨htoggle_mem pb (Finset.mem_filter.mp hpb).1, ?_⟩, rfl⟩
          rw [htoggle_val, (Finset.mem_filter.mp hpb).2]
        exact Finset.card_le_card hsub_img
    exact hkill_anchored (u + bstar) hUb_full pb₀.2 hb₀B' h2b₀

end CobaltOriginalUpperBounds

/-- **MAIN ORIGINAL THEOREM 53 (Cobalt Sharper Universal Lower Bound — Strictly Beats Sitjar's Cyclic
    Bound Theorem 3.3 for ALL `n ≥ 6` and Full Combined Bound for ALL `n ≥ 7`):**
    For EVERY `6 ≤ n` and `[NeZero N]`, any `ValidFonSet N n A` satisfies:
      `(n - 3) * (N - 2^(n - 1)) ≥ 2^(n - 1) - n`,
    equivalently:
      `2^(n - 1) + (2^(n - 1) - n + (n - 4)) / (n - 3) ≤ N`! -/
theorem cobalt_sharper_cyclic_lower_bound {N n : ℕ} [NeZero N] (hn : 6 ≤ n)
    {A : Finset (ZMod N)} (hA : ValidFonSet N n A) :
    2 ^ (n - 1) + (2 ^ (n - 1) - n + (n - 4)) / (n - 3) ≤ N := by
  have hne : A.Nonempty := Finset.card_pos.mp (by rw [hA.1]; omega)
  rcases hne with ⟨a₀, ha₀⟩
  let A' := A.image (· + (-a₀))
  have hA' : ValidFonSet N n A' := validFonSet_translate hA (-a₀)
  have h0 : (0 : ZMod N) ∈ A' := Finset.mem_image.mpr ⟨a₀, ha₀, add_neg_cancel a₀⟩
  set B := A'.erase 0
  have hBm : B.card = n - 1 := by rw [Finset.card_erase_of_mem h0, hA'.1]
  set m := n - 1
  have hm5 : 5 ≤ m := by omega
  have hinj := inal_subset_sum_injective hA' h0
  set C : Finset (ZMod N) := B.powerset.image (fun Q => ∑ x ∈ Q, x)
  have hCcard : C.card = 2 ^ m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_powerset, hBm]
  set U : Finset (ZMod N) := Finset.univ \ C
  have hUN : C.card + U.card = N := by
    have h1 : U.card + C.card = (Finset.univ : Finset (ZMod N)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
    rw [Finset.card_univ, ZMod.card] at h1
    omega
  -- Suffices to prove: 2^m - 1 - m ≤ (m - 2) * U.card!
  suffices hkey : 2 ^ m - 1 - m ≤ (m - 2) * U.card by
    have hdiv : (2 ^ m - 1 - m + (m - 3)) / (m - 2) ≤ U.card := by
      have hm2pos : 0 < m - 2 := by omega
      exact (Nat.div_le_iff_le_mul_add_pred hm2pos).mpr (by omega)
    have hNm : 2 ^ m + U.card = N := by omega
    have h2m_lt : m < 2 ^ m := Nat.lt_two_pow_self
    have h2m_eq : 2 ^ (n - 1) = 2 ^ m := rfl
    have heq1 : 2 ^ (n - 1) - n = 2 ^ m - 1 - m := by rw [h2m_eq]; omega
    have heq2 : n - 4 = m - 3 := by omega
    have heq3 : n - 3 = m - 2 := by omega
    rw [h2m_eq, heq1, heq2, heq3]
    omega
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
      intro b₁ _ b₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨P₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨P₂, _, h2⟩
      exact hne (congrArg Prod.snd h2).symm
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
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro pb h₁ h₂
        rw [Finset.mem_filter] at h₁ h₂
        exact hne (h₁.2.symm.trans h₂.2)
    exact ⟨hcard_p, hsplit, hfibU⟩
  -- Dichotomy: Case (a) ∀ b ∈ B, 2*b ≠ 0; Case (b) ∃ b* ∈ B, 2*b* = 0!
  by_cases hcaseA : ∀ b ∈ B, 2 * b ≠ 0
  · -- Case (a): take B₀ = B
    rcases hpairs_split B (Finset.Subset.refl B) with ⟨hcard_p, hsplit, hfibU⟩
    set pairs := B.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
    -- Lower bound on U-hits from Sitjar's C-bound: U_hits ≥ 2^m - 1
    have hC_bound : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card ≤
        m * 2 ^ (m - 1) - (2 ^ m - 1) := by
      have hfibC : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card =
          ∑ Q ∈ B.powerset, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ Q, x).card := by
        have h1 : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card =
            ∑ c ∈ C, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = c).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext pb; simp [and_comm]
          · intro c₁ _ c₂ _ hne
            change Disjoint _ _; rw [Finset.disjoint_left]
            intro pb h₁ h₂; rw [Finset.mem_filter] at h₁ h₂
            exact hne (h₁.2.symm.trans h₂.2)
        rw [h1, Finset.sum_image hinj]
      rw [hfibC]
      calc ∑ Q ∈ B.powerset, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ Q, x).card
          ≤ ∑ Q ∈ B.powerset, ((B \ Q).card - 1) :=
              Finset.sum_le_sum fun Q hQ => sitjar_lem_G2 hA' h0 (Finset.Subset.refl B) hcaseA (Finset.mem_powerset.mp hQ)
        _ = B.card * 2 ^ (B.card - 1) - (2 ^ B.card - 1) := sum_powerset_card_sdiff_sub_one B (by omega)
        _ = m * 2 ^ (m - 1) - (2 ^ m - 1) := by rw [hBm]
    -- Cobalt's NEW sharper upper bound on U-hits: split U into D_+ = B.image (2*·) and U \ D_+!
    set Dp : Finset (ZMod N) := B.image (2 * ·)
    have hDp_sub_U : Dp ⊆ U := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨b, hbB, rfl⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hC => ?_⟩
      rcases Finset.mem_image.mp hC with ⟨Q, hQ, hsum⟩
      exact inal_doubles_lemma hA' h0 hbB (hcaseA b hbB) (Finset.mem_powerset.mp hQ) hsum.symm
    have hDp_card_le : Dp.card ≤ m := (Finset.card_image_le).trans (by omega)
    have hU_upper : ∑ u ∈ U, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤
        (m - 2) * U.card + m := by
      have hpartU : U = Dp ∪ (U \ Dp) := (Finset.union_sdiff_of_subset hDp_sub_U).symm
      have hdisjU : Disjoint Dp (U \ Dp) := Finset.disjoint_sdiff
      have hsum_split : ∑ u ∈ U, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card =
          (∑ u ∈ Dp, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card) +
          (∑ u ∈ U \ Dp, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card) := by
        conv_lhs => rw [hpartU]
        exact Finset.sum_union hdisjU
      rw [hsum_split]
      have hDp_sum : ∑ u ∈ Dp, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤
          Dp.card * (m - 1) := by
        calc ∑ u ∈ Dp, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card
            ≤ ∑ _u ∈ Dp, (m - 1) := Finset.sum_le_sum fun u _ => by
                have hBm_eq : (A'.erase 0).card = m := hBm
                have h := cobalt_caseA_U_hit_le_m_sub_1 hA' h0 (by omega) u
                simpa [B, pairs, hBm_eq] using h
          _ = Dp.card * (m - 1) := by rw [Finset.sum_const, smul_eq_mul]
      have hRest_sum : ∑ u ∈ U \ Dp, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤
          (U \ Dp).card * (m - 2) := by
        calc ∑ u ∈ U \ Dp, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card
            ≤ ∑ _u ∈ U \ Dp, (m - 2) := Finset.sum_le_sum fun u hu => by
                have hu_not : ∀ b ∈ B, 2 * b ≠ u := fun b hb hEq =>
                  (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨b, hb, hEq⟩)
                have hBm_eq : (A'.erase 0).card = m := hBm
                have h := cobalt_caseA_U_nonDp_hit_le_m_sub_2 hA' h0 (by omega) u hu_not
                simpa [B, pairs, hBm_eq] using h
          _ = (U \ Dp).card * (m - 2) := by rw [Finset.sum_const, smul_eq_mul]
      have hU_card_split : Dp.card + (U \ Dp).card = U.card := by
        rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hDp_sub_U
      have hlin : Dp.card * (m - 1) + (U \ Dp).card * (m - 2) = (m - 2) * U.card + Dp.card := by
        have hm1 : m - 1 = (m - 2) + 1 := by omega
        rw [hm1, mul_add, mul_one, ← hU_card_split]; ring
      omega
    have hpow_le : 2 ^ m - 1 ≤ m * 2 ^ (m - 1) := by
      have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have hge2 : 2 * 2 ^ (m - 1) ≤ m * 2 ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [hBm] at hcard_p
    omega
  · -- Case (b): ∃ b* ∈ B with 2*b* = 0; take B' = B.erase b* (card m - 1)
    push_neg at hcaseA
    rcases hcaseA with ⟨bstar, hbstarB, hbstar2⟩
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
        · rw [if_pos h]
          have hadd : bstar + ∑ x ∈ P.erase bstar, x = ∑ x ∈ P, x := Finset.add_sum_erase P id h
          have h2 : bstar + bstar = 0 := by rw [← two_mul]; exact hbstar2
          calc ∑ x ∈ P.erase bstar, x
              = (bstar + bstar) + ∑ x ∈ P.erase bstar, x := by rw [h2, zero_add]
            _ = (bstar + ∑ x ∈ P.erase bstar, x) + bstar := by ring
            _ = (∑ x ∈ P, x) + bstar := by rw [hadd]
        · rw [if_neg h, Finset.sum_insert h, add_comm]
      have htoggle_invol : ∀ pb, toggle (toggle pb) = pb := by
        intro pb; dsimp only [toggle]
        by_cases h : bstar ∈ pb.1
        · rw [if_pos h, if_neg (Finset.notMem_erase bstar pb.1), Finset.insert_erase h]
        · rw [if_neg h, if_pos (Finset.mem_insert_self bstar pb.1), Finset.erase_insert h]
      have htoggle_mem : ∀ pb ∈ pairs, toggle pb ∈ pairs := by
        intro pb hpb
        rcases Finset.mem_biUnion.mp hpb with ⟨b, hbB', hm⟩
        rcases Finset.mem_image.mp hm with ⟨P, hP, rfl⟩
        have hbne : bstar ≠ b := (Finset.mem_erase.mp hbB').1.symm
        have hbs_in_Bb : bstar ∈ B.erase b := Finset.mem_erase.mpr ⟨hbne, hbstarB⟩
        refine Finset.mem_biUnion.mpr ⟨b, hbB', Finset.mem_image.mpr ⟨_, ?_, rfl⟩⟩
        rw [Finset.mem_powerset] at hP ⊢
        by_cases h : bstar ∈ P
        · rw [if_pos h]; exact Finset.Subset.trans (Finset.erase_subset _ _) hP
        · rw [if_neg h, Finset.insert_subset_iff]; exact ⟨hbs_in_Bb, hP⟩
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
          · intro c₁ _ c₂ _ hne
            change Disjoint _ _; rw [Finset.disjoint_left]
            intro pb h₁ h₂; rw [Finset.mem_filter] at h₁ h₂
            exact hne (h₁.2.symm.trans h₂.2)
        rw [h1, Finset.sum_image hinj]
      rw [hfibC]
      have hpart : B.powerset = B'.powerset ∪ (B'.powerset.image (insert bstar)) := by
        ext Q; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hQB
          by_cases h : bstar ∈ Q
          · right; exact ⟨Q.erase bstar, Finset.erase_subset_erase bstar hQB, Finset.insert_erase h⟩
          · left; intro x hx; exact Finset.mem_erase.mpr ⟨fun hxb => h (hxb ▸ hx), hQB hx⟩
        · rintro (hQB' | ⟨R, hRB', rfl⟩)
          · exact Finset.Subset.trans hQB' (Finset.erase_subset _ _)
          · rw [Finset.insert_subset_iff]; exact ⟨hbstarB, Finset.Subset.trans hRB' (Finset.erase_subset _ _)⟩
      have hdisj_p : Disjoint B'.powerset (B'.powerset.image (insert bstar)) := by
        rw [Finset.disjoint_left]; intro Q h1 h2
        rcases Finset.mem_image.mp h2 with ⟨R, _, rfl⟩
        exact (Finset.mem_erase.mp (Finset.mem_powerset.mp h1 (Finset.mem_insert_self bstar R))).1 rfl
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
          _ = B'.card * 2 ^ (B'.card - 1) - (2 ^ B'.card - 1) := sum_powerset_card_sdiff_sub_one B' (by omega)
          _ = (m - 1) * 2 ^ (m - 2) - (2 ^ (m - 1) - 1) := by rw [hB'card]; congr 2
      have h2pow : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by
        conv_rhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
      have h2powm : 2 * 2 ^ (m - 1) = 2 ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have hsub_ok : 2 ^ (m - 1) - 1 ≤ (m - 1) * 2 ^ (m - 2) := by
        have : 2 * 2 ^ (m - 2) ≤ (m - 1) * 2 ^ (m - 2) := Nat.mul_le_mul_right _ (by omega)
        omega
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
    -- Cobalt's NEW Case (b) U-upper bound: EVERY u ∈ U has |hit_{B'}(u)| ≤ m - 2!
    have hU_upper : ∑ u ∈ U, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤
        (m - 2) * U.card := by
      calc ∑ u ∈ U, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card
          ≤ ∑ _u ∈ U, (m - 2) := Finset.sum_le_sum fun u _ => by
              have hBm_eq : (A'.erase 0).card = m := hBm
              have h := cobalt_caseB_U_hit_le_m_sub_2 hA' h0 (by omega) hbstarB hbstar2 u
              simpa [B, B', pairs, hBm_eq] using h
        _ = U.card * (m - 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (m - 2) * U.card := mul_comm _ _
    have hpow_le : 2 ^ m - 2 ≤ (m - 1) * 2 ^ (m - 1) := by
      have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have hge2 : 2 * 2 ^ (m - 1) ≤ (m - 1) * 2 ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [hB'card] at hcard_p
    omega

/-- **COROLLARY 53.1 (`N_min(11) ≥ 1,151` — +24 moduli strictly beyond Sitjar's `1,127`!):** -/
theorem cobalt_n11_ge_1151 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : ValidFonSet N 11 A) :
    1151 ≤ N := by
  have h := cobalt_sharper_cyclic_lower_bound (by decide : 6 ≤ 11) hA
  norm_num at h
  exact h

/-- **COROLLARY 53.2 (`N_min(12) ≥ 2,275` — +40 moduli strictly beyond Sitjar's `2,235`!):** -/
theorem cobalt_n12_ge_2275 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : ValidFonSet N 12 A) :
    2275 ≤ N := by
  have h := cobalt_sharper_cyclic_lower_bound (by decide : 6 ≤ 12) hA
  norm_num at h
  exact h

/-- **COROLLARY 53.3 (`N_min(10) ≥ 584` — +15 moduli strictly beyond Sitjar's `569`!):** -/
theorem cobalt_n10_ge_584 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : ValidFonSet N 10 A) :
    584 ≤ N := by
  have h := cobalt_sharper_cyclic_lower_bound (by decide : 6 ≤ 10) hA
  norm_num at h
  exact h

/-- Fast decidable uniqueness checker for `(c1, c3, c7, c15)` on `{0, 1, 3, 7, 15} ⊆ ZMod 28`. -/
def checkUniqueN28 : Bool :=
  (List.range 6).all fun c1 =>
    (List.range 6).all fun c3 =>
      (List.range 6).all fun c7 =>
        (List.range 6).all fun c15 =>
          if c1 + c3 + c7 + c15 ≤ 5 ∧ (c1 + 3 * c3 + 7 * c7 + 15 * c15) % 28 = 26 then
            c1 == 1 && c3 == 1 && c7 == 1 && c15 == 1
          else true

lemma checkUniqueN28_true : checkUniqueN28 = true := by decide

lemma unique_n28_counts {c1 c3 c7 c15 : ℕ}
    (hle : c1 + c3 + c7 + c15 ≤ 5)
    (hmod : (c1 + 3 * c3 + 7 * c7 + 15 * c15) % 28 = 26) :
    c1 = 1 ∧ c3 = 1 ∧ c7 = 1 ∧ c15 = 1 := by
  have hAll := checkUniqueN28_true
  unfold checkUniqueN28 at hAll
  have h1 := List.all_eq_true.mp hAll c1 (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h1 c3 (List.mem_range.mpr (by omega))
  have h7 := List.all_eq_true.mp h3 c7 (List.mem_range.mpr (by omega))
  have h15 := List.all_eq_true.mp h7 c15 (List.mem_range.mpr (by omega))
  simp only [hle, hmod, and_self, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h15
  exact ⟨h15.1.1.1, h15.1.1.2, h15.1.2, h15.2⟩

/-- **Mandatory Non-Vacuity Sharpness Mutant (`M53`):**
    Proves the `m ≥ 5` (`n ≥ 6`) hypothesis in `cobalt_caseA_U_nonDp_hit_le_m_sub_2` is EXACTLY SHARP!
    At `n = 5` (`m = 4`), `N = 28`, `A = {0, 1, 3, 7, 15}` is a genuine `ValidFonSet 28 5 A` with
    `∀ b ∈ B, 2 * b ≠ 0` and `∀ b ∈ B, 2 * b ≠ 5` (`5 ∉ D_+`), yet `u = 5` achieves
    `3 = m - 1 > m - 2 = 2` hits `({3}, 1), ({3}, 15), ({1, 3, 15}, 7)`! -/
theorem mutant_M53_n5_N28_hits_m_sub_1_outside_Dp :
    ∃ A : Finset (ZMod 28),
      let B := A.erase 0
      let pairs := B.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
      ValidFonSet 28 5 A ∧
      (∀ b ∈ B, 2 * b ≠ (0 : ZMod 28)) ∧
      (∀ b ∈ B, 2 * b ≠ (5 : ZMod 28)) ∧
      ¬ ((pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = (5 : ZMod 28)).card ≤ B.card - 2) := by
  let A : Finset (ZMod 28) := {0, 1, 3, 7, 15}
  refine ⟨A, ⟨by decide, ?_⟩, by decide, by decide, by decide⟩
  intro M hSupp hCard hSum
  set f : ZMod 28 → ℕ := fun a => M.count a
  rcases multiset_sum_replicate_props A f with ⟨hR_sub, hR_card, hR_sum, hR_cnt⟩
  have hMrep : M = ∑ a ∈ A, Multiset.replicate (f a) a := by
    ext x
    by_cases hx : x ∈ A
    · exact (hR_cnt x hx).symm
    · have h0M : M.count x = 0 := Multiset.count_eq_zero.mpr (fun h => hx (hSupp x h))
      have h0R : (∑ a ∈ A, Multiset.replicate (f a) a).count x = 0 :=
        Multiset.count_eq_zero.mpr (fun h => hx (hR_sub x h))
      exact h0M.trans h0R.symm
  have hCardEq : f 0 + f 1 + f 3 + f 7 + f 15 = 5 := by
    have h1 := congrArg Multiset.card hMrep
    rw [hCard, hR_card] at h1
    have hA_exp : ∑ a ∈ A, f a = f 0 + f 1 + f 3 + f 7 + f 15 := by
      have hA_def : A = insert 0 (insert 1 (insert 3 (insert 7 {15}))) := rfl
      rw [hA_def,
        Finset.sum_insert (by decide : (0 : ZMod 28) ∉ ({1, 3, 7, 15} : Finset (ZMod 28))),
        Finset.sum_insert (by decide : (1 : ZMod 28) ∉ ({3, 7, 15} : Finset (ZMod 28))),
        Finset.sum_insert (by decide : (3 : ZMod 28) ∉ ({7, 15} : Finset (ZMod 28))),
        Finset.sum_insert (by decide : (7 : ZMod 28) ∉ ({15} : Finset (ZMod 28))),
        Finset.sum_singleton]
      ring
    omega
  have hSumZ : ((f 1 + 3 * f 3 + 7 * f 7 + 15 * f 15 : ℕ) : ZMod 28) = (26 : ZMod 28) := by
    have h1 := congrArg Multiset.sum hMrep
    have hAsum : ∑ x ∈ A, x = (26 : ZMod 28) := by decide
    rw [hSum, hAsum, hR_sum] at h1
    have hA_exp : ∑ a ∈ A, f a • a =
        f 0 • (0 : ZMod 28) + f 1 • (1 : ZMod 28) + f 3 • (3 : ZMod 28) +
        f 7 • (7 : ZMod 28) + f 15 • (15 : ZMod 28) := by
      have hA_def : A = insert 0 (insert 1 (insert 3 (insert 7 {15}))) := rfl
      rw [hA_def,
        Finset.sum_insert (by decide : (0 : ZMod 28) ∉ ({1, 3, 7, 15} : Finset (ZMod 28))),
        Finset.sum_insert (by decide : (1 : ZMod 28) ∉ ({3, 7, 15} : Finset (ZMod 28))),
        Finset.sum_insert (by decide : (3 : ZMod 28) ∉ ({7, 15} : Finset (ZMod 28))),
        Finset.sum_insert (by decide : (7 : ZMod 28) ∉ ({15} : Finset (ZMod 28))),
        Finset.sum_singleton]
      abel
    rw [hA_exp] at h1
    have h2 : (f 1 : ZMod 28) + 3 * (f 3 : ZMod 28) + 7 * (f 7 : ZMod 28) + 15 * (f 15 : ZMod 28) =
        (26 : ZMod 28) := by
      simpa [nsmul_eq_mul, mul_comm] using h1.symm
    rw [← h2]
    push_cast
    rfl
  have hMod : (f 1 + 3 * f 3 + 7 * f 7 + 15 * f 15) % 28 = 26 := by
    have hv := congrArg ZMod.val hSumZ
    rw [ZMod.val_natCast] at hv
    have hv26 : (26 : ZMod 28).val = 26 := by decide
    rw [hv26] at hv
    exact hv
  rcases unique_n28_counts (by omega) hMod with ⟨h1, h3, h7, h15⟩
  have h0' : f 0 = 1 := by omega
  ext x
  by_cases hx : x ∈ A
  · have hA_cnt : A.val.count x = 1 := Multiset.count_eq_one_of_mem A.nodup hx
    rw [hA_cnt]
    have hA_mem : x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 7 ∨ x = 15 := by
      simpa [A] using hx
    rcases hA_mem with rfl | rfl | rfl | rfl | rfl <;> assumption
  · have h0M : M.count x = 0 := Multiset.count_eq_zero.mpr (fun h => hx (hSupp x h))
    have h0A : A.val.count x = 0 := Multiset.count_eq_zero.mpr (fun h => hx h)
    exact h0M.trans h0A.symm

#print axioms cobalt_sharper_cyclic_lower_bound
#print axioms cobalt_n11_ge_1151
#print axioms cobalt_n12_ge_2275
#print axioms cobalt_n10_ge_584
#print axioms mutant_M53_n5_N28_hits_m_sub_1_outside_Dp
