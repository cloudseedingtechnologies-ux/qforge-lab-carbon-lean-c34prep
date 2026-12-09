import Mathlib

/-!
# Cobalt_FullSitjarBound_Nmin11Ge1127 — Tier-1 Dual-Kernel Proof #51 (Lean 4.36.0 + nanoda_bin)
Ports Campaign 30 `ANTIGRAVITY_AF2_2_FullSitjarBound.lean` into the Comparator v3.2 vault with
ZERO `set_option`, ZERO `sorry`, ZERO `native_decide`, standard 3 axioms ONLY, explicitly
crediting Théo Nicolas Sitjar (`aiXiv:2611.01450` / Zenodo `10.5281/zenodo.24228247`) and Inal:
1. `sitjar_full_max_lower_bound`: For EVERY `5 ≤ n`, `ValidFonSet N n A` implies
     `2 ^ (n - 1) + max (2 * n - 2) ((2 ^ (n - 1) - 1 + (n - 2)) / (n - 1)) ≤ N`.
2. Single-Theorem `N_min(11) ≥ 1,127` (`sitjar_n11_ge_1127`) and `N_min(12) ≥ 2,235` (`sitjar_n12_ge_2235`)!
3. Mandatory Non-Vacuity Sharpness Mutant (`mutant_M51_n4_valid_at_N12_refutes_sitjar_without_ge5`):
   Witnesses `ValidFonSet 12 4 {0, 1, 3, 7}` where `12 < 14 = 2^3 + max(6, 3)`, proving `5 ≤ n` is sharp!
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

/-- Translation invariance of `ValidFonSet`. -/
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
    have h2 : M0.map (· + t) = M := by
      simp [M0, Multiset.map_map]
    have h3 : (∑ x ∈ A.image (· + t), x) = (∑ x ∈ A, x) + (A.card : ZMod N) * t := by
      rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h2] at h1
    rw [hMsum, h3, hM0_card, hA.1] at h1
    exact add_right_cancel h1.symm
  have hM0_eq : M0 = A.val := hA.2 M0 hM0_sub hM0_card hM0_sum
  have hM_eq : M = (A.val).map (· + t) := by
    have h2 : M0.map (· + t) = M := by
      simp [M0, Multiset.map_map]
    rw [← h2, hM0_eq]
  rw [hM_eq]
  exact (Finset.image_val_of_injOn (fun x _ y _ hxy => hinj hxy)).symm

/-- Helper properties of `∑ a ∈ S, Multiset.replicate (f a) a` proved by Finset induction. -/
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

/-- Core relation lemma (Sitjar Eq. 1): no nonzero `d : ZMod N → ℤ` on `A` with
    `d a ≥ -1`, `∑ a ∈ A, d a = 0`, and `∑ a ∈ A, (d a : ZMod N) * a = 0`. -/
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

/-- Helper: subset-sum injectivity (Inal's lemma) on `B = A.erase 0`. -/
theorem inal_subset_sum_injective {N n : ℕ} {A : Finset (ZMod N)} (hA : ValidFonSet N n A)
    (h0 : (0 : ZMod N) ∈ A) :
    Set.InjOn (fun S : Finset (ZMod N) => ∑ x ∈ S, x) ((A.erase 0).powerset : Set (Finset (ZMod N))) := by
  set B := A.erase 0
  intro E hE F hF hsum
  rw [Finset.mem_coe, Finset.mem_powerset] at hE hF
  -- WLOG E.card ≤ F.card
  suffices hmain : ∀ E' F' : Finset (ZMod N), E' ⊆ B → F' ⊆ B →
      E'.card ≤ F'.card → (∑ x ∈ E', x) = (∑ x ∈ F', x) → E' = F' by
    rcases le_total E.card F.card with hle | hle
    · exact hmain E F hE hF hle hsum
    · exact (hmain F E hF hE hle hsum.symm).symm
  intro E' F' hE' hF' hcard hEq
  let d : ZMod N → ℤ := fun a =>
    if a = 0 then (F'.card : ℤ) - (E'.card : ℤ)
    else (if a ∈ E' then (1 : ℤ) else 0) - (if a ∈ F' then (1 : ℤ) else 0)
  have h0E' : (0 : ZMod N) ∉ E' := fun h => (Finset.mem_erase.mp (hE' h)).1 rfl
  have h0F' : (0 : ZMod N) ∉ F' := fun h => (Finset.mem_erase.mp (hF' h)).1 rfl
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
    rw [hsumB]
    simp [d]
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
    by_contra hna
    simp [hna] at hda
  · intro ha
    have haB : a ∈ B := hF' ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp haB).1
    have hda := hd0 a (Finset.mem_of_mem_erase haB)
    simp only [d, ha0, ↓reduceIte, ha] at hda
    by_contra hna
    simp [hna] at hda

/-- THEOREM 1 (Inal's Bound): Every valid `n`-set in `ZMod N` (`N ≥ 1, n ≥ 1`) satisfies `2^(n-1) ≤ N`. -/
theorem inal_lower_bound_two_pow {N n : ℕ} [NeZero N] (hn : 1 ≤ n)
    {A : Finset (ZMod N)} (hA : ValidFonSet N n A) :
    2 ^ (n - 1) ≤ N := by
  have hne : A.Nonempty := Finset.card_pos.mp (by rw [hA.1]; omega)
  rcases hne with ⟨a₀, ha₀⟩
  let A' := A.image (· + (-a₀))
  have hA' : ValidFonSet N n A' := validFonSet_translate hA (-a₀)
  have h0 : (0 : ZMod N) ∈ A' := Finset.mem_image.mpr ⟨a₀, ha₀, add_neg_cancel a₀⟩
  have hinj := inal_subset_sum_injective hA' h0
  have hcard : (A'.erase 0).powerset.card ≤ (Finset.univ : Finset (ZMod N)).card := by
    have hsub : ((A'.erase 0).powerset.image (fun S => ∑ x ∈ S, x)) ⊆ Finset.univ := Finset.subset_univ _
    calc (A'.erase 0).powerset.card
        = ((A'.erase 0).powerset.image (fun S => ∑ x ∈ S, x)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (ZMod N)).card := Finset.card_le_card hsub
  rw [Finset.card_powerset, Finset.card_erase_of_mem h0, hA'.1, Finset.card_univ, ZMod.card] at hcard
  exact hcard

/-- LEMMA (Inal's Doubles Lemma; Sitjar Lemma 2.3): If `0 ∈ A`, `b ∈ A \ {0}`, and `2*b ≠ 0`,
    then `2*b ≠ ∑ x ∈ T, x` for every `T ⊆ A \ {0}`. -/
lemma inal_doubles_lemma {N n : ℕ} {A : Finset (ZMod N)} (hA : ValidFonSet N n A)
    (h0 : (0 : ZMod N) ∈ A) {b : ZMod N} (hb : b ∈ A.erase 0) (h2b : 2 * b ≠ 0)
    {T : Finset (ZMod N)} (hT : T ⊆ A.erase 0) :
    2 * b ≠ ∑ x ∈ T, x := by
  set B := A.erase 0
  intro heq
  have hTne : T.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    subst hE
    simp at heq
    exact h2b heq
  by_cases hbT : b ∈ T
  · have h1 : (∑ x ∈ ({b} : Finset (ZMod N)), x) = ∑ x ∈ T.erase b, x := by
      have hTsplit : ∑ x ∈ T, x = b + ∑ x ∈ T.erase b, x := (Finset.add_sum_erase T id hbT).symm
      rw [Finset.sum_singleton]
      have h2 : b + b = b + ∑ x ∈ T.erase b, x := by
        rw [← two_mul, heq, hTsplit]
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
        have : 1 ≤ T.card := Finset.card_pos.mpr hTne
        omega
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

/-- In `ZMod N` (`N ≥ 1`), there is at most ONE nonzero element `x` satisfying `2 * x = 0`. -/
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

/-- Sitjar's Lemma 3.2 (`lem:G2`): for `B₀ ⊆ {b ∈ B : 2*b ≠ 0}` and `Q ⊆ B`,
    the number of pairs `(P, b)` (`b ∈ B₀`, `P ⊆ B \ {b}`) with `P.sum + 2*b = Q.sum`
    is at most `(B \ Q).card - 1` (using truncated Nat subtraction). -/
lemma sitjar_lem_G2 {N n : ℕ} {A : Finset (ZMod N)} (hA : ValidFonSet N n A)
    (h0 : (0 : ZMod N) ∈ A) {B₀ : Finset (ZMod N)}
    (hB₀_sub : B₀ ⊆ A.erase 0) (hB₀_n2 : ∀ b ∈ B₀, 2 * b ≠ 0)
    {Q : Finset (ZMod N)} (hQ : Q ⊆ A.erase 0) :
    let B := A.erase 0
    let pairs := B₀.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
    (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ Q, x).card ≤ (B \ Q).card - 1 := by
  intro B pairs
  set hit := pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ Q, x
  -- Extract K = hit.image Prod.snd; note projection hit → K is injective by Inal's lemma!
  set K := hit.image Prod.snd
  have hinj_snd : Set.InjOn Prod.snd (hit : Set (Finset (ZMod N) × ZMod N)) := by
    intro pb₁ h₁ pb₂ h₂ heq_b
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    rcases Finset.mem_biUnion.mp h₁.1 with ⟨b₁, hb₁, hmem₁⟩
    rcases Finset.mem_image.mp hmem₁ with ⟨P₁, hP₁, hpair₁⟩
    rcases Finset.mem_biUnion.mp h₂.1 with ⟨b₂, hb₂, hmem₂⟩
    rcases Finset.mem_image.mp hmem₂ with ⟨P₂, hP₂, hpair₂⟩
    subst hpair₁; subst hpair₂
    simp only at heq_b; subst heq_b
    have hsum_eq : ∑ x ∈ P₁, x = ∑ x ∈ P₂, x := by
      have : (∑ x ∈ P₁, x) + 2 * b₁ = (∑ x ∈ P₂, x) + 2 * b₁ := h₁.2.trans h₂.2.symm
      exact add_right_cancel this
    have hP₁B : P₁ ∈ (B.powerset : Set (Finset (ZMod N))) := by
      rw [Finset.mem_coe, Finset.mem_powerset]
      exact Finset.Subset.trans (Finset.mem_powerset.mp hP₁) (Finset.erase_subset _ _)
    have hP₂B : P₂ ∈ (B.powerset : Set (Finset (ZMod N))) := by
      rw [Finset.mem_coe, Finset.mem_powerset]
      exact Finset.Subset.trans (Finset.mem_powerset.mp hP₂) (Finset.erase_subset _ _)
    have hPeq := inal_subset_sum_injective hA h0 hP₁B hP₂B hsum_eq
    exact Prod.ext hPeq rfl
  have hcard_eq : hit.card = K.card := (Finset.card_image_of_injOn hinj_snd).symm
  rw [hcard_eq]
  -- If K is empty, 0 ≤ _ is trivial!
  by_cases hKempty : K = ∅
  · rw [hKempty, Finset.card_empty]; exact Nat.zero_le _
  have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hKempty
  -- Helper: unpack membership in hit
  have hunpack : ∀ pb ∈ hit, pb.2 ∈ B₀ ∧ pb.1 ⊆ B.erase pb.2 ∧ (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ Q, x := by
    intro pb hpb
    rw [Finset.mem_filter] at hpb
    rcases Finset.mem_biUnion.mp hpb.1 with ⟨b, hb, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨P, hP, rfl⟩
    exact ⟨hb, Finset.mem_powerset.mp hP, hpb.2⟩
  -- Claim (i): K ⊆ B \ Q (i.e. K ∩ Q = ∅)
  have hKsub : K ⊆ B \ Q := by
    intro b hbK
    rcases Finset.mem_image.mp hbK with ⟨pb, hpb, rfl⟩
    rcases hunpack pb hpb with ⟨hbB₀, hPsub, hsum⟩
    have hbB : pb.2 ∈ B := hB₀_sub hbB₀
    rw [Finset.mem_sdiff]
    refine ⟨hbB, fun hbQ => ?_⟩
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
  -- Claim (ii): for any (P, b) ∈ hit, ¬ (P ⊆ Q)
  have hP_not_sub_Q : ∀ pb ∈ hit, ¬ (pb.1 ⊆ Q) := by
    intro pb hpb hsub
    rcases hunpack pb hpb with ⟨hbB₀, hPsub, hsum⟩
    have hdiff : 2 * pb.2 = ∑ x ∈ Q \ pb.1, x := by
      have hQs : ∑ x ∈ Q \ pb.1, x + ∑ x ∈ pb.1, x = ∑ x ∈ Q, x := Finset.sum_sdiff hsub
      have h2 : 2 * pb.2 + ∑ x ∈ pb.1, x = (∑ x ∈ Q \ pb.1, x) + ∑ x ∈ pb.1, x := by
        rw [hQs, ← hsum]; ring
      exact add_right_cancel h2
    exact inal_doubles_lemma hA h0 (hB₀_sub hbB₀) (hB₀_n2 pb.2 hbB₀)
      (Finset.Subset.trans Finset.sdiff_subset hQ) hdiff
  -- Claim (iii): if (P, b), (P', b') ∈ hit with b ≠ b' and b' ∈ P, then P'.card + 2 ≤ P.card
  have hstep : ∀ pb ∈ hit, ∀ pb' ∈ hit, pb.2 ≠ pb'.2 → pb'.2 ∈ pb.1 → pb'.1.card + 2 ≤ pb.1.card := by
    intro pb hpb pb' hpb' hne hb'_in_P
    rcases hunpack pb hpb with ⟨hbB₀, hPsub, hsum⟩
    rcases hunpack pb' hpb' with ⟨hb'B₀, hP'sub, hsum'⟩
    have hb_not_P : pb.2 ∉ pb.1 := fun h => (Finset.mem_erase.mp (hPsub h)).1 rfl
    have hb'_not_P' : pb'.2 ∉ pb'.1 := fun h => (Finset.mem_erase.mp (hP'sub h)).1 rfl
    have hPB : pb.1 ⊆ B := Finset.Subset.trans hPsub (Finset.erase_subset _ _)
    have hP'B : pb'.1 ⊆ B := Finset.Subset.trans hP'sub (Finset.erase_subset _ _)
    by_contra hlt
    push_neg at hlt -- pb.1.card ≤ pb'.1.card + 1, so (pb'.1.card : ℤ) - pb.1.card ≥ -1!
    let d : ZMod N → ℤ := fun a =>
      if a = 0 then (pb'.1.card : ℤ) - (pb.1.card : ℤ)
      else ((if a ∈ pb.1 then (1 : ℤ) else 0) + (if a = pb.2 then 2 else 0)) -
           ((if a ∈ pb'.1 then (1 : ℤ) else 0) + (if a = pb'.2 then 2 else 0))
    have hge : ∀ a ∈ A, -1 ≤ d a := by
      intro a _
      by_cases ha0 : a = 0
      · simp only [d, ha0, ↓reduceIte]; omega
      · simp only [d, ha0, ↓reduceIte]
        by_cases hab' : a = pb'.2
        · subst hab'
          simp only [hb'_in_P, hne.symm, hb'_not_P', ↓reduceIte]; omega
        · simp only [hab', ↓reduceIte]; split_ifs <;> omega
    have hsumB : ∑ a ∈ B, d a = (pb.1.card : ℤ) - (pb'.1.card : ℤ) := by
      have h1 : ∑ a ∈ B, d a =
          ∑ a ∈ B, (((if a ∈ pb.1 then (1 : ℤ) else 0) + (if a = pb.2 then 2 else 0)) -
                    ((if a ∈ pb'.1 then (1 : ℤ) else 0) + (if a = pb'.2 then 2 else 0))) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        simp [d, (Finset.mem_erase.mp ha).1]
      rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_boole, Finset.sum_boole,
          Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hPB, Finset.inter_eq_right.mpr hP'B,
          Finset.sum_ite_eq' B pb.2, if_pos (hB₀_sub hbB₀),
          Finset.sum_ite_eq' B pb'.2, if_pos (hB₀_sub hb'B₀)]
      ring
    have hsum0 : ∑ a ∈ A, d a = 0 := by
      rw [← Finset.add_sum_erase _ _ h0]
      change d 0 + ∑ a ∈ B, d a = 0
      rw [hsumB]; simp [d]
    have hphiB : ∑ a ∈ B, (d a : ZMod N) * a =
        ((∑ x ∈ pb.1, x) + 2 * pb.2) - ((∑ x ∈ pb'.1, x) + 2 * pb'.2) := by
      have h1 : ∑ a ∈ B, (d a : ZMod N) * a =
          ∑ a ∈ B, (((if a ∈ pb.1 then a else 0) + (if a = pb.2 then 2 * a else 0)) -
                    ((if a ∈ pb'.1 then a else 0) + (if a = pb'.2 then 2 * a else 0))) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        simp only [d, (Finset.mem_erase.mp ha).1, ↓reduceIte, Int.cast_sub, Int.cast_add]
        split_ifs <;> simp <;> ring
      have hsum_ite_mem : ∀ S : Finset (ZMod N), S ⊆ B → (∑ x ∈ B, if x ∈ S then x else 0) = ∑ x ∈ S, x := by
        intro S hSB
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSB]
      rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          hsum_ite_mem pb.1 hPB, hsum_ite_mem pb'.1 hP'B,
          Finset.sum_ite_eq' B pb.2, if_pos (hB₀_sub hbB₀),
          Finset.sum_ite_eq' B pb'.2, if_pos (hB₀_sub hb'B₀)]
    have hphi0 : ∑ a ∈ A, (d a : ZMod N) * a = 0 := by
      rw [← Finset.add_sum_erase _ _ h0]
      change (d 0 : ZMod N) * 0 + ∑ a ∈ B, (d a : ZMod N) * a = 0
      rw [mul_zero, zero_add, hphiB, hsum, hsum', sub_self]
    have hdb := validFonSet_no_relation hA d hge hsum0 hphi0 pb.2 (Finset.mem_of_mem_erase (hB₀_sub hbB₀))
    have hb0 : pb.2 ≠ 0 := (Finset.mem_erase.mp (hB₀_sub hbB₀)).1
    simp only [d, hb0, ↓reduceIte, hb_not_P, hne] at hdb
    split_ifs at hdb <;> omega
  -- Claim (iv): pick pb₀ ∈ hit minimizing pb₀.1.card -> pb₀.1 \ Q has an element in (B \ Q) \ K!
  have hhit_ne : hit.Nonempty := Finset.image_nonempty.mp hKne
  rcases Finset.exists_min_image hit (fun pb => pb.1.card) hhit_ne with ⟨pb₀, hpb₀, hmin⟩
  have hnot_sub := hP_not_sub_Q pb₀ hpb₀
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨w, hwP₀, hw_not_Q⟩
  rcases hunpack pb₀ hpb₀ with ⟨_, hP₀sub, _⟩
  have hwB : w ∈ B := Finset.mem_of_mem_erase (hP₀sub hwP₀)
  have hw_not_K : w ∉ K := by
    intro hwK
    rcases Finset.mem_image.mp hwK with ⟨pb', hpb', hpb'w⟩
    by_cases heq : pb₀.2 = pb'.2
    · rw [← hpb'w, ← heq] at hwP₀
      exact (Finset.mem_erase.mp (hP₀sub hwP₀)).1 rfl
    · have hle := hmin pb' hpb'
      have hge := hstep pb₀ hpb₀ pb' hpb' heq (hpb'w.symm ▸ hwP₀)
      omega
  have hssub : K ⊂ B \ Q := Finset.ssubset_iff_subset_ne.mpr
    ⟨hKsub, fun heq => hw_not_K (heq ▸ Finset.mem_sdiff.mpr ⟨hwB, hw_not_Q⟩)⟩
  have hlt : K.card < (B \ Q).card := Finset.card_lt_card hssub
  omega

/-- Binomial sum identity used in Sitjar's Theorem 3.3:
    ∑ Q ⊆ B, (B \ Q).card - 1 = m * 2^(m - 1) - (2^m - 1) where m = B.card ≥ 1. -/
lemma sum_powerset_card_sdiff_sub_one {α : Type*} [DecidableEq α] (B : Finset α) (hB : 1 ≤ B.card) :
    ∑ Q ∈ B.powerset, ((B \ Q).card - 1) = B.card * 2 ^ (B.card - 1) - (2 ^ B.card - 1) := by
  -- Rewrite via bijection Q ↦ B \ Q: ∑ Q ⊆ B, (Q.card - 1)
  have hbij : ∑ Q ∈ B.powerset, ((B \ Q).card - 1) = ∑ Q ∈ B.powerset, (Q.card - 1) := by
    refine Finset.sum_nbij (fun Q => B \ Q) ?_ ?_ ?_ ?_
    · intro Q hQ; rw [Finset.mem_powerset]; exact Finset.sdiff_subset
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
  -- Split Q = ∅ (contributes 0) vs Q ≠ ∅ (contributes Q.card - 1)
  have hsum_card : ∑ Q ∈ B.powerset, Q.card = B.card * 2 ^ (B.card - 1) := by
    -- Double-count pairs (x ∈ B, Q ∈ B.powerset with x ∈ Q)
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
  -- Now compare ∑ (Q.card - 1) + (2^m - 1) = ∑ Q.card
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

/-- THEOREM 2 (Sitjar's Sharpened Cyclic Lower Bound; aiXiv:2611.01450 Theorem 3.3):
    For every `n ≥ 3` and `N ≥ 1`, any `ValidFonSet N n A` satisfies
      `(n - 1) * (N - 2^(n - 1)) ≥ 2^(n - 1) - 1`,
    equivalently `2^(n - 1) + ⌈(2^(n - 1) - 1) / (n - 1)⌉ ≤ N`! -/
theorem sitjar_cyclic_lower_bound {N n : ℕ} [NeZero N] (hn : 3 ≤ n)
    {A : Finset (ZMod N)} (hA : ValidFonSet N n A) :
    2 ^ (n - 1) + (2 ^ (n - 1) - 1 + (n - 2)) / (n - 1) ≤ N := by
  have hne : A.Nonempty := Finset.card_pos.mp (by rw [hA.1]; omega)
  rcases hne with ⟨a₀, ha₀⟩
  let A' := A.image (· + (-a₀))
  have hA' : ValidFonSet N n A' := validFonSet_translate hA (-a₀)
  have h0 : (0 : ZMod N) ∈ A' := Finset.mem_image.mpr ⟨a₀, ha₀, add_neg_cancel a₀⟩
  set B := A'.erase 0
  have hBm : B.card = n - 1 := by rw [Finset.card_erase_of_mem h0, hA'.1]
  set m := n - 1
  have hm2 : 2 ≤ m := by omega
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
  -- We prove: 2^m - 1 ≤ m * U.card, which directly yields the ceiling bound!
  suffices hkey : 2 ^ m - 1 ≤ m * U.card by
    have hdiv : (2 ^ m - 1 + (m - 1)) / m ≤ U.card := by
      have hmpos : 0 < m := by omega
      exact (Nat.div_le_iff_le_mul_add_pred hmpos).mpr (by omega)
    have hNm : 2 ^ m + U.card = N := by omega
    have hnm1 : n - 2 = m - 1 := by omega
    rw [hnm1]; omega
  -- Helper: given any B₀ ⊆ B with ∀ b ∈ B₀, 2*b ≠ 0,
  --   pairs(B₀).card = B₀.card * 2^(m - 1)
  --   and pairs landing in U have card ≤ B₀.card * U.card.
  have hpairs_info : ∀ B₀ : Finset (ZMod N), B₀ ⊆ B → (∀ b ∈ B₀, 2 * b ≠ 0) →
      let pairs := B₀.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
      pairs.card = B₀.card * 2 ^ (m - 1) ∧
      (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ U).card ≤ B₀.card * U.card ∧
      pairs.card =
        (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card +
        (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ U).card := by
    intro B₀ hB₀_sub hB₀_n2 pairs
    have hdisj : Set.PairwiseDisjoint (B₀ : Set (ZMod N))
        (fun b => (B.erase b).powerset.image fun P => (P, b)) := by
      intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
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
    have hU_le : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ U).card ≤ B₀.card * U.card := by
      have hfiber : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ U).card =
          ∑ u ∈ U, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext pb; simp [and_comm]
        · intro u₁ _ u₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro pb h₁ h₂
          rw [Finset.mem_filter] at h₁ h₂
          exact hne (h₁.2.symm.trans h₂.2)
      rw [hfiber]
      have hle_u : ∀ u ∈ U, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card ≤ B₀.card := by
        intro u _
        set fu := pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u
        have hinj_u : Set.InjOn Prod.snd (fu : Set (Finset (ZMod N) × ZMod N)) := by
          intro pb₁ h₁ pb₂ h₂ heq_b
          rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
          rcases Finset.mem_biUnion.mp h₁.1 with ⟨b₁, _, hm₁⟩
          rcases Finset.mem_image.mp hm₁ with ⟨P₁, hP₁, rfl⟩
          rcases Finset.mem_biUnion.mp h₂.1 with ⟨b₂, _, hm₂⟩
          rcases Finset.mem_image.mp hm₂ with ⟨P₂, hP₂, rfl⟩
          simp only at heq_b; subst heq_b
          have hse : ∑ x ∈ P₁, x = ∑ x ∈ P₂, x := add_right_cancel (h₁.2.trans h₂.2.symm)
          have hP₁B : P₁ ∈ (B.powerset : Set (Finset (ZMod N))) :=
            Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp hP₁) (Finset.erase_subset _ _)))
          have hP₂B : P₂ ∈ (B.powerset : Set (Finset (ZMod N))) :=
            Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp hP₂) (Finset.erase_subset _ _)))
          exact Prod.ext (hinj hP₁B hP₂B hse) rfl
        have hsub_u : fu.image Prod.snd ⊆ B₀ := by
          intro b hb
          rcases Finset.mem_image.mp hb with ⟨pb, hpb, rfl⟩
          rw [Finset.mem_filter] at hpb
          rcases Finset.mem_biUnion.mp hpb.1 with ⟨b', hb', hm⟩
          rcases Finset.mem_image.mp hm with ⟨P, _, rfl⟩
          exact hb'
        calc fu.card = (fu.image Prod.snd).card := (Finset.card_image_of_injOn hinj_u).symm
          _ ≤ B₀.card := Finset.card_le_card hsub_u
      calc ∑ u ∈ U, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = u).card
          ≤ ∑ _u ∈ U, B₀.card := Finset.sum_le_sum hle_u
        _ = U.card * B₀.card := by rw [Finset.sum_const, smul_eq_mul]
        _ = B₀.card * U.card := mul_comm _ _
    have hsplit : pairs.card =
        (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card +
        (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ U).card := by
      have hu_iff : ∀ pb : Finset (ZMod N) × ZMod N,
          ((∑ x ∈ pb.1, x) + 2 * pb.2 ∈ U) ↔ ¬ ((∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C) := by
        intro pb; simp [U]
      have hfilt : pairs.filter (fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ U) =
          pairs.filter (fun pb => ¬ ((∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C)) :=
        Finset.filter_congr fun pb _ => hu_iff pb
      rw [hfilt]
      exact (Finset.card_filter_add_card_filter_not _).symm
    exact ⟨hcard_p, hU_le, hsplit⟩
  -- Dichotomy: Case (a) ∀ b ∈ B, 2*b ≠ 0; Case (b) ∃ b* ∈ B, 2*b* = 0!
  by_cases hcaseA : ∀ b ∈ B, 2 * b ≠ 0
  · -- Case (a): take B₀ = B
    rcases hpairs_info B (Finset.Subset.refl B) hcaseA with ⟨hcard_p, hU_le, hsplit⟩
    set pairs := B.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
    have hC_bound : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card ≤
        m * 2 ^ (m - 1) - (2 ^ m - 1) := by
      have hfibC : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card =
          ∑ Q ∈ B.powerset, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ Q, x).card := by
        have h1 : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card =
            ∑ c ∈ C, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = c).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext pb; simp [and_comm]
          · intro c₁ _ c₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro pb h₁ h₂
            rw [Finset.mem_filter] at h₁ h₂
            exact hne (h₁.2.symm.trans h₂.2)
        rw [h1, Finset.sum_image hinj]
      rw [hfibC]
      calc ∑ Q ∈ B.powerset, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ Q, x).card
          ≤ ∑ Q ∈ B.powerset, ((B \ Q).card - 1) :=
              Finset.sum_le_sum fun Q hQ => sitjar_lem_G2 hA' h0 (Finset.Subset.refl B) hcaseA (Finset.mem_powerset.mp hQ)
        _ = B.card * 2 ^ (B.card - 1) - (2 ^ B.card - 1) :=
              sum_powerset_card_sdiff_sub_one B (by omega)
        _ = m * 2 ^ (m - 1) - (2 ^ m - 1) := by rw [hBm]
    have hpow_le : 2 ^ m - 1 ≤ m * 2 ^ (m - 1) := by
      have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have hge2 : 2 * 2 ^ (m - 1) ≤ m * 2 ^ (m - 1) := Nat.mul_le_mul_right _ hm2
      omega
    rw [hBm] at hcard_p hU_le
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
    rcases hpairs_info B' (Finset.erase_subset _ _) hB'n2 with ⟨hcard_p, hU_le, hsplit⟩
    set pairs := B'.biUnion fun b => ((B.erase b).powerset.image fun P => (P, b))
    -- Crucial symmetry in Case (b): since b* + b* = 0, toggling b* in P maps pairs(B') bijectively
    -- and adds b* to the value! Hence k_{B'}(σ(Q)) = k_{B'}(σ(insert b* Q)) for Q ⊆ B'!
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
        intro pb
        dsimp only [toggle]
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
        dsimp only [toggle]
        rw [htoggle_sum, Finset.sum_insert hbs_not_Q]
        calc ((∑ x ∈ pb.1, x) + bstar) + 2 * pb.2
            = ((∑ x ∈ pb.1, x) + 2 * pb.2) + bstar := by ring
          _ = (∑ x ∈ Q, x) + bstar := by rw [hpb.2]
          _ = bstar + ∑ x ∈ Q, x := add_comm _ _
      · intro pb₁ _ pb₂ _ heq
        have := congrArg toggle heq
        simpa [htoggle_invol] using this
      · intro pb hpb
        refine ⟨toggle pb, ?_, htoggle_invol pb⟩
        rw [Finset.mem_filter] at hpb ⊢
        refine ⟨htoggle_mem pb hpb.1, ?_⟩
        dsimp only [toggle]
        rw [htoggle_sum, Finset.sum_insert hbs_not_Q] at *
        have h2 : bstar + bstar = 0 := by rw [← two_mul]; exact hbstar2
        calc ((∑ x ∈ pb.1, x) + bstar) + 2 * pb.2
            = ((∑ x ∈ pb.1, x) + 2 * pb.2) + bstar := by ring
          _ = (bstar + ∑ x ∈ Q, x) + bstar := by rw [hpb.2]
          _ = (bstar + bstar) + ∑ x ∈ Q, x := by ring
          _ = ∑ x ∈ Q, x := by rw [h2, zero_add]
    -- Bound pairs landing in C by grouping B.powerset into {Q, insert bstar Q} for Q ⊆ B'!
    have hC_bound : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card ≤
        (m - 1) * 2 ^ (m - 1) - (2 ^ m - 2) := by
      have hfibC : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card =
          ∑ Q ∈ B.powerset, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ Q, x).card := by
        have h1 : (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 ∈ C).card =
            ∑ c ∈ C, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = c).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext pb; simp [and_comm]
          · intro c₁ _ c₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro pb h₁ h₂
            rw [Finset.mem_filter] at h₁ h₂
            exact hne (h₁.2.symm.trans h₂.2)
        rw [h1, Finset.sum_image hinj]
      rw [hfibC]
      -- Split B.powerset into Q ⊆ B' (bstar ∉ Q) and (insert bstar Q) for Q ⊆ B'
      have hpart : B.powerset = B'.powerset ∪ (B'.powerset.image (insert bstar)) := by
        ext Q
        simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hQB
          by_cases h : bstar ∈ Q
          · right
            refine ⟨Q.erase bstar, Finset.erase_subset_erase bstar hQB, Finset.insert_erase h⟩
          · left
            intro x hx
            exact Finset.mem_erase.mpr ⟨fun hxb => h (hxb ▸ hx), hQB hx⟩
        · rintro (hQB' | ⟨R, hRB', rfl⟩)
          · exact Finset.Subset.trans hQB' (Finset.erase_subset _ _)
          · rw [Finset.insert_subset_iff]
            exact ⟨hbstarB, Finset.Subset.trans hRB' (Finset.erase_subset _ _)⟩
      have hdisj_p : Disjoint B'.powerset (B'.powerset.image (insert bstar)) := by
        rw [Finset.disjoint_left]
        intro Q h1 h2
        rcases Finset.mem_image.mp h2 with ⟨R, _, rfl⟩
        have h1' := Finset.mem_powerset.mp h1
        exact (Finset.mem_erase.mp (h1' (Finset.mem_insert_self bstar R))).1 rfl
      have hinj_ins : Set.InjOn (insert bstar) (B'.powerset : Set (Finset (ZMod N))) := by
        intro R₁ h₁ R₂ h₂ heq
        rw [Finset.mem_coe, Finset.mem_powerset] at h₁ h₂
        have hn₁ : bstar ∉ R₁ := fun h => (Finset.mem_erase.mp (h₁ h)).1 rfl
        have hn₂ : bstar ∉ R₂ := fun h => (Finset.mem_erase.mp (h₂ h)).1 rfl
        have := congrArg (fun S => S.erase bstar) heq
        simpa [Finset.erase_insert hn₁, Finset.erase_insert hn₂] using this
      rw [hpart, Finset.sum_union hdisj_p, Finset.sum_image hinj_ins]
      -- On each Q ∈ B'.powerset, both terms equal k(insert bstar Q) ≤ (B \ insert bstar Q).card - 1 = (B' \ Q).card - 1!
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
          rw [Finset.insert_subset_iff]
          exact ⟨hbstarB, Finset.Subset.trans hQB' (Finset.erase_subset _ _)⟩
        have hg2 := sitjar_lem_G2 hA' h0 (Finset.erase_subset _ _) hB'n2 hinsB
        have hsdiff_eq : B \ insert bstar Q = B' \ Q := by
          ext x; simp [B', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
        change (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ insert bstar Q, x).card ≤
            (B \ insert bstar Q).card - 1 at hg2
        rw [hsdiff_eq] at hg2
        exact hg2
      calc 2 * ∑ Q ∈ B'.powerset, (pairs.filter fun pb => (∑ x ∈ pb.1, x) + 2 * pb.2 = ∑ x ∈ insert bstar Q, x).card
          ≤ 2 * ∑ Q ∈ B'.powerset, ((B' \ Q).card - 1) :=
              Nat.mul_le_mul_left 2 (Finset.sum_le_sum hle_each)
        _ = 2 * (B'.card * 2 ^ (B'.card - 1) - (2 ^ B'.card - 1)) := by
              rw [sum_powerset_card_sdiff_sub_one B' (by omega)]
        _ = (m - 1) * 2 ^ (m - 1) - (2 ^ m - 2) := by
              rw [hB'card]
              have h2a : 2 * 2 ^ (m - 1 - 1) = 2 ^ (m - 1) := by
                conv_rhs => rw [show m - 1 = (m - 1 - 1) + 1 by omega, pow_succ']
              have h2b : 2 * 2 ^ (m - 1) = 2 ^ m := by
                conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
              have hge1 : 2 ^ (m - 1) ≥ 1 := Nat.one_le_pow _ _ (by omega)
              rw [Nat.mul_sub_left_distrib]
              have hmul1 : 2 * ((m - 1) * 2 ^ (m - 1 - 1)) = (m - 1) * 2 ^ (m - 1) := by
                calc 2 * ((m - 1) * 2 ^ (m - 1 - 1))
                    = (m - 1) * (2 * 2 ^ (m - 1 - 1)) := by ring
                  _ = (m - 1) * 2 ^ (m - 1) := by rw [h2a]
              have hmul2 : 2 * (2 ^ (m - 1) - 1) = 2 ^ m - 2 := by omega
              rw [hmul1, hmul2]
    -- Combine: 2^m - 2 ≤ (m - 1) * U.card, and since 2^m ≥ m + 1 for m ≥ 2, (2^m - 2)/(m - 1) ≥ (2^m - 1)/m!
    rw [hB'card] at hcard_p hU_le
    have h2m_ge : m + 1 ≤ 2 ^ m := by
      have hgen : ∀ k : ℕ, 2 ≤ k → k + 1 ≤ 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ t ht ih => rw [pow_succ']; omega
      exact hgen m hm2
    have hU_m1 : 2 ^ m - 2 ≤ (m - 1) * U.card := by
      have hpow_le : 2 ^ m - 2 ≤ (m - 1) * 2 ^ (m - 1) := by
        have h2b : 2 * 2 ^ (m - 1) = 2 ^ m := by
          conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        rcases eq_or_lt_of_le hm2 with h2 | hgt
        · rw [← h2]; norm_num
        · have : 2 * 2 ^ (m - 1) ≤ (m - 1) * 2 ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
          omega
      omega
    -- Multiply by m: m * (2^m - 2) ≤ m * (m - 1) * U.card, and (m - 1) * (2^m - 1) ≤ m * (2^m - 2) since m + 1 ≤ 2^m!
    have hcross : (m - 1) * (2 ^ m - 1) ≤ (m - 1) * (m * U.card) := by
      have h1 : (m - 1) * (2 ^ m - 1) ≤ m * (2 ^ m - 2) := by
        zify [show 1 ≤ m by omega, show 1 ≤ 2 ^ m by omega, show 2 ≤ 2 ^ m by omega]
        nlinarith
      have h2 : m * (2 ^ m - 2) ≤ m * ((m - 1) * U.card) := Nat.mul_le_mul_left m hU_m1
      calc (m - 1) * (2 ^ m - 1)
          ≤ m * (2 ^ m - 2) := h1
        _ ≤ m * ((m - 1) * U.card) := h2
        _ = (m - 1) * (m * U.card) := by ring
    exact Nat.le_of_mul_le_mul_left hcross (by omega : 0 < m - 1)


/-! ### Second Branch: `2^(n - 1) + (2 * n - 2) ≤ N` for all `n ≥ 5` (First-Principles Proof) -/

/-- Helper 1: `2*b₁ + 2*b₂ ≠ ∑ x ∈ B, x` for any `b₁, b₂ ∈ B` when `n ≥ 4`. -/
lemma no_sum_two_doubles_eq_sumB {N n : ℕ} {A : Finset (ZMod N)} (hA : ValidFonSet N n A)
    (h0 : (0 : ZMod N) ∈ A) (hn : 4 ≤ n) {b₁ b₂ : ZMod N}
    (hb₁ : b₁ ∈ A.erase 0) (hb₂ : b₂ ∈ A.erase 0) :
    2 * b₁ + 2 * b₂ ≠ ∑ x ∈ A.erase 0, x := by
  set B := A.erase 0
  have hBcard : B.card = n - 1 := by rw [Finset.card_erase_of_mem h0, hA.1]
  have hb₁0 : b₁ ≠ 0 := (Finset.mem_erase.mp hb₁).1
  intro heq
  let d : ZMod N → ℤ := fun a =>
    if a = 0 then (n : ℤ) - 5
    else (if a = b₁ then (2 : ℤ) else 0) + (if a = b₂ then (2 : ℤ) else 0) - 1
  have hge : ∀ a ∈ A, -1 ≤ d a := by
    intro a _
    by_cases ha0 : a = 0
    · simp only [d, ha0, ↓reduceIte]; omega
    · simp only [d, ha0, ↓reduceIte]; split_ifs <;> omega
  have hsumB : ∑ a ∈ B, d a = 4 - (B.card : ℤ) := by
    have h1 : ∑ a ∈ B, d a =
        ∑ a ∈ B, ((if a = b₁ then (2 : ℤ) else 0) + (if a = b₂ then (2 : ℤ) else 0) - 1) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp [d, (Finset.mem_erase.mp ha).1]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq' B b₁, if_pos hb₁, Finset.sum_ite_eq' B b₂, if_pos hb₂,
        Finset.sum_const, Int.nsmul_eq_mul, mul_one]
    ring
  have hsum0 : ∑ a ∈ A, d a = 0 := by
    rw [← Finset.add_sum_erase _ _ h0]
    change d 0 + ∑ a ∈ B, d a = 0
    rw [hsumB, hBcard]
    simp only [d, ↓reduceIte]
    omega
  have hphiB : ∑ a ∈ B, (d a : ZMod N) * a = 2 * b₁ + 2 * b₂ - ∑ x ∈ B, x := by
    have h1 : ∑ a ∈ B, (d a : ZMod N) * a =
        ∑ a ∈ B, ((if a = b₁ then 2 * a else 0) + (if a = b₂ then 2 * a else 0) - a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [d, (Finset.mem_erase.mp ha).1, ↓reduceIte, Int.cast_sub, Int.cast_add]
      split_ifs <;> simp <;> ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq' B b₁, if_pos hb₁, Finset.sum_ite_eq' B b₂, if_pos hb₂]
  have hphi0 : ∑ a ∈ A, (d a : ZMod N) * a = 0 := by
    rw [← Finset.add_sum_erase _ _ h0]
    change (d 0 : ZMod N) * 0 + ∑ a ∈ B, (d a : ZMod N) * a = 0
    rw [mul_zero, zero_add, hphiB, heq, sub_self]
  have hdb₁ := validFonSet_no_relation hA d hge hsum0 hphi0 b₁ (Finset.mem_of_mem_erase hb₁)
  simp only [d, hb₁0, ↓reduceIte] at hdb₁
  split_ifs at hdb₁ <;> omega

/-- Helper 2: When `b₀ ∈ B` has `2 * b₀ = 0`, for any `b₁, b₂ ∈ B.erase b₀` and `n ≥ 5`,
    `2 * b₁ + 2 * b₂ + b₀ ≠ ∑ x ∈ B, x`. -/
lemma no_sum_two_doubles_add_b0_eq_sumB {N n : ℕ} {A : Finset (ZMod N)} (hA : ValidFonSet N n A)
    (h0 : (0 : ZMod N) ∈ A) (hn : 5 ≤ n) {b₀ b₁ b₂ : ZMod N}
    (hb₀ : b₀ ∈ A.erase 0) (h2b₀ : 2 * b₀ = 0)
    (hb₁ : b₁ ∈ (A.erase 0).erase b₀) (hb₂ : b₂ ∈ (A.erase 0).erase b₀) :
    2 * b₁ + 2 * b₂ + b₀ ≠ ∑ x ∈ A.erase 0, x := by
  set B := A.erase 0
  set B' := B.erase b₀
  have hB'card : B'.card = n - 2 := by
    rw [Finset.card_erase_of_mem hb₀, Finset.card_erase_of_mem h0, hA.1]; omega
  have hb₁B : b₁ ∈ B := Finset.mem_of_mem_erase hb₁
  have hb₁0 : b₁ ≠ 0 := (Finset.mem_erase.mp hb₁B).1
  have hb₁ne : b₁ ≠ b₀ := (Finset.mem_erase.mp hb₁).1
  intro heq
  -- Since 2 * b₀ = 0, b₀ = -b₀, so 2*b₁ + 2*b₂ = ∑ x ∈ B', x!
  have hsum_split : ∑ x ∈ B, x = b₀ + ∑ x ∈ B', x := (Finset.add_sum_erase B id hb₀).symm
  have heq' : 2 * b₁ + 2 * b₂ = ∑ x ∈ B', x := by
    rw [hsum_split] at heq
    calc 2 * b₁ + 2 * b₂ = (2 * b₁ + 2 * b₂ + b₀) - b₀ := by ring
      _ = (b₀ + ∑ x ∈ B', x) - b₀ := by rw [heq]
      _ = ∑ x ∈ B', x := by ring
  let d : ZMod N → ℤ := fun a =>
    if a = 0 then (n : ℤ) - 6
    else if a = b₀ then 0
    else (if a = b₁ then (2 : ℤ) else 0) + (if a = b₂ then (2 : ℤ) else 0) - 1
  have hge : ∀ a ∈ A, -1 ≤ d a := by
    intro a _
    by_cases ha0 : a = 0
    · simp only [d, ha0, ↓reduceIte]; omega
    · by_cases hab0 : a = b₀
      · simp only [d, ha0, hab0, ↓reduceIte]; omega
      · simp only [d, ha0, hab0, ↓reduceIte]; split_ifs <;> omega
  have hsumB' : ∑ a ∈ B', d a = 4 - (B'.card : ℤ) := by
    have h1 : ∑ a ∈ B', d a =
        ∑ a ∈ B', ((if a = b₁ then (2 : ℤ) else 0) + (if a = b₂ then (2 : ℤ) else 0) - 1) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have haB := Finset.mem_of_mem_erase ha
      simp [d, (Finset.mem_erase.mp haB).1, (Finset.mem_erase.mp ha).1]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq' B' b₁, if_pos hb₁, Finset.sum_ite_eq' B' b₂, if_pos hb₂,
        Finset.sum_const, Int.nsmul_eq_mul, mul_one]
    ring
  have hsum0 : ∑ a ∈ A, d a = 0 := by
    rw [← Finset.add_sum_erase _ _ h0]
    change d 0 + ∑ a ∈ B, d a = 0
    rw [← Finset.add_sum_erase B d hb₀]
    have hdb0 : d b₀ = 0 := by simp [d, (Finset.mem_erase.mp hb₀).1]
    rw [hdb0, zero_add, hsumB', hB'card]
    simp only [d, ↓reduceIte]
    omega
  have hphiB' : ∑ a ∈ B', (d a : ZMod N) * a = 2 * b₁ + 2 * b₂ - ∑ x ∈ B', x := by
    have h1 : ∑ a ∈ B', (d a : ZMod N) * a =
        ∑ a ∈ B', ((if a = b₁ then 2 * a else 0) + (if a = b₂ then 2 * a else 0) - a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have haB := Finset.mem_of_mem_erase ha
      simp only [d, (Finset.mem_erase.mp haB).1, (Finset.mem_erase.mp ha).1, ↓reduceIte,
        Int.cast_sub, Int.cast_add]
      split_ifs <;> simp <;> ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq' B' b₁, if_pos hb₁, Finset.sum_ite_eq' B' b₂, if_pos hb₂]
  have hphi0 : ∑ a ∈ A, (d a : ZMod N) * a = 0 := by
    rw [← Finset.add_sum_erase _ _ h0]
    change (d 0 : ZMod N) * 0 + ∑ a ∈ B, (d a : ZMod N) * a = 0
    rw [mul_zero, zero_add, ← Finset.add_sum_erase B (fun a => (d a : ZMod N) * a) hb₀]
    have hdb0 : d b₀ = 0 := by simp [d, (Finset.mem_erase.mp hb₀).1]
    rw [hdb0, Int.cast_zero, zero_mul, zero_add, hphiB', heq', sub_self]
  have hdb₁ := validFonSet_no_relation hA d hge hsum0 hphi0 b₁ (Finset.mem_of_mem_erase hb₁B)
  simp only [d, hb₁0, hb₁ne, ↓reduceIte] at hdb₁
  split_ifs at hdb₁ <;> omega

/-- Helper 3: When `b₀ ∈ B` has `2 * b₀ = 0` and `b ∈ B.erase b₀`, `2 * b + b₀` is NEVER a subset sum of `B`. -/
lemma double_add_b0_not_mem_subset_sums {N n : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hA : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A) {b₀ b : ZMod N}
    (hb₀ : b₀ ∈ A.erase 0) (h2b₀ : 2 * b₀ = 0)
    (hb : b ∈ (A.erase 0).erase b₀) {T : Finset (ZMod N)} (hT : T ⊆ A.erase 0) :
    2 * b + b₀ ≠ ∑ x ∈ T, x := by
  set B := A.erase 0
  have hbB : b ∈ B := Finset.mem_of_mem_erase hb
  have hbne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
  have hb0 : b ≠ 0 := (Finset.mem_erase.mp hbB).1
  have hb₀0 : b₀ ≠ 0 := (Finset.mem_erase.mp hb₀).1
  have h2b_ne0 : 2 * b ≠ 0 := fun h => hbne (zmod_unique_order_two hb0 h hb₀0 h2b₀)
  intro heq
  by_cases hb₀T : b₀ ∈ T
  · -- Cancel b₀ from both sides -> 2 * b = ∑ x ∈ T.erase b₀, x (contradicts inal_doubles_lemma!)
    have hsplit : ∑ x ∈ T, x = b₀ + ∑ x ∈ T.erase b₀, x := (Finset.add_sum_erase T id hb₀T).symm
    have h2b_eq : 2 * b = ∑ x ∈ T.erase b₀, x := by
      rw [hsplit] at heq
      calc 2 * b = (2 * b + b₀) - b₀ := by ring
        _ = (b₀ + ∑ x ∈ T.erase b₀, x) - b₀ := by rw [heq]
        _ = ∑ x ∈ T.erase b₀, x := by ring
    exact inal_doubles_lemma hA h0 hbB h2b_ne0 (Finset.Subset.trans (Finset.erase_subset _ _) hT) h2b_eq
  · by_cases hbT : b ∈ T
    · -- Cancel b -> b + b₀ = ∑ x ∈ T.erase b, x -> contradicts inal_subset_sum_injective!
      have hsplit : ∑ x ∈ T, x = b + ∑ x ∈ T.erase b, x := (Finset.add_sum_erase T id hbT).symm
      have hsum_eq : ∑ x ∈ ({b, b₀} : Finset (ZMod N)), x = ∑ x ∈ T.erase b, x := by
        rw [Finset.sum_pair hbne]
        rw [hsplit] at heq
        calc b + b₀ = (2 * b + b₀) - b := by ring
          _ = (b + ∑ x ∈ T.erase b, x) - b := by rw [heq]
          _ = ∑ x ∈ T.erase b, x := by ring
      have hmem1 : ({b, b₀} : Finset (ZMod N)) ∈ (B.powerset : Set (Finset (ZMod N))) := by
        rw [Finset.mem_coe, Finset.mem_powerset]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact hbB
        · rw [Finset.mem_singleton.mp hx2]; exact hb₀
      have hmem2 : T.erase b ∈ (B.powerset : Set (Finset (ZMod N))) := by
        rw [Finset.mem_coe, Finset.mem_powerset]
        exact Finset.Subset.trans (Finset.erase_subset _ _) hT
      have hseq := inal_subset_sum_injective hA h0 hmem1 hmem2 hsum_eq
      have : b₀ ∈ T.erase b := hseq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀)
      exact hb₀T (Finset.mem_of_mem_erase this)
    · -- Neither b nor b₀ is in T! Split on T.card: 0, 1, or ≥ 2!
      have hneg_b0 : -b₀ = b₀ := by
        have : b₀ + b₀ = 0 := by rwa [← two_mul]
        exact neg_eq_iff_add_eq_zero.mpr this
      by_cases hT2 : 2 ≤ T.card
      · let d : ZMod N → ℤ := fun a =>
          if a = 0 then (T.card : ℤ) - 3
          else (if a = b then (2 : ℤ) else 0) + (if a = b₀ then (1 : ℤ) else 0) -
               (if a ∈ T then (1 : ℤ) else 0)
        have hge : ∀ a ∈ A, -1 ≤ d a := by
          intro a _
          by_cases ha0 : a = 0
          · simp only [d, ha0, ↓reduceIte]; omega
          · simp only [d, ha0, ↓reduceIte]; split_ifs <;> omega
        have hsumB : ∑ a ∈ B, d a = 3 - (T.card : ℤ) := by
          have h1 : ∑ a ∈ B, d a =
              ∑ a ∈ B, ((if a = b then (2 : ℤ) else 0) + (if a = b₀ then (1 : ℤ) else 0) -
                        (if a ∈ T then (1 : ℤ) else 0)) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            simp [d, (Finset.mem_erase.mp ha).1]
          rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              Finset.sum_ite_eq' B b, if_pos hbB, Finset.sum_ite_eq' B b₀, if_pos hb₀,
              Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT]
          ring
        have hsum0 : ∑ a ∈ A, d a = 0 := by
          rw [← Finset.add_sum_erase _ _ h0]
          change d 0 + ∑ a ∈ B, d a = 0
          rw [hsumB]; simp [d]
        have hphiB : ∑ a ∈ B, (d a : ZMod N) * a = 2 * b + b₀ - ∑ x ∈ T, x := by
          have h1 : ∑ a ∈ B, (d a : ZMod N) * a =
              ∑ a ∈ B, ((if a = b then 2 * a else 0) + (if a = b₀ then a else 0) -
                        (if a ∈ T then a else 0)) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            simp only [d, (Finset.mem_erase.mp ha).1, ↓reduceIte, Int.cast_sub, Int.cast_add]
            split_ifs <;> simp <;> ring
          rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              Finset.sum_ite_eq' B b, if_pos hbB, Finset.sum_ite_eq' B b₀, if_pos hb₀,
              ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT]
        have hphi0 : ∑ a ∈ A, (d a : ZMod N) * a = 0 := by
          rw [← Finset.add_sum_erase _ _ h0]
          change (d 0 : ZMod N) * 0 + ∑ a ∈ B, (d a : ZMod N) * a = 0
          rw [mul_zero, zero_add, hphiB, heq, sub_self]
        have hdb := validFonSet_no_relation hA d hge hsum0 hphi0 b (Finset.mem_of_mem_erase hbB)
        simp only [d, hb0, hbne, hbT, ↓reduceIte] at hdb
        omega
      · -- T.card = 0 or 1 -> move b₀ to RHS (since -b₀ = b₀) -> contradicts inal_doubles_lemma!
        have hTlt : T.card = 0 ∨ T.card = 1 := by omega
        rcases hTlt with h0c | h1c
        · rw [Finset.card_eq_zero.mp h0c, Finset.sum_empty] at heq
          have h2b_eq : 2 * b = ∑ x ∈ ({b₀} : Finset (ZMod N)), x := by
            rw [Finset.sum_singleton]
            calc 2 * b = (2 * b + b₀) - b₀ := by ring
              _ = 0 - b₀ := by rw [heq]
              _ = -b₀ := by ring
              _ = b₀ := hneg_b0
          exact inal_doubles_lemma hA h0 hbB h2b_ne0 (Finset.singleton_subset_iff.mpr hb₀) h2b_eq
        · rcases Finset.card_eq_one.mp h1c with ⟨c, rfl⟩
          rw [Finset.sum_singleton] at heq
          have hcB : c ∈ B := hT (Finset.mem_singleton_self c)
          have hcne : c ≠ b₀ := fun h => hb₀T (h ▸ Finset.mem_singleton_self c)
          have h2b_eq : 2 * b = ∑ x ∈ ({c, b₀} : Finset (ZMod N)), x := by
            rw [Finset.sum_pair hcne]
            calc 2 * b = (2 * b + b₀) - b₀ := by ring
              _ = c - b₀ := by rw [heq]
              _ = c + (-b₀) := sub_eq_add_neg c b₀
              _ = c + b₀ := by rw [hneg_b0]
          have hsub : ({c, b₀} : Finset (ZMod N)) ⊆ B := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact hcB
            · rw [Finset.mem_singleton.mp hx2]; exact hb₀
          exact inal_doubles_lemma hA h0 hbB h2b_ne0 hsub h2b_eq

/-- Helper 4: In `ZMod N`, if `2 * b₀ = 0` (`b₀ ≠ 0`) and `2 * x = 0`, then `x = 0 ∨ x = b₀`. -/
lemma zmod_two_mul_eq_zero_iff {N : ℕ} [NeZero N] {b₀ x : ZMod N}
    (hb₀0 : b₀ ≠ 0) (h2b₀ : 2 * b₀ = 0) (h2x : 2 * x = 0) :
    x = 0 ∨ x = b₀ := by
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  · exact Or.inr (zmod_unique_order_two hx0 h2x hb₀0 h2b₀)

/-- Helper 5 (Key Uniqueness of Order-4 Swap Pair):
    When `b₀ ∈ B` has `2 * b₀ = 0`, at most TWO elements `b ∈ B.erase b₀` can satisfy
    `∃ c ∈ B.erase b₀, 2 * b + b₀ = 2 * c`. -/
lemma at_most_two_swap_pairs {N n : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hA : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A) {b₀ : ZMod N}
    (hb₀ : b₀ ∈ A.erase 0) (h2b₀ : 2 * b₀ = 0) :
    let B' := (A.erase 0).erase b₀
    ∀ b₁ ∈ B', ∀ c₁ ∈ B', 2 * b₁ + b₀ = 2 * c₁ →
    ∀ b₂ ∈ B', ∀ c₂ ∈ B', 2 * b₂ + b₀ = 2 * c₂ →
    b₂ = b₁ ∨ b₂ = c₁ := by
  intro B' b₁ hb₁ c₁ hc₁ h1 b₂ hb₂ c₂ hc₂ h2
  set B := A.erase 0
  have hb₀0 : b₀ ≠ 0 := (Finset.mem_erase.mp hb₀).1
  have hb₁B : b₁ ∈ B := Finset.mem_of_mem_erase hb₁
  have hc₁B : c₁ ∈ B := Finset.mem_of_mem_erase hc₁
  have hb₂B : b₂ ∈ B := Finset.mem_of_mem_erase hb₂
  have hc₂B : c₂ ∈ B := Finset.mem_of_mem_erase hc₂
  have hb₁ne : b₁ ≠ c₁ := by
    intro heq; subst heq
    have : b₀ = 0 := by linear_combination h1
    exact hb₀0 this
  have hb₂ne : b₂ ≠ c₂ := by
    intro heq; subst heq
    have : b₀ = 0 := by linear_combination h2
    exact hb₀0 this
  -- 2 * ((c₁ - b₁) - (c₂ - b₂)) = 0!
  have h2diff : 2 * ((c₁ - b₁) - (c₂ - b₂)) = 0 := by
    calc 2 * ((c₁ - b₁) - (c₂ - b₂))
        = (2 * c₁ - 2 * b₁) - (2 * c₂ - 2 * b₂) := by ring
      _ = b₀ - b₀ := by rw [← h1, ← h2]; ring
      _ = 0 := sub_self b₀
  have h2x_ne0 : ∀ x ∈ B', 2 * x ≠ 0 := fun x hx h =>
    (Finset.mem_erase.mp hx).1 (zmod_unique_order_two (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1 h hb₀0 h2b₀)
  rcases zmod_two_mul_eq_zero_iff hb₀0 h2b₀ h2diff with hcase0 | hcaseb0
  · -- Case A: c₁ + b₂ = b₁ + c₂
    have heq : c₁ + b₂ = b₁ + c₂ := by linear_combination hcase0
    by_cases hcb : c₁ = b₂
    · exact Or.inr hcb.symm
    · by_cases hbc : b₁ = c₂
      · -- c₁ + b₂ = 2 * b₁ -> contradicts inal_doubles_lemma!
        have hsub : ({c₁, b₂} : Finset (ZMod N)) ⊆ B := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hc₁B
          · rw [Finset.mem_singleton.mp hx2]; exact hb₂B
        have h2eq : 2 * b₁ = ∑ x ∈ ({c₁, b₂} : Finset (ZMod N)), x := by
          rw [Finset.sum_pair hcb, heq, hbc]; ring
        exact False.elim (inal_doubles_lemma hA h0 hb₁B (h2x_ne0 b₁ hb₁) hsub h2eq)
      · -- {c₁, b₂} and {b₁, c₂} are subsets of B with equal sums -> must be equal!
        have hsum : ∑ x ∈ ({c₁, b₂} : Finset (ZMod N)), x = ∑ x ∈ ({b₁, c₂} : Finset (ZMod N)), x := by
          rw [Finset.sum_pair hcb, Finset.sum_pair hbc, heq]
        have hm1 : ({c₁, b₂} : Finset (ZMod N)) ∈ (B.powerset : Set (Finset (ZMod N))) := by
          rw [Finset.mem_coe, Finset.mem_powerset]; intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hc₁B
          · rw [Finset.mem_singleton.mp hx2]; exact hb₂B
        have hm2 : ({b₁, c₂} : Finset (ZMod N)) ∈ (B.powerset : Set (Finset (ZMod N))) := by
          rw [Finset.mem_coe, Finset.mem_powerset]; intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hb₁B
          · rw [Finset.mem_singleton.mp hx2]; exact hc₂B
        have hseq := inal_subset_sum_injective hA h0 hm1 hm2 hsum
        have hb₂_in : b₂ ∈ ({b₁, c₂} : Finset (ZMod N)) := hseq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
        rcases Finset.mem_insert.mp hb₂_in with h | h
        · exact Or.inl h
        · exact False.elim (hb₂ne (Finset.mem_singleton.mp h))
  · -- Case B: c₁ + b₂ = b₁ + c₂ + b₀
    have heq : c₁ + b₂ = b₁ + c₂ + b₀ := by linear_combination hcaseb0
    by_cases hcb : c₁ = b₂
    · exact Or.inr hcb.symm
    · by_cases hbc : b₁ = c₂
      · -- 2 * b₁ + b₀ = c₁ + b₂ -> contradicts double_add_b0_not_mem_subset_sums!
        have hsub : ({c₁, b₂} : Finset (ZMod N)) ⊆ B := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hc₁B
          · rw [Finset.mem_singleton.mp hx2]; exact hb₂B
        have h2eq : 2 * b₁ + b₀ = ∑ x ∈ ({c₁, b₂} : Finset (ZMod N)), x := by
          rw [Finset.sum_pair hcb, heq, hbc]; ring
        exact False.elim (double_add_b0_not_mem_subset_sums hA h0 hb₀ h2b₀ hb₁ hsub h2eq)
      · -- {c₁, b₂} (size 2) vs {b₁, c₂, b₀} (size 3) -> equal sums, distinct sets!
        have hb₁ne0 : b₁ ≠ b₀ := (Finset.mem_erase.mp hb₁).1
        have hc₂ne0 : c₂ ≠ b₀ := (Finset.mem_erase.mp hc₂).1
        have hsum : ∑ x ∈ ({c₁, b₂} : Finset (ZMod N)), x =
            ∑ x ∈ ({b₁, c₂, b₀} : Finset (ZMod N)), x := by
          rw [Finset.sum_pair hcb, Finset.sum_insert (by simp [hbc, hb₁ne0]),
              Finset.sum_pair hc₂ne0, heq]; ring
        have hm1 : ({c₁, b₂} : Finset (ZMod N)) ∈ (B.powerset : Set (Finset (ZMod N))) := by
          rw [Finset.mem_coe, Finset.mem_powerset]; intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hc₁B
          · rw [Finset.mem_singleton.mp hx2]; exact hb₂B
        have hm2 : ({b₁, c₂, b₀} : Finset (ZMod N)) ∈ (B.powerset : Set (Finset (ZMod N))) := by
          rw [Finset.mem_coe, Finset.mem_powerset]; intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hb₁B
          · rcases Finset.mem_insert.mp hx2 with rfl | hx3
            · exact hc₂B
            · rw [Finset.mem_singleton.mp hx3]; exact hb₀
        have hseq := inal_subset_sum_injective hA h0 hm1 hm2 hsum
        have hb₀_in : b₀ ∈ ({c₁, b₂} : Finset (ZMod N)) :=
          hseq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀))
        rcases Finset.mem_insert.mp hb₀_in with h | h
        · exact False.elim ((Finset.mem_erase.mp hc₁).1 h.symm)
        · exact False.elim ((Finset.mem_erase.mp hb₂).1 (Finset.mem_singleton.mp h).symm)

/-- THEOREM 3 (Sitjar's Linear Branch `2n - 2`):
    For EVERY `n ≥ 5`, `ValidFonSet N n A` implies `2^(n - 1) + (2 * n - 2) ≤ N`. -/
theorem sitjar_linear_branch_two_n_sub_two {N n : ℕ} [NeZero N] (hn : 5 ≤ n)
    {A : Finset (ZMod N)} (hA : ValidFonSet N n A) :
    2 ^ (n - 1) + (2 * n - 2) ≤ N := by
  -- Helper: either NO pair in A has 2*(x - y) = 0, OR some pair does (translate so 0 and b₀ ∈ A)!
  by_cases hex : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ 2 * (x - y) = 0
  · rcases hex with ⟨x₀, hx₀, y₀, hy₀, hxy_ne, h2xy⟩
    -- Translate A by (-y₀) so 0 ∈ A' and b₀ = x₀ - y₀ ∈ B := A'.erase 0 with 2 * b₀ = 0!
    let A' := A.image (· + (-y₀))
    have hA' : ValidFonSet N n A' := validFonSet_translate hA (-y₀)
    have h0 : (0 : ZMod N) ∈ A' := Finset.mem_image.mpr ⟨y₀, hy₀, add_neg_cancel y₀⟩
    set B := A'.erase 0
    have hBcard : B.card = n - 1 := by rw [Finset.card_erase_of_mem h0, hA'.1]
    set b₀ : ZMod N := x₀ + (-y₀)
    have hb₀_ne0 : b₀ ≠ 0 := by
      intro h; exact hxy_ne (sub_eq_zero.mp (by simpa [b₀, sub_eq_add_neg] using h))
    have hb₀ : b₀ ∈ B := Finset.mem_erase.mpr ⟨hb₀_ne0, Finset.mem_image.mpr ⟨x₀, hx₀, rfl⟩⟩
    have h2b₀ : 2 * b₀ = 0 := by simpa [b₀, sub_eq_add_neg] using h2xy
    set B' := B.erase b₀
    have hB'card : B'.card = n - 2 := by rw [Finset.card_erase_of_mem hb₀, hBcard]; omega
    set S := B.powerset.image (fun T => ∑ x ∈ T, x)
    have hScard : S.card = 2 ^ (n - 1) := by
      rw [Finset.card_image_of_injOn (inal_subset_sum_injective hA' h0), Finset.card_powerset, hBcard]
    set sB : ZMod N := ∑ x ∈ B, x
    have h2inj : Set.InjOn (fun b : ZMod N => 2 * b) (B' : Set (ZMod N)) := by
      intro b₁ hb₁ b₂ hb₂ heq
      have h2d : 2 * (b₁ - b₂) = 0 := by linear_combination heq
      rcases zmod_two_mul_eq_zero_iff hb₀_ne0 h2b₀ h2d with h0d | hb0d
      · exact sub_eq_zero.mp h0d
      · -- b₁ = b₂ + b₀ contradicts inal_subset_sum_injective on {b₁} vs {b₂, b₀}!
        have hb₁B := Finset.mem_of_mem_erase (Finset.mem_coe.mp hb₁)
        have hb₂B := Finset.mem_of_mem_erase (Finset.mem_coe.mp hb₂)
        have hb₂ne := (Finset.mem_erase.mp (Finset.mem_coe.mp hb₂)).1
        have hsum : ∑ x ∈ ({b₁} : Finset (ZMod N)), x = ∑ x ∈ ({b₂, b₀} : Finset (ZMod N)), x := by
          rw [Finset.sum_singleton, Finset.sum_pair hb₂ne]; linear_combination hb0d
        have hm1 : ({b₁} : Finset (ZMod N)) ∈ (B.powerset : Set (Finset (ZMod N))) := by
          rw [Finset.mem_coe, Finset.mem_powerset, Finset.singleton_subset_iff]; exact hb₁B
        have hm2 : ({b₂, b₀} : Finset (ZMod N)) ∈ (B.powerset : Set (Finset (ZMod N))) := by
          rw [Finset.mem_coe, Finset.mem_powerset]; intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hb₂B
          · rw [Finset.mem_singleton.mp hx2]; exact hb₀
        have hseq := inal_subset_sum_injective hA' h0 hm1 hm2 hsum
        have : b₀ ∈ ({b₁} : Finset (ZMod N)) := hseq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀)
        exact False.elim ((Finset.mem_erase.mp (Finset.mem_coe.mp hb₁)).1 (Finset.mem_singleton.mp this).symm)
    have h2ne0_B' : ∀ b ∈ B', 2 * b ≠ 0 := fun b hb h =>
      (Finset.mem_erase.mp hb).1 (zmod_unique_order_two (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb)).1 h hb₀_ne0 h2b₀)
    -- Build D₊ = {2*b : b ∈ B'} and D₋ = {sB - 2*b : b ∈ B'}
    set Dp := B'.image (fun b => 2 * b)
    set Dm := B'.image (fun b => sB - 2 * b)
    have hDp_card : Dp.card = n - 2 := by rw [Finset.card_image_of_injOn h2inj, hB'card]
    have hDm_card : Dm.card = n - 2 := by
      have hinj_m : Set.InjOn (fun b : ZMod N => sB - 2 * b) (B' : Set (ZMod N)) := by
        intro b₁ hb₁ b₂ hb₂ heq
        exact h2inj hb₁ hb₂ (by linear_combination -heq)
      rw [Finset.card_image_of_injOn hinj_m, hB'card]
    have hDp_disj_S : Disjoint Dp S := by
      rw [Finset.disjoint_left]
      intro z hzD hzS
      rcases Finset.mem_image.mp hzD with ⟨b, hb, rfl⟩
      rcases Finset.mem_image.mp hzS with ⟨T, hT, hTeq⟩
      exact inal_doubles_lemma hA' h0 (Finset.mem_of_mem_erase hb) (h2ne0_B' b hb) (Finset.mem_powerset.mp hT) hTeq.symm
    have hDm_disj_S : Disjoint Dm S := by
      rw [Finset.disjoint_left]
      intro z hzD hzS
      rcases Finset.mem_image.mp hzD with ⟨b, hb, rfl⟩
      rcases Finset.mem_image.mp hzS with ⟨T, hT, hTeq⟩
      have hTsub : T ⊆ B := Finset.mem_powerset.mp hT
      have hcompl : (∑ x ∈ B \ T, x) + (∑ x ∈ T, x) = sB := Finset.sum_sdiff hTsub
      have h2eq : 2 * b = ∑ x ∈ B \ T, x := by linear_combination hTeq - hcompl
      exact inal_doubles_lemma hA' h0 (Finset.mem_of_mem_erase hb) (h2ne0_B' b hb) Finset.sdiff_subset h2eq
    have hDp_disj_Dm : Disjoint Dp Dm := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨b₁, hb₁, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨b₂, hb₂, hEq⟩
      have hsum : 2 * b₁ + 2 * b₂ = sB := by linear_combination -hEq
      exact no_sum_two_doubles_eq_sumB hA' h0 (by omega) (Finset.mem_of_mem_erase hb₁) (Finset.mem_of_mem_erase hb₂) hsum
    -- Now find b* ∈ B' with 2 * b* + b₀ ∉ Dp (since |B'| = n - 2 ≥ 3 and at most 2 elements have 2*b+b₀ ∈ Dp!)
    have hex_bstar : ∃ b ∈ B', 2 * b + b₀ ∉ Dp := by
      by_contra hall
      push_neg at hall
      -- Pick 3 distinct elements from B' (card ≥ 3)
      have hge3 : 3 ≤ B'.card := by omega
      have hne1 : B'.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne1 with ⟨b₁, hb₁⟩
      have h1_mem := hall b₁ hb₁
      rcases Finset.mem_image.mp h1_mem with ⟨c₁, hc₁, h1eq⟩
      have hsub_card : (B' \ ({b₁, c₁} : Finset (ZMod N))).card ≥ 1 := by
        have hle2 : ({b₁, c₁} : Finset (ZMod N)).card ≤ 2 := Finset.card_le_two
        have hsd := Finset.card_sdiff_add_card_inter B' ({b₁, c₁} : Finset (ZMod N))
        have hint : (B' ∩ {b₁, c₁}).card ≤ ({b₁, c₁} : Finset (ZMod N)).card := Finset.card_le_card Finset.inter_subset_right
        omega
      rcases Finset.card_pos.mp hsub_card with ⟨b₂, hb₂sd⟩
      have hb₂ : b₂ ∈ B' := (Finset.mem_sdiff.mp hb₂sd).1
      have hb₂not : b₂ ∉ ({b₁, c₁} : Finset (ZMod N)) := (Finset.mem_sdiff.mp hb₂sd).2
      rcases Finset.mem_image.mp (hall b₂ hb₂) with ⟨c₂, hc₂, h2eq⟩
      have hor := at_most_two_swap_pairs hA' h0 hb₀ h2b₀ b₁ hb₁ c₁ hc₁ h1eq.symm b₂ hb₂ c₂ hc₂ h2eq.symm
      rcases hor with rfl | rfl
      · exact hb₂not (Finset.mem_insert_self _ _)
      · exact hb₂not (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases hex_bstar with ⟨bstar, hbstar, hbstar_not_Dp⟩
    set e₁ : ZMod N := 2 * bstar + b₀
    set e₂ : ZMod N := sB - (2 * bstar + b₀)
    have he₁_not_S : e₁ ∉ S := by
      intro hzS
      rcases Finset.mem_image.mp hzS with ⟨T, hT, hTeq⟩
      exact double_add_b0_not_mem_subset_sums hA' h0 hb₀ h2b₀ hbstar (Finset.mem_powerset.mp hT) hTeq.symm
    have he₂_not_S : e₂ ∉ S := by
      intro hzS
      rcases Finset.mem_image.mp hzS with ⟨T, hT, hTeq⟩
      have hTsub : T ⊆ B := Finset.mem_powerset.mp hT
      have hcompl : (∑ x ∈ B \ T, x) + (∑ x ∈ T, x) = sB := Finset.sum_sdiff hTsub
      have heq' : 2 * bstar + b₀ = ∑ x ∈ B \ T, x := by linear_combination hTeq - hcompl
      exact double_add_b0_not_mem_subset_sums hA' h0 hb₀ h2b₀ hbstar Finset.sdiff_subset heq'
    have he₁_not_Dm : e₁ ∉ Dm := by
      intro hz
      rcases Finset.mem_image.mp hz with ⟨c, hc, hEq⟩
      have hsum : 2 * bstar + 2 * c + b₀ = sB := by linear_combination -hEq
      exact no_sum_two_doubles_add_b0_eq_sumB hA' h0 hn hb₀ h2b₀ hbstar hc hsum
    have he₂_not_Dp : e₂ ∉ Dp := by
      intro hz
      rcases Finset.mem_image.mp hz with ⟨c, hc, hEq⟩
      have hsum : 2 * bstar + 2 * c + b₀ = sB := by linear_combination hEq
      exact no_sum_two_doubles_add_b0_eq_sumB hA' h0 hn hb₀ h2b₀ hbstar hc hsum
    have he₂_not_Dm : e₂ ∉ Dm := by
      intro hz
      rcases Finset.mem_image.mp hz with ⟨c, hc, hEq⟩
      have h2c : 2 * c = 2 * bstar + b₀ := by linear_combination -hEq
      exact hbstar_not_Dp (Finset.mem_image.mpr ⟨c, hc, h2c⟩)
    have he₁_ne_e₂ : e₁ ≠ e₂ := by
      intro hEq
      have hsum : 2 * bstar + 2 * bstar = sB := by
        have h1 : 2 * bstar + 2 * bstar + 2 * b₀ = sB := by linear_combination hEq
        rwa [h2b₀, add_zero] at h1
      exact no_sum_two_doubles_eq_sumB hA' h0 (by omega) (Finset.mem_of_mem_erase hbstar) (Finset.mem_of_mem_erase hbstar) hsum
    -- Sum cardinalities of disjoint subsets S, Dp, Dm, {e₁, e₂} inside ZMod N!
    set E2 : Finset (ZMod N) := {e₁, e₂}
    have hE2_card : E2.card = 2 := Finset.card_pair he₁_ne_e₂
    have hdisj_Dp_Dm_S : Disjoint (Dp ∪ Dm) S := Finset.disjoint_union_left.mpr ⟨hDp_disj_S, hDm_disj_S⟩
    have hdisj_E2_S : Disjoint E2 S := by
      rw [Finset.disjoint_left]; intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact he₁_not_S
      · rw [Finset.mem_singleton.mp hz2]; exact he₂_not_S
    have hdisj_E2_D : Disjoint E2 (Dp ∪ Dm) := by
      rw [Finset.disjoint_left]; intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · intro hu; rcases Finset.mem_union.mp hu with h | h
        · exact hbstar_not_Dp h
        · exact he₁_not_Dm h
      · rw [Finset.mem_singleton.mp hz2]
        intro hu; rcases Finset.mem_union.mp hu with h | h
        · exact he₂_not_Dp h
        · exact he₂_not_Dm h
    have htot : (S ∪ (Dp ∪ Dm) ∪ E2).card ≤ N := by
      calc (S ∪ (Dp ∪ Dm) ∪ E2).card
          ≤ (Finset.univ : Finset (ZMod N)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N := by rw [Finset.card_univ, ZMod.card]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_E2_S.symm, hdisj_E2_D.symm⟩),
        Finset.card_union_of_disjoint hdisj_Dp_Dm_S.symm,
        Finset.card_union_of_disjoint hDp_disj_Dm,
        hScard, hDp_card, hDm_card, hE2_card] at htot
    omega
  · -- Case 2: NO pair x ≠ y in A has 2 * (x - y) = 0 -> |Dp| = n - 1, |Dm| = n - 1, disjoint from S and each other!
    push_neg at hex
    have hne : A.Nonempty := Finset.card_pos.mp (by rw [hA.1]; omega)
    rcases hne with ⟨a₀, ha₀⟩
    let A' := A.image (· + (-a₀))
    have hA' : ValidFonSet N n A' := validFonSet_translate hA (-a₀)
    have h0 : (0 : ZMod N) ∈ A' := Finset.mem_image.mpr ⟨a₀, ha₀, add_neg_cancel a₀⟩
    set B := A'.erase 0
    have hBcard : B.card = n - 1 := by rw [Finset.card_erase_of_mem h0, hA'.1]
    set S := B.powerset.image (fun T => ∑ x ∈ T, x)
    have hScard : S.card = 2 ^ (n - 1) := by
      rw [Finset.card_image_of_injOn (inal_subset_sum_injective hA' h0), Finset.card_powerset, hBcard]
    set sB : ZMod N := ∑ x ∈ B, x
    have hno_ord2 : ∀ x ∈ A', ∀ y ∈ A', x ≠ y → 2 * (x - y) ≠ 0 := by
      intro x hx y hy hne_xy
      rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
      have hne' : x' ≠ y' := fun h => hne_xy (by rw [h])
      have hdiff : (x' + -a₀) - (y' + -a₀) = x' - y' := by ring
      rw [hdiff]
      exact hex x' hx' y' hy' hne'
    have h2ne0_B : ∀ b ∈ B, 2 * b ≠ 0 := by
      intro b hb
      have hbA := Finset.mem_of_mem_erase hb
      have hbne := (Finset.mem_erase.mp hb).1
      simpa using hno_ord2 b hbA 0 h0 hbne
    have h2inj_B : Set.InjOn (fun b : ZMod N => 2 * b) (B : Set (ZMod N)) := by
      intro b₁ hb₁ b₂ hb₂ heq
      by_contra hne12
      have h2d : 2 * (b₁ - b₂) = 0 := by linear_combination heq
      exact hno_ord2 b₁ (Finset.mem_of_mem_erase (Finset.mem_coe.mp hb₁))
        b₂ (Finset.mem_of_mem_erase (Finset.mem_coe.mp hb₂)) hne12 h2d
    set Dp := B.image (fun b => 2 * b)
    set Dm := B.image (fun b => sB - 2 * b)
    have hDp_card : Dp.card = n - 1 := by rw [Finset.card_image_of_injOn h2inj_B, hBcard]
    have hDm_card : Dm.card = n - 1 := by
      have hinj_m : Set.InjOn (fun b : ZMod N => sB - 2 * b) (B : Set (ZMod N)) := by
        intro b₁ hb₁ b₂ hb₂ heq
        exact h2inj_B hb₁ hb₂ (by linear_combination -heq)
      rw [Finset.card_image_of_injOn hinj_m, hBcard]
    have hDp_disj_S : Disjoint Dp S := by
      rw [Finset.disjoint_left]
      intro z hzD hzS
      rcases Finset.mem_image.mp hzD with ⟨b, hb, rfl⟩
      rcases Finset.mem_image.mp hzS with ⟨T, hT, hTeq⟩
      exact inal_doubles_lemma hA' h0 hb (h2ne0_B b hb) (Finset.mem_powerset.mp hT) hTeq.symm
    have hDm_disj_S : Disjoint Dm S := by
      rw [Finset.disjoint_left]
      intro z hzD hzS
      rcases Finset.mem_image.mp hzD with ⟨b, hb, rfl⟩
      rcases Finset.mem_image.mp hzS with ⟨T, hT, hTeq⟩
      have hTsub : T ⊆ B := Finset.mem_powerset.mp hT
      have hcompl : (∑ x ∈ B \ T, x) + (∑ x ∈ T, x) = sB := Finset.sum_sdiff hTsub
      have h2eq : 2 * b = ∑ x ∈ B \ T, x := by linear_combination hTeq - hcompl
      exact inal_doubles_lemma hA' h0 hb (h2ne0_B b hb) Finset.sdiff_subset h2eq
    have hDp_disj_Dm : Disjoint Dp Dm := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨b₁, hb₁, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨b₂, hb₂, hEq⟩
      have hsum : 2 * b₁ + 2 * b₂ = sB := by linear_combination -hEq
      exact no_sum_two_doubles_eq_sumB hA' h0 (by omega) hb₁ hb₂ hsum
    have htot : (S ∪ (Dp ∪ Dm)).card ≤ N := by
      calc (S ∪ (Dp ∪ Dm)).card
          ≤ (Finset.univ : Finset (ZMod N)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N := by rw [Finset.card_univ, ZMod.card]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hDp_disj_S.symm, hDm_disj_S.symm⟩),
        Finset.card_union_of_disjoint hDp_disj_Dm,
        hScard, hDp_card, hDm_card] at htot
    omega

/-- THEOREM 4 (Sitjar's COMPLETE Cyclic Lower Bound — BOTH Branches of `aiXiv:2611.01450`):
    For EVERY `n ≥ 5`, `ValidFonSet N n A` implies
      `2^(n - 1) + max (2 * n - 2) ⌈(2^(n - 1) - 1) / (n - 1)⌉ ≤ N`. -/
theorem sitjar_full_max_lower_bound {N n : ℕ} [NeZero N] (hn : 5 ≤ n)
    {A : Finset (ZMod N)} (hA : ValidFonSet N n A) :
    2 ^ (n - 1) + max (2 * n - 2) ((2 ^ (n - 1) - 1 + (n - 2)) / (n - 1)) ≤ N := by
  have hlin := sitjar_linear_branch_two_n_sub_two hn hA
  have hceil := sitjar_cyclic_lower_bound (by omega : 3 ≤ n) hA
  rcases le_total (2 * n - 2) ((2 ^ (n - 1) - 1 + (n - 2)) / (n - 1)) with hle | hle
  · rw [max_eq_right hle]; exact hceil
  · rw [max_eq_left hle]; exact hlin

/-- Concrete corollaries recovering ALL 6 printed values of Sitjar (`aiXiv:2611.01450`):
    n=5 → 24, n=6 → 42, n=7 → 76, n=8 → 147, n=9 → 288, n=10 → 569! -/
theorem sitjar_n5_ge_24 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : ValidFonSet N 5 A) : 24 ≤ N := by
  have h := sitjar_full_max_lower_bound (by decide : 5 ≤ 5) hA; norm_num at h; exact h

theorem sitjar_n6_ge_42 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : ValidFonSet N 6 A) : 42 ≤ N := by
  have h := sitjar_full_max_lower_bound (by decide : 5 ≤ 6) hA; norm_num at h; exact h

theorem sitjar_n7_ge_76 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : ValidFonSet N 7 A) : 76 ≤ N := by
  have h := sitjar_full_max_lower_bound (by decide : 5 ≤ 7) hA; norm_num at h; exact h

theorem sitjar_n8_ge_147 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : ValidFonSet N 8 A) : 147 ≤ N := by
  have h := sitjar_full_max_lower_bound (by decide : 5 ≤ 8) hA; norm_num at h; exact h

theorem sitjar_n9_ge_288 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : ValidFonSet N 9 A) : 288 ≤ N := by
  have h := sitjar_full_max_lower_bound (by decide : 5 ≤ 9) hA; norm_num at h; exact h

theorem sitjar_n10_ge_569 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : ValidFonSet N 10 A) : 569 ≤ N := by
  have h := sitjar_full_max_lower_bound (by decide : 5 ≤ 10) hA; norm_num at h; exact h



/-- Single-theorem machine-checked corollary for `n = 11`: `N_min(11) ≥ 1,127`! -/
theorem sitjar_n11_ge_1127 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : ValidFonSet N 11 A) :
    1127 ≤ N := by
  have h := sitjar_full_max_lower_bound (by decide : 5 ≤ 11) hA
  norm_num at h
  exact h

/-- Single-theorem machine-checked corollary for `n = 12`: `N_min(12) ≥ 2,235`! -/
theorem sitjar_n12_ge_2235 {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : ValidFonSet N 12 A) :
    2235 ≤ N := by
  have h := sitjar_full_max_lower_bound (by decide : 5 ≤ 12) hA
  norm_num at h
  exact h

/-- Mandatory Non-Vacuity Sharpness Mutant: dropping `5 ≤ n` FAILS at `n = 4, N = 12`!
    `A = {0, 1, 3, 7} ⊆ ZMod 12` satisfies `ValidFonSet 12 4 A`, yet
    `12 < 2 ^ (4 - 1) + max (2 * 4 - 2) ((2 ^ (4 - 1) - 1 + (4 - 2)) / (4 - 1))` (`12 < 14`). -/
theorem mutant_M51_n4_valid_at_N12_refutes_sitjar_without_ge5 :
    ∃ A : Finset (ZMod 12), ValidFonSet 12 4 A ∧
      12 < 2 ^ (4 - 1) + max (2 * 4 - 2) ((2 ^ (4 - 1) - 1 + (4 - 2)) / (4 - 1)) := by
  refine ⟨({0, 1, 3, 7} : Finset (ZMod 12)), ⟨by decide, ?_⟩, by decide⟩
  intro M hSupp hCard hSum
  set c0 := M.count (0 : ZMod 12)
  set c1 := M.count (1 : ZMod 12)
  set c3 := M.count (3 : ZMod 12)
  set c7 := M.count (7 : ZMod 12)
  have hReprSum : M = ∑ a ∈ ({0, 1, 3, 7} : Finset (ZMod 12)), Multiset.replicate (M.count a) a := by
    ext x
    by_cases hx : x ∈ ({0, 1, 3, 7} : Finset (ZMod 12))
    · exact ((multiset_sum_replicate_props _ (fun a => M.count a)).2.2.2 x hx).symm
    · have hNotM : x ∉ M := fun h => hx (hSupp x h)
      have hNotS : x ∉ ∑ a ∈ ({0, 1, 3, 7} : Finset (ZMod 12)), Multiset.replicate (M.count a) a :=
        fun h => hx ((multiset_sum_replicate_props _ (fun a => M.count a)).1 x h)
      rw [Multiset.count_eq_zero.mpr hNotM, Multiset.count_eq_zero.mpr hNotS]
  have hRepr : M = Multiset.replicate c0 (0 : ZMod 12) + Multiset.replicate c1 1 +
      Multiset.replicate c3 3 + Multiset.replicate c7 7 := by
    rw [hReprSum]
    have h01 : (0 : ZMod 12) ∉ ({1, 3, 7} : Finset (ZMod 12)) := by decide
    have h13 : (1 : ZMod 12) ∉ ({3, 7} : Finset (ZMod 12)) := by decide
    have h37 : (3 : ZMod 12) ∉ ({7} : Finset (ZMod 12)) := by decide
    rw [Finset.sum_insert h01, Finset.sum_insert h13, Finset.sum_insert h37, Finset.sum_singleton]
    simp only [c0, c1, c3, c7, add_assoc]
  have hCardEq : c0 + c1 + c3 + c7 = 4 := by
    have h := congrArg Multiset.card hRepr
    simp only [Multiset.card_add, Multiset.card_replicate] at h
    omega
  have hSumEq : (c0 : ZMod 12) * 0 + (c1 : ZMod 12) * 1 + (c3 : ZMod 12) * 3 + (c7 : ZMod 12) * 7 =
      (11 : ZMod 12) := by
    have h := congrArg Multiset.sum hRepr
    simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul] at h
    have hRhs : (∑ x ∈ ({0, 1, 3, 7} : Finset (ZMod 12)), x) = (11 : ZMod 12) := by decide
    rw [hSum, hRhs] at h
    exact h.symm
  have hMod : (c1 + 3 * c3 + 7 * c7) % 12 = 11 := by
    have hZ : ((c1 + 3 * c3 + 7 * c7 : ℕ) : ZMod 12) = ((11 : ℕ) : ZMod 12) := by
      push_cast
      linear_combination hSumEq
    have hV := congrArg ZMod.val hZ
    rw [ZMod.val_natCast, ZMod.val_natCast] at hV
    exact hV
  have hOnes : c0 = 1 ∧ c1 = 1 ∧ c3 = 1 ∧ c7 = 1 := by
    omega
  rcases hOnes with ⟨h0, h1, h3, h7⟩
  rw [hRepr, h0, h1, h3, h7]
  decide

#print axioms sitjar_full_max_lower_bound
#print axioms sitjar_n11_ge_1127
#print axioms sitjar_n12_ge_2235
#print axioms mutant_M51_n4_valid_at_N12_refutes_sitjar_without_ge5
