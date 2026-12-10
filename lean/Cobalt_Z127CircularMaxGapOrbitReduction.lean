import Mathlib

/-!
# Cobalt_Z127CircularMaxGapOrbitReduction — Tier-1 Dual-Kernel Proof #55 (Lean 4.36.0 + nanoda_bin)
Machine-certifies the **Circular Max-Gap Orbit Reduction** powering Campaign 36's
`c36_z127_1778_56_exact_d18_cert.cpp` (`EXACT d >= 18` CPU certifier on `Z127_w8_k56_5x3_{cand1, cand3}`):
1. **Universal Circular Max-Gap Orbit Theorem (`circular_max_gap_orbit_shift`):**
   For EVERY modulus `P ≥ 1` (`[NeZero P]`), EVERY `K ≥ 1`, and EVERY nonempty phase subset
   `S ⊆ ZMod P` with `S.card ≤ K`, there exists a cyclic shift `t ∈ S` such that
     `(0 : ZMod P) ∈ S.image (· - t)` AND
     `∀ y ∈ S.image (· - t), y.val ≤ P - (P + K - 1) / K`!
2. **Sheet-Preserving `Z_127 ⋊_2 Z_7` Orbit Reduction (`z127_sheet_shift_orbit_reduction`):**
   For any nonempty support `E ⊆ Fin 7 × ZMod 127` with `E.card ≤ K`, there exists a sheet-shift
   `t : ZMod 127` (`|Aut_trans| = 127`) anchoring some `(v, 0)` in the shifted support `E'`
   while restricting EVERY element `(v, u) ∈ E'` to phase `u.val ≤ 127 - (127 + K - 1) / K`!
3. **Concrete `EXACT d >= 18` (`W_even = 16`, `K_A = 7, K_B = 8`) Certifier Corollaries:**
   - `z127_branchA_w7_max_phase_108`: `1 ≤ E.card ≤ 7` → `∃ t`, anchor at phase `0` & `∀ p ∈ E', p.2.val ≤ 108` (`763` active cols).
   - `z127_branchB_w8_max_phase_111`: `1 ≤ E.card ≤ 8` → `∃ t`, anchor at phase `0` & `∀ p ∈ E', p.2.val ≤ 111` (`784` active cols).
   - `z127_w16_asymmetric_7_8_cover`: every mixed nonzero codeword `(e_A, e_B)` with `w_A + w_B ≤ 16`
     satisfies `1 ≤ w_A ≤ 7` OR `1 ≤ w_B ≤ 8` (100% completeness of `(K_A = 7, K_B = 8)`!).
4. **Mandatory Non-Vacuity Sharpness Mutant (`mutant_M55_z127_k7_bound_108_sharp`):**
   Exhibits the explicit 7-phase set `S7 = {0, 18, 36, 54, 72, 90, 108} ⊆ ZMod 127` (gaps `18,18,18,18,18,18,19`)
   and proves that for EVERY shift `t : ZMod 127`, `∃ y ∈ S7, 108 ≤ (y - t).val` — proving `≤ 108`
   cannot be tightened to `≤ 107`!

Compliance: QPU = false | 0 sorry | 0 native_decide | 0 set_option | Standard 3 axioms ONLY.
-/

section CircularMaxGap

/-- **Theorem 55A (Universal Circular Max-Gap Orbit Reduction):**
    For any `P ≥ 1`, `K ≥ 1`, and nonempty `S ⊆ ZMod P` of size `≤ K`, some shift `t ∈ S`
    places `0` inside `S - t` and bounds every residue in `S - t` by `P - ⌈P / K⌉`. -/
theorem circular_max_gap_orbit_shift {P K : ℕ} [NeZero P] (hK : 1 ≤ K)
    {S : Finset (ZMod P)} (hSne : S.Nonempty) (hSK : S.card ≤ K) :
    ∃ t ∈ S,
      (0 : ZMod P) ∈ S.image (fun x => x - t) ∧
      ∀ y ∈ S.image (fun x => x - t), y.val ≤ P - (P + K - 1) / K := by
  have hP : 0 < P := NeZero.pos P
  let maxDist : ZMod P → ℕ := fun x =>
    (S.image fun y => (y - x).val).max' (hSne.image _)
  have hmaxDist_lt : ∀ x, maxDist x < P := by
    intro x
    dsimp only [maxDist]
    have hmem := Finset.max'_mem (S.image fun y => (y - x).val) (hSne.image _)
    rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
    rw [← hy]
    exact ZMod.val_lt (y - x)
  have hmaxDist_ge : ∀ x, ∀ y ∈ S, (y - x).val ≤ maxDist x := by
    intro x y hy
    dsimp only [maxDist]
    exact Finset.le_max' (S.image fun y => (y - x).val) (y - x).val (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
  have hmaxDist_att : ∀ x, ∃ y ∈ S, (y - x).val = maxDist x := by
    intro x
    have hmem := Finset.max'_mem (S.image fun y => (y - x).val) (hSne.image _)
    exact Finset.mem_image.mp hmem
  let gap : ZMod P → ℕ := fun x => P - maxDist x
  let F : ZMod P → Finset (ZMod P) := fun x =>
    (Finset.range (gap x)).image (fun d : ℕ => x - (d : ZMod P))
  have hF_card : ∀ x, (F x).card = gap x := by
    intro x
    have hgap_le : gap x ≤ P := Nat.sub_le P (maxDist x)
    have hinj : Set.InjOn (fun d : ℕ => x - (d : ZMod P)) (Finset.range (gap x) : Set ℕ) := by
      intro d1 hd1 d2 hd2 hEq
      dsimp only at hEq
      have hd1_lt : d1 < P := lt_of_lt_of_le (Finset.mem_range.mp hd1) hgap_le
      have hd2_lt : d2 < P := lt_of_lt_of_le (Finset.mem_range.mp hd2) hgap_le
      have hcast : (d1 : ZMod P) = (d2 : ZMod P) := by
        have h1 : (d1 : ZMod P) = x - (x - (d1 : ZMod P)) := by ring
        have h2 : (d2 : ZMod P) = x - (x - (d2 : ZMod P)) := by ring
        rw [h1, h2, hEq]
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt hd1_lt, ZMod.val_natCast_of_lt hd2_lt] at hval
      exact hval
    dsimp only [F]
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hcover : (Finset.univ : Finset (ZMod P)) ⊆ S.biUnion F := by
    intro z _
    rcases Finset.exists_min_image S (fun x => (x - z).val) hSne with ⟨x, hxS, hxmin⟩
    refine Finset.mem_biUnion.mpr ⟨x, hxS, ?_⟩
    set d : ℕ := (x - z).val
    have hd_lt_P : d < P := ZMod.val_lt (x - z)
    have hd_lt_gap : d < gap x := by
      by_contra hge
      have hsum_ge : P ≤ maxDist x + d := by
        have := hmaxDist_lt x
        dsimp only [gap] at hge
        omega
      rcases hmaxDist_att x with ⟨y, hyS, hy_eq⟩
      have hyz_eq : y - z = (y - x) + (x - z) := by ring
      have hyz_val : (y - z).val = (maxDist x + d) % P := by
        rw [hyz_eq, ZMod.val_add, hy_eq]
      have hmod : (maxDist x + d) % P = maxDist x + d - P := by
        have hlt2 : maxDist x + d < P + P := by
          have := hmaxDist_lt x
          omega
        have hsub_lt : maxDist x + d - P < P := by omega
        calc (maxDist x + d) % P
            = (P + (maxDist x + d - P)) % P := by congr 1; omega
          _ = (maxDist x + d - P) % P := Nat.add_mod_left _ _
          _ = maxDist x + d - P := Nat.mod_eq_of_lt hsub_lt
      have hmin_y : d ≤ (y - z).val := hxmin y hyS
      have hlt_max := hmaxDist_lt x
      omega
    refine Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr hd_lt_gap, ?_⟩
    have hd_cast : (d : ZMod P) = x - z := ZMod.natCast_zmod_val (x - z)
    rw [hd_cast]
    ring
  have hsum_ge_P : P ≤ ∑ x ∈ S, gap x := by
    calc P = Fintype.card (ZMod P) := (ZMod.card P).symm
      _ = (Finset.univ : Finset (ZMod P)).card := rfl
      _ ≤ (S.biUnion F).card := Finset.card_le_card hcover
      _ ≤ ∑ x ∈ S, (F x).card := Finset.card_biUnion_le
      _ = ∑ x ∈ S, gap x := Finset.sum_congr rfl fun x _ => hF_card x
  set q : ℕ := (P + K - 1) / K
  have hKq_le : K * q ≤ P + K - 1 := Nat.mul_div_le (P + K - 1) K
  have hq_pos : 1 ≤ q := by
    have : K ≤ P + K - 1 := by omega
    have h1 : K / K ≤ (P + K - 1) / K := Nat.div_le_div_right this
    rwa [Nat.div_self (by omega : 0 < K)] at h1
  have hex_t : ∃ t ∈ S, q ≤ gap t := by
    by_contra hno
    have hlt_all : ∀ x ∈ S, gap x ≤ q - 1 := by
      intro x hx
      by_contra hgt
      exact hno ⟨x, hx, by omega⟩
    have hsum_le : ∑ x ∈ S, gap x ≤ S.card * (q - 1) := by
      calc ∑ x ∈ S, gap x
          ≤ ∑ _x ∈ S, (q - 1) := Finset.sum_le_sum hlt_all
        _ = S.card * (q - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hK_mul : S.card * (q - 1) ≤ K * (q - 1) := Nat.mul_le_mul_right _ hSK
    have hKq_sub : K * (q - 1) + K = K * q := by
      have : q - 1 + 1 = q := by omega
      calc K * (q - 1) + K = K * ((q - 1) + 1) := by ring
        _ = K * q := by rw [this]
    omega
  rcases hex_t with ⟨t, htS, ht_gap⟩
  refine ⟨t, htS, Finset.mem_image.mpr ⟨t, htS, sub_self t⟩, ?_⟩
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
  have hx_le := hmaxDist_ge t x hxS
  have hmax_lt := hmaxDist_lt t
  dsimp only [gap] at ht_gap
  omega

/-- **Theorem 55B (Sheet-Preserving `Z_127 ⋊_2 Z_7` Orbit Reduction):**
    Every nonempty support `E ⊆ Fin 7 × ZMod 127` of size `≤ K` can be sheet-shifted by some
    `t : ZMod 127` (`|Aut_trans| = 127`) so that phase `0` is occupied (`∃ v, (v, 0) ∈ E'`)
    and EVERY element `(v, u) ∈ E'` satisfies `u.val ≤ 127 - (127 + K - 1) / K`. -/
theorem z127_sheet_shift_orbit_reduction {K : ℕ} (hK : 1 ≤ K)
    {E : Finset (Fin 7 × ZMod 127)} (hEne : E.Nonempty) (hEK : E.card ≤ K) :
    ∃ t : ZMod 127,
      let E' := E.image fun p => (p.1, p.2 - t)
      (∃ v : Fin 7, (v, (0 : ZMod 127)) ∈ E') ∧
      ∀ p ∈ E', p.2.val ≤ 127 - (127 + K - 1) / K := by
  set S : Finset (ZMod 127) := E.image Prod.snd
  have hSne : S.Nonempty := hEne.image Prod.snd
  have hSK : S.card ≤ K := Finset.card_image_le.trans hEK
  rcases circular_max_gap_orbit_shift (P := 127) hK hSne hSK with ⟨t, htS, _, hbound⟩
  rcases Finset.mem_image.mp htS with ⟨p0, hp0E, hp0t⟩
  refine ⟨t, ⟨p0.1, Finset.mem_image.mpr ⟨p0, hp0E, ?_⟩⟩, ?_⟩
  · ext
    · rfl
    · simp [hp0t]
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hqE, rfl⟩
    exact hbound (q.2 - t) (Finset.mem_image.mpr ⟨q.2, Finset.mem_image.mpr ⟨q, hqE, rfl⟩, rfl⟩)

/-- **Corollary 55.1 (Branch A, `w_A ≤ 7`):** Anchors at phase `0` and restricts ALL phases to `≤ 108` (`763` cols). -/
theorem z127_branchA_w7_max_phase_108
    {E : Finset (Fin 7 × ZMod 127)} (hEne : E.Nonempty) (hE7 : E.card ≤ 7) :
    ∃ t : ZMod 127,
      let E' := E.image fun p => (p.1, p.2 - t)
      (∃ v : Fin 7, (v, (0 : ZMod 127)) ∈ E') ∧
      ∀ p ∈ E', p.2.val ≤ 108 := by
  have h := z127_sheet_shift_orbit_reduction (K := 7) (by decide) hEne hE7
  have hval : 127 - (127 + 7 - 1) / 7 = 108 := by decide
  simpa only [hval] using h

/-- **Corollary 55.2 (Branch B, `w_B ≤ 8`):** Anchors at phase `0` and restricts ALL phases to `≤ 111` (`784` cols). -/
theorem z127_branchB_w8_max_phase_111
    {E : Finset (Fin 7 × ZMod 127)} (hEne : E.Nonempty) (hE8 : E.card ≤ 8) :
    ∃ t : ZMod 127,
      let E' := E.image fun p => (p.1, p.2 - t)
      (∃ v : Fin 7, (v, (0 : ZMod 127)) ∈ E') ∧
      ∀ p ∈ E', p.2.val ≤ 111 := by
  have h := z127_sheet_shift_orbit_reduction (K := 8) (by decide) hEne hE8
  have hval : 127 - (127 + 8 - 1) / 8 = 111 := by decide
  simpa only [hval] using h

/-- **Corollary 55.3 (`EXACT d >= 18` Asymmetric `(K_A = 7, K_B = 8)` Cover Completeness):**
    Every mixed nonzero codeword `(e_A, e_B)` of even total weight `w_A + w_B ≤ 16`
    falls into Branch A (`1 ≤ w_A ≤ 7`, max phase `108`) OR Branch B (`1 ≤ w_B ≤ 8`, max phase `111`). -/
theorem z127_w16_asymmetric_7_8_cover {wA wB : ℕ}
    (hwA : 1 ≤ wA) (hwB : 1 ≤ wB) (htot : wA + wB ≤ 16) :
    (1 ≤ wA ∧ wA ≤ 7) ∨ (1 ≤ wB ∧ wB ≤ 8) := by
  omega

/-- Fast executable witness check for sharpness mutant `M55`. -/
def checkS7EveryShiftHits108 : Bool :=
  (List.range 127).all fun t =>
    [0, 18, 36, 54, 72, 90, 108].any fun x =>
      108 ≤ (x + 127 - t) % 127

lemma checkS7EveryShiftHits108_true : checkS7EveryShiftHits108 = true := by decide

/-- **Mandatory Non-Vacuity Sharpness Mutant (`M55`):**
    Exhibits the 7-phase set `S7 = {0, 18, 36, 54, 72, 90, 108} ⊆ ZMod 127` (circular gaps
    `18, 18, 18, 18, 18, 18, 19`) and proves that NO shift `t : ZMod 127` can compress `S7 - t`
    below `108` (`≤ 107` fails universally!). -/
theorem mutant_M55_z127_k7_bound_108_sharp :
    ∃ S : Finset (ZMod 127),
      S.card = 7 ∧
      ∀ t : ZMod 127, ¬ (∀ y ∈ S.image (fun x => x - t), y.val ≤ 107) := by
  let S : Finset (ZMod 127) := {0, 18, 36, 54, 72, 90, 108}
  refine ⟨S, by decide, ?_⟩
  intro t hle
  have ht_lt : t.val < 127 := ZMod.val_lt t
  have hall := checkS7EveryShiftHits108_true
  unfold checkS7EveryShiftHits108 at hall
  have h1 := List.all_eq_true.mp hall t.val (List.mem_range.mpr ht_lt)
  rcases List.any_eq_true.mp h1 with ⟨x, hx_list, hge108⟩
  have h108 : 108 ≤ (x + 127 - t.val) % 127 := decide_eq_true_eq.mp hge108
  have hxS : (x : ZMod 127) ∈ S := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_list
    rcases hx_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hx_le := hle ((x : ZMod 127) - t) (Finset.mem_image.mpr ⟨(x : ZMod 127), hxS, rfl⟩)
  have hval_eq : ((x : ZMod 127) - t).val = (x + 127 - t.val) % 127 := by
    have hsub : (x : ZMod 127) - t = ((x + 127 - t.val : ℕ) : ZMod 127) := by
      have h127 : ((127 : ℕ) : ZMod 127) = 0 := by decide
      have hadd : (x + 127 - t.val) + t.val = x + 127 := by omega
      have hcast : ((x + 127 - t.val : ℕ) : ZMod 127) + (t.val : ZMod 127) = (x : ZMod 127) + ((127 : ℕ) : ZMod 127) := by
        rw [← Nat.cast_add, hadd, Nat.cast_add]
      rw [h127, add_zero, ZMod.natCast_zmod_val] at hcast
      linear_combination -hcast
    rw [hsub, ZMod.val_natCast]
  omega

end CircularMaxGap

#print axioms circular_max_gap_orbit_shift
#print axioms z127_sheet_shift_orbit_reduction
#print axioms z127_branchA_w7_max_phase_108
#print axioms z127_branchB_w8_max_phase_111
#print axioms z127_w16_asymmetric_7_8_cover
#print axioms mutant_M55_z127_k7_bound_108_sharp
