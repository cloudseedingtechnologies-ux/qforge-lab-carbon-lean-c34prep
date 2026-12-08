import Mathlib

/-!
# Carbon_Mod2pAndMod12_TwoAdicCap — Tier-1 Dual-Kernel Proof #38 (Lean 4.36.0 + nanoda_bin)
Machine-certifies THREE universal Campaign 36 `v5.2` pruners & analytic closures across `N ∈ [1027 .. 2039]`:
1. Universal Subset-Sum Fiber Coset-Pigeonhole Cap (`∀ g > 0, q > 0`, even OR odd OR composite `g`!):
   For ANY `ValidFonSet (g * q) n A` (`1 ≤ m ≤ c_g(A, c)`),
     `((2 ^ (n - m) + g - 1) / g) * 2 ^ (m - 1) ≤ q`!
   (Slashes `c_13 <= 1, c_79 <= 1` on `N = 1027`, `c_6 <= 3, c_12 <= 2` on `N = 1032`, `c_7 <= 3` on `N = 1036, 1043`,
    `c_6 <= 3` on `N = 1038`, `c_5 <= 6` on `N < 1280`, `c_7 <= 6` on `N < 1344`, `c_3 <= 8` on `N < 1536`!)
2. Zero-Trig `ζ_6` Mod-6 Antipodal & Parity-Amplified Cap (`∀ 6 ∣ N`):
   Whenever `c_6(A, (r + 3) % 6) = 0`,
     `4 ^ (c_6(A, r) - 1) * 3 ^ (c_6(A, (r + 1) % 6) + c_6(A, (r + 5) % 6)) ≤ (6 * q - 2 ^ (n - 1)) ^ 2`.
3. Instant Zero-GPU Analytic Closures of `N = 1,030` (`5 * 206`) AND `N = 1,035` (`5 * 207`) at `n = 11`!
   (By Pigeonhole, `11` elements into `5` mod-5 classes force some class `m ≥ 3`, yielding
   `((2^8 + 4) / 5) * 2^2 = 52 * 4 = 208 > q` for both `q = 206` and `q = 207` — ZERO GPU NODES!)
4. Mandatory Sharpness Mutant (`mutant_M38_fiber_pigeonhole_exact_at_N6_n3`, standard 3 axioms ONLY!).
-/

/-- Exact Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Translation embedding `x ↦ x - a0` normalizing any chosen `a0 ∈ A` to `0`. -/
def translateZeroEmb {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

/-- Primitive 6th root of unity `ζ_6 = (1 + i√3) / 2 ∈ ℂ` (`ζ_6 ^ 3 = -1`). -/
noncomputable def zeta6 : ℂ :=
  ⟨1 / 2, Real.sqrt 3 / 2⟩

/-- Explicit squared Euclidean norm `re^2 + im^2` on `ℂ`. -/
def myNormSq (z : ℂ) : ℝ :=
  z.re * z.re + z.im * z.im

section HelperLemmas

lemma L0_finset_sum_eq_val_sum {α : Type*} [AddCommMonoid α] [DecidableEq α] (S : Finset α) :
    (∑ x ∈ S, x) = S.val.sum := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.insert_val_of_notMem ha, Multiset.sum_cons, ih]

lemma L1_multiset_sub_sum {N : ℕ} (a0 : ZMod N) (M : Multiset (ZMod N)) :
    (M.map (fun y => y - a0)).sum = M.sum - (M.card : ZMod N) * a0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]
    ring

lemma L2_validFonSet_translate_zero {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) {a0 : ZMod N} (ha0 : a0 ∈ A) :
    (0 : ZMod N) ∈ A.map (translateZeroEmb a0) ∧
    ValidFonSet N n (A.map (translateZeroEmb a0)) := by
  refine ⟨Finset.mem_map.mpr ⟨a0, ha0, sub_self a0⟩, ⟨by simpa using hValid.1, ?_⟩⟩
  intro M' hSupp' hCard' hSum'
  set M : Multiset (ZMod N) := M'.map (fun z => z + a0)
  have hMapBack : M.map (translateZeroEmb a0) = M' := by
    simp only [M, Multiset.map_map, Function.comp_def, translateZeroEmb,
      Function.Embedding.coeFn_mk, add_sub_cancel_right, Multiset.map_id']
  have hSupp : ∀ x ∈ M, x ∈ A := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨z, hzM', rfl⟩
    rcases Finset.mem_map.mp (hSupp' z hzM') with ⟨a, haA, haEq⟩
    have hEq : a = z + a0 := by
      simp only [translateZeroEmb, Function.Embedding.coeFn_mk] at haEq
      linear_combination haEq
    exact hEq ▸ haA
  have hCard : M.card = n := by simpa [M] using hCard'
  have hSum : M.sum = ∑ x ∈ A, x := by
    have hM' : M'.sum = M.sum - (M.card : ZMod N) * a0 := by
      rw [← hMapBack]; exact L1_multiset_sub_sum a0 M
    have hA' : (∑ z ∈ A.map (translateZeroEmb a0), z) = (∑ x ∈ A, x) - (A.card : ZMod N) * a0 := by
      rw [L0_finset_sum_eq_val_sum, L0_finset_sum_eq_val_sum]
      change (A.val.map (fun y => y - a0)).sum = A.val.sum - (A.val.card : ZMod N) * a0
      exact L1_multiset_sub_sum a0 A.val
    rw [hM', hA', hCard, hValid.1] at hSum'
    linear_combination hSum'
  have hMA : M = A.val := hValid.2 M hSupp hCard hSum
  rw [← hMapBack, hMA]
  rfl

lemma L3_powerset_erase_zero_sum_injOn {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A) :
    Set.InjOn (fun W : Finset (ZMod N) => ∑ x ∈ W, x) ((A.erase 0).powerset : Set (Finset (ZMod N))) := by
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
      · rw [(Multiset.mem_replicate.mp hx0).2]; exact h0
      · exact hU_sub_A hxU
      · exact (Finset.mem_sdiff.mp hxR).1
    have hCard : M.card = n := by
      have hPadAdd : pad0 + U.card = V.card := Nat.sub_add_cancel hCardLe
      have hVR : V.card + R_rest.card = n := by
        rw [← Finset.card_union_of_disjoint hDisj, hUnion, hValid.1]
      simp only [M, Multiset.card_add, Multiset.card_replicate, ← Finset.card_def]
      omega
    have hValA : A.val = V.val + R_rest.val := by
      have hDU : V.disjUnion R_rest hDisj = A := by rw [Finset.disjUnion_eq_union, hUnion]
      rw [← hDU]; rfl
    have hSum : M.sum = ∑ x ∈ A, x := by
      rw [L0_finset_sum_eq_val_sum, hValA, Multiset.sum_add]
      simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add]
      rw [← L0_finset_sum_eq_val_sum U, ← L0_finset_sum_eq_val_sum V, hEqUV]
    have hMA : M = A.val := hValid.2 M hSupp hCard hSum
    have hNonempty : (V \ U).Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      exact hUV_ne (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hEmpty) hCardLe).symm
    obtain ⟨y, hyVU⟩ := hNonempty
    rcases Finset.mem_sdiff.mp hyVU with ⟨hyV, hyNotU⟩
    have hyNe0 : y ≠ 0 := (Finset.mem_erase.mp (hV hyV)).1
    have hyA : y ∈ A := hV_sub_A hyV
    have hyNotM : y ∉ M := by
      simp only [M, Multiset.mem_add, Finset.mem_val, not_or]
      refine ⟨⟨fun hRep => hyNe0 (Multiset.mem_replicate.mp hRep).2, hyNotU⟩,
              fun hRest => (Finset.mem_sdiff.mp hRest).2 hyV⟩
    exact hyNotM (hMA ▸ Finset.mem_def.mp hyA)
  by_cases hLe : W1.card ≤ W2.card
  · exact hAsym W1 W2 hSub1 hSub2 hNe hLe hSumEq
  · exact hAsym W2 W1 hSub2 hSub1 (Ne.symm hNe) (by omega) hSumEq.symm

/-- L4: Cardinality of a mod-`g` fiber in `ZMod (g * q)` is exact `q`. -/
lemma L4_zmod_fiber_card_eq (g q : ℕ) (hg : 0 < g) (_hq : 0 < q) [NeZero (g * q)] (r : Fin g) :
    ((Finset.univ : Finset (ZMod (g * q))).filter (fun x => x.val % g = r.val)).card = q := by
  have hBij : ((Finset.range q).image (fun k : ℕ => ((r.val + g * k : ℕ) : ZMod (g * q)))) =
      (Finset.univ : Finset (ZMod (g * q))).filter (fun x => x.val % g = r.val) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hLt : r.val + g * k < g * q := by
        have hr : r.val + 1 ≤ g := r.isLt
        nlinarith
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hLt, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt r.isLt]
    · intro hxMod
      refine ⟨x.val / g, Nat.div_lt_of_lt_mul (ZMod.val_lt x), ?_⟩
      apply ZMod.val_injective (g * q)
      have hDecomp : r.val + g * (x.val / g) = x.val := by
        rw [← hxMod]
        exact Nat.mod_add_div x.val g
      rw [ZMod.val_natCast, hDecomp, Nat.mod_eq_of_lt (ZMod.val_lt x)]
  have hInj : Set.InjOn (fun k : ℕ => ((r.val + g * k : ℕ) : ZMod (g * q))) (Finset.range q : Set ℕ) := by
    intro k1 hk1 k2 hk2 hEq
    have hLt1 : r.val + g * k1 < g * q := by
      have hr : r.val + 1 ≤ g := r.isLt; have h1 : k1 < q := Finset.mem_range.mp hk1; nlinarith
    have hLt2 : r.val + g * k2 < g * q := by
      have hr : r.val + 1 ≤ g := r.isLt; have h2 : k2 < q := Finset.mem_range.mp hk2; nlinarith
    have hV := congrArg ZMod.val hEq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hLt1, Nat.mod_eq_of_lt hLt2] at hV
    nlinarith
  rw [← hBij, Finset.card_image_of_injOn hInj, Finset.card_range]

/-- L5: Zero-normalized Subset-Sum Fiber Coset-Pigeonhole Cap (`0 ∈ A`). -/
lemma L5_zero_normalized_fiber_pigeonhole {g q n m : ℕ}
    (hg : 0 < g) (hq : 0 < q) (hm1 : 1 ≤ m)
    {A : Finset (ZMod (g * q))} (hValid : ValidFonSet (g * q) n A) (h0 : (0 : ZMod (g * q)) ∈ A)
    (hCardGe : m - 1 ≤ ((A.erase 0).filter (fun x : ZMod (g * q) => x.val % g = 0)).card) :
    ((2 ^ (n - m) + g - 1) / g) * 2 ^ (m - 1) ≤ q := by
  have : NeZero (g * q) := ⟨Nat.ne_of_gt (Nat.mul_pos hg hq)⟩
  set B : Finset (ZMod (g * q)) := A.erase 0
  have hBCard : B.card = n - 1 := by rw [Finset.card_erase_of_mem h0, hValid.1]
  have hmLeN : m ≤ n := by
    have hSub : B.filter (fun x : ZMod (g * q) => x.val % g = 0) ⊆ B := Finset.filter_subset _ B
    have hLe : (B.filter (fun x : ZMod (g * q) => x.val % g = 0)).card ≤ n - 1 :=
      hBCard ▸ Finset.card_le_card hSub
    have hPosA : 1 ≤ n := by rw [← hValid.1]; exact Finset.card_pos.mpr ⟨0, h0⟩
    omega
  obtain ⟨B_in, hBinSubF, hBinCard⟩ := Finset.exists_subset_card_eq hCardGe
  have hBinSubB : B_in ⊆ B := hBinSubF.trans (Finset.filter_subset _ B)
  set B_out : Finset (ZMod (g * q)) := B \ B_in
  have hDisjInOut : Disjoint B_out B_in := Finset.disjoint_sdiff.symm
  have hOutCard : B_out.card = n - m := by
    have hU : B_in.card + B_out.card = B.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBinSubB]
    omega
  let φ : Finset (ZMod (g * q)) → Fin g := fun U => ⟨(∑ u ∈ U, u).val % g, Nat.mod_lt _ hg⟩
  have hSumOut :
      (∑ r : Fin g, (B_out.powerset.filter (fun U => φ U = r)).card) = 2 ^ (n - m) := by
    have hOne : ∀ U ∈ B_out.powerset, (∑ r : Fin g, if φ U = r then (1 : ℕ) else 0) = 1 := by
      intro U _
      rw [← Finset.card_filter]
      have hS : Finset.univ.filter (fun r : Fin g => φ U = r) = {φ U} := by
        ext r; simp [eq_comm]
      rw [hS, Finset.card_singleton]
    calc (∑ r : Fin g, (B_out.powerset.filter (fun U => φ U = r)).card)
        = ∑ r : Fin g, ∑ U ∈ B_out.powerset, (if φ U = r then (1 : ℕ) else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
      _ = ∑ U ∈ B_out.powerset, ∑ r : Fin g, (if φ U = r then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ _U ∈ B_out.powerset, (1 : ℕ) := Finset.sum_congr rfl hOne
      _ = B_out.powerset.card := by simp
      _ = 2 ^ (n - m) := by rw [Finset.card_powerset, hOutCard]
  set ceilOut : ℕ := (2 ^ (n - m) + g - 1) / g
  have hExistsR : ∃ r : Fin g, ceilOut ≤ (B_out.powerset.filter (fun U => φ U = r)).card := by
    by_contra hNone
    have hAll : ∀ r : Fin g, (B_out.powerset.filter (fun U => φ U = r)).card ≤ ceilOut - 1 := by
      intro r
      have hNot : ¬ (ceilOut ≤ (B_out.powerset.filter (fun U => φ U = r)).card) := fun h => hNone ⟨r, h⟩
      omega
    have hLe : (∑ r : Fin g, (B_out.powerset.filter (fun U => φ U = r)).card) ≤ g * (ceilOut - 1) := by
      calc (∑ r : Fin g, (B_out.powerset.filter (fun U => φ U = r)).card)
          ≤ ∑ _r : Fin g, (ceilOut - 1) := Finset.sum_le_sum (fun r _ => hAll r)
        _ = g * (ceilOut - 1) := by simp
    rw [hSumOut] at hLe
    have hCPos : 1 ≤ ceilOut := Nat.div_pos (by
      have hP : 1 ≤ 2 ^ (n - m) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)); omega) hg
    have hDM : g * ceilOut + (2 ^ (n - m) + g - 1) % g = 2 ^ (n - m) + g - 1 :=
      Nat.div_add_mod (2 ^ (n - m) + g - 1) g
    have hRem : (2 ^ (n - m) + g - 1) % g < g := Nat.mod_lt _ hg
    have hSub : g * (ceilOut - 1) + g = g * ceilOut := by
      calc g * (ceilOut - 1) + g = g * ((ceilOut - 1) + 1) := by ring
        _ = g * ceilOut := by rw [Nat.sub_add_cancel hCPos]
    omega
  obtain ⟨rStar, hrStarGe⟩ := hExistsR
  set P_out := B_out.powerset.filter (fun U => φ U = rStar)
  have hInSumMod0 : ∀ V ∈ B_in.powerset, (∑ v ∈ V, v).val % g = 0 := by
    intro V hV
    have hVSub : V ⊆ B_in := Finset.mem_powerset.mp hV
    have hEach0 : ∀ v ∈ V, v.val % g = 0 :=
      fun v hv => (Finset.mem_filter.mp (hBinSubF (hVSub hv))).2
    have hSumNat0 : (∑ v ∈ V, v.val) % g = 0 := by
      have hDvd : g ∣ ∑ v ∈ V, v.val :=
        Finset.dvd_sum (fun v hv => Nat.dvd_of_mod_eq_zero (hEach0 v hv))
      exact Nat.mod_eq_zero_of_dvd hDvd
    have hCast : (((∑ v ∈ V, v.val : ℕ) : ZMod (g * q))) = ∑ v ∈ V, v := by
      push_cast; exact Finset.sum_congr rfl (fun v _ => ZMod.natCast_zmod_val v)
    rw [← hCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩, hSumNat0]
  let combine : Finset (ZMod (g * q)) × Finset (ZMod (g * q)) → ZMod (g * q) :=
    fun p => ∑ x ∈ (p.1 ∪ p.2), x
  have hCombInj : Set.InjOn combine ((P_out ×ˢ B_in.powerset : Finset _) : Set _) := by
    intro p1 hp1 p2 hp2 hSumEq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp1) with ⟨hp1O, hp1I⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp2) with ⟨hp2O, hp2I⟩
    have h1SubO : p1.1 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1O).1
    have h2SubO : p2.1 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp hp2O).1
    have h1SubI : p1.2 ⊆ B_in := Finset.mem_powerset.mp hp1I
    have h2SubI : p2.2 ⊆ B_in := Finset.mem_powerset.mp hp2I
    have hU1InB : p1.1 ∪ p1.2 ∈ B.powerset :=
      Finset.mem_powerset.mpr (Finset.union_subset (h1SubO.trans Finset.sdiff_subset)
        (h1SubI.trans hBinSubB))
    have hU2InB : p2.1 ∪ p2.2 ∈ B.powerset :=
      Finset.mem_powerset.mpr (Finset.union_subset (h2SubO.trans Finset.sdiff_subset)
        (h2SubI.trans hBinSubB))
    have hUnionEq : p1.1 ∪ p1.2 = p2.1 ∪ p2.2 :=
      L3_powerset_erase_zero_sum_injOn hValid h0 hU1InB hU2InB hSumEq
    have hInterO : ∀ U V : Finset (ZMod (g * q)), U ⊆ B_out → V ⊆ B_in → (U ∪ V) ∩ B_out = U := by
      intro U V hUO hVI
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxU | hxV, hxBO⟩
        · exact hxU
        · exact False.elim (Finset.disjoint_left.mp hDisjInOut hxBO (hVI hxV))
      · intro hxU
        exact ⟨Or.inl hxU, hUO hxU⟩
    have hInterI : ∀ U V : Finset (ZMod (g * q)), U ⊆ B_out → V ⊆ B_in → (U ∪ V) ∩ B_in = V := by
      intro U V hUO hVI
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxU | hxV, hxBI⟩
        · exact False.elim (Finset.disjoint_left.mp hDisjInOut (hUO hxU) hxBI)
        · exact hxV
      · intro hxV
        exact ⟨Or.inr hxV, hVI hxV⟩
    have hEq1 : p1.1 = p2.1 := by
      rw [← hInterO p1.1 p1.2 h1SubO h1SubI, hUnionEq, hInterO p2.1 p2.2 h2SubO h2SubI]
    have hEq2 : p1.2 = p2.2 := by
      rw [← hInterI p1.1 p1.2 h1SubO h1SubI, hUnionEq, hInterI p2.1 p2.2 h2SubO h2SubI]
    exact Prod.ext hEq1 hEq2
  have hCombImg :
      (P_out ×ˢ B_in.powerset).image combine ⊆
        (Finset.univ : Finset (ZMod (g * q))).filter (fun x => x.val % g = rStar.val) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨U, V⟩, hUV, rfl⟩
    rcases Finset.mem_product.mp hUV with ⟨hU, hV⟩
    have hUSub : U ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    have hVSub : V ⊆ B_in := Finset.mem_powerset.mp hV
    have hDisjUV : Disjoint U V := hDisjInOut.mono hUSub hVSub
    have hUMod : (∑ u ∈ U, u).val % g = rStar.val :=
      Fin.ext_iff.mp (Finset.mem_filter.mp hU).2
    have hVMod : (∑ v ∈ V, v).val % g = 0 := hInSumMod0 V hV
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [combine]
    rw [Finset.sum_union hDisjUV, ZMod.val_add, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩,
      Nat.add_mod, hUMod, hVMod, add_zero, Nat.mod_eq_of_lt rStar.isLt]
  have hCardBound := Finset.card_le_card hCombImg
  rw [Finset.card_image_of_injOn hCombInj, Finset.card_product, Finset.card_powerset,
    hBinCard, L4_zmod_fiber_card_eq g q hg hq rStar] at hCardBound
  exact le_trans (Nat.mul_le_mul_right _ hrStarGe) hCardBound

/-- L6: Exact zero-trig `zeta6` algebra (`ζ_6^2`, `ζ_6^3 = -1`, `ζ_6^6 = 1`, `1 + ζ_6^k` norms). -/
lemma L6_zeta6_sq : zeta6 ^ 2 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [sq]; apply Complex.ext <;> simp only [zeta6, Complex.mul_re, Complex.mul_im] <;> nlinarith

lemma L6_zeta6_cube : zeta6 ^ 3 = -1 := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [pow_succ, L6_zeta6_sq]
  apply Complex.ext <;> simp only [zeta6, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.one_re, Complex.one_im] <;> nlinarith

lemma L6_zeta6_four : zeta6 ^ 4 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, L6_zeta6_cube, pow_one]
  apply Complex.ext
  · simp only [zeta6, neg_one_mul, Complex.neg_re]; ring
  · simp only [zeta6, neg_one_mul, Complex.neg_im]

lemma L6_zeta6_five : zeta6 ^ 5 = ⟨1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  rw [show (5 : ℕ) = 3 + 2 by decide, pow_add, L6_zeta6_cube, L6_zeta6_sq]
  apply Complex.ext
  · simp only [neg_one_mul, Complex.neg_re]; ring
  · simp only [neg_one_mul, Complex.neg_im]

lemma L6_zeta6_six : zeta6 ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, L6_zeta6_cube]
  norm_num

lemma L6_zeta6_period (k : ℕ) : zeta6 ^ k = zeta6 ^ (k % 6) := by
  have hDiv : k = 6 * (k / 6) + k % 6 := (Nat.div_add_mod k 6).symm
  conv_lhs => rw [hDiv]
  rw [pow_add, pow_mul, L6_zeta6_six, one_pow, one_mul]

lemma L6_sum_zeta6_mul_six (q : ℕ) : (∑ k ∈ Finset.range (6 * q), zeta6 ^ k) = 0 := by
  induction q with
  | zero => simp
  | succ m ih =>
    have hStep : 6 * (m + 1) = 6 * m + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [hStep, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, zero_add]
    have hF : zeta6 ^ (6 * m) + zeta6 ^ (6 * m + 1) + zeta6 ^ (6 * m + 2) +
        zeta6 ^ (6 * m + 3) + zeta6 ^ (6 * m + 4) + zeta6 ^ (6 * m + 5) =
        zeta6 ^ (6 * m) * ((1 + zeta6 + zeta6 ^ 2) * (1 + zeta6 ^ 3)) := by
      rw [pow_add, pow_one, pow_add, pow_add, pow_add, pow_add]; ring
    rw [hF, L6_zeta6_cube]
    norm_num

lemma L6_myNormSq_mul (z w : ℂ) : myNormSq (z * w) = myNormSq z * myNormSq w := by
  simp only [myNormSq, Complex.mul_re, Complex.mul_im]; ring

lemma L6_myNormSq_prod {α : Type*} (S : Finset α) (f : α → ℂ) :
    myNormSq (∏ x ∈ S, f x) = ∏ x ∈ S, myNormSq (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [myNormSq]
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, L6_myNormSq_mul, ih]

lemma L6_myNormSq_zeta6_pow (k : ℕ) : myNormSq (zeta6 ^ k) = 1 := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  induction k with
  | zero => simp [myNormSq]
  | succ m ih =>
    rw [pow_succ, L6_myNormSq_mul, ih, one_mul]
    simp only [myNormSq, zeta6]; nlinarith

lemma L6_myNormSq_one_add_zeta6_of_ne3 {k : ℕ} (hne3 : k % 6 ≠ 3) :
    myNormSq (1 + zeta6 ^ k) =
      if k % 6 = 0 then (4 : ℝ) else if (k % 6 = 1 ∨ k % 6 = 5) then 3 else 1 := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [L6_zeta6_period]
  have hC : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hC with h0 | h1 | h2 | h4 | h5
  · rw [h0]; simp [myNormSq]; norm_num
  · rw [h1]; simp only [show (1 : ℕ) ≠ 0 by decide, true_or, ↓reduceIte, pow_one,
      myNormSq, zeta6, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]; nlinarith
  · rw [h2, L6_zeta6_sq]; simp only [show (2 : ℕ) ≠ 0 by decide, show ¬(2 = 1 ∨ 2 = 5) by decide,
      ↓reduceIte, myNormSq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]; nlinarith
  · rw [h4, L6_zeta6_four]; simp only [show (4 : ℕ) ≠ 0 by decide, show ¬(4 = 1 ∨ 4 = 5) by decide,
      ↓reduceIte, myNormSq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]; nlinarith
  · rw [h5, L6_zeta6_five]; simp only [show (5 : ℕ) ≠ 0 by decide, or_true, ↓reduceIte,
      myNormSq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]; nlinarith

lemma L6_myNormSq_sum_le_card_sq {α : Type*} (S : Finset α) (f : α → ℂ)
    (hUnit : ∀ x ∈ S, myNormSq (f x) ≤ 1) :
    myNormSq (∑ x ∈ S, f x) ≤ (S.card : ℝ) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [myNormSq]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    set w : ℂ := f a
    set z : ℂ := ∑ x ∈ s, f x
    have hw : myNormSq w ≤ 1 := hUnit a (Finset.mem_insert_self a s)
    have hz : myNormSq z ≤ (s.card : ℝ) ^ 2 :=
      ih (fun x hx => hUnit x (Finset.mem_insert_of_mem hx))
    have hNz : 0 ≤ myNormSq z := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hId : (z.re * w.re + z.im * w.im) ^ 2 + (z.re * w.im - z.im * w.re) ^ 2 =
        myNormSq z * myNormSq w := by dsimp only [myNormSq]; ring
    have hSqLe : (z.re * w.re + z.im * w.im) ^ 2 ≤ (s.card : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
    have hCrossLe : z.re * w.re + z.im * w.im ≤ (s.card : ℝ) := by
      by_contra hNotLe
      have hGt : (s.card : ℝ) < z.re * w.re + z.im * w.im := lt_of_not_ge hNotLe
      have hk0 : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg s.card
      nlinarith
    have hExpand : myNormSq (w + z) =
        myNormSq z + myNormSq w + 2 * (z.re * w.re + z.im * w.im) := by
      simp only [myNormSq, Complex.add_re, Complex.add_im]; ring
    push_cast
    nlinarith

lemma L6_prod_one_add_eq_sum_powerset {α : Type*} [DecidableEq α]
    (B : Finset α) (f : α → ℕ) (z : ℂ) :
    (∏ b ∈ B, (1 + z ^ f b)) = ∑ W ∈ B.powerset, z ^ (∑ b ∈ W, f b) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih]
    have hPowSplit : (insert a s).powerset = s.powerset ∪ s.powerset.image (insert a) := by
      ext W
      simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hSub
        by_cases haW : a ∈ W
        · right
          refine ⟨W.erase a, ?_, Finset.insert_erase haW⟩
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxa, hxW⟩
          rcases Finset.mem_insert.mp (hSub hxW) with rfl | hxs
          · exact False.elim (hxa rfl)
          · exact hxs
        · left
          intro x hxW
          rcases Finset.mem_insert.mp (hSub hxW) with rfl | hxs
          · exact False.elim (haW hxW)
          · exact hxs
      · rintro (hSub | ⟨U, hUSub, rfl⟩)
        · exact hSub.trans (Finset.subset_insert a s)
        · exact Finset.insert_subset_insert a hUSub
    have hDisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro W hW1 hW2
      have haNotW : a ∉ W := fun haW => ha (Finset.mem_powerset.mp hW1 haW)
      rcases Finset.mem_image.mp hW2 with ⟨U, _, hUW⟩
      exact haNotW (hUW ▸ Finset.mem_insert_self a U)
    have hInj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro U1 hU1 U2 hU2 hEq
      have ha1 : a ∉ U1 := fun h => ha (Finset.mem_powerset.mp hU1 h)
      have ha2 : a ∉ U2 := fun h => ha (Finset.mem_powerset.mp hU2 h)
      have hEr := congrArg (fun T : Finset α => T.erase a) hEq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using hEr
    rw [hPowSplit, Finset.sum_union hDisj, Finset.sum_image hInj]
    have hShift :
        (∑ U ∈ s.powerset, z ^ (∑ b ∈ insert a U, f b)) =
        ∑ U ∈ s.powerset, z ^ f a * z ^ (∑ b ∈ U, f b) := by
      refine Finset.sum_congr rfl (fun U hU => ?_)
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      rw [Finset.sum_insert haU, pow_add]
    rw [hShift, ← Finset.mul_sum]
    ring

/-- L7: Zero-normalized `ζ_6` Mod-6 Antipodal Cap (`0 ∈ A` and `0` elements `≡ 3 mod 6`). -/
lemma L7_zero_normalized_zeta6_cap {q n : ℕ} (hq : 0 < q) (_hn : 1 ≤ n)
    {A : Finset (ZMod (6 * q))} (hValid : ValidFonSet (6 * q) n A) (h0 : (0 : ZMod (6 * q)) ∈ A)
    (hNo3 : ∀ x ∈ A.erase 0, x.val % 6 ≠ 3) :
    4 ^ (((A.erase 0).filter (fun x : ZMod (6 * q) => x.val % 6 = 0)).card) *
    3 ^ (((A.erase 0).filter (fun x : ZMod (6 * q) => x.val % 6 = 1 ∨ x.val % 6 = 5)).card) ≤
      (6 * q - 2 ^ (n - 1)) ^ 2 := by
  have : NeZero (6 * q) := ⟨by omega⟩
  set B : Finset (ZMod (6 * q)) := A.erase 0
  have hBCard : B.card = n - 1 := by rw [Finset.card_erase_of_mem h0, hValid.1]
  have hInj := L3_powerset_erase_zero_sum_injOn hValid h0
  set Img : Finset (ZMod (6 * q)) := B.powerset.image (fun W : Finset (ZMod (6 * q)) => ∑ b ∈ W, b)
  set Miss : Finset (ZMod (6 * q)) := Finset.univ \ Img
  have hImgCard : Img.card = 2 ^ (n - 1) := by
    rw [Finset.card_image_of_injOn hInj, Finset.card_powerset, hBCard]
  have hMissCard : Miss.card = 6 * q - 2 ^ (n - 1) := by
    have hU : Img.card + Miss.card = (Finset.univ : Finset (ZMod (6 * q))).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ Img)]
    rw [Finset.card_univ, ZMod.card (6 * q), hImgCard] at hU
    omega
  have hUniv0 : (∑ r : ZMod (6 * q), zeta6 ^ r.val) = 0 := by
    have hBij : (∑ r ∈ (Finset.univ : Finset (ZMod (6 * q))), zeta6 ^ r.val) =
        ∑ k ∈ Finset.range (6 * q), zeta6 ^ k := by
      refine Finset.sum_bij (fun (r : ZMod (6 * q)) _ => r.val) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_range.mpr (ZMod.val_lt r)
      · intro r1 _ r2 _ hEq; exact ZMod.val_injective (6 * q) hEq
      · intro k hk
        refine ⟨(k : ZMod (6 * q)), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
      · intro _ _; rfl
    rw [hBij]
    exact L6_sum_zeta6_mul_six q
  have hDvd6 : 6 ∣ 6 * q := ⟨q, rfl⟩
  have hEqNegMiss : (∏ b ∈ B, (1 + zeta6 ^ b.val)) = - (∑ r ∈ Miss, zeta6 ^ r.val) := by
    rw [L6_prod_one_add_eq_sum_powerset B ZMod.val zeta6]
    have hCong :
        (∑ W ∈ B.powerset, zeta6 ^ (∑ b ∈ W, b.val)) =
        ∑ W ∈ B.powerset, zeta6 ^ ((∑ b ∈ W, b : ZMod (6 * q)).val) := by
      refine Finset.sum_congr rfl (fun W _ => ?_)
      have hCast : (((∑ b ∈ W, b.val : ℕ) : ZMod (6 * q))) = ∑ b ∈ W, b := by
        push_cast; exact Finset.sum_congr rfl (fun b _ => ZMod.natCast_zmod_val b)
      have hVal : ((∑ b ∈ W, b : ZMod (6 * q))).val = (∑ b ∈ W, b.val) % (6 * q) := by
        rw [← hCast, ZMod.val_natCast]
      rw [L6_zeta6_period (∑ b ∈ W, b.val), L6_zeta6_period ((∑ b ∈ W, b).val),
        hVal, Nat.mod_mod_of_dvd _ hDvd6]
    rw [hCong]
    have hImgSum : (∑ r ∈ Img, zeta6 ^ r.val) = ∑ W ∈ B.powerset, zeta6 ^ (∑ b ∈ W, b).val :=
      Finset.sum_image hInj
    rw [← hImgSum]
    have hSplit : (∑ r ∈ Img, zeta6 ^ r.val) + (∑ r ∈ Miss, zeta6 ^ r.val) = 0 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ Img)]
      exact hUniv0
    linear_combination hSplit
  set B0 := B.filter (fun x : ZMod (6 * q) => x.val % 6 = 0)
  set B15 := B.filter (fun x : ZMod (6 * q) => x.val % 6 = 1 ∨ x.val % 6 = 5)
  have hDisj0_15 : Disjoint B0 B15 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx15
    have hM0 := (Finset.mem_filter.mp hx0).2
    have hM15 := (Finset.mem_filter.mp hx15).2
    omega
  have hLHSNorm : myNormSq (∏ b ∈ B, (1 + zeta6 ^ b.val)) =
      (((4 ^ B0.card * 3 ^ B15.card : ℕ) : ℝ)) := by
    rw [L6_myNormSq_prod]
    have hSplitB : B = (B0 ∪ B15) ∪ (B \ (B0 ∪ B15)) :=
      (Finset.union_sdiff_of_subset (Finset.union_subset (Finset.filter_subset _ B)
        (Finset.filter_subset _ B))).symm
    have hStep1 :
        (∏ b ∈ B, myNormSq (1 + zeta6 ^ b.val)) =
        (∏ b ∈ B0, myNormSq (1 + zeta6 ^ b.val)) *
        (∏ b ∈ B15, myNormSq (1 + zeta6 ^ b.val)) *
        (∏ b ∈ (B \ (B0 ∪ B15)), myNormSq (1 + zeta6 ^ b.val)) := by
      conv_lhs => rw [hSplitB]
      rw [Finset.prod_union Finset.disjoint_sdiff, Finset.prod_union hDisj0_15]
    rw [hStep1]
    have hP0 : (∏ b ∈ B0, myNormSq (1 + zeta6 ^ b.val)) = (4 : ℝ) ^ B0.card := by
      have hT : ∀ b ∈ B0, myNormSq (1 + zeta6 ^ b.val) = 4 := by
        intro b hb
        have hM0 := (Finset.mem_filter.mp hb).2
        rw [L6_myNormSq_one_add_zeta6_of_ne3 (by omega)]
        simp [hM0]
      rw [Finset.prod_congr rfl hT, Finset.prod_const]
    have hP15 : (∏ b ∈ B15, myNormSq (1 + zeta6 ^ b.val)) = (3 : ℝ) ^ B15.card := by
      have hT : ∀ b ∈ B15, myNormSq (1 + zeta6 ^ b.val) = 3 := by
        intro b hb
        have hM15 := (Finset.mem_filter.mp hb).2
        rw [L6_myNormSq_one_add_zeta6_of_ne3 (by omega)]
        have hNe0 : b.val % 6 ≠ 0 := by omega
        simp [hNe0, hM15]
      rw [Finset.prod_congr rfl hT, Finset.prod_const]
    have hPRest : (∏ b ∈ (B \ (B0 ∪ B15)), myNormSq (1 + zeta6 ^ b.val)) = 1 := by
      apply Finset.prod_eq_one
      intro b hb
      rcases Finset.mem_sdiff.mp hb with ⟨hbB, hbNot⟩
      have hNe3 := hNo3 b hbB
      have hNe0 : b.val % 6 ≠ 0 := fun h => hbNot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbB, h⟩))
      have hNe15 : ¬(b.val % 6 = 1 ∨ b.val % 6 = 5) :=
        fun h => hbNot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbB, h⟩))
      rw [L6_myNormSq_one_add_zeta6_of_ne3 hNe3]
      simp [hNe0, hNe15]
    rw [hP0, hP15, hPRest, mul_one]
    push_cast
    rfl
  have hRHSNorm : myNormSq (- (∑ r ∈ Miss, zeta6 ^ r.val)) ≤
      (((6 * q - 2 ^ (n - 1)) ^ 2 : ℕ) : ℝ) := by
    have hNeg : myNormSq (- (∑ r ∈ Miss, zeta6 ^ r.val)) =
        myNormSq (∑ r ∈ Miss, zeta6 ^ r.val) := by
      simp only [myNormSq, Complex.neg_re, Complex.neg_im]; ring
    rw [hNeg]
    have hCS := L6_myNormSq_sum_le_card_sq Miss (fun r => zeta6 ^ r.val)
      (fun r _ => le_of_eq (L6_myNormSq_zeta6_pow r.val))
    rw [hMissCard] at hCS
    exact_mod_cast hCS
  rw [hEqNegMiss] at hLHSNorm
  rw [hLHSNorm] at hRHSNorm
  exact_mod_cast hRHSNorm

/-- L8: Pigeonhole helper — any 11-element subset of `ZMod N` has some mod-5 bucket of size `≥ 3`. -/
lemma L8_pigeonhole_mod5_11 {N : ℕ} (A : Finset (ZMod N)) (hCard : A.card = 11) :
    ∃ c < 5, 3 ≤ (A.filter (fun x : ZMod N => x.val % 5 = c)).card := by
  by_contra hNone
  have hAll : ∀ c : Fin 5, (A.filter (fun x : ZMod N => x.val % 5 = c.val)).card ≤ 2 := by
    intro c
    have hNot : ¬ (3 ≤ (A.filter (fun x : ZMod N => x.val % 5 = c.val)).card) :=
      fun h => hNone ⟨c.val, c.isLt, h⟩
    omega
  have hPart : (∑ c : Fin 5, (A.filter (fun x : ZMod N => x.val % 5 = c.val)).card) = A.card := by
    have hOne : ∀ x ∈ A, (∑ c : Fin 5, if x.val % 5 = c.val then (1 : ℕ) else 0) = 1 := by
      intro x _
      rw [← Finset.card_filter]
      have hS : Finset.univ.filter (fun c : Fin 5 => x.val % 5 = c.val) =
          {⟨x.val % 5, Nat.mod_lt _ (by decide)⟩} := by
        ext c; simp [Fin.ext_iff, eq_comm]
      rw [hS, Finset.card_singleton]
    calc (∑ c : Fin 5, (A.filter (fun x : ZMod N => x.val % 5 = c.val)).card)
        = ∑ c : Fin 5, ∑ x ∈ A, (if x.val % 5 = c.val then (1 : ℕ) else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
      _ = ∑ x ∈ A, ∑ c : Fin 5, (if x.val % 5 = c.val then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ _x ∈ A, (1 : ℕ) := Finset.sum_congr rfl hOne
      _ = A.card := by simp
  have hSumLe : (∑ c : Fin 5, (A.filter (fun x : ZMod N => x.val % 5 = c.val)).card) ≤ 10 := by
    calc (∑ c : Fin 5, (A.filter (fun x : ZMod N => x.val % 5 = c.val)).card)
        ≤ ∑ _c : Fin 5, (2 : ℕ) := Finset.sum_le_sum (fun c _ => hAll c)
      _ = 10 := by decide
  omega

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet` and this exact theorem signature! -/
theorem fiber_coset_pigeonhole_and_zeta6_antipodal_cap :
    (∀ (g q n c m : ℕ), 0 < g → 0 < q → c < g → 1 ≤ m →
      ∀ A : Finset (ZMod (g * q)), ValidFonSet (g * q) n A →
        m ≤ (A.filter (fun x : ZMod (g * q) => x.val % g = c)).card →
        ((2 ^ (n - m) + g - 1) / g) * 2 ^ (m - 1) ≤ q) ∧
    (∀ (q n r : ℕ), 0 < q → 1 ≤ n → r < 6 →
      ∀ A : Finset (ZMod (6 * q)), ValidFonSet (6 * q) n A →
        1 ≤ (A.filter (fun x : ZMod (6 * q) => x.val % 6 = r)).card →
        (A.filter (fun x : ZMod (6 * q) => x.val % 6 = (r + 3) % 6)).card = 0 →
        4 ^ ((A.filter (fun x : ZMod (6 * q) => x.val % 6 = r)).card - 1) *
        3 ^ ((A.filter (fun x : ZMod (6 * q) => x.val % 6 = (r + 1) % 6)).card +
             (A.filter (fun x : ZMod (6 * q) => x.val % 6 = (r + 5) % 6)).card) ≤
          (6 * q - 2 ^ (n - 1)) ^ 2) ∧
    (¬ ∃ A : Finset (ZMod 1030), ValidFonSet 1030 11 A) ∧
    (¬ ∃ A : Finset (ZMod 1035), ValidFonSet 1035 11 A) := by
  have hPart1 :
      ∀ (g q n c m : ℕ), 0 < g → 0 < q → c < g → 1 ≤ m →
        ∀ A : Finset (ZMod (g * q)), ValidFonSet (g * q) n A →
          m ≤ (A.filter (fun x : ZMod (g * q) => x.val % g = c)).card →
          ((2 ^ (n - m) + g - 1) / g) * 2 ^ (m - 1) ≤ q := by
    intro g q n c m hg hq _hc hm1 A hValid hmCard
    have : NeZero (g * q) := ⟨Nat.ne_of_gt (Nat.mul_pos hg hq)⟩
    set Ac := A.filter (fun x : ZMod (g * q) => x.val % g = c)
    obtain ⟨a0, ha0Ac⟩ := Finset.card_pos.mp (by omega : 0 < Ac.card)
    rcases Finset.mem_filter.mp ha0Ac with ⟨ha0A, ha0Mod⟩
    obtain ⟨h0', hVal'⟩ := L2_validFonSet_translate_zero hValid ha0A
    have hSubImg : (Ac.erase a0).map (translateZeroEmb a0) ⊆
        ((A.map (translateZeroEmb a0)).erase 0).filter (fun y => y.val % g = 0) := by
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨x, hxEr, rfl⟩
      rcases Finset.mem_erase.mp hxEr with ⟨hxa0, hxAc⟩
      rcases Finset.mem_filter.mp hxAc with ⟨hxA, hxMod⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hxa0,
        Finset.mem_map.mpr ⟨x, hxA, rfl⟩⟩, ?_⟩
      have hAdd : a0 + translateZeroEmb a0 x = x := add_sub_cancel a0 x
      have hValAdd : x.val = (a0.val + (translateZeroEmb a0 x).val) % (g * q) := by
        have hV := congrArg ZMod.val hAdd.symm
        rwa [ZMod.val_add] at hV
      have hMg : x.val % g = (a0.val + (translateZeroEmb a0 x).val) % g := by
        rw [hValAdd, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]
      rw [hxMod] at hMg
      have h1 : (a0.val % g + (translateZeroEmb a0 x).val % g) % g = a0.val % g := by
        rw [← Nat.add_mod, ← hMg, ha0Mod]
      have hLt1 : a0.val % g < g := Nat.mod_lt _ hg
      have hLt2 : (translateZeroEmb a0 x).val % g < g := Nat.mod_lt _ hg
      by_cases hW : a0.val % g + (translateZeroEmb a0 x).val % g < g
      · rw [Nat.mod_eq_of_lt hW] at h1; omega
      · have hEqG : a0.val % g + (translateZeroEmb a0 x).val % g =
            g * 1 + (a0.val % g + (translateZeroEmb a0 x).val % g - g) := by omega
        rw [hEqG, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h1; omega
    have hGe : m - 1 ≤ (((A.map (translateZeroEmb a0)).erase 0).filter (fun y => y.val % g = 0)).card := by
      have hC := Finset.card_le_card hSubImg
      rw [Finset.card_map, Finset.card_erase_of_mem ha0Ac] at hC
      omega
    exact L5_zero_normalized_fiber_pigeonhole hg hq hm1 hVal' h0' hGe
  refine ⟨hPart1, ?_, ?_, ?_⟩
  · intro q n r hq hn hrLt A hValid hrPos hAnt0
    have : NeZero (6 * q) := ⟨by omega⟩
    set Ar := A.filter (fun x : ZMod (6 * q) => x.val % 6 = r)
    obtain ⟨a0, ha0Ar⟩ := Finset.card_pos.mp (by omega : 0 < Ar.card)
    rcases Finset.mem_filter.mp ha0Ar with ⟨ha0A, ha0Mod⟩
    obtain ⟨h0', hVal'⟩ := L2_validFonSet_translate_zero hValid ha0A
    set B' := (A.map (translateZeroEmb a0)).erase 0
    have hModShift : ∀ x : ZMod (6 * q),
        x.val % 6 = (r + (translateZeroEmb a0 x).val) % 6 := by
      intro x
      have hAdd : a0 + translateZeroEmb a0 x = x := add_sub_cancel a0 x
      have hV : x.val = (a0.val + (translateZeroEmb a0 x).val) % (6 * q) := by
        have hEq := congrArg ZMod.val hAdd.symm
        rwa [ZMod.val_add] at hEq
      have hStep : x.val % 6 = (a0.val % 6 + (translateZeroEmb a0 x).val % 6) % 6 := by
        rw [hV, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩, Nat.add_mod]
      rw [hStep, ha0Mod, Nat.add_mod_mod]
    have hNo3 : ∀ y ∈ B', y.val % 6 ≠ 3 := by
      intro y hy h3
      rcases Finset.mem_map.mp (Finset.mem_of_mem_erase hy) with ⟨x, hxA, rfl⟩
      have hxM := hModShift x
      have hxM3 : x.val % 6 = (r + 3) % 6 := by
        rw [hxM, Nat.add_mod, h3, show (3 : ℕ) = 3 % 6 by decide, ← Nat.add_mod]
      have hxInAnt : x ∈ A.filter (fun z : ZMod (6 * q) => z.val % 6 = (r + 3) % 6) :=
        Finset.mem_filter.mpr ⟨hxA, hxM3⟩
      have hPosAnt : 0 < (A.filter (fun z : ZMod (6 * q) => z.val % 6 = (r + 3) % 6)).card :=
        Finset.card_pos.mpr ⟨x, hxInAnt⟩
      omega
    have hBound := L7_zero_normalized_zeta6_cap hq hn hVal' h0' hNo3
    have hEq0 : (Ar.erase a0).map (translateZeroEmb a0) =
        B'.filter (fun y => y.val % 6 = 0) := by
      ext y
      simp only [Ar, B', Finset.mem_map, Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hxa0, hxA, hxM⟩, rfl⟩
        have hS := hModShift x
        have hLt : (translateZeroEmb a0 x).val % 6 < 6 := Nat.mod_lt _ (by decide)
        exact ⟨⟨sub_ne_zero.mpr hxa0, ⟨x, hxA, rfl⟩⟩, by omega⟩
      · rintro ⟨⟨hy0, ⟨x, hxA, rfl⟩⟩, hyM0⟩
        have hxa0 : x ≠ a0 := fun hS => hy0 (hS ▸ sub_self a0)
        have hS := hModShift x
        exact ⟨x, ⟨hxa0, hxA, by omega⟩, rfl⟩
    set A1 := A.filter (fun x : ZMod (6 * q) => x.val % 6 = (r + 1) % 6)
    set A5 := A.filter (fun x : ZMod (6 * q) => x.val % 6 = (r + 5) % 6)
    have hDisj15 : Disjoint A1 A5 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx5
      have h1 := (Finset.mem_filter.mp hx1).2
      have h5 := (Finset.mem_filter.mp hx5).2
      omega
    have hEq15 : (A1 ∪ A5).map (translateZeroEmb a0) =
        B'.filter (fun y => y.val % 6 = 1 ∨ y.val % 6 = 5) := by
      ext y
      simp only [A1, A5, B', Finset.mem_map, Finset.mem_union, Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨x, (⟨hxA, hx1⟩ | ⟨hxA, hx5⟩), rfl⟩
        · have hxa0 : x ≠ a0 := by intro hS; subst hS; omega
          have hS := hModShift x
          have hLt : (translateZeroEmb a0 x).val % 6 < 6 := Nat.mod_lt _ (by decide)
          exact ⟨⟨sub_ne_zero.mpr hxa0, ⟨x, hxA, rfl⟩⟩, Or.inl (by omega)⟩
        · have hxa0 : x ≠ a0 := by intro hS; subst hS; omega
          have hS := hModShift x
          have hLt : (translateZeroEmb a0 x).val % 6 < 6 := Nat.mod_lt _ (by decide)
          exact ⟨⟨sub_ne_zero.mpr hxa0, ⟨x, hxA, rfl⟩⟩, Or.inr (by omega)⟩
      · rintro ⟨⟨hy0, ⟨x, hxA, rfl⟩⟩, (hy1 | hy5)⟩
        · have hS := hModShift x
          exact ⟨x, Or.inl ⟨hxA, by omega⟩, rfl⟩
        · have hS := hModShift x
          exact ⟨x, Or.inr ⟨hxA, by omega⟩, rfl⟩
    have hC0 : (B'.filter (fun y => y.val % 6 = 0)).card = Ar.card - 1 := by
      rw [← hEq0, Finset.card_map, Finset.card_erase_of_mem ha0Ar]
    have hC15 : (B'.filter (fun y => y.val % 6 = 1 ∨ y.val % 6 = 5)).card =
        A1.card + A5.card := by
      rw [← hEq15, Finset.card_map, Finset.card_union_of_disjoint hDisj15]
    rw [hC0, hC15] at hBound
    exact hBound
  · rintro ⟨A, hValid⟩
    obtain ⟨c, hcLt, hcGe3⟩ := L8_pigeonhole_mod5_11 A hValid.1
    have hB := hPart1 5 206 11 c 3 (by decide) (by decide) hcLt (by decide) A hValid hcGe3
    norm_num at hB
  · rintro ⟨A, hValid⟩
    obtain ⟨c, hcLt, hcGe3⟩ := L8_pigeonhole_mod5_11 A hValid.1
    have hB := hPart1 5 207 11 c 3 (by decide) (by decide) hcLt (by decide) A hValid hcGe3
    norm_num at hB

/-- Mandatory In-Kernel Sharpness Mutant (`M38`):
    Proves `((2 ^ (n - m) + g - 1) / g) * 2 ^ (m - 1) ≤ q` CANNOT be tightened to strict `< q`:
    on `ZMod (3 * 2)` (`g = 3, q = 2, n = 3, m = 2`), `A = {0, 1, 3}` is a `ValidFonSet 6 3 A`
    with `c_3(A, 0) = 2` attaining `((2 ^ 1 + 2) / 3) * 2 ^ 1 = 1 * 2 = 2 = q`! -/
theorem mutant_M38_fiber_pigeonhole_exact_at_N6_n3 :
    ¬ (∀ A : Finset (ZMod (3 * 2)), ValidFonSet (3 * 2) 3 A →
        2 ≤ (A.filter (fun x : ZMod (3 * 2) => x.val % 3 = 0)).card →
        ((2 ^ (3 - 2) + 3 - 1) / 3) * 2 ^ (2 - 1) < 2) := by
  intro hMut
  let A6 : Finset (ZMod 6) := {0, 1, 3}
  have hVal6 : ValidFonSet 6 3 A6 := by
    refine ⟨by decide, ?_⟩
    intro M hSupp hCard hSum
    obtain ⟨a, haM⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < M.card)
    set M1 := M.erase a
    have hM1 : M = a ::ₘ M1 := (Multiset.cons_erase haM).symm
    have hCard1 : M1.card = 2 := by rw [hM1, Multiset.card_cons] at hCard; omega
    obtain ⟨b, hbM1⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < M1.card)
    set M2 := M1.erase b
    have hM2 : M1 = b ::ₘ M2 := (Multiset.cons_erase hbM1).symm
    have hCard2 : M2.card = 1 := by rw [hM2, Multiset.card_cons] at hCard1; omega
    obtain ⟨d, hM3⟩ := Multiset.card_eq_one.mp hCard2
    have hMeq : M = {a, b, d} := by rw [hM1, hM2, hM3]; rfl
    have ha : a ∈ A6 := hSupp a (by rw [hMeq]; simp)
    have hb : b ∈ A6 := hSupp b (by rw [hMeq]; simp)
    have hd : d ∈ A6 := hSupp d (by rw [hMeq]; simp)
    rw [hMeq] at hSum ⊢
    revert hSum
    fin_cases ha <;> fin_cases hb <;> fin_cases hd <;> decide
  have hBad := hMut A6 hVal6 (by decide)
  omega

#print axioms fiber_coset_pigeonhole_and_zeta6_antipodal_cap
#print axioms mutant_M38_fiber_pigeonhole_exact_at_N6_n3
