import Mathlib

/-!
# Carbon_2BGA_CentralizerOrbit_And_PalindromicHook70 — Tier-1 Dual-Kernel Proof #60
Lean 4.36.0 + `nanoda_bin`: `0` `set_option`, `0` `native_decide`, `0` `sorry`, standard 3 axioms ONLY.
1. Double-Centralizer Non-Abelian 2BGA CSS Automorphism (`C_G(SA) × C_G(SB)`).
2. Exact Depth-8 Palindromic Hook-Degree Optimality (`70` on `P_B`/`P_C` vs `74` on `P_A`) & `max_fault_deg >= 8`.
3. Anti-Telescoping Midpoint-Hook Loop Lower Bound (`|S| >= ord(a_0 a_1⁻¹)`) + `S_3` sharpness mutant `M60`.
-/

/-- `HX` row `r` and `HZ` row `s` for `[L(SA) | R(SB)]` / `[R(SB)^T | L(SA)^T]` over any `[Group G]`. -/
def hxMem {G : Type*} [Group G] {w : ℕ} (SA SB : Fin w → G) (r : G) : G ⊕ G → Prop
  | Sum.inl h  => ∃ i : Fin w, SA i * h = r
  | Sum.inr h' => ∃ j : Fin w, h' * SB j = r

def hzMem {G : Type*} [Group G] {w : ℕ} (SA SB : Fin w → G) (s : G) : G ⊕ G → Prop
  | Sum.inl h  => ∃ j : Fin w, h * (SB j)⁻¹ = s
  | Sum.inr h' => ∃ i : Fin w, (SA i)⁻¹ * h' = s

/-- Double-centralizer `(cL, cR) ∈ C_G(SA) × C_G(SB)` data-qubit permutation `q ↦ cL⁻¹ * q * cR`. -/
def actData {G : Type*} [Group G] (cL cR : G) : G ⊕ G → G ⊕ G
  | Sum.inl h  => Sum.inl (cL⁻¹ * h * cR)
  | Sum.inr h' => Sum.inr (cL⁻¹ * h' * cR)

/-- Theorem 1: Double-Centralizer Non-Abelian 2BGA CSS Automorphism (`C_G(SA) × C_G(SB)` >= `Z(G)`!). -/
theorem centralizer_pair_css_automorphism {G : Type*} [Group G] {w : ℕ}
    (SA SB : Fin w → G) (cL cR : G)
    (hCL : ∀ i : Fin w, cL * SA i = SA i * cL)
    (hCR : ∀ j : Fin w, cR * SB j = SB j * cR) :
    Function.Bijective (actData cL cR) ∧
    (∀ r q, hxMem SA SB r (actData cL cR q) ↔ hxMem SA SB (cL * r * cR⁻¹) q) ∧
    (∀ s q, hzMem SA SB s (actData cL cR q) ↔ hzMem SA SB (cL * s * cR⁻¹) q) := by
  have hCLinv : ∀ i : Fin w, SA i * cL⁻¹ = cL⁻¹ * SA i := fun i => by
    calc SA i * cL⁻¹ = cL⁻¹ * (cL * SA i) * cL⁻¹ := by simp
      _ = cL⁻¹ * (SA i * cL) * cL⁻¹ := by rw [hCL i]
      _ = cL⁻¹ * SA i := by simp [mul_assoc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro q1 q2 hEq
    rcases q1 with h1 | h1 <;> rcases q2 with h2 | h2 <;> simp [actData] at hEq
    · exact congrArg Sum.inl hEq
    · exact congrArg Sum.inr hEq
  · intro q
    rcases q with h | h'
    · refine ⟨Sum.inl (cL * h * cR⁻¹), ?_⟩; simp [actData, mul_assoc]
    · refine ⟨Sum.inr (cL * h' * cR⁻¹), ?_⟩; simp [actData, mul_assoc]
  · intro r q; rcases q with h | h' <;> simp only [actData, hxMem]
    · refine ⟨fun ⟨i, hi⟩ => ⟨i, ?_⟩, fun ⟨i, hi⟩ => ⟨i, ?_⟩⟩
      · calc SA i * h = cL * (cL⁻¹ * SA i * h * cR) * cR⁻¹ := by simp [mul_assoc]
          _ = cL * (SA i * (cL⁻¹ * h * cR)) * cR⁻¹ := by rw [← hCLinv i]; simp [mul_assoc]
          _ = cL * r * cR⁻¹ := by rw [hi]
      · calc SA i * (cL⁻¹ * h * cR) = (SA i * cL⁻¹) * h * cR := by simp [mul_assoc]
          _ = cL⁻¹ * (SA i * h) * cR := by rw [hCLinv i]; simp [mul_assoc]
          _ = r := by rw [hi]; simp [mul_assoc]
    · refine ⟨fun ⟨j, hj⟩ => ⟨j, ?_⟩, fun ⟨j, hj⟩ => ⟨j, ?_⟩⟩
      · calc h' * SB j = cL * (cL⁻¹ * h' * (SB j * cR)) * cR⁻¹ := by simp [mul_assoc]
          _ = cL * ((cL⁻¹ * h' * cR) * SB j) * cR⁻¹ := by rw [← hCR j]; simp [mul_assoc]
          _ = cL * r * cR⁻¹ := by rw [hj]
      · calc (cL⁻¹ * h' * cR) * SB j = cL⁻¹ * h' * (cR * SB j) := by simp [mul_assoc]
          _ = cL⁻¹ * (h' * SB j) * cR := by rw [hCR j]; simp [mul_assoc]
          _ = r := by rw [hj]; simp [mul_assoc]
  · intro s q; rcases q with h | h' <;> simp only [actData, hzMem]
    · have hCRcomm : ∀ j : Fin w, cR * (SB j)⁻¹ = (SB j)⁻¹ * cR := fun j => by
        calc cR * (SB j)⁻¹ = (SB j)⁻¹ * (SB j * cR * (SB j)⁻¹) := by simp [mul_assoc]
          _ = (SB j)⁻¹ * (cR * SB j * (SB j)⁻¹) := by rw [← hCR j]
          _ = (SB j)⁻¹ * cR := by simp [mul_assoc]
      refine ⟨fun ⟨j, hj⟩ => ⟨j, ?_⟩, fun ⟨j, hj⟩ => ⟨j, ?_⟩⟩
      · calc h * (SB j)⁻¹ = cL * ((cL⁻¹ * h * cR) * (SB j)⁻¹) * cR⁻¹ := by
              rw [mul_assoc (cL⁻¹ * h) cR (SB j)⁻¹, hCRcomm j]; simp [mul_assoc]
          _ = cL * s * cR⁻¹ := by rw [hj]
      · calc (cL⁻¹ * h * cR) * (SB j)⁻¹ = cL⁻¹ * (h * (SB j)⁻¹) * cR := by
              rw [mul_assoc (cL⁻¹ * h) cR (SB j)⁻¹, hCRcomm j]; simp [mul_assoc]
          _ = s := by rw [hj]; simp [mul_assoc]
    · refine ⟨fun ⟨i, hi⟩ => ⟨i, ?_⟩, fun ⟨i, hi⟩ => ⟨i, ?_⟩⟩
      · have hComm : cL * (SA i)⁻¹ = (SA i)⁻¹ * cL := by
          calc cL * (SA i)⁻¹ = (SA i)⁻¹ * (SA i * cL * (SA i)⁻¹) := by simp [mul_assoc]
            _ = (SA i)⁻¹ * (cL * SA i * (SA i)⁻¹) := by rw [← hCL i]
            _ = (SA i)⁻¹ * cL := by simp [mul_assoc]
        calc (SA i)⁻¹ * h' = (SA i)⁻¹ * (cL * (cL⁻¹ * h' * cR) * cR⁻¹) := by simp [mul_assoc]
          _ = ((SA i)⁻¹ * cL) * (cL⁻¹ * h' * cR) * cR⁻¹ := by simp [mul_assoc]
          _ = cL * ((SA i)⁻¹ * (cL⁻¹ * h' * cR)) * cR⁻¹ := by rw [← hComm]; simp [mul_assoc]
          _ = cL * s * cR⁻¹ := by rw [hi]
      · have hComm : (SA i)⁻¹ * cL⁻¹ = cL⁻¹ * (SA i)⁻¹ := by
          have h1 : (cL * SA i)⁻¹ = (SA i * cL)⁻¹ := by rw [hCL i]
          simpa [mul_inv_rev] using h1
        calc (SA i)⁻¹ * (cL⁻¹ * h' * cR) = ((SA i)⁻¹ * cL⁻¹) * h' * cR := by simp [mul_assoc]
          _ = cL⁻¹ * ((SA i)⁻¹ * h') * cR := by rw [hComm]; simp [mul_assoc]
          _ = s := by rw [hi]; simp [mul_assoc]

/-! ### Part 2: Exact Depth-8 Palindromic Hook-Degree Optimality (`70` vs `74`) & Floor `>= 8` -/

def isPalindromic4 (S : Finset (Fin 8)) : Bool :=
  (S.card == 4) && (List.finRange 8).all (fun t : Fin 8 => decide (t ∈ S) == decide (⟨7 - t.val, by omega⟩ ∈ S))

def hookSurvDeg (S : Finset (Fin 8)) (τ : Fin 8) : ℕ :=
  let a := (S.filter (fun t => τ.val < t.val)).card
  let b := ((Finset.univ \ S).filter (fun t => t.val < 7 - τ.val)).card
  a * (4 - b) + b * (4 - a)

def bulkMaxDetDegUpper (S : Finset (Fin 8)) : ℕ :=
  34 + (hookSurvDeg S 1 + hookSurvDeg S 2 + hookSurvDeg S 3 + hookSurvDeg S 4 + hookSurvDeg S 5)

def PA_set : Finset (Fin 8) := {0, 1, 6, 7}
def PB_set : Finset (Fin 8) := {0, 2, 5, 7}
def PC_set : Finset (Fin 8) := {0, 3, 4, 7}

def palOfPair (i j : Fin 4) : Finset (Fin 8) :=
  {⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ⟨7 - j.val, by omega⟩, ⟨7 - i.val, by omega⟩}

def revFin8 (t : Fin 8) : Fin 8 := ⟨7 - t.val, by omega⟩

lemma L_revFin8_inj : Function.Injective revFin8 := by
  intro a b h
  have hVal : 7 - a.val = 7 - b.val := congrArg Fin.val h
  exact Fin.ext (by omega)

lemma L_palindromic4_is_palOfPair (S : Finset (Fin 8)) (hP : isPalindromic4 S = true) :
    ∃ i j : Fin 4, i < j ∧ S = palOfPair i j := by
  have hAnd : (S.card == 4) = true ∧
      (List.finRange 8).all (fun t : Fin 8 => decide (t ∈ S) == decide (⟨7 - t.val, by omega⟩ ∈ S)) = true :=
    Bool.and_eq_true_iff.mp hP
  have hCard : S.card = 4 := beq_iff_eq.mp hAnd.1
  have hSym : ∀ t : Fin 8, t ∈ S ↔ revFin8 t ∈ S := fun t => by
    have hAll := List.all_eq_true.mp hAnd.2 t (List.mem_finRange t)
    have hDec : decide (t ∈ S) = decide (revFin8 t ∈ S) := beq_iff_eq.mp hAll
    constructor <;> intro ht
    · exact of_decide_eq_true (hDec ▸ decide_eq_true ht)
    · exact of_decide_eq_true (hDec.symm ▸ decide_eq_true ht)
  let L : Finset (Fin 8) := S.filter (fun t => t.val < 4)
  let R : Finset (Fin 8) := S.filter (fun t => ¬ t.val < 4)
  have hR_eq : R = L.image revFin8 := by
    ext t; simp only [R, L, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨htS, htGe⟩
      refine ⟨revFin8 t, ⟨(hSym t).mp htS, by simp [revFin8]; omega⟩, ?_⟩
      exact Fin.ext (by simp [revFin8]; omega)
    · rintro ⟨u, ⟨huS, huLt⟩, rfl⟩
      exact ⟨(hSym u).mp huS, by simp [revFin8]; omega⟩
  have hDisj : Disjoint L R := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hUnion : L ∪ R = S := by
    ext t; simp only [L, R, Finset.mem_union, Finset.mem_filter]
    by_cases h : t.val < 4 <;> simp [h]
  have hLCard : L.card = 2 := by
    have hSum : L.card + R.card = 4 := by rw [← Finset.card_union_of_disjoint hDisj, hUnion, hCard]
    have hEqC : R.card = L.card := by rw [hR_eq, Finset.card_image_of_injective L L_revFin8_inj]
    omega
  rcases Finset.card_eq_two.mp hLCard with ⟨a, b, hab, hLab⟩
  have haL : a ∈ L := hLab ▸ Finset.mem_insert_self a {b}
  have hbL : b ∈ L := hLab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have haLt : a.val < 4 := (Finset.mem_filter.mp haL).2
  have hbLt : b.val < 4 := (Finset.mem_filter.mp hbL).2
  have hEqPair : ∀ (x y : Fin 8) (hx : x.val < 4) (hy : y.val < 4), L = {x, y} →
      S = palOfPair ⟨x.val, hx⟩ ⟨y.val, hy⟩ := fun x y hx hy hLxy => by
    rw [← hUnion, hR_eq, hLxy]
    ext t
    simp only [palOfPair, revFin8, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl) | ⟨u, rfl | rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨y, Or.inr rfl, rfl⟩
      · exact Or.inr ⟨x, Or.inl rfl, rfl⟩
  rcases lt_trichotomy a.val b.val with hLt | hEq | hGt
  · exact ⟨⟨a.val, haLt⟩, ⟨b.val, hbLt⟩, hLt, hEqPair a b haLt hbLt hLab⟩
  · exact (hab (Fin.ext hEq)).elim
  · refine ⟨⟨b.val, hbLt⟩, ⟨a.val, haLt⟩, hGt, hEqPair b a hbLt haLt ?_⟩
    rw [hLab, Finset.pair_comm]

theorem palindromic_depth8_hook_degree_70_and_floor_8 :
    isPalindromic4 PA_set = true ∧ isPalindromic4 PB_set = true ∧ isPalindromic4 PC_set = true ∧
    bulkMaxDetDegUpper PA_set = 74 ∧
    bulkMaxDetDegUpper PB_set = 70 ∧
    bulkMaxDetDegUpper PC_set = 70 ∧
    (∀ S : Finset (Fin 8), isPalindromic4 S = true → 70 ≤ bulkMaxDetDegUpper S) ∧
    (∀ S : Finset (Fin 8), isPalindromic4 S = true → 8 ≤ hookSurvDeg S 3) := by
  have hAll : ∀ i j : Fin 4, i < j →
      70 ≤ bulkMaxDetDegUpper (palOfPair i j) ∧ 8 ≤ hookSurvDeg (palOfPair i j) 3 := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro S hP; rcases L_palindromic4_is_palOfPair S hP with ⟨i, j, hij, rfl⟩; exact (hAll i j hij).1
  · intro S hP; rcases L_palindromic4_is_palOfPair S hP with ⟨i, j, hij, rfl⟩; exact (hAll i j hij).2

/-! ### Part 3: Anti-Telescoping Midpoint-Hook Loop Lower Bound (`|S| >= m`) & `S_3` Mutant `M60` -/

/-- Exact mod-2 cancellation of Left midpoint-hook spatial support `{a0⁻¹ r, a1⁻¹ r}` over `r ∈ S`
    means every Left qubit touched by `a0⁻¹ r` (`r ∈ S`) is paired with `a1⁻¹ r'` (`r' ∈ S`). -/
theorem midpoint_hook_left_cancel_ge_order {G : Type*} [Group G] [DecidableEq G]
    (a0 a1 : G) (S : Finset G) (hNonempty : S.Nonempty)
    (hCancel : S.image (fun r => a0⁻¹ * r) = S.image (fun r => a1⁻¹ * r))
    (m : ℕ) (hNoSmallPeriod : ∀ k : ℕ, 0 < k → k < m → (a0 * a1⁻¹) ^ k ≠ 1) :
    m ≤ S.card := by
  obtain ⟨r0, hr0⟩ := hNonempty
  let δ : G := a0 * a1⁻¹
  have hStep : ∀ r ∈ S, δ * r ∈ S := fun r hr => by
    have hMem : a1⁻¹ * r ∈ S.image (fun x => a0⁻¹ * x) := by
      rw [hCancel]; exact Finset.mem_image_of_mem _ hr
    rcases Finset.mem_image.mp hMem with ⟨r', hr', hEq⟩
    have hr'Eq : r' = δ * r := by
      calc r' = a0 * (a0⁻¹ * r') := by simp
        _ = a0 * (a1⁻¹ * r) := by rw [hEq]
        _ = δ * r := by simp [δ, mul_assoc]
    rwa [← hr'Eq]
  have hPowMem : ∀ k : ℕ, δ ^ k * r0 ∈ S := fun k => by
    induction k with
    | zero => simpa using hr0
    | succ k ih =>
      have := hStep (δ ^ k * r0) ih
      simpa [pow_succ', mul_assoc] using this
  let orb : Finset G := (Finset.range m).image (fun k => δ ^ k * r0)
  have hSub : orb ⊆ S := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact hPowMem k
  have hInj : Set.InjOn (fun k : ℕ => δ ^ k * r0) ↑(Finset.range m) := by
    intro k1 hk1 k2 hk2 hEq; dsimp only at hEq
    have hPowEq : δ ^ k1 = δ ^ k2 := mul_right_cancel hEq
    have hk1Lt : k1 < m := Finset.mem_range.mp hk1
    have hk2Lt : k2 < m := Finset.mem_range.mp hk2
    by_contra hNe
    rcases lt_trichotomy k1 k2 with hLt | rfl | hGt
    · have hDiff : δ ^ (k2 - k1) = 1 := by
        have hSplit : δ ^ (k2 - k1) * δ ^ k1 = 1 * δ ^ k1 := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hLt), ← hPowEq, one_mul]
        exact mul_right_cancel hSplit
      exact hNoSmallPeriod (k2 - k1) (by omega) (by omega) hDiff
    · exact hNe rfl
    · have hDiff : δ ^ (k1 - k2) = 1 := by
        have hSplit : δ ^ (k1 - k2) * δ ^ k2 = 1 * δ ^ k2 := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hGt), hPowEq, one_mul]
        exact mul_right_cancel hSplit
      exact hNoSmallPeriod (k1 - k2) (by omega) (by omega) hDiff
  calc m = (Finset.range m).card := (Finset.card_range m).symm
    _ = orb.card := (Finset.card_image_of_injOn hInj).symm
    _ ≤ S.card := Finset.card_le_card hSub

/-- Mandatory Sharpness Mutant (`M60` on Non-Abelian `S_3 = Equiv.Perm (Fin 3)`):
    Choosing `a0 = (0 1)`, `a1 = 1` gives `ord(a0 * a1⁻¹) = 2`, allowing a 2-fault hook subset `S`
    (`S.card = 2 < 3`) to cancel 100% of its Left midpoint-hook block! -/
theorem mutant_M60_involution_pair_telescopes_in_2_faults_on_S3 :
    ∃ S : Finset (Equiv.Perm (Fin 3)),
      S.Nonempty ∧ S.card = 2 ∧ ¬ (3 ≤ S.card) ∧
      S.image (fun r => (Equiv.swap 0 1)⁻¹ * r) =
      S.image (fun r => (1 : Equiv.Perm (Fin 3))⁻¹ * r) := by
  refine ⟨{1, Equiv.swap 0 1}, by decide, by decide, by decide, by decide⟩

#print axioms centralizer_pair_css_automorphism
#print axioms palindromic_depth8_hook_degree_70_and_floor_8
#print axioms midpoint_hook_left_cancel_ge_order
#print axioms mutant_M60_involution_pair_telescopes_in_2_faults_on_S3
