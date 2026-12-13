import Mathlib

/-!
# Carbon_PalindromicNonAbelian2BGACommutation — Tier-1 Dual-Kernel Proof #58
Lean 4.36.0 + `nanoda_bin`: `0` `set_option`, `0` `native_decide`, `0` `sorry`, standard 3 axioms ONLY.
1. `palindromic_2bga_universal_safety_and_commutation`: Over ANY finite group `G` (abelian or non-abelian!),
   setting `tXL = t1`, `tZL = t2`, `tXR = revTick ∘ t2`, `tZR = revTick ∘ t1` guarantees:
   (a) Zero per-tick CNOT collisions on every ancilla (`X_r`, `Z_s`) and every data qubit (`L_h`, `R_h`), AND
   (b) `Even (totalXBeforeZCount SA SB tXL tXR tZL tZR r s)` for ALL checks `r, s : G` via the exact
       non-abelian bijection `(SA i)⁻¹ * r = s * SB j ↔ r * (SB j)⁻¹ = SA i * s`!
2. `cobalt_depth8_palindromic_2bga_valid_and_commuting`: Instantiates `w = 4, D = 8, T1 = [0,1,6,7], T2 = [2,3,4,5]`.
3. `cobalt_depth8_PB_and_PC_valid_and_commuting`: Also instantiates Wave 39's `max_det_deg <= 70` splits
   `P_B = [0,2,5,7] / [1,3,4,6]` and `P_C = [0,3,4,7] / [1,2,5,6]`.
4. `mutant_M58_nonpalindromic_collision_free_S3_odd_crossings`: Surgical mutant on non-abelian `S_3` (`0` axioms!).
-/

def revTick {D : ℕ} (t : Fin D) : Fin D :=
  ⟨D - 1 - t.val, by omega⟩

/-- Exact necessary & sufficient tick conditions for 0 ancilla collisions and 0 data-qubit collisions. -/
def ValidCollisionFreeSchedule {w D : ℕ} (tXL tXR tZL tZR : Fin w → Fin D) : Prop :=
  Function.Injective tXL ∧ Function.Injective tXR ∧
  Function.Injective tZL ∧ Function.Injective tZR ∧
  (∀ i j, tXL i ≠ tZL j) ∧ (∀ i j, tXR j ≠ tZR i) ∧
  (∀ i j, tXL i ≠ tXR j) ∧ (∀ i j, tZL j ≠ tZR i)

/-- Active CNOT relation at tick `τ` between ancilla (`inl r` = `X_r`, `inr s` = `Z_s`)
    and data qubit (`inl h` = `L_h`, `inr h'` = `R_{h'}`). -/
def cnotAtTick {G : Type*} [Group G] {w D : ℕ}
    (SA SB : Fin w → G) (tXL tXR tZL tZR : Fin w → Fin D)
    (τ : Fin D) (anc dat : G ⊕ G) : Prop :=
  match anc, dat with
  | Sum.inl r, Sum.inl h  => ∃ i : Fin w, tXL i = τ ∧ (SA i)⁻¹ * r = h
  | Sum.inl r, Sum.inr h' => ∃ j : Fin w, tXR j = τ ∧ r * (SB j)⁻¹ = h'
  | Sum.inr s, Sum.inl h  => ∃ j : Fin w, tZL j = τ ∧ s * SB j = h
  | Sum.inr s, Sum.inr h' => ∃ i : Fin w, tZR i = τ ∧ SA i * s = h'

def leftXBeforeZSet {G : Type*} [Group G] [Fintype G] [DecidableEq G] {w D : ℕ}
    (SA SB : Fin w → G) (tXL tZL : Fin w → Fin D) (r s : G) : Finset G :=
  Finset.univ.filter (fun h : G =>
    ∃ i : Fin w, ∃ j : Fin w, (SA i)⁻¹ * r = h ∧ s * SB j = h ∧ (tXL i).val < (tZL j).val)

def rightXBeforeZSet {G : Type*} [Group G] [Fintype G] [DecidableEq G] {w D : ℕ}
    (SA SB : Fin w → G) (tXR tZR : Fin w → Fin D) (r s : G) : Finset G :=
  Finset.univ.filter (fun h' : G =>
    ∃ i : Fin w, ∃ j : Fin w, r * (SB j)⁻¹ = h' ∧ SA i * s = h' ∧ (tXR j).val < (tZR i).val)

/-- Total shared data qubits (`L_h` + `R_{h'}`) where `X_r` acts strictly before `Z_s`. -/
def totalXBeforeZCount {G : Type*} [Group G] [Fintype G] [DecidableEq G] {w D : ℕ}
    (SA SB : Fin w → G) (tXL tXR tZL tZR : Fin w → Fin D) (r s : G) : ℕ :=
  (leftXBeforeZSet SA SB tXL tZL r s).card + (rightXBeforeZSet SA SB tXR tZR r s).card

section PalindromicProofs

lemma L1_revTick_involutive {D : ℕ} (t : Fin D) : revTick (revTick t) = t := by
  ext; have := t.isLt; simp only [revTick]; omega

lemma L1_revTick_injective (D : ℕ) : Function.Injective (@revTick D) :=
  Function.Involutive.injective L1_revTick_involutive

lemma L1_revTick_lt_iff {D : ℕ} (a b : Fin D) :
    (revTick b).val < (revTick a).val ↔ a.val < b.val := by
  have := a.isLt; have := b.isLt; simp only [revTick]; omega

lemma L2_palindromic_schedule_valid {w D : ℕ} (t1 t2 : Fin w → Fin D)
    (hInj1 : Function.Injective t1) (hInj2 : Function.Injective t2)
    (hDisjData : ∀ i j, t1 i ≠ t2 j)
    (hDisjAnc  : ∀ i j, t1 i ≠ revTick (t2 j)) :
    ValidCollisionFreeSchedule t1 (fun j => revTick (t2 j)) t2 (fun i => revTick (t1 i)) := by
  refine ⟨hInj1, (L1_revTick_injective D).comp hInj2, hInj2, (L1_revTick_injective D).comp hInj1,
          hDisjData, ?_, hDisjAnc, ?_⟩
  · intro i j hEq; exact (hDisjData i j) ((L1_revTick_injective D hEq).symm)
  · intro i j hEq
    have hRev := congrArg revTick hEq
    rw [L1_revTick_involutive] at hRev
    exact hDisjAnc i j hRev.symm

lemma L3_per_tick_degree_le_one {G : Type*} [Group G] {w D : ℕ}
    (SA SB : Fin w → G) (tXL tXR tZL tZR : Fin w → Fin D)
    (hSched : ValidCollisionFreeSchedule tXL tXR tZL tZR) (τ : Fin D) :
    (∀ anc d1 d2, cnotAtTick SA SB tXL tXR tZL tZR τ anc d1 →
                  cnotAtTick SA SB tXL tXR tZL tZR τ anc d2 → d1 = d2) ∧
    (∀ dat a1 a2, cnotAtTick SA SB tXL tXR tZL tZR τ a1 dat →
                  cnotAtTick SA SB tXL tXR tZL tZR τ a2 dat → a1 = a2) := by
  obtain ⟨hXL, hXR, hZL, hZR, hDataL, hDataR, hAncX, hAncZ⟩ := hSched
  refine ⟨?_, ?_⟩
  · intro anc d1 d2 c1 c2
    rcases anc with r | s <;> rcases d1 with h1 | h1 <;> rcases d2 with h2 | h2
    · rcases c1 with ⟨i1, t1, e1⟩; rcases c2 with ⟨i2, t2, e2⟩
      have := hXL (t1.trans t2.symm); subst this; exact congrArg Sum.inl (e1.symm.trans e2)
    · rcases c1 with ⟨i1, t1, _⟩; rcases c2 with ⟨j2, t2, _⟩; exact False.elim (hAncX i1 j2 (t1.trans t2.symm))
    · rcases c1 with ⟨j1, t1, _⟩; rcases c2 with ⟨i2, t2, _⟩; exact False.elim (hAncX i2 j1 (t2.trans t1.symm))
    · rcases c1 with ⟨j1, t1, e1⟩; rcases c2 with ⟨j2, t2, e2⟩
      have := hXR (t1.trans t2.symm); subst this; exact congrArg Sum.inr (e1.symm.trans e2)
    · rcases c1 with ⟨j1, t1, e1⟩; rcases c2 with ⟨j2, t2, e2⟩
      have := hZL (t1.trans t2.symm); subst this; exact congrArg Sum.inl (e1.symm.trans e2)
    · rcases c1 with ⟨j1, t1, _⟩; rcases c2 with ⟨i2, t2, _⟩; exact False.elim (hAncZ i2 j1 (t1.trans t2.symm))
    · rcases c1 with ⟨i1, t1, _⟩; rcases c2 with ⟨j2, t2, _⟩; exact False.elim (hAncZ i1 j2 (t2.trans t1.symm))
    · rcases c1 with ⟨i1, t1, e1⟩; rcases c2 with ⟨i2, t2, e2⟩
      have := hZR (t1.trans t2.symm); subst this; exact congrArg Sum.inr (e1.symm.trans e2)
  · intro dat a1 a2 c1 c2
    rcases dat with h | h' <;> rcases a1 with r1 | s1 <;> rcases a2 with r2 | s2
    · rcases c1 with ⟨i1, t1, e1⟩; rcases c2 with ⟨i2, t2, e2⟩
      have := hXL (t1.trans t2.symm); subst this
      exact congrArg Sum.inl (mul_left_cancel (e1.trans e2.symm))
    · rcases c1 with ⟨i1, t1, _⟩; rcases c2 with ⟨j2, t2, _⟩; exact False.elim (hDataL i1 j2 (t1.trans t2.symm))
    · rcases c1 with ⟨j1, t1, _⟩; rcases c2 with ⟨i2, t2, _⟩; exact False.elim (hDataL i2 j1 (t2.trans t1.symm))
    · rcases c1 with ⟨j1, t1, e1⟩; rcases c2 with ⟨j2, t2, e2⟩
      have := hZL (t1.trans t2.symm); subst this
      exact congrArg Sum.inr (mul_right_cancel (e1.trans e2.symm))
    · rcases c1 with ⟨j1, t1, e1⟩; rcases c2 with ⟨j2, t2, e2⟩
      have := hXR (t1.trans t2.symm); subst this
      exact congrArg Sum.inl (mul_right_cancel (e1.trans e2.symm))
    · rcases c1 with ⟨j1, t1, _⟩; rcases c2 with ⟨i2, t2, _⟩; exact False.elim (hDataR i2 j1 (t1.trans t2.symm))
    · rcases c1 with ⟨i1, t1, _⟩; rcases c2 with ⟨j2, t2, _⟩; exact False.elim (hDataR i1 j2 (t2.trans t1.symm))
    · rcases c1 with ⟨i1, t1, e1⟩; rcases c2 with ⟨i2, t2, e2⟩
      have := hZR (t1.trans t2.symm); subst this
      exact congrArg Sum.inr (mul_left_cancel (e1.trans e2.symm))

/-- Non-Abelian Left–Right Heisenberg Equality: `leftXBeforeZSet.card = rightXBeforeZSet.card`! -/
lemma L4_palindromic_left_eq_right_card {G : Type*} [Group G] [Fintype G] [DecidableEq G] {w D : ℕ}
    (SA SB : Fin w → G) (hSA : Function.Injective SA) (hSB : Function.Injective SB)
    (t1 t2 : Fin w → Fin D) (r s : G) :
    (leftXBeforeZSet SA SB t1 t2 r s).card =
    (rightXBeforeZSet SA SB (fun j => revTick (t2 j)) (fun i => revTick (t1 i)) r s).card := by
  set Pairs : Finset (Fin w × Fin w) :=
    Finset.univ.filter (fun p => SA p.1 * s * SB p.2 = r ∧ (t1 p.1).val < (t2 p.2).val)
  have hLeftImg : Pairs.image (fun p => s * SB p.2) = leftXBeforeZSet SA SB t1 t2 r s := by
    ext h; simp only [Pairs, leftXBeforeZSet, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨i, j, ⟨hProd, hLt⟩, rfl⟩
      refine ⟨i, j, ?_, rfl, hLt⟩
      rw [← hProd, mul_assoc (SA i) s (SB j), inv_mul_cancel_left]
    · rintro ⟨i, j, h1, h2, hLt⟩
      refine ⟨i, j, ⟨?_, hLt⟩, h2⟩
      rw [mul_assoc, h2, ← h1, mul_inv_cancel_left]
  have hLeftInj : Set.InjOn (fun p : Fin w × Fin w => s * SB p.2) ↑Pairs := by
    intro ⟨i1, j1⟩ hp1 ⟨i2, j2⟩ hp2 hEq; dsimp only at hEq
    have hj : j1 = j2 := hSB (mul_left_cancel hEq); subst hj
    have e1 := (Finset.mem_filter.mp hp1).2.1
    have e2 := (Finset.mem_filter.mp hp2).2.1
    exact Prod.ext (hSA (mul_right_cancel (mul_right_cancel (e1.trans e2.symm)))) rfl
  have hRightImg : Pairs.image (fun p => SA p.1 * s) =
      rightXBeforeZSet SA SB (fun j => revTick (t2 j)) (fun i => revTick (t1 i)) r s := by
    ext h'; simp only [Pairs, rightXBeforeZSet, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨i, j, ⟨hProd, hLt⟩, rfl⟩
      refine ⟨i, j, ?_, rfl, (L1_revTick_lt_iff (t1 i) (t2 j)).mpr hLt⟩
      rw [← hProd, mul_inv_cancel_right]
    · rintro ⟨i, j, h1, h2, hRevLt⟩
      refine ⟨i, j, ⟨?_, (L1_revTick_lt_iff (t1 i) (t2 j)).mp hRevLt⟩, h2⟩
      rw [h2, ← h1, inv_mul_cancel_right]
  have hRightInj : Set.InjOn (fun p : Fin w × Fin w => SA p.1 * s) ↑Pairs := by
    intro ⟨i1, j1⟩ hp1 ⟨i2, j2⟩ hp2 hEq; dsimp only at hEq
    have hi : i1 = i2 := hSA (mul_right_cancel hEq); subst hi
    have e1 := (Finset.mem_filter.mp hp1).2.1
    have e2 := (Finset.mem_filter.mp hp2).2.1
    exact Prod.ext rfl (hSB (mul_left_cancel (e1.trans e2.symm)))
  rw [← hLeftImg, ← hRightImg, Finset.card_image_of_injOn hLeftInj, Finset.card_image_of_injOn hRightInj]

end PalindromicProofs

/-- Master Theorem 1: Universal Palindromic Non-Abelian 2BGA Zero-Collision & Heisenberg Commutation! -/
theorem palindromic_2bga_universal_safety_and_commutation
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {w D : ℕ}
    (SA SB : Fin w → G) (hSA : Function.Injective SA) (hSB : Function.Injective SB)
    (t1 t2 : Fin w → Fin D) (hInj1 : Function.Injective t1) (hInj2 : Function.Injective t2)
    (hDisjData : ∀ i j, t1 i ≠ t2 j) (hDisjAnc : ∀ i j, t1 i ≠ revTick (t2 j)) :
    let tXR := fun j => revTick (t2 j)
    let tZR := fun i => revTick (t1 i)
    ValidCollisionFreeSchedule t1 tXR t2 tZR ∧
    (∀ τ anc d1 d2, cnotAtTick SA SB t1 tXR t2 tZR τ anc d1 →
                    cnotAtTick SA SB t1 tXR t2 tZR τ anc d2 → d1 = d2) ∧
    (∀ τ dat a1 a2, cnotAtTick SA SB t1 tXR t2 tZR τ a1 dat →
                    cnotAtTick SA SB t1 tXR t2 tZR τ a2 dat → a1 = a2) ∧
    (∀ r s : G, Even (totalXBeforeZCount SA SB t1 tXR t2 tZR r s)) := by
  intro tXR tZR
  have hVal := L2_palindromic_schedule_valid t1 t2 hInj1 hInj2 hDisjData hDisjAnc
  refine ⟨hVal, fun τ => (L3_per_tick_degree_le_one SA SB t1 tXR t2 tZR hVal τ).1,
                fun τ => (L3_per_tick_degree_le_one SA SB t1 tXR t2 tZR hVal τ).2, ?_⟩
  intro r s
  unfold totalXBeforeZCount
  dsimp only [tXR, tZR]
  have hEq := L4_palindromic_left_eq_right_card SA SB hSA hSB t1 t2 r s
  exact ⟨(leftXBeforeZSet SA SB t1 t2 r s).card, by omega⟩

/-- Concrete Cobalt Wave 38 Depth-8 Schedule (`P_A`: `T1 = [0, 1, 6, 7]`, `T2 = [2, 3, 4, 5]`): -/
def T1_cobalt (i : Fin 4) : Fin 8 :=
  if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 6 else 7

def T2_cobalt (j : Fin 4) : Fin 8 :=
  if j.val = 0 then 2 else if j.val = 1 then 3 else if j.val = 2 then 4 else 5

/-- Wave 39 `max_det_deg <= 70` Palindromic Splits `P_B = [0,2,5,7]/[1,3,4,6]` & `P_C = [0,3,4,7]/[1,2,5,6]`: -/
def T1_PB (i : Fin 4) : Fin 8 :=
  if i.val = 0 then 0 else if i.val = 1 then 2 else if i.val = 2 then 5 else 7

def T2_PB (j : Fin 4) : Fin 8 :=
  if j.val = 0 then 1 else if j.val = 1 then 3 else if j.val = 2 then 4 else 6

def T1_PC (i : Fin 4) : Fin 8 :=
  if i.val = 0 then 0 else if i.val = 1 then 3 else if i.val = 2 then 4 else 7

def T2_PC (j : Fin 4) : Fin 8 :=
  if j.val = 0 then 1 else if j.val = 1 then 2 else if j.val = 2 then 5 else 6

theorem cobalt_depth8_palindromic_2bga_valid_and_commuting
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (SA SB : Fin 4 → G) (hSA : Function.Injective SA) (hSB : Function.Injective SB) :
    let tXR := fun j => revTick (T2_cobalt j)
    let tZR := fun i => revTick (T1_cobalt i)
    ValidCollisionFreeSchedule T1_cobalt tXR T2_cobalt tZR ∧
    (∀ r s : G, Even (totalXBeforeZCount SA SB T1_cobalt tXR T2_cobalt tZR r s)) := by
  have hRes := palindromic_2bga_universal_safety_and_commutation SA SB hSA hSB
    T1_cobalt T2_cobalt (by decide) (by decide) (by decide) (by decide)
  exact ⟨hRes.1, hRes.2.2.2⟩

theorem cobalt_depth8_PB_and_PC_valid_and_commuting
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (SA SB : Fin 4 → G) (hSA : Function.Injective SA) (hSB : Function.Injective SB) :
    (ValidCollisionFreeSchedule T1_PB (fun j => revTick (T2_PB j)) T2_PB (fun i => revTick (T1_PB i)) ∧
     ∀ r s : G, Even (totalXBeforeZCount SA SB T1_PB (fun j => revTick (T2_PB j)) T2_PB (fun i => revTick (T1_PB i)) r s)) ∧
    (ValidCollisionFreeSchedule T1_PC (fun j => revTick (T2_PC j)) T2_PC (fun i => revTick (T1_PC i)) ∧
     ∀ r s : G, Even (totalXBeforeZCount SA SB T1_PC (fun j => revTick (T2_PC j)) T2_PC (fun i => revTick (T1_PC i)) r s)) := by
  have hB := palindromic_2bga_universal_safety_and_commutation SA SB hSA hSB
    T1_PB T2_PB (by decide) (by decide) (by decide) (by decide)
  have hC := palindromic_2bga_universal_safety_and_commutation SA SB hSA hSB
    T1_PC T2_PC (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨hB.1, hB.2.2.2⟩, ⟨hC.1, hC.2.2.2⟩⟩

/-- Mandatory Non-Abelian Sharpness Mutant (`M58` on `S_3 = Equiv.Perm (Fin 3)`):
    Omitting palindromic reversal on the Right block (`tXR = T2_cobalt`, `tZR = T1_cobalt`)
    preserves `ValidCollisionFreeSchedule` (0 idle ticks, 0 per-tick collisions!), YET FAILS
    Heisenberg commutation with `3` (ODD!) `X_r < Z_1` crossings on non-abelian `S_3`! -/
def SA_S3 (i : Fin 4) : Equiv.Perm (Fin 3) :=
  if i.val = 0 then 1
  else if i.val = 1 then Equiv.swap 0 1
  else if i.val = 2 then Equiv.swap 1 2
  else Equiv.swap 0 2

theorem mutant_M58_nonpalindromic_collision_free_S3_odd_crossings :
    ∃ (SA SB : Fin 4 → Equiv.Perm (Fin 3)) (tXL tXR tZL tZR : Fin 4 → Fin 8)
      (r s : Equiv.Perm (Fin 3)),
      (∃ g1 g2 : Equiv.Perm (Fin 3), g1 * g2 ≠ g2 * g1) ∧
      Function.Injective SA ∧ Function.Injective SB ∧
      ValidCollisionFreeSchedule tXL tXR tZL tZR ∧
      totalXBeforeZCount SA SB tXL tXR tZL tZR r s = 3 ∧
      ¬ Even (totalXBeforeZCount SA SB tXL tXR tZL tZR r s) := by
  refine ⟨SA_S3, SA_S3, T1_cobalt, T2_cobalt, T2_cobalt, T1_cobalt,
          Equiv.swap 0 1 * Equiv.swap 1 2, 1, ?_⟩
  refine ⟨⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩,
          by decide, by decide, ?_, by decide, by decide⟩
  unfold ValidCollisionFreeSchedule
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

#print axioms palindromic_2bga_universal_safety_and_commutation
#print axioms cobalt_depth8_palindromic_2bga_valid_and_commuting
#print axioms cobalt_depth8_PB_and_PC_valid_and_commuting
#print axioms mutant_M58_nonpalindromic_collision_free_S3_odd_crossings
