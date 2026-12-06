import Mathlib

/-!
# Carbon_Sandwich216DecoupledSchedule — Tier-1 Dual-Kernel Proof #14 (Lean 4.36.0 + nanoda_bin)
Machine-certifies Wave 11's `216`-Class Decoupled `(σ_X, σ_Z)` `D = 8` Sandwich Theorem:
Modeling the 7 CNOT ticks `Fin 7` (`{0, 1}` early, `{2, 3, 4}` middle, `{5, 6}` late),
ANY early/late partition `isEarly : α → Bool` with intra-pair slots `slotX slotZ : α → Fin 2`,
and ANY TWO **INDEPENDENT** middle-tick maps `tX_B tZ_B : β → Fin 3`:
1. `X` and `Z` NEVER collide on `L`-qubits (`sandwichTickXL ≠ middleTick tZ_B`) or
   `R`-qubits (`middleTick tX_B ≠ sandwichTickZR`),
2. `sandwichTickXL isEarly slotX a < middleTick tZ_B b ↔
    middleTick tX_B b < sandwichTickZR isEarly slotZ a` holds unconditionally for ALL `(a, b)`,
3. Over ANY (possibly non-abelian!) `[Group G]`, `decoupledSymplecticLeak = 0` holds identically
   across all `6 × 6 × 6 = 216` decoupled Sandwich schedules!
Includes mandatory in-kernel `mutant_M14` proving that flipping `Z`'s `R`-qubit early/late
assignment breaks `tX_L < tZ_L ↔ tX_R < tZ_R`.
-/

/-- `X`-ancilla `L`-qubit tick in `{0, 1}` when `isEarly a = true`, else `{5, 6}`. -/
def sandwichTickXL {α : Type*} (isEarly : α → Bool) (slotX : α → Fin 2) (a : α) : Fin 7 :=
  if isEarly a then ⟨(slotX a).val, by omega⟩ else ⟨5 + (slotX a).val, by omega⟩

/-- `Z`-ancilla `R`-qubit tick in `{5, 6}` when `isEarly a = true`, else `{0, 1}`. -/
def sandwichTickZR {α : Type*} (isEarly : α → Bool) (slotZ : α → Fin 2) (a : α) : Fin 7 :=
  if isEarly a then ⟨5 + (slotZ a).val, by omega⟩ else ⟨(slotZ a).val, by omega⟩

/-- Middle-window `SB` tick `2 + (tB b).val ∈ {2, 3, 4}` in `Fin 7`. -/
def middleTick {β : Type*} (tB : β → Fin 3) (b : β) : Fin 7 :=
  ⟨2 + (tB b).val, by omega⟩

/-- Non-abelian mid-round `CNOT(X_{gX} → Z_{gZ})` symplectic commutator leak over `Fin 7` ticks. -/
def decoupledSymplecticLeak {G α β : Type*} [Fintype α] [Fintype β] [DecidableEq G] [Group G]
    (SA : α → G) (SB : β → G)
    (tX_L tZ_R : α → Fin 7) (tX_R tZ_L : β → Fin 7)
    (gX gZ : G) : ZMod 2 :=
  (∑ _p ∈ Finset.univ.filter (fun p : α × β =>
      gX * SA p.1 = (SB p.2)⁻¹ * gZ ∧ tX_L p.1 < tZ_L p.2), (1 : ZMod 2)) +
  (∑ _p ∈ Finset.univ.filter (fun p : α × β =>
      SB p.2 * gX = gZ * (SA p.1)⁻¹ ∧ tX_R p.2 < tZ_R p.1), (1 : ZMod 2))

section HelperLemmas

/-- L1: `X` (`{0,1,5,6}`) and `Z` (`{2,3,4}`) NEVER collide on any `L`-qubit. -/
lemma L1_no_L_tick_collision {α β : Type*}
    (isEarly : α → Bool) (slotX : α → Fin 2) (tZ_B : β → Fin 3) (a : α) (b : β) :
    sandwichTickXL isEarly slotX a ≠ middleTick tZ_B b := by
  intro hEq
  have hVal : (sandwichTickXL isEarly slotX a).val = (middleTick tZ_B b).val :=
    congrArg Fin.val hEq
  have hs : (slotX a).val < 2 := (slotX a).isLt
  have ht : (tZ_B b).val < 3 := (tZ_B b).isLt
  cases hE : isEarly a
  · have hL : (sandwichTickXL isEarly slotX a).val = 5 + (slotX a).val := by
      simp [sandwichTickXL, hE]
    have hR : (middleTick tZ_B b).val = 2 + (tZ_B b).val := rfl
    omega
  · have hL : (sandwichTickXL isEarly slotX a).val = (slotX a).val := by
      simp [sandwichTickXL, hE]
    have hR : (middleTick tZ_B b).val = 2 + (tZ_B b).val := rfl
    omega

/-- L2: `X` (`{2,3,4}`) and `Z` (`{5,6,0,1}`) NEVER collide on any `R`-qubit. -/
lemma L2_no_R_tick_collision {α β : Type*}
    (isEarly : α → Bool) (slotZ : α → Fin 2) (tX_B : β → Fin 3) (a : α) (b : β) :
    middleTick tX_B b ≠ sandwichTickZR isEarly slotZ a := by
  intro hEq
  have hVal : (middleTick tX_B b).val = (sandwichTickZR isEarly slotZ a).val :=
    congrArg Fin.val hEq
  have hs : (slotZ a).val < 2 := (slotZ a).isLt
  have ht : (tX_B b).val < 3 := (tX_B b).isLt
  cases hE : isEarly a
  · have hR : (sandwichTickZR isEarly slotZ a).val = (slotZ a).val := by
      simp [sandwichTickZR, hE]
    have hL : (middleTick tX_B b).val = 2 + (tX_B b).val := rfl
    omega
  · have hR : (sandwichTickZR isEarly slotZ a).val = 5 + (slotZ a).val := by
      simp [sandwichTickZR, hE]
    have hL : (middleTick tX_B b).val = 2 + (tX_B b).val := rfl
    omega

/-- L3: Universal temporal-order equivalence holds for ALL independent `(tX_B, tZ_B)`! -/
lemma L3_decoupled_order_iff {α β : Type*}
    (isEarly : α → Bool) (slotX slotZ : α → Fin 2)
    (tX_B tZ_B : β → Fin 3) (a : α) (b : β) :
    sandwichTickXL isEarly slotX a < middleTick tZ_B b ↔
      middleTick tX_B b < sandwichTickZR isEarly slotZ a := by
  rw [Fin.lt_def, Fin.lt_def]
  have hsX : (slotX a).val < 2 := (slotX a).isLt
  have hsZ : (slotZ a).val < 2 := (slotZ a).isLt
  have htX : (tX_B b).val < 3 := (tX_B b).isLt
  have htZ : (tZ_B b).val < 3 := (tZ_B b).isLt
  have hMidX : (middleTick tX_B b).val = 2 + (tX_B b).val := rfl
  have hMidZ : (middleTick tZ_B b).val = 2 + (tZ_B b).val := rfl
  cases hE : isEarly a
  · have hXL : (sandwichTickXL isEarly slotX a).val = 5 + (slotX a).val := by
      simp [sandwichTickXL, hE]
    have hZR : (sandwichTickZR isEarly slotZ a).val = (slotZ a).val := by
      simp [sandwichTickZR, hE]
    rw [hXL, hZR, hMidX, hMidZ]
    omega
  · have hXL : (sandwichTickXL isEarly slotX a).val = (slotX a).val := by
      simp [sandwichTickXL, hE]
    have hZR : (sandwichTickZR isEarly slotZ a).val = 5 + (slotZ a).val := by
      simp [sandwichTickZR, hE]
    rw [hXL, hZR, hMidX, hMidZ]
    omega

/-- L4: Non-abelian `L` and `R` shared-qubit equations match via pure group associativity. -/
lemma L4_nonAbelian_incidence_iff {G : Type*} [Group G] (gX gZ sa sb : G) :
    (gX * sa = sb⁻¹ * gZ) ↔ (sb * gX = gZ * sa⁻¹) := by
  constructor <;> intro h
  · calc sb * gX = sb * (gX * sa) * sa⁻¹ := by group
      _ = sb * (sb⁻¹ * gZ) * sa⁻¹ := by rw [h]
      _ = gZ * sa⁻¹ := by group
  · calc gX * sa = sb⁻¹ * (sb * gX) * sa := by group
      _ = sb⁻¹ * (gZ * sa⁻¹) * sa := by rw [h]
      _ = sb⁻¹ * gZ := by group

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `sandwichTickXL`, `sandwichTickZR`, `middleTick`,
    `decoupledSymplecticLeak`, and this exact theorem signature! -/
theorem decoupled_216_sandwich_schedule_commutation
    {G α β : Type*} [Fintype α] [Fintype β] [DecidableEq G] [Group G]
    (SA : α → G) (SB : β → G)
    (isEarly : α → Bool) (slotX slotZ : α → Fin 2)
    (tX_B tZ_B : β → Fin 3) :
    (∀ (a : α) (b : β),
      sandwichTickXL isEarly slotX a ≠ middleTick tZ_B b ∧
      middleTick tX_B b ≠ sandwichTickZR isEarly slotZ a) ∧
    (∀ (a : α) (b : β),
      sandwichTickXL isEarly slotX a < middleTick tZ_B b ↔
        middleTick tX_B b < sandwichTickZR isEarly slotZ a) ∧
    (∀ gX gZ : G,
      decoupledSymplecticLeak SA SB
        (sandwichTickXL isEarly slotX) (sandwichTickZR isEarly slotZ)
        (middleTick tX_B) (middleTick tZ_B) gX gZ = 0) := by
  refine ⟨fun a b => ⟨L1_no_L_tick_collision isEarly slotX tZ_B a b,
                      L2_no_R_tick_collision isEarly slotZ tX_B a b⟩,
          fun a b => L3_decoupled_order_iff isEarly slotX slotZ tX_B tZ_B a b, ?_⟩
  intro gX gZ
  unfold decoupledSymplecticLeak
  have hSameFilter :
      Finset.univ.filter (fun p : α × β =>
        gX * SA p.1 = (SB p.2)⁻¹ * gZ ∧
          sandwichTickXL isEarly slotX p.1 < middleTick tZ_B p.2) =
      Finset.univ.filter (fun p : α × β =>
        SB p.2 * gX = gZ * (SA p.1)⁻¹ ∧
          middleTick tX_B p.2 < sandwichTickZR isEarly slotZ p.1) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [L4_nonAbelian_incidence_iff, L3_decoupled_order_iff]
  rw [hSameFilter]
  exact CharTwo.add_self_eq_zero _

/-- Mandatory In-Kernel Non-Vacuity Mutant (`M14`):
    Flipping `Z`'s `R`-qubit early/late assignment (`sandwichTickXL` instead of `sandwichTickZR`)
    BREAKS `tX_L a < tZ_L b ↔ tX_R b < tZ_R_bad a` on `α = Fin 4, β = Fin 3`! -/
theorem mutant_M14_unflipped_ZR_breaks_order_iff :
    ¬ (∀ (isEarly : Fin 4 → Bool) (slot : Fin 4 → Fin 2)
         (tX_B tZ_B : Fin 3 → Fin 3) (a : Fin 4) (b : Fin 3),
        sandwichTickXL isEarly slot a < middleTick tZ_B b ↔
          middleTick tX_B b < sandwichTickXL isEarly slot a) := by
  intro hMut
  let isEarly0 : Fin 4 → Bool := fun i => decide (i.val < 2)
  let slot0 : Fin 4 → Fin 2 := fun i => ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
  have hBad := hMut isEarly0 slot0 id id 0 0
  revert hBad
  decide

#print axioms decoupled_216_sandwich_schedule_commutation
#print axioms mutant_M14_unflipped_ZR_breaks_order_iff
