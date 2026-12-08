import Mathlib

/-!
# Carbon_PuncturedNullspaceFilter — Tier-1 Dual-Kernel Proof #20 (Lean 4.36.0 + nanoda_bin)
Milestone 20/20! Machine-certifies the Exact Punctured Left-Nullspace Filter Theorem behind
Wave 17's `49.6s` Branch-B2 zero-DRAT proof of `d_Z, d_X ≥ 20` on `Z_73 ⋊_8 Z_3 [[438, 18]]`:
Given `ZMod 2`-linear maps `U : (Fin b → ZMod 2) →ₗ[ZMod 2] V` and `K : W →ₗ[ZMod 2] (Fin b → ZMod 2)`
satisfying `hAnn : ∀ u : W, U (K u) = 0`, if `(e0 + K u)` has Hamming weight `≤ 1` on `Fin b`,
then `U e0 = 0 ∨ ∃ c : Fin b, U e0 = U (Pi.single c 1)` (`b + 1` exact syndrome targets!).
Includes mandatory in-kernel `mutant_M20_drop_annihilator_fails` (`0` extra axioms!).
-/

section HelperLemmas

/-- L1: Every `z : ZMod 2` with `z ≠ 0` equals `1`. -/
lemma L1_zmod2_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  fin_cases z
  · exact False.elim (hz rfl)
  · rfl

/-- L2: Any `f : Fin b → ZMod 2` with support cardinality `≤ 1` is `0` or `Pi.single c 1`. -/
lemma L2_wt_le_one_eq_zero_or_single {b : ℕ} (f : Fin b → ZMod 2)
    (hWt : (Finset.univ.filter (fun i : Fin b => f i ≠ 0)).card ≤ 1) :
    f = 0 ∨ ∃ c : Fin b, f = Pi.single c 1 := by
  set S : Finset (Fin b) := Finset.univ.filter (fun i : Fin b => f i ≠ 0)
  by_cases hEmpty : S.card = 0
  · left
    ext i
    by_contra hNe
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hNe⟩
    have hPos : 0 < S.card := Finset.card_pos.mpr ⟨i, hiS⟩
    omega
  · right
    have hCard1 : S.card = 1 := by omega
    obtain ⟨c, hcS⟩ := Finset.card_eq_one.mp hCard1
    refine ⟨c, ?_⟩
    ext i
    by_cases hic : i = c
    · subst hic
      have hcMem : i ∈ S := by rw [hcS]; exact Finset.mem_singleton_self i
      have hfi_ne : f i ≠ 0 := (Finset.mem_filter.mp hcMem).2
      rw [Pi.single_eq_same]
      exact L1_zmod2_eq_one_of_ne_zero hfi_ne
    · rw [Pi.single_eq_of_ne hic]
      by_contra hfi_ne
      have hiMem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi_ne⟩
      rw [hcS] at hiMem
      exact hic (Finset.mem_singleton.mp hiMem)

/-- L3: Over `ZMod 2`, `U (e0 + K u) = U e0` whenever `U (K u) = 0`. -/
lemma L3_map_add_kernel_eq {b : ℕ} {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    (U : (Fin b → ZMod 2) →ₗ[ZMod 2] V)
    (K : W →ₗ[ZMod 2] (Fin b → ZMod 2))
    (hAnn : ∀ w : W, U (K w) = 0)
    (e0 : Fin b → ZMod 2) (u : W) :
    U (e0 + K u) = U e0 := by
  rw [map_add, hAnn u, add_zero]

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy this exact theorem signature! -/
theorem punctured_nullspace_wt_le_one_filter
    {b : ℕ} {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    (U : (Fin b → ZMod 2) →ₗ[ZMod 2] V)
    (K : W →ₗ[ZMod 2] (Fin b → ZMod 2))
    (hAnn : ∀ w : W, U (K w) = 0)
    (e0 : Fin b → ZMod 2) (u : W)
    (hWt : (Finset.univ.filter (fun i : Fin b => (e0 + K u) i ≠ 0)).card ≤ 1) :
    U e0 = 0 ∨ ∃ c : Fin b, U e0 = U (Pi.single c 1) := by
  have hMapEq : U (e0 + K u) = U e0 := L3_map_add_kernel_eq U K hAnn e0 u
  rcases L2_wt_le_one_eq_zero_or_single (e0 + K u) hWt with hZero | ⟨c, hSingle⟩
  · left
    rw [← hMapEq, hZero, map_zero]
  · right
    refine ⟨c, ?_⟩
    rw [← hMapEq, hSingle]

/-- Mandatory In-Kernel Non-Vacuity Mutant (`M20`):
    Dropping `hAnn : ∀ w, U (K w) = 0` FAILS at `b = 2`, `V = W = (Fin 2 → ZMod 2)`,
    `U = LinearMap.id`, `K = LinearMap.id`, `e0 = fun _ => 1`, `u = fun _ => 1`:
    `e0 + K u = 0` has Hamming weight `0 ≤ 1`, yet `U e0 = ![1, 1]` is neither `0` nor `Pi.single c 1`! -/
theorem mutant_M20_drop_annihilator_fails :
    ¬ (∀ (U K : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2))
         (e0 u : Fin 2 → ZMod 2),
        (Finset.univ.filter (fun i : Fin 2 => (e0 + K u) i ≠ 0)).card ≤ 1 →
        U e0 = 0 ∨ ∃ c : Fin 2, U e0 = U (Pi.single c 1)) := by
  intro hMut
  let ones : Fin 2 → ZMod 2 := fun _ => 1
  let idMap : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) := LinearMap.id
  have hWt0 : (Finset.univ.filter (fun i : Fin 2 => (ones + idMap ones) i ≠ 0)).card ≤ 1 := by
    decide
  have hBad := hMut idMap idMap ones ones hWt0
  rcases hBad with hZero | ⟨c, hSingle⟩
  · have hAt0 := congrFun hZero 0
    simp [idMap, ones] at hAt0
  · fin_cases c
    · have hAt1 := congrFun hSingle 1
      simp [idMap, ones] at hAt1
    · have hAt0 := congrFun hSingle 0
      simp [idMap, ones] at hAt0

#print axioms punctured_nullspace_wt_le_one_filter
#print axioms mutant_M20_drop_annihilator_fails
