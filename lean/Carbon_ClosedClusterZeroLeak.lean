import Mathlib

open scoped Matrix

/-!
# Carbon_ClosedClusterZeroLeak — Tier-1 Dual-Kernel Proof #10 (Lean 4.36.0 + nanoda)
Proves unconditionally over `ZMod 2` that restricting local cluster decoding (`Warp-LSD-OSD2`)
to closed-interior fault columns (`∀ c ∉ comp, H c v = 0`) guarantees ZERO external detector
flips (`boundary_leak = 0`) across the entire global DEM!
-/

/-- Predicate asserting variable `v` is strictly interior to detector subset `comp`:
    every detector `c` outside `comp` has zero incidence with column `v`. -/
def IsClosedInteriorVar {C V : Type*} (H : Matrix C V (ZMod 2))
    (comp : Set C) (v : V) : Prop :=
  ∀ c : C, c ∉ comp → H c v = 0

section HelperLemmas

/-- L1: Any correction `e` supported on `IsClosedInteriorVar H comp` has `(H *ᵥ e) c = 0` outside `comp`. -/
lemma L1_mulVec_eq_zero_outside_comp {C V : Type*} [Fintype V]
    (H : Matrix C V (ZMod 2)) (comp : Set C) (e : V → ZMod 2)
    (hSupp : ∀ v : V, e v ≠ 0 → IsClosedInteriorVar H comp v)
    (c : C) (hc : c ∉ comp) :
    Matrix.mulVec H e c = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero (fun v _ => ?_)
  by_cases he : e v = 0
  · rw [he, mul_zero]
  · rw [hSupp v he c hc, zero_mul]

/-- L2: Adding a closed-interior correction `e` preserves global syndrome satisfaction outside `comp`! -/
lemma L2_external_syndrome_invariant {C V : Type*} [Fintype V]
    (H : Matrix C V (ZMod 2)) (comp : Set C) (h e : V → ZMod 2)
    (hSupp : ∀ v : V, e v ≠ 0 → IsClosedInteriorVar H comp v)
    (c : C) (hc : c ∉ comp) :
    Matrix.mulVec H (h + e) c = Matrix.mulVec H h c := by
  rw [Matrix.mulVec_add, Pi.add_apply, L1_mulVec_eq_zero_outside_comp H comp e hSupp c hc, add_zero]

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `IsClosedInteriorVar` and this exact theorem signature! -/
theorem closed_interior_cluster_zero_boundary_leak
    {C V : Type*} [Fintype V]
    (H : Matrix C V (ZMod 2)) (s : C → ZMod 2) (comp : Set C)
    (h e : V → ZMod 2)
    (hSupp : ∀ v : V, e v ≠ 0 → IsClosedInteriorVar H comp v) :
    (∀ c : C, c ∉ comp → Matrix.mulVec H (h + e) c = Matrix.mulVec H h c) ∧
    ((∀ c : C, c ∉ comp → Matrix.mulVec H h c = s c) →
     (∀ c : C, c ∈ comp → Matrix.mulVec H (h + e) c = s c) →
     Matrix.mulVec H (h + e) = s) := by
  refine ⟨fun c hc => L2_external_syndrome_invariant H comp h e hSupp c hc, ?_⟩
  intro hExtClean hIntSolved
  ext c
  by_cases hc : c ∈ comp
  · exact hIntSolved c hc
  · rw [L2_external_syndrome_invariant H comp h e hSupp c hc]
    exact hExtClean c hc

/-- In-Kernel Negative Mutant (`M10_dropping_closed_interior_causes_boundary_leak`):
    Proves on a 2-detector, 1-fault-bridge DEM `H = !![1; 1]` with `comp = {0}` that
    admitting a boundary-crossing variable (`H 1 0 = 1`) fixes detector `0` while
    CORRUPTING external satisfied detector `1` (`boundary_leak != 0`)! -/
theorem mutant_M10_non_interior_var_leaks :
    ¬ (∀ (H : Matrix (Fin 2) (Fin 1) (ZMod 2)) (s : Fin 2 → ZMod 2)
         (comp : Set (Fin 2)) (h e : Fin 1 → ZMod 2),
         (∀ c : Fin 2, c ∉ comp → Matrix.mulVec H h c = s c) →
         (∀ c : Fin 2, c ∈ comp → Matrix.mulVec H (h + e) c = s c) →
         Matrix.mulVec H (h + e) = s) := by
  intro hMut
  let H : Matrix (Fin 2) (Fin 1) (ZMod 2) := Matrix.of (fun _ _ => 1)
  let s : Fin 2 → ZMod 2 := ![1, 0]
  let comp : Set (Fin 2) := {0}
  let h : Fin 1 → ZMod 2 := ![0]
  let e : Fin 1 → ZMod 2 := ![1]
  have hExt : ∀ c : Fin 2, c ∉ comp → Matrix.mulVec H h c = s c := by
    intro c hc
    fin_cases c
    · exact absurd (Set.mem_singleton (0 : Fin 2)) hc
    · decide
  have hInt : ∀ c : Fin 2, c ∈ comp → Matrix.mulVec H (h + e) c = s c := by
    intro c hc
    fin_cases c
    · decide
    · exact absurd hc (by decide)
  have hGlobal := congrFun (hMut H s comp h e hExt hInt) 1
  revert hGlobal
  decide

#print axioms closed_interior_cluster_zero_boundary_leak
#print axioms mutant_M10_non_interior_var_leaks
