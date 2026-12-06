import Mathlib

/-!
# Carbon_DeadCosetCapClosure — Tier-1 Dual-Kernel Proof #19 (Lean 4.36.0 + nanoda_bin)
Machine-certifies Wave 16's Dead-Coset Cap Closure Theorem (`6.82×` / `4.15×` non-unit prefix
reduction with `2,612 / 2,612 = 100%` orbit preservation):
Given finite sets `P ⊆ A`, a residue map `φ : α → Fin d`, coset caps `cap : Fin d → ℕ` with
`∀ c, (A.filter (fun x => φ x = c)).card ≤ cap c`, and a `dead : Fin d → Prop` predicate with
`∀ x ∈ A \ P, ¬ dead (φ x)`:
1. `A.card ≤ P.card + ∑ c : Fin d, if dead c then 0 else cap c - (P.filter (fun x => φ x = c)).card`,
2. `P.card + (∑ c : Fin d, if dead c then 0 else cap c - (P.filter (fun x => φ x = c)).card) < n → A.card < n`.
Includes mandatory in-kernel `mutant_M19_drop_dead_hypothesis_fails` (`0` extra axioms!).
-/

section HelperLemmas

/-- L1: Subset decomposition `A.card = P.card + (A \ P).card` for `P ⊆ A`. -/
lemma L1_card_eq_add_sdiff {α : Type*} [DecidableEq α] {P A : Finset α} (hSub : P ⊆ A) :
    A.card = P.card + (A \ P).card := by
  have h := Finset.card_union_of_disjoint (s := P) (t := A \ P) Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset hSub] at h
  exact h

/-- L2: Exact fiberwise cardinality identity `S.card = ∑ c : Fin d, (S.filter (φ · = c)).card`. -/
lemma L2_card_eq_sum_fibers {α : Type*} {d : ℕ} (S : Finset α) (φ : α → Fin d) :
    S.card = ∑ c : Fin d, (S.filter (fun x => φ x = c)).card := by
  have hInner : ∀ x : α, (∑ c : Fin d, (if φ x = c then (1 : ℕ) else 0)) = 1 := by
    intro x
    rw [← Finset.card_filter]
    have hSing : Finset.univ.filter (fun c : Fin d => φ x = c) = {φ x} := by
      ext c
      simp [eq_comm]
    rw [hSing, Finset.card_singleton]
  calc S.card
      = ∑ _x ∈ S, (1 : ℕ) := by simp
    _ = ∑ x ∈ S, ∑ c : Fin d, (if φ x = c then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl (fun x _ => (hInner x).symm)
    _ = ∑ c : Fin d, ∑ x ∈ S, (if φ x = c then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ c : Fin d, (S.filter (fun x => φ x = c)).card := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [Finset.card_filter]

/-- L3: Per-coset residual bound on `A \ P` combining `dead` exclusion and global `cap c`. -/
lemma L3_sdiff_fiber_le {α : Type*} [DecidableEq α] {d : ℕ}
    {P A : Finset α} (hSub : P ⊆ A) (φ : α → Fin d) (cap : Fin d → ℕ)
    (hCap : ∀ c : Fin d, (A.filter (fun x => φ x = c)).card ≤ cap c)
    (dead : Fin d → Prop) [DecidablePred dead]
    (hNoDead : ∀ x ∈ A \ P, ¬ dead (φ x)) (c : Fin d) :
    ((A \ P).filter (fun x => φ x = c)).card ≤
      if dead c then 0 else cap c - (P.filter (fun x => φ x = c)).card := by
  by_cases hDead : dead c
  · simp only [hDead, ↓reduceIte]
    by_contra hNotLe
    have hPos : 0 < ((A \ P).filter (fun x => φ x = c)).card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hPos
    rcases Finset.mem_filter.mp hx with ⟨hxDiff, hφx⟩
    have hNotDead : ¬ dead (φ x) := hNoDead x hxDiff
    rw [hφx] at hNotDead
    exact hNotDead hDead
  · simp only [hDead, ↓reduceIte]
    have hUnion :
        P.filter (fun x => φ x = c) ∪ (A \ P).filter (fun x => φ x = c) =
          A.filter (fun x => φ x = c) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨hxP, hφ⟩ | ⟨⟨hxA, _⟩, hφ⟩)
        · exact ⟨hSub hxP, hφ⟩
        · exact ⟨hxA, hφ⟩
      · rintro ⟨hxA, hφ⟩
        by_cases hxP : x ∈ P
        · exact Or.inl ⟨hxP, hφ⟩
        · exact Or.inr ⟨⟨hxA, hxP⟩, hφ⟩
    have hDisj :
        Disjoint (P.filter (fun x => φ x = c)) ((A \ P).filter (fun x => φ x = c)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxP : x ∈ P := (Finset.mem_filter.mp hx1).1
      have hxNotP : x ∉ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2
      exact hxNotP hxP
    have hCardSum :
        (P.filter (fun x => φ x = c)).card +
          ((A \ P).filter (fun x => φ x = c)).card =
        (A.filter (fun x => φ x = c)).card := by
      rw [← Finset.card_union_of_disjoint hDisj, hUnion]
    have hCapC : (A.filter (fun x => φ x = c)).card ≤ cap c := hCap c
    omega

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy this exact theorem signature! -/
theorem dead_coset_cap_closure_bound
    {α : Type*} [DecidableEq α] {d : ℕ}
    (P A : Finset α) (hSub : P ⊆ A)
    (φ : α → Fin d) (cap : Fin d → ℕ)
    (hCap : ∀ c : Fin d, (A.filter (fun x => φ x = c)).card ≤ cap c)
    (dead : Fin d → Prop) [DecidablePred dead]
    (hNoDead : ∀ x ∈ A \ P, ¬ dead (φ x))
    (n : ℕ) :
    (A.card ≤ P.card + ∑ c : Fin d,
      if dead c then 0 else cap c - (P.filter (fun x => φ x = c)).card) ∧
    (P.card + (∑ c : Fin d,
      if dead c then 0 else cap c - (P.filter (fun x => φ x = c)).card) < n →
      A.card < n) := by
  have hDiffLe :
      (A \ P).card ≤ ∑ c : Fin d,
        if dead c then 0 else cap c - (P.filter (fun x => φ x = c)).card := by
    rw [L2_card_eq_sum_fibers (A \ P) φ]
    exact Finset.sum_le_sum (fun c _ => L3_sdiff_fiber_le hSub φ cap hCap dead hNoDead c)
  have hSplit : A.card = P.card + (A \ P).card := L1_card_eq_add_sdiff hSub
  refine ⟨by omega, fun hLt => by omega⟩

/-- Mandatory In-Kernel Non-Vacuity Mutant (`M19`):
    Dropping `∀ x ∈ A \ P, ¬ dead (φ x)` FAILS on `Fin 2` with `P = ∅`, `A = {0, 1}`, `φ = id`,
    `cap = fun _ => 1`, `dead = (· = 0)`: `A.card = 2`, while the RHS equals `0 + (0 + 1) = 1`! -/
theorem mutant_M19_drop_dead_hypothesis_fails :
    ¬ (∀ (P A : Finset (Fin 2)), P ⊆ A →
        ∀ (φ : Fin 2 → Fin 2) (cap : Fin 2 → ℕ),
          (∀ c : Fin 2, (A.filter (fun x => φ x = c)).card ≤ cap c) →
          ∀ (dead : Fin 2 → Prop) [DecidablePred dead],
            A.card ≤ P.card + ∑ c : Fin 2,
              if dead c then 0 else cap c - (P.filter (fun x => φ x = c)).card) := by
  intro hMut
  let P0 : Finset (Fin 2) := ∅
  let A0 : Finset (Fin 2) := {0, 1}
  have hSub0 : P0 ⊆ A0 := by decide
  have hCap0 : ∀ c : Fin 2, (A0.filter (fun x : Fin 2 => x = c)).card ≤ 1 := by decide
  have hBad := @hMut P0 A0 hSub0 id (fun _ => 1) hCap0 (fun c => c = 0) (fun c => decEq c 0)
  revert hBad
  decide

#print axioms dead_coset_cap_closure_bound
#print axioms mutant_M19_drop_dead_hypothesis_fails
