import Mathlib

/-!
# Carbon_SimplexTriangleKillAndT2Bitmask — Tier-1 Dual-Kernel Proof #22 (Lean 4.36.0 + nanoda_bin)
Machine-certifies BOTH Wave 19 algorithmic breakthroughs:
1. `O(1)` Triangle-Inequality Coset Kill (`c35_z127_762_exact_d19.cpp` & `[[762, 30]]` `d_B = 43`):
   Over `ZMod 2`, if every nonzero `z ∈ K` satisfies `d_B ≤ hammingWt z` and particular vector `p`
   satisfies `max_wR < hammingWt p` and `hammingWt p + max_wR < d_B`, then EVERY `z ∈ K` (including
   `z = 0`!) satisfies `max_wR < hammingWt (p + z)`.
2. Bit-Exact `v4.3` `t = 2` Modular Doubling Partition (`fon11_warp_dfs_kernel_v4_3_2048.cu`):
   For `0 < N` and `x < N`, `(2 * x) % N` partitions exhaustively into `2 * x` (`2 * x < N`),
   `2 * (x - N / 2)` (`N % 2 = 0 ∧ N / 2 ≤ x`), and `2 * (x - (N / 2 + 1)) + 1` (`N % 2 = 1 ∧ N / 2 < x`).
Includes mandatory in-kernel `mutant_M22_drop_upper_bound_fails` (`0` extra axioms!).
-/

/-- Exact Hamming weight `|{a | w a ≠ 0}|` over `ZMod 2`. -/
def hammingWt {α : Type*} [Fintype α] (w : α → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun a : α => w a ≠ 0)).card

section HelperLemmas

/-- L1: Triangle inequality `hammingWt z ≤ hammingWt p + hammingWt (p + z)` over `ZMod 2`
    (proved pointwise via `Finset.card_filter` without requiring `[DecidableEq α]`). -/
lemma L1_hammingWt_le_add_right {α : Type*} [Fintype α] (p z : α → ZMod 2) :
    hammingWt z ≤ hammingWt p + hammingWt (p + z) := by
  simp only [hammingWt, Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun a _ => ?_)
  by_cases hp : p a = 0
  · have hpz : (p + z) a = z a := by
      rw [Pi.add_apply, hp, zero_add]
    rw [hpz]
    simp only [hp, ne_eq, not_true_eq_false, ↓reduceIte]
    omega
  · by_cases hz : z a = 0
    · simp only [hz, hp, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      omega
    · simp only [hz, hp, ne_eq, not_false_eq_true, ↓reduceIte]
      omega

/-- L2: `O(1)` Triangle-Inequality Coset Kill across `z = 0` and all nonzero `z ∈ K`. -/
lemma L2_triangle_coset_kill {α : Type*} [Fintype α]
    (K : Set (α → ZMod 2)) (d_B max_wR : ℕ) (p : α → ZMod 2)
    (hMinK : ∀ z ∈ K, z ≠ 0 → d_B ≤ hammingWt z)
    (hLo : max_wR < hammingWt p)
    (hHi : hammingWt p + max_wR < d_B) :
    ∀ z ∈ K, max_wR < hammingWt (p + z) := by
  intro z hzK
  by_cases hz0 : z = 0
  · rw [hz0, add_zero]
    exact hLo
  · have hd : d_B ≤ hammingWt z := hMinK z hzK hz0
    have hTri : hammingWt z ≤ hammingWt p + hammingWt (p + z) :=
      L1_hammingWt_le_add_right p z
    omega

/-- L3: Bit-exact `v4.3` `t = 2` modular doubling formulas and exhaustive 3-way coverage. -/
lemma L3_t2_doubling_partition (N x : ℕ) (_hN : 0 < N) (hx : x < N) :
    (2 * x < N → (2 * x) % N = 2 * x) ∧
    (N % 2 = 0 → N / 2 ≤ x → (2 * x) % N = 2 * (x - N / 2)) ∧
    (N % 2 = 1 → N / 2 < x → (2 * x) % N = 2 * (x - (N / 2 + 1)) + 1) ∧
    (2 * x < N ∨ (N % 2 = 0 ∧ N / 2 ≤ x) ∨ (N % 2 = 1 ∧ N / 2 < x)) := by
  refine ⟨fun hlt => Nat.mod_eq_of_lt hlt, ?_, ?_, by omega⟩
  · intro hEven hGe
    have hEq : 2 * x = 2 * (x - N / 2) + N := by omega
    have hLt : 2 * (x - N / 2) < N := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hLt]
  · intro hOdd hGt
    have hEq : 2 * x = (2 * (x - (N / 2 + 1)) + 1) + N := by omega
    have hLt : 2 * (x - (N / 2 + 1)) + 1 < N := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hLt]

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `hammingWt` and this exact theorem signature! -/
theorem simplex_triangle_kill_and_t2_bitmask_soundness
    {α : Type*} [Fintype α]
    (K : Set (α → ZMod 2)) (d_B max_wR : ℕ) (p : α → ZMod 2)
    (hMinK : ∀ z ∈ K, z ≠ 0 → d_B ≤ hammingWt z)
    (hLo : max_wR < hammingWt p)
    (hHi : hammingWt p + max_wR < d_B)
    (N x : ℕ) (hN : 0 < N) (hx : x < N) :
    (∀ z ∈ K, max_wR < hammingWt (p + z)) ∧
    (2 * x < N → (2 * x) % N = 2 * x) ∧
    (N % 2 = 0 → N / 2 ≤ x → (2 * x) % N = 2 * (x - N / 2)) ∧
    (N % 2 = 1 → N / 2 < x → (2 * x) % N = 2 * (x - (N / 2 + 1)) + 1) ∧
    (2 * x < N ∨ (N % 2 = 0 ∧ N / 2 ≤ x) ∨ (N % 2 = 1 ∧ N / 2 < x)) := by
  exact ⟨L2_triangle_coset_kill K d_B max_wR p hMinK hLo hHi,
         L3_t2_doubling_partition N x hN hx⟩

/-- Mandatory In-Kernel Non-Vacuity Mutant (`M22`):
    Dropping the upper bound `hammingWt p + max_wR < d_B` FAILS on `α = Fin 2` with
    `K = {fun _ => 1}`, `d_B = 2`, `max_wR = 0`, `p = fun _ => 1`: `hammingWt p = 2 > 0`,
    yet `z = p ∈ K` gives `hammingWt (p + z) = hammingWt 0 = 0`, NOT `> 0`! -/
theorem mutant_M22_drop_upper_bound_fails :
    ¬ (∀ (K : Set (Fin 2 → ZMod 2)) (d_B max_wR : ℕ) (p : Fin 2 → ZMod 2),
        (∀ z ∈ K, z ≠ 0 → d_B ≤ hammingWt z) →
        max_wR < hammingWt p →
        ∀ z ∈ K, max_wR < hammingWt (p + z)) := by
  intro hMut
  let ones : Fin 2 → ZMod 2 := fun _ => 1
  let K0 : Set (Fin 2 → ZMod 2) := {ones}
  have hWtOnes : hammingWt ones = 2 := by decide
  have hMinK : ∀ z ∈ K0, z ≠ 0 → 2 ≤ hammingWt z := by
    intro z hz _
    rw [Set.mem_singleton_iff.mp hz, hWtOnes]
  have hLo : 0 < hammingWt ones := by
    rw [hWtOnes]
    decide
  have hBad := hMut K0 2 0 ones hMinK hLo ones (Set.mem_singleton ones)
  have hCancel : ones + ones = 0 := by
    ext i
    exact CharTwo.add_self_eq_zero (ones i)
  rw [hCancel] at hBad
  have hWtZero : hammingWt (0 : Fin 2 → ZMod 2) = 0 := by decide
  omega

#print axioms simplex_triangle_kill_and_t2_bitmask_soundness
#print axioms mutant_M22_drop_upper_bound_fails
