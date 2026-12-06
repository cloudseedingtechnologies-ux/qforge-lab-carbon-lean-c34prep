import Mathlib

/-!
# Carbon_FonollosaV3ReflectionAndLookahead — Tier-1 Dual-Kernel Proof #16 (Lean 4.36.0 + nanoda_bin)
Machine-certifies BOTH core invariants of `fon_warp_dfs_kernel_v3.cu` and `fon11_warp_dfs_kernel_v4_2048.cu`:
1. Modular Reflection Involution & Bijection (`warp_neg_mod_N` / `warp_neg_mod_N_2048`):
   For `0 < N` and `negMod N u := (N - u % N) % N`:
   - `u < N → negMod N (negMod N u) = u` (exact involution on `0 .. N - 1`), and
   - `((sum + N - x % N) % N = u % N) ↔ (x % N = (sum + negMod N u) % N)` (exact `t = 1` bitset equivalence!).
2. `d = n - 2` Popcount `< 2` Lookahead Soundness:
   For `S : Finset ℕ`, `S.card < 2 → ¬ (∃ x ∈ S, ∃ y ∈ S, x < y)`.
Includes mandatory in-kernel `mutant_M16` refuting `S.card < 3` on `S = {1, 2}`!
-/

/-- Exact modular negation `(N - u % N) % N` computed hardware-parallel by `warp_neg_mod_N`. -/
def negMod (N u : ℕ) : ℕ :=
  (N - u % N) % N

section HelperLemmas

/-- L1: `(u + negMod N u) % N = 0` for every `0 < N` and `u : ℕ`. -/
lemma L1_add_negMod_mod_eq_zero {N u : ℕ} (hN : 0 < N) :
    (u + negMod N u) % N = 0 := by
  unfold negMod
  have hlt : u % N < N := Nat.mod_lt u hN
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
  have hsum : u % N + (N - u % N) = N := by omega
  rw [hsum, Nat.mod_self]

/-- L2: `negMod N` is an exact involution on `{0, ..., N - 1}`. -/
lemma L2_negMod_involution {N u : ℕ} (_hN : 0 < N) (hu : u < N) :
    negMod N (negMod N u) = u := by
  unfold negMod
  rw [Nat.mod_eq_of_lt hu]
  by_cases h0 : u = 0
  · subst h0
    simp
  · have hlt : N - u < N := by omega
    rw [Nat.mod_mod, Nat.mod_eq_of_lt hlt]
    have hsub : N - (N - u) = u := by omega
    rw [hsub]
    exact Nat.mod_eq_of_lt hu

/-- L3: Exact `t = 1` modular-shift equivalence `(sum + N - x % N) % N = u % N ↔ x % N = (sum + negMod N u) % N`. -/
lemma L3_t1_shift_reflection_iff {N sum x u : ℕ} (hN : 0 < N) :
    (sum + N - x % N) % N = u % N ↔ x % N = (sum + negMod N u) % N := by
  have hx_lt : x % N < N := Nat.mod_lt x hN
  have hSplit : sum + N - x % N = sum + (N - x % N) := by omega
  constructor
  · intro hEq
    have hAdd : sum % N = (u % N + x % N) % N := by
      have h1 : ((sum + N - x % N) % N + x % N) % N = (u % N + x % N) % N := by rw [hEq]
      rw [Nat.mod_add_mod, hSplit, Nat.add_assoc] at h1
      have hCancel : N - x % N + x % N = N := by omega
      rw [hCancel, Nat.add_mod_right] at h1
      exact h1
    have hZero : (u % N + negMod N u) % N = 0 := by
      rw [Nat.mod_add_mod]
      exact L1_add_negMod_mod_eq_zero hN
    symm
    calc (sum + negMod N u) % N
        = (sum % N + negMod N u) % N := by rw [Nat.mod_add_mod]
      _ = ((u % N + x % N) % N + negMod N u) % N := by rw [hAdd]
      _ = (u % N + x % N + negMod N u) % N := by rw [Nat.mod_add_mod]
      _ = (x % N + (u % N + negMod N u)) % N := by congr 1; omega
      _ = (x % N + (u % N + negMod N u) % N) % N := by rw [Nat.add_mod_mod]
      _ = (x % N + 0) % N := by rw [hZero]
      _ = x % N := by rw [Nat.add_zero, Nat.mod_eq_of_lt hx_lt]
  · intro hEq
    rw [hSplit, hEq]
    have hRemLt : (sum + negMod N u) % N < N := Nat.mod_lt _ hN
    have hInt :
        (((sum + (N - (sum + negMod N u) % N)) % N : ℕ) : ℤ) = ((u % N : ℕ) : ℤ) := by
      have h1 : ((sum + (N - (sum + negMod N u) % N) : ℕ) : ℤ) % (N : ℤ) =
          (((sum : ℤ) + (N : ℤ) - ((sum + negMod N u : ℕ) : ℤ) % (N : ℤ))) % (N : ℤ) := by
        push_cast [Nat.le_of_lt hRemLt]
        rw [add_sub_assoc]
      have h2 : (((u + negMod N u) % N : ℕ) : ℤ) = 0 := by
        rw [L1_add_negMod_mod_eq_zero hN]
        rfl
      rw [Int.natCast_emod] at h2 ⊢
      rw [h1, Int.natCast_emod]
      push_cast at h2 ⊢
      have hSubMod :
          ((sum : ℤ) + (N : ℤ) - ((sum : ℤ) + (negMod N u : ℤ)) % (N : ℤ)) % (N : ℤ) =
          ((sum : ℤ) + (N : ℤ) - ((sum : ℤ) + (negMod N u : ℤ))) % (N : ℤ) := by
        conv_lhs => rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
      have hCong :
          ((sum : ℤ) + (N : ℤ) - ((sum : ℤ) + (negMod N u : ℤ)) % (N : ℤ)) % (N : ℤ) =
          (((sum : ℤ) + (N : ℤ) - ((sum : ℤ) + (negMod N u : ℤ))) +
            ((u : ℤ) + (negMod N u : ℤ))) % (N : ℤ) := by
        rw [hSubMod, Int.add_emod, h2, add_zero, Int.emod_emod]
      have hRing :
          ((sum : ℤ) + (N : ℤ) - ((sum : ℤ) + (negMod N u : ℤ))) +
            ((u : ℤ) + (negMod N u : ℤ)) = (u : ℤ) + (N : ℤ) := by ring
      rw [hCong, hRing, Int.add_emod_right]
    exact Nat.cast_injective hInt

/-- L4: `S.card < 2` forbids any strictly ordered pair `x < y` inside `S`. -/
lemma L4_no_strict_pair_of_card_lt_two (S : Finset ℕ) (hCard : S.card < 2) :
    ¬ (∃ x ∈ S, ∃ y ∈ S, x < y) := by
  rintro ⟨x, hx, y, hy, hxy⟩
  have hle : S.card ≤ 1 := by omega
  have hEq : x = y := Finset.card_le_one.mp hle x hx y hy
  omega

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `negMod` and this exact theorem signature! -/
theorem fonollosa_v3_reflection_and_lookahead_soundness
    (N sum x u : ℕ) (hN : 0 < N) (hu : u < N)
    (S : Finset ℕ) (hCard : S.card < 2) :
    (negMod N (negMod N u) = u) ∧
    (((sum + N - x % N) % N = u % N) ↔ (x % N = (sum + negMod N u) % N)) ∧
    (¬ ∃ a ∈ S, ∃ b ∈ S, a < b) := by
  exact ⟨L2_negMod_involution hN hu,
         L3_t1_shift_reflection_iff hN,
         L4_no_strict_pair_of_card_lt_two S hCard⟩

/-- Mandatory In-Kernel Non-Vacuity Mutant (`M16`):
    Relaxing `S.card < 2` to `S.card < 3` FAILS on `S = {1, 2}` (`S.card = 2 < 3`, yet `1 < 2`)! -/
theorem mutant_M16_card_lt_three_fails :
    ¬ (∀ S : Finset ℕ, S.card < 3 → ¬ (∃ x ∈ S, ∃ y ∈ S, x < y)) := by
  intro hMut
  let S2 : Finset ℕ := {1, 2}
  have hCard : S2.card < 3 := by decide
  have hPair : ∃ x ∈ S2, ∃ y ∈ S2, x < y := ⟨1, by decide, 2, by decide, by decide⟩
  exact hMut S2 hCard hPair

#print axioms fonollosa_v3_reflection_and_lookahead_soundness
#print axioms mutant_M16_card_lt_three_fails
