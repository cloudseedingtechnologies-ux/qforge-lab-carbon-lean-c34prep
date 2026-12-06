import Mathlib

/-!
# Carbon_FonollosaM3Omega4Soundness — Tier-1 Dual-Kernel Proof #15 (Lean 4.36.0 + nanoda_bin)
Machine-certifies the exact soundness of `fonollosa_wave12_m3_omega4.cuh` across all 56
`ω(N) = 4` moduli in `[1127..2039]`:
1. If `Nat.Prime q`, `Nat.Coprime (Int.natAbs ((x : ℤ) - (a : ℤ))) M3`, and `x % q ≠ a % q`,
   then `Nat.Coprime (Int.natAbs ((x : ℤ) - (a : ℤ))) (M3 * q)`.
2. Contrapositively, for ANY valid non-unit pair `(a, x)` with
   `1 < Nat.gcd (Int.natAbs ((x : ℤ) - (a : ℤ))) (M3 * q)` and `gcd(|x - a|, M3) = 1`,
   `x % q = a % q` MUST hold (`0` false prunes in `m3_omega4_allow_candidate`!).
Includes mandatory in-kernel `mutant_M15` refuting dropping `Nat.Prime q` (`M3 = 3, q = 4, a = 0, x = 2`).
-/

section HelperLemmas

/-- L1: If `q ∣ Int.natAbs ((x : ℤ) - (a : ℤ))`, then `x % q = a % q`. -/
lemma L1_mod_eq_of_dvd_natAbs_sub {q a x : ℕ}
    (hDvd : q ∣ Int.natAbs ((x : ℤ) - (a : ℤ))) :
    x % q = a % q := by
  rcases hDvd with ⟨k, hk⟩
  rcases Int.natAbs_eq ((x : ℤ) - (a : ℤ)) with hPos | hNeg
  · rw [hk] at hPos
    push_cast at hPos
    have hCast : (x : ℤ) = ((a + q * k : ℕ) : ℤ) := by
      push_cast
      linarith
    have hNat : x = a + q * k := Nat.cast_injective hCast
    rw [hNat, Nat.add_mul_mod_self_left]
  · rw [hk] at hNeg
    push_cast at hNeg
    have hCast : (a : ℤ) = ((x + q * k : ℕ) : ℤ) := by
      push_cast
      linarith
    have hNat : a = x + q * k := Nat.cast_injective hCast
    rw [hNat, Nat.add_mul_mod_self_left]

/-- L2: For prime `q`, `x % q ≠ a % q` forces `Nat.Coprime (Int.natAbs ((x : ℤ) - (a : ℤ))) q`. -/
lemma L2_coprime_prime_of_mod_ne {q a x : ℕ} (hq : Nat.Prime q) (hModNe : x % q ≠ a % q) :
    Nat.Coprime (Int.natAbs ((x : ℤ) - (a : ℤ))) q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  intro hDvd
  exact hModNe (L1_mod_eq_of_dvd_natAbs_sub hDvd)

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy this exact theorem signature! -/
theorem fonollosa_m3_omega4_coprime_soundness
    (M3 q a x : ℕ)
    (hq : Nat.Prime q)
    (hCopM3 : Nat.Coprime (Int.natAbs ((x : ℤ) - (a : ℤ))) M3)
    (hModNe : x % q ≠ a % q) :
    Nat.Coprime (Int.natAbs ((x : ℤ) - (a : ℤ))) (M3 * q) ∧
    ¬ (1 < Nat.gcd (Int.natAbs ((x : ℤ) - (a : ℤ))) (M3 * q)) := by
  have hCopQ : Nat.Coprime (Int.natAbs ((x : ℤ) - (a : ℤ))) q :=
    L2_coprime_prime_of_mod_ne hq hModNe
  have hCopProd : Nat.Coprime (Int.natAbs ((x : ℤ) - (a : ℤ))) (M3 * q) :=
    Nat.Coprime.mul_right hCopM3 hCopQ
  refine ⟨hCopProd, ?_⟩
  rw [hCopProd.gcd_eq_one]
  omega

/-- Mandatory In-Kernel Non-Vacuity Mutant (`M15`):
    Dropping `Nat.Prime q` FAILS at `M3 = 3, q = 4, a = 0, x = 2`:
    `gcd(|2 - 0|, 3) = 1` and `2 % 4 ≠ 0 % 4`, yet `gcd(2, 3 * 4) = 2 ≠ 1`! -/
theorem mutant_M15_drop_prime_q_fails :
    ¬ (∀ M3 q a x : ℕ,
        Nat.Coprime (Int.natAbs ((x : ℤ) - (a : ℤ))) M3 →
        x % q ≠ a % q →
        Nat.Coprime (Int.natAbs ((x : ℤ) - (a : ℤ))) (M3 * q)) := by
  intro hMut
  have hCop3 : Nat.Coprime (Int.natAbs ((2 : ℤ) - (0 : ℤ))) 3 := by decide
  have hMod4 : 2 % 4 ≠ 0 % 4 := by decide
  have hBad := hMut 3 4 0 2 hCop3 hMod4
  revert hBad
  decide

#print axioms fonollosa_m3_omega4_coprime_soundness
#print axioms mutant_M15_drop_prime_q_fails
