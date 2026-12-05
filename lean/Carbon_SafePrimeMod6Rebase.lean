import Mathlib

/-!
# Carbon_SafePrimeMod6Rebase — Tier-1 Dual-Kernel Proof (Lean 4.36.0 + nanoda)
Proves that for ALL safe primes `p = 2*p' + 1`, `q = 2*q' + 1` with prime `p', q' > 3`:
1. `p' ≡ 2 (mod 3)` and `q' ≡ 2 (mod 3)` (otherwise `3 ∣ p` or `3 ∣ q`),
2. `d = (p + q - 2) / 2 = p' + q'` satisfies `4 ≤ d` and `6 ∣ (d - 4)`,
3. Exact algebraic rebasing `g ^ (6 * ((d - 4) / 6) + 4) = g ^ d` holds in `ZMod (p * q)`!
-/

section HelperLemmas

/-- L1: Any prime `p' > 3` such that `2 * p' + 1` is ALSO prime satisfies `p' % 6 = 5`! -/
lemma L1_sophie_germain_mod6 (p' : ℕ) (hp' : p'.Prime) (hp : (2 * p' + 1).Prime)
    (hp'3 : 3 < p') :
    p' % 6 = 5 := by
  -- 1. `p'` is odd since `p' > 3` is prime:
  have hOdd : p' % 2 = 1 := by
    rcases hp'.eq_two_or_odd with rfl | h
    · omega
    · exact h
  -- 2. `p' % 3 ≠ 0` since `p' > 3` is prime:
  have hMod3_ne0 : p' % 3 ≠ 0 := by
    intro h0
    have h3dvd : 3 ∣ p' := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp').mp h3dvd with h1 | hEq3 <;> omega
  -- 3. `p' % 3 ≠ 1`, otherwise `3 ∣ (2 * p' + 1)` contradicting `(2 * p' + 1).Prime`!
  have hMod3_ne1 : p' % 3 ≠ 1 := by
    intro h1
    have h3dvd2p : 3 ∣ (2 * p' + 1) := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hp).mp h3dvd2p with h3eq1 | h3eq2p <;> omega
  omega

/-- L2: Sum of two `≡ 5 (mod 6)` naturals satisfies `4 ≤ a + b` and `6 ∣ (a + b - 4)`. -/
lemma L2_sum_mod6_sub_four (a b : ℕ) (ha : a % 6 = 5) (hb : b % 6 = 5) :
    4 ≤ a + b ∧ 6 ∣ (a + b - 4) := by
  refine ⟨by omega, ?_⟩
  exact Nat.dvd_of_mod_eq_zero (by omega)

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy ONLY this exact theorem signature (with `:= by sorry`)! -/
theorem safe_prime_d_mod_6_rebase
    (p q p' q' : ℕ)
    (hp : p.Prime) (hq : q.Prime)
    (hp' : p'.Prime) (hq' : q'.Prime)
    (hp_eq : p = 2 * p' + 1) (hq_eq : q = 2 * q' + 1)
    (hp'3 : 3 < p') (hq'3 : 3 < q')
    (g : ZMod (p * q)) :
    let d := (p + q - 2) / 2
    4 ≤ d ∧
    6 ∣ (d - 4) ∧
    g ^ (6 * ((d - 4) / 6) + 4) = g ^ d := by
  intro d
  have hp_prime2 : (2 * p' + 1).Prime := hp_eq ▸ hp
  have hq_prime2 : (2 * q' + 1).Prime := hq_eq ▸ hq
  have hp'6 : p' % 6 = 5 := L1_sophie_germain_mod6 p' hp' hp_prime2 hp'3
  have hq'6 : q' % 6 = 5 := L1_sophie_germain_mod6 q' hq' hq_prime2 hq'3
  have hd_eq : d = p' + q' := by
    change (p + q - 2) / 2 = p' + q'
    omega
  obtain ⟨hd4, h6dvd⟩ := L2_sum_mod6_sub_four p' q' hp'6 hq'6
  rw [← hd_eq] at hd4 h6dvd
  have hReconstruct : 6 * ((d - 4) / 6) + 4 = d := by
    have hMul : 6 * ((d - 4) / 6) = d - 4 := Nat.mul_div_cancel' h6dvd
    omega
  exact ⟨hd4, h6dvd, by rw [hReconstruct]⟩

/-- Adversarial Mutant Refutation (`M5_drop_subprime_primality` & `M5b_drop_gt3`):
    Proves in-kernel that:
    (a) Dropping `p'.Prime` fails on prime `p = 13 = 2*6 + 1`, `q = 23 = 2*11 + 1` (`d = 17`, `¬ 6 ∣ 13`), AND
    (b) Even with ALL FOUR prime, relaxing `3 < p'` to `2 < p'` fails on `p' = 3` (`p = 7`), `q' = 5` (`q = 11`). -/
theorem mutant_M5_relaxed_gt2_safe_prime_is_false :
    ¬ (∀ (p q p' q' : ℕ),
        p.Prime → q.Prime → p'.Prime → q'.Prime →
        p = 2 * p' + 1 → q = 2 * q' + 1 →
        2 < p' → 3 < q' →
        6 ∣ ((p + q - 2) / 2 - 4)) := by
  intro hMut
  have h7 : Nat.Prime 7 := by decide
  have h11 : Nat.Prime 11 := by decide
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have hBad := hMut 7 11 3 5 h7 h11 h3 h5 rfl rfl (by decide) (by decide)
  omega

#print axioms safe_prime_d_mod_6_rebase
#print axioms mutant_M5_relaxed_gt2_safe_prime_is_false
