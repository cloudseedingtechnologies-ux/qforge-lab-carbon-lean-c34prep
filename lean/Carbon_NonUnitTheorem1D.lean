import Mathlib

/-!
# Carbon_NonUnitTheorem1D — Tier-1 Dual-Kernel Proof (Lean 4.36.0 + nanoda)
Formalizes BOTH parts of Track 1 Theorem 1.D for Non-Unit Fonollosa Search:
1. Mod-6 Bipartite Clique-Cover Law: On `N = 2^a * 3^b * q^c`, if `gcd(|x - y|, N) > 1`
   and `(x - y) % 6 ∈ {1, 5}`, then `q ∣ (x - y)` (forcing identical mod-`q` residue!).
2. Universal Subgroup Reduction Law: If `A ⊆ ZMod (d * M)` lies inside the `0`-subgroup
   `{z | z.val % d = 0}` and `ValidFonSet (d * M) m A` holds, then dividing by `d`
   produces an exact `ValidFonSet M m A_quot`!
-/

def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

section HelperLemmas

/-- L1: Any integer `δ` with `δ % 6 = 1 ∨ δ % 6 = 5` is coprime to `2` and `3`. -/
lemma L1_coprime_two_three_of_mod6 (δ : ℕ) (h6 : δ % 6 = 1 ∨ δ % 6 = 5) :
    Nat.Coprime 2 δ ∧ Nat.Coprime 3 δ := by
  constructor
  · rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h2; omega
  · rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3; omega

/-- L2: Prime divisor of `gcd(δ, 2^a * 3^b * q^c)` when `gcd > 1` and `gcd(δ, 6) = 1` must equal `q`! -/
lemma L2_prime_q_divides_of_mod6
    (a b c q δ : ℕ) (hq : q.Prime)
    (h6 : δ % 6 = 1 ∨ δ % 6 = 5)
    (hGcd : 1 < Nat.gcd δ (2 ^ a * 3 ^ b * q ^ c)) :
    q ∣ δ := by
  obtain ⟨hc2, hc3⟩ := L1_coprime_two_three_of_mod6 δ h6
  set g := Nat.gcd δ (2 ^ a * 3 ^ b * q ^ c)
  have hg_ne1 : g ≠ 1 := by omega
  obtain ⟨p, hp_prime, hp_dvd_g⟩ := Nat.exists_prime_and_dvd hg_ne1
  have hp_dvd_δ : p ∣ δ := dvd_trans hp_dvd_g (Nat.gcd_dvd_left _ _)
  have hp_dvd_N : p ∣ (2 ^ a * 3 ^ b * q ^ c) := dvd_trans hp_dvd_g (Nat.gcd_dvd_right _ _)
  rcases hp_prime.dvd_mul.mp hp_dvd_N with hp_23 | hp_qc
  · rcases hp_prime.dvd_mul.mp hp_23 with hp_2a | hp_3b
    · have hp2 : p ∣ 2 := hp_prime.dvd_of_dvd_pow hp_2a
      rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h1 | rfl
      · exact absurd h1 hp_prime.ne_one
      · exact absurd hp_dvd_δ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hc2)
    · have hp3 : p ∣ 3 := hp_prime.dvd_of_dvd_pow hp_3b
      rcases (Nat.dvd_prime Nat.prime_three).mp hp3 with h1 | rfl
      · exact absurd h1 hp_prime.ne_one
      · exact absurd hp_dvd_δ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hc3)
  · have hpq : p ∣ q := hp_prime.dvd_of_dvd_pow hp_qc
    rcases (Nat.dvd_prime hq).mp hpq with h1 | rfl
    · exact absurd h1 hp_prime.ne_one
    · exact hp_dvd_δ

/-- L3: Multiplication by `d` (`y ↦ (d * y.val : ZMod (d * M))`) is an injective additive homomorphism
    from `ZMod M` into `ZMod (d * M)`. -/
def scaleByDivisorHom (d M : ℕ) [NeZero d] [NeZero M] : ZMod M →+ ZMod (d * M) where
  toFun y := ((d * y.val : ℕ) : ZMod (d * M))
  map_zero' := by simp
  map_add' x y := by
    have hM : 0 < M := NeZero.pos M
    have hMod : (x + y).val = (x.val + y.val) % M := ZMod.val_add x y
    rw [hMod]
    have hDivEq : d * ((x.val + y.val) % M) + d * M * ((x.val + y.val) / M) =
                  d * (x.val + y.val) := by
      have h := Nat.mod_add_div (x.val + y.val) M
      nlinarith
    have hCast : ((d * (x.val + y.val) : ℕ) : ZMod (d * M)) =
                 ((d * ((x.val + y.val) % M) : ℕ) : ZMod (d * M)) := by
      rw [← hDivEq, Nat.cast_add, Nat.cast_mul (d * M), ZMod.natCast_self, zero_mul, add_zero]
    rw [← hCast, mul_add, Nat.cast_add]

lemma L4_scaleByDivisor_injective (d M : ℕ) [NeZero d] [NeZero M] :
    Function.Injective (scaleByDivisorHom d M) := by
  intro x y hEq
  have hd : 0 < d := NeZero.pos d
  have hM : 0 < M := NeZero.pos M
  have : NeZero (d * M) := ⟨Nat.mul_ne_zero (NeZero.ne d) (NeZero.ne M)⟩
  have hx_lt : d * x.val < d * M := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hd
  have hy_lt : d * y.val < d * M := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) hd
  have hValEq : (((d * x.val : ℕ) : ZMod (d * M))).val =
                (((d * y.val : ℕ) : ZMod (d * M))).val := congrArg ZMod.val hEq
  rw [ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt hy_lt] at hValEq
  have hxy_val : x.val = y.val := Nat.eq_of_mul_eq_mul_left hd hValEq
  exact ZMod.val_injective M hxy_val

end HelperLemmas

/-- Main Tier-1 Theorem (`Theorem 1.D`):
    Part 1: Mod-6 bipartite edge conflict (`δ % 6 ∈ {1, 5}`) + non-unit GCD (`gcd > 1`)
            forces `q ∣ δ` on every `ω(N) ≤ 3` modulus `2^a * 3^b * q^c`.
    Part 2: Pulling back a `ValidFonSet (d * M) m` supported on the image of `scaleByDivisorHom d M`
            yields an exact `ValidFonSet M m`! -/
theorem nonunit_mod6_clique_and_subgroup_reduction
    (a b c q d M m : ℕ) [NeZero d] [NeZero M] (hq : q.Prime) :
    (∀ δ : ℕ, (δ % 6 = 1 ∨ δ % 6 = 5) →
      1 < Nat.gcd δ (2 ^ a * 3 ^ b * q ^ c) → q ∣ δ) ∧
    (∀ B_quot : Finset (ZMod M),
      ValidFonSet (d * M) m (B_quot.map ⟨scaleByDivisorHom d M, L4_scaleByDivisor_injective d M⟩) →
      ValidFonSet M m B_quot) := by
  refine ⟨fun δ h6 hG => L2_prime_q_divides_of_mod6 a b c q δ hq h6 hG, ?_⟩
  intro B_quot hValBig
  let emb : ZMod M ↪ ZMod (d * M) := ⟨scaleByDivisorHom d M, L4_scaleByDivisor_injective d M⟩
  refine ⟨by simpa [Finset.card_map] using hValBig.1, ?_⟩
  intro S hSupp hCard hSum
  let S_big : Multiset (ZMod (d * M)) := S.map (scaleByDivisorHom d M)
  have hSuppBig : ∀ z ∈ S_big, z ∈ B_quot.map emb := by
    intro z hz
    rcases Multiset.mem_map.mp hz with ⟨x, hxS, rfl⟩
    exact Finset.mem_map.mpr ⟨x, hSupp x hxS, rfl⟩
  have hCardBig : S_big.card = m := by simpa [S_big, Multiset.card_map] using hCard
  have hSumBig : S_big.sum = ∑ z ∈ B_quot.map emb, z := by
    have hMapSum1 : S_big.sum = scaleByDivisorHom d M S.sum :=
      (AddMonoidHom.map_multiset_sum (scaleByDivisorHom d M) S).symm
    have hMapSum2 : (∑ z ∈ B_quot.map emb, z) = scaleByDivisorHom d M (∑ x ∈ B_quot, x) := by
      rw [Finset.sum_map]
      exact (map_sum (scaleByDivisorHom d M) id B_quot).symm
    rw [hMapSum1, hMapSum2, hSum]
  have hEqBig : S_big = (B_quot.map emb).val := hValBig.2 S_big hSuppBig hCardBig hSumBig
  exact Multiset.map_injective (L4_scaleByDivisor_injective d M) hEqBig

/-- Adversarial Mutant Refutation (`M6_drop_nonunit_gcd_hypothesis`):
    Proves in-kernel on `N = 1008 = 2^4 * 3^2 * 7^1` (`q = 7`, `δ = 5`) that dropping
    `1 < Nat.gcd δ N` makes `q ∣ δ` FALSE! -/
theorem mutant_M6_missing_gcd_gt_one_is_false :
    ¬ (∀ (_a _b _c q δ : ℕ), q.Prime → (δ % 6 = 1 ∨ δ % 6 = 5) → q ∣ δ) := by
  intro hMut
  have h7 : Nat.Prime 7 := by decide
  have hBad := hMut 4 2 1 7 5 h7 (Or.inr (by decide))
  omega

#print axioms nonunit_mod6_clique_and_subgroup_reduction
#print axioms mutant_M6_missing_gcd_gt_one_is_false
