import Mathlib

/-!
# Carbon_PrimePowerOrderLiftingLTE — Tier-1 Dual-Kernel Proof #29 (Lean 4.36.0 + nanoda_bin)
Zero-`sorry` machine certification (direct verified contrast to `2612.abc-vojta-announced-results`):
1. Exact Wieferich Ordinary-vs-Delayed Prime-Power Order Lifting (LTE):
   For any odd prime `p > 2`, `IsMulOrderMod p a r1`, exact Wieferich valuation defect `δ ≥ 1`
   (`p ^ δ ∣ (a ^ r1 - 1)` and `¬ (p ^ (δ + 1) ∣ (a ^ r1 - 1))`), and `k ≥ 1`,
   `IsMulOrderMod (p ^ k) a (r1 * p ^ (k - δ))` holds identically!
2. V164 Sub-Period GCD Factor Harvesting on `N = p ^ k * M`:
   If `a ^ q0 % p = 1 % p` and `a ^ q0 % N ≠ 1 % N`, then `g = Nat.gcd (a ^ q0 - 1) N`
   is a nontrivial proper divisor of `N` divisible by `p` (`1 < g ∧ g < N ∧ p ∣ g ∧ g ∣ N`).
3. Concrete V164 `mod 3, 9, 27` (`a = 2` ordinary vs `a = 8` delayed) corollary + mandatory
   in-kernel `mutant_M29_even_prime_p2_breaks_lte` refuting `p = 2` (`0` axioms!).
-/

/-- `IsMulOrderMod m a r` asserts `r > 0` is the exact multiplicative order of `a` modulo `m`. -/
def IsMulOrderMod (m a r : ℕ) : Prop :=
  0 < r ∧ a ^ r % m = 1 % m ∧ ∀ e : ℕ, 0 < e → a ^ e % m = 1 % m → r ∣ e

section HelperLemmas

/-- L1: Subtraction-free geometric series identity `y * (∑_{j < n} (1 + y)^j) + 1 = (1 + y)^n`. -/
lemma L1_geom_sum_one_add (y n : ℕ) :
    y * (∑ j ∈ Finset.range n, (1 + y) ^ j) + 1 = (1 + y) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    calc y * ((∑ j ∈ Finset.range m, (1 + y) ^ j) + (1 + y) ^ m) + 1
        = (y * (∑ j ∈ Finset.range m, (1 + y) ^ j) + 1) + y * (1 + y) ^ m := by ring
      _ = (1 + y) ^ m + y * (1 + y) ^ m := by rw [ih]
      _ = (1 + y) ^ m * (1 + y) := by ring
      _ = (1 + y) ^ (m + 1) := (pow_succ (1 + y) m).symm

/-- L2: Elementary second-order Taylor remainder `(1 + y)^j = 1 + j * y + y^2 * q` in `ℕ`. -/
lemma L2_one_add_pow_taylor (y j : ℕ) :
    ∃ q : ℕ, (1 + y) ^ j = 1 + j * y + y ^ 2 * q := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨m + q + y * q, ?_⟩
    rw [pow_succ, hq]
    ring

/-- L3: Summed Taylor remainder across `j ∈ Finset.range n`. -/
lemma L3_sum_one_add_pow_taylor (y n : ℕ) :
    ∃ Q : ℕ, (∑ j ∈ Finset.range n, (1 + y) ^ j) =
      n + y * (∑ j ∈ Finset.range n, j) + y ^ 2 * Q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    rcases ih with ⟨Q, hQ⟩
    rcases L2_one_add_pow_taylor y m with ⟨qm, hqm⟩
    refine ⟨Q + qm, ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hQ, hqm]
    ring

/-- L4: Odd-range triangular sum `∑_{j < 2m + 1} j = (2m + 1) * m` without `ℕ` division. -/
lemma L4_sum_range_odd (m : ℕ) :
    (∑ j ∈ Finset.range (2 * m + 1), j) = (2 * m + 1) * m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hStep : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [hStep, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-- L5: Exact `p`-adic LTE Prime Step for all odd primes `p > 2` and all valuations `s ≥ 1`:
    `v_p(x - 1) = s ⟹ v_p(x ^ p - 1) = s + 1`. -/
lemma L5_lte_prime_step {p s x : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hs : 1 ≤ s) (hx : 1 ≤ x)
    (hDvd : p ^ s ∣ (x - 1)) (hNotDvd : ¬ (p ^ (s + 1) ∣ (x - 1))) :
    (p ^ (s + 1) ∣ (x ^ p - 1)) ∧ ¬ (p ^ (s + 2) ∣ (x ^ p - 1)) := by
  have hOdd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  let m : ℕ := p / 2
  have hp_eq : p = 2 * m + 1 := by omega
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, s = t + 1 := ⟨s - 1, by omega⟩
  rcases hDvd with ⟨u, hu⟩
  have hu_ndvd : ¬ (p ∣ u) := by
    rintro ⟨v, rfl⟩
    apply hNotDvd
    refine ⟨v, ?_⟩
    rw [hu, pow_succ]
    ring
  set y : ℕ := x - 1
  have hxy : 1 + y = x := by omega
  have hGeom : y * (∑ j ∈ Finset.range p, (1 + y) ^ j) + 1 = x ^ p := by
    rw [← hxy]
    exact L1_geom_sum_one_add y p
  have hxp_sub : x ^ p - 1 = y * (∑ j ∈ Finset.range p, (1 + y) ^ j) := by omega
  rcases L3_sum_one_add_pow_taylor y p with ⟨Q, hQ⟩
  have hSumOdd : (∑ j ∈ Finset.range p, j) = p * m := by
    rw [hp_eq]
    exact L4_sum_range_odd m
  rw [hSumOdd] at hQ
  let W : ℕ := 1 + p * (p ^ t * u * m + (p ^ t) ^ 2 * u ^ 2 * Q)
  have hSumFactor : (∑ j ∈ Finset.range p, (1 + y) ^ j) = p * W := by
    have hy_eq : y = p * p ^ t * u := by
      rw [hu, pow_succ]
      ring
    rw [hQ, hy_eq]
    dsimp only [W]
    ring
  have hMainFactor : x ^ p - 1 = p ^ (t + 2) * (u * W) := by
    rw [hxp_sub, hSumFactor, hu, show p ^ (t + 2) = p ^ (t + 1) * p from pow_succ p (t + 1)]
    ring
  refine ⟨⟨u * W, hMainFactor⟩, ?_⟩
  have hW_ndvd : ¬ (p ∣ W) := by
    rintro ⟨k, hk⟩
    have hMod1 : W % p = 1 := by
      dsimp only [W]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have hMod0 : W % p = 0 := by rw [hk, Nat.mul_mod_right]
    omega
  have huW_ndvd : ¬ (p ∣ u * W) := fun h => (hp.dvd_mul.mp h).elim hu_ndvd hW_ndvd
  rintro ⟨z, hz⟩
  have hEq : p ^ (t + 2) * (u * W) = p ^ (t + 2) * (p * z) := by
    calc p ^ (t + 2) * (u * W) = x ^ p - 1 := hMainFactor.symm
      _ = p ^ (t + 3) * z := hz
      _ = p ^ (t + 2) * (p * z) := by
          rw [show p ^ (t + 3) = p ^ (t + 2) * p from pow_succ p (t + 2)]
          ring
  have hPowPos : 0 < p ^ (t + 2) := Nat.pos_of_ne_zero (pow_ne_zero (t + 2) (by omega))
  exact huW_ndvd ⟨z, Nat.mul_left_cancel hPowPos hEq⟩

/-- L6: Tower LTE induction `v_p(x ^ (p ^ m) - 1) = δ + m` for `m : ℕ`. -/
lemma L6_lte_tower_induction {p δ x : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hδ : 1 ≤ δ) (hx : 1 ≤ x)
    (hDvd : p ^ δ ∣ (x - 1)) (hNotDvd : ¬ (p ^ (δ + 1) ∣ (x - 1))) (m : ℕ) :
    (p ^ (δ + m) ∣ (x ^ (p ^ m) - 1)) ∧ ¬ (p ^ (δ + m + 1) ∣ (x ^ (p ^ m) - 1)) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, pow_zero, pow_one]
    exact ⟨hDvd, hNotDvd⟩
  | succ m ih =>
    rcases ih with ⟨hDvdM, hNotDvdM⟩
    have hxPos : 1 ≤ x ^ (p ^ m) :=
      Nat.pos_of_ne_zero (pow_ne_zero (p ^ m) (by omega))
    have hStep := L5_lte_prime_step hp hp2 (by omega : 1 ≤ δ + m) hxPos hDvdM hNotDvdM
    have hPowEq : x ^ (p ^ (m + 1)) = (x ^ (p ^ m)) ^ p := by
      rw [pow_succ, pow_mul]
    rw [hPowEq, show δ + (m + 1) = δ + m + 1 by omega]
    exact hStep

/-- L7: Coprime exponent preservation `¬ (p ∣ c) ⟹ ¬ (p ^ (s + 1) ∣ (z ^ c - 1))` for `s ≥ 1`. -/
lemma L7_lte_coprime_no_gain {p s z c : ℕ} (hp : Nat.Prime p)
    (hs : 1 ≤ s) (hz : 1 ≤ z)
    (hDvd : p ^ s ∣ (z - 1)) (hNotDvd : ¬ (p ^ (s + 1) ∣ (z - 1)))
    (hc : ¬ (p ∣ c)) :
    ¬ (p ^ (s + 1) ∣ (z ^ c - 1)) := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, s = t + 1 := ⟨s - 1, by omega⟩
  rcases hDvd with ⟨u, hu⟩
  have hu_ndvd : ¬ (p ∣ u) := by
    rintro ⟨v, rfl⟩
    apply hNotDvd
    refine ⟨v, ?_⟩
    rw [hu, pow_succ]
    ring
  set y : ℕ := z - 1
  have hzy : 1 + y = z := by omega
  rcases L2_one_add_pow_taylor y c with ⟨q, hq⟩
  rw [hzy] at hq
  have hzc_sub : z ^ c - 1 = p ^ (t + 1) * (c * u + p * (p ^ t * u ^ 2 * q)) := by
    have h1 : z ^ c - 1 = c * y + y ^ 2 * q := by omega
    rw [h1, hu, show p ^ (t + 1) = p ^ t * p from pow_succ p t]
    ring
  rintro ⟨w, hw⟩
  have hEq : p ^ (t + 1) * (c * u + p * (p ^ t * u ^ 2 * q)) = p ^ (t + 1) * (p * w) := by
    calc p ^ (t + 1) * (c * u + p * (p ^ t * u ^ 2 * q))
        = z ^ c - 1 := hzc_sub.symm
      _ = p ^ (t + 2) * w := hw
      _ = p ^ (t + 1) * (p * w) := by
          rw [show p ^ (t + 2) = p ^ (t + 1) * p from pow_succ p (t + 1)]
          ring
  have hPowPos : 0 < p ^ (t + 1) :=
    Nat.pos_of_ne_zero (pow_ne_zero (t + 1) hp.ne_zero)
  have hCancel : c * u + p * (p ^ t * u ^ 2 * q) = p * w :=
    Nat.mul_left_cancel hPowPos hEq
  have hp_cu : p ∣ c * u := by
    have hSumDvd : p ∣ (c * u + p * (p ^ t * u ^ 2 * q)) := ⟨w, hCancel⟩
    exact (Nat.dvd_add_iff_left (dvd_mul_right p _)).mpr hSumDvd
  exact (hp.dvd_mul.mp hp_cu).elim hc hu_ndvd

/-- L8: Every `q > 0` factors as `p ^ m * c` with `¬ (p ∣ c)` for `2 ≤ p`. -/
lemma L8_extract_prime_pow {p : ℕ} (hp2 : 2 ≤ p) :
    ∀ q : ℕ, 0 < q → ∃ m c : ℕ, q = p ^ m * c ∧ ¬ (p ∣ c) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq
    by_cases hDvd : p ∣ q
    · rcases hDvd with ⟨q', rfl⟩
      have hq'Pos : 0 < q' := Nat.pos_of_mul_pos_left hq
      have hlt : q' < p * q' := by nlinarith
      obtain ⟨m, c, rfl, hc⟩ := ih q' hlt hq'Pos
      refine ⟨m + 1, c, ?_, hc⟩
      rw [pow_succ]
      ring
    · exact ⟨0, q, by simp, hDvd⟩

/-- L9: Equivalence `X % M = 1 % M ↔ M ∣ (X - 1)` for `1 < M` and `1 ≤ X`. -/
lemma L9_mod_eq_one_iff_dvd_sub_one {M X : ℕ} (hM : 1 < M) (hX : 1 ≤ X) :
    X % M = 1 % M ↔ M ∣ (X - 1) := by
  rw [Nat.mod_eq_of_lt hM]
  constructor
  · intro hMod
    have hDiv := Nat.div_add_mod X M
    refine ⟨X / M, ?_⟩
    omega
  · rintro ⟨k, hk⟩
    have hEq : X = 1 + M * k := by omega
    rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hM]

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `IsMulOrderMod` and this exact theorem signature! -/
theorem wieferich_prime_power_order_lifting_and_subperiod_gcd
    (p a r1 δ k : ℕ)
    (hp : Nat.Prime p) (hp2 : 2 < p)
    (hδ : 1 ≤ δ) (hk : 1 ≤ k)
    (hBaseOrd : IsMulOrderMod p a r1)
    (hDefectDvd : p ^ δ ∣ (a ^ r1 - 1))
    (hDefectExact : ¬ (p ^ (δ + 1) ∣ (a ^ r1 - 1)))
    (M q0 : ℕ) (hM : 0 < M)
    (hSubHit : a ^ q0 % p = 1 % p)
    (hNonTrivN : a ^ q0 % (p ^ k * M) ≠ 1 % (p ^ k * M)) :
    IsMulOrderMod (p ^ k) a (r1 * p ^ (k - δ)) ∧
    (let g := Nat.gcd (a ^ q0 - 1) (p ^ k * M)
     g ∣ (p ^ k * M) ∧ p ∣ g ∧ 1 < g ∧ g < p ^ k * M) := by
  have haNe0 : a ≠ 0 := by
    intro ha0
    have hMod := hBaseOrd.2.1
    rw [ha0, zero_pow (Nat.ne_of_gt hBaseOrd.1), Nat.zero_mod,
        Nat.mod_eq_of_lt (by omega : 1 < p)] at hMod
    omega
  have haPow1 : ∀ e : ℕ, 1 ≤ a ^ e :=
    fun e => Nat.pos_of_ne_zero (pow_ne_zero e haNe0)
  have hpk_gt1 : 1 < p ^ k := by
    have h1 : p ≤ p ^ k := by simpa using Nat.pow_le_pow_right (by omega : 0 < p) hk
    omega
  constructor
  · -- Part 1: Exact Prime-Power Multiplicative Order `r1 * p ^ (k - δ)`
    have hOrdPos : 0 < r1 * p ^ (k - δ) :=
      Nat.mul_pos hBaseOrd.1 (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
    refine ⟨hOrdPos, ?_, ?_⟩
    · rw [L9_mod_eq_one_iff_dvd_sub_one hpk_gt1 (haPow1 _), pow_mul]
      have hTower := (L6_lte_tower_induction hp hp2 hδ (haPow1 r1)
        hDefectDvd hDefectExact (k - δ)).1
      have hLe : k ≤ δ + (k - δ) := by omega
      exact dvd_trans (pow_dvd_pow p hLe) hTower
    · intro e hePos heMod
      have hpk_dvd : p ^ k ∣ (a ^ e - 1) :=
        (L9_mod_eq_one_iff_dvd_sub_one hpk_gt1 (haPow1 e)).mp heMod
      have hp_dvd_pk : p ∣ p ^ k := dvd_pow_self p (by omega)
      have heModP : a ^ e % p = 1 % p :=
        (L9_mod_eq_one_iff_dvd_sub_one (by omega) (haPow1 e)).mpr (dvd_trans hp_dvd_pk hpk_dvd)
      have hr1_dvd_e : r1 ∣ e := hBaseOrd.2.2 e hePos heModP
      rcases hr1_dvd_e with ⟨q, rfl⟩
      have hqPos : 0 < q := Nat.pos_of_mul_pos_left hePos
      obtain ⟨m, c, rfl, hc⟩ := L8_extract_prime_pow (by omega : 2 ≤ p) q hqPos
      obtain ⟨hDvdM, hNotDvdM⟩ := L6_lte_tower_induction hp hp2 hδ (haPow1 r1)
        hDefectDvd hDefectExact m
      have hPowRewrite : a ^ (r1 * (p ^ m * c)) = ((a ^ r1) ^ (p ^ m)) ^ c := by
        rw [← mul_assoc, pow_mul, pow_mul]
      rw [hPowRewrite] at hpk_dvd
      have hNotNext : ¬ (p ^ (δ + m + 1) ∣ (((a ^ r1) ^ (p ^ m)) ^ c - 1)) :=
        L7_lte_coprime_no_gain hp (by omega)
          (Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.ne_of_gt (haPow1 r1)))) hDvdM hNotDvdM hc
      have hk_le : k ≤ δ + m := by
        by_contra hGt
        have hGe : δ + m + 1 ≤ k := by omega
        exact hNotNext (dvd_trans (pow_dvd_pow p hGe) hpk_dvd)
      have hSubLe : k - δ ≤ m := by omega
      refine ⟨p ^ (m - (k - δ)) * c, ?_⟩
      have hPowSplit : p ^ m = p ^ (k - δ) * p ^ (m - (k - δ)) := by
        rw [← pow_add, show (k - δ) + (m - (k - δ)) = m by omega]
      rw [hPowSplit]
      ring
  · -- Part 2: V164 Sub-Period GCD Proper-Factor Harvesting on `N = p ^ k * M`
    dsimp only
    set N : ℕ := p ^ k * M
    set g : ℕ := Nat.gcd (a ^ q0 - 1) N
    have hN_gt1 : 1 < N := by
      dsimp only [N]
      nlinarith
    have hg_dvd_N : g ∣ N := Nat.gcd_dvd_right (a ^ q0 - 1) N
    have hp_dvd_sub : p ∣ (a ^ q0 - 1) :=
      (L9_mod_eq_one_iff_dvd_sub_one (by omega) (haPow1 q0)).mp hSubHit
    have hp_dvd_N : p ∣ N := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) M
    have hp_dvd_g : p ∣ g := Nat.dvd_gcd hp_dvd_sub hp_dvd_N
    have hgPos : 0 < g := by
      by_contra h0
      have hg0 : g = 0 := by omega
      have hN0 : N = 0 := Nat.eq_zero_of_zero_dvd (hg0 ▸ hg_dvd_N)
      omega
    have h1_lt_g : 1 < g := by
      have hp_le_g : p ≤ g := Nat.le_of_dvd hgPos hp_dvd_g
      omega
    have hg_le_N : g ≤ N := Nat.le_of_dvd (by omega) hg_dvd_N
    have hg_ne_N : g ≠ N := by
      intro hEqN
      have hN_dvd_sub : N ∣ (a ^ q0 - 1) := hEqN ▸ Nat.gcd_dvd_left (a ^ q0 - 1) N
      have hModN : a ^ q0 % N = 1 % N :=
        (L9_mod_eq_one_iff_dvd_sub_one hN_gt1 (haPow1 q0)).mpr hN_dvd_sub
      exact hNonTrivN hModN
    exact ⟨hg_dvd_N, hp_dvd_g, h1_lt_g, lt_of_le_of_ne hg_le_N hg_ne_N⟩

/-- Concrete V164 Anchor Corollary:
    Directly instantiates our theorem to certify ordinary lifting `a = 2` (`δ = 1` => orders `2, 6, 18`
    mod `3, 9, 27`) vs Wieferich delayed lifting `a = 8` (`δ = 2` => orders `2, 2, 6` mod `3, 9, 27`)! -/
theorem v164_mod27_ordinary_vs_delayed_orders :
    (IsMulOrderMod 3 2 2 ∧ IsMulOrderMod 9 2 6 ∧ IsMulOrderMod 27 2 18) ∧
    (IsMulOrderMod 3 8 2 ∧ IsMulOrderMod 9 8 2 ∧ IsMulOrderMod 27 8 6) := by
  have hBase2 : IsMulOrderMod 3 2 2 := by
    refine ⟨by decide, by decide, ?_⟩
    intro e _ heMod
    by_contra hNotEven
    have hPowEven : ∀ q : ℕ, 2 ^ (2 * q) % 3 = 1 := by
      intro q; induction q with
      | zero => rfl
      | succ q ih =>
        rw [show 2 * (q + 1) = 2 * q + 2 by omega, pow_add, Nat.mul_mod, ih]
        decide
    have heOdd : e = 2 * (e / 2) + 1 := by omega
    rw [heOdd, pow_add, Nat.mul_mod, hPowEven (e / 2)] at heMod
    revert heMod
    decide
  have hBase8 : IsMulOrderMod 3 8 2 := by
    refine ⟨by decide, by decide, ?_⟩
    intro e _ heMod
    by_contra hNotEven
    have hPowEven : ∀ q : ℕ, 8 ^ (2 * q) % 3 = 1 := by
      intro q; induction q with
      | zero => rfl
      | succ q ih =>
        rw [show 2 * (q + 1) = 2 * q + 2 by omega, pow_add, Nat.mul_mod, ih]
        decide
    have heOdd : e = 2 * (e / 2) + 1 := by omega
    rw [heOdd, pow_add, Nat.mul_mod, hPowEven (e / 2)] at heMod
    revert heMod
    decide
  have h2_9 := (wieferich_prime_power_order_lifting_and_subperiod_gcd
    3 2 2 1 2 (by decide) (by decide) le_rfl (by decide) hBase2
    (by decide) (by decide) 5 2 (by decide) (by decide) (by decide)).1
  have h2_27 := (wieferich_prime_power_order_lifting_and_subperiod_gcd
    3 2 2 1 3 (by decide) (by decide) le_rfl (by decide) hBase2
    (by decide) (by decide) 5 2 (by decide) (by decide) (by decide)).1
  have h8_9 := (wieferich_prime_power_order_lifting_and_subperiod_gcd
    3 8 2 2 2 (by decide) (by decide) (by decide) (by decide) hBase8
    (by decide) (by decide) 5 2 (by decide) (by decide) (by decide)).1
  have h8_27 := (wieferich_prime_power_order_lifting_and_subperiod_gcd
    3 8 2 2 3 (by decide) (by decide) (by decide) (by decide) hBase8
    (by decide) (by decide) 5 2 (by decide) (by decide) (by decide)).1
  exact ⟨⟨hBase2, h2_9, h2_27⟩, ⟨hBase8, h8_9, h8_27⟩⟩

/-- Mandatory In-Kernel Non-Vacuity Mutant (`M29`):
    Dropping `2 < p` (allowing even prime `p = 2`) FAILS at `p = 2, a = 3, r1 = 1, δ = 1, k = 3`:
    `3 ^ 1 - 1 = 2` has exact 2-adic valuation `δ = 1`, yet `ord_8(3) = 2 ≠ 1 * 2 ^ (3 - 1) = 4`! -/
theorem mutant_M29_even_prime_p2_breaks_lte :
    ¬ (∀ (p a r1 δ k : ℕ),
        Nat.Prime p → 1 ≤ δ → 1 ≤ k →
        IsMulOrderMod p a r1 →
        p ^ δ ∣ (a ^ r1 - 1) →
        ¬ (p ^ (δ + 1) ∣ (a ^ r1 - 1)) →
        IsMulOrderMod (p ^ k) a (r1 * p ^ (k - δ))) := by
  intro hMut
  have hOrd2 : IsMulOrderMod 2 3 1 :=
    ⟨by decide, by decide, fun e _ _ => one_dvd e⟩
  have hBad := hMut 2 3 1 1 3 (by decide) le_rfl (by decide) hOrd2 (by decide) (by decide)
  have hDiv : (1 * 2 ^ (3 - 1)) ∣ 2 := hBad.2.2 2 (by decide) (by decide)
  revert hDiv
  decide

#print axioms wieferich_prime_power_order_lifting_and_subperiod_gcd
#print axioms v164_mod27_ordinary_vs_delayed_orders
#print axioms mutant_M29_even_prime_p2_breaks_lte
