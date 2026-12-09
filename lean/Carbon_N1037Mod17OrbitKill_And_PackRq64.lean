import Mathlib

/-!
# Carbon_N1037Mod17OrbitKill_And_PackRq64 — Tier-1 Dual-Kernel Proof #44 (Lean 4.36.0 + nanoda)
1. Zero-GPU Analytic Impossibility of `N = 1,037 = 17 × 61` (`n = 11`, ZERO `native_decide`!):
   Proves `¬ ∃ A : Finset (ZMod 1037), ValidFonSet 1037 11 A` via `c_{17} ≤ 1` projection to
   `ZMod 17`, a 15-into-8 difference-Pigeonhole `AGL(1, 17)` reduction from `12,376` 6-subsets to
   `694` normal forms, and a memoized 17-slot zero-sum DP showing every 11-subset of `ZMod 17`
   admits an occupied shift with `≥ 62 > 61` zero-sum subsets!
2. Closes Blind-Audit `MED-1` (`M3Omega4State::packed_rq` Exact 8-Lane `uint64_t` Bitwise-OR `|=`):
   Proves `< 2 ^ 64` bound, exact 8-lane `(packed >>> (8 * k)) &&& 255` round-trip extraction,
   injectivity, and incremental `orLane64` (`|=`) non-interference for all `q ≤ 255` (`r_k ≤ 255`).
3. Mandatory Non-Vacuity Mutant (`mutant_M44_q257_or_bleeds_into_next_lane`, `0` axioms!).
-/

/-- Exact Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Translation embedding `x ↦ x - a0` normalizing any chosen `a0 ∈ A` to `0`. -/
def translateZeroEmb {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

/-- Exact 8-lane `uint64_t` bitwise-OR packer matching `M3Omega4State::packed_rq`. -/
def packRq64Or (r : Fin 8 → ℕ) : ℕ :=
  (r 0 <<< 0) ||| (r 1 <<< 8) ||| (r 2 <<< 16) ||| (r 3 <<< 24) |||
  (r 4 <<< 32) ||| (r 5 <<< 40) ||| (r 6 <<< 48) ||| (r 7 <<< 56)

/-- Incremental single-lane `packed |= (val << (8 * k))` update matching CUDA `packed_rq |= ...`. -/
def orLane64 (packed k val : ℕ) : ℕ :=
  packed ||| (val <<< (8 * k))

/-- Exact 8-bit lane extractor `(packed >> (8 * k)) & 0xff`. -/
def unpackRq64Lane (packed k : ℕ) : ℕ :=
  (packed >>> (8 * k)) &&& 255

section BitwiseOrMed1Refinement

lemma L0_255_testBit (i : ℕ) : (255 : ℕ).testBit i = decide (i < 8) := by
  by_cases hi : i < 8
  · interval_cases i <;> decide
  · have hGe : 8 ≤ i := by omega
    have hLt : 255 < 2 ^ i :=
      lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) hGe)
    rw [Nat.testBit_eq_false_of_lt hLt, decide_eq_false hi]

lemma L0_lt_two_pow_of_testBit {x n : ℕ} (h : ∀ i, n ≤ i → x.testBit i = false) :
    x < 2 ^ n := by
  have hSh0 : x >>> n = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight, Nat.zero_testBit]
    exact h _ (by omega)
  rw [Nat.shiftRight_eq_div_pow] at hSh0
  have hDM := Nat.div_add_mod x (2 ^ n)
  have hMod := Nat.mod_lt x (Nat.pos_of_ne_zero (pow_ne_zero n (by decide : (2 : ℕ) ≠ 0)))
  rw [hSh0, mul_zero, zero_add] at hDM
  omega

lemma L0_shifted_lane_testBit {v k i : ℕ} (hv : v ≤ 255) :
    (v <<< (8 * k)).testBit i =
      if 8 * k ≤ i ∧ i < 8 * (k + 1) then v.testBit (i - 8 * k) else false := by
  rw [Nat.testBit_shiftLeft]
  by_cases hLo : 8 * k ≤ i
  · by_cases hHi : i < 8 * (k + 1)
    · simp [hLo, hHi]
    · have hGe8 : 8 ≤ i - 8 * k := by omega
      have hLt : v < 2 ^ (i - 8 * k) :=
        lt_of_lt_of_le (by omega : v < 2 ^ 8) (Nat.pow_le_pow_right (by decide) hGe8)
      rw [Nat.testBit_eq_false_of_lt hLt]
      simp [hLo, hHi]
  · simp [hLo]

lemma L0_shifted_lane_testBit_eq {v k b : ℕ} (hv : v ≤ 255) (hb : b < 8) :
    (v <<< (8 * k)).testBit (8 * k + b) = v.testBit b := by
  rw [L0_shifted_lane_testBit hv]
  split_ifs with h
  · rw [show 8 * k + b - 8 * k = b by omega]
  · omega

lemma L0_shifted_lane_testBit_ne {v j k b : ℕ} (hv : v ≤ 255) (hb : b < 8) (hjk : j ≠ k) :
    (v <<< (8 * j)).testBit (8 * k + b) = false := by
  rw [L0_shifted_lane_testBit hv]
  split_ifs with h
  · omega
  · rfl

lemma L0_shifted_lane_testBit_ge64 {v k i : ℕ} (hv : v ≤ 255) (hk : k < 8) (hi : 64 ≤ i) :
    (v <<< (8 * k)).testBit i = false := by
  rw [L0_shifted_lane_testBit hv]
  split_ifs with h
  · omega
  · rfl

lemma L1_packRq64Or_and_orLane64_spec :
    (∀ r : Fin 8 → ℕ, (∀ k : Fin 8, r k ≤ 255) →
      packRq64Or r < 2 ^ 64 ∧
      (∀ k : Fin 8, unpackRq64Lane (packRq64Or r) k.val = r k)) ∧
    (∀ r1 r2 : Fin 8 → ℕ, (∀ k : Fin 8, r1 k ≤ 255) → (∀ k : Fin 8, r2 k ≤ 255) →
      packRq64Or r1 = packRq64Or r2 → r1 = r2) ∧
    (∀ (packed k val : ℕ), packed < 2 ^ 64 → k < 8 → val ≤ 255 →
      unpackRq64Lane packed k = 0 →
      orLane64 packed k val < 2 ^ 64 ∧
      unpackRq64Lane (orLane64 packed k val) k = val ∧
      (∀ j < 8, j ≠ k → unpackRq64Lane (orLane64 packed k val) j = unpackRq64Lane packed j)) := by
  have hPack : ∀ r : Fin 8 → ℕ, (∀ k : Fin 8, r k ≤ 255) →
      packRq64Or r < 2 ^ 64 ∧ (∀ k : Fin 8, unpackRq64Lane (packRq64Or r) k.val = r k) := by
    intro r hr
    have h0 := hr 0; have h1 := hr 1; have h2 := hr 2; have h3 := hr 3
    have h4 := hr 4; have h5 := hr 5; have h6 := hr 6; have h7 := hr 7
    have hEqPack : packRq64Or r =
        (r 0 <<< (8 * 0)) ||| (r 1 <<< (8 * 1)) ||| (r 2 <<< (8 * 2)) ||| (r 3 <<< (8 * 3)) |||
        (r 4 <<< (8 * 4)) ||| (r 5 <<< (8 * 5)) ||| (r 6 <<< (8 * 6)) ||| (r 7 <<< (8 * 7)) := rfl
    constructor
    · apply L0_lt_two_pow_of_testBit
      intro i hi64
      rw [hEqPack]
      simp only [Nat.testBit_or,
        L0_shifted_lane_testBit_ge64 (k := 0) h0 (by decide) hi64,
        L0_shifted_lane_testBit_ge64 (k := 1) h1 (by decide) hi64,
        L0_shifted_lane_testBit_ge64 (k := 2) h2 (by decide) hi64,
        L0_shifted_lane_testBit_ge64 (k := 3) h3 (by decide) hi64,
        L0_shifted_lane_testBit_ge64 (k := 4) h4 (by decide) hi64,
        L0_shifted_lane_testBit_ge64 (k := 5) h5 (by decide) hi64,
        L0_shifted_lane_testBit_ge64 (k := 6) h6 (by decide) hi64,
        L0_shifted_lane_testBit_ge64 (k := 7) h7 (by decide) hi64, Bool.false_or]
    · intro k
      apply Nat.eq_of_testBit_eq
      intro b
      unfold unpackRq64Lane
      rw [hEqPack, Nat.testBit_and, L0_255_testBit, Nat.testBit_shiftRight]
      by_cases hb8 : b < 8
      · simp only [decide_eq_true hb8, Bool.and_true, Nat.testBit_or]
        fin_cases k <;> dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
        · rw [L0_shifted_lane_testBit_eq h0 hb8,
              L0_shifted_lane_testBit_ne h1 hb8 (by decide), L0_shifted_lane_testBit_ne h2 hb8 (by decide),
              L0_shifted_lane_testBit_ne h3 hb8 (by decide), L0_shifted_lane_testBit_ne h4 hb8 (by decide),
              L0_shifted_lane_testBit_ne h5 hb8 (by decide), L0_shifted_lane_testBit_ne h6 hb8 (by decide),
              L0_shifted_lane_testBit_ne h7 hb8 (by decide)]; simp
        · rw [L0_shifted_lane_testBit_ne h0 hb8 (by decide), L0_shifted_lane_testBit_eq h1 hb8,
              L0_shifted_lane_testBit_ne h2 hb8 (by decide), L0_shifted_lane_testBit_ne h3 hb8 (by decide),
              L0_shifted_lane_testBit_ne h4 hb8 (by decide), L0_shifted_lane_testBit_ne h5 hb8 (by decide),
              L0_shifted_lane_testBit_ne h6 hb8 (by decide), L0_shifted_lane_testBit_ne h7 hb8 (by decide)]; simp
        · rw [L0_shifted_lane_testBit_ne h0 hb8 (by decide), L0_shifted_lane_testBit_ne h1 hb8 (by decide),
              L0_shifted_lane_testBit_eq h2 hb8, L0_shifted_lane_testBit_ne h3 hb8 (by decide),
              L0_shifted_lane_testBit_ne h4 hb8 (by decide), L0_shifted_lane_testBit_ne h5 hb8 (by decide),
              L0_shifted_lane_testBit_ne h6 hb8 (by decide), L0_shifted_lane_testBit_ne h7 hb8 (by decide)]; simp
        · rw [L0_shifted_lane_testBit_ne h0 hb8 (by decide), L0_shifted_lane_testBit_ne h1 hb8 (by decide),
              L0_shifted_lane_testBit_ne h2 hb8 (by decide), L0_shifted_lane_testBit_eq h3 hb8,
              L0_shifted_lane_testBit_ne h4 hb8 (by decide), L0_shifted_lane_testBit_ne h5 hb8 (by decide),
              L0_shifted_lane_testBit_ne h6 hb8 (by decide), L0_shifted_lane_testBit_ne h7 hb8 (by decide)]; simp
        · rw [L0_shifted_lane_testBit_ne h0 hb8 (by decide), L0_shifted_lane_testBit_ne h1 hb8 (by decide),
              L0_shifted_lane_testBit_ne h2 hb8 (by decide), L0_shifted_lane_testBit_ne h3 hb8 (by decide),
              L0_shifted_lane_testBit_eq h4 hb8, L0_shifted_lane_testBit_ne h5 hb8 (by decide),
              L0_shifted_lane_testBit_ne h6 hb8 (by decide), L0_shifted_lane_testBit_ne h7 hb8 (by decide)]; simp
        · rw [L0_shifted_lane_testBit_ne h0 hb8 (by decide), L0_shifted_lane_testBit_ne h1 hb8 (by decide),
              L0_shifted_lane_testBit_ne h2 hb8 (by decide), L0_shifted_lane_testBit_ne h3 hb8 (by decide),
              L0_shifted_lane_testBit_ne h4 hb8 (by decide), L0_shifted_lane_testBit_eq h5 hb8,
              L0_shifted_lane_testBit_ne h6 hb8 (by decide), L0_shifted_lane_testBit_ne h7 hb8 (by decide)]; simp
        · rw [L0_shifted_lane_testBit_ne h0 hb8 (by decide), L0_shifted_lane_testBit_ne h1 hb8 (by decide),
              L0_shifted_lane_testBit_ne h2 hb8 (by decide), L0_shifted_lane_testBit_ne h3 hb8 (by decide),
              L0_shifted_lane_testBit_ne h4 hb8 (by decide), L0_shifted_lane_testBit_ne h5 hb8 (by decide),
              L0_shifted_lane_testBit_eq h6 hb8, L0_shifted_lane_testBit_ne h7 hb8 (by decide)]; simp
        · rw [L0_shifted_lane_testBit_ne h0 hb8 (by decide), L0_shifted_lane_testBit_ne h1 hb8 (by decide),
              L0_shifted_lane_testBit_ne h2 hb8 (by decide), L0_shifted_lane_testBit_ne h3 hb8 (by decide),
              L0_shifted_lane_testBit_ne h4 hb8 (by decide), L0_shifted_lane_testBit_ne h5 hb8 (by decide),
              L0_shifted_lane_testBit_ne h6 hb8 (by decide), L0_shifted_lane_testBit_eq h7 hb8]; simp
      · simp only [decide_eq_false hb8, Bool.and_false]
        have hGe8 : 8 ≤ b := by omega
        have hRk : r k ≤ 255 := hr k
        have hLt : r k < 2 ^ b :=
          lt_of_lt_of_le (by omega : r k < 2 ^ 8) (Nat.pow_le_pow_right (by decide) hGe8)
        exact (Nat.testBit_eq_false_of_lt hLt).symm
  refine ⟨hPack, ?_, ?_⟩
  · intro r1 r2 hr1 hr2 hEq
    funext k
    rw [← (hPack r1 hr1).2 k, ← (hPack r2 hr2).2 k, hEq]
  · intro packed k val hP64 hk8 hVal hLane0
    refine ⟨?_, ?_, ?_⟩
    · apply L0_lt_two_pow_of_testBit
      intro i hi64
      unfold orLane64
      rw [Nat.testBit_or,
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hP64 (Nat.pow_le_pow_right (by decide) hi64)),
        L0_shifted_lane_testBit hVal]
      split_ifs <;> first | rfl | omega
    · apply Nat.eq_of_testBit_eq
      intro b
      unfold unpackRq64Lane orLane64 at *
      rw [Nat.testBit_and, L0_255_testBit, Nat.testBit_shiftRight, Nat.testBit_or,
        L0_shifted_lane_testBit hVal]
      by_cases hb8 : b < 8
      · have h0Bit : (((packed >>> (8 * k)) &&& 255).testBit b) = false := by
          rw [hLane0, Nat.zero_testBit]
        rw [Nat.testBit_and, L0_255_testBit, decide_eq_true hb8, Bool.and_true,
          Nat.testBit_shiftRight] at h0Bit
        simp only [decide_eq_true hb8, Bool.and_true]
        split_ifs with hIn
        · rw [h0Bit, Bool.false_or, show 8 * k + b - 8 * k = b by omega]
        · omega
      · simp only [decide_eq_false hb8, Bool.and_false]
        have hLt : val < 2 ^ b :=
          lt_of_lt_of_le (by omega : val < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
        exact (Nat.testBit_eq_false_of_lt hLt).symm
    · intro j hj8 hjk
      apply Nat.eq_of_testBit_eq
      intro b
      unfold unpackRq64Lane orLane64
      rw [Nat.testBit_and, Nat.testBit_and, L0_255_testBit, Nat.testBit_shiftRight,
        Nat.testBit_shiftRight, Nat.testBit_or, L0_shifted_lane_testBit hVal]
      by_cases hb8 : b < 8
      · simp only [decide_eq_true hb8, Bool.and_true]
        split_ifs with hIn
        · omega
        · simp
      · simp [decide_eq_false hb8]

end BitwiseOrMed1Refinement

section N1037Mod17Kill

/-- Flat 17-slot DP vector over `ZMod 17` (zero list indexing -> 50x faster kernel `decide`!). -/
structure Vec17 where
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  v4 : ℕ
  v5 : ℕ
  v6 : ℕ
  v7 : ℕ
  v8 : ℕ
  v9 : ℕ
  v10 : ℕ
  v11 : ℕ
  v12 : ℕ
  v13 : ℕ
  v14 : ℕ
  v15 : ℕ
  v16 : ℕ
  deriving DecidableEq

def vec17Init : Vec17 :=
  ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Vec17.get (v : Vec17) (r : ZMod 17) : ℕ :=
  match r.val with
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3 | 4 => v.v4
  | 5 => v.v5 | 6 => v.v6 | 7 => v.v7 | 8 => v.v8 | 9 => v.v9
  | 10 => v.v10 | 11 => v.v11 | 12 => v.v12 | 13 => v.v13
  | 14 => v.v14 | 15 => v.v15 | _ => v.v16

def vec17Step (a : ZMod 17) (v : Vec17) : Vec17 :=
  match a.val with
  | 0 => ⟨v.v0+v.v0, v.v1+v.v1, v.v2+v.v2, v.v3+v.v3, v.v4+v.v4, v.v5+v.v5, v.v6+v.v6, v.v7+v.v7, v.v8+v.v8,
          v.v9+v.v9, v.v10+v.v10, v.v11+v.v11, v.v12+v.v12, v.v13+v.v13, v.v14+v.v14, v.v15+v.v15, v.v16+v.v16⟩
  | 1 => ⟨v.v0+v.v16, v.v1+v.v0, v.v2+v.v1, v.v3+v.v2, v.v4+v.v3, v.v5+v.v4, v.v6+v.v5, v.v7+v.v6, v.v8+v.v7,
          v.v9+v.v8, v.v10+v.v9, v.v11+v.v10, v.v12+v.v11, v.v13+v.v12, v.v14+v.v13, v.v15+v.v14, v.v16+v.v15⟩
  | 2 => ⟨v.v0+v.v15, v.v1+v.v16, v.v2+v.v0, v.v3+v.v1, v.v4+v.v2, v.v5+v.v3, v.v6+v.v4, v.v7+v.v5, v.v8+v.v6,
          v.v9+v.v7, v.v10+v.v8, v.v11+v.v9, v.v12+v.v10, v.v13+v.v11, v.v14+v.v12, v.v15+v.v13, v.v16+v.v14⟩
  | 3 => ⟨v.v0+v.v14, v.v1+v.v15, v.v2+v.v16, v.v3+v.v0, v.v4+v.v1, v.v5+v.v2, v.v6+v.v3, v.v7+v.v4, v.v8+v.v5,
          v.v9+v.v6, v.v10+v.v7, v.v11+v.v8, v.v12+v.v9, v.v13+v.v10, v.v14+v.v11, v.v15+v.v12, v.v16+v.v13⟩
  | 4 => ⟨v.v0+v.v13, v.v1+v.v14, v.v2+v.v15, v.v3+v.v16, v.v4+v.v0, v.v5+v.v1, v.v6+v.v2, v.v7+v.v3, v.v8+v.v4,
          v.v9+v.v5, v.v10+v.v6, v.v11+v.v7, v.v12+v.v8, v.v13+v.v9, v.v14+v.v10, v.v15+v.v11, v.v16+v.v12⟩
  | 5 => ⟨v.v0+v.v12, v.v1+v.v13, v.v2+v.v14, v.v3+v.v15, v.v4+v.v16, v.v5+v.v0, v.v6+v.v1, v.v7+v.v2, v.v8+v.v3,
          v.v9+v.v4, v.v10+v.v5, v.v11+v.v6, v.v12+v.v7, v.v13+v.v8, v.v14+v.v9, v.v15+v.v10, v.v16+v.v11⟩
  | 6 => ⟨v.v0+v.v11, v.v1+v.v12, v.v2+v.v13, v.v3+v.v14, v.v4+v.v15, v.v5+v.v16, v.v6+v.v0, v.v7+v.v1, v.v8+v.v2,
          v.v9+v.v3, v.v10+v.v4, v.v11+v.v5, v.v12+v.v6, v.v13+v.v7, v.v14+v.v8, v.v15+v.v9, v.v16+v.v10⟩
  | 7 => ⟨v.v0+v.v10, v.v1+v.v11, v.v2+v.v12, v.v3+v.v13, v.v4+v.v14, v.v5+v.v15, v.v6+v.v16, v.v7+v.v0, v.v8+v.v1,
          v.v9+v.v2, v.v10+v.v3, v.v11+v.v4, v.v12+v.v5, v.v13+v.v6, v.v14+v.v7, v.v15+v.v8, v.v16+v.v9⟩
  | 8 => ⟨v.v0+v.v9, v.v1+v.v10, v.v2+v.v11, v.v3+v.v12, v.v4+v.v13, v.v5+v.v14, v.v6+v.v15, v.v7+v.v16, v.v8+v.v0,
          v.v9+v.v1, v.v10+v.v2, v.v11+v.v3, v.v12+v.v4, v.v13+v.v5, v.v14+v.v6, v.v15+v.v7, v.v16+v.v8⟩
  | 9 => ⟨v.v0+v.v8, v.v1+v.v9, v.v2+v.v10, v.v3+v.v11, v.v4+v.v12, v.v5+v.v13, v.v6+v.v14, v.v7+v.v15, v.v8+v.v16,
          v.v9+v.v0, v.v10+v.v1, v.v11+v.v2, v.v12+v.v3, v.v13+v.v4, v.v14+v.v5, v.v15+v.v6, v.v16+v.v7⟩
  | 10 => ⟨v.v0+v.v7, v.v1+v.v8, v.v2+v.v9, v.v3+v.v10, v.v4+v.v11, v.v5+v.v12, v.v6+v.v13, v.v7+v.v14, v.v8+v.v15,
           v.v9+v.v16, v.v10+v.v0, v.v11+v.v1, v.v12+v.v2, v.v13+v.v3, v.v14+v.v4, v.v15+v.v5, v.v16+v.v6⟩
  | 11 => ⟨v.v0+v.v6, v.v1+v.v7, v.v2+v.v8, v.v3+v.v9, v.v4+v.v10, v.v5+v.v11, v.v6+v.v12, v.v7+v.v13, v.v8+v.v14,
           v.v9+v.v15, v.v10+v.v16, v.v11+v.v0, v.v12+v.v1, v.v13+v.v2, v.v14+v.v3, v.v15+v.v4, v.v16+v.v5⟩
  | 12 => ⟨v.v0+v.v5, v.v1+v.v6, v.v2+v.v7, v.v3+v.v8, v.v4+v.v9, v.v5+v.v10, v.v6+v.v11, v.v7+v.v12, v.v8+v.v13,
           v.v9+v.v14, v.v10+v.v15, v.v11+v.v16, v.v12+v.v0, v.v13+v.v1, v.v14+v.v2, v.v15+v.v3, v.v16+v.v4⟩
  | 13 => ⟨v.v0+v.v4, v.v1+v.v5, v.v2+v.v6, v.v3+v.v7, v.v4+v.v8, v.v5+v.v9, v.v6+v.v10, v.v7+v.v11, v.v8+v.v12,
           v.v9+v.v13, v.v10+v.v14, v.v11+v.v15, v.v12+v.v16, v.v13+v.v0, v.v14+v.v1, v.v15+v.v2, v.v16+v.v3⟩
  | 14 => ⟨v.v0+v.v3, v.v1+v.v4, v.v2+v.v5, v.v3+v.v6, v.v4+v.v7, v.v5+v.v8, v.v6+v.v9, v.v7+v.v10, v.v8+v.v11,
           v.v9+v.v12, v.v10+v.v13, v.v11+v.v14, v.v12+v.v15, v.v13+v.v16, v.v14+v.v0, v.v15+v.v1, v.v16+v.v2⟩
  | 15 => ⟨v.v0+v.v2, v.v1+v.v3, v.v2+v.v4, v.v3+v.v5, v.v4+v.v6, v.v5+v.v7, v.v6+v.v8, v.v7+v.v9, v.v8+v.v10,
           v.v9+v.v11, v.v10+v.v12, v.v11+v.v13, v.v12+v.v14, v.v13+v.v15, v.v14+v.v16, v.v15+v.v0, v.v16+v.v1⟩
  | _  => ⟨v.v0+v.v1, v.v1+v.v2, v.v2+v.v3, v.v3+v.v4, v.v4+v.v5, v.v5+v.v6, v.v6+v.v7, v.v7+v.v8, v.v8+v.v9,
           v.v9+v.v10, v.v10+v.v11, v.v11+v.v12, v.v12+v.v13, v.v13+v.v14, v.v14+v.v15, v.v15+v.v16, v.v16+v.v0⟩

/-- Full 17-slot subset-sum histogram for a duplicate-free list `L : List (ZMod 17)`. -/
def dpFold17 : List (ZMod 17) → Vec17
  | [] => vec17Init
  | x :: xs => vec17Step x (dpFold17 xs)

def univList17 : List (ZMod 17) :=
  (List.range 17).map (fun t : ℕ => (t : ZMod 17))

def rangeFrom (start len : ℕ) : List ℕ :=
  (List.range len).map (fun t => start + t)

def pairsOfList : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairsOfList xs

def triplesOfList : List ℕ → List (ℕ × ℕ × ℕ)
  | [] => []
  | x :: xs => (pairsOfList xs).map (fun p => (x, p.1, p.2)) ++ triplesOfList xs

/-- Branch 1 of `AGL(1, 17)` 6-subset normal forms (`364` sets containing `{0, 1, 2}`). -/
def nfBranch1 : List (List (ZMod 17)) :=
  (triplesOfList (rangeFrom 3 14)).map (fun t =>
    [0, 1, 2, (t.1 : ZMod 17), (t.2.1 : ZMod 17), (t.2.2 : ZMod 17)])

/-- Per-`a` slice of Branch 2 (`55` sets containing `{0, 1, a, a+1}` and avoiding `2, 16`). -/
def nfBranch2At (a : ℕ) : List (List (ZMod 17)) :=
  (pairsOfList ((rangeFrom 3 13).filter (fun t => decide (t ≠ a ∧ t ≠ a + 1)))).map (fun p =>
    [0, 1, (a : ZMod 17), ((a + 1 : ℕ) : ZMod 17), (p.1 : ZMod 17), (p.2 : ZMod 17)])

/-- Complete `694`-element `AGL(1, 17)` normal-form list (`364 + 6 * 55 = 694`). -/
def nfAll694 : List (List (ZMod 17)) :=
  nfBranch1 ++ nfBranch2At 3 ++ nfBranch2At 4 ++ nfBranch2At 5 ++
    nfBranch2At 6 ++ nfBranch2At 7 ++ nfBranch2At 8

def comp11List (mList : List (ZMod 17)) : List (ZMod 17) :=
  univList17.filter (fun x => decide (x ∉ mList))

def kills61List (mList : List (ZMod 17)) : Bool :=
  let sL := comp11List mList
  sL.any (fun s0 =>
    decide (62 ≤ (dpFold17 ((sL.filter (fun x => decide (x ≠ s0))).map (fun x => x - s0))).v0))

lemma L2_vec17Step_get (a r : ZMod 17) (v : Vec17) :
    (vec17Step a v).get r = v.get r + v.get (r - a) := by
  cases v
  fin_cases a <;> fin_cases r <;> rfl

lemma L2_vec17Init_get (r : ZMod 17) :
    vec17Init.get r = if r = 0 then 1 else 0 := by
  fin_cases r <;> rfl

lemma L2_zmod17_exists_inv (d : ZMod 17) (hd : d ≠ 0) :
    ∃ d_inv : ZMod 17, d_inv * d = 1 ∧ d * d_inv = 1 := by
  revert d hd; decide

lemma L2_zmod17_neg_sub_val (x y : ZMod 17) (h : x ≠ y) :
    (x - y).val = 17 - (y - x).val := by
  revert x y h; decide

/-- Exactness of `dpFold17`: `(dpFold17 L).get r` equals the number of subsets of
    `L.toFinset` summing to `r` in `ZMod 17` whenever `L.Nodup`. -/
lemma L2_dpFold17_eq_card_zero_sum :
    ∀ (L : List (ZMod 17)), L.Nodup → ∀ r : ZMod 17,
      (dpFold17 L).get r =
        (L.toFinset.powerset.filter (fun W => (∑ y ∈ W, y) = r)).card
  | [], _, r => by
    simp only [dpFold17, L2_vec17Init_get, List.toFinset_nil, Finset.powerset_empty]
    by_cases hr0 : r = 0
    · subst hr0; decide
    · simp only [hr0, ↓reduceIte]
      have hEmp : (({∅} : Finset (Finset (ZMod 17))).filter (fun W => (∑ y ∈ W, y) = r)) = ∅ := by
        ext W
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl
        simpa using Ne.symm hr0
      rw [hEmp, Finset.card_empty]
  | x :: xs, hNodup, r => by
    rcases List.nodup_cons.mp hNodup with ⟨hxNot, hNdXs⟩
    have hxNotF : x ∉ xs.toFinset := by simpa using hxNot
    simp only [dpFold17, L2_vec17Step_get]
    rw [L2_dpFold17_eq_card_zero_sum xs hNdXs r, L2_dpFold17_eq_card_zero_sum xs hNdXs (r - x)]
    set S := xs.toFinset
    have hToF : (x :: xs).toFinset = insert x S := by rw [List.toFinset_cons]
    rw [hToF]
    set F0 := S.powerset.filter (fun W => (∑ y ∈ W, y) = r)
    set F1 := S.powerset.filter (fun W => (∑ y ∈ W, y) = r - x)
    have hSplit :
        ((insert x S).powerset.filter (fun W => (∑ y ∈ W, y) = r)) =
        F0 ∪ F1.image (insert x) := by
      ext W
      simp only [F0, F1, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hWSub, hWSum⟩
        by_cases hxW : x ∈ W
        · right
          refine ⟨W.erase x, ⟨?_, ?_⟩, Finset.insert_erase hxW⟩
          · intro u hu
            rcases Finset.mem_erase.mp hu with ⟨hux, huW⟩
            rcases Finset.mem_insert.mp (hWSub huW) with rfl | huS
            · exact False.elim (hux rfl)
            · exact huS
          · have hInsSum : (∑ y ∈ W, y) = x + ∑ y ∈ W.erase x, y := by
              conv_lhs => rw [← Finset.insert_erase hxW, Finset.sum_insert (Finset.notMem_erase x W)]
            rw [hInsSum] at hWSum
            linear_combination hWSum
        · left
          refine ⟨fun u huW => ?_, hWSum⟩
          rcases Finset.mem_insert.mp (hWSub huW) with rfl | huS
          · exact False.elim (hxW huW)
          · exact huS
      · rintro (⟨hSub, hSum⟩ | ⟨U, ⟨hUSub, hUSum⟩, rfl⟩)
        · exact ⟨hSub.trans (Finset.subset_insert x S), hSum⟩
        · have hxU : x ∉ U := fun h => hxNotF (hUSub h)
          refine ⟨Finset.insert_subset_insert x hUSub, ?_⟩
          rw [Finset.sum_insert hxU, hUSum]
          ring
    have hDisj : Disjoint F0 (F1.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro W hW0 hW1
      have hxNotW : x ∉ W := fun h => hxNotF (Finset.mem_powerset.mp (Finset.mem_filter.mp hW0).1 h)
      rcases Finset.mem_image.mp hW1 with ⟨U, _, hUW⟩
      exact hxNotW (hUW ▸ Finset.mem_insert_self x U)
    have hInj : Set.InjOn (insert x) (F1 : Set (Finset (ZMod 17))) := by
      intro U1 hU1 U2 hU2 hEq
      have hU1' : U1 ∈ F1 := Finset.mem_coe.mp hU1
      have hU2' : U2 ∈ F1 := Finset.mem_coe.mp hU2
      have hx1 : x ∉ U1 := fun h => hxNotF (Finset.mem_powerset.mp (Finset.mem_filter.mp hU1').1 h)
      have hx2 : x ∉ U2 := fun h => hxNotF (Finset.mem_powerset.mp (Finset.mem_filter.mp hU2').1 h)
      have hEr := congrArg (fun T : Finset (ZMod 17) => T.erase x) hEq
      simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using hEr
    rw [hSplit, Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injOn hInj]

/-- Pure kernel verification (`0` `native_decide`!) of all `694` `AGL(1, 17)` normal forms via `Vec17`! -/
lemma L2_b1_q1 : (nfBranch1.take 100).all kills61List = true := by decide
lemma L2_b1_q2 : ((nfBranch1.drop 100).take 100).all kills61List = true := by decide
lemma L2_b1_q3 : ((nfBranch1.drop 200).take 100).all kills61List = true := by decide
lemma L2_b1_q4 : (nfBranch1.drop 300).all kills61List = true := by decide
lemma L2_b2_3 : (nfBranch2At 3).all kills61List = true := by decide
lemma L2_b2_4 : (nfBranch2At 4).all kills61List = true := by decide
lemma L2_b2_5 : (nfBranch2At 5).all kills61List = true := by decide
lemma L2_b2_6 : (nfBranch2At 6).all kills61List = true := by decide
lemma L2_b2_7 : (nfBranch2At 7).all kills61List = true := by decide
lemma L2_b2_8 : (nfBranch2At 8).all kills61List = true := by decide

lemma L2_list_all_split {α : Type*} (p : α → Bool) (L : List α) (k : ℕ)
    (h1 : (L.take k).all p = true) (h2 : (L.drop k).all p = true) : L.all p = true := by
  rw [← List.take_append_drop k L, List.all_append, h1, h2]; rfl

lemma L2_all_694_normal_forms_exceed_61 : nfAll694.all kills61List = true := by
  have hb1 : nfBranch1.all kills61List = true :=
    L2_list_all_split kills61List nfBranch1 100 L2_b1_q1
      (L2_list_all_split kills61List (nfBranch1.drop 100) 100 L2_b1_q2
        (by
          have hDrop200 : (nfBranch1.drop 100).drop 100 = nfBranch1.drop 200 := by
            rw [List.drop_drop]
          rw [hDrop200]
          exact L2_list_all_split kills61List (nfBranch1.drop 200) 100 L2_b1_q3
            (by rw [List.drop_drop]; exact L2_b1_q4)))
  unfold nfAll694
  simp only [List.all_append, hb1, L2_b2_3, L2_b2_4, L2_b2_5, L2_b2_6, L2_b2_7, L2_b2_8,
    Bool.and_self]

lemma L3_mem_pairsOfList_of_sorted {x y : ℕ} :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) → x ∈ L → y ∈ L → x < y → (x, y) ∈ pairsOfList L
  | [], _, hx, _, _ => nomatch hx
  | a :: as, hPW, hx, hy, hxy => by
    rcases List.pairwise_cons.mp hPW with ⟨haLt, hPW'⟩
    simp only [pairsOfList, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp hx with rfl | hxAs
    · rcases List.mem_cons.mp hy with rfl | hyAs
      · omega
      · exact Or.inl ⟨y, hyAs, rfl⟩
    · rcases List.mem_cons.mp hy with rfl | hyAs
      · have hlt := haLt x hxAs; omega
      · exact Or.inr (L3_mem_pairsOfList_of_sorted hPW' hxAs hyAs hxy)

lemma L3_mem_triplesOfList_of_sorted {x y z : ℕ} :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) →
      x ∈ L → y ∈ L → z ∈ L → x < y → y < z → (x, y, z) ∈ triplesOfList L
  | [], _, hx, _, _, _, _ => nomatch hx
  | a :: as, hPW, hx, hy, hz, hxy, hyz => by
    rcases List.pairwise_cons.mp hPW with ⟨haLt, hPW'⟩
    simp only [triplesOfList, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp hx with rfl | hxAs
    · rcases List.mem_cons.mp hy with rfl | hyAs
      · omega
      · rcases List.mem_cons.mp hz with rfl | hzAs
        · omega
        · exact Or.inl ⟨(y, z), L3_mem_pairsOfList_of_sorted hPW' hyAs hzAs hyz, rfl⟩
    · rcases List.mem_cons.mp hy with rfl | hyAs
      · have hlt := haLt x hxAs; omega
      · rcases List.mem_cons.mp hz with rfl | hzAs
        · have hlt := haLt y hyAs; omega
        · exact Or.inr (L3_mem_triplesOfList_of_sorted hPW' hxAs hyAs hzAs hxy hyz)

lemma L3_mem_rangeFrom {start len x : ℕ} (hLo : start ≤ x) (hHi : x < start + len) :
    x ∈ rangeFrom start len := by
  unfold rangeFrom
  exact List.mem_map.mpr ⟨x - start, List.mem_range.mpr (by omega), by omega⟩

lemma L3_branch1_hit {M1 : Finset (ZMod 17)} (hCard : M1.card = 6)
    (h0 : (0 : ZMod 17) ∈ M1) (h1 : (1 : ZMod 17) ∈ M1) (h2 : (2 : ZMod 17) ∈ M1) :
    ∃ mList ∈ nfAll694, mList.toFinset = M1 := by
  set R : Finset (ZMod 17) := ((M1.erase 0).erase 1).erase 2
  have h1In0 : (1 : ZMod 17) ∈ M1.erase 0 := Finset.mem_erase.mpr ⟨by decide, h1⟩
  have h2In1 : (2 : ZMod 17) ∈ (M1.erase 0).erase 1 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h2⟩⟩
  have hRCard : R.card = 3 := by
    dsimp only [R]
    rw [Finset.card_erase_of_mem h2In1, Finset.card_erase_of_mem h1In0,
      Finset.card_erase_of_mem h0, hCard]
  set Rn : Finset ℕ := R.image ZMod.val
  have hRnCard : Rn.card = 3 := by
    rw [Finset.card_image_of_injective R (ZMod.val_injective 17), hRCard]
  have hRnBounds : ∀ t ∈ Rn, 3 ≤ t ∧ t < 17 := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨z, hzR, rfl⟩
    have hzNe2 : z ≠ 2 := (Finset.mem_erase.mp hzR).1
    have hzNe1 : z ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hzR).2).1
    have hzNe0 : z ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hzR).2).2).1
    have hvNe0 : z.val ≠ 0 := fun h => hzNe0 (ZMod.val_injective 17 h)
    have hvNe1 : z.val ≠ 1 := fun h => hzNe1 (ZMod.val_injective 17 h)
    have hvNe2 : z.val ≠ 2 := fun h => hzNe2 (ZMod.val_injective 17 h)
    have hvLt : z.val < 17 := ZMod.val_lt z
    omega
  set i := Rn.min' (Finset.card_pos.mp (by omega))
  have hi : i ∈ Rn := Finset.min'_mem _ _
  set R2 := Rn.erase i
  have hR2Card : R2.card = 2 := by rw [Finset.card_erase_of_mem hi, hRnCard]
  set j := R2.min' (Finset.card_pos.mp (by omega))
  have hj : j ∈ R2 := Finset.min'_mem _ _
  have hjRn : j ∈ Rn := Finset.mem_of_mem_erase hj
  have hij : i < j := lt_of_le_of_ne (Finset.min'_le _ _ hjRn) (Ne.symm (Finset.mem_erase.mp hj).1)
  set R1 := R2.erase j
  have hR1Card : R1.card = 1 := by rw [Finset.card_erase_of_mem hj, hR2Card]
  obtain ⟨k, hkEq⟩ := Finset.card_eq_one.mp hR1Card
  have hkR1 : k ∈ R1 := by rw [hkEq]; exact Finset.mem_singleton_self k
  have hkR2 : k ∈ R2 := Finset.mem_of_mem_erase hkR1
  have hkRn : k ∈ Rn := Finset.mem_of_mem_erase hkR2
  have hjk : j < k := lt_of_le_of_ne (Finset.min'_le _ _ hkR2) (Ne.symm (Finset.mem_erase.mp hkR1).1)
  have hRnEq : Rn = {i, j, k} := by
    have h1' : R2 = insert j {k} := by rw [← hkEq, Finset.insert_erase hj]
    rw [← Finset.insert_erase hi]; dsimp only [R2] at h1'; rw [h1']
  have hSorted14 : (rangeFrom 3 14).Pairwise (· < ·) := by decide
  have hInTrip : (i, j, k) ∈ triplesOfList (rangeFrom 3 14) :=
    L3_mem_triplesOfList_of_sorted hSorted14
      (L3_mem_rangeFrom (hRnBounds i hi).1 (hRnBounds i hi).2)
      (L3_mem_rangeFrom (hRnBounds j hjRn).1 (hRnBounds j hjRn).2)
      (L3_mem_rangeFrom (hRnBounds k hkRn).1 (hRnBounds k hkRn).2) hij hjk
  let mL : List (ZMod 17) := [0, 1, 2, (i : ZMod 17), (j : ZMod 17), (k : ZMod 17)]
  have hmLIn1 : mL ∈ nfBranch1 := List.mem_map.mpr ⟨(i, j, k), hInTrip, rfl⟩
  have hmLInAll : mL ∈ nfAll694 := by
    unfold nfAll694
    simp only [List.mem_append]; left; left; left; left; left; left; exact hmLIn1
  refine ⟨mL, hmLInAll, ?_⟩
  have hREq : R = {(i : ZMod 17), (j : ZMod 17), (k : ZMod 17)} := by
    have hMapBack : Rn.image (fun t : ℕ => (t : ZMod 17)) = R := by
      dsimp only [Rn]
      rw [Finset.image_image]
      ext z; simp
    rw [← hMapBack, hRnEq]
    simp
  ext z
  have hzSplit : z ∈ M1 ↔ z = 0 ∨ z = 1 ∨ z = 2 ∨ z ∈ R := by
    dsimp only [R]
    simp only [Finset.mem_erase]
    constructor
    · intro hz
      by_cases h0z : z = 0; · exact Or.inl h0z
      by_cases h1z : z = 1; · exact Or.inr (Or.inl h1z)
      by_cases h2z : z = 2; · exact Or.inr (Or.inr (Or.inl h2z))
      exact Or.inr (Or.inr (Or.inr ⟨h2z, h1z, h0z, hz⟩))
    · rintro (rfl | rfl | rfl | ⟨_, _, _, hz⟩)
      · exact h0
      · exact h1
      · exact h2
      · exact hz
  rw [hzSplit, hREq]
  simp [mL]

lemma L3_branch12_from_01a {M1 : Finset (ZMod 17)} (hCard : M1.card = 6)
    (h0 : (0 : ZMod 17) ∈ M1) (h1 : (1 : ZMod 17) ∈ M1)
    {a : ℕ} (ha3 : 3 ≤ a) (ha8 : a ≤ 8)
    (haM : (a : ZMod 17) ∈ M1) (ha1M : ((a + 1 : ℕ) : ZMod 17) ∈ M1) :
    ∃ (c t : ZMod 17), c ≠ 0 ∧ ∃ mList ∈ nfAll694,
      M1.image (fun x => c * x + t) = mList.toFinset := by
  by_cases h2 : (2 : ZMod 17) ∈ M1
  · obtain ⟨mL, hmL, hEq⟩ := L3_branch1_hit hCard h0 h1 h2
    refine ⟨1, 0, by decide, mL, hmL, ?_⟩
    rw [← hEq]; ext x; simp
  · by_cases h16 : (16 : ZMod 17) ∈ M1
    · set M2 := M1.image (fun x : ZMod 17 => x + 1)
      have hInj1 : Function.Injective (fun x : ZMod 17 => x + 1) := add_left_injective 1
      have hC2 : M2.card = 6 := by rw [Finset.card_image_of_injective M1 hInj1, hCard]
      have h0_2 : (0 : ZMod 17) ∈ M2 := Finset.mem_image.mpr ⟨16, h16, by decide⟩
      have h1_2 : (1 : ZMod 17) ∈ M2 := Finset.mem_image.mpr ⟨0, h0, by decide⟩
      have h2_2 : (2 : ZMod 17) ∈ M2 := Finset.mem_image.mpr ⟨1, h1, by decide⟩
      obtain ⟨mL, hmL, hEq⟩ := L3_branch1_hit hC2 h0_2 h1_2 h2_2
      refine ⟨1, 1, by decide, mL, hmL, ?_⟩
      simpa [M2] using hEq.symm
    · -- Pure Branch 2 (`2 ∉ M1` and `16 ∉ M1`):
      have haVal : ((a : ZMod 17)).val = a := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have ha1Val : (((a + 1 : ℕ) : ZMod 17)).val = a + 1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      set za : ZMod 17 := (a : ZMod 17)
      set za1 : ZMod 17 := ((a + 1 : ℕ) : ZMod 17)
      set R : Finset (ZMod 17) := (((M1.erase 0).erase 1).erase za).erase za1
      have h1In : (1 : ZMod 17) ∈ M1.erase 0 := Finset.mem_erase.mpr ⟨by decide, h1⟩
      have haIn : za ∈ (M1.erase 0).erase 1 := by
        refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_erase.mpr ⟨fun h => ?_, haM⟩⟩
        · have := congrArg ZMod.val h; rw [haVal] at this; change a = 1 at this; omega
        · have := congrArg ZMod.val h; rw [haVal] at this; change a = 0 at this; omega
      have ha1In : za1 ∈ ((M1.erase 0).erase 1).erase za := by
        refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_erase.mpr ⟨fun h => ?_,
          Finset.mem_erase.mpr ⟨fun h => ?_, ha1M⟩⟩⟩
        · have := congrArg ZMod.val h; rw [ha1Val, haVal] at this; omega
        · have := congrArg ZMod.val h; rw [ha1Val] at this; change a + 1 = 1 at this; omega
        · have := congrArg ZMod.val h; rw [ha1Val] at this; change a + 1 = 0 at this; omega
      have hRCard : R.card = 2 := by
        dsimp only [R]
        rw [Finset.card_erase_of_mem ha1In, Finset.card_erase_of_mem haIn,
          Finset.card_erase_of_mem h1In, Finset.card_erase_of_mem h0, hCard]
      set Rn : Finset ℕ := R.image ZMod.val
      have hRnCard : Rn.card = 2 := by
        rw [Finset.card_image_of_injective R (ZMod.val_injective 17), hRCard]
      have hRnBounds : ∀ t ∈ Rn, 3 ≤ t ∧ t < 16 ∧ t ≠ a ∧ t ≠ a + 1 := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨z, hzR, rfl⟩
        have hzM1 : z ∈ M1 := Finset.mem_of_mem_erase
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzR)))
        have hza1 : z ≠ za1 := (Finset.mem_erase.mp hzR).1
        have hza : z ≠ za := (Finset.mem_erase.mp (Finset.mem_erase.mp hzR).2).1
        have hz1 : z ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hzR).2).2).1
        have hz0 : z ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hzR).2).2).2).1
        have hz2 : z ≠ 2 := fun h => h2 (h ▸ hzM1)
        have hz16 : z ≠ 16 := fun h => h16 (h ▸ hzM1)
        have hv0 : z.val ≠ 0 := fun h => hz0 (ZMod.val_injective 17 h)
        have hv1 : z.val ≠ 1 := fun h => hz1 (ZMod.val_injective 17 h)
        have hv2 : z.val ≠ 2 := fun h => hz2 (ZMod.val_injective 17 h)
        have hv16 : z.val ≠ 16 := fun h => hz16 (ZMod.val_injective 17 h)
        have hva : z.val ≠ a := fun h => hza (ZMod.val_injective 17 (h.trans haVal.symm))
        have hva1 : z.val ≠ a + 1 := fun h => hza1 (ZMod.val_injective 17 (h.trans ha1Val.symm))
        have hvLt : z.val < 17 := ZMod.val_lt z
        omega
      set i := Rn.min' (Finset.card_pos.mp (by omega))
      have hi : i ∈ Rn := Finset.min'_mem _ _
      set R1 := Rn.erase i
      have hR1Card : R1.card = 1 := by rw [Finset.card_erase_of_mem hi, hRnCard]
      obtain ⟨j, hjEq⟩ := Finset.card_eq_one.mp hR1Card
      have hjR1 : j ∈ R1 := by rw [hjEq]; exact Finset.mem_singleton_self j
      have hjRn : j ∈ Rn := Finset.mem_of_mem_erase hjR1
      have hij : i < j := lt_of_le_of_ne (Finset.min'_le _ _ hjRn) (Ne.symm (Finset.mem_erase.mp hjR1).1)
      have hRnEq : Rn = {i, j} := by
        rw [← Finset.insert_erase hi]; dsimp only [R1] at hjEq; rw [hjEq]
      let filtL := (rangeFrom 3 13).filter (fun t => decide (t ≠ a ∧ t ≠ a + 1))
      have hSort13 : filtL.Pairwise (· < ·) := ((by decide : (rangeFrom 3 13).Pairwise (· < ·))).filter _
      have hiB := hRnBounds i hi
      have hjB := hRnBounds j hjRn
      have hiInF : i ∈ filtL := List.mem_filter.mpr
        ⟨L3_mem_rangeFrom hiB.1 (by omega),
         decide_eq_true ⟨hiB.2.2.1, hiB.2.2.2⟩⟩
      have hjInF : j ∈ filtL := List.mem_filter.mpr
        ⟨L3_mem_rangeFrom hjB.1 (by omega),
         decide_eq_true ⟨hjB.2.2.1, hjB.2.2.2⟩⟩
      let mL : List (ZMod 17) := [0, 1, za, za1, (i : ZMod 17), (j : ZMod 17)]
      have hmLAt : mL ∈ nfBranch2At a :=
        List.mem_map.mpr ⟨(i, j), L3_mem_pairsOfList_of_sorted hSort13 hiInF hjInF hij, rfl⟩
      have hmLAll : mL ∈ nfAll694 := by
        unfold nfAll694
        have haCases : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
        rcases haCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [List.mem_append]; tauto)
      refine ⟨1, 0, by decide, mL, hmLAll, ?_⟩
      have hREq : R = {(i : ZMod 17), (j : ZMod 17)} := by
        have hMapBack : Rn.image (fun t : ℕ => (t : ZMod 17)) = R := by
          dsimp only [Rn]; rw [Finset.image_image]; ext z; simp
        rw [← hMapBack, hRnEq]; simp
      have hM1Eq : M1 = mL.toFinset := by
        ext z
        have hzSplit : z ∈ M1 ↔ z = 0 ∨ z = 1 ∨ z = za ∨ z = za1 ∨ z ∈ R := by
          dsimp only [R]; simp only [Finset.mem_erase]
          constructor
          · intro hz
            by_cases h0z : z = 0; · exact Or.inl h0z
            by_cases h1z : z = 1; · exact Or.inr (Or.inl h1z)
            by_cases haz : z = za; · exact Or.inr (Or.inr (Or.inl haz))
            by_cases ha1z : z = za1; · exact Or.inr (Or.inr (Or.inr (Or.inl ha1z)))
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha1z, haz, h1z, h0z, hz⟩)))
          · rintro (rfl | rfl | rfl | rfl | ⟨_, _, _, _, hz⟩)
            · exact h0
            · exact h1
            · exact haM
            · exact ha1M
            · exact hz
        rw [hzSplit, hREq]; simp [mL]
      rw [← hM1Eq]; ext x; simp

/-- Every 6-subset `M ⊆ ZMod 17` maps under `AGL(1, 17)` onto `nfAll694`! -/
lemma L3_every_6subset_maps_to_nfAll694 {M : Finset (ZMod 17)} (hCard : M.card = 6) :
    ∃ (c t : ZMod 17), c ≠ 0 ∧ ∃ mList ∈ nfAll694,
      M.image (fun x => c * x + t) = mList.toFinset := by
  set H1 := (M ×ˢ M).filter (fun p : ZMod 17 × ZMod 17 =>
    1 ≤ (p.2 - p.1).val ∧ (p.2 - p.1).val ≤ 8)
  set H2 := (M ×ˢ M).filter (fun p : ZMod 17 × ZMod 17 => 9 ≤ (p.2 - p.1).val)
  have hDisj : Disjoint H1 H2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2; omega
  have hUnion : H1 ∪ H2 = M.offDiag := by
    ext ⟨x, y⟩
    simp only [H1, H2, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨hx, hy⟩, h1, _⟩ | ⟨⟨hx, hy⟩, h9⟩)
      · refine ⟨hx, hy, fun hEq => ?_⟩; subst hEq; simp at h1
      · refine ⟨hx, hy, fun hEq => ?_⟩; subst hEq; simp at h9
    · rintro ⟨hx, hy, hxy⟩
      have hNe0 : (y - x).val ≠ 0 :=
        fun h0 => hxy ((sub_eq_zero.mp (ZMod.val_eq_zero (y - x) |>.mp h0)).symm)
      have hLt17 : (y - x).val < 17 := ZMod.val_lt (y - x)
      by_cases hLe8 : (y - x).val ≤ 8
      · exact Or.inl ⟨⟨hx, hy⟩, by omega, hLe8⟩
      · exact Or.inr ⟨⟨hx, hy⟩, by omega⟩
  have hSwapEq : H1.image Prod.swap = H2 := by
    ext ⟨x, y⟩
    simp only [H1, H2, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨u, v, ⟨⟨hu, hv⟩, h1, h8⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have huv : v ≠ u := fun h => by subst h; simp at h1
      have hNeg := L2_zmod17_neg_sub_val u v huv.symm
      exact ⟨⟨hv, hu⟩, by dsimp only at h1 h8 ⊢; omega⟩
    · rintro ⟨⟨hx, hy⟩, h9⟩
      have hxy : y ≠ x := fun h => by subst h; simp at h9
      have hNeg := L2_zmod17_neg_sub_val x y hxy.symm
      have hLt : (y - x).val < 17 := ZMod.val_lt (y - x)
      exact ⟨y, x, ⟨⟨hy, hx⟩, by omega, by omega⟩, rfl⟩
  have hH1Card : H1.card = 15 := by
    have h2 : H1.card = H2.card := by
      rw [← hSwapEq, Finset.card_image_of_injective H1 Prod.swap_injective]
    have hOff : (H1 ∪ H2).card = 30 := by
      rw [hUnion, Finset.offDiag_card, hCard]
    rw [Finset.card_union_of_disjoint hDisj, ← h2] at hOff
    omega
  -- Pigeonhole `15` pairs into `8` differences `d ∈ Fin 8` (`d.val + 1 ∈ [1..8]`)!
  let φd : ZMod 17 × ZMod 17 → Fin 8 :=
    fun p => ⟨((p.2 - p.1).val - 1) % 8, Nat.mod_lt _ (by decide)⟩
  have hSum15 : (∑ b : Fin 8, (H1.filter (fun p => φd p = b)).card) = 15 := by
    have hOne : ∀ p ∈ H1, (∑ b : Fin 8, if φd p = b then (1 : ℕ) else 0) = 1 := by
      intro p _; rw [← Finset.card_filter]
      have hS : Finset.univ.filter (fun b : Fin 8 => φd p = b) = {φd p} := by ext b; simp [eq_comm]
      rw [hS, Finset.card_singleton]
    calc (∑ b : Fin 8, (H1.filter (fun p => φd p = b)).card)
        = ∑ b : Fin 8, ∑ p ∈ H1, (if φd p = b then (1 : ℕ) else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
      _ = ∑ p ∈ H1, ∑ b : Fin 8, (if φd p = b then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ _p ∈ H1, (1 : ℕ) := Finset.sum_congr rfl hOne
      _ = H1.card := by simp
      _ = 15 := hH1Card
  have hEx2 : ∃ b : Fin 8, 2 ≤ (H1.filter (fun p => φd p = b)).card := by
    by_contra hNone
    have hLe1 : ∀ b : Fin 8, (H1.filter (fun p => φd p = b)).card ≤ 1 := by
      intro b; have hN : ¬(2 ≤ _) := fun h => hNone ⟨b, h⟩; omega
    have hTot : (∑ b : Fin 8, (H1.filter (fun p => φd p = b)).card) ≤ 8 := by
      calc _ ≤ ∑ _b : Fin 8, 1 := Finset.sum_le_sum (fun b _ => hLe1 b)
        _ = 8 := by decide
    omega
  obtain ⟨bStar, hb2⟩ := hEx2
  have hGt1 : 1 < (H1.filter (fun p => φd p = bStar)).card := by omega
  obtain ⟨p1, hp1, p2, hp2, hpNe⟩ := Finset.one_lt_card.mp hGt1
  rcases Finset.mem_filter.mp hp1 with ⟨hp1H, hp1B⟩
  rcases Finset.mem_filter.mp hp2 with ⟨hp2H, hp2B⟩
  rcases Finset.mem_filter.mp hp1H with ⟨hp1P, h1Lo, h1Hi⟩
  rcases Finset.mem_filter.mp hp2H with ⟨hp2P, h2Lo, h2Hi⟩
  rcases Finset.mem_product.mp hp1P with ⟨hu1M, hv1M⟩
  rcases Finset.mem_product.mp hp2P with ⟨hu2M, hv2M⟩
  have hdValEq : (p1.2 - p1.1).val = (p2.2 - p2.1).val := by
    have hF1 : ((p1.2 - p1.1).val - 1) % 8 = bStar.val := Fin.ext_iff.mp hp1B
    have hF2 : ((p2.2 - p2.1).val - 1) % 8 = bStar.val := Fin.ext_iff.mp hp2B
    rw [Nat.mod_eq_of_lt (by omega)] at hF1 hF2
    omega
  set d : ZMod 17 := p1.2 - p1.1
  have hd2 : p2.2 - p2.1 = d := ZMod.val_injective 17 hdValEq.symm
  have hdNe0 : d ≠ 0 := fun h0 => by
    have hv0 : d.val = 0 := by rw [h0]; rfl
    omega
  obtain ⟨dInv, hdInvL, _hdInvR⟩ := L2_zmod17_exists_inv d hdNe0
  have huNe : p1.1 ≠ p2.1 := by
    intro hSame
    apply hpNe
    have hvSame : p1.2 = p2.2 := by
      have hSubEq : p1.2 - p1.1 = p2.2 - p2.1 := hd2.symm
      linear_combination hSubEq + hSame
    exact Prod.ext hSame hvSame
  -- First affine map `α1(x) = dInv * (x - p1.1) = dInv * x + (- dInv * p1.1)`:
  let c1 : ZMod 17 := dInv
  let t1 : ZMod 17 := -(dInv * p1.1)
  have hc1Ne0 : c1 ≠ 0 := fun h0 => by
    have hMul0 : dInv * d = 0 := by change c1 * d = 0; rw [h0, zero_mul]
    rw [hdInvL] at hMul0; exact (by decide : (1 : ZMod 17) ≠ 0) hMul0
  have hInjA1 : Function.Injective (fun x : ZMod 17 => c1 * x + t1) := by
    intro x y hEq
    have hSub : c1 * (x - y) = 0 := by linear_combination hEq
    have hxy0 : x - y = 0 := by
      calc x - y = 1 * (x - y) := (one_mul _).symm
        _ = (d * c1) * (x - y) := by rw [_hdInvR]
        _ = d * (c1 * (x - y)) := by ring
        _ = 0 := by rw [hSub, mul_zero]
    exact sub_eq_zero.mp hxy0
  set M1 := M.image (fun x => c1 * x + t1)
  have hM1Card : M1.card = 6 := by rw [Finset.card_image_of_injective M hInjA1, hCard]
  have h0M1 : (0 : ZMod 17) ∈ M1 :=
    Finset.mem_image.mpr ⟨p1.1, hu1M, by dsimp only [c1, t1]; ring⟩
  have h1M1 : (1 : ZMod 17) ∈ M1 :=
    Finset.mem_image.mpr ⟨p1.2, hv1M, by
      have hv1 : p1.2 = p1.1 + d := by dsimp only [d]; ring
      rw [hv1]; dsimp only [c1, t1]; linear_combination hdInvL⟩
  set zA : ZMod 17 := c1 * p2.1 + t1
  have hzAM1 : zA ∈ M1 := Finset.mem_image.mpr ⟨p2.1, hu2M, rfl⟩
  have hzA1M1 : zA + 1 ∈ M1 :=
    Finset.mem_image.mpr ⟨p2.2, hv2M, by
      have hv2 : p2.2 = p2.1 + d := by linear_combination hd2
      rw [hv2]; dsimp only [zA, c1, t1]; linear_combination hdInvL⟩
  have hzANe0 : zA ≠ 0 := fun h0 => huNe (hInjA1 (by dsimp only [c1, t1]; linear_combination -h0))
  have haValPos : 1 ≤ zA.val ∧ zA.val ≤ 16 := by
    have hLt : zA.val < 17 := ZMod.val_lt zA
    have hNe : zA.val ≠ 0 := fun h => hzANe0 (ZMod.val_eq_zero zA |>.mp h)
    omega
  -- Compose any second affine map `(c2, t2)` on `M1` back onto `M`:
  have hCompose : ∀ (c2 t2 : ZMod 17), c2 ≠ 0 →
      (∃ mList ∈ nfAll694, M1.image (fun y => c2 * y + t2) = mList.toFinset) →
      ∃ (c t : ZMod 17), c ≠ 0 ∧ ∃ mList ∈ nfAll694,
        M.image (fun x => c * x + t) = mList.toFinset := by
    rintro c2 t2 hc2 ⟨mL, hmL, hEq⟩
    have hc12Ne0 : c2 * c1 ≠ 0 := by
      obtain ⟨c2Inv, hc2L, _⟩ := L2_zmod17_exists_inv c2 hc2
      intro h0
      have : c1 = 0 := by
        calc c1 = (c2Inv * c2) * c1 := by rw [hc2L, one_mul]
          _ = c2Inv * (c2 * c1) := by ring
          _ = 0 := by rw [h0, mul_zero]
      exact hc1Ne0 this
    refine ⟨c2 * c1, c2 * t1 + t2, hc12Ne0, mL, hmL, ?_⟩
    rw [← hEq, Finset.image_image]
    ext z; simp [Function.comp_def]; ring_nf
  -- Case split on `zA.val ∈ [1..16]`:
  by_cases hCase12 : zA.val = 1 ∨ zA.val = 2
  · have h2In : (2 : ZMod 17) ∈ M1 := by
      rcases hCase12 with h1v | h2v
      · have hzEq1 : zA = 1 := ZMod.val_injective 17 h1v
        rw [hzEq1] at hzA1M1; exact hzA1M1
      · have hzEq2 : zA = 2 := ZMod.val_injective 17 h2v
        rw [hzEq2] at hzAM1; exact hzAM1
    obtain ⟨mL, hmL, hEq⟩ := L3_branch1_hit hM1Card h0M1 h1M1 h2In
    exact hCompose 1 0 (by decide) ⟨mL, hmL, by rw [← hEq]; ext y; simp⟩
  · by_cases hCase1516 : zA.val = 15 ∨ zA.val = 16
    · have h16In : (16 : ZMod 17) ∈ M1 := by
        rcases hCase1516 with h15v | h16v
        · have hzEq15 : zA = 15 := ZMod.val_injective 17 h15v
          rw [hzEq15] at hzA1M1; exact hzA1M1
        · have hzEq16 : zA = 16 := ZMod.val_injective 17 h16v
          rw [hzEq16] at hzAM1; exact hzAM1
      set M2 := M1.image (fun y : ZMod 17 => 1 * y + 1)
      have hInj2 : Function.Injective (fun y : ZMod 17 => (1 : ZMod 17) * y + 1) := by
        intro u v h; linear_combination h
      have hC2 : M2.card = 6 := by rw [Finset.card_image_of_injective M1 hInj2, hM1Card]
      obtain ⟨mL, hmL, hEq⟩ := L3_branch1_hit hC2
        (Finset.mem_image.mpr ⟨16, h16In, by decide⟩)
        (Finset.mem_image.mpr ⟨0, h0M1, by decide⟩)
        (Finset.mem_image.mpr ⟨1, h1M1, by decide⟩)
      exact hCompose 1 1 (by decide) ⟨mL, hmL, hEq.symm⟩
    · by_cases hCase38 : zA.val ≤ 8
      · have ha3 : 3 ≤ zA.val := by omega
        have hCastA : ((zA.val : ℕ) : ZMod 17) = zA := ZMod.natCast_zmod_val zA
        have hCastA1 : (((zA.val + 1 : ℕ)) : ZMod 17) = zA + 1 := by
          push_cast; rw [hCastA]
        obtain ⟨c2, t2, hc2, mL, hmL, hEq⟩ := L3_branch12_from_01a hM1Card h0M1 h1M1
          ha3 hCase38 (hCastA.symm ▸ hzAM1) (hCastA1.symm ▸ hzA1M1)
        exact hCompose c2 t2 hc2 ⟨mL, hmL, hEq⟩
      · -- `zA.val ∈ [9..14]`: reflect `y ↦ (-1) * y + 1` -> `a' = 17 - zA.val ∈ [3..8]`!
        have ha9 : 9 ≤ zA.val ∧ zA.val ≤ 14 := by omega
        set M2 := M1.image (fun y : ZMod 17 => (-1 : ZMod 17) * y + 1)
        have hInjR : Function.Injective (fun y : ZMod 17 => (-1 : ZMod 17) * y + 1) := by
          intro u v h; linear_combination -h
        have hC2 : M2.card = 6 := by rw [Finset.card_image_of_injective M1 hInjR, hM1Card]
        have h0_2 : (0 : ZMod 17) ∈ M2 := Finset.mem_image.mpr ⟨1, h1M1, by decide⟩
        have h1_2 : (1 : ZMod 17) ∈ M2 := Finset.mem_image.mpr ⟨0, h0M1, by decide⟩
        set a' : ℕ := 17 - zA.val
        have ha'Bounds : 3 ≤ a' ∧ a' ≤ 8 := by omega
        have ha'Cast : (a' : ZMod 17) = (-1 : ZMod 17) * (zA + 1) + 1 := by
          have hSum17 : ((a' + zA.val : ℕ) : ZMod 17) = 0 := by
            rw [show a' + zA.val = 17 by omega]; decide
          push_cast at hSum17
          rw [ZMod.natCast_zmod_val] at hSum17
          linear_combination hSum17
        have ha'1Cast : (((a' + 1 : ℕ) : ZMod 17)) = (-1 : ZMod 17) * zA + 1 := by
          push_cast; rw [ha'Cast]; ring
        obtain ⟨c3, t3, hc3, mL, hmL, hEq⟩ := L3_branch12_from_01a hC2 h0_2 h1_2
          ha'Bounds.1 ha'Bounds.2
          (Finset.mem_image.mpr ⟨zA + 1, hzA1M1, ha'Cast.symm⟩)
          (Finset.mem_image.mpr ⟨zA, hzAM1, ha'1Cast.symm⟩)
        -- Compose `(c3, t3) ∘ (-1, 1)`!
        refine hCompose (-c3) (c3 + t3) (neg_ne_zero.mpr hc3) ⟨mL, hmL, ?_⟩
        rw [← hEq]
        dsimp only [M2]
        conv_rhs => rw [Finset.image_image]
        congr 1; funext x; dsimp only [Function.comp_def]; ring

/-- L4: Standard helpers for `ValidFonSet 1037 11` -> `c_{17} ≤ 1` and mod-17 fiber projection. -/
lemma L4_finset_val_sum {R : Type*} [AddCommMonoid R] (S : Finset R) :
    S.val.sum = ∑ x ∈ S, x := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

lemma L4_multiset_sub_sum {N : ℕ} (a0 : ZMod N) (M : Multiset (ZMod N)) :
    (M.map (fun y => y - a0)).sum = M.sum - (M.card : ZMod N) * a0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]; ring

lemma L4_translate_zero {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) {a0 : ZMod N} (ha0 : a0 ∈ A) :
    (0 : ZMod N) ∈ A.map (translateZeroEmb a0) ∧
    ValidFonSet N n (A.map (translateZeroEmb a0)) := by
  refine ⟨Finset.mem_map.mpr ⟨a0, ha0, sub_self a0⟩, ⟨by simpa using hValid.1, ?_⟩⟩
  intro M' hSupp' hCard' hSum'
  set M : Multiset (ZMod N) := M'.map (fun z => z + a0)
  have hMapBack : M.map (translateZeroEmb a0) = M' := by
    simp only [M, Multiset.map_map, Function.comp_def, translateZeroEmb,
      Function.Embedding.coeFn_mk, add_sub_cancel_right, Multiset.map_id']
  have hSupp : ∀ x ∈ M, x ∈ A := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨z, hzM', rfl⟩
    rcases Finset.mem_map.mp (hSupp' z hzM') with ⟨a, haA, haEq⟩
    have hEq : a = z + a0 := by
      simp only [translateZeroEmb, Function.Embedding.coeFn_mk] at haEq; linear_combination haEq
    exact hEq ▸ haA
  have hCard : M.card = n := by simpa [M] using hCard'
  have hSum : M.sum = ∑ x ∈ A, x := by
    have hM' : M'.sum = M.sum - (M.card : ZMod N) * a0 := by
      rw [← hMapBack]; exact L4_multiset_sub_sum a0 M
    have hA' : (∑ z ∈ A.map (translateZeroEmb a0), z) = (∑ x ∈ A, x) - (A.card : ZMod N) * a0 := by
      rw [← L4_finset_val_sum (A.map (translateZeroEmb a0)), ← L4_finset_val_sum A]
      change (A.val.map (fun y => y - a0)).sum = _
      rw [L4_multiset_sub_sum, Finset.card_def]
    rw [hM', hA', hCard, hValid.1] at hSum'; linear_combination hSum'
  rw [← hMapBack, hValid.2 M hSupp hCard hSum]; rfl

lemma L4_powerset_inj {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A) :
    Set.InjOn (fun W : Finset (ZMod N) => ∑ x ∈ W, x) ↑((A.erase 0).powerset) := by
  intro W1 hW1 W2 hW2 hSumEq
  have hSub1 : W1 ⊆ A.erase 0 := Finset.mem_powerset.mp hW1
  have hSub2 : W2 ⊆ A.erase 0 := Finset.mem_powerset.mp hW2
  by_contra hNe
  have hAsym : ∀ U V : Finset (ZMod N),
      U ⊆ A.erase 0 → V ⊆ A.erase 0 → U ≠ V → U.card ≤ V.card →
      (∑ x ∈ U, x) ≠ (∑ x ∈ V, x) := by
    intro U V hU hV hUV_ne hCardLe hEqUV
    have hV_A : V ⊆ A := hV.trans (Finset.erase_subset 0 A)
    have hU_A : U ⊆ A := hU.trans (Finset.erase_subset 0 A)
    let M : Multiset (ZMod N) := Multiset.replicate (V.card - U.card) 0 + U.val + (A \ V).val
    have hUnion : V ∪ (A \ V) = A := Finset.union_sdiff_of_subset hV_A
    have hDisj : Disjoint V (A \ V) := Finset.disjoint_sdiff
    have hSupp : ∀ x ∈ M, x ∈ A := by
      intro x hx; simp only [M, Multiset.mem_add, Finset.mem_val] at hx
      rcases hx with (hx0 | hxU) | hxR
      · rw [(Multiset.mem_replicate.mp hx0).2]; exact h0
      · exact hU_A hxU
      · exact (Finset.mem_sdiff.mp hxR).1
    have hCard : M.card = n := by
      have hPad : V.card - U.card + U.card = V.card := Nat.sub_add_cancel hCardLe
      have hVR : V.card + (A \ V).card = n := by
        rw [← Finset.card_union_of_disjoint hDisj, hUnion, hValid.1]
      simp only [M, Multiset.card_add, Multiset.card_replicate, ← Finset.card_def]; omega
    have hValA : A.val = V.val + (A \ V).val := by
      ext x; rw [Multiset.count_add]
      by_cases hxA : x ∈ A
      · rw [Multiset.count_eq_one_of_mem A.nodup hxA]
        by_cases hxV : x ∈ V
        · have hxNot : x ∉ A \ V := fun h => (Finset.mem_sdiff.mp h).2 hxV
          rw [Multiset.count_eq_one_of_mem V.nodup hxV, Multiset.count_eq_zero.mpr hxNot]
        · have hxIn : x ∈ A \ V := Finset.mem_sdiff.mpr ⟨hxA, hxV⟩
          rw [Multiset.count_eq_zero.mpr hxV, Multiset.count_eq_one_of_mem (A \ V).nodup hxIn]
      · rw [Multiset.count_eq_zero.mpr hxA,
          Multiset.count_eq_zero.mpr (fun h => hxA (hV_A h)),
          Multiset.count_eq_zero.mpr (fun h => hxA (Finset.mem_sdiff.mp h).1)]
    have hSum : M.sum = ∑ x ∈ A, x := by
      rw [← L4_finset_val_sum A, hValA, Multiset.sum_add]
      simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add]
      rw [L4_finset_val_sum U, L4_finset_val_sum V, hEqUV]
    have hMA : M = A.val := hValid.2 M hSupp hCard hSum
    have hNonempty : (V \ U).Nonempty := by
      by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
      exact hUV_ne (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hE) hCardLe).symm
    obtain ⟨y, hyVU⟩ := hNonempty
    rcases Finset.mem_sdiff.mp hyVU with ⟨hyV, hyNotU⟩
    have hyNe0 : y ≠ 0 := (Finset.mem_erase.mp (hV hyV)).1
    have hyNotM : y ∉ M := by
      simp only [M, Multiset.mem_add, Finset.mem_val, not_or]
      exact ⟨⟨fun hR => hyNe0 (Multiset.mem_replicate.mp hR).2, hyNotU⟩,
             fun hRest => (Finset.mem_sdiff.mp hRest).2 hyV⟩
    exact hyNotM (hMA ▸ Finset.mem_def.mp (hV_A hyV))
  by_cases hLe : W1.card ≤ W2.card
  · exact hAsym W1 W2 hSub1 hSub2 hNe hLe hSumEq
  · exact hAsym W2 W1 hSub2 hSub1 (Ne.symm hNe) (by omega) hSumEq.symm

lemma L4_fiber17_in_1037_card (r : Fin 17) :
    ((Finset.univ : Finset (ZMod 1037)).filter (fun z => z.val % 17 = r.val)).card = 61 := by
  have hBij : ((Finset.range 61).image (fun k : ℕ => ((r.val + 17 * k : ℕ) : ZMod 1037))) =
      (Finset.univ : Finset (ZMod 1037)).filter (fun z => z.val % 17 = r.val) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hr : r.val < 17 := r.isLt
      have hLt1037 : r.val + 17 * k < 1037 := by omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hLt1037, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hr]
    · intro hzMod
      have hzLt : z.val < 1037 := ZMod.val_lt z
      refine ⟨z.val / 17, by omega, ?_⟩
      apply ZMod.val_injective 1037
      rw [ZMod.val_natCast, show r.val + 17 * (z.val / 17) = z.val by omega,
        Nat.mod_eq_of_lt hzLt]
  have hInj : Set.InjOn (fun k : ℕ => ((r.val + 17 * k : ℕ) : ZMod 1037)) ↑(Finset.range 61) := by
    intro k1 hk1 k2 hk2 hE
    have hr : r.val < 17 := r.isLt
    have h1 : k1 < 61 := Finset.mem_range.mp hk1
    have h2 : k2 < 61 := Finset.mem_range.mp hk2
    have hV := congrArg ZMod.val hE
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hV
    omega
  rw [← hBij, Finset.card_image_of_injOn hInj, Finset.card_range]

lemma L4_nat_mod1037_cast17 (m : ℕ) : (((m % 1037 : ℕ) : ZMod 17)) = (m : ZMod 17) := by
  have hDM : (m : ZMod 17) = (((1037 * (m / 1037) + m % 1037 : ℕ) : ZMod 17)) := by
    rw [Nat.div_add_mod]
  rw [hDM]
  push_cast
  have h0 : (1037 : ZMod 17) = 0 := by decide
  rw [h0, zero_mul, zero_add]

lemma L4_pi17_sub (x a0 : ZMod 1037) :
    (((translateZeroEmb a0 x).val : ℕ) : ZMod 17) =
      ((x.val : ℕ) : ZMod 17) - ((a0.val : ℕ) : ZMod 17) := by
  have hAdd : a0 + translateZeroEmb a0 x = x := add_sub_cancel a0 x
  have hVal : x.val = (a0.val + (translateZeroEmb a0 x).val) % 1037 := by
    conv_lhs => rw [← hAdd]
    exact ZMod.val_add a0 (translateZeroEmb a0 x)
  have hCast : ((x.val : ℕ) : ZMod 17) =
      ((a0.val : ℕ) : ZMod 17) + (((translateZeroEmb a0 x).val : ℕ) : ZMod 17) := by
    rw [hVal, L4_nat_mod1037_cast17]; push_cast; rfl
  linear_combination -hCast

lemma L4_pi17_sum {S : Finset (ZMod 1037)} :
    ((((∑ z ∈ S, z).val : ℕ) : ZMod 17)) = ∑ z ∈ S, ((z.val : ℕ) : ZMod 17) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ZMod.val_add, L4_nat_mod1037_cast17]
    push_cast; rw [ih]

/-- Complete zero-GPU analytic refutation of `ValidFonSet 1037 11 A`! -/
lemma L5_n1037_impossible : ¬ ∃ A : Finset (ZMod 1037), ValidFonSet 1037 11 A := by
  rintro ⟨A, hValid⟩
  let π17 : ZMod 1037 → ZMod 17 := fun x => ((x.val : ℕ) : ZMod 17)
  -- Step 1: Prove `π17` is injective on `A` (`c_{17} ≤ 1` via `31 * 2 = 62 > 61`)!
  have hInjPi : Set.InjOn π17 ↑A := by
    intro x hx y hy hPiEq
    by_contra hxy
    obtain ⟨h0', hVal'⟩ := L4_translate_zero hValid hy
    set B' := (A.map (translateZeroEmb y)).erase 0
    have hB'Card : B'.card = 10 := by rw [Finset.card_erase_of_mem h0', hVal'.1]
    let b0 : ZMod 1037 := translateZeroEmb y x
    have hb0B' : b0 ∈ B' :=
      Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hxy, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
    have hb0Mod0 : b0.val % 17 = 0 := by
      have hPi0 : π17 b0 = 0 := by
        dsimp only [π17, b0]; rw [L4_pi17_sub]; exact sub_eq_zero.mpr hPiEq
      have hV0 : (π17 b0).val = 0 := by rw [hPi0]; rfl
      dsimp only [π17] at hV0
      rw [ZMod.val_natCast] at hV0
      exact hV0
    set B_out := B'.erase b0
    have hOutCard : B_out.card = 9 := by rw [Finset.card_erase_of_mem hb0B', hB'Card]
    let φ : Finset (ZMod 1037) → Fin 17 := fun U => ⟨(∑ u ∈ U, u).val % 17, Nat.mod_lt _ (by decide)⟩
    have hSum512 : (∑ r : Fin 17, (B_out.powerset.filter (fun U => φ U = r)).card) = 512 := by
      have hOne : ∀ U ∈ B_out.powerset, (∑ r : Fin 17, if φ U = r then (1 : ℕ) else 0) = 1 := by
        intro U _; rw [← Finset.card_filter]
        have hS : Finset.univ.filter (fun r : Fin 17 => φ U = r) = {φ U} := by ext r; simp [eq_comm]
        rw [hS, Finset.card_singleton]
      calc (∑ r : Fin 17, (B_out.powerset.filter (fun U => φ U = r)).card)
          = ∑ r : Fin 17, ∑ U ∈ B_out.powerset, (if φ U = r then (1 : ℕ) else 0) :=
              Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
        _ = ∑ U ∈ B_out.powerset, ∑ r : Fin 17, (if φ U = r then (1 : ℕ) else 0) := Finset.sum_comm
        _ = ∑ _U ∈ B_out.powerset, (1 : ℕ) := Finset.sum_congr rfl hOne
        _ = B_out.powerset.card := by simp
        _ = 512 := by rw [Finset.card_powerset, hOutCard]; decide
    have hEx31 : ∃ r : Fin 17, 31 ≤ (B_out.powerset.filter (fun U => φ U = r)).card := by
      by_contra hNone
      have hLe30 : ∀ r : Fin 17, (B_out.powerset.filter (fun U => φ U = r)).card ≤ 30 := by
        intro r; have hN : ¬(31 ≤ _) := fun h => hNone ⟨r, h⟩; omega
      have hTot : (∑ r : Fin 17, (B_out.powerset.filter (fun U => φ U = r)).card) ≤ 510 := by
        calc _ ≤ ∑ _r : Fin 17, 30 := Finset.sum_le_sum (fun r _ => hLe30 r)
          _ = 510 := by decide
      omega
    obtain ⟨rStar, hr31⟩ := hEx31
    set P_out := B_out.powerset.filter (fun U => φ U = rStar)
    let comb : Finset (ZMod 1037) × Bool → ZMod 1037 :=
      fun p => if p.2 then b0 + ∑ u ∈ p.1, u else ∑ u ∈ p.1, u
    have hCombInj : Set.InjOn comb ↑(P_out ×ˢ (Finset.univ : Finset Bool)) := by
      intro p1 hp1 p2 hp2 hEq
      rcases Finset.mem_product.mp hp1 with ⟨hp1O, _⟩
      rcases Finset.mem_product.mp hp2 with ⟨hp2O, _⟩
      have h1Sub : p1.1 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1O).1
      have h2Sub : p2.1 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp hp2O).1
      have hb0Not1 : b0 ∉ p1.1 := fun h => (Finset.mem_erase.mp (h1Sub h)).1 rfl
      have hb0Not2 : b0 ∉ p2.1 := fun h => (Finset.mem_erase.mp (h2Sub h)).1 rfl
      let S1 : Finset (ZMod 1037) := if p1.2 then insert b0 p1.1 else p1.1
      let S2 : Finset (ZMod 1037) := if p2.2 then insert b0 p2.1 else p2.1
      have hS1B' : S1 ∈ B'.powerset := by
        dsimp only [S1]; split_ifs
        · exact Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hb0B', h1Sub.trans (Finset.erase_subset _ _)⟩)
        · exact Finset.mem_powerset.mpr (h1Sub.trans (Finset.erase_subset _ _))
      have hS2B' : S2 ∈ B'.powerset := by
        dsimp only [S2]; split_ifs
        · exact Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hb0B', h2Sub.trans (Finset.erase_subset _ _)⟩)
        · exact Finset.mem_powerset.mpr (h2Sub.trans (Finset.erase_subset _ _))
      have hSumS1 : (∑ u ∈ S1, u) = comb p1 := by
        dsimp only [S1, comb]; split_ifs <;> [exact Finset.sum_insert hb0Not1; rfl]
      have hSumS2 : (∑ u ∈ S2, u) = comb p2 := by
        dsimp only [S2, comb]; split_ifs <;> [exact Finset.sum_insert hb0Not2; rfl]
      have hSEq : S1 = S2 := L4_powerset_inj hVal' h0' hS1B' hS2B' (by dsimp only; rw [hSumS1, hSumS2, hEq])
      have hBoolEq : p1.2 = p2.2 := by
        have hMemEq : (b0 ∈ S1) ↔ (b0 ∈ S2) := by rw [hSEq]
        cases hB1 : p1.2 <;> cases hB2 : p2.2 <;> simp [S1, S2, hB1, hB2, hb0Not1, hb0Not2] at hMemEq ⊢
      have hSetEq : p1.1 = p2.1 := by
        have hEr := congrArg (fun T : Finset (ZMod 1037) => T.erase b0) hSEq
        cases hB1 : p1.2 <;> simp [S1, S2, hB1, hBoolEq ▸ hB1, Finset.erase_insert hb0Not1,
          Finset.erase_insert hb0Not2, Finset.erase_eq_of_notMem hb0Not1,
          Finset.erase_eq_of_notMem hb0Not2] at hEr <;> exact hEr
      exact Prod.ext hSetEq hBoolEq
    have hCombImg : (P_out ×ˢ (Finset.univ : Finset Bool)).image comb ⊆
        (Finset.univ : Finset (ZMod 1037)).filter (fun z => z.val % 17 = rStar.val) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨U, b⟩, hUb, rfl⟩
      rcases Finset.mem_product.mp hUb with ⟨hU, _⟩
      have hUMod : (∑ u ∈ U, u).val % 17 = rStar.val := Fin.ext_iff.mp (Finset.mem_filter.mp hU).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [comb]
      split_ifs
      · rw [ZMod.val_add, Nat.mod_mod_of_dvd _ ⟨61, by decide⟩, Nat.add_mod, hb0Mod0, hUMod,
          zero_add, Nat.mod_eq_of_lt rStar.isLt]
      · exact hUMod
    have h62Le61 := Finset.card_le_card hCombImg
    rw [Finset.card_image_of_injOn hCombInj, Finset.card_product,
      show (Finset.univ : Finset Bool).card = 2 by decide, L4_fiber17_in_1037_card rStar] at h62Le61
    omega
  -- Step 2: `S = A.image π17` has `card = 11`, every shift `s0 ∈ S` has `≤ 61` zero-sum subsets!
  set S : Finset (ZMod 17) := A.image π17
  have hSCard : S.card = 11 := by rw [Finset.card_image_of_injOn hInjPi, hValid.1]
  have hShiftLe61 : ∀ s0 ∈ S,
      ((((S.erase s0).image (fun u => u - s0)).powerset).filter
        (fun W => (∑ y ∈ W, y) = 0)).card ≤ 61 := by
    intro s0 hs0
    rcases Finset.mem_image.mp hs0 with ⟨a0, ha0A, rfl⟩
    obtain ⟨h0', hVal'⟩ := L4_translate_zero hValid ha0A
    set B' := (A.map (translateZeroEmb a0)).erase 0
    have hInjB' : Set.InjOn π17 ↑B' := by
      intro z1 hz1 z2 hz2 hEq
      rcases Finset.mem_map.mp (Finset.mem_of_mem_erase hz1) with ⟨x1, hx1, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_of_mem_erase hz2) with ⟨x2, hx2, rfl⟩
      dsimp only [π17] at hEq
      rw [L4_pi17_sub, L4_pi17_sub] at hEq
      have hxEq : π17 x1 = π17 x2 := by dsimp only [π17]; linear_combination hEq
      rw [hInjPi hx1 hx2 hxEq]
    have hImgB' : B'.image π17 = (S.erase (π17 a0)).image (fun u => u - π17 a0) := by
      ext v
      simp only [B', S, Finset.mem_image, Finset.mem_erase, Finset.mem_map,
        translateZeroEmb, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨z, ⟨hz0, x, hxA, rfl⟩, rfl⟩
        have hxa0 : x ≠ a0 := fun h => hz0 (sub_eq_zero.mpr h)
        have hPiNe : π17 x ≠ π17 a0 := fun h => hxa0 (hInjPi hxA ha0A h)
        exact ⟨π17 x, ⟨hPiNe, x, hxA, rfl⟩, (L4_pi17_sub x a0).symm⟩
      · rintro ⟨u, ⟨huNe, x, hxA, rfl⟩, rfl⟩
        have hxa0 : x ≠ a0 := fun h => huNe (h ▸ rfl)
        exact ⟨x - a0, ⟨sub_ne_zero.mpr hxa0, x, hxA, rfl⟩, L4_pi17_sub x a0⟩
    -- Map zero-sum subsets of `B'.image π17` injectively into `{z : ZMod 1037 | z.val % 17 = 0}`!
    let liftSum : Finset (ZMod 17) → ZMod 1037 :=
      fun W => ∑ z ∈ B'.filter (fun z => π17 z ∈ W), z
    set Z17 := (((S.erase (π17 a0)).image (fun u => u - π17 a0)).powerset).filter
      (fun W => (∑ y ∈ W, y) = 0)
    have hPreImg : ∀ W ∈ Z17, (B'.filter (fun z => π17 z ∈ W)).image π17 = W := by
      intro W hW
      have hWSub : W ⊆ B'.image π17 := by
        rw [hImgB']; exact Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1
      ext v
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨z, ⟨_, hzW⟩, rfl⟩; exact hzW
      · intro hvW
        rcases Finset.mem_image.mp (hWSub hvW) with ⟨z, hzB', rfl⟩
        exact ⟨z, ⟨hzB', hvW⟩, rfl⟩
    have hLiftInj : Set.InjOn liftSum ↑Z17 := by
      intro W1 hW1 W2 hW2 hSumEq
      have hEqSet := L4_powerset_inj hVal' h0'
        (Finset.mem_powerset.mpr (Finset.filter_subset _ B'))
        (Finset.mem_powerset.mpr (Finset.filter_subset _ B')) hSumEq
      rw [← hPreImg W1 hW1, ← hPreImg W2 hW2, hEqSet]
    have hLiftImg : Z17.image liftSum ⊆
        (Finset.univ : Finset (ZMod 1037)).filter (fun z => z.val % 17 = 0) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨W, hW, rfl⟩
      have hWSum0 : (∑ y ∈ W, y) = 0 := (Finset.mem_filter.mp hW).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [liftSum]
      have hCast0 : π17 (∑ z ∈ B'.filter (fun z => π17 z ∈ W), z) = 0 := by
        dsimp only [π17]
        rw [L4_pi17_sum]
        have hImgSum : (∑ y ∈ W, y) = ∑ z ∈ B'.filter (fun z => π17 z ∈ W), π17 z := by
          conv_lhs => rw [← hPreImg W hW]
          exact Finset.sum_image (fun z1 hz1 z2 hz2 h =>
            hInjB' (Finset.mem_filter.mp hz1).1 (Finset.mem_filter.mp hz2).1 h)
        dsimp only [π17] at hImgSum
        rw [← hImgSum, hWSum0]
      have hVal0 : (π17 (∑ z ∈ B'.filter (fun z => π17 z ∈ W), z)).val = 0 := by
        rw [hCast0]; rfl
      dsimp only [π17] at hVal0
      rw [ZMod.val_natCast] at hVal0
      exact hVal0
    have hLe61 := Finset.card_le_card hLiftImg
    rw [Finset.card_image_of_injOn hLiftInj,
      L4_fiber17_in_1037_card ⟨0, by decide⟩] at hLe61
    exact hLe61
  -- Step 3: Complement `M = univ \ S` (`card = 6`) maps via `AGL(1, 17)` to `mList ∈ nfAll694`,
  --         contradicting `L2_all_694_normal_forms_exceed_61`!
  set M : Finset (ZMod 17) := Finset.univ \ S
  have hMCard : M.card = 6 := by
    have hU : S.card + M.card = (Finset.univ : Finset (ZMod 17)).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    rw [Finset.card_univ, ZMod.card 17, hSCard] at hU; omega
  obtain ⟨c, t, hcNe0, mList, hmLIn, hMImg⟩ := L3_every_6subset_maps_to_nfAll694 hMCard
  obtain ⟨cInv, hcInvL, hcInvR⟩ := L2_zmod17_exists_inv c hcNe0
  have hAffBij : Function.Bijective (fun x : ZMod 17 => c * x + t) := by
    refine ⟨fun x y h => ?_, fun y => ⟨cInv * (y - t), ?_⟩⟩
    · have : cInv * (c * (x - y)) = 0 := by linear_combination cInv * h
      rw [← mul_assoc, hcInvL, one_mul] at this
      exact sub_eq_zero.mp this
    · calc c * (cInv * (y - t)) + t = (c * cInv) * (y - t) + t := by ring
        _ = y := by rw [hcInvR]; ring
  have hKills : kills61List mList = true := List.all_eq_true.mp L2_all_694_normal_forms_exceed_61 mList hmLIn
  unfold kills61List at hKills
  rcases List.any_eq_true.mp hKills with ⟨s0_nf, hs0InComp, hDecGe62⟩
  have hGe62 : 62 ≤ (dpFold17 (((comp11List mList).filter (fun x => decide (x ≠ s0_nf))).map
      (fun x => x - s0_nf))).v0 := of_decide_eq_true hDecGe62
  have hUnivNd : univList17.Nodup := by decide
  have hUnivEq : univList17.toFinset = Finset.univ := by decide
  have hCompNd : (comp11List mList).Nodup := hUnivNd.filter _
  have hCompEq : (comp11List mList).toFinset = S.image (fun x => c * x + t) := by
    unfold comp11List
    ext y
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_iff, Finset.mem_image]
    have hInUniv : y ∈ univList17 := by
      rw [← List.mem_toFinset, hUnivEq]; exact Finset.mem_univ y
    simp only [hInUniv, true_and, ← List.mem_toFinset, ← hMImg, Finset.mem_image]
    obtain ⟨x, rfl⟩ := hAffBij.2 y
    constructor
    · intro hNotM
      refine ⟨x, ?_, rfl⟩
      by_contra hxNotS
      exact hNotM ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxNotS⟩, rfl⟩
    · rintro ⟨x', hx'S, hEq⟩
      rcases hAffBij.1 hEq with rfl
      rintro ⟨x'', hx''M, hEq''⟩
      rcases hAffBij.1 hEq'' with rfl
      exact (Finset.mem_sdiff.mp hx''M).2 hx'S
  have hs0Img : s0_nf ∈ S.image (fun x => c * x + t) := by
    rw [← hCompEq, List.mem_toFinset]; exact hs0InComp
  rcases Finset.mem_image.mp hs0Img with ⟨s0, hs0S, rfl⟩
  let bList := ((comp11List mList).filter (fun x => decide (x ≠ c * s0 + t))).map
    (fun x => x - (c * s0 + t))
  have hbNd : bList.Nodup := (hCompNd.filter _).map sub_left_injective
  have hDpEq := L2_dpFold17_eq_card_zero_sum bList hbNd 0
  change (dpFold17 bList).v0 = _ at hDpEq
  rw [hDpEq] at hGe62
  -- Biject zero-sum subsets of `bList.toFinset` with zero-sum subsets of `(S.erase s0).image (· - s0)`!
  have hbToF : bList.toFinset = ((S.erase s0).image (fun u => u - s0)).image (fun u => c * u) := by
    ext v
    simp only [bList, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_iff,
      Finset.mem_image, Finset.mem_erase]
    have hMemComp : ∀ y, y ∈ comp11List mList ↔ y ∈ S.image (fun x => c * x + t) := by
      intro y; rw [← hCompEq, List.mem_toFinset]
    simp only [hMemComp, Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨⟨x, hxS, rfl⟩, hyNe⟩, rfl⟩
      have hxs0 : x ≠ s0 := fun h => hyNe (h ▸ rfl)
      exact ⟨x - s0, ⟨x, ⟨hxs0, hxS⟩, rfl⟩, by ring⟩
    · rintro ⟨u, ⟨x, ⟨hxs0, hxS⟩, rfl⟩, rfl⟩
      refine ⟨c * x + t, ⟨⟨x, hxS, rfl⟩, fun h => hxs0 (hAffBij.1 h)⟩, by ring⟩
  rw [hbToF] at hGe62
  set B_orig := (S.erase s0).image (fun u => u - s0)
  have hMulCInj : Function.Injective (fun u : ZMod 17 => c * u) := by
    intro u v h
    dsimp only at h
    calc u = (cInv * c) * u := by rw [hcInvL, one_mul]
      _ = cInv * (c * u) := by ring
      _ = cInv * (c * v) := by rw [h]
      _ = v := by rw [← mul_assoc, hcInvL, one_mul]
  let mapSet : Finset (ZMod 17) → Finset (ZMod 17) := fun W => W.image (fun u => c * u)
  have hMapSetBij :
      (B_orig.powerset.filter (fun W => (∑ y ∈ W, y) = 0)).image mapSet =
      (B_orig.image (fun u => c * u)).powerset.filter (fun W' => (∑ y ∈ W', y) = 0) := by
    ext W'
    simp only [mapSet, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨W, ⟨hWSub, hWSum⟩, rfl⟩
      refine ⟨Finset.image_subset_image hWSub, ?_⟩
      rw [Finset.sum_image (fun _ _ _ _ h => hMulCInj h), ← Finset.mul_sum, hWSum, mul_zero]
    · rintro ⟨hW'Sub, hW'Sum⟩
      let W := W'.image (fun v => cInv * v)
      have hWImg : W.image (fun u => c * u) = W' := by
        dsimp only [W]; rw [Finset.image_image]
        ext v; simp [Function.comp_def, ← mul_assoc, hcInvR]
      refine ⟨W, ⟨?_, ?_⟩, hWImg⟩
      · intro u huW
        rcases Finset.mem_image.mp huW with ⟨v, hvW', rfl⟩
        rcases Finset.mem_image.mp (hW'Sub hvW') with ⟨u0, hu0B, rfl⟩
        have hEqU : cInv * (c * u0) = u0 := by rw [← mul_assoc, hcInvL, one_mul]
        rw [hEqU]
        exact hu0B
      · have hSumImg : (∑ x ∈ W, c * x) = ∑ y ∈ W.image (fun u => c * u), y :=
          (Finset.sum_image (f := fun y : ZMod 17 => y) (fun _ _ _ _ h => hMulCInj h)).symm
        have hSumScale : c * (∑ y ∈ W, y) = 0 := by
          rw [Finset.mul_sum, hSumImg, hWImg, hW'Sum]
        calc (∑ y ∈ W, y) = (cInv * c) * (∑ y ∈ W, y) := by rw [hcInvL, one_mul]
          _ = cInv * (c * (∑ y ∈ W, y)) := by ring
          _ = 0 := by rw [hSumScale, mul_zero]
  have hMapSetInj : Function.Injective mapSet := by
    intro W1 W2 hEq
    have hInv : ∀ W : Finset (ZMod 17), (mapSet W).image (fun v => cInv * v) = W := by
      intro W; dsimp only [mapSet]; rw [Finset.image_image]
      ext u; simp [Function.comp_def, ← mul_assoc, hcInvL]
    rw [← hInv W1, ← hInv W2, hEq]
  rw [← hMapSetBij, Finset.card_image_of_injective _ hMapSetInj] at hGe62
  have hLe61 := hShiftLe61 s0 hs0S
  dsimp only [B_orig] at hGe62
  omega

end N1037Mod17Kill

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet`, `packRq64Or`, `orLane64`, `unpackRq64Lane`,
    and this exact theorem signature! -/
theorem n1037_analytic_impossibility_and_pack_rq64_or_refinement :
    (¬ ∃ A : Finset (ZMod 1037), ValidFonSet 1037 11 A) ∧
    (∀ (q : ℕ) (r : Fin 8 → ℕ), q ≤ 255 → (∀ k : Fin 8, r k < q) →
      packRq64Or r < 2 ^ 64 ∧
      (∀ k : Fin 8, unpackRq64Lane (packRq64Or r) k.val = r k)) ∧
    (∀ r1 r2 : Fin 8 → ℕ, (∀ k : Fin 8, r1 k ≤ 255) → (∀ k : Fin 8, r2 k ≤ 255) →
      packRq64Or r1 = packRq64Or r2 → r1 = r2) ∧
    (∀ (packed k val : ℕ), packed < 2 ^ 64 → k < 8 → val ≤ 255 →
      unpackRq64Lane packed k = 0 →
      orLane64 packed k val < 2 ^ 64 ∧
      unpackRq64Lane (orLane64 packed k val) k = val ∧
      (∀ j < 8, j ≠ k → unpackRq64Lane (orLane64 packed k val) j = unpackRq64Lane packed j)) := by
  refine ⟨L5_n1037_impossible, ?_, L1_packRq64Or_and_orLane64_spec.2.1,
          L1_packRq64Or_and_orLane64_spec.2.2⟩
  intro q r hq hrLt
  exact L1_packRq64Or_and_orLane64_spec.1 r (fun k => le_trans (Nat.le_of_lt (hrLt k)) hq)

/-- Mandatory In-Kernel Sharpness Mutant (`M44` — `MED-1` Bitwise-OR `|=` Regression Witness):
    Relaxing `q ≤ 255` (`val ≤ 255`) to `q ≤ 257` (`val = 256 < 257`) causes `orLane64 0 0 256`
    (`0ULL | (256ULL << 0)`) to bleed bit 0 into adjacent lane `1` (`1 ≠ 0`)! -/
theorem mutant_M44_q257_or_bleeds_into_next_lane :
    ¬ (∀ (q val : ℕ), q ≤ 257 → val < q →
        unpackRq64Lane (orLane64 0 0 val) 1 = unpackRq64Lane 0 1) := by
  intro hMut
  have hBad := hMut 257 256 (by decide) (by decide)
  revert hBad
  decide

/-- Part-1 Exact `+1` Fiber Sharpness Mutant (`F6` Hygiene Seal):
    Raising `q` from `61` (`N = 1,037 = 17 × 61`) by `+1` to `62` permits the 11-subset
    `S17 = [3, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16] ⊂ ZMod 17` across ALL 11 shifts and ALL 17 fibers! -/
def vec17AnyGt (q : ℕ) (v : Vec17) : Bool :=
  decide (q < v.v0)  || decide (q < v.v1)  || decide (q < v.v2)  || decide (q < v.v3)  ||
  decide (q < v.v4)  || decide (q < v.v5)  || decide (q < v.v6)  || decide (q < v.v7)  ||
  decide (q < v.v8)  || decide (q < v.v9)  || decide (q < v.v10) || decide (q < v.v11) ||
  decide (q < v.v12) || decide (q < v.v13) || decide (q < v.v14) || decide (q < v.v15) ||
  decide (q < v.v16)

theorem mutant_M44b_q62_permits_mod17_subset :
    ∃ s17 : List (ZMod 17),
      s17.length = 11 ∧ s17.Nodup ∧
      s17.all (fun s0 =>
        !(vec17AnyGt 62 (dpFold17 ((s17.filter (· != s0)).map (· - s0))))) = true := by
  refine ⟨[3, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16], ?_⟩
  decide

#print axioms n1037_analytic_impossibility_and_pack_rq64_or_refinement
#print axioms mutant_M44_q257_or_bleeds_into_next_lane
#print axioms mutant_M44b_q62_permits_mod17_subset
