import Mathlib

/-!
# Carbon_N1040Mod13MultiShiftKill — Tier-1 Dual-Kernel Proof #45 (Lean 4.36.0 + nanoda_bin)
Zero-GPU (`0.0s`) Analytic Impossibility of `N = 1,040 = 13 × 80` for `n = 11` (`0` `native_decide`!):
1. Pure-Integer Fiber-Pigeonhole Cap (`g = 13, q = 80, m = 6`):
   `⌈2^5 / 13⌉ * 2^5 = 3 * 32 = 96 > 80` ⇒ `∀ s < 13, c_{13}(A, s) ≤ 5`.
2. Dual-Case `AGL(1, 13)` Collapse via Explicit CRT Unit Lifts in `(ZMod 1040)ˣ`:
   - Case A (`∀ r < 13, c_{13}(A, r) ≤ 1`): Midpoint-scaling `(x - m) * (u - m)⁻¹` (`m = 7*(u + v)`)
     maps the 2 empty mod-13 buckets to `{1, 12}`, giving `dp13Shift midpointHist13 0` slot-0 = `82 > 80`.
   - Case B (`2 ≤ max_r c_{13}(A, r) ≤ 5`): Translating a maximum bucket to `0`, scaling a second-max
     nonzero bucket to `1` (`1 ≤ c_1 ≤ c_0`, `∀ i ≥ 2, c_i ≤ c_1`), and reflecting `x ↦ 1 - x` when
     `c_0 = c_1` (`c_2 ≤ c_12`) reduces all histograms to `19,398` canonical 13-tuples, refuted in-kernel
     by a zero-allocation incremental `Vec13` prefix-trie DFS checking ALL 13 residue fibers (`Vec13.anyGt 80`)!
3. Mandatory Exact-Sharpness Mutant (`mutant_M45_q81_permits_mod13_histogram`, sharp by `+1`!):
   At `q = 81` (`+1` above `80`), `[2, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1]` survives ALL 13 shifts
   across ALL 13 residue fibers (`≤ 81`)!
-/

/-- Exact Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Translation embedding `x ↦ x - a0` normalizing any chosen `a0 ∈ A` to `0`. -/
def translateZeroEmb {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

/-- Negation embedding `x ↦ -x` on `ZMod N`. -/
def negEmb (N : ℕ) : ZMod N ↪ ZMod N :=
  ⟨fun x => -x, neg_injective⟩

/-- Invertible scalar-multiplication embedding `x ↦ u * x` on `ZMod N`. -/
def mulUnitEmb {N : ℕ} (u uInv : ZMod N) (hL : uInv * u = 1) : ZMod N ↪ ZMod N :=
  ⟨fun x => u * x, fun x y h => by
    have := congrArg (uInv * ·) h
    simpa only [← mul_assoc, hL, one_mul] using this⟩

@[simp] lemma mulUnitEmb_apply {N : ℕ} (u uInv : ZMod N) (hL : uInv * u = 1) (x : ZMod N) :
    mulUnitEmb u uInv hL x = u * x := rfl

/-- Explicit CRT unit lifts `u_c ∈ (ZMod 1040)ˣ` with `u_c ≡ c (mod 13)` and `u_c ≡ 1 (mod 80)`. -/
def crtUnit1040 (c : ZMod 13) : ZMod 1040 :=
  match c.val with
  | 1 => 1   | 2 => 561 | 3 => 81  | 4 => 641 | 5 => 161 | 6 => 721
  | 7 => 241 | 8 => 801 | 9 => 321 | 10 => 881 | 11 => 401 | 12 => 961
  | _ => 1

/-- Explicit inverse of `crtUnit1040 c` in `ZMod 1040`. -/
def crtUnitInv1040 (c : ZMod 13) : ZMod 1040 :=
  match c.val with
  | 1 => 1   | 2 => 241 | 3 => 321 | 4 => 881 | 5 => 801 | 6 => 401
  | 7 => 561 | 8 => 161 | 9 => 81  | 10 => 641 | 11 => 721 | 12 => 961
  | _ => 1

/-- Flat 13-slot DP vector over `ZMod 13` (zero list indexing!). -/
structure Vec13 where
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
  deriving DecidableEq

def vec13Init : Vec13 :=
  ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Vec13.get (v : Vec13) (r : ZMod 13) : ℕ :=
  match r.val with
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3 | 4 => v.v4 | 5 => v.v5
  | 6 => v.v6 | 7 => v.v7 | 8 => v.v8 | 9 => v.v9 | 10 => v.v10 | 11 => v.v11
  | _ => v.v12

def Vec13.anyGt (v : Vec13) (q : ℕ) : Bool :=
  decide (q < v.v0) || decide (q < v.v1) || decide (q < v.v2) || decide (q < v.v3) ||
  decide (q < v.v4) || decide (q < v.v5) || decide (q < v.v6) || decide (q < v.v7) ||
  decide (q < v.v8) || decide (q < v.v9) || decide (q < v.v10) || decide (q < v.v11) ||
  decide (q < v.v12)

def vec13Step (a : ZMod 13) (v : Vec13) : Vec13 :=
  match a.val with
  | 0  => ⟨v.v0+v.v0, v.v1+v.v1, v.v2+v.v2, v.v3+v.v3, v.v4+v.v4, v.v5+v.v5, v.v6+v.v6,
           v.v7+v.v7, v.v8+v.v8, v.v9+v.v9, v.v10+v.v10, v.v11+v.v11, v.v12+v.v12⟩
  | 1  => ⟨v.v0+v.v12, v.v1+v.v0, v.v2+v.v1, v.v3+v.v2, v.v4+v.v3, v.v5+v.v4, v.v6+v.v5,
           v.v7+v.v6, v.v8+v.v7, v.v9+v.v8, v.v10+v.v9, v.v11+v.v10, v.v12+v.v11⟩
  | 2  => ⟨v.v0+v.v11, v.v1+v.v12, v.v2+v.v0, v.v3+v.v1, v.v4+v.v2, v.v5+v.v3, v.v6+v.v4,
           v.v7+v.v5, v.v8+v.v6, v.v9+v.v7, v.v10+v.v8, v.v11+v.v9, v.v12+v.v10⟩
  | 3  => ⟨v.v0+v.v10, v.v1+v.v11, v.v2+v.v12, v.v3+v.v0, v.v4+v.v1, v.v5+v.v2, v.v6+v.v3,
           v.v7+v.v4, v.v8+v.v5, v.v9+v.v6, v.v10+v.v7, v.v11+v.v8, v.v12+v.v9⟩
  | 4  => ⟨v.v0+v.v9, v.v1+v.v10, v.v2+v.v11, v.v3+v.v12, v.v4+v.v0, v.v5+v.v1, v.v6+v.v2,
           v.v7+v.v3, v.v8+v.v4, v.v9+v.v5, v.v10+v.v6, v.v11+v.v7, v.v12+v.v8⟩
  | 5  => ⟨v.v0+v.v8, v.v1+v.v9, v.v2+v.v10, v.v3+v.v11, v.v4+v.v12, v.v5+v.v0, v.v6+v.v1,
           v.v7+v.v2, v.v8+v.v3, v.v9+v.v4, v.v10+v.v5, v.v11+v.v6, v.v12+v.v7⟩
  | 6  => ⟨v.v0+v.v7, v.v1+v.v8, v.v2+v.v9, v.v3+v.v10, v.v4+v.v11, v.v5+v.v12, v.v6+v.v0,
           v.v7+v.v1, v.v8+v.v2, v.v9+v.v3, v.v10+v.v4, v.v11+v.v5, v.v12+v.v6⟩
  | 7  => ⟨v.v0+v.v6, v.v1+v.v7, v.v2+v.v8, v.v3+v.v9, v.v4+v.v10, v.v5+v.v11, v.v6+v.v12,
           v.v7+v.v0, v.v8+v.v1, v.v9+v.v2, v.v10+v.v3, v.v11+v.v4, v.v12+v.v5⟩
  | 8  => ⟨v.v0+v.v5, v.v1+v.v6, v.v2+v.v7, v.v3+v.v8, v.v4+v.v9, v.v5+v.v10, v.v6+v.v11,
           v.v7+v.v12, v.v8+v.v0, v.v9+v.v1, v.v10+v.v2, v.v11+v.v3, v.v12+v.v4⟩
  | 9  => ⟨v.v0+v.v4, v.v1+v.v5, v.v2+v.v6, v.v3+v.v7, v.v4+v.v8, v.v5+v.v9, v.v6+v.v10,
           v.v7+v.v11, v.v8+v.v12, v.v9+v.v0, v.v10+v.v1, v.v11+v.v2, v.v12+v.v3⟩
  | 10 => ⟨v.v0+v.v3, v.v1+v.v4, v.v2+v.v5, v.v3+v.v6, v.v4+v.v7, v.v5+v.v8, v.v6+v.v9,
           v.v7+v.v10, v.v8+v.v11, v.v9+v.v12, v.v10+v.v0, v.v11+v.v1, v.v12+v.v2⟩
  | 11 => ⟨v.v0+v.v2, v.v1+v.v3, v.v2+v.v4, v.v3+v.v5, v.v4+v.v6, v.v5+v.v7, v.v6+v.v8,
           v.v7+v.v9, v.v8+v.v10, v.v9+v.v11, v.v10+v.v12, v.v11+v.v0, v.v12+v.v1⟩
  | _  => ⟨v.v0+v.v1, v.v1+v.v2, v.v2+v.v3, v.v3+v.v4, v.v4+v.v5, v.v5+v.v6, v.v6+v.v7,
           v.v7+v.v8, v.v8+v.v9, v.v9+v.v10, v.v10+v.v11, v.v11+v.v12, v.v12+v.v0⟩

def vec13AddMul (a : ZMod 13) : ℕ → Vec13 → Vec13
  | 0, v => v
  | k + 1, v => vec13Step a (vec13AddMul a k v)

/-- 13-bucket histogram representation. -/
structure Hist13 where
  h0 : ℕ
  h1 : ℕ
  h2 : ℕ
  h3 : ℕ
  h4 : ℕ
  h5 : ℕ
  h6 : ℕ
  h7 : ℕ
  h8 : ℕ
  h9 : ℕ
  h10 : ℕ
  h11 : ℕ
  h12 : ℕ
  deriving DecidableEq

def Hist13.get (h : Hist13) (r : ZMod 13) : ℕ :=
  match r.val with
  | 0 => h.h0 | 1 => h.h1 | 2 => h.h2 | 3 => h.h3 | 4 => h.h4 | 5 => h.h5
  | 6 => h.h6 | 7 => h.h7 | 8 => h.h8 | 9 => h.h9 | 10 => h.h10 | 11 => h.h11
  | _ => h.h12

/-- Exact shifted subset-sum DP of `Hist13` centered at occupied shift `r0 : ZMod 13`. -/
def dp13Shift (h : Hist13) (r0 : ZMod 13) : Vec13 :=
  let c := fun d : ZMod 13 => if d = 0 then h.get r0 - 1 else h.get (r0 + d)
  vec13AddMul 12 (c 12) (vec13AddMul 11 (c 11) (vec13AddMul 10 (c 10)
    (vec13AddMul 9 (c 9) (vec13AddMul 8 (c 8) (vec13AddMul 7 (c 7)
      (vec13AddMul 6 (c 6) (vec13AddMul 5 (c 5) (vec13AddMul 4 (c 4)
        (vec13AddMul 3 (c 3) (vec13AddMul 2 (c 2) (vec13AddMul 1 (c 1)
          (vec13AddMul 0 (c 0) vec13Init))))))))))))

/-- Remaining occupied shifts `r0 ∈ {1..12}` (invoked ONLY on the 7.3% surviving `r0 = 0`!). -/
def kills80Rest (h : Hist13) : Bool :=
  (decide (1 ≤ h.h1) && (dp13Shift h 1).anyGt 80) ||
  (decide (1 ≤ h.h2) && (dp13Shift h 2).anyGt 80) ||
  (decide (1 ≤ h.h3) && (dp13Shift h 3).anyGt 80) ||
  (decide (1 ≤ h.h4) && (dp13Shift h 4).anyGt 80) ||
  (decide (1 ≤ h.h5) && (dp13Shift h 5).anyGt 80) ||
  (decide (1 ≤ h.h6) && (dp13Shift h 6).anyGt 80) ||
  (decide (1 ≤ h.h7) && (dp13Shift h 7).anyGt 80) ||
  (decide (1 ≤ h.h8) && (dp13Shift h 8).anyGt 80) ||
  (decide (1 ≤ h.h9) && (dp13Shift h 9).anyGt 80) ||
  (decide (1 ≤ h.h10) && (dp13Shift h 10).anyGt 80) ||
  (decide (1 ≤ h.h11) && (dp13Shift h 11).anyGt 80) ||
  (decide (1 ≤ h.h12) && (dp13Shift h 12).anyGt 80)

def kills80Hist13 (h : Hist13) : Bool :=
  (decide (1 ≤ h.h0) && (dp13Shift h 0).anyGt 80) || kills80Rest h

/-- Zero-list bounded universal quantifier over `{0, ..., n}` (`O(n)` depth, `n ≤ 5`!). -/
def allRangeLe : ℕ → (ℕ → Bool) → Bool
  | 0, f => f 0
  | k + 1, f => allRangeLe k f && f (k + 1)

lemma L0_allRangeLe_sound : ∀ (n : ℕ) (f : ℕ → Bool),
    allRangeLe n f = true → ∀ x ≤ n, f x = true
  | 0, f, h, x, hx => by
    have hx0 : x = 0 := by omega
    subst hx0; exact h
  | k + 1, f, h, x, hx => by
    simp only [allRangeLe, Bool.and_eq_true] at h
    by_cases hEq : x = k + 1
    · subst hEq; exact h.2
    · exact L0_allRangeLe_sound k f h.1 x (by omega)

/-- Incremental `r0 = 0` prefix-trie DFS over `h2..h12` (`cap = c1`, max recursion depth `≤ 18`!). -/
def dfs13_12 (c0 c1 cap h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 rem : ℕ) (v : Vec13) : Bool :=
  if rem ≤ cap then
    if decide (c0 = c1) && !(decide (h2 ≤ rem)) then true
    else
      if (vec13AddMul 12 rem v).anyGt 80 then true
      else kills80Rest ⟨c0, c1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, rem⟩
  else true

def dfs13_11 (c0 c1 cap h2 h3 h4 h5 h6 h7 h8 h9 h10 rem : ℕ) (v : Vec13) : Bool :=
  allRangeLe (Nat.min rem cap) (fun h11 =>
    dfs13_12 c0 c1 cap h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (rem - h11) (vec13AddMul 11 h11 v))

def dfs13_10 (c0 c1 cap h2 h3 h4 h5 h6 h7 h8 h9 rem : ℕ) (v : Vec13) : Bool :=
  allRangeLe (Nat.min rem cap) (fun h10 =>
    dfs13_11 c0 c1 cap h2 h3 h4 h5 h6 h7 h8 h9 h10 (rem - h10) (vec13AddMul 10 h10 v))

def dfs13_9 (c0 c1 cap h2 h3 h4 h5 h6 h7 h8 rem : ℕ) (v : Vec13) : Bool :=
  allRangeLe (Nat.min rem cap) (fun h9 =>
    dfs13_10 c0 c1 cap h2 h3 h4 h5 h6 h7 h8 h9 (rem - h9) (vec13AddMul 9 h9 v))

def dfs13_8 (c0 c1 cap h2 h3 h4 h5 h6 h7 rem : ℕ) (v : Vec13) : Bool :=
  allRangeLe (Nat.min rem cap) (fun h8 =>
    dfs13_9 c0 c1 cap h2 h3 h4 h5 h6 h7 h8 (rem - h8) (vec13AddMul 8 h8 v))

def dfs13_7 (c0 c1 cap h2 h3 h4 h5 h6 rem : ℕ) (v : Vec13) : Bool :=
  allRangeLe (Nat.min rem cap) (fun h7 =>
    dfs13_8 c0 c1 cap h2 h3 h4 h5 h6 h7 (rem - h7) (vec13AddMul 7 h7 v))

def dfs13_6 (c0 c1 cap h2 h3 h4 h5 rem : ℕ) (v : Vec13) : Bool :=
  allRangeLe (Nat.min rem cap) (fun h6 =>
    dfs13_7 c0 c1 cap h2 h3 h4 h5 h6 (rem - h6) (vec13AddMul 6 h6 v))

def dfs13_5 (c0 c1 cap h2 h3 h4 rem : ℕ) (v : Vec13) : Bool :=
  allRangeLe (Nat.min rem cap) (fun h5 =>
    dfs13_6 c0 c1 cap h2 h3 h4 h5 (rem - h5) (vec13AddMul 5 h5 v))

def dfs13_4 (c0 c1 cap h2 h3 rem : ℕ) (v : Vec13) : Bool :=
  allRangeLe (Nat.min rem cap) (fun h4 =>
    dfs13_5 c0 c1 cap h2 h3 h4 (rem - h4) (vec13AddMul 4 h4 v))

def dfs13_3 (c0 c1 cap h2 rem : ℕ) (v : Vec13) : Bool :=
  allRangeLe (Nat.min rem cap) (fun h3 =>
    dfs13_4 c0 c1 cap h2 h3 (rem - h3) (vec13AddMul 3 h3 v))

def dfs13_2 (c0 c1 cap rem : ℕ) (v : Vec13) : Bool :=
  allRangeLe (Nat.min rem cap) (fun h2 =>
    dfs13_3 c0 c1 cap h2 (rem - h2) (vec13AddMul 2 h2 v))

def vStart13 (c0 c1 : ℕ) : Vec13 :=
  vec13AddMul 1 c1 (vec13AddMul 0 (c0 - 1) vec13Init)

def dfs13Start (c0 c1 : ℕ) : Bool :=
  dfs13_2 c0 c1 c1 (11 - c0 - c1) (vStart13 c0 c1)

section KernelDecideTrie

/-- Case A midpoint histogram: `{1, 12}` empty, all other 11 buckets = `1`. -/
def midpointHist13 : Hist13 :=
  ⟨1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0⟩

lemma L1_midpoint13_killed : (dp13Shift midpointHist13 0).anyGt 80 = true := by decide

-- All 14 canonical `(c0, c1)` pairs (`2 ≤ c0 ≤ 5`, `1 ≤ c1 ≤ c0`), slicing heavy `(2,2),(3,2),(3,3),(4,2)` by `h2`/`h3`:
lemma L1_trie_2_1 : dfs13Start 2 1 = true := by decide
lemma L1_trie_2_2_00 : dfs13_4 2 2 2 0 0 7 (vec13AddMul 3 0 (vec13AddMul 2 0 (vStart13 2 2))) = true := by decide
lemma L1_trie_2_2_01 : dfs13_4 2 2 2 0 1 6 (vec13AddMul 3 1 (vec13AddMul 2 0 (vStart13 2 2))) = true := by decide
lemma L1_trie_2_2_02 : dfs13_4 2 2 2 0 2 5 (vec13AddMul 3 2 (vec13AddMul 2 0 (vStart13 2 2))) = true := by decide
lemma L1_trie_2_2_10 : dfs13_4 2 2 2 1 0 6 (vec13AddMul 3 0 (vec13AddMul 2 1 (vStart13 2 2))) = true := by decide
lemma L1_trie_2_2_11 : dfs13_4 2 2 2 1 1 5 (vec13AddMul 3 1 (vec13AddMul 2 1 (vStart13 2 2))) = true := by decide
lemma L1_trie_2_2_12 : dfs13_4 2 2 2 1 2 4 (vec13AddMul 3 2 (vec13AddMul 2 1 (vStart13 2 2))) = true := by decide
lemma L1_trie_2_2_2 : dfs13_3 2 2 2 2 5 (vec13AddMul 2 2 (vStart13 2 2)) = true := by decide

lemma L1_trie_3_1 : dfs13Start 3 1 = true := by decide
lemma L1_trie_3_2_0 : dfs13_3 3 2 2 0 6 (vec13AddMul 2 0 (vStart13 3 2)) = true := by decide
lemma L1_trie_3_2_1 : dfs13_3 3 2 2 1 5 (vec13AddMul 2 1 (vStart13 3 2)) = true := by decide
lemma L1_trie_3_2_2 : dfs13_3 3 2 2 2 4 (vec13AddMul 2 2 (vStart13 3 2)) = true := by decide

lemma L1_trie_3_3_0 : dfs13_3 3 3 3 0 5 (vec13AddMul 2 0 (vStart13 3 3)) = true := by decide
lemma L1_trie_3_3_1 : dfs13_3 3 3 3 1 4 (vec13AddMul 2 1 (vStart13 3 3)) = true := by decide
lemma L1_trie_3_3_2 : dfs13_3 3 3 3 2 3 (vec13AddMul 2 2 (vStart13 3 3)) = true := by decide
lemma L1_trie_3_3_3 : dfs13_3 3 3 3 3 2 (vec13AddMul 2 3 (vStart13 3 3)) = true := by decide

lemma L1_trie_4_1 : dfs13Start 4 1 = true := by decide
lemma L1_trie_4_2_0 : dfs13_3 4 2 2 0 5 (vec13AddMul 2 0 (vStart13 4 2)) = true := by decide
lemma L1_trie_4_2_1 : dfs13_3 4 2 2 1 4 (vec13AddMul 2 1 (vStart13 4 2)) = true := by decide
lemma L1_trie_4_2_2 : dfs13_3 4 2 2 2 3 (vec13AddMul 2 2 (vStart13 4 2)) = true := by decide
lemma L1_trie_4_3 : dfs13Start 4 3 = true := by decide
lemma L1_trie_4_4 : dfs13Start 4 4 = true := by decide

lemma L1_trie_5_1 : dfs13Start 5 1 = true := by decide
lemma L1_trie_5_2 : dfs13Start 5 2 = true := by decide
lemma L1_trie_5_3 : dfs13Start 5 3 = true := by decide
lemma L1_trie_5_4 : dfs13Start 5 4 = true := by decide
lemma L1_trie_5_5 : dfs13Start 5 5 = true := by decide

lemma L0_allRangeLe_2 (f : ℕ → Bool) (h0 : f 0 = true) (h1 : f 1 = true) (h2 : f 2 = true) :
    allRangeLe 2 f = true := by simp [allRangeLe, h0, h1, h2]

lemma L0_allRangeLe_3 (f : ℕ → Bool) (h0 : f 0 = true) (h1 : f 1 = true) (h2 : f 2 = true)
    (h3 : f 3 = true) : allRangeLe 3 f = true := by simp [allRangeLe, h0, h1, h2, h3]

lemma L1_dfs13Start_all_true {c0 c1 : ℕ} (hc0 : 2 ≤ c0 ∧ c0 ≤ 5) (hc1 : 1 ≤ c1 ∧ c1 ≤ c0) :
    dfs13Start c0 c1 = true := by
  have hc0' : c0 = 2 ∨ c0 = 3 ∨ c0 = 4 ∨ c0 = 5 := by omega
  rcases hc0' with rfl | rfl | rfl | rfl
  · have hc1' : c1 = 1 ∨ c1 = 2 := by omega
    rcases hc1' with rfl | rfl
    · exact L1_trie_2_1
    · change dfs13_2 2 2 2 7 (vStart13 2 2) = true
      unfold dfs13_2
      rw [show Nat.min 7 2 = 2 by decide]
      refine L0_allRangeLe_2 _ ?_ ?_ L1_trie_2_2_2
      · unfold dfs13_3; rw [show Nat.min 7 2 = 2 by decide]
        exact L0_allRangeLe_2 _ L1_trie_2_2_00 L1_trie_2_2_01 L1_trie_2_2_02
      · unfold dfs13_3; rw [show Nat.min 6 2 = 2 by decide]
        exact L0_allRangeLe_2 _ L1_trie_2_2_10 L1_trie_2_2_11 L1_trie_2_2_12
  · have hc1' : c1 = 1 ∨ c1 = 2 ∨ c1 = 3 := by omega
    rcases hc1' with rfl | rfl | rfl
    · exact L1_trie_3_1
    · change dfs13_2 3 2 2 6 (vStart13 3 2) = true
      unfold dfs13_2; rw [show Nat.min 6 2 = 2 by decide]
      exact L0_allRangeLe_2 _ L1_trie_3_2_0 L1_trie_3_2_1 L1_trie_3_2_2
    · change dfs13_2 3 3 3 5 (vStart13 3 3) = true
      unfold dfs13_2; rw [show Nat.min 5 3 = 3 by decide]
      exact L0_allRangeLe_3 _ L1_trie_3_3_0 L1_trie_3_3_1 L1_trie_3_3_2 L1_trie_3_3_3
  · have hc1' : c1 = 1 ∨ c1 = 2 ∨ c1 = 3 ∨ c1 = 4 := by omega
    rcases hc1' with rfl | rfl | rfl | rfl
    · exact L1_trie_4_1
    · change dfs13_2 4 2 2 5 (vStart13 4 2) = true
      unfold dfs13_2; rw [show Nat.min 5 2 = 2 by decide]
      exact L0_allRangeLe_2 _ L1_trie_4_2_0 L1_trie_4_2_1 L1_trie_4_2_2
    · exact L1_trie_4_3
    · exact L1_trie_4_4
  · have hc1' : c1 = 1 ∨ c1 = 2 ∨ c1 = 3 ∨ c1 = 4 ∨ c1 = 5 := by omega
    rcases hc1' with rfl | rfl | rfl | rfl | rfl
    · exact L1_trie_5_1
    · exact L1_trie_5_2
    · exact L1_trie_5_3
    · exact L1_trie_5_4
    · exact L1_trie_5_5

/-- Exact soundness of the zero-allocation incremental `Vec13` prefix-trie DFS! -/
lemma L1_dfs13Start_sound {h : Hist13}
    (hc0 : 2 ≤ h.h0 ∧ h.h0 ≤ 5) (hc1 : 1 ≤ h.h1 ∧ h.h1 ≤ h.h0)
    (hCap : h.h2 ≤ h.h1 ∧ h.h3 ≤ h.h1 ∧ h.h4 ≤ h.h1 ∧ h.h5 ≤ h.h1 ∧ h.h6 ≤ h.h1 ∧
            h.h7 ≤ h.h1 ∧ h.h8 ≤ h.h1 ∧ h.h9 ≤ h.h1 ∧ h.h10 ≤ h.h1 ∧ h.h11 ≤ h.h1 ∧ h.h12 ≤ h.h1)
    (hSum : h.h0 + h.h1 + h.h2 + h.h3 + h.h4 + h.h5 + h.h6 + h.h7 + h.h8 + h.h9 + h.h10 + h.h11 + h.h12 = 11)
    (hSym : h.h0 = h.h1 → h.h2 ≤ h.h12) :
    kills80Hist13 h = true := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  dsimp only at hc0 hc1 hCap hSum hSym
  rcases hCap with ⟨hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12⟩
  have h2_ok := L0_allRangeLe_sound _ _ (L1_dfs13Start_all_true hc0 hc1) h2 (Nat.le_min.mpr ⟨by omega, hc2⟩)
  have h3_ok := L0_allRangeLe_sound _ _ h2_ok h3 (Nat.le_min.mpr ⟨by omega, hc3⟩)
  have h4_ok := L0_allRangeLe_sound _ _ h3_ok h4 (Nat.le_min.mpr ⟨by omega, hc4⟩)
  have h5_ok := L0_allRangeLe_sound _ _ h4_ok h5 (Nat.le_min.mpr ⟨by omega, hc5⟩)
  have h6_ok := L0_allRangeLe_sound _ _ h5_ok h6 (Nat.le_min.mpr ⟨by omega, hc6⟩)
  have h7_ok := L0_allRangeLe_sound _ _ h6_ok h7 (Nat.le_min.mpr ⟨by omega, hc7⟩)
  have h8_ok := L0_allRangeLe_sound _ _ h7_ok h8 (Nat.le_min.mpr ⟨by omega, hc8⟩)
  have h9_ok := L0_allRangeLe_sound _ _ h8_ok h9 (Nat.le_min.mpr ⟨by omega, hc9⟩)
  have h10_ok := L0_allRangeLe_sound _ _ h9_ok h10 (Nat.le_min.mpr ⟨by omega, hc10⟩)
  have h11_ok := L0_allRangeLe_sound _ _ h10_ok h11 (Nat.le_min.mpr ⟨by omega, hc11⟩)
  have hRemEq : 11 - h0 - h1 - h2 - h3 - h4 - h5 - h6 - h7 - h8 - h9 - h10 - h11 = h12 := by omega
  rw [hRemEq] at h11_ok
  unfold dfs13_12 at h11_ok
  have hNotSkip : (decide (h0 = h1) && !(decide (h2 ≤ h12))) = false := by
    by_cases hEq : h0 = h1
    · simp [hEq, hSym hEq]
    · simp [hEq]
  simp only [hc12, ↓reduceIte, hNotSkip, Bool.false_eq_true] at h11_ok
  have hDp0Eq : vec13AddMul 12 h12 (vec13AddMul 11 h11 (vec13AddMul 10 h10
      (vec13AddMul 9 h9 (vec13AddMul 8 h8 (vec13AddMul 7 h7
        (vec13AddMul 6 h6 (vec13AddMul 5 h5 (vec13AddMul 4 h4
          (vec13AddMul 3 h3 (vec13AddMul 2 h2 (vStart13 h0 h1))))))))))) =
      dp13Shift ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ 0 := rfl
  unfold kills80Hist13
  rw [← hDp0Eq]
  by_cases hGt : (vec13AddMul 12 h12 (vec13AddMul 11 h11 (vec13AddMul 10 h10
      (vec13AddMul 9 h9 (vec13AddMul 8 h8 (vec13AddMul 7 h7
        (vec13AddMul 6 h6 (vec13AddMul 5 h5 (vec13AddMul 4 h4
          (vec13AddMul 3 h3 (vec13AddMul 2 h2 (vStart13 h0 h1)))))))))))).anyGt 80 = true
  · have hPos0 : 1 ≤ h0 := by omega
    simp [hPos0, hGt]
  · have hGtF : (vec13AddMul 12 h12 (vec13AddMul 11 h11 (vec13AddMul 10 h10
        (vec13AddMul 9 h9 (vec13AddMul 8 h8 (vec13AddMul 7 h7
          (vec13AddMul 6 h6 (vec13AddMul 5 h5 (vec13AddMul 4 h4
            (vec13AddMul 3 h3 (vec13AddMul 2 h2 (vStart13 h0 h1)))))))))))).anyGt 80 = false :=
      Bool.eq_false_iff.mpr hGt
    rw [hGtF] at h11_ok
    simp only [Bool.false_eq_true, ↓reduceIte] at h11_ok
    simp [h11_ok]

end KernelDecideTrie

section Vec13AlgebraAndFonollosa

lemma L2_vec13_anyGt_iff (v : Vec13) (q : ℕ) :
    v.anyGt q = true ↔ ∃ s : ZMod 13, q < v.get s := by
  constructor
  · intro h
    unfold Vec13.anyGt at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (((((((((((h0|h1)|h2)|h3)|h4)|h5)|h6)|h7)|h8)|h9)|h10)|h11)|h12
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
    · exact ⟨5, h5⟩
    · exact ⟨6, h6⟩
    · exact ⟨7, h7⟩
    · exact ⟨8, h8⟩
    · exact ⟨9, h9⟩
    · exact ⟨10, h10⟩
    · exact ⟨11, h11⟩
    · exact ⟨12, h12⟩
  · rintro ⟨s, hs⟩
    unfold Vec13.anyGt
    fin_cases s <;> simp only [Vec13.get, Bool.or_eq_true, decide_eq_true_eq] at hs ⊢ <;> tauto

lemma L2_vec13Step_get (a s : ZMod 13) (v : Vec13) :
    (vec13Step a v).get s = v.get s + v.get (s - a) := by
  fin_cases a <;> fin_cases s <;> rfl

lemma L2_crtUnit_spec (c : ZMod 13) (hc : c ≠ 0) :
    crtUnit1040 c * crtUnitInv1040 c = 1 ∧
    crtUnitInv1040 c * crtUnit1040 c = 1 ∧
    (((crtUnit1040 c).val : ℕ) : ZMod 13) = c := by
  fin_cases c
  · exact absurd rfl hc
  all_goals exact ⟨rfl, rfl, rfl⟩

lemma L2_finset_val_sum {R : Type*} [AddCommMonoid R] (S : Finset R) :
    S.val.sum = ∑ x ∈ S, x := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [ih]

lemma L2_multiset_sub_sum {N : ℕ} (a0 : ZMod N) (M : Multiset (ZMod N)) :
    (M.map (fun y => y - a0)).sum = M.sum - (M.card : ZMod N) * a0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]; ring

lemma L2_translate_zero {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) {a0 : ZMod N} (ha0 : a0 ∈ A) :
    (0 : ZMod N) ∈ A.map (translateZeroEmb a0) ∧
    ValidFonSet N n (A.map (translateZeroEmb a0)) := by
  refine ⟨Finset.mem_map.mpr ⟨a0, ha0, sub_self a0⟩, ⟨by simpa using hValid.1, ?_⟩⟩
  intro M' hSupp' hCard' hSum'
  set M : Multiset (ZMod N) := M'.map (fun z => z + a0)
  have hBack : M.map (translateZeroEmb a0) = M' := by
    simp only [M, Multiset.map_map, Function.comp_def, translateZeroEmb,
      Function.Embedding.coeFn_mk, add_sub_cancel_right, Multiset.map_id']
  have hSupp : ∀ x ∈ M, x ∈ A := by
    intro x hx; rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩
    rcases Finset.mem_map.mp (hSupp' z hz) with ⟨a, ha, haE⟩
    have hE : a = z + a0 := by
      simp only [translateZeroEmb, Function.Embedding.coeFn_mk] at haE; linear_combination haE
    exact hE ▸ ha
  have hCard : M.card = n := by simpa [M] using hCard'
  have hSum : M.sum = ∑ x ∈ A, x := by
    have hM' : M'.sum = M.sum - (M.card : ZMod N) * a0 := by
      rw [← hBack]; exact L2_multiset_sub_sum a0 M
    have hA' : (∑ z ∈ A.map (translateZeroEmb a0), z) = (∑ x ∈ A, x) - (A.card : ZMod N) * a0 := by
      rw [Finset.sum_map]
      change (A.val.map (fun y => y - a0)).sum = _
      rw [L2_multiset_sub_sum, Finset.card_def, L2_finset_val_sum]
    rw [hM', hA', hCard, hValid.1] at hSum'; linear_combination hSum'
  have hMA : M = A.val := hValid.2 M hSupp hCard hSum
  rw [← hBack, hMA]; rfl

lemma L2_multiset_mul_sum {N : ℕ} (u : ZMod N) (M : Multiset (ZMod N)) :
    (M.map (fun y => u * y)).sum = u * M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring

/-- Multiplying by any invertible `u` (`u * uInv = 1`) preserves `ValidFonSet`. -/
lemma L2_validFonSet_mulUnit {N n : ℕ} {A : Finset (ZMod N)} (hValid : ValidFonSet N n A)
    {u uInv : ZMod N} (hL : uInv * u = 1) (hR : u * uInv = 1) :
    ValidFonSet N n (A.map (mulUnitEmb u uInv hL)) := by
  refine ⟨by simpa using hValid.1, ?_⟩
  intro M' hSupp' hCard' hSum'
  set M : Multiset (ZMod N) := M'.map (fun z => uInv * z)
  have hBack : M.map (mulUnitEmb u uInv hL) = M' := by
    simp only [M, Multiset.map_map]
    have hComp : ((fun x : ZMod N => (mulUnitEmb u uInv hL) x) ∘ (fun z => uInv * z)) = id := by
      funext z; simp only [Function.comp_def, mulUnitEmb_apply, id_eq]
      rw [← mul_assoc, hR, one_mul]
    rw [hComp, Multiset.map_id]
  have hSupp : ∀ x ∈ M, x ∈ A := by
    intro x hx; rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩
    rcases Finset.mem_map.mp (hSupp' z hz) with ⟨a, ha, haE⟩
    have hE : a = uInv * z := by
      change u * a = z at haE
      have := congrArg (uInv * ·) haE
      simpa only [← mul_assoc, hL, one_mul] using this
    exact hE ▸ ha
  have hCard : M.card = n := by simpa [M] using hCard'
  have hSum : M.sum = ∑ x ∈ A, x := by
    have hM' : M'.sum = u * M.sum := by
      rw [← hBack]; exact L2_multiset_mul_sum u M
    have hA' : (∑ z ∈ A.map (mulUnitEmb u uInv hL), z) = u * ∑ x ∈ A, x := by
      rw [Finset.sum_map]
      change (A.val.map (fun y => u * y)).sum = _
      rw [L2_multiset_mul_sum, L2_finset_val_sum]
    rw [hM', hA'] at hSum'
    have := congrArg (uInv * ·) hSum'
    simpa only [← mul_assoc, hL, one_mul] using this
  have hMA : M = A.val := hValid.2 M hSupp hCard hSum
  rw [← hBack, hMA]; rfl

lemma L2_validFonSet_neg {N n : ℕ} {A : Finset (ZMod N)} (hValid : ValidFonSet N n A) :
    ValidFonSet N n (A.map (negEmb N)) := by
  have h := L2_validFonSet_mulUnit hValid (u := (-1 : ZMod N)) (uInv := (-1 : ZMod N)) (by ring) (by ring)
  have hEq : A.map (negEmb N) = A.map (mulUnitEmb (-1 : ZMod N) (-1) (by ring)) := by
    ext z; simp [negEmb, mulUnitEmb]
  rw [hEq]; exact h

lemma L2_powerset_inj {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A) :
    Set.InjOn (fun W : Finset (ZMod N) => ∑ x ∈ W, x) ↑((A.erase 0).powerset) := by
  intro W1 hW1 W2 hW2 hSumEq
  have hSub1 : W1 ⊆ A.erase 0 := Finset.mem_powerset.mp hW1
  have hSub2 : W2 ⊆ A.erase 0 := Finset.mem_powerset.mp hW2
  by_contra hNe
  have hAsym : ∀ U V : Finset (ZMod N),
      U ⊆ A.erase 0 → V ⊆ A.erase 0 → U ≠ V → U.card ≤ V.card →
      (∑ x ∈ U, x) ≠ (∑ x ∈ V, x) := by
    intro U V hU hV hUV hLe hEq
    have hVA : V ⊆ A := hV.trans (Finset.erase_subset 0 A)
    have hUA : U ⊆ A := hU.trans (Finset.erase_subset 0 A)
    set pad := V.card - U.card
    set R := A \ V
    set M : Multiset (ZMod N) := Multiset.replicate pad 0 + U.val + R.val
    have hUn : V ∪ R = A := Finset.union_sdiff_of_subset hVA
    have hDj : Disjoint V R := Finset.disjoint_sdiff
    have hSupp : ∀ x ∈ M, x ∈ A := by
      intro x hx; simp only [M, Multiset.mem_add, Finset.mem_val] at hx
      rcases hx with (hx0 | hxU) | hxR
      · rw [(Multiset.mem_replicate.mp hx0).2]; exact h0
      · exact hUA hxU
      · exact (Finset.mem_sdiff.mp hxR).1
    have hCard : M.card = n := by
      have hVR : V.card + R.card = n := by rw [← Finset.card_union_of_disjoint hDj, hUn, hValid.1]
      simp only [M, Multiset.card_add, Multiset.card_replicate, ← Finset.card_def]; omega
    have hValA : A.val = V.val + R.val := by
      rw [← hUn, ← Finset.disjUnion_eq_union V R hDj]; rfl
    have hSum : M.sum = ∑ x ∈ A, x := by
      rw [← L2_finset_val_sum A, hValA, Multiset.sum_add]
      simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add]
      rw [L2_finset_val_sum U, L2_finset_val_sum V, hEq]
    have hMA := hValid.2 M hSupp hCard hSum
    have hNE : (V \ U).Nonempty := by
      by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
      exact hUV (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hE) hLe).symm
    obtain ⟨y, hyVU⟩ := hNE; rcases Finset.mem_sdiff.mp hyVU with ⟨hyV, hyNU⟩
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp (hV hyV)).1
    have hyNM : y ∉ M := by
      simp only [M, Multiset.mem_add, Finset.mem_val, not_or]
      exact ⟨⟨fun hR => hy0 (Multiset.mem_replicate.mp hR).2, hyNU⟩,
             fun hR => (Finset.mem_sdiff.mp hR).2 hyV⟩
    exact hyNM (hMA ▸ Finset.mem_def.mp (hVA hyV))
  by_cases hLe : W1.card ≤ W2.card
  · exact hAsym W1 W2 hSub1 hSub2 hNe hLe hSumEq
  · exact hAsym W2 W1 hSub2 hSub1 (Ne.symm hNe) (by omega) hSumEq.symm

/-- Pure-integer Fiber-Pigeonhole on `N = 1,040`: `g = 13, q = 80, m = 6` ⇒ `c_{13}(A, s) ≤ 5`! -/
lemma L3_mod13_cap_le_5 {A : Finset (ZMod 1040)} (hValid : ValidFonSet 1040 11 A) (s : ℕ) :
    (A.filter (fun x => x.val % 13 = s)).card ≤ 5 := by
  set As := A.filter (fun x => x.val % 13 = s)
  by_contra hGe
  have hGe6 : 6 ≤ As.card := by omega
  obtain ⟨a0, ha0As⟩ := Finset.card_pos.mp (by omega : 0 < As.card)
  rcases Finset.mem_filter.mp ha0As with ⟨ha0A, ha0M⟩
  obtain ⟨h0', hVal'⟩ := L2_translate_zero hValid ha0A
  set B := (A.map (translateZeroEmb a0)).erase 0
  have hBCard : B.card = 10 := by
    rw [Finset.card_erase_of_mem h0', Finset.card_map, hValid.1]
  have hDvd : 13 ∣ 1040 := ⟨80, by decide⟩
  have hSub0 : (As.erase a0).map (translateZeroEmb a0) ⊆ B.filter (fun y => y.val % 13 = 0) := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hxE, rfl⟩
    rcases Finset.mem_erase.mp hxE with ⟨hxNe, hxAs⟩
    rcases Finset.mem_filter.mp hxAs with ⟨hxA, hxM⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 => hxNe (sub_eq_zero.mp h0),
      Finset.mem_map.mpr ⟨x, hxA, rfl⟩⟩, ?_⟩
    have hAdd : a0 + translateZeroEmb a0 x = x := add_sub_cancel a0 x
    have hVal : x.val = (a0.val + (translateZeroEmb a0 x).val) % 1040 := by
      conv_lhs => rw [← hAdd]; exact ZMod.val_add a0 (translateZeroEmb a0 x)
    have hEqMod : x.val % 13 = (a0.val % 13 + (translateZeroEmb a0 x).val % 13) % 13 := by
      rw [hVal, Nat.mod_mod_of_dvd _ hDvd, Nat.add_mod]
    rw [hxM, ha0M] at hEqMod
    have hLt1 : (translateZeroEmb a0 x).val % 13 < 13 := Nat.mod_lt _ (by decide)
    have hLtS : s < 13 := by rw [← ha0M]; exact Nat.mod_lt _ (by decide)
    omega
  have hGe5 : 5 ≤ (B.filter (fun y => y.val % 13 = 0)).card := by
    have hC := Finset.card_le_card hSub0
    rw [Finset.card_map, Finset.card_erase_of_mem ha0As] at hC; omega
  obtain ⟨B_in, hBinSubF, hBinCard⟩ := Finset.exists_subset_card_eq hGe5
  have hBinB : B_in ⊆ B := hBinSubF.trans (Finset.filter_subset _ B)
  set B_out := B \ B_in
  have hDisj : Disjoint B_out B_in := Finset.sdiff_disjoint
  have hOutCard : B_out.card = 5 := by
    have hU : B_in.card + B_out.card = B.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBinB]
    omega
  let φ : Finset (ZMod 1040) → Fin 13 := fun U => ⟨(∑ u ∈ U, u).val % 13, Nat.mod_lt _ (by decide)⟩
  have hSumPow : (∑ r : Fin 13, (B_out.powerset.filter (fun U => φ U = r)).card) = 32 := by
    have hOne : ∀ U ∈ B_out.powerset, (∑ r : Fin 13, if φ U = r then (1 : ℕ) else 0) = 1 := by
      intro U _; rw [← Finset.card_filter]
      have hS : Finset.univ.filter (fun r : Fin 13 => φ U = r) = {φ U} := by ext r; simp [eq_comm]
      rw [hS, Finset.card_singleton]
    calc (∑ r : Fin 13, (B_out.powerset.filter (fun U => φ U = r)).card)
        = ∑ r : Fin 13, ∑ U ∈ B_out.powerset, (if φ U = r then (1 : ℕ) else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
      _ = ∑ U ∈ B_out.powerset, ∑ r : Fin 13, (if φ U = r then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ _U ∈ B_out.powerset, (1 : ℕ) := Finset.sum_congr rfl hOne
      _ = B_out.powerset.card := by simp
      _ = 32 := by rw [Finset.card_powerset, hOutCard]; decide
  have hEx : ∃ r : Fin 13, 3 ≤ (B_out.powerset.filter (fun U => φ U = r)).card := by
    by_contra hAll; push Not at hAll
    have hS : (∑ r : Fin 13, (B_out.powerset.filter (fun U => φ U = r)).card) ≤ ∑ _r : Fin 13, 2 :=
      Finset.sum_le_sum (fun r _ => by have := hAll r; omega)
    rw [hSumPow] at hS; norm_num at hS
  obtain ⟨rStar, hrCeil⟩ := hEx
  set P_out := B_out.powerset.filter (fun U => φ U = rStar)
  let comb : Finset (ZMod 1040) × Finset (ZMod 1040) → ZMod 1040 := fun p => ∑ x ∈ p.1 ∪ p.2, x
  have hCInj : Set.InjOn comb ↑(P_out ×ˢ B_in.powerset) := by
    intro ⟨U1, V1⟩ h1 ⟨U2, V2⟩ h2 hEq
    rcases Finset.mem_product.mp h1 with ⟨hU1, hV1⟩
    rcases Finset.mem_product.mp h2 with ⟨hU2, hV2⟩
    have sU1 : U1 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp hU1).1
    have sU2 : U2 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp hU2).1
    have sV1 : V1 ⊆ B_in := Finset.mem_powerset.mp hV1
    have sV2 : V2 ⊆ B_in := Finset.mem_powerset.mp hV2
    have hUEq : U1 ∪ V1 = U2 ∪ V2 := L2_powerset_inj hVal' h0'
      (Finset.mem_powerset.mpr (Finset.union_subset (sU1.trans Finset.sdiff_subset) (sV1.trans hBinB)))
      (Finset.mem_powerset.mpr (Finset.union_subset (sU2.trans Finset.sdiff_subset) (sV2.trans hBinB)))
      hEq
    have hU : U1 = U2 := by
      ext x; constructor <;> intro hx
      · have hMem : x ∈ U2 ∪ V2 := hUEq ▸ Finset.mem_union_left V1 hx
        rcases Finset.mem_union.mp hMem with hx2 | hxV2
        · exact hx2
        · exact absurd (sV2 hxV2) (Finset.disjoint_left.mp hDisj (sU1 hx))
      · have hMem : x ∈ U1 ∪ V1 := hUEq.symm ▸ Finset.mem_union_left V2 hx
        rcases Finset.mem_union.mp hMem with hx1 | hxV1
        · exact hx1
        · exact absurd (sV1 hxV1) (Finset.disjoint_left.mp hDisj (sU2 hx))
    have hV : V1 = V2 := by
      ext x; constructor <;> intro hx
      · have hMem : x ∈ U2 ∪ V2 := hUEq ▸ Finset.mem_union_right U1 hx
        rcases Finset.mem_union.mp hMem with hxU2 | hx2
        · exact absurd (sV1 hx) (Finset.disjoint_left.mp hDisj (sU2 hxU2))
        · exact hx2
      · have hMem : x ∈ U1 ∪ V1 := hUEq.symm ▸ Finset.mem_union_right U2 hx
        rcases Finset.mem_union.mp hMem with hxU1 | hx1
        · exact absurd (sV2 hx) (Finset.disjoint_left.mp hDisj (sU1 hxU1))
        · exact hx1
    exact Prod.ext hU hV
  have hCImg : (P_out ×ˢ B_in.powerset).image comb ⊆
      (Finset.univ : Finset (ZMod 1040)).filter (fun z => z.val % 13 = rStar.val) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨U, V⟩, hUV, rfl⟩
    rcases Finset.mem_product.mp hUV with ⟨hU, hV⟩
    have sUO : U ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    have sVI : V ⊆ B_in := Finset.mem_powerset.mp hV
    have hVM0 : (∑ v ∈ V, v).val % 13 = 0 := by
      have hN0 : (∑ v ∈ V, v.val) % 13 = 0 :=
        Nat.mod_eq_zero_of_dvd (Finset.dvd_sum (fun v hv =>
          Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp (hBinSubF (sVI hv))).2))
      have hC : (((∑ v ∈ V, v.val : ℕ) : ZMod 1040)) = ∑ v ∈ V, v := by
        push_cast; exact Finset.sum_congr rfl (fun v _ => ZMod.natCast_zmod_val v)
      rw [← hC, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hDvd, hN0]
    have hUM : (∑ x ∈ U, x).val % 13 = rStar.val := Fin.ext_iff.mp (Finset.mem_filter.mp hU).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [comb]
    rw [Finset.sum_union (hDisj.mono sUO sVI), ZMod.val_add,
      Nat.mod_mod_of_dvd _ hDvd, Nat.add_mod, hUM, hVM0, add_zero,
      Nat.mod_eq_of_lt rStar.isLt]
  have hFib80 : ((Finset.univ : Finset (ZMod 1040)).filter (fun z => z.val % 13 = rStar.val)).card = 80 := by
    have hEqImg : ((Finset.univ : Finset (ZMod 1040)).filter (fun z => z.val % 13 = rStar.val)) =
        (Finset.range 80).image (fun k => ((13 * k + rStar.val : ℕ) : ZMod 1040)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      have hr : rStar.val < 13 := rStar.isLt
      constructor
      · intro hM
        refine ⟨z.val / 13, by have := ZMod.val_lt z; omega, ?_⟩
        apply ZMod.val_injective 1040
        have hEqZ : 13 * (z.val / 13) + rStar.val = z.val := by omega
        rw [hEqZ, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt z)]
      · rintro ⟨k, hk, rfl⟩
        have hLt : 13 * k + rStar.val < 1040 := by omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hLt]; omega
    rw [hEqImg, Finset.card_image_of_injOn, Finset.card_range]
    intro k1 hk1 k2 hk2 hE
    have h1 := Finset.mem_range.mp hk1; have h2 := Finset.mem_range.mp hk2
    have hr := rStar.isLt; have hV := congrArg ZMod.val hE
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hV
    omega
  have hLe80 := Finset.card_le_card hCImg
  rw [Finset.card_image_of_injOn hCInj, Finset.card_product, Finset.card_powerset,
    hBinCard, hFib80] at hLe80
  omega

/-- Exactness of `vec13Step` on `Finset (ZMod 1040)` for ALL 13 residue fibers `s : ZMod 13`. -/
lemma L4_vec13Step_finset {S : Finset (ZMod 1040)} {x : ZMod 1040} (hx : x ∉ S) {v : Vec13}
    (hv : ∀ s : ZMod 13, v.get s =
      (S.powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 13) = s)).card) :
    ∀ s : ZMod 13, (vec13Step ((x.val : ℕ) : ZMod 13) v).get s =
      ((insert x S).powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 13) = s)).card := by
  intro s
  rw [L2_vec13Step_get, hv s, hv (s - ((x.val : ℕ) : ZMod 13))]
  set P0 := S.powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 13) = s)
  set Q1 := S.powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 13) = s - ((x.val : ℕ) : ZMod 13))
  set P1 := Q1.image (insert x)
  have hInj : Set.InjOn (insert x) (Q1 : Set (Finset (ZMod 1040))) := by
    intro W1 h1 W2 h2 hEq
    have h1' : W1 ∈ Q1 := Finset.mem_coe.mp h1
    have h2' : W2 ∈ Q1 := Finset.mem_coe.mp h2
    have hx1 : x ∉ W1 := fun h => hx (Finset.mem_powerset.mp (Finset.mem_filter.mp h1').1 h)
    have hx2 : x ∉ W2 := fun h => hx (Finset.mem_powerset.mp (Finset.mem_filter.mp h2').1 h)
    ext y; by_cases hy : y = x
    · subst hy; exact ⟨fun h => absurd h hx1, fun h => absurd h hx2⟩
    · have := Finset.ext_iff.mp hEq y; simpa [Finset.mem_insert, hy] using this
  have hDisj : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]; intro W hW0 hW1
    rcases Finset.mem_image.mp hW1 with ⟨U, _, rfl⟩
    exact hx (Finset.mem_powerset.mp (Finset.mem_filter.mp hW0).1 (Finset.mem_insert_self x U))
  have hCastAdd : ∀ a b : ZMod 1040,
      ((((a + b).val : ℕ) : ZMod 13)) = ((a.val : ℕ) : ZMod 13) + ((b.val : ℕ) : ZMod 13) := by
    intro a b
    have hV : (a + b).val % 13 = (a.val + b.val) % 13 := by
      rw [ZMod.val_add, Nat.mod_mod_of_dvd _ ⟨80, by decide⟩]
    apply ZMod.val_injective 13
    rw [ZMod.val_natCast, hV, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, ← Nat.add_mod]
  have hUn : P0 ∪ P1 = (insert x S).powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 13) = s) := by
    ext W; simp only [Finset.mem_union, P0, P1, Q1, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro (⟨hWS, hSum⟩ | ⟨U, ⟨hUS, hUSum⟩, rfl⟩)
      · exact ⟨hWS.trans (Finset.subset_insert x S), hSum⟩
      · have hxU : x ∉ U := fun h => hx (hUS h)
        refine ⟨Finset.insert_subset_insert x hUS, ?_⟩
        rw [Finset.sum_insert hxU, hCastAdd, hUSum]; ring
    · rintro ⟨hW, hSum⟩
      by_cases hxW : x ∈ W
      · right; refine ⟨W.erase x, ⟨?_, ?_⟩, Finset.insert_erase hxW⟩
        · intro y hy; rcases Finset.mem_erase.mp hy with ⟨hyx, hyW⟩
          exact (Finset.mem_insert.mp (hW hyW)).resolve_left hyx
        · have hIns := Finset.insert_erase hxW
          have hS : ∑ y ∈ W, y = x + ∑ y ∈ W.erase x, y := by
            conv_lhs => rw [← hIns]
            exact Finset.sum_insert (Finset.notMem_erase x W)
          rw [hS, hCastAdd] at hSum; linear_combination hSum
      · left; refine ⟨fun y hy => (Finset.mem_insert.mp (hW hy)).resolve_left (fun h => hxW (h ▸ hy)), hSum⟩
  rw [← hUn, Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injOn hInj]

lemma L4_vec13AddMul_slice (d : ZMod 13) :
    ∀ (F S : Finset (ZMod 1040)) (v : Vec13),
      Disjoint F S → (∀ x ∈ F, ((x.val : ℕ) : ZMod 13) = d) →
      (∀ s : ZMod 13, v.get s =
        (S.powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 13) = s)).card) →
      ∀ s : ZMod 13, (vec13AddMul d F.card v).get s =
        ((F ∪ S).powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 13) = s)).card := by
  intro F; induction F using Finset.cons_induction with
  | empty => intro S v _ _ hv s; simpa [vec13AddMul] using hv s
  | cons x F' hxNot ih =>
    intro S v hDisj hMod hv s
    rw [Finset.card_cons, vec13AddMul]
    have hIH := ih S v (Finset.disjoint_of_subset_left (Finset.subset_cons hxNot) hDisj)
      (fun y hy => hMod y (Finset.mem_cons_of_mem hy)) hv
    have hxNotFS : x ∉ F' ∪ S := by
      simp only [Finset.mem_union, not_or]
      exact ⟨hxNot, Finset.disjoint_left.mp hDisj (Finset.mem_cons_self x F')⟩
    have hDx : ((x.val : ℕ) : ZMod 13) = d := hMod x (Finset.mem_cons_self x F')
    have hStep := L4_vec13Step_finset hxNotFS hIH s
    rw [hDx] at hStep
    rw [hStep]
    have hIns : insert x (F' ∪ S) = Finset.cons x F' hxNot ∪ S := by ext y; simp
    rw [hIns]

/-- Exact ALL-13-FIBER DP bridge on `ZMod 1040`: for ANY occupied shift `r0 : ZMod 13` and ANY
    residue fiber `s : ZMod 13`, `(dp13Shift hA r0).get s ≤ 80`! -/
lemma L4_valid1040_all_fibers_le_80 {A : Finset (ZMod 1040)} (hValid : ValidFonSet 1040 11 A)
    (hA : Hist13) (hMatch : ∀ r : ZMod 13, hA.get r = (A.filter (fun x => ((x.val : ℕ) : ZMod 13) = r)).card)
    (r0 : ZMod 13) (hOcc : 1 ≤ hA.get r0) (s : ZMod 13) :
    (dp13Shift hA r0).get s ≤ 80 := by
  have hCardPos : 0 < (A.filter (fun x => ((x.val : ℕ) : ZMod 13) = r0)).card := by
    rw [← hMatch r0]; omega
  obtain ⟨a0, ha0F⟩ := Finset.card_pos.mp hCardPos
  rcases Finset.mem_filter.mp ha0F with ⟨ha0A, ha0Mod⟩
  obtain ⟨h0', hVal'⟩ := L2_translate_zero hValid ha0A
  set B := (A.map (translateZeroEmb a0)).erase 0
  let sl : ZMod 13 → Finset (ZMod 1040) := fun d => B.filter (fun y => ((y.val : ℕ) : ZMod 13) = d)
  have hSlCard : ∀ d : ZMod 13, (if d = 0 then hA.get r0 - 1 else hA.get (r0 + d)) = (sl d).card := by
    intro d
    have hAddC : ∀ x : ZMod 1040,
        ((x.val : ℕ) : ZMod 13) = r0 + (((translateZeroEmb a0 x).val : ℕ) : ZMod 13) := by
      intro x
      have hAdd : a0 + translateZeroEmb a0 x = x := add_sub_cancel a0 x
      have hV : x.val % 13 = (a0.val + (translateZeroEmb a0 x).val) % 13 := by
        conv_lhs => rw [← hAdd]
        rw [ZMod.val_add, Nat.mod_mod_of_dvd _ ⟨80, by decide⟩]
      have h13 : ((x.val : ℕ) : ZMod 13) = ((a0.val : ℕ) : ZMod 13) + (((translateZeroEmb a0 x).val : ℕ) : ZMod 13) := by
        apply ZMod.val_injective 13
        rw [ZMod.val_natCast, hV, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, ← Nat.add_mod]
      rw [h13, ha0Mod]
    by_cases hd0 : d = 0
    · subst hd0; simp only [↓reduceIte, hMatch r0]
      have hEq : ((A.filter (fun x => ((x.val : ℕ) : ZMod 13) = r0)).erase a0).map (translateZeroEmb a0) = sl 0 := by
        ext y; simp only [sl, B, Finset.mem_map, Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨hxNe, hxA, hxM⟩, rfl⟩
          refine ⟨⟨fun h0 => hxNe (sub_eq_zero.mp h0), ⟨x, hxA, rfl⟩⟩, ?_⟩
          have hC := hAddC x; rw [hxM] at hC; linear_combination -hC
        · rintro ⟨⟨hy0, ⟨x, hxA, rfl⟩⟩, hyM⟩
          refine ⟨x, ⟨fun hEq => hy0 (sub_eq_zero.mpr hEq), hxA, ?_⟩, rfl⟩
          rw [hAddC x, hyM, add_zero]
      rw [← hEq, Finset.card_map, Finset.card_erase_of_mem ha0F]
    · simp only [hd0, ↓reduceIte, hMatch (r0 + d)]
      have hEq : (A.filter (fun x => ((x.val : ℕ) : ZMod 13) = r0 + d)).map (translateZeroEmb a0) = sl d := by
        ext y; simp only [sl, B, Finset.mem_map, Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨hxA, hxM⟩, rfl⟩
          have hC := hAddC x; rw [hxM] at hC
          have hyD : (((translateZeroEmb a0 x).val : ℕ) : ZMod 13) = d := by linear_combination -hC
          refine ⟨⟨fun h0 => hd0 (by rw [← hyD, h0]; rfl), ⟨x, hxA, rfl⟩⟩, hyD⟩
        · rintro ⟨⟨_, ⟨x, hxA, rfl⟩⟩, hyM⟩
          exact ⟨x, ⟨hxA, by rw [hAddC x, hyM]⟩, rfl⟩
      rw [← hEq, Finset.card_map]
  have hBase : ∀ s' : ZMod 13, vec13Init.get s' =
      ((∅ : Finset (ZMod 1040)).powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 13) = s')).card := by
    intro s'; fin_cases s' <;> decide
  have hStepSl : ∀ (d : ZMod 13) (S : Finset (ZMod 1040)) (v : Vec13),
      (∀ y ∈ S, ((y.val : ℕ) : ZMod 13) ≠ d) →
      (∀ s' : ZMod 13, v.get s' =
        (S.powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 13) = s')).card) →
      ∀ s' : ZMod 13, (vec13AddMul d (sl d).card v).get s' =
        ((sl d ∪ S).powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 13) = s')).card := by
    intro d S v hDisjP hv
    refine L4_vec13AddMul_slice d (sl d) S v ?_ (fun y hy => (Finset.mem_filter.mp hy).2) hv
    rw [Finset.disjoint_left]; intro y hyD hyS
    exact hDisjP y hyS (Finset.mem_filter.mp hyD).2
  have hD0 := hStepSl 0 ∅ vec13Init (by simp) hBase
  have hD1 := hStepSl 1 _ _ (by intro y hy; simp only [sl, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, or_false] at hy; rw [hy.2]; decide) hD0
  have hD2 := hStepSl 2 _ _ (by intro y hy; simp only [sl, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, or_false] at hy; rcases hy with h | h <;> (rw [h.2]; decide)) hD1
  have hD3 := hStepSl 3 _ _ (by intro y hy; simp only [sl, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, or_false] at hy; rcases hy with h | h | h <;> (rw [h.2]; decide)) hD2
  have hD4 := hStepSl 4 _ _ (by intro y hy; simp only [sl, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, or_false] at hy; rcases hy with h | h | h | h <;> (rw [h.2]; decide)) hD3
  have hD5 := hStepSl 5 _ _ (by intro y hy; simp only [sl, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, or_false] at hy; rcases hy with h | h | h | h | h <;> (rw [h.2]; decide)) hD4
  have hD6 := hStepSl 6 _ _ (by intro y hy; simp only [sl, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, or_false] at hy; rcases hy with h | h | h | h | h | h <;> (rw [h.2]; decide)) hD5
  have hD7 := hStepSl 7 _ _ (by intro y hy; simp only [sl, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, or_false] at hy; rcases hy with h | h | h | h | h | h | h <;> (rw [h.2]; decide)) hD6
  have hD8 := hStepSl 8 _ _ (by intro y hy; simp only [sl, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, or_false] at hy; rcases hy with h | h | h | h | h | h | h | h <;> (rw [h.2]; decide)) hD7
  have hD9 := hStepSl 9 _ _ (by intro y hy; simp only [sl, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, or_false] at hy; rcases hy with h | h | h | h | h | h | h | h | h <;> (rw [h.2]; decide)) hD8
  have hD10 := hStepSl 10 _ _ (by intro y hy; simp only [sl, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, or_false] at hy; rcases hy with h | h | h | h | h | h | h | h | h | h <;> (rw [h.2]; decide)) hD9
  have hD11 := hStepSl 11 _ _ (by intro y hy; simp only [sl, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, or_false] at hy; rcases hy with h | h | h | h | h | h | h | h | h | h | h <;> (rw [h.2]; decide)) hD10
  have hD12 := hStepSl 12 _ _ (by intro y hy; simp only [sl, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, or_false] at hy; rcases hy with h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h.2]; decide)) hD11
  have hUnionB : sl 12 ∪ (sl 11 ∪ (sl 10 ∪ (sl 9 ∪ (sl 8 ∪ (sl 7 ∪ (sl 6 ∪ (sl 5 ∪ (sl 4 ∪ (sl 3 ∪ (sl 2 ∪ (sl 1 ∪ (sl 0 ∪ ∅)))))))))))) = B := by
    ext y; simp only [sl, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, or_false]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro hy
      have hLt13 : y.val % 13 < 13 := Nat.mod_lt _ (by decide)
      have hCastMod : ((y.val : ℕ) : ZMod 13) = ((y.val % 13 : ℕ) : ZMod 13) := by
        apply ZMod.val_injective 13; simp
      rw [hCastMod]
      interval_cases (y.val % 13) <;> simp [hy]
  have hDpEq : (dp13Shift hA r0).get s =
      (B.powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 13) = s)).card := by
    unfold dp13Shift; dsimp only
    rw [hSlCard 0, hSlCard 1, hSlCard 2, hSlCard 3, hSlCard 4, hSlCard 5, hSlCard 6,
        hSlCard 7, hSlCard 8, hSlCard 9, hSlCard 10, hSlCard 11, hSlCard 12,
        hD12 s, hUnionB]
  rw [hDpEq]
  set ZB := B.powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 13) = s)
  have hInjSum : Set.InjOn (fun W : Finset (ZMod 1040) => ∑ y ∈ W, y) ↑ZB :=
    fun W1 h1 W2 h2 hE => L2_powerset_inj hVal' h0'
      (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hE
  have hImgSub : ZB.image (fun W : Finset (ZMod 1040) => ∑ y ∈ W, y) ⊆
      (Finset.univ : Finset (ZMod 1040)).filter (fun z => z.val % 13 = s.val) := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨W, hW, rfl⟩
    have hCast : ((((∑ y ∈ W, y).val : ℕ) : ZMod 13)) = s := (Finset.mem_filter.mp hW).2
    have hVal : ((((∑ y ∈ W, y).val : ℕ) : ZMod 13)).val = s.val := congrArg ZMod.val hCast
    rw [ZMod.val_natCast] at hVal
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVal⟩
  have hFib80 : ((Finset.univ : Finset (ZMod 1040)).filter (fun z => z.val % 13 = s.val)).card = 80 := by
    have hEqImg : ((Finset.univ : Finset (ZMod 1040)).filter (fun z => z.val % 13 = s.val)) =
        (Finset.range 80).image (fun k => ((13 * k + s.val : ℕ) : ZMod 1040)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      have hsLt : s.val < 13 := ZMod.val_lt s
      constructor
      · intro hMod
        refine ⟨z.val / 13, by have := ZMod.val_lt z; omega, ?_⟩
        apply ZMod.val_injective 1040
        have hDiv : 13 * (z.val / 13) + s.val = z.val := by omega
        rw [hDiv, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt z)]
      · rintro ⟨k, hk, rfl⟩
        have hLt : 13 * k + s.val < 1040 := by omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hLt]; omega
    rw [hEqImg, Finset.card_image_of_injOn, Finset.card_range]
    intro k1 hk1 k2 hk2 hEq
    have hk1' := Finset.mem_range.mp hk1; have hk2' := Finset.mem_range.mp hk2
    have hsLt : s.val < 13 := ZMod.val_lt s; have hVal := congrArg ZMod.val hEq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hVal
    omega
  have hLe80 := Finset.card_le_card hImgSub
  rw [Finset.card_image_of_injOn hInjSum, hFib80] at hLe80
  exact hLe80

/-- Reusable helper: shifting `A ⊆ ZMod 1040` by `a0` shifts mod-13 buckets by `-a0 mod 13`. -/
lemma L4_bucket_translate {A : Finset (ZMod 1040)} {a0 : ZMod 1040} {r0 : ZMod 13}
    (ha0Mod : ((a0.val : ℕ) : ZMod 13) = r0) (d : ZMod 13) :
    ((A.map (translateZeroEmb a0)).filter (fun z => ((z.val : ℕ) : ZMod 13) = d)).card =
      (A.filter (fun x => ((x.val : ℕ) : ZMod 13) = r0 + d)).card := by
  have hAddC : ∀ x : ZMod 1040,
      ((x.val : ℕ) : ZMod 13) = r0 + (((translateZeroEmb a0 x).val : ℕ) : ZMod 13) := by
    intro x
    have hAdd : a0 + translateZeroEmb a0 x = x := add_sub_cancel a0 x
    have hV : x.val % 13 = (a0.val + (translateZeroEmb a0 x).val) % 13 := by
      conv_lhs => rw [← hAdd]; rw [ZMod.val_add, Nat.mod_mod_of_dvd _ ⟨80, by decide⟩]
    have h13 : ((x.val : ℕ) : ZMod 13) = ((a0.val : ℕ) : ZMod 13) + (((translateZeroEmb a0 x).val : ℕ) : ZMod 13) := by
      apply ZMod.val_injective 13
      rw [ZMod.val_natCast, hV, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, ← Nat.add_mod]
    rw [h13, ha0Mod]
  have hEq : (A.filter (fun x => ((x.val : ℕ) : ZMod 13) = r0 + d)).map (translateZeroEmb a0) =
      (A.map (translateZeroEmb a0)).filter (fun z => ((z.val : ℕ) : ZMod 13) = d) := by
    ext z; simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hxA, hxM⟩, rfl⟩
      have hC := hAddC x; rw [hxM] at hC
      exact ⟨⟨x, hxA, rfl⟩, by linear_combination -hC⟩
    · rintro ⟨⟨x, hxA, rfl⟩, hzM⟩
      exact ⟨x, ⟨hxA, by rw [hAddC x, hzM]⟩, rfl⟩
  rw [← hEq, Finset.card_map]

/-- Reusable helper: scaling `A ⊆ ZMod 1040` by `crtUnit1040 c` (`c ≠ 0`) scales mod-13 buckets by `c`. -/
lemma L4_bucket_scale {A : Finset (ZMod 1040)} {c : ZMod 13} (hc : c ≠ 0) :
    ∀ d : ZMod 13,
      ((A.map (mulUnitEmb (crtUnit1040 c) (crtUnitInv1040 c) (L2_crtUnit_spec c hc).2.1)).filter
        (fun z => ((z.val : ℕ) : ZMod 13) = c * d)).card =
        (A.filter (fun x => ((x.val : ℕ) : ZMod 13) = d)).card := by
  intro d
  have hSpec := L2_crtUnit_spec c hc
  set u := crtUnit1040 c
  set e := mulUnitEmb u (crtUnitInv1040 c) hSpec.2.1
  have hMulC : ∀ x : ZMod 1040, (((u * x).val : ℕ) : ZMod 13) = c * ((x.val : ℕ) : ZMod 13) := by
    intro x
    have hV : (u * x).val % 13 = (u.val * x.val) % 13 := by
      rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ ⟨80, by decide⟩]
    have h13 : (((u * x).val : ℕ) : ZMod 13) = ((u.val : ℕ) : ZMod 13) * ((x.val : ℕ) : ZMod 13) := by
      apply ZMod.val_injective 13
      rw [ZMod.val_natCast, hV, ZMod.val_mul, ZMod.val_natCast, ZMod.val_natCast, ← Nat.mul_mod]
    rw [h13, hSpec.2.2]
  have hCInj : Function.Injective (fun y : ZMod 13 => c * y) := by
    intro y1 y2 hEq
    have hExInv : ∃ ci : ZMod 13, ci * c = 1 := by
      fin_cases c
      · exact absurd rfl hc
      all_goals first | exact ⟨1, by decide⟩ | exact ⟨7, by decide⟩ | exact ⟨9, by decide⟩ |
        exact ⟨10, by decide⟩ | exact ⟨8, by decide⟩ | exact ⟨11, by decide⟩ |
        exact ⟨2, by decide⟩ | exact ⟨5, by decide⟩ | exact ⟨3, by decide⟩ |
        exact ⟨4, by decide⟩ | exact ⟨6, by decide⟩ | exact ⟨12, by decide⟩
    obtain ⟨ci, hci⟩ := hExInv
    have := congrArg (ci * ·) hEq
    simpa only [← mul_assoc, hci, one_mul] using this
  have hEq : (A.filter (fun x => ((x.val : ℕ) : ZMod 13) = d)).map e =
      (A.map e).filter (fun z => ((z.val : ℕ) : ZMod 13) = c * d) := by
    ext z; simp only [Finset.mem_map, Finset.mem_filter, e, mulUnitEmb_apply]
    constructor
    · rintro ⟨x, ⟨hxA, hxM⟩, rfl⟩
      exact ⟨⟨x, hxA, rfl⟩, by rw [hMulC x, hxM]⟩
    · rintro ⟨⟨x, hxA, rfl⟩, hzM⟩
      rw [hMulC x] at hzM
      exact ⟨x, ⟨hxA, hCInj hzM⟩, rfl⟩
  rw [← hEq, Finset.card_map]

lemma L4_sum_buckets_13 {A : Finset (ZMod 1040)} :
    (∑ r : ZMod 13, (A.filter (fun x => ((x.val : ℕ) : ZMod 13) = r)).card) = A.card := by
  have hOne : ∀ x ∈ A, (∑ r : ZMod 13, if ((x.val : ℕ) : ZMod 13) = r then (1 : ℕ) else 0) = 1 := by
    intro x _; rw [← Finset.card_filter]
    have hS : Finset.univ.filter (fun r : ZMod 13 => ((x.val : ℕ) : ZMod 13) = r) = {((x.val : ℕ) : ZMod 13)} := by
      ext r; simp [eq_comm]
    rw [hS, Finset.card_singleton]
  calc (∑ r : ZMod 13, (A.filter (fun x => ((x.val : ℕ) : ZMod 13) = r)).card)
      = ∑ r : ZMod 13, ∑ x ∈ A, (if ((x.val : ℕ) : ZMod 13) = r then (1 : ℕ) else 0) :=
          Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
    _ = ∑ x ∈ A, ∑ r : ZMod 13, (if ((x.val : ℕ) : ZMod 13) = r then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ _x ∈ A, (1 : ℕ) := Finset.sum_congr rfl hOne
    _ = A.card := by simp

end Vec13AlgebraAndFonollosa

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet` and this exact theorem signature! -/
theorem n1040_mod13_multishift_impossible :
    ¬ ∃ A : Finset (ZMod 1040), ValidFonSet 1040 11 A := by
  rintro ⟨A0, hValid0⟩
  let cnt : Finset (ZMod 1040) → ZMod 13 → ℕ :=
    fun X r => (X.filter (fun x => ((x.val : ℕ) : ZMod 13) = r)).card
  have hCap5 : ∀ (X : Finset (ZMod 1040)), ValidFonSet 1040 11 X → ∀ r : ZMod 13, cnt X r ≤ 5 := by
    intro X hVX r
    have hEqF : X.filter (fun x => ((x.val : ℕ) : ZMod 13) = r) =
        X.filter (fun x => x.val % 13 = r.val) := by
      ext x; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
      constructor
      · intro h; have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast] at hv
      · intro h; apply ZMod.val_injective 13; rw [ZMod.val_natCast, h]
    dsimp only [cnt]; rw [hEqF]
    exact L3_mod13_cap_le_5 hVX r.val
  have hExistsInv13 : ∀ c : ZMod 13, c ≠ 0 → ∃ ci : ZMod 13, ci * c = 1 ∧ ci ≠ 0 := by
    intro c hc; fin_cases c
    · exact absurd rfl hc
    all_goals first | exact ⟨1, by decide⟩ | exact ⟨7, by decide⟩ | exact ⟨9, by decide⟩ |
      exact ⟨10, by decide⟩ | exact ⟨8, by decide⟩ | exact ⟨11, by decide⟩ |
      exact ⟨2, by decide⟩ | exact ⟨5, by decide⟩ | exact ⟨3, by decide⟩ |
      exact ⟨4, by decide⟩ | exact ⟨6, by decide⟩ | exact ⟨12, by decide⟩
  by_cases hAllLe1 : ∀ r : ZMod 13, cnt A0 r ≤ 1
  · -- CASE A (`∀ r, cnt A0 r ≤ 1`): exactly 2 empty mod-13 buckets `u ≠ v`, midpoint-scale to `{1, 12}`!
    set E := (Finset.univ : Finset (ZMod 13)).filter (fun r => cnt A0 r = 0)
    have hSum11 : ∑ r : ZMod 13, cnt A0 r = 11 := by rw [L4_sum_buckets_13, hValid0.1]
    have hECard : E.card = 2 := by
      have hPart : (∑ r : ZMod 13, cnt A0 r) = ((Finset.univ : Finset (ZMod 13)) \ E).card := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => cnt A0 r = 0)]
        have hZ : ∑ r ∈ Finset.univ.filter (fun r : ZMod 13 => cnt A0 r = 0), cnt A0 r = 0 :=
          Finset.sum_eq_zero (fun r hr => (Finset.mem_filter.mp hr).2)
        have hO : ∑ r ∈ Finset.univ.filter (fun r : ZMod 13 => ¬ cnt A0 r = 0), cnt A0 r =
            (Finset.univ.filter (fun r : ZMod 13 => ¬ cnt A0 r = 0)).card := by
          rw [Finset.card_eq_sum_ones]
          refine Finset.sum_congr rfl (fun r hr => ?_)
          have h1 := hAllLe1 r; have h0 := (Finset.mem_filter.mp hr).2; omega
        rw [hZ, zero_add, hO]
        congr 1; ext r; simp [E]
      have hSdiff : (Finset.univ \ E).card + E.card = 13 := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset (Finset.subset_univ E)]
        decide
      omega
    obtain ⟨u, huE, v, hvE, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
    have hEpair : E = {u, v} := by
      apply Finset.eq_of_subset_of_card_le
      · intro r hr; by_contra hNot
        have hSub : ({u, v, r} : Finset (ZMod 13)) ⊆ E := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have h3 : ({u, v, r} : Finset (ZMod 13)).card = 3 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNot
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · exact fun h => hNot.2 (Finset.mem_singleton.mp h).symm
          · simp [huv, Ne.symm hNot.1]
        have hLe := Finset.card_le_card hSub; omega
      · rw [hECard, Finset.card_pair huv]
    set m : ZMod 13 := 7 * (u + v)
    have h2m : (2 : ZMod 13) * m = u + v := by
      have h14 : (2 : ZMod 13) * 7 = 1 := by decide
      dsimp only [m]; rw [← mul_assoc, h14, one_mul]
    have hmNeU : m ≠ u := by
      intro h; apply huv; rw [h] at h2m; linear_combination h2m
    have hmNeV : m ≠ v := by
      intro h; apply huv; rw [h] at h2m; linear_combination -h2m
    have hmOcc : 1 ≤ cnt A0 m := by
      have hmNotE : m ∉ E := by rw [hEpair]; simp [hmNeU, hmNeV]
      have hmNe0 : cnt A0 m ≠ 0 := fun h0 => hmNotE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      omega
    obtain ⟨aMid, haMidF⟩ := Finset.card_pos.mp (by omega : 0 < cnt A0 m)
    rcases Finset.mem_filter.mp haMidF with ⟨haMidA, haMidMod⟩
    obtain ⟨_, hVal1⟩ := L2_translate_zero hValid0 haMidA
    set A1 := A0.map (translateZeroEmb aMid)
    have hDiffNe0 : u - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmNeU)
    obtain ⟨ci, hciL, hciNe0⟩ := hExistsInv13 (u - m) hDiffNe0
    have hSpec := L2_crtUnit_spec ci hciNe0
    let scEmb := mulUnitEmb (crtUnit1040 ci) (crtUnitInv1040 ci) hSpec.2.1
    have hVal2 : ValidFonSet 1040 11 (A1.map scEmb) :=
      L2_validFonSet_mulUnit hVal1 hSpec.2.1 hSpec.1
    set A2 := A1.map scEmb
    have hCnt2 : ∀ r : ZMod 13, cnt A2 r = midpointHist13.get r := by
      intro r
      have hMul : r = ci * ((u - m) * r) := by
        calc r = 1 * r := (one_mul r).symm
          _ = (ci * (u - m)) * r := by rw [hciL]
          _ = ci * ((u - m) * r) := by ring
      have hStep1 : cnt A2 r = cnt A1 ((u - m) * r) := by
        conv_lhs => rw [hMul]
        exact L4_bucket_scale hciNe0 ((u - m) * r)
      have hStep2 : cnt A1 ((u - m) * r) = cnt A0 (m + (u - m) * r) :=
        L4_bucket_translate haMidMod ((u - m) * r)
      rw [hStep1, hStep2]
      have hUM : m + (u - m) * 1 = u := by ring
      have hVM : m + (u - m) * 12 = v := by
        have h12 : (12 : ZMod 13) = -1 := by decide
        rw [h12]; linear_combination h2m
      by_cases hr1 : r = 1
      · subst hr1; rw [hUM]; exact (Finset.mem_filter.mp huE).2
      · by_cases hr12 : r = 12
        · subst hr12; rw [hVM]; exact (Finset.mem_filter.mp hvE).2
        · have hNotE : m + (u - m) * r ∉ E := by
            rw [hEpair]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun hEq => hr1 ?_, fun hEq => hr12 ?_⟩
            · have hSub : (u - m) * (r - 1) = 0 := by linear_combination hEq
              have := congrArg (ci * ·) hSub
              rw [← mul_assoc, hciL, one_mul, mul_zero] at this
              exact sub_eq_zero.mp this
            · have hSub : (u - m) * (r - 12) = 0 := by linear_combination hEq - hVM
              have := congrArg (ci * ·) hSub
              rw [← mul_assoc, hciL, one_mul, mul_zero] at this
              exact sub_eq_zero.mp this
          have hNe0 : cnt A0 (m + (u - m) * r) ≠ 0 :=
            fun h0 => hNotE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
          have hLe1 := hAllLe1 (m + (u - m) * r)
          have hEq1 : cnt A0 (m + (u - m) * r) = 1 := by omega
          rw [hEq1]
          fin_cases r <;> first | exact absurd rfl hr1 | exact absurd rfl hr12 | rfl
    obtain ⟨s, hsGt⟩ := (L2_vec13_anyGt_iff _ 80).mp L1_midpoint13_killed
    have hLe := L4_valid1040_all_fibers_le_80 hVal2 midpointHist13
      (fun r => (hCnt2 r).symm) 0 (by decide) s
    omega
  · -- CASE B (`∃ r, 2 ≤ cnt A0 r`): normalize `c0 = max`, `c1 = max_{r ≠ 0}`, reflect `1 - x` if `c0 = c1`!
    push Not at hAllLe1
    obtain ⟨rGe2, hrGe2⟩ := hAllLe1
    obtain ⟨rMax, _, hrMaxGe⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod 13)) (cnt A0)
      ⟨0, Finset.mem_univ 0⟩
    have hcMaxGe2 : 2 ≤ cnt A0 rMax := le_trans hrGe2 (hrMaxGe rGe2 (Finset.mem_univ _))
    obtain ⟨aMax, haMaxF⟩ := Finset.card_pos.mp (by omega : 0 < cnt A0 rMax)
    rcases Finset.mem_filter.mp haMaxF with ⟨haMaxA, haMaxMod⟩
    obtain ⟨_, hVal1⟩ := L2_translate_zero hValid0 haMaxA
    set A1 := A0.map (translateZeroEmb aMax)
    have hCnt1 : ∀ d : ZMod 13, cnt A1 d = cnt A0 (rMax + d) :=
      fun d => L4_bucket_translate haMaxMod d
    have h1Max : ∀ d : ZMod 13, cnt A1 d ≤ cnt A1 0 := by
      intro d; rw [hCnt1 d, hCnt1 0, add_zero]; exact hrMaxGe _ (Finset.mem_univ _)
    have h1ZeroGe2 : 2 ≤ cnt A1 0 := by rw [hCnt1 0, add_zero]; exact hcMaxGe2
    have h1ZeroLe5 : cnt A1 0 ≤ 5 := hCap5 A1 hVal1 0
    -- Choose `rSec ≠ 0` maximizing `cnt A1` on `univ.erase 0`:
    obtain ⟨rSec, hrSecMem, hrSecGe⟩ := Finset.exists_max_image
      ((Finset.univ : Finset (ZMod 13)).erase 0) (cnt A1) ⟨1, by decide⟩
    have hrSecNe0 : rSec ≠ 0 := (Finset.mem_erase.mp hrSecMem).1
    have hSecPos : 1 ≤ cnt A1 rSec := by
      by_contra h0
      have hAll0 : ∀ d : ZMod 13, d ≠ 0 → cnt A1 d = 0 := by
        intro d hd; have hLe := hrSecGe d (Finset.mem_erase.mpr ⟨hd, Finset.mem_univ _⟩); omega
      have hSum : ∑ d : ZMod 13, cnt A1 d = cnt A1 0 := by
        rw [Finset.sum_eq_single 0]
        · intro d _ hd; exact hAll0 d hd
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [L4_sum_buckets_13, hVal1.1] at hSum; omega
    -- Scale by `rSec⁻¹` so `0 ↦ 0` and `rSec ↦ 1`!
    obtain ⟨ci, hciL, hciNe0⟩ := hExistsInv13 rSec hrSecNe0
    have hSpec := L2_crtUnit_spec ci hciNe0
    let scEmb := mulUnitEmb (crtUnit1040 ci) (crtUnitInv1040 ci) hSpec.2.1
    have hVal2 : ValidFonSet 1040 11 (A1.map scEmb) :=
      L2_validFonSet_mulUnit hVal1 hSpec.2.1 hSpec.1
    set A2 := A1.map scEmb
    have hCnt2 : ∀ d : ZMod 13, cnt A2 d = cnt A1 (rSec * d) := by
      intro d
      have hMul : d = ci * (rSec * d) := by
        calc d = 1 * d := (one_mul d).symm
          _ = (ci * rSec) * d := by rw [hciL]
          _ = ci * (rSec * d) := by ring
      conv_lhs => rw [hMul]
      exact L4_bucket_scale hciNe0 (rSec * d)
    have h2_c0 : 2 ≤ cnt A2 0 ∧ cnt A2 0 ≤ 5 := by
      rw [hCnt2 0, mul_zero]; exact ⟨h1ZeroGe2, h1ZeroLe5⟩
    have h2_c1 : 1 ≤ cnt A2 1 ∧ cnt A2 1 ≤ cnt A2 0 := by
      rw [hCnt2 1, mul_one, hCnt2 0, mul_zero]; exact ⟨hSecPos, h1Max rSec⟩
    have h2_other : ∀ d : ZMod 13, d ≠ 0 → cnt A2 d ≤ cnt A2 1 := by
      intro d hd; rw [hCnt2 d, hCnt2 1, mul_one]
      have hNe0 : rSec * d ≠ 0 := by
        intro h0; have := congrArg (ci * ·) h0
        rw [← mul_assoc, hciL, one_mul, mul_zero] at this; exact hd this
      exact hrSecGe (rSec * d) (Finset.mem_erase.mpr ⟨hNe0, Finset.mem_univ _⟩)
    -- If `cnt A2 0 = cnt A2 1` and `cnt A2 2 > cnt A2 12`, reflect `x ↦ 1 - x` (`translate by a1 ∈ bucket 1` then negate)!
    have hExA3 : ∃ A3 : Finset (ZMod 1040), ValidFonSet 1040 11 A3 ∧
        (2 ≤ cnt A3 0 ∧ cnt A3 0 ≤ 5) ∧ (1 ≤ cnt A3 1 ∧ cnt A3 1 ≤ cnt A3 0) ∧
        (∀ d : ZMod 13, d ≠ 0 → cnt A3 d ≤ cnt A3 1) ∧
        (cnt A3 0 = cnt A3 1 → cnt A3 2 ≤ cnt A3 12) := by
      by_cases hSym : cnt A2 0 = cnt A2 1 → cnt A2 2 ≤ cnt A2 12
      · exact ⟨A2, hVal2, h2_c0, h2_c1, h2_other, hSym⟩
      · push Not at hSym
        rcases hSym with ⟨hEq01, hGt212⟩
        obtain ⟨a1, ha1F⟩ := Finset.card_pos.mp (by omega : 0 < cnt A2 1)
        rcases Finset.mem_filter.mp ha1F with ⟨ha1A2, ha1Mod⟩
        obtain ⟨_, hValT⟩ := L2_translate_zero hVal2 ha1A2
        set AT := A2.map (translateZeroEmb a1)
        have hValN : ValidFonSet 1040 11 (AT.map (negEmb 1040)) := L2_validFonSet_neg hValT
        set A3 := AT.map (negEmb 1040)
        have hCnt3 : ∀ d : ZMod 13, cnt A3 d = cnt A2 (1 - d) := by
          intro d
          have hNegC : ∀ x : ZMod 1040, (((-x).val : ℕ) : ZMod 13) = -((x.val : ℕ) : ZMod 13) := by
            intro x
            have hAdd0 : ((-x + x : ZMod 1040)).val = 0 := by rw [neg_add_cancel]; rfl
            have hDvd13 : 13 ∣ 1040 := ⟨80, by decide⟩
            have hV : ((-x).val + x.val) % 13 = 0 := by
              rw [← Nat.mod_mod_of_dvd ((-x).val + x.val) hDvd13, ← ZMod.val_add, hAdd0]
            have hSum0 : (((-x).val : ℕ) : ZMod 13) + ((x.val : ℕ) : ZMod 13) = 0 := by
              apply ZMod.val_injective 13
              rw [ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, ← Nat.add_mod, hV]; rfl
            linear_combination hSum0
          have hEqN : (AT.filter (fun x => ((x.val : ℕ) : ZMod 13) = -d)).map (negEmb 1040) =
              A3.filter (fun z => ((z.val : ℕ) : ZMod 13) = d) := by
            ext z; simp only [A3, Finset.mem_map, Finset.mem_filter, negEmb, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨x, ⟨hxA, hxM⟩, rfl⟩; exact ⟨⟨x, hxA, rfl⟩, by rw [hNegC x, hxM, neg_neg]⟩
            · rintro ⟨⟨x, hxA, rfl⟩, hzM⟩; rw [hNegC x] at hzM
              exact ⟨x, ⟨hxA, by linear_combination -hzM⟩, rfl⟩
          have hStepN : cnt A3 d = cnt AT (-d) := by dsimp only [cnt]; rw [← hEqN, Finset.card_map]
          rw [hStepN]; dsimp only [cnt, AT]; rw [L4_bucket_translate ha1Mod (-d), sub_eq_add_neg]
        refine ⟨A3, hValN, ?_, ?_, ?_, ?_⟩
        · rw [hCnt3 0, sub_zero, ← hEq01]; exact h2_c0
        · rw [hCnt3 1, sub_self, hCnt3 0, sub_zero]; omega
        · intro d hd; rw [hCnt3 d, hCnt3 1, sub_self]
          by_cases hd1 : d = 1
          · subst hd1; rw [sub_self]
          · have hNe0 : (1 : ZMod 13) - d ≠ 0 := sub_ne_zero.mpr (Ne.symm hd1)
            have := h2_other (1 - d) hNe0; omega
        · intro _; rw [hCnt3 2, hCnt3 12]
          have hA : (1 : ZMod 13) - 2 = 12 := by decide
          have hB : (1 : ZMod 13) - 12 = 2 := by decide
          rw [hA, hB]; omega
    obtain ⟨A3, hVal3, hc0, hc1, hOther, hSym⟩ := hExA3
    let hA3 : Hist13 := ⟨cnt A3 0, cnt A3 1, cnt A3 2, cnt A3 3, cnt A3 4, cnt A3 5, cnt A3 6,
                         cnt A3 7, cnt A3 8, cnt A3 9, cnt A3 10, cnt A3 11, cnt A3 12⟩
    have hSum11 : cnt A3 0 + cnt A3 1 + cnt A3 2 + cnt A3 3 + cnt A3 4 + cnt A3 5 + cnt A3 6 +
                  cnt A3 7 + cnt A3 8 + cnt A3 9 + cnt A3 10 + cnt A3 11 + cnt A3 12 = 11 := by
      have hS := L4_sum_buckets_13 (A := A3)
      rw [hVal3.1] at hS
      have hFin : (∑ r : ZMod 13, cnt A3 r) =
          cnt A3 0 + cnt A3 1 + cnt A3 2 + cnt A3 3 + cnt A3 4 + cnt A3 5 + cnt A3 6 +
          cnt A3 7 + cnt A3 8 + cnt A3 9 + cnt A3 10 + cnt A3 11 + cnt A3 12 := by
        have hU : (Finset.univ : Finset (ZMod 13)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
        rw [hU]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_singleton]
        ring
      change (∑ r : ZMod 13, cnt A3 r) = 11 at hS
      omega
    have hCapAll : hA3.h2 ≤ hA3.h1 ∧ hA3.h3 ≤ hA3.h1 ∧ hA3.h4 ≤ hA3.h1 ∧ hA3.h5 ≤ hA3.h1 ∧
        hA3.h6 ≤ hA3.h1 ∧ hA3.h7 ≤ hA3.h1 ∧ hA3.h8 ≤ hA3.h1 ∧ hA3.h9 ≤ hA3.h1 ∧
        hA3.h10 ≤ hA3.h1 ∧ hA3.h11 ≤ hA3.h1 ∧ hA3.h12 ≤ hA3.h1 :=
      ⟨hOther 2 (by decide), hOther 3 (by decide), hOther 4 (by decide), hOther 5 (by decide),
       hOther 6 (by decide), hOther 7 (by decide), hOther 8 (by decide), hOther 9 (by decide),
       hOther 10 (by decide), hOther 11 (by decide), hOther 12 (by decide)⟩
    have hKilled : kills80Hist13 hA3 = true :=
      L1_dfs13Start_sound hc0 hc1 hCapAll hSum11 hSym
    have hMatch : ∀ r : ZMod 13, hA3.get r = cnt A3 r := by intro r; fin_cases r <;> rfl
    have hContra : ∀ r0 : ZMod 13, 1 ≤ hA3.get r0 → (dp13Shift hA3 r0).anyGt 80 = true → False := by
      intro r0 hOcc hGt
      obtain ⟨s, hsGt⟩ := (L2_vec13_anyGt_iff _ 80).mp hGt
      have hLe := L4_valid1040_all_fibers_le_80 hVal3 hA3 hMatch r0 hOcc s
      omega
    unfold kills80Hist13 kills80Rest at hKilled
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hKilled
    rcases hKilled with ⟨hO, hG⟩ | (((((((((((⟨hO,hG⟩|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)
    · exact hContra 0 hO hG
    · exact hContra 1 hO hG
    · exact hContra 2 hO hG
    · exact hContra 3 hO hG
    · exact hContra 4 hO hG
    · exact hContra 5 hO hG
    · exact hContra 6 hO hG
    · exact hContra 7 hO hG
    · exact hContra 8 hO hG
    · exact hContra 9 hO hG
    · exact hContra 10 hO hG
    · exact hContra 11 hO hG
    · exact hContra 12 hO hG

/-- Mandatory Exact-Sharpness Mutant (`M45`, sharp by `+1`!):
    Raising the mod-13 fiber threshold from `80` (`N = 1,040`) to `81` (`N = 1,053`) FAILS:
    `hW = ⟨2, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1⟩` (`sum = 11`, normalized `c0=2, c1=1, all ≤ 1`)
    survives ALL 13 occupied shifts across ALL 13 residue fibers (`max ≤ 81`)! -/
theorem mutant_M45_q81_permits_mod13_histogram :
    ∃ hW : Hist13,
      hW.h0 + hW.h1 + hW.h2 + hW.h3 + hW.h4 + hW.h5 + hW.h6 +
        hW.h7 + hW.h8 + hW.h9 + hW.h10 + hW.h11 + hW.h12 = 11 ∧
      ¬ (∃ r0 : ZMod 13, 1 ≤ hW.get r0 ∧ (dp13Shift hW r0).anyGt 81 = true) := by
  refine ⟨⟨2, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1⟩, by decide, ?_⟩
  rintro ⟨r0, hOcc, hGt⟩
  fin_cases r0 <;> (revert hOcc hGt; decide)

#print axioms n1040_mod13_multishift_impossible
#print axioms mutant_M45_q81_permits_mod13_histogram
