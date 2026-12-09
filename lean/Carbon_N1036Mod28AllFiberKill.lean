import Mathlib

/-!
# Carbon_N1036Mod28AllFiberKill — Tier-1 Dual-Kernel Proof #49 (Lean 4.36.0 + nanoda_bin)
Zero-GPU (`0.0s`) Analytic Impossibility of `N = 1,036 = 28 × 37` for `n = 11` (`0` `native_decide`!):
1. `c_{28}(A, r) ≤ 1` (`19 * 2 = 38 > 37`): `π28 : x ↦ (x.val : ZMod 28)` is injective on `A`,
   mapping `A` onto an 11-element subset `S0 ⊆ ZMod 28` satisfying the All-28-Fiber Bound:
     `∀ s0 ∈ S0, ∀ r : ZMod 28, # {W ⊆ (S0.erase s0) - s0 | ∑ W = r} ≤ 37`.
2. `c_7(S0, y) ≤ 3` (`19 * 8 = 152 > 4 * 37 = 148`) derived purely inside `ZMod 28` from the
   All-28-Fiber Bound!
3. Full 2-Axis CRT Symmetry `AGL(1, 28) ≅ AGL(1, 4) × AGL(1, 7)` (`336` symmetries):
   - Collapses all `266` mod-7 column profiles `(k0..k6)` (`k_y ≤ 3, ∑ k_y = 11`) to `56`
     explicit `AGL(1, 7)` canonical orbits (`k0 ∈ {2, 3}`),
   - Gauge-fixes `(Col 0, Col 1)` under `AGL(1, 4)` (`m0 = 7` for `k0 = 3`; `m0 ∈ {3, 5}` for
     `k0 = 2`, stabilizing BOTH `z0 = 0 ∈ S` AND `z1 = (if m0 == 5 then 14 else 21) ∈ S`!),
   - Tracks BOTH `v0` (`s0 = 0`) and `v1` (`s0 = z1`) incrementally down the 7-column trie with
     early `anyGt 37` pruning (`1,088` total fallback leaves across all `56` 1-orbit chunks!).
4. Mandatory `+1` Sharpness Mutant (`mutant_M49_q38_permits_n1036_witness`, `0` axioms!).
-/

/-- Exact Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Translation embedding `x ↦ x - a0` normalizing any chosen `a0 ∈ A` to `0`. -/
def translateZeroEmb {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

/-- SWAR 28-lane (`11` bits/lane = `308`-bit `Nat`) subset-sum fiber counter over `ZMod 28`.
    Each lane holds exact counts `0 .. 1024 < 2048` (`0` inter-lane carry across `≤ 10` doublings),
    enabling native GMP cyclic shift-add (`step28`) and 28-way parallel `anyGt28` inside Lean's kernel! -/
def MASK308 : ℕ := (1 <<< (11 * 28)) - 1
def ONES11  : ℕ := MASK308 / 2047
def HIGH10  : ℕ := 1024 * ONES11
def BIAS37  : ℕ := 986 * ONES11

def lane11 (r v : ℕ) : ℕ := (v >>> (11 * r)) &&& 2047

def rot28 (d v : ℕ) : ℕ :=
  let r := d % 28
  if r == 0 then v
  else ((v <<< (11 * r)) &&& MASK308) ||| (v >>> (11 * (28 - r)))

def step28 (d v : ℕ) : ℕ := v + rot28 d v

def anyGt37 (v : ℕ) : Bool :=
  ((v + BIAS37) &&& HIGH10) != 0

def anyGt28 (q v : ℕ) : Bool :=
  ((v + (1023 - q) * ONES11) &&& HIGH10) != 0

section FastCRT28Search

def dpMaskShiftAux28 (mask s0 : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | k + 1, v =>
    let v' := dpMaskShiftAux28 mask s0 k v
    if k ≠ s0 ∧ mask.testBit k = true then
      step28 ((k + 28 - s0) % 28) v'
    else
      v'

def dpMaskShift28 (mask s0 : ℕ) : ℕ :=
  dpMaskShiftAux28 mask s0 28 1

def checkShiftsAux28 (q mask : ℕ) : ℕ → Bool
  | 0 => false
  | s0 + 1 =>
    (mask.testBit s0 && (if q == 37 then anyGt37 (dpMaskShift28 mask s0) else anyGt28 q (dpMaskShift28 mask s0))) ||
    checkShiftsAux28 q mask s0

def maskKilledAt28 (q mask : ℕ) : Bool :=
  checkShiftsAux28 q mask 28

def masksOfPop4 : ℕ → List ℕ
  | 0 => [0]
  | 1 => [1, 2, 4, 8]
  | 2 => [3, 5, 6, 9, 10, 12]
  | 3 => [7, 11, 13, 14]
  | _ => []

def actMask4 (a4 b4 m : ℕ) : ℕ :=
  (if m.testBit 0 then 1 <<< ((a4 * 0 + b4) % 4) else 0) |||
  (if m.testBit 1 then 1 <<< ((a4 * 1 + b4) % 4) else 0) |||
  (if m.testBit 2 then 1 <<< ((a4 * 2 + b4) % 4) else 0) |||
  (if m.testBit 3 then 1 <<< ((a4 * 3 + b4) % 4) else 0)

def isCanonCol01 (k0 m0 m1 : ℕ) : Bool :=
  if k0 == 3 then
    (m0 == 7) && decide (m1 ≤ actMask4 3 2 m1)
  else if k0 == 2 then
    ((m0 == 3) && decide (m1 ≤ actMask4 3 1 m1)) ||
    ((m0 == 5) && decide (m1 ≤ actMask4 1 2 m1 ∧ m1 ≤ actMask4 3 0 m1 ∧ m1 ≤ actMask4 3 2 m1))
  else
    false

def pushCell28 (z1 y r mask v0 v1 : ℕ) : ℕ × ℕ × ℕ :=
  let z := (8 * y + 21 * r) % 28
  (mask ||| (1 <<< z),
   if z == 0  then v0 else step28 z v0,
   if z == z1 then v1 else step28 ((z + 28 - z1) % 28) v1)

def pushColMask28 (z1 y colMask mask v0 v1 : ℕ) : ℕ × ℕ × ℕ :=
  let s0 := if colMask.testBit 0 then pushCell28 z1 y 0 mask v0 v1 else (mask, v0, v1)
  let s1 := if colMask.testBit 1 then pushCell28 z1 y 1 s0.1 s0.2.1 s0.2.2 else s0
  let s2 := if colMask.testBit 2 then pushCell28 z1 y 2 s1.1 s1.2.1 s1.2.2 else s1
  if colMask.testBit 3 then pushCell28 z1 y 3 s2.1 s2.2.1 s2.2.2 else s2

def walkColsFrom28 (z1 : ℕ) : ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | _, [], mask, v0, v1 => anyGt37 v0 || anyGt37 v1 || maskKilledAt28 37 mask
  | y, ky :: ks, mask, v0, v1 =>
    if anyGt37 v0 || anyGt37 v1 then true
    else
      (masksOfPop4 ky).all (fun my =>
        let nxt := pushColMask28 z1 y my mask v0 v1
        walkColsFrom28 z1 (y + 1) ks nxt.1 nxt.2.1 nxt.2.2)

def checkOrbit01 (m0 m1 : ℕ) (rest : List ℕ) : Bool :=
  let z1 := if m0 == 5 then 14 else 21
  let s0 := pushColMask28 z1 0 m0 0 1 1
  let s1 := pushColMask28 z1 1 m1 s0.1 s0.2.1 s0.2.2
  walkColsFrom28 z1 2 rest s1.1 s1.2.1 s1.2.2

def checkOrbitH7 : List ℕ → Bool
  | k0 :: k1 :: rest =>
    (masksOfPop4 k0).all (fun m0 =>
      (masksOfPop4 k1).all (fun m1 =>
        if !(isCanonCol01 k0 m0 m1) then true
        else checkOrbit01 m0 m1 rest))
  | _ => true

def genComps7 : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | len + 1, rem =>
    (List.range (Nat.min rem 3 + 1)).flatMap (fun c =>
      (genComps7 len (rem - c)).map (fun tail => c :: tail))

def atH7 : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => atH7 xs k

def agl7Pairs : List (ℕ × ℕ) :=
  [1, 2, 3, 4, 5, 6].flatMap (fun a => (List.range 7).map (fun b => (a, b)))

def permH7 (a b : ℕ) (h : List ℕ) : List ℕ :=
  (List.range 7).map (fun y => atH7 h ((a * y + b) % 7))

/-- Explicit 56 canonical `AGL(1, 7)` 7-column profiles (zero runtime filter overhead!). -/
def canonH7 : List (List ℕ) :=
  [ [2, 2, 2, 1, 2, 1, 1],
    [2, 2, 2, 2, 1, 1, 1],
    [2, 2, 2, 2, 2, 1, 0],
    [3, 2, 1, 1, 1, 1, 2],
    [3, 2, 1, 2, 1, 1, 1],
    [3, 2, 2, 0, 0, 2, 2],
    [3, 2, 2, 0, 1, 1, 2],
    [3, 2, 2, 0, 1, 2, 1],
    [3, 2, 2, 1, 0, 1, 2],
    [3, 2, 2, 1, 0, 2, 1],
    [3, 2, 2, 1, 1, 0, 2],
    [3, 2, 2, 1, 1, 1, 1],
    [3, 2, 2, 1, 1, 2, 0],
    [3, 2, 2, 1, 2, 1, 0],
    [3, 2, 2, 2, 0, 1, 1],
    [3, 2, 2, 2, 0, 2, 0],
    [3, 2, 2, 2, 1, 0, 1],
    [3, 2, 2, 2, 1, 1, 0],
    [3, 2, 2, 2, 2, 0, 0],
    [3, 3, 0, 2, 1, 2, 0],
    [3, 3, 0, 2, 2, 1, 0],
    [3, 3, 1, 0, 2, 2, 0],
    [3, 3, 1, 1, 1, 1, 1],
    [3, 3, 1, 1, 1, 2, 0],
    [3, 3, 1, 1, 2, 0, 1],
    [3, 3, 1, 1, 2, 1, 0],
    [3, 3, 1, 2, 0, 1, 1],
    [3, 3, 1, 2, 0, 2, 0],
    [3, 3, 1, 2, 1, 0, 1],
    [3, 3, 1, 2, 1, 1, 0],
    [3, 3, 1, 2, 2, 0, 0],
    [3, 3, 1, 3, 0, 0, 1],
    [3, 3, 1, 3, 1, 0, 0],
    [3, 3, 2, 0, 0, 2, 1],
    [3, 3, 2, 0, 0, 3, 0],
    [3, 3, 2, 0, 1, 0, 2],
    [3, 3, 2, 0, 1, 1, 1],
    [3, 3, 2, 0, 1, 2, 0],
    [3, 3, 2, 0, 2, 0, 1],
    [3, 3, 2, 0, 2, 1, 0],
    [3, 3, 2, 1, 0, 0, 2],
    [3, 3, 2, 1, 0, 1, 1],
    [3, 3, 2, 1, 0, 2, 0],
    [3, 3, 2, 1, 1, 0, 1],
    [3, 3, 2, 1, 1, 1, 0],
    [3, 3, 2, 1, 2, 0, 0],
    [3, 3, 2, 2, 0, 0, 1],
    [3, 3, 2, 2, 0, 1, 0],
    [3, 3, 2, 2, 1, 0, 0],
    [3, 3, 2, 3, 0, 0, 0],
    [3, 3, 3, 0, 1, 1, 0],
    [3, 3, 3, 0, 2, 0, 0],
    [3, 3, 3, 1, 0, 0, 1],
    [3, 3, 3, 1, 0, 1, 0],
    [3, 3, 3, 1, 1, 0, 0],
    [3, 3, 3, 2, 0, 0, 0] ]

lemma L0_glue_k2 (f : ℕ → ℕ → Bool)
    (h33 : f 3 3 = true) (h35 : f 3 5 = true) (h36 : f 3 6 = true) (h312 : f 3 12 = true)
    (h53 : f 5 3 = true) (h55 : f 5 5 = true) (h510 : f 5 10 = true) :
    (masksOfPop4 2).all (fun m0 => (masksOfPop4 2).all (fun m1 =>
      if !(isCanonCol01 2 m0 m1) then true else f m0 m1)) = true := by
  rw [List.all_eq_true]; intro m0 hm0
  rw [List.all_eq_true]; intro m1 hm1
  simp only [masksOfPop4, List.mem_cons, List.not_mem_nil, or_false] at hm0 hm1
  rcases hm0 with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hm1 with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first
    | (rw [show isCanonCol01 2 _ _ = false by decide]; rfl)
    | (rw [show isCanonCol01 2 _ _ = true by decide]; simpa using ‹_›)

lemma L0_o00_3_3  : checkOrbit01 3 3  [2, 1, 2, 1, 1] = true := by decide
lemma L0_o00_3_5  : checkOrbit01 3 5  [2, 1, 2, 1, 1] = true := by decide
lemma L0_o00_3_6  : checkOrbit01 3 6  [2, 1, 2, 1, 1] = true := by decide
lemma L0_o00_3_12 : checkOrbit01 3 12 [2, 1, 2, 1, 1] = true := by decide
lemma L0_o00_5_3  : checkOrbit01 5 3  [2, 1, 2, 1, 1] = true := by decide
lemma L0_o00_5_5  : checkOrbit01 5 5  [2, 1, 2, 1, 1] = true := by decide
lemma L0_o00_5_10 : checkOrbit01 5 10 [2, 1, 2, 1, 1] = true := by decide

lemma L0_o00 : checkOrbitH7 [2, 2, 2, 1, 2, 1, 1] = true :=
  L0_glue_k2 (fun m0 m1 => checkOrbit01 m0 m1 [2, 1, 2, 1, 1])
    L0_o00_3_3 L0_o00_3_5 L0_o00_3_6 L0_o00_3_12 L0_o00_5_3 L0_o00_5_5 L0_o00_5_10

lemma L0_o01_3_3  : checkOrbit01 3 3  [2, 2, 1, 1, 1] = true := by decide
lemma L0_o01_3_5  : checkOrbit01 3 5  [2, 2, 1, 1, 1] = true := by decide
lemma L0_o01_3_6  : checkOrbit01 3 6  [2, 2, 1, 1, 1] = true := by decide
lemma L0_o01_3_12 : checkOrbit01 3 12 [2, 2, 1, 1, 1] = true := by decide
lemma L0_o01_5_3  : checkOrbit01 5 3  [2, 2, 1, 1, 1] = true := by decide
lemma L0_o01_5_5  : checkOrbit01 5 5  [2, 2, 1, 1, 1] = true := by decide
lemma L0_o01_5_10 : checkOrbit01 5 10 [2, 2, 1, 1, 1] = true := by decide

lemma L0_o01 : checkOrbitH7 [2, 2, 2, 2, 1, 1, 1] = true :=
  L0_glue_k2 (fun m0 m1 => checkOrbit01 m0 m1 [2, 2, 1, 1, 1])
    L0_o01_3_3 L0_o01_3_5 L0_o01_3_6 L0_o01_3_12 L0_o01_5_3 L0_o01_5_5 L0_o01_5_10
lemma L0_o02 : checkOrbitH7 [2, 2, 2, 2, 2, 1, 0] = true := by decide
lemma L0_o03 : checkOrbitH7 [3, 2, 1, 1, 1, 1, 2] = true := by decide
lemma L0_o04 : checkOrbitH7 [3, 2, 1, 2, 1, 1, 1] = true := by decide
lemma L0_o05 : checkOrbitH7 [3, 2, 2, 0, 0, 2, 2] = true := by decide
lemma L0_o06 : checkOrbitH7 [3, 2, 2, 0, 1, 1, 2] = true := by decide
lemma L0_o07 : checkOrbitH7 [3, 2, 2, 0, 1, 2, 1] = true := by decide
lemma L0_o08 : checkOrbitH7 [3, 2, 2, 1, 0, 1, 2] = true := by decide
lemma L0_o09 : checkOrbitH7 [3, 2, 2, 1, 0, 2, 1] = true := by decide
lemma L0_o10 : checkOrbitH7 [3, 2, 2, 1, 1, 0, 2] = true := by decide
lemma L0_o11 : checkOrbitH7 [3, 2, 2, 1, 1, 1, 1] = true := by decide
lemma L0_o12 : checkOrbitH7 [3, 2, 2, 1, 1, 2, 0] = true := by decide
lemma L0_o13 : checkOrbitH7 [3, 2, 2, 1, 2, 1, 0] = true := by decide
lemma L0_o14 : checkOrbitH7 [3, 2, 2, 2, 0, 1, 1] = true := by decide
lemma L0_o15 : checkOrbitH7 [3, 2, 2, 2, 0, 2, 0] = true := by decide
lemma L0_o16 : checkOrbitH7 [3, 2, 2, 2, 1, 0, 1] = true := by decide
lemma L0_o17 : checkOrbitH7 [3, 2, 2, 2, 1, 1, 0] = true := by decide
lemma L0_o18 : checkOrbitH7 [3, 2, 2, 2, 2, 0, 0] = true := by decide
lemma L0_o19 : checkOrbitH7 [3, 3, 0, 2, 1, 2, 0] = true := by decide
lemma L0_o20 : checkOrbitH7 [3, 3, 0, 2, 2, 1, 0] = true := by decide
lemma L0_o21 : checkOrbitH7 [3, 3, 1, 0, 2, 2, 0] = true := by decide
lemma L0_o22 : checkOrbitH7 [3, 3, 1, 1, 1, 1, 1] = true := by decide
lemma L0_o23 : checkOrbitH7 [3, 3, 1, 1, 1, 2, 0] = true := by decide
lemma L0_o24 : checkOrbitH7 [3, 3, 1, 1, 2, 0, 1] = true := by decide
lemma L0_o25 : checkOrbitH7 [3, 3, 1, 1, 2, 1, 0] = true := by decide
lemma L0_o26 : checkOrbitH7 [3, 3, 1, 2, 0, 1, 1] = true := by decide
lemma L0_o27 : checkOrbitH7 [3, 3, 1, 2, 0, 2, 0] = true := by decide
lemma L0_o28 : checkOrbitH7 [3, 3, 1, 2, 1, 0, 1] = true := by decide
lemma L0_o29 : checkOrbitH7 [3, 3, 1, 2, 1, 1, 0] = true := by decide
lemma L0_o30 : checkOrbitH7 [3, 3, 1, 2, 2, 0, 0] = true := by decide
lemma L0_o31 : checkOrbitH7 [3, 3, 1, 3, 0, 0, 1] = true := by decide
lemma L0_o32 : checkOrbitH7 [3, 3, 1, 3, 1, 0, 0] = true := by decide
lemma L0_o33 : checkOrbitH7 [3, 3, 2, 0, 0, 2, 1] = true := by decide
lemma L0_o34 : checkOrbitH7 [3, 3, 2, 0, 0, 3, 0] = true := by decide
lemma L0_o35 : checkOrbitH7 [3, 3, 2, 0, 1, 0, 2] = true := by decide
lemma L0_o36 : checkOrbitH7 [3, 3, 2, 0, 1, 1, 1] = true := by decide
lemma L0_o37 : checkOrbitH7 [3, 3, 2, 0, 1, 2, 0] = true := by decide
lemma L0_o38 : checkOrbitH7 [3, 3, 2, 0, 2, 0, 1] = true := by decide
lemma L0_o39 : checkOrbitH7 [3, 3, 2, 0, 2, 1, 0] = true := by decide
lemma L0_o40 : checkOrbitH7 [3, 3, 2, 1, 0, 0, 2] = true := by decide
lemma L0_o41 : checkOrbitH7 [3, 3, 2, 1, 0, 1, 1] = true := by decide
lemma L0_o42 : checkOrbitH7 [3, 3, 2, 1, 0, 2, 0] = true := by decide
lemma L0_o43 : checkOrbitH7 [3, 3, 2, 1, 1, 0, 1] = true := by decide
lemma L0_o44 : checkOrbitH7 [3, 3, 2, 1, 1, 1, 0] = true := by decide
lemma L0_o45 : checkOrbitH7 [3, 3, 2, 1, 2, 0, 0] = true := by decide
lemma L0_o46 : checkOrbitH7 [3, 3, 2, 2, 0, 0, 1] = true := by decide
lemma L0_o47 : checkOrbitH7 [3, 3, 2, 2, 0, 1, 0] = true := by decide
lemma L0_o48 : checkOrbitH7 [3, 3, 2, 2, 1, 0, 0] = true := by decide
lemma L0_o49 : checkOrbitH7 [3, 3, 2, 3, 0, 0, 0] = true := by decide
lemma L0_o50 : checkOrbitH7 [3, 3, 3, 0, 1, 1, 0] = true := by decide
lemma L0_o51 : checkOrbitH7 [3, 3, 3, 0, 2, 0, 0] = true := by decide
lemma L0_o52 : checkOrbitH7 [3, 3, 3, 1, 0, 0, 1] = true := by decide
lemma L0_o53 : checkOrbitH7 [3, 3, 3, 1, 0, 1, 0] = true := by decide
lemma L0_o54 : checkOrbitH7 [3, 3, 3, 1, 1, 0, 0] = true := by decide
lemma L0_o55 : checkOrbitH7 [3, 3, 3, 2, 0, 0, 0] = true := by decide

lemma L0_all_canonH7_killed : ∀ h ∈ canonH7, checkOrbitH7 h = true := by
  intro h hh
  simp only [canonH7, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L0_o00
  · exact L0_o01
  · exact L0_o02
  · exact L0_o03
  · exact L0_o04
  · exact L0_o05
  · exact L0_o06
  · exact L0_o07
  · exact L0_o08
  · exact L0_o09
  · exact L0_o10
  · exact L0_o11
  · exact L0_o12
  · exact L0_o13
  · exact L0_o14
  · exact L0_o15
  · exact L0_o16
  · exact L0_o17
  · exact L0_o18
  · exact L0_o19
  · exact L0_o20
  · exact L0_o21
  · exact L0_o22
  · exact L0_o23
  · exact L0_o24
  · exact L0_o25
  · exact L0_o26
  · exact L0_o27
  · exact L0_o28
  · exact L0_o29
  · exact L0_o30
  · exact L0_o31
  · exact L0_o32
  · exact L0_o33
  · exact L0_o34
  · exact L0_o35
  · exact L0_o36
  · exact L0_o37
  · exact L0_o38
  · exact L0_o39
  · exact L0_o40
  · exact L0_o41
  · exact L0_o42
  · exact L0_o43
  · exact L0_o44
  · exact L0_o45
  · exact L0_o46
  · exact L0_o47
  · exact L0_o48
  · exact L0_o49
  · exact L0_o50
  · exact L0_o51
  · exact L0_o52
  · exact L0_o53
  · exact L0_o54
  · exact L0_o55

def h7RedOK (h : List ℕ) : Bool :=
  let mx := h.foldl Nat.max 0
  agl7Pairs.any (fun ab => decide (atH7 h ab.2 = mx) && canonH7.contains (permH7 ab.1 ab.2 h))

lemma L0_red_0_0 : ((genComps7 5 11).map (fun t => 0 :: 0 :: t)).all h7RedOK = true := by decide
lemma L0_red_0_1 : ((genComps7 5 10).map (fun t => 0 :: 1 :: t)).all h7RedOK = true := by decide
lemma L0_red_0_2 : ((genComps7 5 9).map  (fun t => 0 :: 2 :: t)).all h7RedOK = true := by decide
lemma L0_red_0_3 : ((genComps7 5 8).map  (fun t => 0 :: 3 :: t)).all h7RedOK = true := by decide
lemma L0_red_1_0 : ((genComps7 5 10).map (fun t => 1 :: 0 :: t)).all h7RedOK = true := by decide
lemma L0_red_1_1 : ((genComps7 5 9).map  (fun t => 1 :: 1 :: t)).all h7RedOK = true := by decide
lemma L0_red_1_2 : ((genComps7 5 8).map  (fun t => 1 :: 2 :: t)).all h7RedOK = true := by decide
lemma L0_red_1_3 : ((genComps7 5 7).map  (fun t => 1 :: 3 :: t)).all h7RedOK = true := by decide
lemma L0_red_2_0 : ((genComps7 5 9).map  (fun t => 2 :: 0 :: t)).all h7RedOK = true := by decide
lemma L0_red_2_1 : ((genComps7 5 8).map  (fun t => 2 :: 1 :: t)).all h7RedOK = true := by decide
lemma L0_red_2_2 : ((genComps7 5 7).map  (fun t => 2 :: 2 :: t)).all h7RedOK = true := by decide
lemma L0_red_2_3 : ((genComps7 5 6).map  (fun t => 2 :: 3 :: t)).all h7RedOK = true := by decide
lemma L0_red_3_0 : ((genComps7 5 8).map  (fun t => 3 :: 0 :: t)).all h7RedOK = true := by decide
lemma L0_red_3_1 : ((genComps7 5 7).map  (fun t => 3 :: 1 :: t)).all h7RedOK = true := by decide
lemma L0_red_3_2 : ((genComps7 5 6).map  (fun t => 3 :: 2 :: t)).all h7RedOK = true := by decide
lemma L0_red_3_3 : ((genComps7 5 5).map  (fun t => 3 :: 3 :: t)).all h7RedOK = true := by decide

lemma L0_allH7_reduces :
    ∀ h ∈ genComps7 7 11, agl7Pairs.any (fun ab => canonH7.contains (permH7 ab.1 ab.2 h)) = true := by
  intro h hh
  have hFast : h7RedOK h = true := by
    unfold genComps7 at hh
    rw [List.mem_flatMap] at hh
    rcases hh with ⟨c0, hc0R, hIn0⟩
    rcases List.mem_map.mp hIn0 with ⟨t1, ht1, rfl⟩
    have hc0Lt : c0 < 4 := by
      have := List.mem_range.mp hc0R
      have : Nat.min 11 3 = 3 := by decide
      omega
    unfold genComps7 at ht1
    rw [List.mem_flatMap] at ht1
    rcases ht1 with ⟨c1, hc1R, hIn1⟩
    rcases List.mem_map.mp hIn1 with ⟨t2, ht2, rfl⟩
    have hc1Lt : c1 < 4 := by
      have := List.mem_range.mp hc1R
      have : Nat.min (11 - c0) 3 ≤ 3 := Nat.min_le_right _ _
      omega
    have hPair : ∀ (a b rem : ℕ) (t : List ℕ),
        ((genComps7 5 rem).map (fun s => a :: b :: s)).all h7RedOK = true →
        t ∈ genComps7 5 rem → h7RedOK (a :: b :: t) = true :=
      fun _ _ _ t hAll ht => List.all_eq_true.mp hAll _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
    interval_cases c0 <;> interval_cases c1
    · exact hPair 0 0 11 t2 L0_red_0_0 ht2
    · exact hPair 0 1 10 t2 L0_red_0_1 ht2
    · exact hPair 0 2 9  t2 L0_red_0_2 ht2
    · exact hPair 0 3 8  t2 L0_red_0_3 ht2
    · exact hPair 1 0 10 t2 L0_red_1_0 ht2
    · exact hPair 1 1 9  t2 L0_red_1_1 ht2
    · exact hPair 1 2 8  t2 L0_red_1_2 ht2
    · exact hPair 1 3 7  t2 L0_red_1_3 ht2
    · exact hPair 2 0 9  t2 L0_red_2_0 ht2
    · exact hPair 2 1 8  t2 L0_red_2_1 ht2
    · exact hPair 2 2 7  t2 L0_red_2_2 ht2
    · exact hPair 2 3 6  t2 L0_red_2_3 ht2
    · exact hPair 3 0 8  t2 L0_red_3_0 ht2
    · exact hPair 3 1 7  t2 L0_red_3_1 ht2
    · exact hPair 3 2 6  t2 L0_red_3_2 ht2
    · exact hPair 3 3 5  t2 L0_red_3_3 ht2
  unfold h7RedOK at hFast
  rw [List.any_eq_true] at hFast ⊢
  rcases hFast with ⟨ab, hab, hAnd⟩
  exact ⟨ab, hab, (Bool.and_eq_true _ _).mp hAnd |>.2⟩

lemma L0_canonH7_head_ge2 :
    canonH7.all (fun h => h.length == 7 && (atH7 h 0 == 2 || atH7 h 0 == 3)) = true := by
  decide

lemma L0_agl4_gauge_exists :
    ([2, 3] : List ℕ).all (fun k0 =>
      (masksOfPop4 k0).all (fun m0 =>
        (List.range 16).all (fun m1 =>
          ([1, 3] : List ℕ).any (fun a4 =>
            (List.range 4).any (fun b4 =>
              isCanonCol01 k0 (actMask4 a4 b4 m0) (actMask4 a4 b4 m1)))))) = true := by
  decide

end FastCRT28Search

section AlgebraicSoundness1036

lemma L1_testBit_one_shiftLeft (a b : ℕ) :
    (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

lemma L1_lane11_eq_div_mod (r v : ℕ) :
    lane11 r v = (v / 2 ^ (11 * r)) % 2048 := by
  unfold lane11
  rw [Nat.shiftRight_eq_div_pow, show (2047 : ℕ) = 2 ^ 11 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

lemma L1_lane11_testBit (r v b : ℕ) :
    (lane11 r v).testBit b = (decide (b < 11) && v.testBit (11 * r + b)) := by
  unfold lane11
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show (2047 : ℕ) = 2 ^ 11 - 1 by decide,
    Nat.testBit_two_pow_sub_one, Bool.and_comm]

lemma L1_mask308_testBit (i : ℕ) :
    MASK308.testBit i = decide (i < 11 * 28) := by
  unfold MASK308
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

lemma L1_lt_two_pow_of_testBit {x n : ℕ} (h : ∀ i, n ≤ i → x.testBit i = false) :
    x < 2 ^ n := by
  have hDiv0 : x / 2 ^ n = 0 := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.zero_testBit]
    exact h (n + b) (by omega)
  have hDM := Nat.div_add_mod x (2 ^ n)
  have hMod := Nat.mod_lt x (Nat.pos_of_ne_zero (pow_ne_zero n (by decide : (2 : ℕ) ≠ 0)))
  rw [hDiv0, mul_zero, zero_add] at hDM
  exact hDM ▸ hMod

lemma L1_lane11_add_no_carry :
    ∀ (n a b : ℕ),
      a < 2 ^ (11 * n) → b < 2 ^ (11 * n) →
      (∀ j < n, lane11 j a + lane11 j b < 2048) →
      a + b < 2 ^ (11 * n) ∧ ∀ j < n, lane11 j (a + b) = lane11 j a + lane11 j b
  | 0, a, b, ha, hb, _ => by
    simp only [mul_zero, pow_zero] at ha hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    exact ⟨by decide, fun j hj => by omega⟩
  | n + 1, a, b, ha, hb, hNoCarry => by
    have hPowSplit : 2 ^ (11 * (n + 1)) = 2048 * 2 ^ (11 * n) := by
      rw [show 11 * (n + 1) = 11 + 11 * n by omega, pow_add]; rfl
    have h0 : a % 2048 + b % 2048 < 2048 := by
      have h := hNoCarry 0 (by omega)
      simpa [L1_lane11_eq_div_mod] using h
    have haHi : a / 2048 < 2 ^ (11 * n) := by rw [hPowSplit] at ha; omega
    have hbHi : b / 2048 < 2 ^ (11 * n) := by rw [hPowSplit] at hb; omega
    have hLaneDiv : ∀ (j x : ℕ), lane11 j (x / 2048) = lane11 (j + 1) x := by
      intro j x
      rw [L1_lane11_eq_div_mod, L1_lane11_eq_div_mod, Nat.div_div_eq_div_mul,
        show (2048 : ℕ) * 2 ^ (11 * j) = 2 ^ (11 * (j + 1)) by
          rw [show 11 * (j + 1) = 11 + 11 * j by omega, pow_add]; rfl]
    have hNoCarryHi : ∀ j < n, lane11 j (a / 2048) + lane11 j (b / 2048) < 2048 := by
      intro j hj; rw [hLaneDiv, hLaneDiv]; exact hNoCarry (j + 1) (by omega)
    obtain ⟨hHiLt, hHiLanes⟩ := L1_lane11_add_no_carry n (a / 2048) (b / 2048) haHi hbHi hNoCarryHi
    have hAddDiv : (a + b) / 2048 = a / 2048 + b / 2048 := by omega
    have hAddMod : (a + b) % 2048 = a % 2048 + b % 2048 := by omega
    refine ⟨by rw [hPowSplit]; omega, ?_⟩
    intro j hj
    cases j with
    | zero => simpa [L1_lane11_eq_div_mod] using hAddMod
    | succ k => rw [← hLaneDiv k (a + b), hAddDiv, hHiLanes k (by omega), hLaneDiv, hLaneDiv]

lemma L1_rot28_spec (d v : ℕ) (hv : v < 2 ^ (11 * 28)) :
    rot28 d v < 2 ^ (11 * 28) ∧
    ∀ r < 28, lane11 r (rot28 d v) = lane11 ((r + 28 - d % 28) % 28) v := by
  set s := d % 28
  have hsLt : s < 28 := Nat.mod_lt d (by decide)
  unfold rot28
  change (if s == 0 then v else ((v <<< (11 * s)) &&& MASK308) ||| (v >>> (11 * (28 - s)))) < 2 ^ (11 * 28) ∧
    ∀ r < 28, lane11 r (if s == 0 then v else ((v <<< (11 * s)) &&& MASK308) ||| (v >>> (11 * (28 - s)))) =
      lane11 ((r + 28 - s) % 28) v
  by_cases hs0 : s = 0
  · simp only [hs0, beq_self_eq_true, ↓reduceIte, Nat.sub_zero]
    refine ⟨hv, fun r hr => ?_⟩
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · have hBeq : (s == 0) = false := beq_false_of_ne hs0
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    have hvHi0 : ∀ i, 11 * 28 ≤ i → v.testBit i = false := fun i hi =>
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hi))
    refine ⟨L1_lt_two_pow_of_testBit (fun i hi => by
      rw [Nat.testBit_or, Nat.testBit_and, L1_mask308_testBit, Nat.testBit_shiftRight]
      have hL : decide (i < 11 * 28) = false := decide_eq_false (by omega)
      have hR : v.testBit (11 * (28 - s) + i) = false := hvHi0 _ (by omega)
      simp [hL, hR]), ?_⟩
    intro r hr
    apply Nat.eq_of_testBit_eq
    intro b
    rw [L1_lane11_testBit, L1_lane11_testBit]
    by_cases hb : b < 11
    · simp only [hb, decide_true, Bool.true_and]
      rw [Nat.testBit_or, Nat.testBit_and, L1_mask308_testBit, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight]
      have hIn308 : 11 * r + b < 11 * 28 := by omega
      simp only [hIn308, decide_true, Bool.and_true]
      by_cases hrs : s ≤ r
      · have hGe : 11 * r + b ≥ 11 * s := by omega
        have hHi : v.testBit (11 * (28 - s) + (11 * r + b)) = false := hvHi0 _ (by omega)
        have hIdx : (r + 28 - s) % 28 = r - s := by omega
        have hSub : 11 * r + b - 11 * s = 11 * (r - s) + b := by omega
        simp only [hGe, decide_true, Bool.true_and, hHi, Bool.or_false, hIdx, hSub]
      · have hNotGe : ¬ (11 * r + b ≥ 11 * s) := by omega
        have hIdx : (r + 28 - s) % 28 = r + 28 - s := by omega
        have hAdd : 11 * (28 - s) + (11 * r + b) = 11 * (r + 28 - s) + b := by omega
        simp only [hNotGe, decide_false, Bool.false_and, Bool.false_or, hIdx, hAdd]
    · simp [hb]

lemma L1_step28_spec (d v : ℕ) (hv : v < 2 ^ (11 * 28)) (hBnd : ∀ j < 28, lane11 j v ≤ 512) :
    step28 d v < 2 ^ (11 * 28) ∧
    ∀ r < 28, lane11 r (step28 d v) = lane11 r v + lane11 ((r + 28 - d % 28) % 28) v := by
  obtain ⟨hRotLt, hRotLane⟩ := L1_rot28_spec d v hv
  have hNoC : ∀ j < 28, lane11 j v + lane11 j (rot28 d v) < 2048 := by
    intro j hj
    rw [hRotLane j hj]
    have h1 := hBnd j hj
    have h2 := hBnd ((j + 28 - d % 28) % 28) (Nat.mod_lt _ (by decide))
    omega
  obtain ⟨hAddLt, hAddLane⟩ := L1_lane11_add_no_carry 28 v (rot28 d v) hv hRotLt hNoC
  exact ⟨hAddLt, fun r hr => by rw [step28, hAddLane r hr, hRotLane r hr]⟩

lemma L1_pow308_split : (2 : ℕ) ^ (11 * 28) = 2 ^ 154 * 2 ^ 154 := by
  rw [← pow_add]

lemma L1_bias37_lt : BIAS37 < 2 ^ (11 * 28) := by
  rw [L1_pow308_split]; decide

lemma L1_bias37_lanes : ∀ j : Fin 28, lane11 j.val BIAS37 = 986 := by decide

lemma L1_high10_lt : HIGH10 < 2 ^ (11 * 28) := by
  rw [L1_pow308_split]; decide

lemma L1_high10_lanes : ∀ j : Fin 28, lane11 j.val HIGH10 = 1024 := by decide

lemma L1_high10_testBit_of_lt {i : ℕ} (hi : i < 11 * 28) :
    HIGH10.testBit i = decide (i % 11 = 10) := by
  have hjLt : i / 11 < 28 := by omega
  have hbLt : i % 11 < 11 := Nat.mod_lt i (by decide)
  have hLane := congrArg (fun x : ℕ => x.testBit (i % 11)) (L1_high10_lanes ⟨i / 11, hjLt⟩)
  rw [L1_lane11_testBit] at hLane
  simp only [hbLt, decide_true, Bool.true_and, show 11 * (i / 11) + i % 11 = i by omega] at hLane
  rw [hLane, show (1024 : ℕ) = 2 ^ 10 by decide, Nat.testBit_two_pow]
  by_cases hm : i % 11 = 10
  · simp [hm]
  · have hm' : 10 ≠ i % 11 := Ne.symm hm
    simp [hm, hm']

lemma L1_anyGt37_sound {v : ℕ} (hv : v < 2 ^ (11 * 28)) (_hBnd : ∀ j < 28, lane11 j v ≤ 1024)
    (hGt : anyGt37 v = true) : ∃ r < 28, 37 < lane11 r v := by
  by_contra hNone
  have hLe37 : ∀ j < 28, lane11 j v ≤ 37 := by
    intro j hj; have : ¬ (37 < lane11 j v) := fun h => hNone ⟨j, hj, h⟩; omega
  have hNoC : ∀ j < 28, lane11 j v + lane11 j BIAS37 < 2048 := by
    intro j hj
    have h1 := hLe37 j hj
    have h2 : lane11 j BIAS37 = 986 := L1_bias37_lanes ⟨j, hj⟩
    omega
  obtain ⟨hSumLt, hSumLane⟩ := L1_lane11_add_no_carry 28 v BIAS37 hv L1_bias37_lt hNoC
  have hAnd0 : (v + BIAS37) &&& HIGH10 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 11 * 28
    · rw [L1_high10_testBit_of_lt hi]
      by_cases hm : i % 11 = 10
      · simp only [hm, decide_true, Bool.and_true]
        have hjLt : i / 11 < 28 := by omega
        have hLaneVal : lane11 (i / 11) (v + BIAS37) = lane11 (i / 11) v + 986 := by
          rw [hSumLane (i / 11) hjLt, L1_bias37_lanes ⟨i / 11, hjLt⟩]
        have hLaneLt1024 : lane11 (i / 11) (v + BIAS37) < 2 ^ 10 := by
          have := hLe37 (i / 11) hjLt; omega
        have hBit10 := Nat.testBit_eq_false_of_lt hLaneLt1024
        rw [L1_lane11_testBit] at hBit10
        have h10Lt : (10 : ℕ) < 11 := by decide
        simp only [h10Lt, decide_true, Bool.true_and] at hBit10
        rwa [show 11 * (i / 11) + 10 = i by omega] at hBit10
      · simp [hm]
    · have hH0 : HIGH10.testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le L1_high10_lt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hH0]
  unfold anyGt37 at hGt
  simp [hAnd0] at hGt

lemma L1_zmod28_sub_val (r d : ZMod 28) :
    (r.val + 28 - d.val % 28) % 28 = (r - d).val := by
  revert r d; decide

lemma L1_one_lt_pow308 : (1 : ℕ) < 2 ^ (11 * 28) :=
  one_lt_pow₀ (by decide : (1 : ℕ) < 2) (by decide : 11 * 28 ≠ 0)

lemma L1_init_spec (w : ZMod 28) :
    (1 : ℕ) < 2 ^ (11 * 28) ∧
    lane11 w.val 1 =
      ((∅ : Finset (ZMod 28)).powerset.filter (fun W => (∑ u ∈ W, u) = w)).card := by
  refine ⟨L1_one_lt_pow308, ?_⟩
  rw [Finset.powerset_empty]
  by_cases hw0 : w = 0
  · subst hw0; decide
  · have hv0 : w.val ≠ 0 := fun h => hw0 ((ZMod.val_eq_zero w).mp h)
    have hL0 : lane11 w.val 1 = 0 := by
      rw [L1_lane11_eq_div_mod, Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 11)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
    rw [hL0]
    have hE : (({∅} : Finset (Finset (ZMod 28))).filter (fun W => (∑ u ∈ W, u) = w)) = ∅ := by
      ext W; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simpa using Ne.symm hw0
    rw [hE, Finset.card_empty]

lemma L1_step28_finset {B : Finset (ZMod 28)} {z : ZMod 28} (hz : z ∉ B) (hBLe9 : B.card ≤ 9)
    {v : ℕ} (hvLt : v < 2 ^ (11 * 28))
    (hv : ∀ r : ZMod 28, lane11 r.val v =
      (B.powerset.filter (fun W => (∑ y ∈ W, y) = r)).card) :
    step28 z.val v < 2 ^ (11 * 28) ∧
    ∀ r : ZMod 28, lane11 r.val (step28 z.val v) =
      ((insert z B).powerset.filter (fun W => (∑ y ∈ W, y) = r)).card := by
  have hBnd512 : ∀ j < 28, lane11 j v ≤ 512 := by
    intro j hj
    let rZ : ZMod 28 := (j : ZMod 28)
    have hrVal : rZ.val = j := by dsimp only [rZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj]
    rw [← hrVal, hv rZ]
    calc (B.powerset.filter (fun W => (∑ y ∈ W, y) = rZ)).card
        ≤ B.powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ B.card := Finset.card_powerset B
      _ ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hBLe9
      _ = 512 := by decide
  obtain ⟨hStepLt, hStepLane⟩ := L1_step28_spec z.val v hvLt hBnd512
  refine ⟨hStepLt, ?_⟩
  intro r
  rw [hStepLane r.val (ZMod.val_lt r), L1_zmod28_sub_val r z, hv r, hv (r - z)]
  set F0 := B.powerset.filter (fun W => (∑ y ∈ W, y) = r)
  set F1 := B.powerset.filter (fun W => (∑ y ∈ W, y) = r - z)
  have hSplit : ((insert z B).powerset.filter (fun W => (∑ y ∈ W, y) = r)) =
      F0 ∪ F1.image (insert z) := by
    ext W; simp only [F0, F1, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hWSub, hWSum⟩
      by_cases hzW : z ∈ W
      · right; refine ⟨W.erase z, ⟨fun u hu => (Finset.mem_insert.mp (hWSub (Finset.mem_of_mem_erase hu))).resolve_left (Finset.mem_erase.mp hu).1, ?_⟩, Finset.insert_erase hzW⟩
        have hIns : (∑ y ∈ W, y) = z + ∑ y ∈ W.erase z, y := by
          conv_lhs => rw [← Finset.insert_erase hzW, Finset.sum_insert (Finset.notMem_erase z W)]
        rw [hIns] at hWSum; linear_combination hWSum
      · exact Or.inl ⟨fun u hu => (Finset.mem_insert.mp (hWSub hu)).resolve_left (fun h => hzW (h ▸ hu)), hWSum⟩
    · rintro (⟨hSub, hSum⟩ | ⟨U, ⟨hUSub, hUSum⟩, rfl⟩)
      · exact ⟨hSub.trans (Finset.subset_insert z B), hSum⟩
      · refine ⟨Finset.insert_subset_insert z hUSub, ?_⟩
        rw [Finset.sum_insert (fun h => hz (hUSub h)), hUSum]; ring
  have hDisj : Disjoint F0 (F1.image (insert z)) := by
    rw [Finset.disjoint_left]; intro W h0 h1
    have hN : z ∉ W := fun h => hz (Finset.mem_powerset.mp (Finset.mem_filter.mp h0).1 h)
    rcases Finset.mem_image.mp h1 with ⟨U, _, hUW⟩; exact hN (hUW ▸ Finset.mem_insert_self z U)
  have hInj : Set.InjOn (insert z) (F1 : Set (Finset (ZMod 28))) := by
    intro U1 h1 U2 h2 hEq
    have hn1 : z ∉ U1 := fun h => hz (Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1 h)
    have hn2 : z ∉ U2 := fun h => hz (Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1 h)
    have hEr := congrArg (fun T : Finset (ZMod 28) => T.erase z) hEq
    simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using hEr
  rw [hSplit, Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injOn hInj]

def setOfMask28 (mask : ℕ) : Finset (ZMod 28) :=
  ((Finset.range 28).filter (fun x => mask.testBit x = true)).image (fun x : ℕ => (x : ZMod 28))

lemma L1_mem_setOfMask28 {mask x : ℕ} (hx : x < 28) :
    (x : ZMod 28) ∈ setOfMask28 mask ↔ mask.testBit x = true := by
  unfold setOfMask28
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨w, ⟨hw28, hwB⟩, hwEq⟩
    have hV := congrArg ZMod.val hwEq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hw28, Nat.mod_eq_of_lt hx] at hV
    subst hV; exact hwB
  · intro hB; exact ⟨x, ⟨hx, hB⟩, rfl⟩

lemma L1_dpMaskShift28_eq_card (mask s0 : ℕ) (hs0 : s0 < 28)
    (hCard11 : (setOfMask28 mask).card = 11) (hs0Bit : mask.testBit s0 = true) :
    let B28 : Finset (ZMod 28) := ((setOfMask28 mask).erase (s0 : ZMod 28)).image (fun u => u - (s0 : ZMod 28))
    dpMaskShift28 mask s0 < 2 ^ (11 * 28) ∧
    ∀ r : ZMod 28,
      lane11 r.val (dpMaskShift28 mask s0) =
        (B28.powerset.filter (fun W => (∑ y ∈ W, y) = r)).card := by
  intro B28
  have hB28Card : B28.card = 10 := by
    have hs0In : (s0 : ZMod 28) ∈ setOfMask28 mask := (L1_mem_setOfMask28 hs0).mpr hs0Bit
    dsimp only [B28]
    rw [Finset.card_image_of_injective _ sub_left_injective, Finset.card_erase_of_mem hs0In, hCard11]
  have hInd : ∀ k ≤ 28,
      let Bk : Finset (ZMod 28) :=
        (((Finset.range k).filter (fun x => x ≠ s0 ∧ mask.testBit x = true)).image
          (fun x : ℕ => (x : ZMod 28) - (s0 : ZMod 28)))
      dpMaskShiftAux28 mask s0 k 1 < 2 ^ (11 * 28) ∧
      ∀ r : ZMod 28,
        lane11 r.val (dpMaskShiftAux28 mask s0 k 1) =
          (Bk.powerset.filter (fun W => (∑ y ∈ W, y) = r)).card := by
    intro k hk; induction k with
    | zero =>
      intro Bk; dsimp only [dpMaskShiftAux28, Bk]
      simp only [Finset.range_zero, Finset.filter_empty, Finset.image_empty]
      exact ⟨L1_one_lt_pow308, fun r => (L1_init_spec r).2⟩
    | succ m ih =>
      intro Bk1
      obtain ⟨hIHLt, hIH⟩ := ih (by omega)
      set Bm : Finset (ZMod 28) :=
        ((Finset.range m).filter (fun x => x ≠ s0 ∧ mask.testBit x = true)).image
          (fun x : ℕ => (x : ZMod 28) - (s0 : ZMod 28))
      dsimp only [dpMaskShiftAux28]
      split_ifs with hCond
      · set dm : ZMod 28 := (m : ZMod 28) - (s0 : ZMod 28)
        have hBkEq : Bk1 = insert dm Bm := by
          dsimp only [Bk1, Bm, dm]; rw [Finset.range_add_one, Finset.filter_insert]; simp [hCond]
        rw [hBkEq]
        have hdmNot : dm ∉ Bm := by
          intro hIn; rcases Finset.mem_image.mp hIn with ⟨x, hxF, hxEq⟩
          have hxLt : x < m := Finset.mem_range.mp (Finset.mem_filter.mp hxF).1
          have hV := congrArg ZMod.val (sub_left_inj.mp hxEq)
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hV; omega
        have hBmSub : insert dm Bm ⊆ B28 := by
          intro v hv
          rw [← hBkEq] at hv
          rcases Finset.mem_image.mp hv with ⟨x, hxF, rfl⟩
          rcases Finset.mem_filter.mp hxF with ⟨hxR, hxs0, hxB⟩
          have hx28 : x < 28 := by have := Finset.mem_range.mp hxR; omega
          refine Finset.mem_image.mpr ⟨(x : ZMod 28), Finset.mem_erase.mpr ⟨?_, (L1_mem_setOfMask28 hx28).mpr hxB⟩, rfl⟩
          intro hEq; have hV := congrArg ZMod.val hEq
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx28, Nat.mod_eq_of_lt hs0] at hV
          exact hxs0 hV
        have hBmLe9 : Bm.card ≤ 9 := by
          have hC := Finset.card_le_card hBmSub
          rw [Finset.card_insert_of_notMem hdmNot, hB28Card] at hC; omega
        have hDmVal : (m + 28 - s0) % 28 = dm.val := by
          have hmV : ((m : ZMod 28)).val = m := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have hsV : ((s0 : ZMod 28)).val = s0 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hs0]
          have hSub := L1_zmod28_sub_val (m : ZMod 28) (s0 : ZMod 28)
          rw [hmV, hsV, Nat.mod_eq_of_lt hs0] at hSub; exact hSub
        rw [hDmVal]
        exact L1_step28_finset hdmNot hBmLe9 hIHLt hIH
      · have hBkEq : Bk1 = Bm := by
          dsimp only [Bk1, Bm]; rw [Finset.range_add_one, Finset.filter_insert]; simp [hCond]
        rw [hBkEq]; exact ⟨hIHLt, hIH⟩
  have h28 := hInd 28 le_rfl
  have hBEq : (((Finset.range 28).filter (fun x => x ≠ s0 ∧ mask.testBit x = true)).image
      (fun x : ℕ => (x : ZMod 28) - (s0 : ZMod 28))) = B28 := by
    dsimp only [B28, setOfMask28]; ext d
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨x, ⟨hx28, hxs0, hxB⟩, rfl⟩
      refine ⟨(x : ZMod 28), ⟨fun hE => hxs0 ?_, ⟨x, ⟨hx28, hxB⟩, rfl⟩⟩, rfl⟩
      have hV := congrArg ZMod.val hE
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx28, Nat.mod_eq_of_lt hs0] at hV
    · rintro ⟨u, ⟨huNe, ⟨x, ⟨hx28, hxB⟩, rfl⟩⟩, rfl⟩
      exact ⟨x, ⟨hx28, fun h => huNe (h ▸ rfl), hxB⟩, rfl⟩
  simpa [dpMaskShift28, hBEq] using h28

lemma L1_crt28_props (y : ℕ) (hy : y < 7) (r : ℕ) (hr : r < 4) :
    ((8 * y + 21 * r) % 28) % 7 = y ∧ ((8 * y + 21 * r) % 28) % 4 = r := by
  interval_cases y <;> interval_cases r <;> decide

lemma L1_pushCell28_sound {S : Finset (ZMod 28)} {z1 y r mask v0 v1 : ℕ}
    (hz1 : z1 < 28) (hSCard : S.card = 11) (h0S : (0 : ZMod 28) ∈ S) (hz1S : (z1 : ZMod 28) ∈ S)
    (hSubS : setOfMask28 mask ⊆ S) (hzInS : (((8 * y + 21 * r) % 28 : ℕ) : ZMod 28) ∈ S)
    (hNotSet : mask.testBit ((8 * y + 21 * r) % 28) = false)
    (hv0Lt : v0 < 2 ^ (11 * 28)) (hv1Lt : v1 < 2 ^ (11 * 28))
    (hv0 : ∀ w : ZMod 28, lane11 w.val v0 =
      (((setOfMask28 mask).erase 0).powerset.filter (fun W => (∑ u ∈ W, u) = w)).card)
    (hv1 : ∀ w : ZMod 28, lane11 w.val v1 =
      ((((setOfMask28 mask).erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).powerset.filter
        (fun W => (∑ u ∈ W, u) = w)).card) :
    let nxt := pushCell28 z1 y r mask v0 v1
    setOfMask28 nxt.1 = insert (((8 * y + 21 * r) % 28 : ℕ) : ZMod 28) (setOfMask28 mask) ∧
    nxt.2.1 < 2 ^ (11 * 28) ∧ nxt.2.2 < 2 ^ (11 * 28) ∧
    (∀ w : ZMod 28, lane11 w.val nxt.2.1 =
      (((setOfMask28 nxt.1).erase 0).powerset.filter (fun W => (∑ u ∈ W, u) = w)).card) ∧
    (∀ w : ZMod 28, lane11 w.val nxt.2.2 =
      ((((setOfMask28 nxt.1).erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).powerset.filter
        (fun W => (∑ u ∈ W, u) = w)).card) := by
  set zNat := (8 * y + 21 * r) % 28
  have hzLt : zNat < 28 := Nat.mod_lt _ (by decide)
  set zZ : ZMod 28 := (zNat : ZMod 28)
  have hzVal : zZ.val = zNat := by dsimp only [zZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hzLt]
  have hzNotIn : zZ ∉ setOfMask28 mask := by
    intro hIn; rw [L1_mem_setOfMask28 hzLt] at hIn; simp [hNotSet] at hIn
  have hSetEq : setOfMask28 (mask ||| (1 <<< zNat)) = insert zZ (setOfMask28 mask) := by
    ext u
    have huEq : ((u.val : ℕ) : ZMod 28) = u := ZMod.natCast_zmod_val u
    rw [← huEq, L1_mem_setOfMask28 (ZMod.val_lt u), Finset.mem_insert,
      L1_mem_setOfMask28 (ZMod.val_lt u), Nat.testBit_or, L1_testBit_one_shiftLeft,
      Bool.or_eq_true, decide_eq_true_iff]
    constructor
    · rintro (hM | hEq)
      · exact Or.inr hM
      · left; apply ZMod.val_injective 28
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt u), hzVal]; exact hEq.symm
    · rintro (hEq | hM)
      · right; have hV := congrArg ZMod.val hEq
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt u), hzVal] at hV; exact hV.symm
      · exact Or.inl hM
  have hPart0 : (if zNat == 0 then v0 else step28 zNat v0) < 2 ^ (11 * 28) ∧
      ∀ w : ZMod 28, lane11 w.val (if zNat == 0 then v0 else step28 zNat v0) =
        (((insert zZ (setOfMask28 mask)).erase 0).powerset.filter (fun W => (∑ u ∈ W, u) = w)).card := by
    by_cases hz0 : zNat = 0
    · have hzZ0 : zZ = 0 := by dsimp only [zZ]; rw [hz0]; rfl
      have h0Not : (0 : ZMod 28) ∉ setOfMask28 mask := hzZ0 ▸ hzNotIn
      simp only [hz0, beq_self_eq_true, ↓reduceIte, hzZ0, Finset.erase_insert h0Not]
      refine ⟨hv0Lt, fun w => ?_⟩
      simpa [Finset.erase_eq_of_notMem h0Not] using hv0 w
    · have hBeq : (zNat == 0) = false := beq_false_of_ne hz0
      have hzZNe0 : zZ ≠ 0 := fun h => hz0 (by have := congrArg ZMod.val h; rwa [hzVal, ZMod.val_zero] at this)
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte, Finset.erase_insert_of_ne hzZNe0]
      have hzNotEr : zZ ∉ (setOfMask28 mask).erase 0 := fun h => hzNotIn (Finset.mem_of_mem_erase h)
      have hSub0 : insert zZ ((setOfMask28 mask).erase 0) ⊆ S.erase 0 :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨hzZNe0, hzInS⟩, Finset.erase_subset_erase 0 hSubS⟩
      have hCardLe9 : ((setOfMask28 mask).erase 0).card ≤ 9 := by
        have hC := Finset.card_le_card hSub0
        rw [Finset.card_insert_of_notMem hzNotEr, Finset.card_erase_of_mem h0S, hSCard] at hC; omega
      rw [← hzVal]
      exact L1_step28_finset hzNotEr hCardLe9 hv0Lt hv0
  have hPart1 : (if zNat == z1 then v1 else step28 ((zNat + 28 - z1) % 28) v1) < 2 ^ (11 * 28) ∧
      ∀ w : ZMod 28, lane11 w.val (if zNat == z1 then v1 else step28 ((zNat + 28 - z1) % 28) v1) =
        ((((insert zZ (setOfMask28 mask)).erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).powerset.filter
          (fun W => (∑ u ∈ W, u) = w)).card := by
    by_cases hzz1 : zNat = z1
    · have hzZ1 : zZ = (z1 : ZMod 28) := by dsimp only [zZ]; rw [hzz1]
      have h1Not : (z1 : ZMod 28) ∉ setOfMask28 mask := hzZ1 ▸ hzNotIn
      simp only [hzz1, beq_self_eq_true, ↓reduceIte, hzZ1, Finset.erase_insert h1Not]
      refine ⟨hv1Lt, fun w => ?_⟩
      simpa [Finset.erase_eq_of_notMem h1Not] using hv1 w
    · have hBeq : (zNat == z1) = false := beq_false_of_ne hzz1
      have hzZNe1 : zZ ≠ (z1 : ZMod 28) := fun h => hzz1 (by
        have hV := congrArg ZMod.val h
        rwa [hzVal, ZMod.val_natCast, Nat.mod_eq_of_lt hz1] at hV)
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte, Finset.erase_insert_of_ne hzZNe1, Finset.image_insert]
      have hSubVal : (zNat + 28 - z1) % 28 = (zZ - (z1 : ZMod 28)).val := by
        have h1 := L1_zmod28_sub_val zZ (z1 : ZMod 28)
        rw [hzVal, ZMod.val_natCast, Nat.mod_eq_of_lt hz1, Nat.mod_eq_of_lt hz1] at h1
        exact h1
      have hNotImg : zZ - (z1 : ZMod 28) ∉ ((setOfMask28 mask).erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28)) := by
        intro hIn; rcases Finset.mem_image.mp hIn with ⟨u, huEr, huEq⟩
        have huz : u = zZ := sub_left_inj.mp huEq
        exact hzNotIn (huz ▸ Finset.mem_of_mem_erase huEr)
      have hSub1 : insert zZ ((setOfMask28 mask).erase (z1 : ZMod 28)) ⊆ S.erase (z1 : ZMod 28) :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨hzZNe1, hzInS⟩, Finset.erase_subset_erase _ hSubS⟩
      have hCardLe9 : (((setOfMask28 mask).erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).card ≤ 9 := by
        rw [Finset.card_image_of_injective _ sub_left_injective]
        have hC := Finset.card_le_card hSub1
        rw [Finset.card_insert_of_notMem (fun h => hzNotIn (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hz1S, hSCard] at hC; omega
      rw [hSubVal]
      exact L1_step28_finset hNotImg hCardLe9 hv1Lt hv1
  refine ⟨hSetEq, hPart0.1, hPart1.1, ?_, ?_⟩
  · intro w; dsimp only [pushCell28]; rw [hSetEq]; exact hPart0.2 w
  · intro w; dsimp only [pushCell28]; rw [hSetEq]; exact hPart1.2 w

lemma L1_pushColMask28_sound {S : Finset (ZMod 28)} {z1 y colMask mask v0 v1 : ℕ}
    (hz1 : z1 < 28) (hy : y < 7) (hSCard : S.card = 11) (h0S : (0 : ZMod 28) ∈ S) (hz1S : (z1 : ZMod 28) ∈ S)
    (hSubS : setOfMask28 mask ⊆ S)
    (hColInS : ∀ r < 4, colMask.testBit r = true → (((8 * y + 21 * r) % 28 : ℕ) : ZMod 28) ∈ S)
    (hColEmpty : ∀ r < 4, mask.testBit ((8 * y + 21 * r) % 28) = false)
    (hv0Lt : v0 < 2 ^ (11 * 28)) (hv1Lt : v1 < 2 ^ (11 * 28))
    (hv0 : ∀ w : ZMod 28, lane11 w.val v0 =
      (((setOfMask28 mask).erase 0).powerset.filter (fun W => (∑ u ∈ W, u) = w)).card)
    (hv1 : ∀ w : ZMod 28, lane11 w.val v1 =
      ((((setOfMask28 mask).erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).powerset.filter
        (fun W => (∑ u ∈ W, u) = w)).card) :
    let nxt := pushColMask28 z1 y colMask mask v0 v1
    (∀ z : ZMod 28, z ∈ setOfMask28 nxt.1 ↔
      z ∈ setOfMask28 mask ∨ (z.val % 7 = y ∧ colMask.testBit (z.val % 4) = true)) ∧
    nxt.2.1 < 2 ^ (11 * 28) ∧ nxt.2.2 < 2 ^ (11 * 28) ∧
    (∀ w : ZMod 28, lane11 w.val nxt.2.1 =
      (((setOfMask28 nxt.1).erase 0).powerset.filter (fun W => (∑ u ∈ W, u) = w)).card) ∧
    (∀ w : ZMod 28, lane11 w.val nxt.2.2 =
      ((((setOfMask28 nxt.1).erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).powerset.filter
        (fun W => (∑ u ∈ W, u) = w)).card) := by
  have hDisjCell : ∀ r1 r2 : ℕ, r1 < 4 → r2 < 4 → r1 ≠ r2 →
      (8 * y + 21 * r1) % 28 ≠ (8 * y + 21 * r2) % 28 := by
    intro r1 r2 h1 h2 hne hEq
    have hR1 := (L1_crt28_props y hy r1 h1).2
    have hR2 := (L1_crt28_props y hy r2 h2).2
    rw [hEq] at hR1; omega
  have hStep : ∀ (r : ℕ) (hr : r < 4) (m va vb : ℕ),
      setOfMask28 m ⊆ S →
      (∀ r' < 4, r ≤ r' → m.testBit ((8 * y + 21 * r') % 28) = false) →
      va < 2 ^ (11 * 28) → vb < 2 ^ (11 * 28) →
      (∀ w : ZMod 28, lane11 w.val va =
        (((setOfMask28 m).erase 0).powerset.filter (fun W => (∑ u ∈ W, u) = w)).card) →
      (∀ w : ZMod 28, lane11 w.val vb =
        ((((setOfMask28 m).erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).powerset.filter
          (fun W => (∑ u ∈ W, u) = w)).card) →
      let out := if colMask.testBit r then pushCell28 z1 y r m va vb else (m, va, vb)
      setOfMask28 out.1 ⊆ S ∧
      (∀ r' < 4, r + 1 ≤ r' → out.1.testBit ((8 * y + 21 * r') % 28) = false) ∧
      (∀ z : ZMod 28, z ∈ setOfMask28 out.1 ↔
        z ∈ setOfMask28 m ∨ (z.val % 7 = y ∧ z.val % 4 = r ∧ colMask.testBit r = true)) ∧
      out.2.1 < 2 ^ (11 * 28) ∧ out.2.2 < 2 ^ (11 * 28) ∧
      (∀ w : ZMod 28, lane11 w.val out.2.1 =
        (((setOfMask28 out.1).erase 0).powerset.filter (fun W => (∑ u ∈ W, u) = w)).card) ∧
      (∀ w : ZMod 28, lane11 w.val out.2.2 =
        ((((setOfMask28 out.1).erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).powerset.filter
          (fun W => (∑ u ∈ W, u) = w)).card) := by
    intro r hr m va vb hSubm hEm hvaLt hvbLt hva hvb
    by_cases hB : colMask.testBit r = true
    · simp only [hB, ↓reduceIte]
      have hzS := hColInS r hr hB
      obtain ⟨hSEq, hvaLt', hvbLt', hva', hvb'⟩ :=
        L1_pushCell28_sound hz1 hSCard h0S hz1S hSubm hzS (hEm r hr le_rfl) hvaLt hvbLt hva hvb
      refine ⟨by rw [hSEq]; exact Finset.insert_subset_iff.mpr ⟨hzS, hSubm⟩, ?_, ?_, hvaLt', hvbLt', hva', hvb'⟩
      · intro r' hr' hGt
        dsimp only [pushCell28]
        rw [Nat.testBit_or, hEm r' hr' (by omega), L1_testBit_one_shiftLeft]
        simp [hDisjCell r r' hr hr' (by omega)]
      · intro z; rw [hSEq, Finset.mem_insert]
        have hChar : z = (((8 * y + 21 * r) % 28 : ℕ) : ZMod 28) ↔ (z.val % 7 = y ∧ z.val % 4 = r) := by
          have hP := L1_crt28_props y hy r hr
          constructor
          · rintro rfl; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]; exact hP
          · rintro ⟨h7, h4⟩; apply ZMod.val_injective 28
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
            have hz28 := ZMod.val_lt z
            have hT : ∀ a < 28, ∀ b < 28, a % 7 = b % 7 → a % 4 = b % 4 → a = b := by decide
            exact hT z.val hz28 ((8 * y + 21 * r) % 28) (Nat.mod_lt _ (by decide)) (h7.trans hP.1.symm) (h4.trans hP.2.symm)
        rw [hChar, or_comm]; simp
    · have hF : colMask.testBit r = false := Bool.eq_false_iff.mpr hB
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hSubm, fun r' hr' hGt => hEm r' hr' (by omega), fun z => by simp, hvaLt, hvbLt, hva, hvb⟩
  dsimp only [pushColMask28]
  obtain ⟨hS0, hE0, hM0, hv0Lt_0, hv1Lt_0, hv0_0, hv1_0⟩ :=
    hStep 0 (by decide) mask v0 v1 hSubS (fun r' hr' _ => hColEmpty r' hr') hv0Lt hv1Lt hv0 hv1
  obtain ⟨hS1, hE1, hM1, hv0Lt_1, hv1Lt_1, hv0_1, hv1_1⟩ :=
    hStep 1 (by decide) _ _ _ hS0 hE0 hv0Lt_0 hv1Lt_0 hv0_0 hv1_0
  obtain ⟨hS2, hE2, hM2, hv0Lt_2, hv1Lt_2, hv0_2, hv1_2⟩ :=
    hStep 2 (by decide) _ _ _ hS1 hE1 hv0Lt_1 hv1Lt_1 hv0_1 hv1_1
  obtain ⟨_hS3, _hE3, hM3, hv0Lt_3, hv1Lt_3, hv0_3, hv1_3⟩ :=
    hStep 3 (by decide) _ _ _ hS2 hE2 hv0Lt_2 hv1Lt_2 hv0_2 hv1_2
  refine ⟨?_, hv0Lt_3, hv1Lt_3, hv0_3, hv1_3⟩
  intro z
  rw [hM3 z, hM2 z, hM1 z, hM0 z]
  have hMod4 : z.val % 4 = 0 ∨ z.val % 4 = 1 ∨ z.val % 4 = 2 ∨ z.val % 4 = 3 := by omega
  constructor
  · rintro ((((hM | ⟨h7, h4, hB⟩) | ⟨h7, h4, hB⟩) | ⟨h7, h4, hB⟩) | ⟨h7, h4, hB⟩)
    · exact Or.inl hM
    · exact Or.inr ⟨h7, h4 ▸ hB⟩
    · exact Or.inr ⟨h7, h4 ▸ hB⟩
    · exact Or.inr ⟨h7, h4 ▸ hB⟩
    · exact Or.inr ⟨h7, h4 ▸ hB⟩
  · rintro (hM | ⟨h7, hB⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hM)))
    · rcases hMod4 with h0 | h1 | h2 | h3
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h7, h0, h0 ▸ hB⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨h7, h1, h1 ▸ hB⟩))
      · exact Or.inl (Or.inr ⟨h7, h2, h2 ▸ hB⟩)
      · exact Or.inr ⟨h7, h3, h3 ▸ hB⟩

def colMaskOfSet (S : Finset (ZMod 28)) (y : ℕ) : ℕ :=
  (if (((8 * y + 21 * 0) % 28 : ℕ) : ZMod 28) ∈ S then 1 else 0) |||
  (if (((8 * y + 21 * 1) % 28 : ℕ) : ZMod 28) ∈ S then 2 else 0) |||
  (if (((8 * y + 21 * 2) % 28 : ℕ) : ZMod 28) ∈ S then 4 else 0) |||
  (if (((8 * y + 21 * 3) % 28 : ℕ) : ZMod 28) ∈ S then 8 else 0)

lemma L1_colMaskOfSet_lt16 (S : Finset (ZMod 28)) (y : ℕ) :
    colMaskOfSet S y < 16 := by
  unfold colMaskOfSet
  have hB : ∀ b0 b1 b2 b3 : Bool,
      ((if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) ||| (if b3 then 8 else 0)) < 16 := by
    decide
  have h := hB
    (decide ((((8 * y + 21 * 0) % 28 : ℕ) : ZMod 28) ∈ S))
    (decide ((((8 * y + 21 * 1) % 28 : ℕ) : ZMod 28) ∈ S))
    (decide ((((8 * y + 21 * 2) % 28 : ℕ) : ZMod 28) ∈ S))
    (decide ((((8 * y + 21 * 3) % 28 : ℕ) : ZMod 28) ∈ S))
  simpa only [decide_eq_true_eq] using h

lemma L1_colMaskOfSet_testBit (S : Finset (ZMod 28)) {y : ℕ} {r : ℕ} (hr : r < 4) :
    (colMaskOfSet S y).testBit r = true ↔ (((8 * y + 21 * r) % 28 : ℕ) : ZMod 28) ∈ S := by
  unfold colMaskOfSet
  set p0 := decide ((((8 * y + 21 * 0) % 28 : ℕ) : ZMod 28) ∈ S)
  set p1 := decide ((((8 * y + 21 * 1) % 28 : ℕ) : ZMod 28) ∈ S)
  set p2 := decide ((((8 * y + 21 * 2) % 28 : ℕ) : ZMod 28) ∈ S)
  set p3 := decide ((((8 * y + 21 * 3) % 28 : ℕ) : ZMod 28) ∈ S)
  have hB : ∀ (b0 b1 b2 b3 : Bool) (k : ℕ), k < 4 →
      (((if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) ||| (if b3 then 8 else 0)).testBit k =
        match k with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) := by
    decide
  have hEq := hB p0 p1 p2 p3 r hr
  have hIf0 : (if (((8 * y + 21 * 0) % 28 : ℕ) : ZMod 28) ∈ S then (1 : ℕ) else 0) = if p0 then 1 else 0 := by simp [p0]
  have hIf1 : (if (((8 * y + 21 * 1) % 28 : ℕ) : ZMod 28) ∈ S then (2 : ℕ) else 0) = if p1 then 2 else 0 := by simp [p1]
  have hIf2 : (if (((8 * y + 21 * 2) % 28 : ℕ) : ZMod 28) ∈ S then (4 : ℕ) else 0) = if p2 then 4 else 0 := by simp [p2]
  have hIf3 : (if (((8 * y + 21 * 3) % 28 : ℕ) : ZMod 28) ∈ S then (8 : ℕ) else 0) = if p3 then 8 else 0 := by simp [p3]
  rw [hIf0, hIf1, hIf2, hIf3, hEq]
  interval_cases r <;> simp [p0, p1, p2, p3]

lemma L1_colMaskOfSet_mem_masksOfPop4 (S : Finset (ZMod 28)) {y : ℕ} (hy : y < 7)
    (hLe3 : (S.filter (fun z => z.val % 7 = y)).card ≤ 3) :
    colMaskOfSet S y ∈ masksOfPop4 (S.filter (fun z => z.val % 7 = y)).card := by
  have hCardEq : (S.filter (fun z => z.val % 7 = y)).card =
      ((if (((8 * y + 21 * 0) % 28 : ℕ) : ZMod 28) ∈ S then 1 else 0) +
       (if (((8 * y + 21 * 1) % 28 : ℕ) : ZMod 28) ∈ S then 1 else 0) +
       (if (((8 * y + 21 * 2) % 28 : ℕ) : ZMod 28) ∈ S then 1 else 0) +
       (if (((8 * y + 21 * 3) % 28 : ℕ) : ZMod 28) ∈ S then 1 else 0)) := by
    let f : Fin 4 → ZMod 28 := fun r => (((8 * y + 21 * r.val) % 28 : ℕ) : ZMod 28)
    have hfInj : Function.Injective f := by
      intro r1 r2 hEq
      have hV := congrArg ZMod.val hEq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))] at hV
      have h1 := (L1_crt28_props y hy r1.val r1.isLt).2
      have h2 := (L1_crt28_props y hy r2.val r2.isLt).2
      rw [hV] at h1; exact Fin.ext (by omega)
    have hImg : ((Finset.univ : Finset (Fin 4)).filter (fun r => f r ∈ S)).image f =
        S.filter (fun z => z.val % 7 = y) := by
      ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hrS, rfl⟩
        exact ⟨hrS, by dsimp only [f]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]; exact (L1_crt28_props y hy r.val r.isLt).1⟩
      · rintro ⟨hzS, hz7⟩
        have hEqZ : f ⟨z.val % 4, Nat.mod_lt _ (by decide)⟩ = z := by
          apply ZMod.val_injective 28
          dsimp only [f]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
          have hP := L1_crt28_props y hy (z.val % 4) (Nat.mod_lt _ (by decide))
          have hT : ∀ a < 28, ∀ b < 28, a % 7 = b % 7 → a % 4 = b % 4 → a = b := by decide
          exact hT _ (Nat.mod_lt _ (by decide)) z.val (ZMod.val_lt z) (hP.1.trans hz7.symm) hP.2
        exact ⟨⟨z.val % 4, Nat.mod_lt _ (by decide)⟩, hEqZ.symm ▸ hzS, hEqZ⟩
    rw [← hImg, Finset.card_image_of_injOn (hfInj.injOn), Finset.card_filter, Fin.sum_univ_four]
    rfl
  rw [hCardEq] at hLe3 ⊢
  unfold colMaskOfSet
  set b0 := decide ((((8 * y + 21 * 0) % 28 : ℕ) : ZMod 28) ∈ S)
  set b1 := decide ((((8 * y + 21 * 1) % 28 : ℕ) : ZMod 28) ∈ S)
  set b2 := decide ((((8 * y + 21 * 2) % 28 : ℕ) : ZMod 28) ∈ S)
  set b3 := decide ((((8 * y + 21 * 3) % 28 : ℕ) : ZMod 28) ∈ S)
  have hCheck : ∀ c0 c1 c2 c3 : Bool,
      ((if c0 then 1 else 0) + (if c1 then 1 else 0) + (if c2 then 1 else 0) + (if c3 then 1 else 0) ≤ 3) →
      ((if c0 then 1 else 0) ||| (if c1 then 2 else 0) ||| (if c2 then 4 else 0) ||| (if c3 then 8 else 0)) ∈
        masksOfPop4 ((if c0 then 1 else 0) + (if c1 then 1 else 0) + (if c2 then 1 else 0) + (if c3 then 1 else 0)) := by
    decide
  have hGoal := hCheck b0 b1 b2 b3 (by simpa [b0, b1, b2, b3] using hLe3)
  simpa [b0, b1, b2, b3] using hGoal

lemma L1_walkColsFrom28_sound (z1 : ℕ) (hz1 : z1 < 28) (S : Finset (ZMod 28))
    (hSCard : S.card = 11) (h0S : (0 : ZMod 28) ∈ S) (hz1S : (z1 : ZMod 28) ∈ S) :
    ∀ (ks : List ℕ) (y mask v0 v1 : ℕ),
      y + ks.length = 7 →
      (∀ z : ZMod 28, z ∈ setOfMask28 mask ↔ (z ∈ S ∧ z.val % 7 < y)) →
      v0 < 2 ^ (11 * 28) → v1 < 2 ^ (11 * 28) →
      (∀ w : ZMod 28, lane11 w.val v0 =
        (((setOfMask28 mask).erase 0).powerset.filter (fun W => (∑ u ∈ W, u) = w)).card) →
      (∀ w : ZMod 28, lane11 w.val v1 =
        ((((setOfMask28 mask).erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).powerset.filter
          (fun W => (∑ u ∈ W, u) = w)).card) →
      (∀ i (hi : i < ks.length), ks[i] = (S.filter (fun z => z.val % 7 = y + i)).card ∧ ks[i] ≤ 3) →
      walkColsFrom28 z1 y ks mask v0 v1 = true →
      ∃ s0 ∈ S, ∃ r : ZMod 28,
        37 < (((S.erase s0).image (fun u => u - s0)).powerset.filter (fun W => (∑ u ∈ W, u) = r)).card
  | [], y, mask, v0, v1, hy7, hMaskS, hv0Lt, hv1Lt, hv0, hv1, _, hWalk => by
    simp only [List.length_nil, add_zero] at hy7
    have hEqS : setOfMask28 mask = S := by
      ext z; rw [hMaskS z]
      have hLt7 : z.val % 7 < 7 := Nat.mod_lt _ (by decide)
      simp [show z.val % 7 < y by omega]
    have hBnd0 : ∀ j < 28, lane11 j v0 ≤ 1024 := by
      intro j hj
      let rZ : ZMod 28 := (j : ZMod 28)
      have hrVal : rZ.val = j := by dsimp only [rZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj]
      rw [← hrVal, hv0 rZ, hEqS]
      calc ((S.erase 0).powerset.filter (fun W => (∑ u ∈ W, u) = rZ)).card
          ≤ (S.erase 0).powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ (S.erase 0).card := Finset.card_powerset _
        _ = 1024 := by rw [Finset.card_erase_of_mem h0S, hSCard]; decide
    have hBnd1 : ∀ j < 28, lane11 j v1 ≤ 1024 := by
      intro j hj
      let rZ : ZMod 28 := (j : ZMod 28)
      have hrVal : rZ.val = j := by dsimp only [rZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj]
      rw [← hrVal, hv1 rZ, hEqS]
      calc (((S.erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).powerset.filter
              (fun W => (∑ u ∈ W, u) = rZ)).card
          ≤ ((S.erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ ((S.erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).card := Finset.card_powerset _
        _ = 1024 := by
            rw [Finset.card_image_of_injective _ sub_left_injective, Finset.card_erase_of_mem hz1S, hSCard]; decide
    unfold walkColsFrom28 at hWalk
    simp only [Bool.or_eq_true] at hWalk
    rcases hWalk with (hV0 | hV1) | hMK
    · obtain ⟨rn, hrn, hGt⟩ := L1_anyGt37_sound hv0Lt hBnd0 hV0
      let rZ : ZMod 28 := (rn : ZMod 28)
      have hrVal : rZ.val = rn := by dsimp only [rZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrn]
      have hv0r := hv0 rZ
      rw [hEqS, hrVal] at hv0r
      have hImg0 : (S.erase 0).image (fun u : ZMod 28 => u - 0) = S.erase 0 := by ext u; simp
      exact ⟨0, h0S, rZ, by rw [hImg0, ← hv0r]; exact hGt⟩
    · obtain ⟨rn, hrn, hGt⟩ := L1_anyGt37_sound hv1Lt hBnd1 hV1
      let rZ : ZMod 28 := (rn : ZMod 28)
      have hrVal : rZ.val = rn := by dsimp only [rZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrn]
      have hv1r := hv1 rZ
      rw [hEqS, hrVal] at hv1r
      exact ⟨(z1 : ZMod 28), hz1S, rZ, by rw [← hv1r]; exact hGt⟩
    · have hEx : ∀ k ≤ 28, checkShiftsAux28 37 mask k = true →
          ∃ s0 < k, mask.testBit s0 = true ∧ anyGt37 (dpMaskShift28 mask s0) = true := by
        intro k hk; induction k with
        | zero => simp [checkShiftsAux28]
        | succ m ih =>
          unfold checkShiftsAux28; simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true]
          rintro (⟨hB, hA⟩ | hR)
          · exact ⟨m, by omega, hB, hA⟩
          · obtain ⟨s0, hs0, hB, hA⟩ := ih (by omega) hR; exact ⟨s0, by omega, hB, hA⟩
      obtain ⟨s0n, hs0Lt, hs0Bit, hAny⟩ := hEx 28 le_rfl hMK
      obtain ⟨hDpLt, hDp⟩ := L1_dpMaskShift28_eq_card mask s0n hs0Lt (hEqS ▸ hSCard) hs0Bit
      have hs0S : (s0n : ZMod 28) ∈ S := by rw [← hEqS, L1_mem_setOfMask28 hs0Lt]; exact hs0Bit
      have hBndDp : ∀ j < 28, lane11 j (dpMaskShift28 mask s0n) ≤ 1024 := by
        intro j hj
        let rZ : ZMod 28 := (j : ZMod 28)
        have hrVal : rZ.val = j := by dsimp only [rZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj]
        rw [← hrVal, hDp rZ, hEqS]
        calc (((S.erase (s0n : ZMod 28)).image (fun u => u - (s0n : ZMod 28))).powerset.filter
                (fun W => (∑ y ∈ W, y) = rZ)).card
            ≤ ((S.erase (s0n : ZMod 28)).image (fun u => u - (s0n : ZMod 28))).powerset.card := Finset.card_filter_le _ _
          _ = 2 ^ ((S.erase (s0n : ZMod 28)).image (fun u => u - (s0n : ZMod 28))).card := Finset.card_powerset _
          _ = 1024 := by
              rw [Finset.card_image_of_injective _ sub_left_injective, Finset.card_erase_of_mem hs0S, hSCard]; decide
      obtain ⟨rn, hrn, hGt⟩ := L1_anyGt37_sound hDpLt hBndDp hAny
      let rZ : ZMod 28 := (rn : ZMod 28)
      have hrVal : rZ.val = rn := by dsimp only [rZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrn]
      have hDpr := hDp rZ
      change lane11 rZ.val (dpMaskShift28 mask s0n) =
        ((((setOfMask28 mask).erase (s0n : ZMod 28)).image (fun u => u - (s0n : ZMod 28))).powerset.filter
          (fun W => (∑ y ∈ W, y) = rZ)).card at hDpr
      rw [hEqS, hrVal] at hDpr
      exact ⟨(s0n : ZMod 28), hs0S, rZ, by rw [← hDpr]; exact hGt⟩
  | ky :: ks, y, mask, v0, v1, hy7, hMaskS, hv0Lt, hv1Lt, hv0, hv1, hKs, hWalk => by
    have hSubS : setOfMask28 mask ⊆ S := fun z hz => (hMaskS z).mp hz |>.1
    have hBnd0 : ∀ j < 28, lane11 j v0 ≤ 1024 := by
      intro j hj
      let rZ : ZMod 28 := (j : ZMod 28)
      have hrVal : rZ.val = j := by dsimp only [rZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj]
      rw [← hrVal, hv0 rZ]
      calc (((setOfMask28 mask).erase 0).powerset.filter (fun W => (∑ u ∈ W, u) = rZ)).card
          ≤ ((setOfMask28 mask).erase 0).powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ ((setOfMask28 mask).erase 0).card := Finset.card_powerset _
        _ ≤ 2 ^ (S.erase 0).card := Nat.pow_le_pow_right (by decide) (Finset.card_le_card (Finset.erase_subset_erase 0 hSubS))
        _ = 1024 := by rw [Finset.card_erase_of_mem h0S, hSCard]; decide
    have hBnd1 : ∀ j < 28, lane11 j v1 ≤ 1024 := by
      intro j hj
      let rZ : ZMod 28 := (j : ZMod 28)
      have hrVal : rZ.val = j := by dsimp only [rZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj]
      rw [← hrVal, hv1 rZ]
      calc ((((setOfMask28 mask).erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).powerset.filter
              (fun W => (∑ u ∈ W, u) = rZ)).card
          ≤ (((setOfMask28 mask).erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ (((setOfMask28 mask).erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).card := Finset.card_powerset _
        _ ≤ 2 ^ (S.erase (z1 : ZMod 28)).card := by
            rw [Finset.card_image_of_injective _ sub_left_injective]
            exact Nat.pow_le_pow_right (by decide) (Finset.card_le_card (Finset.erase_subset_erase _ hSubS))
        _ = 1024 := by rw [Finset.card_erase_of_mem hz1S, hSCard]; decide
    unfold walkColsFrom28 at hWalk
    by_cases hEarly : (anyGt37 v0 || anyGt37 v1) = true
    · rw [Bool.or_eq_true] at hEarly
      rcases hEarly with hV0 | hV1
      · obtain ⟨rn, hrn, hGt⟩ := L1_anyGt37_sound hv0Lt hBnd0 hV0
        let rZ : ZMod 28 := (rn : ZMod 28)
        have hrVal : rZ.val = rn := by dsimp only [rZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrn]
        have hv0r := hv0 rZ; rw [hrVal] at hv0r
        have hMono : (((setOfMask28 mask).erase 0).powerset.filter (fun W => (∑ u ∈ W, u) = rZ)).card ≤
            ((S.erase 0).powerset.filter (fun W => (∑ u ∈ W, u) = rZ)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.powerset_mono.mpr (Finset.erase_subset_erase 0 hSubS)))
        have hImg0 : (S.erase 0).image (fun u : ZMod 28 => u - 0) = S.erase 0 := by ext u; simp
        exact ⟨0, h0S, rZ, by rw [hImg0]; omega⟩
      · obtain ⟨rn, hrn, hGt⟩ := L1_anyGt37_sound hv1Lt hBnd1 hV1
        let rZ : ZMod 28 := (rn : ZMod 28)
        have hrVal : rZ.val = rn := by dsimp only [rZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrn]
        have hv1r := hv1 rZ; rw [hrVal] at hv1r
        have hSubImg : ((setOfMask28 mask).erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28)) ⊆
            (S.erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28)) :=
          Finset.image_subset_image (Finset.erase_subset_erase _ hSubS)
        have hMono : ((((setOfMask28 mask).erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).powerset.filter
            (fun W => (∑ u ∈ W, u) = rZ)).card ≤
            (((S.erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).powerset.filter
              (fun W => (∑ u ∈ W, u) = rZ)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.powerset_mono.mpr hSubImg))
        exact ⟨(z1 : ZMod 28), hz1S, rZ, by omega⟩
    · have hEarlyF : (anyGt37 v0 || anyGt37 v1) = false := Bool.eq_false_iff.mpr hEarly
      simp only [hEarlyF, Bool.false_eq_true, ↓reduceIte] at hWalk
      have hyLt7 : y < 7 := by simp only [List.length_cons] at hy7; omega
      obtain ⟨hKyEq, hKyLe3⟩ := hKs 0 (by simp)
      simp only [List.getElem_cons_zero, add_zero] at hKyEq hKyLe3
      have hColMem : colMaskOfSet S y ∈ masksOfPop4 ky := by
        rw [hKyEq]; exact L1_colMaskOfSet_mem_masksOfPop4 S hyLt7 (hKyEq ▸ hKyLe3)
      have hNextWalk := List.all_eq_true.mp hWalk (colMaskOfSet S y) hColMem
      have hColEmpty : ∀ r < 4, mask.testBit ((8 * y + 21 * r) % 28) = false := by
        intro r hr
        by_contra hNe
        have hT : mask.testBit ((8 * y + 21 * r) % 28) = true := by cases hB : mask.testBit _ <;> simp [hB] at hNe ⊢
        have hInM : (((8 * y + 21 * r) % 28 : ℕ) : ZMod 28) ∈ setOfMask28 mask :=
          (L1_mem_setOfMask28 (Nat.mod_lt _ (by decide))).mpr hT
        have hLt := ((hMaskS _).mp hInM).2
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), (L1_crt28_props y hyLt7 r hr).1] at hLt
        omega
      have hColInS : ∀ r < 4, (colMaskOfSet S y).testBit r = true → (((8 * y + 21 * r) % 28 : ℕ) : ZMod 28) ∈ S :=
        fun r hr hB => (L1_colMaskOfSet_testBit S hr).mp hB
      obtain ⟨hNextM, hNextV0Lt, hNextV1Lt, hNextV0, hNextV1⟩ :=
        L1_pushColMask28_sound hz1 hyLt7 hSCard h0S hz1S hSubS hColInS hColEmpty hv0Lt hv1Lt hv0 hv1
      have hNextMaskS : ∀ z : ZMod 28,
          z ∈ setOfMask28 (pushColMask28 z1 y (colMaskOfSet S y) mask v0 v1).1 ↔
            (z ∈ S ∧ z.val % 7 < y + 1) := by
        intro z; rw [hNextM z, hMaskS z]
        constructor
        · rintro (⟨hzS, hzLt⟩ | ⟨hz7, hzB⟩)
          · exact ⟨hzS, by omega⟩
          · have hzMem := (L1_colMaskOfSet_testBit S (Nat.mod_lt z.val (by decide))).mp hzB
            have hEqZ : (((8 * y + 21 * (z.val % 4)) % 28 : ℕ) : ZMod 28) = z := by
              apply ZMod.val_injective 28
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
              have hP := L1_crt28_props y hyLt7 (z.val % 4) (Nat.mod_lt _ (by decide))
              have hT : ∀ a < 28, ∀ b < 28, a % 7 = b % 7 → a % 4 = b % 4 → a = b := by decide
              exact hT _ (Nat.mod_lt _ (by decide)) z.val (ZMod.val_lt z) (hP.1.trans hz7.symm) hP.2
            exact ⟨hEqZ ▸ hzMem, by omega⟩
        · rintro ⟨hzS, hzLt⟩
          by_cases hLtY : z.val % 7 < y
          · exact Or.inl ⟨hzS, hLtY⟩
          · have hz7 : z.val % 7 = y := by omega
            have hEqZ : (((8 * y + 21 * (z.val % 4)) % 28 : ℕ) : ZMod 28) = z := by
              apply ZMod.val_injective 28
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
              have hP := L1_crt28_props y hyLt7 (z.val % 4) (Nat.mod_lt _ (by decide))
              have hT : ∀ a < 28, ∀ b < 28, a % 7 = b % 7 → a % 4 = b % 4 → a = b := by decide
              exact hT _ (Nat.mod_lt _ (by decide)) z.val (ZMod.val_lt z) (hP.1.trans hz7.symm) hP.2
            exact Or.inr ⟨hz7, (L1_colMaskOfSet_testBit S (Nat.mod_lt z.val (by decide))).mpr (hEqZ.symm ▸ hzS)⟩
      exact L1_walkColsFrom28_sound z1 hz1 S hSCard h0S hz1S ks (y + 1) _ _ _
        (by simp only [List.length_cons] at hy7; omega) hNextMaskS hNextV0Lt hNextV1Lt hNextV0 hNextV1
        (fun i hi => by
          have h := hKs (i + 1) (by simp only [List.length_cons]; omega)
          simpa [show y + (i + 1) = y + 1 + i by omega] using h)
        hNextWalk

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
      rw [← hMapBack]; exact L2_multiset_sub_sum a0 M
    have hA' : (∑ z ∈ A.map (translateZeroEmb a0), z) = (∑ x ∈ A, x) - (A.card : ZMod N) * a0 := by
      rw [← L2_finset_val_sum (A.map (translateZeroEmb a0)), ← L2_finset_val_sum A]
      change (A.val.map (fun y => y - a0)).sum = A.val.sum - (A.card : ZMod N) * a0
      rw [L2_multiset_sub_sum, Finset.card_def]
    rw [hM', hA', hCard, hValid.1] at hSum'; linear_combination hSum'
  rw [← hMapBack, hValid.2 M hSupp hCard hSum]; rfl

lemma L2_powerset_inj {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A) :
    Set.InjOn (fun W : Finset (ZMod N) => ∑ x ∈ W, x) ↑((A.erase 0).powerset) := by
  intro W1 hW1 W2 hW2 hSumEq
  have hSub1 : W1 ⊆ A.erase 0 := Finset.mem_powerset.mp hW1
  have hSub2 : W2 ⊆ A.erase 0 := Finset.mem_powerset.mp hW2
  by_contra hNe
  have hAsym : ∀ (U V : Finset (ZMod N)),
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
        · rw [Multiset.count_eq_one_of_mem V.nodup hxV,
              Multiset.count_eq_zero.mpr (fun h => (Finset.mem_sdiff.mp h).2 hxV)]
        · rw [Multiset.count_eq_zero.mpr hxV,
              Multiset.count_eq_one_of_mem (A \ V).nodup (Finset.mem_sdiff.mpr ⟨hxA, hxV⟩)]
      · rw [Multiset.count_eq_zero.mpr hxA,
          Multiset.count_eq_zero.mpr (fun h => hxA (hV_A h)),
          Multiset.count_eq_zero.mpr (fun h => hxA (Finset.mem_sdiff.mp h).1)]
    have hSum : M.sum = ∑ x ∈ A, x := by
      rw [← L2_finset_val_sum A, hValA]
      dsimp only [M]
      simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add]
      rw [L2_finset_val_sum U, L2_finset_val_sum V, hEqUV]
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

lemma L2_fiber28_in_1036_card (r : Fin 28) :
    ((Finset.univ : Finset (ZMod 1036)).filter (fun z => z.val % 28 = r.val)).card = 37 := by
  let f : Fin 37 → ZMod 1036 := fun k => ((28 * k.val + r.val : ℕ) : ZMod 1036)
  have hfInj : Function.Injective f := by
    intro k1 k2 hEq; have hV := congrArg ZMod.val hEq
    have h1 : 28 * k1.val + r.val < 1036 := by omega
    have h2 : 28 * k2.val + r.val < 1036 := by omega
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hV
    exact Fin.ext (by omega)
  have hImg : (Finset.univ : Finset (Fin 37)).image f =
      (Finset.univ : Finset (ZMod 1036)).filter (fun z => z.val % 28 = r.val) := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨k, rfl⟩
      have h1 : 28 * k.val + r.val < 1036 := by omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1]; have := r.isLt; omega
    · intro hMod; have hzLt := ZMod.val_lt z
      refine ⟨⟨z.val / 28, by omega⟩, ZMod.val_injective 1036 ?_⟩
      have h1 : 28 * (z.val / 28) + r.val < 1036 := by omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1]; omega
  rw [← hImg, Finset.card_image_of_injective _ hfInj, Finset.card_fin]

lemma L2_nat_mod1036_cast28 (m : ℕ) : (((m % 1036 : ℕ) : ZMod 28)) = (m : ZMod 28) := by
  have hDM : (m : ZMod 28) = (((1036 * (m / 1036) + m % 1036 : ℕ) : ZMod 28)) := by
    rw [Nat.div_add_mod]
  rw [hDM]; push_cast; rw [show (1036 : ZMod 28) = 0 by decide, zero_mul, zero_add]

lemma L2_pi28_sub (x a0 : ZMod 1036) :
    (((translateZeroEmb a0 x).val : ℕ) : ZMod 28) =
      ((x.val : ℕ) : ZMod 28) - ((a0.val : ℕ) : ZMod 28) := by
  have hAdd : a0 + translateZeroEmb a0 x = x := by
    simp only [translateZeroEmb, Function.Embedding.coeFn_mk]; ring
  have hVal : x.val = (a0.val + (translateZeroEmb a0 x).val) % 1036 := by
    conv_lhs => rw [← hAdd]
    exact ZMod.val_add a0 (translateZeroEmb a0 x)
  have hCast : ((x.val : ℕ) : ZMod 28) =
      ((a0.val : ℕ) : ZMod 28) + (((translateZeroEmb a0 x).val : ℕ) : ZMod 28) := by
    rw [hVal, L2_nat_mod1036_cast28]; push_cast; rfl
  linear_combination -hCast

lemma L2_pi28_sum {S : Finset (ZMod 1036)} :
    ((((∑ z ∈ S, z).val : ℕ) : ZMod 28)) = ∑ z ∈ S, ((z.val : ℕ) : ZMod 28) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ZMod.val_add, L2_nat_mod1036_cast28]
    push_cast; rw [ih]

lemma L2_pi28_inj_and_all28_fiber_bound {A : Finset (ZMod 1036)} (hValid : ValidFonSet 1036 11 A) :
    let π28 : ZMod 1036 → ZMod 28 := fun x => ((x.val : ℕ) : ZMod 28)
    Set.InjOn π28 ↑A ∧
    ∀ s0 ∈ A.image π28, ∀ r : ZMod 28,
      (((((A.image π28).erase s0).image (fun u => u - s0)).powerset).filter
        (fun W => (∑ y ∈ W, y) = r)).card ≤ 37 := by
  intro π28
  have hInj : Set.InjOn π28 ↑A := by
    intro x hx y hy hPiEq
    by_contra hxy
    obtain ⟨h0', hVal'⟩ := L2_translate_zero hValid hy
    set B' := (A.map (translateZeroEmb y)).erase 0
    have hB'Card : B'.card = 10 := by rw [Finset.card_erase_of_mem h0', hVal'.1]
    let b0 : ZMod 1036 := translateZeroEmb y x
    have hb0B' : b0 ∈ B' :=
      Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hxy, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
    have hb0Mod0 : b0.val % 28 = 0 := by
      have hPi0 : π28 b0 = 0 := by
        dsimp only [π28, b0]; rw [L2_pi28_sub]; exact sub_eq_zero.mpr hPiEq
      have hV0 := congrArg ZMod.val hPi0
      dsimp only [π28] at hV0; rw [ZMod.val_natCast, ZMod.val_zero] at hV0; exact hV0
    set B_out := B'.erase b0
    have hOutCard : B_out.card = 9 := by rw [Finset.card_erase_of_mem hb0B', hB'Card]
    let φ : Finset (ZMod 1036) → Fin 28 := fun U => ⟨(∑ u ∈ U, u).val % 28, Nat.mod_lt _ (by decide)⟩
    have hSum512 : (∑ r : Fin 28, (B_out.powerset.filter (fun U => φ U = r)).card) = 512 := by
      have hOne : ∀ U ∈ B_out.powerset, (∑ r : Fin 28, if φ U = r then (1 : ℕ) else 0) = 1 := by
        intro U _; rw [← Finset.card_filter]
        have hS : Finset.univ.filter (fun r : Fin 28 => φ U = r) = {φ U} := by ext r; simp [eq_comm]
        rw [hS, Finset.card_singleton]
      calc (∑ r : Fin 28, (B_out.powerset.filter (fun U => φ U = r)).card)
          = ∑ r : Fin 28, ∑ U ∈ B_out.powerset, (if φ U = r then (1 : ℕ) else 0) :=
              Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
        _ = ∑ U ∈ B_out.powerset, ∑ r : Fin 28, (if φ U = r then (1 : ℕ) else 0) := Finset.sum_comm
        _ = ∑ _U ∈ B_out.powerset, (1 : ℕ) := Finset.sum_congr rfl hOne
        _ = B_out.powerset.card := by simp
        _ = 512 := by rw [Finset.card_powerset, hOutCard]; decide
    have hEx19 : ∃ r : Fin 28, 19 ≤ (B_out.powerset.filter (fun U => φ U = r)).card := by
      by_contra hNone
      have hLe18 : ∀ r : Fin 28, (B_out.powerset.filter (fun U => φ U = r)).card ≤ 18 := by
        intro r; have : ¬(19 ≤ _) := fun h => hNone ⟨r, h⟩; omega
      have hTot : (∑ r : Fin 28, (B_out.powerset.filter (fun U => φ U = r)).card) ≤ 504 := by
        calc _ ≤ ∑ _r : Fin 28, 18 := Finset.sum_le_sum (fun r _ => hLe18 r)
          _ = 504 := by decide
      omega
    obtain ⟨rStar, hr19⟩ := hEx19
    set P_out := B_out.powerset.filter (fun U => φ U = rStar)
    let comb : Finset (ZMod 1036) × Bool → ZMod 1036 :=
      fun p => if p.2 then b0 + ∑ u ∈ p.1, u else ∑ u ∈ p.1, u
    have hCombInj : Set.InjOn comb ↑(P_out ×ˢ (Finset.univ : Finset Bool)) := by
      intro p1 hp1 p2 hp2 hEq
      have h1Sub : p1.1 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).1
      have h2Sub : p2.1 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1
      have hb0Not1 : b0 ∉ p1.1 := fun h => (Finset.mem_erase.mp (h1Sub h)).1 rfl
      have hb0Not2 : b0 ∉ p2.1 := fun h => (Finset.mem_erase.mp (h2Sub h)).1 rfl
      let S1 : Finset (ZMod 1036) := if p1.2 then insert b0 p1.1 else p1.1
      let S2 : Finset (ZMod 1036) := if p2.2 then insert b0 p2.1 else p2.1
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
      have hSEq : S1 = S2 := L2_powerset_inj hVal' h0' hS1B' hS2B' (by dsimp only; rw [hSumS1, hSumS2, hEq])
      have hBoolEq : p1.2 = p2.2 := by
        have hMemEq : (b0 ∈ S1) ↔ (b0 ∈ S2) := by rw [hSEq]
        cases hB1 : p1.2 <;> cases hB2 : p2.2 <;> simp [S1, S2, hB1, hB2, hb0Not1, hb0Not2] at hMemEq ⊢
      have hSetEq : p1.1 = p2.1 := by
        have hEr := congrArg (fun T : Finset (ZMod 1036) => T.erase b0) hSEq
        cases hB1 : p1.2 <;> simp [S1, S2, hB1, hBoolEq ▸ hB1, Finset.erase_insert hb0Not1,
          Finset.erase_insert hb0Not2, Finset.erase_eq_of_notMem hb0Not1,
          Finset.erase_eq_of_notMem hb0Not2] at hEr <;> exact hEr
      exact Prod.ext hSetEq hBoolEq
    have hCombImg : (P_out ×ˢ (Finset.univ : Finset Bool)).image comb ⊆
        (Finset.univ : Finset (ZMod 1036)).filter (fun z => z.val % 28 = rStar.val) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨U, b⟩, hUb, rfl⟩
      have hUMod : (∑ u ∈ U, u).val % 28 = rStar.val :=
        Fin.ext_iff.mp (Finset.mem_filter.mp (Finset.mem_product.mp hUb).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [comb]; split_ifs
      · rw [ZMod.val_add, Nat.mod_mod_of_dvd _ ⟨37, by decide⟩, Nat.add_mod, hb0Mod0, hUMod,
          zero_add, Nat.mod_eq_of_lt rStar.isLt]
      · exact hUMod
    have h38Le37 := Finset.card_le_card hCombImg
    rw [Finset.card_image_of_injOn hCombInj, Finset.card_product,
      show (Finset.univ : Finset Bool).card = 2 by decide, L2_fiber28_in_1036_card rStar] at h38Le37
    omega
  refine ⟨hInj, ?_⟩
  intro s0 hs0 r
  rcases Finset.mem_image.mp hs0 with ⟨a0, ha0A, rfl⟩
  obtain ⟨h0', hVal'⟩ := L2_translate_zero hValid ha0A
  set B' := (A.map (translateZeroEmb a0)).erase 0
  set S := A.image π28
  have hInjB' : Set.InjOn π28 ↑B' := by
    intro z1 hz1 z2 hz2 hEq
    rcases Finset.mem_map.mp (Finset.mem_of_mem_erase hz1) with ⟨x1, hx1, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_of_mem_erase hz2) with ⟨x2, hx2, rfl⟩
    dsimp only [π28] at hEq; rw [L2_pi28_sub, L2_pi28_sub] at hEq
    have hxEq : π28 x1 = π28 x2 := by dsimp only [π28]; linear_combination hEq
    rw [hInj hx1 hx2 hxEq]
  have hImgB' : B'.image π28 = (S.erase (π28 a0)).image (fun u => u - π28 a0) := by
    ext v; simp only [B', S, Finset.mem_image, Finset.mem_erase, Finset.mem_map,
      translateZeroEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨z, ⟨hz0, x, hxA, rfl⟩, rfl⟩
      have hxa0 : x ≠ a0 := fun h => hz0 (sub_eq_zero.mpr h)
      exact ⟨π28 x, ⟨fun h => hxa0 (hInj hxA ha0A h), x, hxA, rfl⟩, (L2_pi28_sub x a0).symm⟩
    · rintro ⟨u, ⟨huNe, x, hxA, rfl⟩, rfl⟩
      exact ⟨x - a0, ⟨sub_ne_zero.mpr (fun h => huNe (h ▸ rfl)), x, hxA, rfl⟩, L2_pi28_sub x a0⟩
  let liftSum : Finset (ZMod 28) → ZMod 1036 :=
    fun W => ∑ z ∈ B'.filter (fun z => π28 z ∈ W), z
  set Zr := (((S.erase (π28 a0)).image (fun u => u - π28 a0)).powerset).filter
    (fun W => (∑ y ∈ W, y) = r)
  have hPre : ∀ W ∈ Zr, (B'.filter (fun z => π28 z ∈ W)).image π28 = W := by
    intro W hW
    have hWSub : W ⊆ B'.image π28 := by
      rw [hImgB']; exact Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1
    ext v; simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨_, h⟩, rfl⟩; exact h
    · intro hvW; rcases Finset.mem_image.mp (hWSub hvW) with ⟨z, hzB', hzEq⟩
      exact ⟨z, ⟨hzB', hzEq.symm ▸ hvW⟩, hzEq⟩
  have hLiftInj : Set.InjOn liftSum ↑Zr := by
    intro W1 h1 W2 h2 hSE
    have hEqSet := L2_powerset_inj hVal' h0'
      (Finset.mem_powerset.mpr (Finset.filter_subset _ B'))
      (Finset.mem_powerset.mpr (Finset.filter_subset _ B')) hSE
    rw [← hPre W1 h1, ← hPre W2 h2, hEqSet]
  have hLiftImg : Zr.image liftSum ⊆
      (Finset.univ : Finset (ZMod 1036)).filter (fun z => z.val % 28 = r.val) := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨W, hW, rfl⟩
    have hWSumR : (∑ y ∈ W, y) = r := (Finset.mem_filter.mp hW).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hCastR : π28 (liftSum W) = r := by
      dsimp only [π28, liftSum]; rw [L2_pi28_sum]
      have hIS : (∑ y ∈ W, y) = ∑ z ∈ B'.filter (fun z => π28 z ∈ W), π28 z := by
        conv_lhs => rw [← hPre W hW]
        exact Finset.sum_image (fun z1 h1 z2 h2 h =>
          hInjB' (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 h)
      dsimp only [π28] at hIS; rw [← hIS, hWSumR]
    have hVR := congrArg ZMod.val hCastR
    dsimp only [π28] at hVR; rw [ZMod.val_natCast] at hVR; exact hVR
  have hLe37 := Finset.card_le_card hLiftImg
  rw [Finset.card_image_of_injOn hLiftInj, L2_fiber28_in_1036_card ⟨r.val, ZMod.val_lt r⟩] at hLe37
  exact hLe37

lemma L2_c7_le_3_of_all28 {S : Finset (ZMod 28)} (hCard : S.card = 11)
    (hAll37 : ∀ s0 ∈ S, ∀ r : ZMod 28,
      ((((S.erase s0).image (fun u => u - s0)).powerset).filter (fun W => (∑ y ∈ W, y) = r)).card ≤ 37)
    (y : ℕ) (hy : y < 7) :
    (S.filter (fun z => z.val % 7 = y)).card ≤ 3 := by
  by_contra hGt3
  set Col := S.filter (fun z => z.val % 7 = y)
  have hColLe4 : Col.card ≤ 4 := by
    have hSub : Col ⊆ (Finset.univ : Finset (ZMod 28)).filter (fun z => z.val % 7 = y) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have h4 : ((Finset.univ : Finset (ZMod 28)).filter (fun z => z.val % 7 = y)).card = 4 := by
      interval_cases y <;> decide
    exact (Finset.card_le_card hSub).trans (le_of_eq h4)
  have hCol4 : Col.card = 4 := by omega
  obtain ⟨s0, hs0Col⟩ := Finset.card_pos.mp (by omega : 0 < Col.card)
  rcases Finset.mem_filter.mp hs0Col with ⟨hs0S, hs0y⟩
  set B := (S.erase s0).image (fun u => u - s0)
  have hBCard : B.card = 10 := by
    rw [Finset.card_image_of_injective _ sub_left_injective, Finset.card_erase_of_mem hs0S, hCard]
  set B_in : Finset (ZMod 28) := (Col.erase s0).image (fun u => u - s0)
  have hBinCard : B_in.card = 3 := by
    rw [Finset.card_image_of_injective _ sub_left_injective, Finset.card_erase_of_mem hs0Col, hCol4]
  have hBinSubB : B_in ⊆ B := Finset.image_subset_image (Finset.erase_subset_erase s0 (Finset.filter_subset _ S))
  have hBinMod7 : ∀ b ∈ B_in, b.val % 7 = 0 := by
    intro b hb; rcases Finset.mem_image.mp hb with ⟨u, huEr, rfl⟩
    have huY : u.val % 7 = y := (Finset.mem_filter.mp (Finset.mem_of_mem_erase huEr)).2
    have hSame : u.val % 7 = s0.val % 7 := huY.trans hs0y.symm
    have hL : ∀ a c : ZMod 28, a.val % 7 = c.val % 7 → (a - c).val % 7 = 0 := by decide
    exact hL u s0 hSame
  set B_out := B \ B_in
  have hOutCard : B_out.card = 7 := by
    have hU : B_in.card + B_out.card = B.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBinSubB]
    omega
  let φ7 : Finset (ZMod 28) → Fin 7 := fun U => ⟨(∑ u ∈ U, u).val % 7, Nat.mod_lt _ (by decide)⟩
  have hSum128 : (∑ c : Fin 7, (B_out.powerset.filter (fun U => φ7 U = c)).card) = 128 := by
    have hOne : ∀ U ∈ B_out.powerset, (∑ c : Fin 7, if φ7 U = c then (1 : ℕ) else 0) = 1 := by
      intro U _; rw [← Finset.card_filter]
      have hS : Finset.univ.filter (fun c : Fin 7 => φ7 U = c) = {φ7 U} := by ext c; simp [eq_comm]
      rw [hS, Finset.card_singleton]
    calc (∑ c : Fin 7, (B_out.powerset.filter (fun U => φ7 U = c)).card)
        = ∑ c : Fin 7, ∑ U ∈ B_out.powerset, (if φ7 U = c then (1 : ℕ) else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
      _ = ∑ U ∈ B_out.powerset, ∑ c : Fin 7, (if φ7 U = c then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ _U ∈ B_out.powerset, (1 : ℕ) := Finset.sum_congr rfl hOne
      _ = B_out.powerset.card := by simp
      _ = 128 := by rw [Finset.card_powerset, hOutCard]; decide
  have hEx19 : ∃ c : Fin 7, 19 ≤ (B_out.powerset.filter (fun U => φ7 U = c)).card := by
    by_contra hNone
    have hLe18 : ∀ c : Fin 7, (B_out.powerset.filter (fun U => φ7 U = c)).card ≤ 18 := by
      intro c; have : ¬(19 ≤ _) := fun h => hNone ⟨c, h⟩; omega
    have hTot : (∑ c : Fin 7, (B_out.powerset.filter (fun U => φ7 U = c)).card) ≤ 126 := by
      calc _ ≤ ∑ _c : Fin 7, 18 := Finset.sum_le_sum (fun c _ => hLe18 c)
        _ = 126 := by decide
    omega
  obtain ⟨cStar, hc19⟩ := hEx19
  set P_out := B_out.powerset.filter (fun U => φ7 U = cStar)
  let mkW : Finset (ZMod 28) × Finset (ZMod 28) → Finset (ZMod 28) := fun p => p.1 ∪ p.2
  have hMkInj : Set.InjOn mkW ↑(P_out ×ˢ B_in.powerset) := by
    intro p1 hp1 p2 hp2 hEq
    dsimp only [mkW] at hEq
    have h1o : p1.1 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).1
    have h1i : p1.2 ⊆ B_in  := Finset.mem_powerset.mp (Finset.mem_product.mp hp1).2
    have h2o : p2.1 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1
    have h2i : p2.2 ⊆ B_in  := Finset.mem_powerset.mp (Finset.mem_product.mp hp2).2
    have hD1 : Disjoint p1.1 B_in := Finset.disjoint_sdiff.symm.mono_left h1o
    have hD2 : Disjoint p2.1 B_in := Finset.disjoint_sdiff.symm.mono_left h2o
    have hEq1 : p1.1 = p2.1 := by
      ext x; constructor
      · intro hx; have hxIn : x ∈ p2.1 ∪ p2.2 := hEq ▸ Finset.mem_union_left p1.2 hx
        exact (Finset.mem_union.mp hxIn).resolve_right (fun h2 => Finset.disjoint_left.mp hD1 hx (h2i h2))
      · intro hx; have hxIn : x ∈ p1.1 ∪ p1.2 := hEq.symm ▸ Finset.mem_union_left p2.2 hx
        exact (Finset.mem_union.mp hxIn).resolve_right (fun h1 => Finset.disjoint_left.mp hD2 hx (h1i h1))
    have hEq2 : p1.2 = p2.2 := by
      ext x; constructor
      · intro hx; have hxIn : x ∈ p2.1 ∪ p2.2 := hEq ▸ Finset.mem_union_right p1.1 hx
        exact (Finset.mem_union.mp hxIn).resolve_left (fun h2 => Finset.disjoint_right.mp hD2 (h1i hx) h2)
      · intro hx; have hxIn : x ∈ p1.1 ∪ p1.2 := hEq.symm ▸ Finset.mem_union_right p2.1 hx
        exact (Finset.mem_union.mp hxIn).resolve_left (fun h1 => Finset.disjoint_right.mp hD1 (h2i hx) h1)
    exact Prod.ext hEq1 hEq2
  set C4 : Finset (ZMod 28) := (Finset.univ : Finset (ZMod 28)).filter (fun r => r.val % 7 = cStar.val)
  have hC4Card : C4.card = 4 := by
    have h4 : ∀ c : Fin 7, ((Finset.univ : Finset (ZMod 28)).filter (fun r => r.val % 7 = c.val)).card = 4 := by decide
    exact h4 cStar
  have hSubMod7 : ∀ T : Finset (ZMod 28), T ⊆ B_in → (∑ v ∈ T, v).val % 7 = 0 := by
    intro T; induction T using Finset.cons_induction with
    | empty => intro _; simp
    | cons a s _ ih =>
      intro hSub
      rw [Finset.sum_cons, ZMod.val_add, Nat.mod_mod_of_dvd _ ⟨4, by decide⟩]
      have ha7 := hBinMod7 a (hSub (Finset.mem_cons_self a s))
      have hs7 := ih (fun x hx => hSub (Finset.mem_cons_of_mem hx))
      omega
  set AllC4 := B.powerset.filter (fun W => (∑ x ∈ W, x) ∈ C4)
  have hImgSub : (P_out ×ˢ B_in.powerset).image mkW ⊆ AllC4 := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨⟨U, V⟩, hUV, rfl⟩
    have hUOut : U ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hUV).1).1
    have hVIn  : V ⊆ B_in  := Finset.mem_powerset.mp (Finset.mem_product.mp hUV).2
    have hUM7  : (∑ u ∈ U, u).val % 7 = cStar.val := Fin.ext_iff.mp (Finset.mem_filter.mp (Finset.mem_product.mp hUV).1).2
    have hVM7  : (∑ v ∈ V, v).val % 7 = 0 := hSubMod7 V hVIn
    have hDisjUV : Disjoint U V := (Finset.disjoint_sdiff.symm.mono_left hUOut).mono_right hVIn
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset (hUOut.trans Finset.sdiff_subset) (hVIn.trans hBinSubB)), ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.sum_union hDisjUV, ZMod.val_add, Nat.mod_mod_of_dvd _ ⟨4, by decide⟩]
    have hcLt := cStar.isLt; omega
  have h152Le : 152 ≤ AllC4.card := by
    have hC := Finset.card_le_card hImgSub
    rw [Finset.card_image_of_injOn hMkInj, Finset.card_product, Finset.card_powerset, hBinCard] at hC
    omega
  have hLe148 : AllC4.card ≤ 148 := by
    have hSumEq : AllC4.card = ∑ r ∈ C4, (B.powerset.filter (fun W => (∑ x ∈ W, x) = r)).card := by
      have hOne : ∀ W ∈ AllC4, (∑ r ∈ C4, if (∑ x ∈ W, x) = r then (1 : ℕ) else 0) = 1 := by
        intro W hW
        have hMem : (∑ x ∈ W, x) ∈ C4 := (Finset.mem_filter.mp hW).2
        rw [← Finset.card_filter]
        have hS : C4.filter (fun r => (∑ x ∈ W, x) = r) = {∑ x ∈ W, x} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨h ▸ hMem, h.symm⟩⟩
        rw [hS, Finset.card_singleton]
      have hFiberEq : ∀ r ∈ C4, (AllC4.filter (fun W => (∑ x ∈ W, x) = r)).card =
          (B.powerset.filter (fun W => (∑ x ∈ W, x) = r)).card := by
        intro r hr; congr 1; ext W
        simp only [AllC4, Finset.mem_filter]
        exact ⟨fun ⟨⟨hP, _⟩, hR⟩ => ⟨hP, hR⟩, fun ⟨hP, hR⟩ => ⟨⟨hP, hR ▸ hr⟩, hR⟩⟩
      calc AllC4.card
          = ∑ _W ∈ AllC4, (1 : ℕ) := by simp
        _ = ∑ W ∈ AllC4, ∑ r ∈ C4, (if (∑ x ∈ W, x) = r then (1 : ℕ) else 0) := (Finset.sum_congr rfl hOne).symm
        _ = ∑ r ∈ C4, ∑ W ∈ AllC4, (if (∑ x ∈ W, x) = r then (1 : ℕ) else 0) := Finset.sum_comm
        _ = ∑ r ∈ C4, (AllC4.filter (fun W => (∑ x ∈ W, x) = r)).card :=
            Finset.sum_congr rfl (fun _ _ => (Finset.card_filter _ _).symm)
        _ = ∑ r ∈ C4, (B.powerset.filter (fun W => (∑ x ∈ W, x) = r)).card := Finset.sum_congr rfl hFiberEq
    rw [hSumEq]
    calc (∑ r ∈ C4, (B.powerset.filter (fun W => (∑ x ∈ W, x) = r)).card)
        ≤ ∑ _r ∈ C4, 37 := Finset.sum_le_sum (fun r _ => hAll37 s0 hs0S r)
      _ = 148 := by rw [Finset.sum_const, smul_eq_mul, hC4Card]
  omega

/-- Explicit CRT lift of `(a, b) ∈ agl7Pairs` to `(u, v, t)` on `ZMod 28` (`u * v = 1`, zero `∃` search!). -/
def invMod7 : ℕ → ℕ
  | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 6 | _ => 1

def crtU7 (a : ℕ) : ZMod 28 := (((8 * invMod7 a + 21) % 28 : ℕ) : ZMod 28)
def crtV7 (a : ℕ) : ZMod 28 := (((8 * a + 21) % 28 : ℕ) : ZMod 28)
def crtT7 (a b : ℕ) : ZMod 28 := (((8 * ((invMod7 a * (7 - b % 7)) % 7)) % 28 : ℕ) : ZMod 28)

lemma L3_lift_agl7_to_zmod28 (ab : ℕ × ℕ) (hab : ab ∈ agl7Pairs) :
    ∃ (u t : ZMod 28), IsUnit u ∧
      ∀ (x : ZMod 28) (y : ℕ), y < 7 →
        ((u * x + t).val % 7 = y ↔ x.val % 7 = (ab.1 * y + ab.2) % 7) := by
  have hInv : ∀ p ∈ agl7Pairs, crtU7 p.1 * crtV7 p.1 = 1 ∧ crtV7 p.1 * crtU7 p.1 = 1 := by decide
  have hMap : ∀ p ∈ agl7Pairs, ∀ (x : ZMod 28) (y : Fin 7),
      ((crtU7 p.1 * x + crtT7 p.1 p.2).val % 7 = y.val ↔ x.val % 7 = (p.1 * y.val + p.2) % 7) := by
    decide
  obtain ⟨hUV, hVU⟩ := hInv ab hab
  exact ⟨crtU7 ab.1, crtT7 ab.1 ab.2, ⟨⟨crtU7 ab.1, crtV7 ab.1, hUV, hVU⟩, rfl⟩,
    fun x y hy => hMap ab hab x ⟨y, hy⟩⟩

def crtU4 (a4 : ℕ) : ZMod 28 := if a4 = 1 then 1 else 15
def crtT4 (b4 : ℕ) : ZMod 28 := (((21 * b4) % 28 : ℕ) : ZMod 28)

lemma L3_lift_agl4_to_zmod28 (a4 : ℕ) (ha4 : a4 ∈ ([1, 3] : List ℕ)) (b4 : ℕ) (hb4 : b4 < 4) :
    ∃ (u t : ZMod 28), IsUnit u ∧
      (∀ x : ZMod 28, (u * x + t).val % 7 = x.val % 7) ∧
      (∀ x : ZMod 28, (u * x + t).val % 4 = (a4 * (x.val % 4) + b4) % 4) := by
  have hInv : ∀ a ∈ ([1, 3] : List ℕ), crtU4 a * crtU4 a = 1 := by decide
  have hMap : ∀ a ∈ ([1, 3] : List ℕ), ∀ b : Fin 4, ∀ x : ZMod 28,
      (crtU4 a * x + crtT4 b.val).val % 7 = x.val % 7 ∧
      (crtU4 a * x + crtT4 b.val).val % 4 = (a * (x.val % 4) + b.val) % 4 := by
    decide
  have hSq := hInv a4 ha4
  refine ⟨crtU4 a4, crtT4 b4, ⟨⟨crtU4 a4, crtU4 a4, hSq, hSq⟩, rfl⟩,
    fun x => (hMap a4 ha4 ⟨b4, hb4⟩ x).1, fun x => (hMap a4 ha4 ⟨b4, hb4⟩ x).2⟩

lemma L3_unit28_inv (u : ZMod 28) (hu : IsUnit u) :
    ∃ v : ZMod 28, v * u = 1 ∧ u * v = 1 := by
  revert u hu; decide

lemma L3_mem_genComps7 :
    ∀ (len rem : ℕ) (l : List ℕ),
      l.length = len → (∀ c ∈ l, c ≤ 3) → l.sum = rem → l ∈ genComps7 len rem
  | 0, rem, l, hLen, _, hSum => by
    cases l with
    | nil => simp at hSum; subst hSum; simp [genComps7]
    | cons _ _ => simp at hLen
  | len + 1, rem, l, hLen, hLe3, hSum => by
    cases l with
    | nil => simp at hLen
    | cons c cs =>
      simp only [List.length_cons, List.sum_cons] at hLen hSum
      have hcLe3 : c ≤ 3 := hLe3 c (by simp)
      have hcLeRem : c ≤ rem := by omega
      have hcMin : c < Nat.min rem 3 + 1 := by
        simp only [Nat.min_def]; split_ifs <;> omega
      unfold genComps7
      rw [List.mem_flatMap]
      refine ⟨c, List.mem_range.mpr hcMin, List.mem_map.mpr ⟨cs, ?_, rfl⟩⟩
      exact L3_mem_genComps7 len (rem - c) cs (by omega)
        (fun x hx => hLe3 x (List.mem_cons_of_mem c hx)) (by omega)

lemma L3_list_sum_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ y ∈ Finset.range n, f y := by
  induction n with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

end AlgebraicSoundness1036

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet` and this exact theorem signature! -/
theorem n1036_mod28_all_fiber_impossible :
    ¬ ∃ A : Finset (ZMod 1036), ValidFonSet 1036 11 A := by
  rintro ⟨A, hValid⟩
  let π28 : ZMod 1036 → ZMod 28 := fun x => ((x.val : ℕ) : ZMod 28)
  obtain ⟨hInjPi, hAll37⟩ := L2_pi28_inj_and_all28_fiber_bound hValid
  set S0 : Finset (ZMod 28) := A.image π28
  have hS0Card : S0.card = 11 := by rw [Finset.card_image_of_injOn hInjPi, hValid.1]
  have hAffInv37 : ∀ (T : Finset (ZMod 28)) (u t : ZMod 28), IsUnit u →
      (∀ s0 ∈ T, ∀ r : ZMod 28,
        ((((T.erase s0).image (fun x => x - s0)).powerset).filter (fun W => (∑ y ∈ W, y) = r)).card ≤ 37) →
      ∀ s0' ∈ T.image (fun x => u * x + t), ∀ r' : ZMod 28,
        (((((T.image (fun x => u * x + t)).erase s0').image (fun x => x - s0')).powerset).filter
          (fun W => (∑ y ∈ W, y) = r')).card ≤ 37 := by
    intro T u t hu hT37 s0' hs0' r'
    obtain ⟨v, hvu, huv⟩ := L3_unit28_inv u hu
    have hAffInj : Function.Injective (fun x : ZMod 28 => u * x + t) := by
      intro x y h
      have hSub : v * (u * (x - y)) = 0 := by linear_combination v * h
      rw [← mul_assoc, hvu, one_mul] at hSub; exact sub_eq_zero.mp hSub
    have hMulInj : Function.Injective (fun d : ZMod 28 => u * d) := by
      intro x y h
      have hSub : v * (u * (x - y)) = 0 := by linear_combination v * h
      rw [← mul_assoc, hvu, one_mul] at hSub; exact sub_eq_zero.mp hSub
    rcases Finset.mem_image.mp hs0' with ⟨s0, hs0T, rfl⟩
    set B0 := (T.erase s0).image (fun x => x - s0)
    have hImgEq : ((T.image (fun x => u * x + t)).erase (u * s0 + t)).image (fun y => y - (u * s0 + t)) =
        B0.image (fun d => u * d) := by
      dsimp only [B0]; ext w; simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨y, ⟨hyNe, ⟨x, hxT, rfl⟩⟩, rfl⟩
        exact ⟨x - s0, ⟨x, ⟨fun h => hyNe (h ▸ rfl), hxT⟩, rfl⟩, by ring⟩
      · rintro ⟨d, ⟨x, ⟨hxs0, hxT⟩, rfl⟩, rfl⟩
        exact ⟨u * x + t, ⟨fun h => hxs0 (hAffInj h), ⟨x, hxT, rfl⟩⟩, by ring⟩
    rw [hImgEq]
    let mapW : Finset (ZMod 28) → Finset (ZMod 28) := fun W => W.image (fun d => u * d)
    have hMapWInj : Function.Injective mapW := by
      intro W1 W2 hEq
      have hInvW : ∀ W : Finset (ZMod 28), (mapW W).image (fun z => v * z) = W := by
        intro W; dsimp only [mapW]; rw [Finset.image_image]
        ext z; simp [Function.comp_def, ← mul_assoc, hvu]
      rw [← hInvW W1, ← hInvW W2, hEq]
    have hBijPow :
        (B0.powerset.filter (fun W => (∑ y ∈ W, y) = v * r')).image mapW =
        (B0.image (fun d => u * d)).powerset.filter (fun W' => (∑ y ∈ W', y) = r') := by
      ext W'; simp only [mapW, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨W, ⟨hWSub, hWSum⟩, rfl⟩
        refine ⟨Finset.image_subset_image hWSub, ?_⟩
        rw [Finset.sum_image (fun _ _ _ _ h => hMulInj h), ← Finset.mul_sum, hWSum,
          ← mul_assoc, huv, one_mul]
      · rintro ⟨hW'Sub, hW'Sum⟩
        let W := W'.image (fun z => v * z)
        have hWI : W.image (fun d => u * d) = W' := by
          dsimp only [W]; rw [Finset.image_image]; ext z; simp [Function.comp_def, ← mul_assoc, huv]
        refine ⟨W, ⟨?_, ?_⟩, hWI⟩
        · intro d hdW; rcases Finset.mem_image.mp hdW with ⟨z, hzW', rfl⟩
          rcases Finset.mem_image.mp (hW'Sub hzW') with ⟨d0, hd0B, rfl⟩
          rw [← mul_assoc, hvu, one_mul]; exact hd0B
        · have hSumImg : (∑ x ∈ W, u * x) = ∑ y ∈ W.image (fun d => u * d), y :=
            (Finset.sum_image (f := fun y : ZMod 28 => y) (fun _ _ _ _ h => hMulInj h)).symm
          have hSc : u * (∑ y ∈ W, y) = r' := by
            rw [Finset.mul_sum, hSumImg, hWI, hW'Sum]
          rw [← hSc, ← mul_assoc, hvu, one_mul]
    rw [← hBijPow, Finset.card_image_of_injective _ hMapWInj]
    exact hT37 s0 hs0T (v * r')
  -- 1. Build `h0` (`len = 7`, entries `≤ 3`, sum `11`) and map `S0` via `AGL(1, 7)` to `S1` with `hC ∈ canonH7`!
  let h0 : List ℕ := (List.range 7).map (fun y => (S0.filter (fun z => z.val % 7 = y)).card)
  have hh0Mem : h0 ∈ genComps7 7 11 := by
    apply L3_mem_genComps7 7 11 h0 (by simp [h0])
    · intro c hc; rcases List.mem_map.mp hc with ⟨y, hy, rfl⟩
      exact L2_c7_le_3_of_all28 hS0Card hAll37 y (List.mem_range.mp hy)
    · have hSum11 : (∑ y ∈ Finset.range 7, (S0.filter (fun z => z.val % 7 = y)).card) = 11 := by
        have hOne : ∀ z ∈ S0, (∑ y ∈ Finset.range 7, if z.val % 7 = y then (1 : ℕ) else 0) = 1 := by
          intro z _; rw [← Finset.card_filter]
          have hS : (Finset.range 7).filter (fun y => z.val % 7 = y) = {z.val % 7} := by
            ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨h ▸ Nat.mod_lt _ (by decide), h.symm⟩⟩
          rw [hS, Finset.card_singleton]
        calc (∑ y ∈ Finset.range 7, (S0.filter (fun z => z.val % 7 = y)).card)
            = ∑ y ∈ Finset.range 7, ∑ z ∈ S0, (if z.val % 7 = y then (1 : ℕ) else 0) :=
                Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
          _ = ∑ z ∈ S0, ∑ y ∈ Finset.range 7, (if z.val % 7 = y then (1 : ℕ) else 0) := Finset.sum_comm
          _ = ∑ _z ∈ S0, (1 : ℕ) := Finset.sum_congr rfl hOne
          _ = 11 := by simp [hS0Card]
      dsimp only [h0]; rw [L3_list_sum_range, hSum11]
  have hRed0 := L0_allH7_reduces h0 hh0Mem
  rw [List.any_eq_true] at hRed0
  rcases hRed0 with ⟨ab, habIn, hPermMem⟩
  have hPermCanon : permH7 ab.1 ab.2 h0 ∈ canonH7 := List.contains_iff_mem.mp hPermMem
  obtain ⟨u7, t7, hu7, hMap7⟩ := L3_lift_agl7_to_zmod28 ab habIn
  obtain ⟨v7, hv7u7, _⟩ := L3_unit28_inv u7 hu7
  have hAff7Inj : Function.Injective (fun x : ZMod 28 => u7 * x + t7) := by
    intro x y h
    have hSub : v7 * (u7 * (x - y)) = 0 := by linear_combination v7 * h
    rw [← mul_assoc, hv7u7, one_mul] at hSub; exact sub_eq_zero.mp hSub
  set S1 := S0.image (fun x => u7 * x + t7)
  have hS1Card : S1.card = 11 := by rw [Finset.card_image_of_injective _ hAff7Inj, hS0Card]
  have hS1_37 := hAffInv37 S0 u7 t7 hu7 hAll37
  have hS1ColCard : ∀ y < 7, (S1.filter (fun z => z.val % 7 = y)).card = atH7 (permH7 ab.1 ab.2 h0) y := by
    intro y hy
    have hAt : atH7 (permH7 ab.1 ab.2 h0) y = (S0.filter (fun z => z.val % 7 = (ab.1 * y + ab.2) % 7)).card := by
      have hAtGen : ∀ (L : List ℕ) (k : ℕ) (hk : k < L.length), atH7 L k = L[k] := by
        intro L; induction L with
        | nil => intro k hk; simp at hk
        | cons x xs ih => intro k hk; cases k with | zero => rfl | succ m => exact ih m (by simpa using hk)
      have hLenP : (permH7 ab.1 ab.2 h0).length = 7 := by simp [permH7]
      have hLen0 : h0.length = 7 := by simp [h0]
      rw [hAtGen _ y (by omega)]
      simp only [permH7, List.getElem_map, List.getElem_range]
      rw [hAtGen h0 ((ab.1 * y + ab.2) % 7) (by rw [hLen0]; exact Nat.mod_lt _ (by decide : 0 < 7))]
      simp [h0]
    rw [hAt]
    have hBij : (S0.filter (fun z => z.val % 7 = (ab.1 * y + ab.2) % 7)).image (fun x => u7 * x + t7) =
        S1.filter (fun z => z.val % 7 = y) := by
      ext w; simp only [S1, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hxS0, hx7⟩, rfl⟩; exact ⟨⟨x, hxS0, rfl⟩, (hMap7 x y hy).mpr hx7⟩
      · rintro ⟨⟨x, hxS0, rfl⟩, hw7⟩; exact ⟨x, ⟨hxS0, (hMap7 x y hy).mp hw7⟩, rfl⟩
    rw [← hBij, Finset.card_image_of_injective _ hAff7Inj]
  -- 2. Gauge-fix `(Col 0, Col 1)` of `S1` under `AGL(1, 4)` -> `S` with identical mod-7 profile `hC ∈ canonH7`!
  set hC := permH7 ab.1 ab.2 h0
  have hHeadProp := List.all_eq_true.mp L0_canonH7_head_ge2 hC hPermCanon
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hHeadProp
  obtain ⟨hCLen7, hk0_23⟩ := hHeadProp
  set k0 := atH7 hC 0
  have hk0Mem : k0 ∈ ([2, 3] : List ℕ) := by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hk0_23
  have hm0Mem : colMaskOfSet S1 0 ∈ masksOfPop4 k0 := by
    have hC0 : (S1.filter (fun z => z.val % 7 = 0)).card = k0 := hS1ColCard 0 (by decide)
    rw [← hC0]; exact L1_colMaskOfSet_mem_masksOfPop4 S1 (by decide) (by rw [hC0]; rcases hk0_23 with h | h <;> omega)
  have hm1Lt16 : colMaskOfSet S1 1 < 16 := L1_colMaskOfSet_lt16 S1 1
  have hG0 := List.all_eq_true.mp L0_agl4_gauge_exists k0 hk0Mem
  have hG1 := List.all_eq_true.mp hG0 (colMaskOfSet S1 0) hm0Mem
  have hG2 := List.all_eq_true.mp hG1 (colMaskOfSet S1 1) (List.mem_range.mpr hm1Lt16)
  rw [List.any_eq_true] at hG2
  rcases hG2 with ⟨a4, ha4In, hAnyB4⟩
  rw [List.any_eq_true] at hAnyB4
  rcases hAnyB4 with ⟨b4, hb4In, hCanon01⟩
  have hb4Lt : b4 < 4 := List.mem_range.mp hb4In
  obtain ⟨u4, t4, hu4, hFix7, hMap4⟩ := L3_lift_agl4_to_zmod28 a4 ha4In b4 hb4Lt
  obtain ⟨v4, hv4u4, _⟩ := L3_unit28_inv u4 hu4
  have hAff4Inj : Function.Injective (fun x : ZMod 28 => u4 * x + t4) := by
    intro x y h
    have hSub : v4 * (u4 * (x - y)) = 0 := by linear_combination v4 * h
    rw [← mul_assoc, hv4u4, one_mul] at hSub; exact sub_eq_zero.mp hSub
  set S := S1.image (fun x => u4 * x + t4)
  have hS_37 := hAffInv37 S1 u4 t4 hu4 hS1_37
  have hSColCard : ∀ y < 7, (S.filter (fun z => z.val % 7 = y)).card = atH7 hC y := by
    intro y hy
    rw [← hS1ColCard y hy]
    have hBij : (S1.filter (fun z => z.val % 7 = y)).image (fun x => u4 * x + t4) =
        S.filter (fun z => z.val % 7 = y) := by
      ext w; simp only [S, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hx, hx7⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rw [hFix7, hx7]⟩
      · rintro ⟨⟨x, hx, rfl⟩, hw7⟩; rw [hFix7] at hw7; exact ⟨x, ⟨hx, hw7⟩, rfl⟩
    rw [← hBij, Finset.card_image_of_injective _ hAff4Inj]
  have hColMaskAct : ∀ y < 7, colMaskOfSet S y = actMask4 a4 b4 (colMaskOfSet S1 y) := by
    intro y hy
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr4 : r < 4
    · have hActBit : ∀ m < 16, (actMask4 a4 b4 m).testBit r = true ↔
          ∃ r0 < 4, m.testBit r0 = true ∧ (a4 * r0 + b4) % 4 = r := by
        intro m hm
        have hTab : ∀ a ∈ ([1, 3] : List ℕ), ∀ b : Fin 4, ∀ mv : Fin 16, ∀ rv : Fin 4,
            (actMask4 a b.val mv.val).testBit rv.val =
              ([0, 1, 2, 3] : List ℕ).any (fun r0 => mv.val.testBit r0 && decide ((a * r0 + b.val) % 4 = rv.val)) := by
          decide
        rw [hTab a4 ha4In ⟨b4, hb4Lt⟩ ⟨m, hm⟩ ⟨r, hr4⟩, List.any_eq_true]
        simp only [List.mem_cons, List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_iff]
        constructor
        · rintro ⟨r0, hIn, hB, hEq⟩
          refine ⟨r0, ?_, hB, hEq⟩; rcases hIn with rfl|rfl|rfl|rfl <;> decide
        · rintro ⟨r0, hr0, hB, hEq⟩
          refine ⟨r0, ?_, hB, hEq⟩; interval_cases r0 <;> simp
      apply Bool.eq_iff_iff.mpr
      rw [L1_colMaskOfSet_testBit S hr4, hActBit _ (L1_colMaskOfSet_lt16 S1 y)]
      constructor
      · intro hInS; rcases Finset.mem_image.mp hInS with ⟨x, hxS1, hxEq⟩
        have hx7 : x.val % 7 = y := by
          have hF := hFix7 x; rw [hxEq, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
            (L1_crt28_props y hy r hr4).1] at hF; exact hF.symm
        have hx4 : (a4 * (x.val % 4) + b4) % 4 = r := by
          have hM := hMap4 x; rw [hxEq, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
            (L1_crt28_props y hy r hr4).2] at hM; exact hM.symm
        have hEqX : (((8 * y + 21 * (x.val % 4)) % 28 : ℕ) : ZMod 28) = x := by
          apply ZMod.val_injective 28
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
          have hP := L1_crt28_props y hy (x.val % 4) (Nat.mod_lt _ (by decide))
          have hT : ∀ p < 28, ∀ q < 28, p % 7 = q % 7 → p % 4 = q % 4 → p = q := by decide
          exact hT _ (Nat.mod_lt _ (by decide)) x.val (ZMod.val_lt x) (hP.1.trans hx7.symm) hP.2
        exact ⟨x.val % 4, Nat.mod_lt _ (by decide),
          (L1_colMaskOfSet_testBit S1 (Nat.mod_lt _ (by decide))).mpr (hEqX.symm ▸ hxS1), hx4⟩
      · rintro ⟨r0, hr0, hB0, hEqR⟩
        have hxS1 := (L1_colMaskOfSet_testBit S1 hr0).mp hB0
        set x : ZMod 28 := (((8 * y + 21 * r0) % 28 : ℕ) : ZMod 28)
        have hEqW : u4 * x + t4 = (((8 * y + 21 * r) % 28 : ℕ) : ZMod 28) := by
          apply ZMod.val_injective 28
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
          have hP0 := L1_crt28_props y hy r0 hr0
          have hPr := L1_crt28_props y hy r hr4
          have hX7 : (u4 * x + t4).val % 7 = y := by
            rw [hFix7]; dsimp only [x]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]; exact hP0.1
          have hX4 : (u4 * x + t4).val % 4 = r := by
            rw [hMap4]; dsimp only [x]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), hP0.2]; exact hEqR
          have hT : ∀ p < 28, ∀ q < 28, p % 7 = q % 7 → p % 4 = q % 4 → p = q := by decide
          exact hT (u4 * x + t4).val (ZMod.val_lt _) _ (Nat.mod_lt _ (by decide)) (hX7.trans hPr.1.symm) (hX4.trans hPr.2.symm)
        exact Finset.mem_image.mpr ⟨x, hxS1, hEqW⟩
    · have hPow : 16 ≤ 2 ^ r := by
        calc (16 : ℕ) = 2 ^ 4 := by decide
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hLtL : colMaskOfSet S y < 2 ^ r := lt_of_lt_of_le (L1_colMaskOfSet_lt16 S y) hPow
      have hT16 : ∀ a ∈ ([1, 3] : List ℕ), ∀ b : Fin 4, ∀ m : Fin 16, actMask4 a b.val m.val < 16 := by decide
      have hLtR : actMask4 a4 b4 (colMaskOfSet S1 y) < 2 ^ r :=
        lt_of_lt_of_le (hT16 a4 ha4In ⟨b4, hb4Lt⟩ ⟨colMaskOfSet S1 y, L1_colMaskOfSet_lt16 S1 y⟩) hPow
      rw [Nat.testBit_eq_false_of_lt hLtL, Nat.testBit_eq_false_of_lt hLtR]
  -- 3. Unpack `hC = k0 :: c1 :: rest`, invoke `L0_all_canonH7_killed` + `L1_walkColsFrom28_sound` -> contradiction!
  have hOrbKill : checkOrbitH7 hC = true := L0_all_canonH7_killed hC hPermCanon
  rcases hCEq : hC with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
  · simp [hCEq] at hCLen7
  · simp [hCEq] at hCLen7
  · have hc0Eq : c0 = k0 := by dsimp only [k0]; rw [hCEq]; rfl
    have hRestLen : rest.length = 5 := by rw [hCEq] at hCLen7; simp at hCLen7; omega
    have hCanonS : isCanonCol01 c0 (colMaskOfSet S 0) (colMaskOfSet S 1) = true := by
      rw [hc0Eq, hColMaskAct 0 (by decide), hColMaskAct 1 (by decide)]; exact hCanon01
    have hS_m0 : colMaskOfSet S 0 ∈ masksOfPop4 c0 := by
      have hC0 : (S.filter (fun z => z.val % 7 = 0)).card = c0 := by rw [hSColCard 0 (by decide), hCEq]; rfl
      rw [← hC0]; exact L1_colMaskOfSet_mem_masksOfPop4 S (by decide) (by rw [hC0, hc0Eq]; rcases hk0_23 with h | h <;> omega)
    have hS_m1 : colMaskOfSet S 1 ∈ masksOfPop4 c1 := by
      have hC1 : (S.filter (fun z => z.val % 7 = 1)).card = c1 := by rw [hSColCard 1 (by decide), hCEq]; rfl
      have hC1Le3 : c1 ≤ 3 := by
        rw [← hC1]; exact L2_c7_le_3_of_all28 (by rw [Finset.card_image_of_injective _ hAff4Inj, hS1Card]) hS_37 1 (by decide)
      rw [← hC1]; exact L1_colMaskOfSet_mem_masksOfPop4 S (by decide) (by omega)
    rw [hCEq] at hOrbKill
    unfold checkOrbitH7 at hOrbKill
    have hStep0 := List.all_eq_true.mp hOrbKill (colMaskOfSet S 0) hS_m0
    have hStep1 := List.all_eq_true.mp hStep0 (colMaskOfSet S 1) hS_m1
    simp only [hCanonS, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep1
    unfold checkOrbit01 at hStep1
    set m0S := colMaskOfSet S 0
    set m1S := colMaskOfSet S 1
    set z1 := if m0S == 5 then 14 else 21
    have hz1Lt : z1 < 28 := by dsimp only [z1]; split_ifs <;> decide
    have hm0Cases : m0S = 7 ∨ m0S = 3 ∨ m0S = 5 := by
      unfold isCanonCol01 at hCanonS
      rw [hc0Eq] at hCanonS
      rcases hk0_23 with h2 | h3
      · rw [h2] at hCanonS
        simp only [show (2 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true] at hCanonS
        rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hCanonS
        rcases hCanonS with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rw [h3] at hCanonS
        simp only [beq_self_eq_true, ↓reduceIte] at hCanonS
        rw [Bool.and_eq_true, beq_iff_eq] at hCanonS
        exact Or.inl hCanonS.1
    have h0S : (0 : ZMod 28) ∈ S := by
      have hBit0 : m0S.testBit 0 = true := by rcases hm0Cases with h | h | h <;> rw [h] <;> decide
      exact (L1_colMaskOfSet_testBit S (by decide : 0 < 4)).mp hBit0
    have hz1S : (z1 : ZMod 28) ∈ S := by
      rcases hm0Cases with h7 | h3 | h5
      · have hzEq : z1 = 21 := by dsimp only [z1]; rw [h7]; rfl
        rw [hzEq]
        have hBit1 : m0S.testBit 1 = true := by rw [h7]; decide
        exact (L1_colMaskOfSet_testBit S (by decide : 1 < 4)).mp hBit1
      · have hzEq : z1 = 21 := by dsimp only [z1]; rw [h3]; rfl
        rw [hzEq]
        have hBit1 : m0S.testBit 1 = true := by rw [h3]; decide
        exact (L1_colMaskOfSet_testBit S (by decide : 1 < 4)).mp hBit1
      · have hzEq : z1 = 14 := by dsimp only [z1]; rw [h5]; rfl
        rw [hzEq]
        have hBit2 : m0S.testBit 2 = true := by rw [h5]; decide
        exact (L1_colMaskOfSet_testBit S (by decide : 2 < 4)).mp hBit2
    have hSCard : S.card = 11 := by rw [Finset.card_image_of_injective _ hAff4Inj, hS1Card]
    have hInitEmpty : setOfMask28 0 = ∅ := by ext u; simp [setOfMask28]
    have hInitSub : setOfMask28 0 ⊆ S := by rw [hInitEmpty]; exact Finset.empty_subset S
    have hInitV0 : ∀ w : ZMod 28, lane11 w.val 1 =
        (((setOfMask28 0).erase 0).powerset.filter (fun W => (∑ u ∈ W, u) = w)).card := by
      intro w; rw [hInitEmpty, Finset.erase_empty]; exact (L1_init_spec w).2
    have hInitV1 : ∀ w : ZMod 28, lane11 w.val 1 =
        ((((setOfMask28 0).erase (z1 : ZMod 28)).image (fun u => u - (z1 : ZMod 28))).powerset.filter
          (fun W => (∑ u ∈ W, u) = w)).card := by
      intro w; rw [hInitEmpty, Finset.erase_empty, Finset.image_empty]; exact (L1_init_spec w).2
    have hCol0InS : ∀ r < 4, m0S.testBit r = true → (((8 * 0 + 21 * r) % 28 : ℕ) : ZMod 28) ∈ S :=
      fun r hr hB => (L1_colMaskOfSet_testBit S hr).mp hB
    obtain ⟨hM0, hv0Lt_0, hv1Lt_0, hv0_0, hv1_0⟩ := L1_pushColMask28_sound hz1Lt (by decide : 0 < 7)
      hSCard h0S hz1S hInitSub hCol0InS (fun r _ => Nat.zero_testBit _) L1_one_lt_pow308 L1_one_lt_pow308 hInitV0 hInitV1
    set s0st := pushColMask28 z1 0 m0S 0 1 1
    have hSub0S : setOfMask28 s0st.1 ⊆ S := by
      intro z hz; rw [hM0 z, hInitEmpty] at hz
      rcases hz with hF | ⟨h7, hB⟩
      · exact False.elim (Finset.notMem_empty _ hF)
      · have hzM := (L1_colMaskOfSet_testBit S (Nat.mod_lt z.val (by decide))).mp hB
        have hEqZ : (((8 * 0 + 21 * (z.val % 4)) % 28 : ℕ) : ZMod 28) = z := by
          apply ZMod.val_injective 28; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
          have hP := L1_crt28_props 0 (by decide) (z.val % 4) (Nat.mod_lt _ (by decide))
          have hT : ∀ p < 28, ∀ q < 28, p % 7 = q % 7 → p % 4 = q % 4 → p = q := by decide
          exact hT _ (Nat.mod_lt _ (by decide)) z.val (ZMod.val_lt z) (hP.1.trans h7.symm) hP.2
        exact hEqZ ▸ hzM
    have hCol1Empty : ∀ r < 4, s0st.1.testBit ((8 * 1 + 21 * r) % 28) = false := by
      intro r hr; by_contra hNe
      have hT : s0st.1.testBit ((8 * 1 + 21 * r) % 28) = true := by cases hB : s0st.1.testBit _ <;> simp [hB] at hNe ⊢
      have hIn := (hM0 (((8 * 1 + 21 * r) % 28 : ℕ) : ZMod 28)).mp ((L1_mem_setOfMask28 (Nat.mod_lt _ (by decide))).mpr hT)
      rw [hInitEmpty] at hIn; simp only [Finset.notMem_empty, false_or] at hIn
      have h7 := hIn.1
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), (L1_crt28_props 1 (by decide) r hr).1] at h7
      omega
    have hCol1InS : ∀ r < 4, m1S.testBit r = true → (((8 * 1 + 21 * r) % 28 : ℕ) : ZMod 28) ∈ S :=
      fun r hr hB => (L1_colMaskOfSet_testBit S hr).mp hB
    obtain ⟨hM1, hv0Lt_1, hv1Lt_1, hv0_1, hv1_1⟩ := L1_pushColMask28_sound hz1Lt (by decide : 1 < 7)
      hSCard h0S hz1S hSub0S hCol1InS hCol1Empty hv0Lt_0 hv1Lt_0 hv0_0 hv1_0
    set s1st := pushColMask28 z1 1 m1S s0st.1 s0st.2.1 s0st.2.2
    have hMask1S : ∀ z : ZMod 28, z ∈ setOfMask28 s1st.1 ↔ (z ∈ S ∧ z.val % 7 < 2) := by
      intro z; rw [hM1 z, hM0 z, hInitEmpty]; simp only [Finset.notMem_empty, false_or]
      constructor
      · rintro (⟨h7, hB⟩ | ⟨h7, hB⟩)
        · have hzM := (L1_colMaskOfSet_testBit S (Nat.mod_lt z.val (by decide))).mp hB
          have hEqZ : (((8 * 0 + 21 * (z.val % 4)) % 28 : ℕ) : ZMod 28) = z := by
            apply ZMod.val_injective 28; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
            have hP := L1_crt28_props 0 (by decide) (z.val % 4) (Nat.mod_lt _ (by decide))
            have hT : ∀ p < 28, ∀ q < 28, p % 7 = q % 7 → p % 4 = q % 4 → p = q := by decide
            exact hT _ (Nat.mod_lt _ (by decide)) z.val (ZMod.val_lt z) (hP.1.trans h7.symm) hP.2
          exact ⟨hEqZ ▸ hzM, by omega⟩
        · have hzM := (L1_colMaskOfSet_testBit S (Nat.mod_lt z.val (by decide))).mp hB
          have hEqZ : (((8 * 1 + 21 * (z.val % 4)) % 28 : ℕ) : ZMod 28) = z := by
            apply ZMod.val_injective 28; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
            have hP := L1_crt28_props 1 (by decide) (z.val % 4) (Nat.mod_lt _ (by decide))
            have hT : ∀ p < 28, ∀ q < 28, p % 7 = q % 7 → p % 4 = q % 4 → p = q := by decide
            exact hT _ (Nat.mod_lt _ (by decide)) z.val (ZMod.val_lt z) (hP.1.trans h7.symm) hP.2
          exact ⟨hEqZ ▸ hzM, by omega⟩
      · rintro ⟨hzS, hzLt2⟩
        by_cases h0 : z.val % 7 = 0
        · have hEqZ : (((8 * 0 + 21 * (z.val % 4)) % 28 : ℕ) : ZMod 28) = z := by
            apply ZMod.val_injective 28; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
            have hP := L1_crt28_props 0 (by decide) (z.val % 4) (Nat.mod_lt _ (by decide))
            have hT : ∀ p < 28, ∀ q < 28, p % 7 = q % 7 → p % 4 = q % 4 → p = q := by decide
            exact hT _ (Nat.mod_lt _ (by decide)) z.val (ZMod.val_lt z) (hP.1.trans h0.symm) hP.2
          exact Or.inl ⟨h0, (L1_colMaskOfSet_testBit S (Nat.mod_lt _ (by decide))).mpr (hEqZ.symm ▸ hzS)⟩
        · have h1 : z.val % 7 = 1 := by omega
          have hEqZ : (((8 * 1 + 21 * (z.val % 4)) % 28 : ℕ) : ZMod 28) = z := by
            apply ZMod.val_injective 28; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
            have hP := L1_crt28_props 1 (by decide) (z.val % 4) (Nat.mod_lt _ (by decide))
            have hT : ∀ p < 28, ∀ q < 28, p % 7 = q % 7 → p % 4 = q % 4 → p = q := by decide
            exact hT _ (Nat.mod_lt _ (by decide)) z.val (ZMod.val_lt z) (hP.1.trans h1.symm) hP.2
          exact Or.inr ⟨h1, (L1_colMaskOfSet_testBit S (Nat.mod_lt _ (by decide))).mpr (hEqZ.symm ▸ hzS)⟩
    have hRestSpec : ∀ i (hi : i < rest.length),
        rest[i] = (S.filter (fun z => z.val % 7 = 2 + i)).card ∧ rest[i] ≤ 3 := by
      intro i hi
      have hG2 : ∀ (a b : ℕ) (L : List ℕ) (k : ℕ) (hk : k < L.length), atH7 (a :: b :: L) (2 + k) = L[k] := by
        intro a b L
        have hG0 : ∀ (M : List ℕ) (k : ℕ) (hk : k < M.length), atH7 M k = M[k] := by
          intro M; induction M with
          | nil => intro k hk; simp at hk
          | cons x xs ih => intro k hk; cases k with | zero => rfl | succ m => exact ih m (by simpa using hk)
        intro k hk
        rw [show 2 + k = k + 2 by omega]
        exact hG0 L k hk
      have hAtEq : atH7 hC (2 + i) = rest[i] := by rw [hCEq]; exact hG2 c0 c1 rest i hi
      have hCeq : (S.filter (fun z => z.val % 7 = 2 + i)).card = rest[i] := by
        rw [hSColCard (2 + i) (by omega), hAtEq]
      refine ⟨hCeq.symm, ?_⟩
      rw [← hCeq]
      exact L2_c7_le_3_of_all28 hSCard hS_37 (2 + i) (by omega)
    obtain ⟨s0, hs0S, rZ, hGt37⟩ :=
      L1_walkColsFrom28_sound z1 hz1Lt S hSCard h0S hz1S rest 2 s1st.1 s1st.2.1 s1st.2.2
        (by omega) hMask1S hv0Lt_1 hv1Lt_1 hv0_1 hv1_1 hRestSpec hStep1
    have hLe37 := hS_37 s0 hs0S rZ
    change (((S.erase s0).image (fun u => u - s0)).powerset.filter (fun W => (∑ y ∈ W, y) = rZ)).card ≤ 37 at hLe37
    omega

/-- Mandatory `+1` Sharpness Mutant (`M49`):
    At `q = 38` (just `+1` above `1036 / 28 = 37`), Cobalt's 11-element witness
    `S = [4, 5, 8, 9, 12, 13, 16, 18, 20, 24, 27]` survives ALL 11 occupied shifts and ALL 28
    residue fibers (`maskKilledAt28 38 wMask = false` AND every individual `lane11 ≤ 38`)! -/
theorem mutant_M49_q38_permits_n1036_witness :
    ∃ wMask : ℕ,
      (List.range 28).countP (fun b => wMask.testBit b) = 11 ∧
      maskKilledAt28 38 wMask = false ∧
      (List.range 28).all (fun s0 =>
        !wMask.testBit s0 || (List.range 28).all (fun r => decide (lane11 r (dpMaskShift28 wMask s0) ≤ 38))) = true := by
  refine ⟨[4, 5, 8, 9, 12, 13, 16, 18, 20, 24, 27].foldl (fun m b => m ||| (1 <<< b)) 0, ?_⟩
  decide

#print axioms n1036_mod28_all_fiber_impossible
#print axioms mutant_M49_q38_permits_n1036_witness
