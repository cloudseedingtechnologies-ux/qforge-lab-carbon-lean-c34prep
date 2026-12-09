import Mathlib

/-!
# Carbon_N1034Mod22AllFiberKill — Tier-1 Dual-Kernel Proof #48 (Lean 4.36.0 + nanoda_bin)
Zero-GPU (`0.0s`) Analytic Impossibility of `N = 1,034 = 22 × 47` for `n = 11` (`0` `native_decide`!):
1. `c_{22}(A, r) ≤ 1` (`24 * 2 = 48 > 47`): `π22 : x ↦ (x.val : ZMod 22)` is injective on `A`,
   mapping `A` to an 11-element subset `S ⊆ ZMod 22` where EVERY occupied shift `s0 ∈ S` and
   EVERY mod-22 fiber `f ∈ ZMod 22` satisfies `# {W ⊆ (S.erase s0) - s0 | ∑ W = f} ≤ 47`!
2. Direct Zero-`N_min(10)` Proof of `c_2(A, p) ≤ 9` via Double-Disjointness inside `2 * ZMod 1034`:
   If `10` elements of `A` shared parity `p`, shifting one to `0` yields `9` nonzero even elements
   `B_ev ⊆ 2 * ZMod 1034` (`|2 * ZMod 1034| = 517`). All `2^9 = 512` subset sums of `B_ev` and all
   `9` doubles `{2 * a | a ∈ B_ev}` are pairwise distinct inside `2 * ZMod 1034` (`517` is odd!)
   and 100% DISJOINT (`512 + 9 = 521 > 517`)!
3. Full CRT `(ZMod 2) × AGL(1, 11)` Even-Orbit Collapse (`1,012` even masks -> ONLY `13` canonical
   even orbits, `4,477` total leaves!) + Incremental `Vec22` All-22-Fiber (`Vec22.anyGt 47`) DFS!
4. Mandatory `+1` Sharpness Mutant (`mutant_M48_q48_permits_n1034_witness`, `0` axioms!).
-/

/-- Exact Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

/-- Translation embedding `x ↦ x - a0` normalizing any chosen `a0 ∈ A` to `0`. -/
def translateZeroEmb {N : ℕ} (a0 : ZMod N) : ZMod N ↪ ZMod N :=
  ⟨fun x => x - a0, sub_left_injective⟩

/-- Zero-allocation 22-slot subset-sum fiber counter over `ZMod 22`. -/
structure Vec22 where
  (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 : ℕ)
  deriving DecidableEq

namespace Vec22

def init : Vec22 :=
  ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def get (v : Vec22) : ℕ → ℕ
  | 0 => v.f0   | 1 => v.f1   | 2 => v.f2   | 3 => v.f3   | 4 => v.f4   | 5 => v.f5
  | 6 => v.f6   | 7 => v.f7   | 8 => v.f8   | 9 => v.f9   | 10 => v.f10 | 11 => v.f11
  | 12 => v.f12 | 13 => v.f13 | 14 => v.f14 | 15 => v.f15 | 16 => v.f16 | 17 => v.f17
  | 18 => v.f18 | 19 => v.f19 | 20 => v.f20 | 21 => v.f21 | _ => 0

def step (d : ℕ) (v : Vec22) : Vec22 :=
  match d % 22 with
  | 0 => ⟨v.f0+v.f0, v.f1+v.f1, v.f2+v.f2, v.f3+v.f3, v.f4+v.f4, v.f5+v.f5, v.f6+v.f6, v.f7+v.f7,
          v.f8+v.f8, v.f9+v.f9, v.f10+v.f10, v.f11+v.f11, v.f12+v.f12, v.f13+v.f13, v.f14+v.f14,
          v.f15+v.f15, v.f16+v.f16, v.f17+v.f17, v.f18+v.f18, v.f19+v.f19, v.f20+v.f20, v.f21+v.f21⟩
  | 1 => ⟨v.f0+v.f21, v.f1+v.f0, v.f2+v.f1, v.f3+v.f2, v.f4+v.f3, v.f5+v.f4, v.f6+v.f5, v.f7+v.f6,
          v.f8+v.f7, v.f9+v.f8, v.f10+v.f9, v.f11+v.f10, v.f12+v.f11, v.f13+v.f12, v.f14+v.f13,
          v.f15+v.f14, v.f16+v.f15, v.f17+v.f16, v.f18+v.f17, v.f19+v.f18, v.f20+v.f19, v.f21+v.f20⟩
  | 2 => ⟨v.f0+v.f20, v.f1+v.f21, v.f2+v.f0, v.f3+v.f1, v.f4+v.f2, v.f5+v.f3, v.f6+v.f4, v.f7+v.f5,
          v.f8+v.f6, v.f9+v.f7, v.f10+v.f8, v.f11+v.f9, v.f12+v.f10, v.f13+v.f11, v.f14+v.f12,
          v.f15+v.f13, v.f16+v.f14, v.f17+v.f15, v.f18+v.f16, v.f19+v.f17, v.f20+v.f18, v.f21+v.f19⟩
  | 3 => ⟨v.f0+v.f19, v.f1+v.f20, v.f2+v.f21, v.f3+v.f0, v.f4+v.f1, v.f5+v.f2, v.f6+v.f3, v.f7+v.f4,
          v.f8+v.f5, v.f9+v.f6, v.f10+v.f7, v.f11+v.f8, v.f12+v.f9, v.f13+v.f10, v.f14+v.f11,
          v.f15+v.f12, v.f16+v.f13, v.f17+v.f14, v.f18+v.f15, v.f19+v.f16, v.f20+v.f17, v.f21+v.f18⟩
  | 4 => ⟨v.f0+v.f18, v.f1+v.f19, v.f2+v.f20, v.f3+v.f21, v.f4+v.f0, v.f5+v.f1, v.f6+v.f2, v.f7+v.f3,
          v.f8+v.f4, v.f9+v.f5, v.f10+v.f6, v.f11+v.f7, v.f12+v.f8, v.f13+v.f9, v.f14+v.f10,
          v.f15+v.f11, v.f16+v.f12, v.f17+v.f13, v.f18+v.f14, v.f19+v.f15, v.f20+v.f16, v.f21+v.f17⟩
  | 5 => ⟨v.f0+v.f17, v.f1+v.f18, v.f2+v.f19, v.f3+v.f20, v.f4+v.f21, v.f5+v.f0, v.f6+v.f1, v.f7+v.f2,
          v.f8+v.f3, v.f9+v.f4, v.f10+v.f5, v.f11+v.f6, v.f12+v.f7, v.f13+v.f8, v.f14+v.f9,
          v.f15+v.f10, v.f16+v.f11, v.f17+v.f12, v.f18+v.f13, v.f19+v.f14, v.f20+v.f15, v.f21+v.f16⟩
  | 6 => ⟨v.f0+v.f16, v.f1+v.f17, v.f2+v.f18, v.f3+v.f19, v.f4+v.f20, v.f5+v.f21, v.f6+v.f0, v.f7+v.f1,
          v.f8+v.f2, v.f9+v.f3, v.f10+v.f4, v.f11+v.f5, v.f12+v.f6, v.f13+v.f7, v.f14+v.f8,
          v.f15+v.f9, v.f16+v.f10, v.f17+v.f11, v.f18+v.f12, v.f19+v.f13, v.f20+v.f14, v.f21+v.f15⟩
  | 7 => ⟨v.f0+v.f15, v.f1+v.f16, v.f2+v.f17, v.f3+v.f18, v.f4+v.f19, v.f5+v.f20, v.f6+v.f21, v.f7+v.f0,
          v.f8+v.f1, v.f9+v.f2, v.f10+v.f3, v.f11+v.f4, v.f12+v.f5, v.f13+v.f6, v.f14+v.f7,
          v.f15+v.f8, v.f16+v.f9, v.f17+v.f10, v.f18+v.f11, v.f19+v.f12, v.f20+v.f13, v.f21+v.f14⟩
  | 8 => ⟨v.f0+v.f14, v.f1+v.f15, v.f2+v.f16, v.f3+v.f17, v.f4+v.f18, v.f5+v.f19, v.f6+v.f20, v.f7+v.f21,
          v.f8+v.f0, v.f9+v.f1, v.f10+v.f2, v.f11+v.f3, v.f12+v.f4, v.f13+v.f5, v.f14+v.f6,
          v.f15+v.f7, v.f16+v.f8, v.f17+v.f9, v.f18+v.f10, v.f19+v.f11, v.f20+v.f12, v.f21+v.f13⟩
  | 9 => ⟨v.f0+v.f13, v.f1+v.f14, v.f2+v.f15, v.f3+v.f16, v.f4+v.f17, v.f5+v.f18, v.f6+v.f19, v.f7+v.f20,
          v.f8+v.f21, v.f9+v.f0, v.f10+v.f1, v.f11+v.f2, v.f12+v.f3, v.f13+v.f4, v.f14+v.f5,
          v.f15+v.f6, v.f16+v.f7, v.f17+v.f8, v.f18+v.f9, v.f19+v.f10, v.f20+v.f11, v.f21+v.f12⟩
  | 10 => ⟨v.f0+v.f12, v.f1+v.f13, v.f2+v.f14, v.f3+v.f15, v.f4+v.f16, v.f5+v.f17, v.f6+v.f18, v.f7+v.f19,
           v.f8+v.f20, v.f9+v.f21, v.f10+v.f0, v.f11+v.f1, v.f12+v.f2, v.f13+v.f3, v.f14+v.f4,
           v.f15+v.f5, v.f16+v.f6, v.f17+v.f7, v.f18+v.f8, v.f19+v.f9, v.f20+v.f10, v.f21+v.f11⟩
  | 11 => ⟨v.f0+v.f11, v.f1+v.f12, v.f2+v.f13, v.f3+v.f14, v.f4+v.f15, v.f5+v.f16, v.f6+v.f17, v.f7+v.f18,
           v.f8+v.f19, v.f9+v.f20, v.f10+v.f21, v.f11+v.f0, v.f12+v.f1, v.f13+v.f2, v.f14+v.f3,
           v.f15+v.f4, v.f16+v.f5, v.f17+v.f6, v.f18+v.f7, v.f19+v.f8, v.f20+v.f9, v.f21+v.f10⟩
  | 12 => ⟨v.f0+v.f10, v.f1+v.f11, v.f2+v.f12, v.f3+v.f13, v.f4+v.f14, v.f5+v.f15, v.f6+v.f16, v.f7+v.f17,
           v.f8+v.f18, v.f9+v.f19, v.f10+v.f20, v.f11+v.f21, v.f12+v.f0, v.f13+v.f1, v.f14+v.f2,
           v.f15+v.f3, v.f16+v.f4, v.f17+v.f5, v.f18+v.f6, v.f19+v.f7, v.f20+v.f8, v.f21+v.f9⟩
  | 13 => ⟨v.f0+v.f9, v.f1+v.f10, v.f2+v.f11, v.f3+v.f12, v.f4+v.f13, v.f5+v.f14, v.f6+v.f15, v.f7+v.f16,
           v.f8+v.f17, v.f9+v.f18, v.f10+v.f19, v.f11+v.f20, v.f12+v.f21, v.f13+v.f0, v.f14+v.f1,
           v.f15+v.f2, v.f16+v.f3, v.f17+v.f4, v.f18+v.f5, v.f19+v.f6, v.f20+v.f7, v.f21+v.f8⟩
  | 14 => ⟨v.f0+v.f8, v.f1+v.f9, v.f2+v.f10, v.f3+v.f11, v.f4+v.f12, v.f5+v.f13, v.f6+v.f14, v.f7+v.f15,
           v.f8+v.f16, v.f9+v.f17, v.f10+v.f18, v.f11+v.f19, v.f12+v.f20, v.f13+v.f21, v.f14+v.f0,
           v.f15+v.f1, v.f16+v.f2, v.f17+v.f3, v.f18+v.f4, v.f19+v.f5, v.f20+v.f6, v.f21+v.f7⟩
  | 15 => ⟨v.f0+v.f7, v.f1+v.f8, v.f2+v.f9, v.f3+v.f10, v.f4+v.f11, v.f5+v.f12, v.f6+v.f13, v.f7+v.f14,
           v.f8+v.f15, v.f9+v.f16, v.f10+v.f17, v.f11+v.f18, v.f12+v.f19, v.f13+v.f20, v.f14+v.f21,
           v.f15+v.f0, v.f16+v.f1, v.f17+v.f2, v.f18+v.f3, v.f19+v.f4, v.f20+v.f5, v.f21+v.f6⟩
  | 16 => ⟨v.f0+v.f6, v.f1+v.f7, v.f2+v.f8, v.f3+v.f9, v.f4+v.f10, v.f5+v.f11, v.f6+v.f12, v.f7+v.f13,
           v.f8+v.f14, v.f9+v.f15, v.f10+v.f16, v.f11+v.f17, v.f12+v.f18, v.f13+v.f19, v.f14+v.f20,
           v.f15+v.f21, v.f16+v.f0, v.f17+v.f1, v.f18+v.f2, v.f19+v.f3, v.f20+v.f4, v.f21+v.f5⟩
  | 17 => ⟨v.f0+v.f5, v.f1+v.f6, v.f2+v.f7, v.f3+v.f8, v.f4+v.f9, v.f5+v.f10, v.f6+v.f11, v.f7+v.f12,
           v.f8+v.f13, v.f9+v.f14, v.f10+v.f15, v.f11+v.f16, v.f12+v.f17, v.f13+v.f18, v.f14+v.f19,
           v.f15+v.f20, v.f16+v.f21, v.f17+v.f0, v.f18+v.f1, v.f19+v.f2, v.f20+v.f3, v.f21+v.f4⟩
  | 18 => ⟨v.f0+v.f4, v.f1+v.f5, v.f2+v.f6, v.f3+v.f7, v.f4+v.f8, v.f5+v.f9, v.f6+v.f10, v.f7+v.f11,
           v.f8+v.f12, v.f9+v.f13, v.f10+v.f14, v.f11+v.f15, v.f12+v.f16, v.f13+v.f17, v.f14+v.f18,
           v.f15+v.f19, v.f16+v.f20, v.f17+v.f21, v.f18+v.f0, v.f19+v.f1, v.f20+v.f2, v.f21+v.f3⟩
  | 19 => ⟨v.f0+v.f3, v.f1+v.f4, v.f2+v.f5, v.f3+v.f6, v.f4+v.f7, v.f5+v.f8, v.f6+v.f9, v.f7+v.f10,
           v.f8+v.f11, v.f9+v.f12, v.f10+v.f13, v.f11+v.f14, v.f12+v.f15, v.f13+v.f16, v.f14+v.f17,
           v.f15+v.f18, v.f16+v.f19, v.f17+v.f20, v.f18+v.f21, v.f19+v.f0, v.f20+v.f1, v.f21+v.f2⟩
  | 20 => ⟨v.f0+v.f2, v.f1+v.f3, v.f2+v.f4, v.f3+v.f5, v.f4+v.f6, v.f5+v.f7, v.f6+v.f8, v.f7+v.f9,
           v.f8+v.f10, v.f9+v.f11, v.f10+v.f12, v.f11+v.f13, v.f12+v.f14, v.f13+v.f15, v.f14+v.f16,
           v.f15+v.f17, v.f16+v.f18, v.f17+v.f19, v.f18+v.f20, v.f19+v.f21, v.f20+v.f0, v.f21+v.f1⟩
  | _  => ⟨v.f0+v.f1, v.f1+v.f2, v.f2+v.f3, v.f3+v.f4, v.f4+v.f5, v.f5+v.f6, v.f6+v.f7, v.f7+v.f8,
           v.f8+v.f9, v.f9+v.f10, v.f10+v.f11, v.f11+v.f12, v.f12+v.f13, v.f13+v.f14, v.f14+v.f15,
           v.f15+v.f16, v.f16+v.f17, v.f17+v.f18, v.f18+v.f19, v.f19+v.f20, v.f20+v.f21, v.f21+v.f0⟩

def anyGt (q : ℕ) (v : Vec22) : Bool :=
  decide (q < v.f0)  || decide (q < v.f1)  || decide (q < v.f2)  || decide (q < v.f3)  ||
  decide (q < v.f4)  || decide (q < v.f5)  || decide (q < v.f6)  || decide (q < v.f7)  ||
  decide (q < v.f8)  || decide (q < v.f9)  || decide (q < v.f10) || decide (q < v.f11) ||
  decide (q < v.f12) || decide (q < v.f13) || decide (q < v.f14) || decide (q < v.f15) ||
  decide (q < v.f16) || decide (q < v.f17) || decide (q < v.f18) || decide (q < v.f19) ||
  decide (q < v.f20) || decide (q < v.f21)

end Vec22

section FastKernelSearch22

def dpMaskShiftAux (mask s0 : ℕ) : ℕ → Vec22 → Vec22
  | 0, v => v
  | k + 1, v =>
    let v' := dpMaskShiftAux mask s0 k v
    if k ≠ s0 ∧ mask.testBit k = true then
      Vec22.step ((k + 22 - s0) % 22) v'
    else
      v'

def dpMaskShift22 (mask s0 : ℕ) : Vec22 :=
  dpMaskShiftAux mask s0 22 Vec22.init

def checkShiftsAux (q mask : ℕ) : ℕ → Bool
  | 0 => false
  | s0 + 1 =>
    (mask.testBit s0 && Vec22.anyGt q (dpMaskShift22 mask s0)) || checkShiftsAux q mask s0

def maskKilledAt (q mask : ℕ) : Bool :=
  checkShiftsAux q mask 22

def allOddPicksKilledInc : ℕ → ℕ → ℕ → Vec22 → Bool
  | 0, _, mask, v0 => Vec22.anyGt 47 v0 || maskKilledAt 47 mask
  | _kOdd + 1, 0, _, _ => true
  | kOdd + 1, nOdd + 1, mask, v0 =>
    if nOdd + 1 < kOdd + 1 then true
    else if Vec22.anyGt 47 v0 then true
    else
      let oddVal := 2 * nOdd + 1
      allOddPicksKilledInc kOdd nOdd (mask ||| (1 <<< oddVal)) (Vec22.step oddVal v0) &&
      allOddPicksKilledInc (kOdd + 1) nOdd mask v0

def expandEv11Aux (ev11 : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let rest := expandEv11Aux ev11 j
    if ev11.testBit j then rest ||| (1 <<< (2 * j)) else rest

def expandEv11 (ev11 : ℕ) : ℕ := expandEv11Aux ev11 11

def pop11Aux (ev11 : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (if ev11.testBit j then 1 else 0) + pop11Aux ev11 j

def pop11 (ev11 : ℕ) : ℕ := pop11Aux ev11 11

/-- Exact `13` canonical `AGL(1, 11)` even orbits for `|S_even| ∈ {6, 7, 8, 9}` (all contain `0`). -/
def canonEv13 : List ℕ :=
  [ 0x1ff, 0x0ff, 0x17f, 0x07f, 0x0bf, 0x13f, 0x0df,
    0x03f, 0x05f, 0x09f, 0x06f, 0x22f, 0x0b7 ]

def checkEvOrbit (ev11 : ℕ) : Bool :=
  let mEv := expandEv11 ev11
  allOddPicksKilledInc (11 - pop11 ev11) 11 mEv (dpMaskShift22 mEv 0)

lemma L0_ev00 : checkEvOrbit 0x1ff = true := by decide
lemma L0_ev01 : checkEvOrbit 0x0ff = true := by decide
lemma L0_ev02 : checkEvOrbit 0x17f = true := by decide
lemma L0_ev03 : checkEvOrbit 0x07f = true := by decide
lemma L0_ev04 : checkEvOrbit 0x0bf = true := by decide
lemma L0_ev05 : checkEvOrbit 0x13f = true := by decide
lemma L0_ev06 : checkEvOrbit 0x0df = true := by decide
lemma L0_ev07 : checkEvOrbit 0x03f = true := by decide
lemma L0_ev08 : checkEvOrbit 0x05f = true := by decide
lemma L0_ev09 : checkEvOrbit 0x09f = true := by decide
lemma L0_ev10 : checkEvOrbit 0x06f = true := by decide
lemma L0_ev11 : checkEvOrbit 0x22f = true := by decide
lemma L0_ev12 : checkEvOrbit 0x0b7 = true := by decide

lemma L0_all_canonEv13_killed : ∀ ev11 ∈ canonEv13, checkEvOrbit ev11 = true := by
  intro ev11 hIn
  simp only [canonEv13, List.mem_cons, List.not_mem_nil, or_false] at hIn
  rcases hIn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L0_ev00
  · exact L0_ev01
  · exact L0_ev02
  · exact L0_ev03
  · exact L0_ev04
  · exact L0_ev05
  · exact L0_ev06
  · exact L0_ev07
  · exact L0_ev08
  · exact L0_ev09
  · exact L0_ev10
  · exact L0_ev11
  · exact L0_ev12

def actEv11Aux (a b ev11 : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let rest := actEv11Aux a b ev11 j
    if ev11.testBit j then rest ||| (1 <<< ((a * j + b) % 11)) else rest

def actEv11 (a b ev11 : ℕ) : ℕ := actEv11Aux a b ev11 11

def agl11Units : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

def reducesToCanon13 (ev11 : ℕ) : Bool :=
  agl11Units.any (fun a => (List.range 11).any (fun b => canonEv13.contains (actEv11 a b ev11)))

/-- Binary tree range check (`depth = d`, checks `[start .. start + 2^d)` at recursion depth `d ≤ 11`!) -/
def checkEvTree : ℕ → ℕ → Bool
  | 0, x =>
    let p := pop11 x
    if 6 ≤ p ∧ p ≤ 9 then reducesToCanon13 x else true
  | d + 1, start =>
    checkEvTree d start && checkEvTree d (start + 2 ^ d)

lemma L0_evTree0 : checkEvTree 8 0    = true := by decide
lemma L0_evTree1 : checkEvTree 8 256  = true := by decide
lemma L0_evTree2 : checkEvTree 8 512  = true := by decide
lemma L0_evTree3 : checkEvTree 8 768  = true := by decide
lemma L0_evTree4 : checkEvTree 8 1024 = true := by decide
lemma L0_evTree5 : checkEvTree 8 1280 = true := by decide
lemma L0_evTree6 : checkEvTree 8 1536 = true := by decide
lemma L0_evTree7 : checkEvTree 8 1792 = true := by decide

lemma L0_checkEvTree_spec :
    ∀ d start ev11, start ≤ ev11 → ev11 < start + 2 ^ d →
      checkEvTree d start = true →
      6 ≤ pop11 ev11 → pop11 ev11 ≤ 9 → reducesToCanon13 ev11 = true
  | 0, start, ev11, hLo, hHi, hChk, hp6, hp9 => by
    have hEq : ev11 = start := by omega
    subst hEq
    unfold checkEvTree at hChk
    simp only [hp6, hp9, and_self, ↓reduceIte] at hChk
    exact hChk
  | d + 1, start, ev11, hLo, hHi, hChk, hp6, hp9 => by
    unfold checkEvTree at hChk
    rw [Bool.and_eq_true] at hChk
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    by_cases hLeft : ev11 < start + 2 ^ d
    · exact L0_checkEvTree_spec d start ev11 hLo hLeft hChk.1 hp6 hp9
    · exact L0_checkEvTree_spec d (start + 2 ^ d) ev11 (by omega) (by omega) hChk.2 hp6 hp9

lemma L0_every_ev11_reduces {ev11 : ℕ} (hLt : ev11 < 2048)
    (hp6 : 6 ≤ pop11 ev11) (hp9 : pop11 ev11 ≤ 9) :
    ∃ a ∈ agl11Units, ∃ b < 11, actEv11 a b ev11 ∈ canonEv13 := by
  have hRed : reducesToCanon13 ev11 = true := by
    by_cases h1 : ev11 < 256
    · exact L0_checkEvTree_spec 8 0 ev11 (by omega) h1 L0_evTree0 hp6 hp9
    · by_cases h2 : ev11 < 512
      · exact L0_checkEvTree_spec 8 256 ev11 (by omega) h2 L0_evTree1 hp6 hp9
      · by_cases h3 : ev11 < 768
        · exact L0_checkEvTree_spec 8 512 ev11 (by omega) h3 L0_evTree2 hp6 hp9
        · by_cases h4 : ev11 < 1024
          · exact L0_checkEvTree_spec 8 768 ev11 (by omega) h4 L0_evTree3 hp6 hp9
          · by_cases h5 : ev11 < 1280
            · exact L0_checkEvTree_spec 8 1024 ev11 (by omega) h5 L0_evTree4 hp6 hp9
            · by_cases h6 : ev11 < 1536
              · exact L0_checkEvTree_spec 8 1280 ev11 (by omega) h6 L0_evTree5 hp6 hp9
              · by_cases h7 : ev11 < 1792
                · exact L0_checkEvTree_spec 8 1536 ev11 (by omega) h7 L0_evTree6 hp6 hp9
                · exact L0_checkEvTree_spec 8 1792 ev11 (by omega) hLt L0_evTree7 hp6 hp9
  unfold reducesToCanon13 at hRed
  rw [List.any_eq_true] at hRed
  rcases hRed with ⟨a, haIn, hAnyB⟩
  rw [List.any_eq_true] at hAnyB
  rcases hAnyB with ⟨b, hbIn, hCont⟩
  exact ⟨a, haIn, b, List.mem_range.mp hbIn, List.contains_iff_mem.mp hCont⟩

end FastKernelSearch22

section AlgebraicBridges1034

lemma L1_testBit_one_shiftLeft (a b : ℕ) :
    (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

lemma L1_add_eq_lor_of_disjoint :
    ∀ {x y : ℕ}, (∀ b, (x.testBit b && y.testBit b) = false) → x + y = x ||| y := by
  intro x y
  induction hN : x + y using Nat.strong_induction_on generalizing x y with
  | ind s ih =>
    intro hDisj
    by_cases hx0 : x = 0
    · subst hx0; simp [← hN]
    · by_cases hy0 : y = 0
      · subst hy0; simp [← hN]
      · have hBit0 : (x % 2 = 0 ∨ y % 2 = 0) := by
          have h0 := hDisj 0
          rw [Nat.testBit_zero, Nat.testBit_zero] at h0
          have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
          have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
          rcases hx2 with h1 | h1 <;> rcases hy2 with h2 | h2
          · exact Or.inl h1
          · exact Or.inl h1
          · exact Or.inr h2
          · simp [h1, h2] at h0
        have hDisjDiv : ∀ b, ((x / 2).testBit b && (y / 2).testBit b) = false := by
          intro b
          have hb := hDisj (b + 1)
          simpa [Nat.testBit_succ] using hb
        have hSumLt : x / 2 + y / 2 < s := by omega
        have hIH := ih (x / 2 + y / 2) hSumLt rfl hDisjDiv
        apply Nat.eq_of_testBit_eq
        intro b
        cases b with
        | zero =>
          rw [← hN, Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
          rcases hBit0 with h1 | h2
          · have : (x + y) % 2 = y % 2 := by omega
            rw [this, h1]; simp
          · have : (x + y) % 2 = x % 2 := by omega
            rw [this, h2]; simp
        | succ k =>
          rw [← hN, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
          have hDivAdd : (x + y) / 2 = x / 2 + y / 2 := by rcases hBit0 with h1 | h2 <;> omega
          rw [hDivAdd, hIH, Nat.testBit_or]

lemma L1_vec22_get_step (d : ℕ) (v : Vec22) (r : ℕ) (hr : r < 22) :
    (Vec22.step d v).get r = v.get r + v.get ((r + 22 - d % 22) % 22) := by
  unfold Vec22.step
  have hMod : d % 22 < 22 := Nat.mod_lt d (by decide)
  generalize d % 22 = s at hMod ⊢
  interval_cases s <;> interval_cases r <;> rfl

lemma L1_vec22_anyGt_iff (q : ℕ) (v : Vec22) :
    Vec22.anyGt q v = true ↔ ∃ r < 22, q < v.get r := by
  unfold Vec22.anyGt
  simp only [Bool.or_eq_true, decide_eq_true_iff]
  constructor
  · intro h
    rcases h with (((((((((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨5, by decide, h⟩
    · exact ⟨6, by decide, h⟩
    · exact ⟨7, by decide, h⟩
    · exact ⟨8, by decide, h⟩
    · exact ⟨9, by decide, h⟩
    · exact ⟨10, by decide, h⟩
    · exact ⟨11, by decide, h⟩
    · exact ⟨12, by decide, h⟩
    · exact ⟨13, by decide, h⟩
    · exact ⟨14, by decide, h⟩
    · exact ⟨15, by decide, h⟩
    · exact ⟨16, by decide, h⟩
    · exact ⟨17, by decide, h⟩
    · exact ⟨18, by decide, h⟩
    · exact ⟨19, by decide, h⟩
    · exact ⟨20, by decide, h⟩
    · exact ⟨21, by decide, h⟩
  · rintro ⟨r, hr, hq⟩
    interval_cases r <;> simp [Vec22.get] at hq <;> tauto

lemma L1_zmod22_sub_val (r d : ZMod 22) :
    (r.val + 22 - d.val % 22) % 22 = (r - d).val := by
  revert r d; decide

lemma L1_vec22_step_finset {B : Finset (ZMod 22)} {z : ZMod 22} (hz : z ∉ B) {v : Vec22}
    (hv : ∀ r : ZMod 22, v.get r.val =
      (B.powerset.filter (fun W => (∑ y ∈ W, y) = r)).card) :
    ∀ r : ZMod 22, (Vec22.step z.val v).get r.val =
      ((insert z B).powerset.filter (fun W => (∑ y ∈ W, y) = r)).card := by
  intro r
  rw [L1_vec22_get_step z.val v r.val (ZMod.val_lt r), L1_zmod22_sub_val r z, hv r, hv (r - z)]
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
  have hInj : Set.InjOn (insert z) (F1 : Set (Finset (ZMod 22))) := by
    intro U1 h1 U2 h2 hEq
    have hn1 : z ∉ U1 := fun h => hz (Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1 h)
    have hn2 : z ∉ U2 := fun h => hz (Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1 h)
    have hEr := congrArg (fun T : Finset (ZMod 22) => T.erase z) hEq
    simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using hEr
  rw [hSplit, Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injOn hInj]

lemma L1_dpMaskShift22_eq_card (mask s0 : ℕ) (hs0 : s0 < 22) :
    let S22 : Finset (ZMod 22) :=
      ((Finset.range 22).filter (fun x => mask.testBit x = true)).image (fun x : ℕ => (x : ZMod 22))
    let B22 : Finset (ZMod 22) := (S22.erase (s0 : ZMod 22)).image (fun u => u - (s0 : ZMod 22))
    ∀ r : ZMod 22,
      (dpMaskShift22 mask s0).get r.val =
        (B22.powerset.filter (fun W => (∑ y ∈ W, y) = r)).card := by
  intro S22 B22
  have hInd : ∀ (k : ℕ), k ≤ 22 →
      let Bk : Finset (ZMod 22) :=
        (((Finset.range k).filter (fun x => x ≠ s0 ∧ mask.testBit x = true)).image
          (fun x : ℕ => (x : ZMod 22) - (s0 : ZMod 22)))
      ∀ r : ZMod 22,
        (dpMaskShiftAux mask s0 k Vec22.init).get r.val =
          (Bk.powerset.filter (fun W => (∑ y ∈ W, y) = r)).card := by
    intro k hk
    induction k with
    | zero =>
      intro Bk r
      dsimp only [dpMaskShiftAux, Bk]
      simp only [Finset.range_zero, Finset.filter_empty, Finset.image_empty, Finset.powerset_empty]
      by_cases hr0 : r = 0
      · subst hr0; decide
      · have hv0 : r.val ≠ 0 := fun h => hr0 ((ZMod.val_eq_zero r).mp h)
        have hvLt : r.val < 22 := ZMod.val_lt r
        have hGet0 : Vec22.init.get r.val = 0 := by interval_cases r.val <;> first | contradiction | rfl
        rw [hGet0]
        have hEmp : (({∅} : Finset (Finset (ZMod 22))).filter (fun W => (∑ y ∈ W, y) = r)) = ∅ := by
          ext W; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          rintro rfl; simpa using Ne.symm hr0
        rw [hEmp, Finset.card_empty]
    | succ m ih =>
      intro Bk1 r
      have hIH := ih (by omega)
      set Bm : Finset (ZMod 22) :=
        ((Finset.range m).filter (fun x => x ≠ s0 ∧ mask.testBit x = true)).image
          (fun x : ℕ => (x : ZMod 22) - (s0 : ZMod 22))
      dsimp only [dpMaskShiftAux]
      split_ifs with hCond
      · set dm : ZMod 22 := (m : ZMod 22) - (s0 : ZMod 22)
        have hBkEq : Bk1 = insert dm Bm := by
          dsimp only [Bk1, Bm, dm]; rw [Finset.range_add_one, Finset.filter_insert]; simp [hCond]
        rw [hBkEq]
        have hdmNot : dm ∉ Bm := by
          intro hIn
          rcases Finset.mem_image.mp hIn with ⟨x, hxF, hxEq⟩
          have hxLt : x < m := Finset.mem_range.mp (Finset.mem_filter.mp hxF).1
          have hCastEq : (x : ZMod 22) = (m : ZMod 22) := sub_left_inj.mp hxEq
          have hValEq := congrArg ZMod.val hCastEq
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hValEq
          omega
        have hDmVal : (m + 22 - s0) % 22 = dm.val := by
          have hmV : ((m : ZMod 22)).val = m := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have hsV : ((s0 : ZMod 22)).val = s0 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hs0]
          have hSub := L1_zmod22_sub_val (m : ZMod 22) (s0 : ZMod 22)
          rw [hmV, hsV, Nat.mod_eq_of_lt hs0] at hSub; exact hSub
        rw [hDmVal]
        exact L1_vec22_step_finset hdmNot hIH r
      · have hBkEq : Bk1 = Bm := by
          dsimp only [Bk1, Bm]; rw [Finset.range_add_one, Finset.filter_insert]; simp [hCond]
        rw [hBkEq]; exact hIH r
  have h22 := hInd 22 le_rfl
  have hBEq : (((Finset.range 22).filter (fun x => x ≠ s0 ∧ mask.testBit x = true)).image
      (fun x : ℕ => (x : ZMod 22) - (s0 : ZMod 22))) = B22 := by
    dsimp only [B22, S22]
    ext d; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨x, ⟨hx22, hxs0, hxBit⟩, rfl⟩
      refine ⟨(x : ZMod 22), ⟨fun hEq => hxs0 ?_, ⟨x, ⟨hx22, hxBit⟩, rfl⟩⟩, rfl⟩
      have hV := congrArg ZMod.val hEq
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx22, Nat.mod_eq_of_lt hs0] at hV
    · rintro ⟨u, ⟨huNe, ⟨x, ⟨hx22, hxBit⟩, rfl⟩⟩, rfl⟩
      exact ⟨x, ⟨hx22, fun h => huNe (h ▸ rfl), hxBit⟩, rfl⟩
  intro r
  simpa [dpMaskShift22, hBEq] using h22 r

def setOfMask22 (mask : ℕ) : Finset (ZMod 22) :=
  ((Finset.range 22).filter (fun x => mask.testBit x = true)).image (fun x : ℕ => (x : ZMod 22))

lemma L1_mem_setOfMask22 {mask x : ℕ} (hx : x < 22) :
    (x : ZMod 22) ∈ setOfMask22 mask ↔ mask.testBit x = true := by
  unfold setOfMask22
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨w, ⟨hw22, hwB⟩, hwEq⟩
    have hV := congrArg ZMod.val hwEq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hw22, Nat.mod_eq_of_lt hx] at hV
    subst hV; exact hwB
  · intro hB; exact ⟨x, ⟨hx, hB⟩, rfl⟩

lemma L1_allOddPicksKilledInc_sound :
    ∀ (kOdd nOdd mask0 : ℕ) (v0 : Vec22) (O : Finset ℕ),
      nOdd ≤ 11 → mask0.testBit 0 = true →
      (∀ j < nOdd, mask0.testBit (2 * j + 1) = false) →
      (∀ r : ZMod 22, v0.get r.val =
        (((setOfMask22 mask0).erase 0).powerset.filter (fun W => (∑ y ∈ W, y) = r)).card) →
      (∀ j ∈ O, j < nOdd) → O.card = kOdd →
      allOddPicksKilledInc kOdd nOdd mask0 v0 = true →
      let maskF := mask0 ||| (∑ j ∈ O, 1 <<< (2 * j + 1))
      ∃ s0 < 22, maskF.testBit s0 = true ∧ Vec22.anyGt 47 (dpMaskShift22 maskF s0) = true
  | 0, nOdd, mask0, v0, O, _, hBit0, _, hv0, _, hOCard0, hAll => by
    have hOEmp : O = ∅ := Finset.card_eq_zero.mp hOCard0
    subst hOEmp
    simp only [Finset.sum_empty, Nat.or_zero]
    unfold allOddPicksKilledInc at hAll
    rw [Bool.or_eq_true] at hAll
    rcases hAll with hV0Gt | hMK
    · refine ⟨0, by decide, hBit0, ?_⟩
      obtain ⟨r, hr22, hGt⟩ := (L1_vec22_anyGt_iff 47 v0).mp hV0Gt
      refine (L1_vec22_anyGt_iff 47 _).mpr ⟨r, hr22, ?_⟩
      let rZ : ZMod 22 := (r : ZMod 22)
      have hrVal : rZ.val = r := by dsimp only [rZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr22]
      have hDp := L1_dpMaskShift22_eq_card mask0 0 (by decide) rZ
      have hv0r := hv0 rZ
      have hImg0 : ((setOfMask22 mask0).erase 0).image (fun u : ZMod 22 => u - 0) =
          (setOfMask22 mask0).erase 0 := by ext u; simp
      rw [hrVal] at hDp hv0r
      change (dpMaskShift22 mask0 0).get r =
        ((((setOfMask22 mask0).erase ((0 : ℕ) : ZMod 22)).image (fun u => u - ((0 : ℕ) : ZMod 22))).powerset.filter
          (fun W => (∑ y ∈ W, y) = rZ)).card at hDp
      rw [Nat.cast_zero, hImg0, ← hv0r] at hDp
      omega
    · have hEx : ∀ k ≤ 22, checkShiftsAux 47 mask0 k = true →
          ∃ s0 < k, mask0.testBit s0 = true ∧ Vec22.anyGt 47 (dpMaskShift22 mask0 s0) = true := by
        intro k hk; induction k with
        | zero => simp [checkShiftsAux]
        | succ m ih =>
          unfold checkShiftsAux; simp only [Bool.or_eq_true, Bool.and_eq_true]
          rintro (⟨hB, hA⟩ | hR)
          · exact ⟨m, by omega, hB, hA⟩
          · obtain ⟨s0, hs0, hB, hA⟩ := ih (by omega) hR; exact ⟨s0, by omega, hB, hA⟩
      exact hEx 22 le_rfl hMK
  | kOdd + 1, 0, _, _, O, _, _, _, _, hOLt0, hOCard, _ => by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < O.card)
    exact False.elim (Nat.not_lt_zero j (hOLt0 j hj))
  | kOdd + 1, nOdd + 1, mask0, v0, O, hnLe, hBit0, hNoOdd, hv0, hOLt, hOCard, hAll => by
    have hSubR : O ⊆ Finset.range (nOdd + 1) := fun j hj => Finset.mem_range.mpr (hOLt j hj)
    have hCardLe : kOdd + 1 ≤ nOdd + 1 := by have := Finset.card_le_card hSubR; simpa [hOCard] using this
    unfold allOddPicksKilledInc at hAll
    have hNotLt : ¬(nOdd + 1 < kOdd + 1) := by omega
    simp only [hNotLt, ↓reduceIte] at hAll
    by_cases hEarly : Vec22.anyGt 47 v0 = true
    · set maskF := mask0 ||| (∑ j ∈ O, 1 <<< (2 * j + 1))
      have hBit0F : maskF.testBit 0 = true := by dsimp only [maskF]; rw [Nat.testBit_or, hBit0]; rfl
      refine ⟨0, by decide, hBit0F, ?_⟩
      obtain ⟨r, hr22, hGt⟩ := (L1_vec22_anyGt_iff 47 v0).mp hEarly
      refine (L1_vec22_anyGt_iff 47 _).mpr ⟨r, hr22, ?_⟩
      let rZ : ZMod 22 := (r : ZMod 22)
      have hrVal : rZ.val = r := by dsimp only [rZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr22]
      have hDp := L1_dpMaskShift22_eq_card maskF 0 (by decide) rZ
      have hv0r := hv0 rZ
      rw [hrVal] at hDp hv0r
      have hSubM : setOfMask22 mask0 ⊆ setOfMask22 maskF := by
        intro u hu
        have huEq : ((u.val : ℕ) : ZMod 22) = u := ZMod.natCast_zmod_val u
        rw [← huEq, L1_mem_setOfMask22 (ZMod.val_lt u)] at hu ⊢
        dsimp only [maskF]; rw [Nat.testBit_or, hu]; rfl
      have hSubEr : (setOfMask22 mask0).erase 0 ⊆ (setOfMask22 maskF).erase 0 :=
        Finset.erase_subset_erase 0 hSubM
      have hImg0 : ((setOfMask22 maskF).erase 0).image (fun u : ZMod 22 => u - 0) =
          (setOfMask22 maskF).erase 0 := by ext u; simp
      have hMonoCard : (((setOfMask22 mask0).erase 0).powerset.filter (fun W => (∑ y ∈ W, y) = rZ)).card ≤
          (((setOfMask22 maskF).erase 0).powerset.filter (fun W => (∑ y ∈ W, y) = rZ)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.powerset_mono.mpr hSubEr))
      change (dpMaskShift22 maskF 0).get r =
        ((((setOfMask22 maskF).erase ((0 : ℕ) : ZMod 22)).image (fun u => u - ((0 : ℕ) : ZMod 22))).powerset.filter
          (fun W => (∑ y ∈ W, y) = rZ)).card at hDp
      rw [Nat.cast_zero, hImg0] at hDp; omega
    · simp only [hEarly, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hAll
      by_cases hTop : nOdd ∈ O
      · set O' := O.erase nOdd
        have hSumSplit : (∑ j ∈ O, 1 <<< (2 * j + 1)) = (1 <<< (2 * nOdd + 1)) + ∑ j ∈ O', 1 <<< (2 * j + 1) := by
          conv_lhs => rw [← Finset.insert_erase hTop, Finset.sum_insert (Finset.notMem_erase nOdd O)]
        have hDisjBits : ∀ b : ℕ, ((1 <<< (2 * nOdd + 1)).testBit b && (∑ j ∈ O', 1 <<< (2 * j + 1)).testBit b) = false := by
          intro b
          rw [L1_testBit_one_shiftLeft]
          by_cases hb : 2 * nOdd + 1 = b
          · subst hb
            have hSumLt : (∑ j ∈ O', 1 <<< (2 * j + 1)) < 2 ^ (2 * nOdd + 1) := by
              have hSub : O' ⊆ Finset.range nOdd := fun j hj => by
                have h1 := hOLt j (Finset.mem_of_mem_erase hj)
                have h2 := (Finset.mem_erase.mp hj).1; exact Finset.mem_range.mpr (by omega)
              have hLeR : (∑ j ∈ O', 1 <<< (2 * j + 1)) ≤ ∑ j ∈ Finset.range nOdd, 2 ^ (2 * j + 1) := by
                calc (∑ j ∈ O', 1 <<< (2 * j + 1))
                    = ∑ j ∈ O', 2 ^ (2 * j + 1) := Finset.sum_congr rfl (fun j _ => by simp [Nat.shiftLeft_eq])
                  _ ≤ ∑ j ∈ Finset.range nOdd, 2 ^ (2 * j + 1) :=
                      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
              have hGeom : ∀ m : ℕ, (∑ j ∈ Finset.range m, 2 ^ (2 * j + 1)) < 2 ^ (2 * m + 1) := by
                intro m; induction m with
                | zero => decide
                | succ t iht =>
                  rw [Finset.sum_range_succ]
                  have : 2 ^ (2 * (t + 1) + 1) = 4 * 2 ^ (2 * t + 1) := by
                    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow_add]; ring
                  omega
              exact lt_of_le_of_lt hLeR (hGeom nOdd)
            rw [Nat.testBit_eq_false_of_lt hSumLt, Bool.and_false]
          · simp [hb]
        have hOrAdd : (1 <<< (2 * nOdd + 1)) + (∑ j ∈ O', 1 <<< (2 * j + 1)) =
            (1 <<< (2 * nOdd + 1)) ||| (∑ j ∈ O', 1 <<< (2 * j + 1)) :=
          L1_add_eq_lor_of_disjoint hDisjBits
        have hMaskEq : mask0 ||| (∑ j ∈ O, 1 <<< (2 * j + 1)) =
            (mask0 ||| (1 <<< (2 * nOdd + 1))) ||| (∑ j ∈ O', 1 <<< (2 * j + 1)) := by
          rw [hSumSplit, hOrAdd, Nat.lor_assoc]
        let oddVal := 2 * nOdd + 1
        have hOddLt22 : oddVal < 22 := by dsimp only [oddVal]; omega
        let zOdd : ZMod 22 := (oddVal : ZMod 22)
        have hzOddVal : zOdd.val = oddVal := by dsimp only [zOdd]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hOddLt22]
        have hzOddNe0 : zOdd ≠ 0 := by
          intro h0; have hV := congrArg ZMod.val h0; rw [hzOddVal, ZMod.val_zero] at hV; dsimp only [oddVal] at hV; omega
        have hzOddNotIn : zOdd ∉ setOfMask22 mask0 := by
          intro hIn; rw [L1_mem_setOfMask22 hOddLt22] at hIn
          have hF := hNoOdd nOdd (by omega); simp [oddVal, hF] at hIn
        have hSetIns : setOfMask22 (mask0 ||| (1 <<< oddVal)) = insert zOdd (setOfMask22 mask0) := by
          ext u; have huEq : ((u.val : ℕ) : ZMod 22) = u := ZMod.natCast_zmod_val u
          rw [← huEq, L1_mem_setOfMask22 (ZMod.val_lt u), Finset.mem_insert,
            L1_mem_setOfMask22 (ZMod.val_lt u), Nat.testBit_or, L1_testBit_one_shiftLeft,
            Bool.or_eq_true, decide_eq_true_iff]
          constructor
          · rintro (hM | hEq)
            · exact Or.inr hM
            · left; apply ZMod.val_injective 22
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt u), hzOddVal]; exact hEq.symm
          · rintro (hEq | hM)
            · right; have hV := congrArg ZMod.val hEq
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt u), hzOddVal] at hV; exact hV.symm
            · exact Or.inl hM
        have hErIns : (setOfMask22 (mask0 ||| (1 <<< oddVal))).erase 0 =
            insert zOdd ((setOfMask22 mask0).erase 0) := by
          rw [hSetIns, Finset.erase_insert_of_ne hzOddNe0]
        have hv0New : ∀ r : ZMod 22, (Vec22.step oddVal v0).get r.val =
            (((setOfMask22 (mask0 ||| (1 <<< oddVal))).erase 0).powerset.filter (fun W => (∑ y ∈ W, y) = r)).card := by
          intro r; rw [hErIns, ← hzOddVal]
          exact L1_vec22_step_finset (fun h => hzOddNotIn (Finset.mem_of_mem_erase h)) hv0 r
        have hRes := L1_allOddPicksKilledInc_sound kOdd nOdd (mask0 ||| (1 <<< oddVal))
          (Vec22.step oddVal v0) O' (by omega)
          (by rw [Nat.testBit_or, hBit0]; rfl)
          (fun j hj => by
            rw [Nat.testBit_or, hNoOdd j (by omega), L1_testBit_one_shiftLeft]
            have hNe : oddVal ≠ 2 * j + 1 := by dsimp only [oddVal]; omega
            simp [hNe])
          hv0New
          (fun j hj => by
            have h1 := hOLt j (Finset.mem_of_mem_erase hj)
            have h2 := (Finset.mem_erase.mp hj).1; omega)
          (by rw [Finset.card_erase_of_mem hTop, hOCard]; rfl) hAll.1
        dsimp only at hRes ⊢
        rwa [hMaskEq]
      · exact L1_allOddPicksKilledInc_sound (kOdd + 1) nOdd mask0 v0 O (by omega) hBit0
          (fun j hj => hNoOdd j (by omega)) hv0
          (fun j hj => by have h1 := hOLt j hj; have h2 : j ≠ nOdd := fun h => hTop (h ▸ hj); omega)
          hOCard hAll.2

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

/-- Universal Double-Disjointness Lemma: in any `ValidFonSet N n A` with `0 ∈ A`, for any `a ∈ A.erase 0`
    with `2 * a ≠ 0` and any subset `W ⊆ A.erase 0`, we NEVER have `2 * a = ∑ x ∈ W, x`! -/
lemma L2_double_not_subset_sum {N n : ℕ} {A : Finset (ZMod N)}
    (hValid : ValidFonSet N n A) (h0 : (0 : ZMod N) ∈ A)
    {a : ZMod N} (ha : a ∈ A.erase 0) (h2a : 2 * a ≠ 0)
    {W : Finset (ZMod N)} (hW : W ⊆ A.erase 0) :
    2 * a ≠ ∑ x ∈ W, x := by
  intro hEq
  have haA : a ∈ A := (Finset.mem_erase.mp ha).2
  have haNe0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  by_cases haW : a ∈ W
  · have hSumW : (∑ x ∈ W, x) = a + ∑ x ∈ W.erase a, x := by
      conv_lhs => rw [← Finset.insert_erase haW, Finset.sum_insert (Finset.notMem_erase a W)]
    have hEqSing : (∑ x ∈ ({a} : Finset (ZMod N)), x) = ∑ x ∈ W.erase a, x := by
      rw [Finset.sum_singleton]; rw [hSumW] at hEq; linear_combination hEq
    have hSingEq := L2_powerset_inj hValid h0
      (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ha))
      (Finset.mem_powerset.mpr ((Finset.erase_subset a W).trans hW)) hEqSing
    have : a ∈ W.erase a := hSingEq ▸ Finset.mem_singleton_self a
    exact (Finset.notMem_erase a W) this
  · by_cases hW0 : W.card = 0
    · rw [Finset.card_eq_zero.mp hW0, Finset.sum_empty] at hEq; exact h2a hEq
    · by_cases hW1 : W.card = 1
      · obtain ⟨b, hbEq⟩ := Finset.card_eq_one.mp hW1
        subst hbEq
        rw [Finset.sum_singleton] at hEq
        have hbIn : b ∈ A.erase 0 := hW (Finset.mem_singleton_self b)
        have hbNe0 : b ≠ 0 := (Finset.mem_erase.mp hbIn).1
        have hbA : b ∈ A := (Finset.mem_erase.mp hbIn).2
        set R := (A.erase 0).erase b
        let M : Multiset (ZMod N) := a ::ₘ a ::ₘ R.val
        have hSupp : ∀ x ∈ M, x ∈ A := by
          intro x hx; simp only [M, Multiset.mem_cons, Finset.mem_val] at hx
          rcases hx with rfl | rfl | hxR
          · exact haA
          · exact haA
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxR)
        have hCard : M.card = n := by
          simp only [M, Multiset.card_cons, ← Finset.card_def, R]
          rw [Finset.card_erase_of_mem hbIn, Finset.card_erase_of_mem h0, hValid.1]
          have : 2 ≤ n := by
            have := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr hbA⟩)
            rw [Finset.card_insert_of_notMem (by simp [hbNe0.symm]), Finset.card_singleton, hValid.1] at this; exact this
          omega
        have hSum : M.sum = ∑ x ∈ A, x := by
          have hSumA : (∑ x ∈ A, x) = 0 + b + ∑ x ∈ R, x := by
            have h1 : (∑ x ∈ A, x) = 0 + ∑ x ∈ A.erase 0, x := by
              conv_lhs => rw [← Finset.insert_erase h0, Finset.sum_insert (Finset.notMem_erase 0 A)]
            have h2 : (∑ x ∈ A.erase 0, x) = b + ∑ x ∈ R, x := by
              dsimp only [R]; conv_lhs => rw [← Finset.insert_erase hbIn, Finset.sum_insert (Finset.notMem_erase b _)]
            rw [h1, h2]; ring
          simp only [M, Multiset.sum_cons, L2_finset_val_sum]; rw [hSumA, ← hEq]; ring
        have hMA : M = A.val := hValid.2 M hSupp hCard hSum
        have h0NotM : (0 : ZMod N) ∉ M := by
          simp only [M, Multiset.mem_cons, Finset.mem_val, not_or]
          exact ⟨haNe0.symm, haNe0.symm, fun hR => (Finset.notMem_erase 0 A) (Finset.mem_of_mem_erase hR)⟩
        exact h0NotM (hMA ▸ Finset.mem_def.mp h0)
      · have hWGe2 : 2 ≤ W.card := by omega
        have hW_A : W ⊆ A := hW.trans (Finset.erase_subset 0 A)
        let M : Multiset (ZMod N) := Multiset.replicate (W.card - 2) 0 + (a ::ₘ a ::ₘ 0) + (A \ W).val
        have hUnion : W ∪ (A \ W) = A := Finset.union_sdiff_of_subset hW_A
        have hDisj : Disjoint W (A \ W) := Finset.disjoint_sdiff
        have hSupp : ∀ x ∈ M, x ∈ A := by
          intro x hx; simp only [M, Multiset.mem_add, Multiset.mem_cons, Multiset.notMem_zero,
            or_false, Finset.mem_val] at hx
          rcases hx with (hRep | (rfl | rfl)) | hRest
          · rw [(Multiset.mem_replicate.mp hRep).2]; exact h0
          · exact haA
          · exact haA
          · exact (Finset.mem_sdiff.mp hRest).1
        have hCard : M.card = n := by
          have hWA : W.card + (A \ W).card = n := by
            rw [← Finset.card_union_of_disjoint hDisj, hUnion, hValid.1]
          simp only [M, Multiset.card_add, Multiset.card_replicate, Multiset.card_cons,
            Multiset.card_zero, ← Finset.card_def]; omega
        have hValA : A.val = W.val + (A \ W).val := by
          ext x; rw [Multiset.count_add]
          by_cases hxA : x ∈ A
          · rw [Multiset.count_eq_one_of_mem A.nodup hxA]
            by_cases hxW : x ∈ W
            · rw [Multiset.count_eq_one_of_mem W.nodup hxW,
                  Multiset.count_eq_zero.mpr (fun h => (Finset.mem_sdiff.mp h).2 hxW)]
            · rw [Multiset.count_eq_zero.mpr hxW,
                  Multiset.count_eq_one_of_mem (A \ W).nodup (Finset.mem_sdiff.mpr ⟨hxA, hxW⟩)]
          · rw [Multiset.count_eq_zero.mpr hxA,
              Multiset.count_eq_zero.mpr (fun h => hxA (hW_A h)),
              Multiset.count_eq_zero.mpr (fun h => hxA (Finset.mem_sdiff.mp h).1)]
        have hSum : M.sum = ∑ x ∈ A, x := by
          rw [← L2_finset_val_sum A, hValA]
          dsimp only [M]
          simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add,
            Multiset.sum_cons, Multiset.sum_zero, add_zero]
          rw [L2_finset_val_sum W, ← hEq]; ring
        have hMA : M = A.val := hValid.2 M hSupp hCard hSum
        have hCntM : Multiset.count a M ≥ 3 := by
          have haRest : a ∈ A \ W := Finset.mem_sdiff.mpr ⟨haA, haW⟩
          have hC1 : Multiset.count a (A \ W).val = 1 := Multiset.count_eq_one_of_mem (A \ W).nodup haRest
          have hC2 : Multiset.count a (a ::ₘ a ::ₘ (0 : Multiset (ZMod N))) = 2 := by simp
          dsimp only [M]; rw [Multiset.count_add, Multiset.count_add, hC2, hC1]; omega
        have hCntA : Multiset.count a A.val = 1 := Multiset.count_eq_one_of_mem A.nodup haA
        rw [hMA] at hCntM; omega

/-- Direct Zero-`N_min(10)` Proof of `c_2(A, p) ≤ 9` on `N = 1,034`:
    `512` distinct even subset sums + `9` distinct even doubles = `521 > 517 = |2 * ZMod 1034|`! -/
lemma L2_n1034_parity_le_9 {A : Finset (ZMod 1034)} (hValid : ValidFonSet 1034 11 A) (p : ℕ) :
    (A.filter (fun x : ZMod 1034 => x.val % 2 = p)).card ≤ 9 := by
  by_contra hGt9
  set Ap := A.filter (fun x : ZMod 1034 => x.val % 2 = p)
  obtain ⟨a0, ha0Ap⟩ := Finset.card_pos.mp (by omega : 0 < Ap.card)
  rcases Finset.mem_filter.mp ha0Ap with ⟨ha0A, ha0Par⟩
  obtain ⟨h0', hVal'⟩ := L2_translate_zero hValid ha0A
  set A' := A.map (translateZeroEmb a0)
  have hSubEven : ∀ x ∈ Ap, (translateZeroEmb a0 x).val % 2 = 0 := by
    intro x hx
    have hxPar : x.val % 2 = p := (Finset.mem_filter.mp hx).2
    have hAdd : a0 + translateZeroEmb a0 x = x := by
      simp only [translateZeroEmb, Function.Embedding.coeFn_mk]; ring
    have hVal : x.val = (a0.val + (translateZeroEmb a0 x).val) % 1034 := by
      conv_lhs => rw [← hAdd]
      exact ZMod.val_add a0 (translateZeroEmb a0 x)
    have hMod2 : x.val % 2 = (a0.val + (translateZeroEmb a0 x).val) % 2 := by
      rw [hVal, Nat.mod_mod_of_dvd _ ⟨517, by decide⟩]
    omega
  set BevAll := (Ap.erase a0).map (translateZeroEmb a0)
  have hBevGe9 : 9 ≤ BevAll.card := by
    dsimp only [BevAll]; rw [Finset.card_map, Finset.card_erase_of_mem ha0Ap]; omega
  obtain ⟨B9, hB9Sub, hB9Card⟩ := Finset.exists_subset_card_eq hBevGe9
  have hB9SubEr : B9 ⊆ A'.erase 0 := by
    intro z hz
    rcases Finset.mem_map.mp (hB9Sub hz) with ⟨x, hxEr, rfl⟩
    refine Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.mem_erase.mp hxEr).1,
      Finset.mem_map.mpr ⟨x, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxEr)).1, rfl⟩⟩
  have hB9Even : ∀ z ∈ B9, z.val % 2 = 0 := by
    intro z hz; rcases Finset.mem_map.mp (hB9Sub hz) with ⟨x, hxEr, rfl⟩
    exact hSubEven x (Finset.mem_of_mem_erase hxEr)
  set Ev1034 : Finset (ZMod 1034) := (Finset.univ : Finset (ZMod 1034)).filter (fun z => z.val % 2 = 0)
  have hEvCard : Ev1034.card = 517 := by
    let f : Fin 517 → ZMod 1034 := fun k => ((2 * k.val : ℕ) : ZMod 1034)
    have hfInj : Function.Injective f := by
      intro k1 k2 hEq; have hV := congrArg ZMod.val hEq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hV
      exact Fin.ext (by omega)
    have hImg : (Finset.univ : Finset (Fin 517)).image f = Ev1034 := by
      ext z; simp only [Ev1034, f, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨k, rfl⟩
        have hkLt : 2 * k.val < 1034 := by omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkLt]; omega
      · intro hEv; have hzLt := ZMod.val_lt z
        refine ⟨⟨z.val / 2, by omega⟩, ZMod.val_injective 1034 ?_⟩
        have hzDiv : 2 * (z.val / 2) < 1034 := by omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hzDiv]; omega
    rw [← hImg, Finset.card_image_of_injective _ hfInj, Finset.card_fin]
  have hSumEven : ∀ W ⊆ B9, (∑ x ∈ W, x).val % 2 = 0 := by
    intro W hW; induction W using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, ZMod.val_add, Nat.mod_mod_of_dvd _ ⟨517, by decide⟩]
      have haE := hB9Even a (hW (Finset.mem_cons_self a s))
      have hsE := ih (fun x hx => hW (Finset.mem_cons_of_mem hx))
      omega
  set Sig := B9.powerset.image (fun W => ∑ x ∈ W, x)
  set Dbl := B9.image (fun a => 2 * a)
  have hSigCard : Sig.card = 512 := by
    have hInjS : Set.InjOn (fun W : Finset (ZMod 1034) => ∑ x ∈ W, x) ↑(B9.powerset) :=
      fun W1 h1 W2 h2 hE => L2_powerset_inj hVal' h0'
        (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h1).trans hB9SubEr))
        (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h2).trans hB9SubEr)) hE
    rw [Finset.card_image_of_injOn hInjS, Finset.card_powerset, hB9Card]
    norm_num
  have hDblInj : Set.InjOn (fun a : ZMod 1034 => 2 * a) ↑B9 := by
    intro a ha b hb hEq
    have hVal2 : ∀ z : ZMod 1034, (2 * z).val = if z.val < 517 then 2 * z.val else 2 * z.val - 1034 := by
      intro z
      have hzLt := ZMod.val_lt z
      rw [two_mul, ZMod.val_add]
      split_ifs with h517
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have hSub : z.val + z.val = 1034 + (2 * z.val - 1034) := by omega
        rw [hSub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hV := congrArg ZMod.val hEq
    rw [hVal2 a, hVal2 b] at hV
    have haE := hB9Even a ha; have hbE := hB9Even b hb
    have haLt := ZMod.val_lt a; have hbLt := ZMod.val_lt b
    split_ifs at hV <;> exact ZMod.val_injective 1034 (by omega)
  have hDblCard : Dbl.card = 9 := by rw [Finset.card_image_of_injOn hDblInj, hB9Card]
  have hDisjSD : Disjoint Sig Dbl := by
    rw [Finset.disjoint_left]; intro z hS hD
    rcases Finset.mem_image.mp hS with ⟨W, hWP, rfl⟩
    rcases Finset.mem_image.mp hD with ⟨a, haB9, haEq⟩
    have h2aNe0 : 2 * a ≠ 0 := by
      intro h0
      have hV := congrArg ZMod.val h0
      rw [two_mul, ZMod.val_add, ZMod.val_zero] at hV
      have haE := hB9Even a haB9; have haLt := ZMod.val_lt a
      have haNe0 : a ≠ 0 := (Finset.mem_erase.mp (hB9SubEr haB9)).1
      have haV0 : a.val ≠ 0 := fun h => haNe0 (ZMod.val_injective 1034 h)
      omega
    exact L2_double_not_subset_sum hVal' h0' (hB9SubEr haB9) h2aNe0
      ((Finset.mem_powerset.mp hWP).trans hB9SubEr) haEq
  have hSubEv : Sig ∪ Dbl ⊆ Ev1034 := by
    intro z hz; simp only [Ev1034, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.mp hz with hS | hD
    · rcases Finset.mem_image.mp hS with ⟨W, hWP, rfl⟩; exact hSumEven W (Finset.mem_powerset.mp hWP)
    · rcases Finset.mem_image.mp hD with ⟨a, _, rfl⟩
      rw [two_mul, ZMod.val_add, Nat.mod_mod_of_dvd _ ⟨517, by decide⟩]; omega
  have h521 := Finset.card_le_card hSubEv
  rw [Finset.card_union_of_disjoint hDisjSD, hSigCard, hDblCard, hEvCard] at h521
  omega

lemma L2_fiber22_in_1034_card (r : Fin 22) :
    ((Finset.univ : Finset (ZMod 1034)).filter (fun z => z.val % 22 = r.val)).card = 47 := by
  let f : Fin 47 → ZMod 1034 := fun k => ((22 * k.val + r.val : ℕ) : ZMod 1034)
  have hfInj : Function.Injective f := by
    intro k1 k2 hEq
    have hV := congrArg ZMod.val hEq
    have h1 : 22 * k1.val + r.val < 1034 := by omega
    have h2 : 22 * k2.val + r.val < 1034 := by omega
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hV
    exact Fin.ext (by omega)
  have hImg : (Finset.univ : Finset (Fin 47)).image f =
      (Finset.univ : Finset (ZMod 1034)).filter (fun z => z.val % 22 = r.val) := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨k, rfl⟩
      have h1 : 22 * k.val + r.val < 1034 := by omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1]; have := r.isLt; omega
    · intro hMod
      have hzLt := ZMod.val_lt z
      refine ⟨⟨z.val / 22, by omega⟩, ?_⟩
      apply ZMod.val_injective 1034
      have h1 : 22 * (z.val / 22) + r.val < 1034 := by omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1]; omega
  rw [← hImg, Finset.card_image_of_injective _ hfInj, Finset.card_fin]

lemma L2_nat_mod1034_cast22 (m : ℕ) : (((m % 1034 : ℕ) : ZMod 22)) = (m : ZMod 22) := by
  have hDM : (m : ZMod 22) = (((1034 * (m / 1034) + m % 1034 : ℕ) : ZMod 22)) := by
    rw [Nat.div_add_mod]
  rw [hDM]; push_cast; rw [show (1034 : ZMod 22) = 0 by decide, zero_mul, zero_add]

lemma L2_pi22_sub (x a0 : ZMod 1034) :
    (((translateZeroEmb a0 x).val : ℕ) : ZMod 22) =
      ((x.val : ℕ) : ZMod 22) - ((a0.val : ℕ) : ZMod 22) := by
  have hAdd : a0 + translateZeroEmb a0 x = x := by
    simp only [translateZeroEmb, Function.Embedding.coeFn_mk]; ring
  have hVal : x.val = (a0.val + (translateZeroEmb a0 x).val) % 1034 := by
    conv_lhs => rw [← hAdd]
    exact ZMod.val_add a0 (translateZeroEmb a0 x)
  have hCast : ((x.val : ℕ) : ZMod 22) =
      ((a0.val : ℕ) : ZMod 22) + (((translateZeroEmb a0 x).val : ℕ) : ZMod 22) := by
    rw [hVal, L2_nat_mod1034_cast22]; push_cast; rfl
  linear_combination -hCast

lemma L2_pi22_sum {S : Finset (ZMod 1034)} :
    ((((∑ z ∈ S, z).val : ℕ) : ZMod 22)) = ∑ z ∈ S, ((z.val : ℕ) : ZMod 22) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ZMod.val_add, L2_nat_mod1034_cast22]
    push_cast; rw [ih]

lemma L2_pi22_inj_and_all22_fiber_bound {A : Finset (ZMod 1034)} (hValid : ValidFonSet 1034 11 A) :
    let π22 : ZMod 1034 → ZMod 22 := fun x => ((x.val : ℕ) : ZMod 22)
    Set.InjOn π22 ↑A ∧
    ∀ s0 ∈ A.image π22, ∀ r : ZMod 22,
      (((((A.image π22).erase s0).image (fun u => u - s0)).powerset).filter
        (fun W => (∑ y ∈ W, y) = r)).card ≤ 47 := by
  intro π22
  have hInj : Set.InjOn π22 ↑A := by
    intro x hx y hy hPiEq
    by_contra hxy
    obtain ⟨h0', hVal'⟩ := L2_translate_zero hValid hy
    set B' := (A.map (translateZeroEmb y)).erase 0
    have hB'Card : B'.card = 10 := by rw [Finset.card_erase_of_mem h0', hVal'.1]
    let b0 : ZMod 1034 := translateZeroEmb y x
    have hb0B' : b0 ∈ B' :=
      Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hxy, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
    have hb0Mod0 : b0.val % 22 = 0 := by
      have hPi0 : π22 b0 = 0 := by
        dsimp only [π22, b0]; rw [L2_pi22_sub]; exact sub_eq_zero.mpr hPiEq
      have hV0 := congrArg ZMod.val hPi0
      dsimp only [π22] at hV0
      rw [ZMod.val_natCast, ZMod.val_zero] at hV0
      exact hV0
    set B_out := B'.erase b0
    have hOutCard : B_out.card = 9 := by rw [Finset.card_erase_of_mem hb0B', hB'Card]
    let φ : Finset (ZMod 1034) → Fin 22 := fun U => ⟨(∑ u ∈ U, u).val % 22, Nat.mod_lt _ (by decide)⟩
    have hSum512 : (∑ r : Fin 22, (B_out.powerset.filter (fun U => φ U = r)).card) = 512 := by
      have hOne : ∀ U ∈ B_out.powerset, (∑ r : Fin 22, if φ U = r then (1 : ℕ) else 0) = 1 := by
        intro U _; rw [← Finset.card_filter]
        have hS : Finset.univ.filter (fun r : Fin 22 => φ U = r) = {φ U} := by ext r; simp [eq_comm]
        rw [hS, Finset.card_singleton]
      calc (∑ r : Fin 22, (B_out.powerset.filter (fun U => φ U = r)).card)
          = ∑ r : Fin 22, ∑ U ∈ B_out.powerset, (if φ U = r then (1 : ℕ) else 0) :=
              Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
        _ = ∑ U ∈ B_out.powerset, ∑ r : Fin 22, (if φ U = r then (1 : ℕ) else 0) := Finset.sum_comm
        _ = ∑ _U ∈ B_out.powerset, (1 : ℕ) := Finset.sum_congr rfl hOne
        _ = B_out.powerset.card := by simp
        _ = 512 := by rw [Finset.card_powerset, hOutCard]; decide
    have hEx24 : ∃ r : Fin 22, 24 ≤ (B_out.powerset.filter (fun U => φ U = r)).card := by
      by_contra hNone
      have hLe23 : ∀ r : Fin 22, (B_out.powerset.filter (fun U => φ U = r)).card ≤ 23 := by
        intro r; have : ¬(24 ≤ _) := fun h => hNone ⟨r, h⟩; omega
      have hTot : (∑ r : Fin 22, (B_out.powerset.filter (fun U => φ U = r)).card) ≤ 506 := by
        calc _ ≤ ∑ _r : Fin 22, 23 := Finset.sum_le_sum (fun r _ => hLe23 r)
          _ = 506 := by decide
      omega
    obtain ⟨rStar, hr24⟩ := hEx24
    set P_out := B_out.powerset.filter (fun U => φ U = rStar)
    let comb : Finset (ZMod 1034) × Bool → ZMod 1034 :=
      fun p => if p.2 then b0 + ∑ u ∈ p.1, u else ∑ u ∈ p.1, u
    have hCombInj : Set.InjOn comb ↑(P_out ×ˢ (Finset.univ : Finset Bool)) := by
      intro p1 hp1 p2 hp2 hEq
      have h1Sub : p1.1 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).1
      have h2Sub : p2.1 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1
      have hb0Not1 : b0 ∉ p1.1 := fun h => (Finset.mem_erase.mp (h1Sub h)).1 rfl
      have hb0Not2 : b0 ∉ p2.1 := fun h => (Finset.mem_erase.mp (h2Sub h)).1 rfl
      let S1 : Finset (ZMod 1034) := if p1.2 then insert b0 p1.1 else p1.1
      let S2 : Finset (ZMod 1034) := if p2.2 then insert b0 p2.1 else p2.1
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
        have hEr := congrArg (fun T : Finset (ZMod 1034) => T.erase b0) hSEq
        cases hB1 : p1.2 <;> simp [S1, S2, hB1, hBoolEq ▸ hB1, Finset.erase_insert hb0Not1,
          Finset.erase_insert hb0Not2, Finset.erase_eq_of_notMem hb0Not1,
          Finset.erase_eq_of_notMem hb0Not2] at hEr <;> exact hEr
      exact Prod.ext hSetEq hBoolEq
    have hCombImg : (P_out ×ˢ (Finset.univ : Finset Bool)).image comb ⊆
        (Finset.univ : Finset (ZMod 1034)).filter (fun z => z.val % 22 = rStar.val) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨U, b⟩, hUb, rfl⟩
      have hUMod : (∑ u ∈ U, u).val % 22 = rStar.val :=
        Fin.ext_iff.mp (Finset.mem_filter.mp (Finset.mem_product.mp hUb).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [comb]; split_ifs
      · rw [ZMod.val_add, Nat.mod_mod_of_dvd _ ⟨47, by decide⟩, Nat.add_mod, hb0Mod0, hUMod,
          zero_add, Nat.mod_eq_of_lt rStar.isLt]
      · exact hUMod
    have h48Le47 := Finset.card_le_card hCombImg
    rw [Finset.card_image_of_injOn hCombInj, Finset.card_product,
      show (Finset.univ : Finset Bool).card = 2 by decide, L2_fiber22_in_1034_card rStar] at h48Le47
    omega
  refine ⟨hInj, ?_⟩
  intro s0 hs0 r
  rcases Finset.mem_image.mp hs0 with ⟨a0, ha0A, rfl⟩
  obtain ⟨h0', hVal'⟩ := L2_translate_zero hValid ha0A
  set B' := (A.map (translateZeroEmb a0)).erase 0
  set S := A.image π22
  have hInjB' : Set.InjOn π22 ↑B' := by
    intro z1 hz1 z2 hz2 hEq
    rcases Finset.mem_map.mp (Finset.mem_of_mem_erase hz1) with ⟨x1, hx1, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_of_mem_erase hz2) with ⟨x2, hx2, rfl⟩
    dsimp only [π22] at hEq; rw [L2_pi22_sub, L2_pi22_sub] at hEq
    have hxEq : π22 x1 = π22 x2 := by dsimp only [π22]; linear_combination hEq
    rw [hInj hx1 hx2 hxEq]
  have hImgB' : B'.image π22 = (S.erase (π22 a0)).image (fun u => u - π22 a0) := by
    ext v; simp only [B', S, Finset.mem_image, Finset.mem_erase, Finset.mem_map,
      translateZeroEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨z, ⟨hz0, x, hxA, rfl⟩, rfl⟩
      have hxa0 : x ≠ a0 := fun h => hz0 (sub_eq_zero.mpr h)
      exact ⟨π22 x, ⟨fun h => hxa0 (hInj hxA ha0A h), x, hxA, rfl⟩, (L2_pi22_sub x a0).symm⟩
    · rintro ⟨u, ⟨huNe, x, hxA, rfl⟩, rfl⟩
      exact ⟨x - a0, ⟨sub_ne_zero.mpr (fun h => huNe (h ▸ rfl)), x, hxA, rfl⟩, L2_pi22_sub x a0⟩
  let liftSum : Finset (ZMod 22) → ZMod 1034 :=
    fun W => ∑ z ∈ B'.filter (fun z => π22 z ∈ W), z
  set Zr := (((S.erase (π22 a0)).image (fun u => u - π22 a0)).powerset).filter
    (fun W => (∑ y ∈ W, y) = r)
  have hPre : ∀ W ∈ Zr, (B'.filter (fun z => π22 z ∈ W)).image π22 = W := by
    intro W hW
    have hWSub : W ⊆ B'.image π22 := by
      rw [hImgB']; exact Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1
    ext v; simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨_, h⟩, rfl⟩; exact h
    · intro hvW
      rcases Finset.mem_image.mp (hWSub hvW) with ⟨z, hzB', hzEq⟩
      exact ⟨z, ⟨hzB', hzEq.symm ▸ hvW⟩, hzEq⟩
  have hLiftInj : Set.InjOn liftSum ↑Zr := by
    intro W1 h1 W2 h2 hSE
    have hEqSet := L2_powerset_inj hVal' h0'
      (Finset.mem_powerset.mpr (Finset.filter_subset _ B'))
      (Finset.mem_powerset.mpr (Finset.filter_subset _ B')) hSE
    rw [← hPre W1 h1, ← hPre W2 h2, hEqSet]
  have hLiftImg : Zr.image liftSum ⊆
      (Finset.univ : Finset (ZMod 1034)).filter (fun z => z.val % 22 = r.val) := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨W, hW, rfl⟩
    have hWSumR : (∑ y ∈ W, y) = r := (Finset.mem_filter.mp hW).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hCastR : π22 (liftSum W) = r := by
      dsimp only [π22, liftSum]; rw [L2_pi22_sum]
      have hIS : (∑ y ∈ W, y) = ∑ z ∈ B'.filter (fun z => π22 z ∈ W), π22 z := by
        conv_lhs => rw [← hPre W hW]
        exact Finset.sum_image (fun z1 h1 z2 h2 h =>
          hInjB' (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 h)
      dsimp only [π22] at hIS; rw [← hIS, hWSumR]
    have hVR := congrArg ZMod.val hCastR
    dsimp only [π22] at hVR
    rw [ZMod.val_natCast] at hVR
    exact hVR
  have hLe47 := Finset.card_le_card hLiftImg
  rw [Finset.card_image_of_injOn hLiftInj, L2_fiber22_in_1034_card ⟨r.val, ZMod.val_lt r⟩] at hLe47
  exact hLe47

lemma L3_lift_agl11_to_zmod22 (a : ℕ) (ha : a ∈ agl11Units) (b : ℕ) (hb : b < 11) :
    ∃ (u t : ZMod 22), IsUnit u ∧
      (∀ x : ZMod 22, (u * x + t).val % 2 = x.val % 2) ∧
      (∀ j < 11, u * ((2 * j : ℕ) : ZMod 22) + t = ((2 * ((a * j + b) % 11) : ℕ) : ZMod 22)) := by
  have hAll : ∀ a' ∈ agl11Units, ∀ b' : Fin 11,
      let u' : ZMod 22 := if a' % 2 = 1 then (a' : ZMod 22) else ((a' + 11 : ℕ) : ZMod 22)
      let t' : ZMod 22 := ((2 * b'.val : ℕ) : ZMod 22)
      IsUnit u' ∧
      (∀ x : ZMod 22, (u' * x + t').val % 2 = x.val % 2) ∧
      (∀ j : Fin 11, u' * ((2 * j.val : ℕ) : ZMod 22) + t' =
        ((2 * ((a' * j.val + b'.val) % 11) : ℕ) : ZMod 22)) := by
    decide
  obtain ⟨hu, hPar, hEv⟩ := hAll a ha ⟨b, hb⟩
  exact ⟨_, _, hu, hPar, fun j hj => hEv ⟨j, hj⟩⟩

lemma L3_unit22_inv (u : ZMod 22) (hu : IsUnit u) :
    ∃ v : ZMod 22, v * u = 1 ∧ u * v = 1 := by
  revert u hu; decide

lemma L3_expandEv11_testBit (ev11 : ℕ) :
    ∀ x < 22, (expandEv11 ev11).testBit x =
      if x % 2 = 0 then ev11.testBit (x / 2) else false := by
  have hAux : ∀ k ≤ 11, ∀ x < 22, (expandEv11Aux ev11 k).testBit x =
      if x % 2 = 0 ∧ x / 2 < k then ev11.testBit (x / 2) else false := by
    intro k hk; induction k with
    | zero => intro x _; simp [expandEv11Aux]
    | succ m ih =>
      intro x hx22
      dsimp only [expandEv11Aux]
      by_cases hBit : ev11.testBit m = true
      · simp only [hBit, ↓reduceIte]
        rw [Nat.testBit_or, ih (by omega) x hx22, L1_testBit_one_shiftLeft]
        by_cases hEq : 2 * m = x
        · subst hEq
          have hEv2 : (2 * m) % 2 = 0 := by omega
          have hDiv2 : (2 * m) / 2 = m := by omega
          simp [hEv2, hDiv2, hBit]
        · simp only [decide_eq_false hEq, Bool.or_false]
          by_cases hEv : x % 2 = 0
          · have hIff : (x / 2 < m) ↔ (x / 2 < m + 1) := by omega
            simp [hEv, hIff]
          · simp [hEv]
      · have hF : ev11.testBit m = false := Bool.eq_false_iff.mpr hBit
        simp only [hF, Bool.false_eq_true, ↓reduceIte]
        rw [ih (by omega) x hx22]
        by_cases hEq : 2 * m = x
        · subst hEq
          have hEv2 : (2 * m) % 2 = 0 := by omega
          have hDiv2 : (2 * m) / 2 = m := by omega
          simp [hEv2, hDiv2, hF]
        · by_cases hEv : x % 2 = 0
          · have hIff : (x / 2 < m) ↔ (x / 2 < m + 1) := by omega
            simp [hEv, hIff]
          · simp [hEv]
  intro x hx22
  have h11 := hAux 11 le_rfl x hx22
  have hDiv : x / 2 < 11 := by omega
  simpa [expandEv11, hDiv] using h11

lemma L3_actEv11_testBit {a : ℕ} (_ha : a ∈ agl11Units) {b : ℕ} (_hb : b < 11) (ev11 : ℕ) :
    ∀ k < 11, (actEv11 a b ev11).testBit k = true ↔
      ∃ j < 11, ev11.testBit j = true ∧ (a * j + b) % 11 = k := by
  have hAux : ∀ m ≤ 11, ∀ k < 11, (actEv11Aux a b ev11 m).testBit k = true ↔
      ∃ j < m, ev11.testBit j = true ∧ (a * j + b) % 11 = k := by
    intro m hm; induction m with
    | zero => intro k _; simp [actEv11Aux]
    | succ t ih =>
      intro k hk11
      dsimp only [actEv11Aux]
      by_cases hBit : ev11.testBit t = true
      · simp only [hBit, ↓reduceIte]
        rw [Nat.testBit_or, Bool.or_eq_true, ih (by omega) k hk11, L1_testBit_one_shiftLeft,
          decide_eq_true_iff]
        constructor
        · rintro (⟨j, hj, hjB, hjEq⟩ | hEq)
          · exact ⟨j, by omega, hjB, hjEq⟩
          · exact ⟨t, by omega, hBit, hEq⟩
        · rintro ⟨j, hj, hjB, hjEq⟩
          by_cases hjt : j = t
          · subst hjt; exact Or.inr hjEq
          · exact Or.inl ⟨j, by omega, hjB, hjEq⟩
      · have hF : ev11.testBit t = false := Bool.eq_false_iff.mpr hBit
        simp only [hF, Bool.false_eq_true, ↓reduceIte]
        rw [ih (by omega) k hk11]
        constructor
        · rintro ⟨j, hj, hjB, hjEq⟩; exact ⟨j, by omega, hjB, hjEq⟩
        · rintro ⟨j, hj, hjB, hjEq⟩
          by_cases hjt : j = t
          · subst hjt; exact False.elim (hBit hjB)
          · exact ⟨j, by omega, hjB, hjEq⟩
  exact hAux 11 le_rfl

lemma L3_pop11_eq_card (ev11 : ℕ) :
    pop11 ev11 = ((Finset.range 11).filter (fun j => ev11.testBit j = true)).card := by
  have hAux : ∀ k, pop11Aux ev11 k = ((Finset.range k).filter (fun j => ev11.testBit j = true)).card := by
    intro k; induction k with
    | zero => simp [pop11Aux]
    | succ m ih =>
      dsimp only [pop11Aux]
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hB
      · rw [Finset.card_insert_of_notMem (fun h => Nat.lt_irrefl m (Finset.mem_range.mp (Finset.mem_filter.mp h).1)), ih]; omega
      · rw [ih]; omega
  exact hAux 11

lemma L3_canonEv13_bit0 (ev11 : ℕ) (h : ev11 ∈ canonEv13) : ev11.testBit 0 = true := by
  revert ev11 h; decide

end AlgebraicBridges1034

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet` and this exact theorem signature! -/
theorem n1034_mod22_all_fiber_impossible :
    ¬ ∃ A : Finset (ZMod 1034), ValidFonSet 1034 11 A := by
  rintro ⟨A, hValid⟩
  let π22 : ZMod 1034 → ZMod 22 := fun x => ((x.val : ℕ) : ZMod 22)
  obtain ⟨hInjPi, hAll47⟩ := L2_pi22_inj_and_all22_fiber_bound hValid
  set S0 : Finset (ZMod 22) := A.image π22
  have hS0Card : S0.card = 11 := by rw [Finset.card_image_of_injOn hInjPi, hValid.1]
  have hParityLe9 : ∀ p < 2, (S0.filter (fun x : ZMod 22 => x.val % 2 = p)).card ≤ 9 := by
    intro p _hp
    have hBij : (A.filter (fun x : ZMod 1034 => x.val % 2 = p)).image π22 =
        S0.filter (fun y : ZMod 22 => y.val % 2 = p) := by
      ext y; simp only [S0, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hxA, hxPar⟩, rfl⟩
        refine ⟨⟨x, hxA, rfl⟩, ?_⟩
        dsimp only [π22]; rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ ⟨11, by decide⟩]; exact hxPar
      · rintro ⟨⟨x, hxA, rfl⟩, hyPar⟩
        dsimp only [π22] at hyPar
        rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ ⟨11, by decide⟩] at hyPar
        exact ⟨x, ⟨hxA, hyPar⟩, rfl⟩
    rw [← hBij, Finset.card_image_of_injOn (hInjPi.mono (Finset.filter_subset _ A))]
    exact L2_n1034_parity_le_9 hValid p
  have hEvOddSum : (S0.filter (fun x => x.val % 2 = 0)).card +
      (S0.filter (fun x => x.val % 2 = 1)).card = 11 := by
    have hD : Disjoint (S0.filter (fun x => x.val % 2 = 0)) (S0.filter (fun x => x.val % 2 = 1)) := by
      rw [Finset.disjoint_left]; intro x h0 h1
      have m0 := (Finset.mem_filter.mp h0).2; have m1 := (Finset.mem_filter.mp h1).2; omega
    have hU : (S0.filter (fun x => x.val % 2 = 0)) ∪ (S0.filter (fun x => x.val % 2 = 1)) = S0 := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hx => by
        have : x.val % 2 = 0 ∨ x.val % 2 = 1 := by omega
        exact this.elim (fun h0 => Or.inl ⟨hx, h0⟩) (fun h1 => Or.inr ⟨hx, h1⟩)⟩
    rw [← Finset.card_union_of_disjoint hD, hU, hS0Card]
  have hAffInv47 : ∀ (T : Finset (ZMod 22)) (u t : ZMod 22), IsUnit u →
      (∀ s0 ∈ T, ∀ r : ZMod 22,
        ((((T.erase s0).image (fun x => x - s0)).powerset).filter (fun W => (∑ y ∈ W, y) = r)).card ≤ 47) →
      ∀ s0' ∈ T.image (fun x => u * x + t), ∀ r' : ZMod 22,
        (((((T.image (fun x => u * x + t)).erase s0').image (fun x => x - s0')).powerset).filter
          (fun W => (∑ y ∈ W, y) = r')).card ≤ 47 := by
    intro T u t hu hT47 s0' hs0' r'
    obtain ⟨v, hvu, huv⟩ := L3_unit22_inv u hu
    have hAffInj : Function.Injective (fun x : ZMod 22 => u * x + t) := by
      intro x y h
      have hSub : v * (u * (x - y)) = 0 := by linear_combination v * h
      rw [← mul_assoc, hvu, one_mul] at hSub; exact sub_eq_zero.mp hSub
    have hMulInj : Function.Injective (fun d : ZMod 22 => u * d) := by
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
    let mapW : Finset (ZMod 22) → Finset (ZMod 22) := fun W => W.image (fun d => u * d)
    have hMapWInj : Function.Injective mapW := by
      intro W1 W2 hEq
      have hInvW : ∀ W : Finset (ZMod 22), (mapW W).image (fun z => v * z) = W := by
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
            (Finset.sum_image (f := fun y : ZMod 22 => y) (fun _ _ _ _ h => hMulInj h)).symm
          have hSc : u * (∑ y ∈ W, y) = r' := by
            rw [Finset.mul_sum, hSumImg, hWI, hW'Sum]
          rw [← hSc, ← mul_assoc, hvu, one_mul]
    rw [← hBijPow, Finset.card_image_of_injective _ hMapWInj]
    exact hT47 s0 hs0T (v * r')
  have hExS1 : ∃ S1 : Finset (ZMod 22),
      S1.card = 11 ∧
      6 ≤ (S1.filter (fun x => x.val % 2 = 0)).card ∧
      (S1.filter (fun x => x.val % 2 = 0)).card ≤ 9 ∧
      (∀ s0 ∈ S1, ∀ r : ZMod 22,
        ((((S1.erase s0).image (fun x => x - s0)).powerset).filter (fun W => (∑ y ∈ W, y) = r)).card ≤ 47) := by
    by_cases hGe6 : 6 ≤ (S0.filter (fun x => x.val % 2 = 0)).card
    · exact ⟨S0, hS0Card, hGe6, hParityLe9 0 (by decide), hAll47⟩
    · set S1 := S0.image (fun x : ZMod 22 => (1 : ZMod 22) * x + 11)
      have hInj11 : Function.Injective (fun x : ZMod 22 => (1 : ZMod 22) * x + 11) := by
        intro x y h; linear_combination h
      have hFlipPar : ∀ x : ZMod 22, ((1 : ZMod 22) * x + 11).val % 2 = 1 - x.val % 2 := by
        intro x; revert x; decide
      have hEvEqOdd : (S1.filter (fun y => y.val % 2 = 0)).card =
          (S0.filter (fun x => x.val % 2 = 1)).card := by
        have hBij : (S0.filter (fun x => x.val % 2 = 1)).image (fun x => (1 : ZMod 22) * x + 11) =
            S1.filter (fun y => y.val % 2 = 0) := by
          ext y; simp only [S1, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨hxS, hx1⟩, rfl⟩; exact ⟨⟨x, hxS, rfl⟩, by rw [hFlipPar, hx1]⟩
          · rintro ⟨⟨x, hxS, rfl⟩, hy0⟩
            have hF := hFlipPar x; rw [hy0] at hF
            have hxLt2 : x.val % 2 < 2 := Nat.mod_lt _ (by decide)
            exact ⟨x, ⟨hxS, by omega⟩, rfl⟩
        rw [← hBij, Finset.card_image_of_injective _ hInj11]
      refine ⟨S1, by rw [Finset.card_image_of_injective _ hInj11, hS0Card], ?_, ?_,
              hAffInv47 S0 1 11 isUnit_one hAll47⟩
      · rw [hEvEqOdd]; omega
      · rw [hEvEqOdd]; exact hParityLe9 1 (by decide)
  obtain ⟨S1, hS1Card, hEvGe6, hEvLe9, hS1_47⟩ := hExS1
  set E1_idx : Finset ℕ := (S1.filter (fun x => x.val % 2 = 0)).image (fun x => x.val / 2)
  have hE1Inj : Set.InjOn (fun x : ZMod 22 => x.val / 2) ↑(S1.filter (fun x => x.val % 2 = 0)) := by
    intro x1 hx1 x2 hx2 hEq
    dsimp only at hEq
    have m1 := (Finset.mem_filter.mp hx1).2; have m2 := (Finset.mem_filter.mp hx2).2
    exact ZMod.val_injective 22 (by omega)
  have hE1Card : E1_idx.card = (S1.filter (fun x => x.val % 2 = 0)).card :=
    Finset.card_image_of_injOn hE1Inj
  have hE1Sub11 : E1_idx ⊆ Finset.range 11 := by
    intro j hj; rcases Finset.mem_image.mp hj with ⟨x, _, rfl⟩
    have := ZMod.val_lt x; exact Finset.mem_range.mpr (by omega)
  set ev11 : ℕ := ∑ j ∈ E1_idx, 2 ^ j
  have hev11Lt : ev11 < 2048 := by
    have hLe : ev11 ≤ ∑ j ∈ Finset.range 11, 2 ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hE1Sub11 (fun _ _ _ => Nat.zero_le _)
    have hSum11 : (∑ j ∈ Finset.range 11, 2 ^ j) = 2047 := by decide
    omega
  have hev11Bit : ∀ j < 11, ev11.testBit j = true ↔ j ∈ E1_idx := by
    have hGen : ∀ (T : Finset ℕ) (k : ℕ), (∀ x ∈ T, x < 11) →
        ((∑ x ∈ T, 2 ^ x).testBit k = true ↔ k ∈ T) := by
      intro T; induction T using Finset.cons_induction with
      | empty => intro k _; simp
      | cons a s ha ih =>
        intro k hLt
        rw [Finset.sum_cons]
        have hDisj : ∀ b, ((2 ^ a).testBit b && (∑ x ∈ s, 2 ^ x).testBit b) = false := by
          intro b; rw [Nat.testBit_two_pow]
          by_cases hba : a = b
          · subst hba
            have hNotMem : ¬((∑ x ∈ s, 2 ^ x).testBit a = true) := by
              rw [ih a (fun x hx => hLt x (Finset.mem_cons_of_mem hx))]; exact ha
            cases hT : (∑ x ∈ s, 2 ^ x).testBit a
            · simp
            · exact False.elim (hNotMem hT)
          · simp [hba]
        rw [L1_add_eq_lor_of_disjoint hDisj, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
          decide_eq_true_iff, ih k (fun x hx => hLt x (Finset.mem_cons_of_mem hx)), Finset.mem_cons]
        exact ⟨fun h => h.elim (fun e => Or.inl e.symm) Or.inr, fun h => h.elim (fun e => Or.inl e.symm) Or.inr⟩
    intro j _hj; exact hGen E1_idx j (fun x hx => Finset.mem_range.mp (hE1Sub11 hx))
  have hPopEv11 : pop11 ev11 = E1_idx.card := by
    rw [L3_pop11_eq_card]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hj, hB⟩ => (hev11Bit j hj).mp hB, fun hj => ⟨Finset.mem_range.mp (hE1Sub11 hj), (hev11Bit j (Finset.mem_range.mp (hE1Sub11 hj))).mpr hj⟩⟩
  obtain ⟨a, haIn, b, hb11, hCanonMem⟩ :=
    L0_every_ev11_reduces hev11Lt (by omega) (by omega)
  obtain ⟨u, t, huUnit, hPresPar, hMapEv⟩ := L3_lift_agl11_to_zmod22 a haIn b hb11
  obtain ⟨v, hvu, _⟩ := L3_unit22_inv u huUnit
  have hAffInj : Function.Injective (fun x : ZMod 22 => u * x + t) := by
    intro x y h
    have hSub : v * (u * (x - y)) = 0 := by linear_combination v * h
    rw [← mul_assoc, hvu, one_mul] at hSub; exact sub_eq_zero.mp hSub
  set S := S1.image (fun x => u * x + t)
  have hSCard : S.card = 11 := by rw [Finset.card_image_of_injective _ hAffInj, hS1Card]
  have hS_47 := hAffInv47 S1 u t huUnit hS1_47
  set cEv := actEv11 a b ev11
  have hSEvenMatch : ∀ k < 11, ((2 * k : ℕ) : ZMod 22) ∈ S ↔ cEv.testBit k = true := by
    intro k hk11
    dsimp only [cEv]; rw [L3_actEv11_testBit haIn hb11 ev11 k hk11]
    constructor
    · intro hInS
      rcases Finset.mem_image.mp hInS with ⟨x, hxS1, hxEq⟩
      have hxEv : x.val % 2 = 0 := by
        have hP := hPresPar x; rw [hxEq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 * k < 22)] at hP
        omega
      have hjLt11 : x.val / 2 < 11 := by have := ZMod.val_lt x; omega
      have hxTwo : ((2 * (x.val / 2) : ℕ) : ZMod 22) = x :=
        ZMod.val_injective 22 (by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega)
      have hMap := hMapEv (x.val / 2) hjLt11
      rw [hxTwo, hxEq] at hMap
      have hValEq := congrArg ZMod.val hMap
      have hMod11 : (a * (x.val / 2) + b) % 11 < 11 := Nat.mod_lt _ (by decide)
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hValEq
      refine ⟨x.val / 2, hjLt11, (hev11Bit (x.val / 2) hjLt11).mpr ?_, by omega⟩
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS1, hxEv⟩, rfl⟩
    · rintro ⟨j, hj11, hjBit, hjMod⟩
      have hjInE1 : j ∈ E1_idx := (hev11Bit j hj11).mp hjBit
      rcases Finset.mem_image.mp hjInE1 with ⟨x, hxF, hxDiv⟩
      rcases Finset.mem_filter.mp hxF with ⟨hxS1, hxEv⟩
      have hxTwo : ((2 * j : ℕ) : ZMod 22) = x :=
        ZMod.val_injective 22 (by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega)
      have hMap := hMapEv j hj11
      rw [hxTwo, hjMod] at hMap
      exact Finset.mem_image.mpr ⟨x, hxS1, hMap⟩
  set O_idx : Finset ℕ := (S.filter (fun y => y.val % 2 = 1)).image (fun y => y.val / 2)
  have hOInj : Set.InjOn (fun y : ZMod 22 => y.val / 2) ↑(S.filter (fun y => y.val % 2 = 1)) := by
    intro y1 hy1 y2 hy2 hEq; dsimp only at hEq
    have m1 := (Finset.mem_filter.mp hy1).2; have m2 := (Finset.mem_filter.mp hy2).2
    exact ZMod.val_injective 22 (by omega)
  have hPopCEv : pop11 cEv = (S.filter (fun y => y.val % 2 = 0)).card := by
    rw [L3_pop11_eq_card]
    let f2 : ℕ → ZMod 22 := fun k => ((2 * k : ℕ) : ZMod 22)
    have hf2Inj : Set.InjOn f2 ↑((Finset.range 11).filter (fun k => cEv.testBit k = true)) := by
      intro k1 hk1 k2 hk2 hEq
      have h1 : k1 < 11 := Finset.mem_range.mp (Finset.mem_filter.mp hk1).1
      have h2 : k2 < 11 := Finset.mem_range.mp (Finset.mem_filter.mp hk2).1
      have hV := congrArg ZMod.val hEq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hV; omega
    have hImgEv : ((Finset.range 11).filter (fun k => cEv.testBit k = true)).image f2 =
        S.filter (fun y => y.val % 2 = 0) := by
      ext y; simp only [f2, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨k, ⟨hk11, hkB⟩, rfl⟩
        refine ⟨(hSEvenMatch k hk11).mpr hkB, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 * k < 22)]; omega
      · rintro ⟨hyS, hyEv⟩
        have hk11 : y.val / 2 < 11 := by have := ZMod.val_lt y; omega
        have hyTwo : ((2 * (y.val / 2) : ℕ) : ZMod 22) = y :=
          ZMod.val_injective 22 (by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega)
        exact ⟨y.val / 2, ⟨hk11, (hSEvenMatch (y.val / 2) hk11).mp (hyTwo.symm ▸ hyS)⟩, hyTwo⟩
    rw [← hImgEv, Finset.card_image_of_injOn hf2Inj]
  have hSEvOdd : (S.filter (fun y => y.val % 2 = 0)).card + (S.filter (fun y => y.val % 2 = 1)).card = 11 := by
    have hD : Disjoint (S.filter (fun y => y.val % 2 = 0)) (S.filter (fun y => y.val % 2 = 1)) := by
      rw [Finset.disjoint_left]; intro y h0 h1
      have m0 := (Finset.mem_filter.mp h0).2; have m1 := (Finset.mem_filter.mp h1).2; omega
    have hU : (S.filter (fun y => y.val % 2 = 0)) ∪ (S.filter (fun y => y.val % 2 = 1)) = S := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hy => by
        have : y.val % 2 = 0 ∨ y.val % 2 = 1 := by omega
        exact this.elim (fun h0 => Or.inl ⟨hy, h0⟩) (fun h1 => Or.inr ⟨hy, h1⟩)⟩
    rw [← Finset.card_union_of_disjoint hD, hU, hSCard]
  have hOCard : O_idx.card = 11 - pop11 cEv := by
    dsimp only [O_idx]; rw [Finset.card_image_of_injOn hOInj, hPopCEv]; omega
  have hOLt11 : ∀ j ∈ O_idx, j < 11 := by
    intro j hj; rcases Finset.mem_image.mp hj with ⟨y, _, rfl⟩; have := ZMod.val_lt y; omega
  have hOrbitKill : checkEvOrbit cEv = true := L0_all_canonEv13_killed cEv hCanonMem
  have hmEvBit0 : (expandEv11 cEv).testBit 0 = true := by
    rw [L3_expandEv11_testBit cEv 0 (by decide)]
    exact L3_canonEv13_bit0 cEv hCanonMem
  have hmEvNoOdd : ∀ j < 11, (expandEv11 cEv).testBit (2 * j + 1) = false := by
    intro j hj; rw [L3_expandEv11_testBit cEv (2 * j + 1) (by omega)]; simp
  have hv0Init : ∀ r : ZMod 22, (dpMaskShift22 (expandEv11 cEv) 0).get r.val =
      (((setOfMask22 (expandEv11 cEv)).erase 0).powerset.filter (fun W => (∑ y ∈ W, y) = r)).card := by
    intro r
    have hDp := L1_dpMaskShift22_eq_card (expandEv11 cEv) 0 (by decide) r
    have hImg0 : ((setOfMask22 (expandEv11 cEv)).erase 0).image (fun u : ZMod 22 => u - 0) =
        (setOfMask22 (expandEv11 cEv)).erase 0 := by ext u; simp
    simpa [setOfMask22, hImg0] using hDp
  obtain ⟨s0n, hs0Lt22, hs0Bit, hAnyGt⟩ :=
    L1_allOddPicksKilledInc_sound (11 - pop11 cEv) 11 (expandEv11 cEv)
      (dpMaskShift22 (expandEv11 cEv) 0) O_idx le_rfl hmEvBit0 hmEvNoOdd hv0Init hOLt11 hOCard hOrbitKill
  obtain ⟨rn, hrnLt22, hGt47⟩ := (L1_vec22_anyGt_iff 47 _).mp hAnyGt
  set maskF := expandEv11 cEv ||| (∑ j ∈ O_idx, 1 <<< (2 * j + 1))
  have hSumOddBit : ∀ b < 22, (∑ j ∈ O_idx, 1 <<< (2 * j + 1)).testBit b = true ↔
      (b % 2 = 1 ∧ b / 2 ∈ O_idx) := by
    have hGen : ∀ (T : Finset ℕ) (b : ℕ), (∀ j ∈ T, j < 11) →
        ((∑ j ∈ T, 2 ^ (2 * j + 1)).testBit b = true ↔ (b % 2 = 1 ∧ b / 2 ∈ T)) := by
      intro T; induction T using Finset.cons_induction with
      | empty => intro b _; simp
      | cons a s ha ih =>
        intro b hLt
        rw [Finset.sum_cons]
        have hDisj : ∀ k, ((2 ^ (2 * a + 1)).testBit k && (∑ j ∈ s, 2 ^ (2 * j + 1)).testBit k) = false := by
          intro k; rw [Nat.testBit_two_pow]
          by_cases hka : 2 * a + 1 = k
          · subst hka
            have hNM : ¬((∑ j ∈ s, 2 ^ (2 * j + 1)).testBit (2 * a + 1) = true) := by
              rw [ih (2 * a + 1) (fun j hj => hLt j (Finset.mem_cons_of_mem hj))]
              rintro ⟨_, hMem⟩; exact ha (by rwa [show (2 * a + 1) / 2 = a by omega] at hMem)
            cases hT : (∑ j ∈ s, 2 ^ (2 * j + 1)).testBit (2 * a + 1)
            · simp
            · exact False.elim (hNM hT)
          · simp [hka]
        rw [L1_add_eq_lor_of_disjoint hDisj, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
          decide_eq_true_iff, ih b (fun j hj => hLt j (Finset.mem_cons_of_mem hj)), Finset.mem_cons]
        constructor
        · rintro (hEq | ⟨hOdd, hMem⟩)
          · subst hEq; exact ⟨by omega, Or.inl (by omega)⟩
          · exact ⟨hOdd, Or.inr hMem⟩
        · rintro ⟨hOdd, rfl | hMem⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨hOdd, hMem⟩
    intro b _hb
    have hPowEq : (∑ j ∈ O_idx, 1 <<< (2 * j + 1)) = ∑ j ∈ O_idx, 2 ^ (2 * j + 1) :=
      Finset.sum_congr rfl (fun j _ => by simp [Nat.shiftLeft_eq])
    rw [hPowEq]; exact hGen O_idx b hOLt11
  have hMaskSetEq : setOfMask22 maskF = S := by
    ext y
    have hyEq : ((y.val : ℕ) : ZMod 22) = y := ZMod.natCast_zmod_val y
    rw [← hyEq, L1_mem_setOfMask22 (ZMod.val_lt y)]
    dsimp only [maskF]; rw [Nat.testBit_or, Bool.or_eq_true,
      L3_expandEv11_testBit cEv y.val (ZMod.val_lt y), hSumOddBit y.val (ZMod.val_lt y)]
    by_cases hPar : y.val % 2 = 0
    · have hk11 : y.val / 2 < 11 := by have := ZMod.val_lt y; omega
      have hyTwo : ((2 * (y.val / 2) : ℕ) : ZMod 22) = y :=
        ZMod.val_injective 22 (by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega)
      simp only [hPar, ↓reduceIte, zero_ne_one, false_and, or_false]
      rw [← hSEvenMatch (y.val / 2) hk11, hyTwo, hyEq]
    · have hOdd : y.val % 2 = 1 := by omega
      simp only [hOdd, one_ne_zero, ↓reduceIte, Bool.false_eq_true, false_or, true_and]
      rw [hyEq]; dsimp only [O_idx]; simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨z, ⟨hzS, hzOdd⟩, hzDiv⟩
        have hzEq : z = y := ZMod.val_injective 22 (by omega)
        exact hzEq ▸ hzS
      · intro hyS; exact ⟨y, ⟨hyS, hOdd⟩, rfl⟩
  have hs0InS : (s0n : ZMod 22) ∈ S := by
    rw [← hMaskSetEq, L1_mem_setOfMask22 hs0Lt22]; exact hs0Bit
  let rZ : ZMod 22 := (rn : ZMod 22)
  have hrZVal : rZ.val = rn := by dsimp only [rZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrnLt22]
  have hDpEq := L1_dpMaskShift22_eq_card maskF s0n hs0Lt22 rZ
  change (dpMaskShift22 maskF s0n).get rZ.val =
    ((((setOfMask22 maskF).erase (s0n : ZMod 22)).image (fun u => u - (s0n : ZMod 22))).powerset.filter
      (fun W => (∑ y ∈ W, y) = rZ)).card at hDpEq
  rw [hMaskSetEq, hrZVal] at hDpEq
  have hLe47 := hS_47 (s0n : ZMod 22) hs0InS rZ
  change ((((S.erase (s0n : ZMod 22)).image (fun u => u - (s0n : ZMod 22))).powerset.filter
      (fun W => (∑ y ∈ W, y) = rZ)).card) ≤ 47 at hLe47
  omega

/-- Mandatory `+1` Sharpness Mutant (`M48`):
    At `q = 48` (just `+1` above `1034 / 22 = 47`), Cobalt's 11-element witness
    `S = [2, 4, 6, 8, 10, 14, 16, 17, 18, 20, 21]` (`c_2(even) = 9 ≤ 9`) survives ALL 11 occupied
    shifts and ALL 22 residue fibers (`maskKilledAt 48 wMask = false`)! -/
theorem mutant_M48_q48_permits_n1034_witness :
    ∃ wMask : ℕ,
      (List.range 22).countP (fun b => wMask.testBit b) = 11 ∧
      (List.range 11).countP (fun k => wMask.testBit (2 * k)) = 9 ∧
      maskKilledAt 48 wMask = false := by
  refine ⟨[2, 4, 6, 8, 10, 14, 16, 17, 18, 20, 21].foldl (fun m b => m ||| (1 <<< b)) 0, ?_⟩
  decide

#print axioms n1034_mod22_all_fiber_impossible
#print axioms mutant_M48_q48_permits_n1034_witness
