import Mathlib

/-!
# Carbon_N1032Mod12MultiShiftKill — Tier-1 Dual-Kernel Proof #46 (Lean 4.36.0 + nanoda_bin)
Zero-GPU (`0.0s`) Analytic Impossibility of `N = 1,032 = 12 × 86` for `n = 11` (`0` `native_decide`!):
1. Pure-Integer Fiber-Pigeonhole Caps (ZERO complex numbers!):
   - `g = 6, q = 172, m = 4`: `⌈2^7 / 6⌉ * 2^3 = 22 * 8 = 176 > 172` ⇒ `∀ s < 6, c_6(A, s) ≤ 3`.
   - `g = 3, q = 344, m = 5`: `⌈2^6 / 3⌉ * 2^4 = 22 * 16 = 352 > 344` ⇒ `∀ t < 3, c_3(A, t) ≤ 4`.
2. Max-Bucket Translation + Negation Reflection (`c 0 ∈ {1, 2, 3}`, `∀ r, c r ≤ c 0`, `c 1 ≤ c 11`)
   reduces all mod-12 histograms to `4,142` canonical 12-tuples (`10` at `c0=1`, `2,402` at `c0=2`,
   `1,730` at `c0=3`).
3. Flat 12-Slot All-Fiber Multi-Shift DP (`Vec12.anyGt 86`, checking ALL 12 residue fibers
   `s : ZMod 12`, not just slot 0!) proves EVERY canonical histogram has an occupied shift `r0`
   and residue fiber `s` receiving `≥ 87 > 86 = 1032 / 12` subset sums!
4. Mandatory Exact-Sharpness Mutant (`mutant_M46_q87_permits_mod12_histogram`):
   At `q = 87` (`+1` above `86`), `[2, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 2]` survives ALL 12 shifts
   across ALL 12 fibers (`≤ 87`)!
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

/-- Flat 12-slot DP vector over `ZMod 12` (zero list indexing!). -/
structure Vec12 where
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
  deriving DecidableEq

def vec12Init : Vec12 :=
  ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Vec12.get (v : Vec12) (r : ZMod 12) : ℕ :=
  match r.val with
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3
  | 4 => v.v4 | 5 => v.v5 | 6 => v.v6 | 7 => v.v7
  | 8 => v.v8 | 9 => v.v9 | 10 => v.v10 | _ => v.v11

def Vec12.anyGt (v : Vec12) (q : ℕ) : Bool :=
  decide (q < v.v0) || decide (q < v.v1) || decide (q < v.v2) || decide (q < v.v3) ||
  decide (q < v.v4) || decide (q < v.v5) || decide (q < v.v6) || decide (q < v.v7) ||
  decide (q < v.v8) || decide (q < v.v9) || decide (q < v.v10) || decide (q < v.v11)

def vec12Step (a : ZMod 12) (v : Vec12) : Vec12 :=
  match a.val with
  | 0  => ⟨v.v0+v.v0, v.v1+v.v1, v.v2+v.v2, v.v3+v.v3, v.v4+v.v4, v.v5+v.v5,
           v.v6+v.v6, v.v7+v.v7, v.v8+v.v8, v.v9+v.v9, v.v10+v.v10, v.v11+v.v11⟩
  | 1  => ⟨v.v0+v.v11, v.v1+v.v0, v.v2+v.v1, v.v3+v.v2, v.v4+v.v3, v.v5+v.v4,
           v.v6+v.v5, v.v7+v.v6, v.v8+v.v7, v.v9+v.v8, v.v10+v.v9, v.v11+v.v10⟩
  | 2  => ⟨v.v0+v.v10, v.v1+v.v11, v.v2+v.v0, v.v3+v.v1, v.v4+v.v2, v.v5+v.v3,
           v.v6+v.v4, v.v7+v.v5, v.v8+v.v6, v.v9+v.v7, v.v10+v.v8, v.v11+v.v9⟩
  | 3  => ⟨v.v0+v.v9, v.v1+v.v10, v.v2+v.v11, v.v3+v.v0, v.v4+v.v1, v.v5+v.v2,
           v.v6+v.v3, v.v7+v.v4, v.v8+v.v5, v.v9+v.v6, v.v10+v.v7, v.v11+v.v8⟩
  | 4  => ⟨v.v0+v.v8, v.v1+v.v9, v.v2+v.v10, v.v3+v.v11, v.v4+v.v0, v.v5+v.v1,
           v.v6+v.v2, v.v7+v.v3, v.v8+v.v4, v.v9+v.v5, v.v10+v.v6, v.v11+v.v7⟩
  | 5  => ⟨v.v0+v.v7, v.v1+v.v8, v.v2+v.v9, v.v3+v.v10, v.v4+v.v11, v.v5+v.v0,
           v.v6+v.v1, v.v7+v.v2, v.v8+v.v3, v.v9+v.v4, v.v10+v.v5, v.v11+v.v6⟩
  | 6  => ⟨v.v0+v.v6, v.v1+v.v7, v.v2+v.v8, v.v3+v.v9, v.v4+v.v10, v.v5+v.v11,
           v.v6+v.v0, v.v7+v.v1, v.v8+v.v2, v.v9+v.v3, v.v10+v.v4, v.v11+v.v5⟩
  | 7  => ⟨v.v0+v.v5, v.v1+v.v6, v.v2+v.v7, v.v3+v.v8, v.v4+v.v9, v.v5+v.v10,
           v.v6+v.v11, v.v7+v.v0, v.v8+v.v1, v.v9+v.v2, v.v10+v.v3, v.v11+v.v4⟩
  | 8  => ⟨v.v0+v.v4, v.v1+v.v5, v.v2+v.v6, v.v3+v.v7, v.v4+v.v8, v.v5+v.v9,
           v.v6+v.v10, v.v7+v.v11, v.v8+v.v0, v.v9+v.v1, v.v10+v.v2, v.v11+v.v3⟩
  | 9  => ⟨v.v0+v.v3, v.v1+v.v4, v.v2+v.v5, v.v3+v.v6, v.v4+v.v7, v.v5+v.v8,
           v.v6+v.v9, v.v7+v.v10, v.v8+v.v11, v.v9+v.v0, v.v10+v.v1, v.v11+v.v2⟩
  | 10 => ⟨v.v0+v.v2, v.v1+v.v3, v.v2+v.v4, v.v3+v.v5, v.v4+v.v6, v.v5+v.v7,
           v.v6+v.v8, v.v7+v.v9, v.v8+v.v10, v.v9+v.v11, v.v10+v.v0, v.v11+v.v1⟩
  | _  => ⟨v.v0+v.v1, v.v1+v.v2, v.v2+v.v3, v.v3+v.v4, v.v4+v.v5, v.v5+v.v6,
           v.v6+v.v7, v.v7+v.v8, v.v8+v.v9, v.v9+v.v10, v.v10+v.v11, v.v11+v.v0⟩

def vec12AddMul (a : ZMod 12) : ℕ → Vec12 → Vec12
  | 0, v => v
  | k + 1, v => vec12Step a (vec12AddMul a k v)

/-- 12-bucket histogram representation. -/
structure Hist12 where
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
  deriving DecidableEq

def Hist12.get (h : Hist12) (r : ZMod 12) : ℕ :=
  match r.val with
  | 0 => h.h0 | 1 => h.h1 | 2 => h.h2 | 3 => h.h3
  | 4 => h.h4 | 5 => h.h5 | 6 => h.h6 | 7 => h.h7
  | 8 => h.h8 | 9 => h.h9 | 10 => h.h10 | _ => h.h11

/-- Subset-sum DP of a shifted-and-erased `Hist12` centered at occupied shift `r0 : ZMod 12`. -/
def dp12Shift (h : Hist12) (r0 : ZMod 12) : Vec12 :=
  let c := fun d : ZMod 12 => if d = 0 then h.get r0 - 1 else h.get (r0 + d)
  vec12AddMul 11 (c 11) (vec12AddMul 10 (c 10) (vec12AddMul 9 (c 9)
    (vec12AddMul 8 (c 8) (vec12AddMul 7 (c 7) (vec12AddMul 6 (c 6)
      (vec12AddMul 5 (c 5) (vec12AddMul 4 (c 4) (vec12AddMul 3 (c 3)
        (vec12AddMul 2 (c 2) (vec12AddMul 1 (c 1) (vec12AddMul 0 (c 0) vec12Init)))))))))))

/-- Fast early-exit multi-shift check: tests `r0 = 0` FIRST (kills 100% of `c0=3` and 69% of `c0=2`!),
    then remaining occupied shifts `1..11`. -/
def kills86Hist12 (h : Hist12) : Bool :=
  (decide (1 ≤ h.h0) && (dp12Shift h 0).anyGt 86) ||
  (decide (1 ≤ h.h1) && (dp12Shift h 1).anyGt 86) ||
  (decide (1 ≤ h.h2) && (dp12Shift h 2).anyGt 86) ||
  (decide (1 ≤ h.h3) && (dp12Shift h 3).anyGt 86) ||
  (decide (1 ≤ h.h4) && (dp12Shift h 4).anyGt 86) ||
  (decide (1 ≤ h.h5) && (dp12Shift h 5).anyGt 86) ||
  (decide (1 ≤ h.h6) && (dp12Shift h 6).anyGt 86) ||
  (decide (1 ≤ h.h7) && (dp12Shift h 7).anyGt 86) ||
  (decide (1 ≤ h.h8) && (dp12Shift h 8).anyGt 86) ||
  (decide (1 ≤ h.h9) && (dp12Shift h 9).anyGt 86) ||
  (decide (1 ≤ h.h10) && (dp12Shift h 10).anyGt 86) ||
  (decide (1 ≤ h.h11) && (dp12Shift h 11).anyGt 86)

/-- All valid 4-tuples `(u0, u3, u6, u9)` with entries `≤ cap`, antipodal sums `≤ 3`, sum `= target`. -/
def genMod3Quads (cap target : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range (cap + 1)).flatMap (fun a =>
    (List.range (cap + 1)).flatMap (fun b =>
      (List.range (cap + 1)).flatMap (fun c =>
        (List.range (cap + 1)).map (fun d => (a, b, c, d)))))).filter
    (fun q => decide (q.1 + q.2.2.1 ≤ 3 ∧ q.2.1 + q.2.2.2 ≤ 3 ∧
                      q.1 + q.2.1 + q.2.2.1 + q.2.2.2 = target))

def genMod3QuadsFixed0 (c0 target : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (genMod3Quads c0 target).filter (fun q => decide (q.1 = c0))

def makeHist12 (q0 q1 q2 : ℕ × ℕ × ℕ × ℕ) : Hist12 :=
  ⟨q0.1, q1.1, q2.1, q0.2.1, q1.2.1, q2.2.1,
   q0.2.2.1, q1.2.2.1, q2.2.2.1, q0.2.2.2, q1.2.2.2, q2.2.2.2⟩

/-- Nested zero-allocation checker (max list length ≤ 25 -> O(1) recursion depth!). -/
def checkQ0Q1 (c0 s2 : ℕ) (q0 q1 : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (genMod3Quads c0 s2).all (fun q2 =>
    let h := makeHist12 q0 q1 q2
    !(decide (h.h1 ≤ h.h11)) || kills86Hist12 h)

def checkQ0 (c0 s1 s2 : ℕ) (q0 : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (genMod3Quads c0 s1).all (fun q1 => checkQ0Q1 c0 s2 q0 q1)

section KernelDecideSlices

lemma L0_list_all_split {α : Type*} (p : α → Bool) (L : List α) (k : ℕ)
    (h1 : (L.take k).all p = true) (h2 : (L.drop k).all p = true) : L.all p = true := by
  rw [← List.take_append_drop k L, List.all_append, h1, h2]; rfl

lemma L1_c0_1_a : (genMod3QuadsFixed0 1 3).all (checkQ0 1 4 4) = true := by decide
lemma L1_c0_1_b : (genMod3QuadsFixed0 1 4).all (checkQ0 1 3 4) = true := by decide
lemma L1_c0_1_c : (genMod3QuadsFixed0 1 4).all (checkQ0 1 4 3) = true := by decide

lemma L1_c0_2_a1 : ((genMod3QuadsFixed0 2 3).take 2).all (checkQ0 2 4 4) = true := by decide
lemma L1_c0_2_a2 : ((genMod3QuadsFixed0 2 3).drop 2).all (checkQ0 2 4 4) = true := by decide
lemma L1_c0_2_b1 : ((genMod3QuadsFixed0 2 4).take 2).all (checkQ0 2 3 4) = true := by decide
lemma L1_c0_2_b2 : (((genMod3QuadsFixed0 2 4).drop 2).take 2).all (checkQ0 2 3 4) = true := by decide
lemma L1_c0_2_b3 : ((genMod3QuadsFixed0 2 4).drop 4).all (checkQ0 2 3 4) = true := by decide
lemma L1_c0_2_c1 : ((genMod3QuadsFixed0 2 4).take 2).all (checkQ0 2 4 3) = true := by decide
lemma L1_c0_2_c2 : (((genMod3QuadsFixed0 2 4).drop 2).take 2).all (checkQ0 2 4 3) = true := by decide
lemma L1_c0_2_c3 : ((genMod3QuadsFixed0 2 4).drop 4).all (checkQ0 2 4 3) = true := by decide

lemma L1_c0_3_a : (genMod3QuadsFixed0 3 3).all (checkQ0 3 4 4) = true := by decide
lemma L1_c0_3_b1 : ((genMod3QuadsFixed0 3 4).take 1).all (checkQ0 3 3 4) = true := by decide
lemma L1_c0_3_b2 : ((genMod3QuadsFixed0 3 4).drop 1).all (checkQ0 3 3 4) = true := by decide
lemma L1_c0_3_c1 : ((genMod3QuadsFixed0 3 4).take 1).all (checkQ0 3 4 3) = true := by decide
lemma L1_c0_3_c2 : ((genMod3QuadsFixed0 3 4).drop 1).all (checkQ0 3 4 3) = true := by decide

lemma L1_all_norm_slices_killed {c0 s0 s1 s2 : ℕ}
    (hc0 : c0 = 1 ∨ c0 = 2 ∨ c0 = 3)
    (hs : (s0 = 3 ∧ s1 = 4 ∧ s2 = 4) ∨ (s0 = 4 ∧ s1 = 3 ∧ s2 = 4) ∨ (s0 = 4 ∧ s1 = 4 ∧ s2 = 3))
    {q0 q1 q2 : ℕ × ℕ × ℕ × ℕ}
    (hq0 : q0 ∈ genMod3QuadsFixed0 c0 s0)
    (hq1 : q1 ∈ genMod3Quads c0 s1)
    (hq2 : q2 ∈ genMod3Quads c0 s2)
    (hSym : (makeHist12 q0 q1 q2).h1 ≤ (makeHist12 q0 q1 q2).h11) :
    kills86Hist12 (makeHist12 q0 q1 q2) = true := by
  have hAll : (genMod3QuadsFixed0 c0 s0).all (checkQ0 c0 s1 s2) = true := by
    rcases hc0 with rfl | rfl | rfl <;>
      rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact L1_c0_1_a
    · exact L1_c0_1_b
    · exact L1_c0_1_c
    · exact L0_list_all_split _ _ 2 L1_c0_2_a1 L1_c0_2_a2
    · exact L0_list_all_split _ _ 2 L1_c0_2_b1
        (L0_list_all_split _ _ 2 L1_c0_2_b2 (by rw [List.drop_drop]; exact L1_c0_2_b3))
    · exact L0_list_all_split _ _ 2 L1_c0_2_c1
        (L0_list_all_split _ _ 2 L1_c0_2_c2 (by rw [List.drop_drop]; exact L1_c0_2_c3))
    · exact L1_c0_3_a
    · exact L0_list_all_split _ _ 1 L1_c0_3_b1 L1_c0_3_b2
    · exact L0_list_all_split _ _ 1 L1_c0_3_c1 L1_c0_3_c2
  have h0 := List.all_eq_true.mp hAll q0 hq0
  have h1 := List.all_eq_true.mp h0 q1 hq1
  have h2 := List.all_eq_true.mp h1 q2 hq2
  simp only [decide_eq_true hSym, Bool.not_true, Bool.false_or] at h2
  exact h2

lemma L1_mem_genMod3Quads {cap target a b c d : ℕ}
    (ha : a ≤ cap) (hb : b ≤ cap) (hc : c ≤ cap) (hd : d ≤ cap)
    (hac : a + c ≤ 3) (hbd : b + d ≤ 3) (hSum : a + b + c + d = target) :
    (a, b, c, d) ∈ genMod3Quads cap target := by
  unfold genMod3Quads
  refine List.mem_filter.mpr ⟨?_, decide_eq_true ⟨hac, hbd, hSum⟩⟩
  exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨c, List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩⟩⟩⟩

end KernelDecideSlices

section Vec12AlgebraAndFonollosa

lemma L2_vec12Init_get (r : ZMod 12) : vec12Init.get r = if r = 0 then 1 else 0 := by
  fin_cases r <;> rfl

lemma L2_vec12Step_get (a r : ZMod 12) (v : Vec12) :
    (vec12Step a v).get r = v.get r + v.get (r - a) := by
  cases v; fin_cases a <;> fin_cases r <;> rfl

lemma L2_vec12_anyGt_iff (v : Vec12) (q : ℕ) :
    v.anyGt q = true ↔ ∃ s : ZMod 12, q < v.get s := by
  cases v
  simp only [Vec12.anyGt, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
    · exact ⟨6, h⟩
    · exact ⟨7, h⟩
    · exact ⟨8, h⟩
    · exact ⟨9, h⟩
    · exact ⟨10, h⟩
    · exact ⟨11, h⟩
  · rintro ⟨s, hs⟩
    fin_cases s <;> dsimp [Vec12.get] at hs <;> tauto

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

lemma L2_multiset_neg_sum {N : ℕ} (M : Multiset (ZMod N)) :
    (M.map (fun y => -y)).sum = -M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring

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
      change (A.val.map (fun y => y - a0)).sum = _
      rw [L2_multiset_sub_sum, Finset.card_def]
    rw [hM', hA', hCard, hValid.1] at hSum'; linear_combination hSum'
  rw [← hMapBack, hValid.2 M hSupp hCard hSum]; rfl

lemma L2_validFonSet_neg {N n : ℕ} {A : Finset (ZMod N)} (hValid : ValidFonSet N n A) :
    ValidFonSet N n (A.map (negEmb N)) := by
  refine ⟨by simpa using hValid.1, ?_⟩
  intro M' hSupp' hCard' hSum'
  set M : Multiset (ZMod N) := M'.map (fun z => -z)
  have hMapBack : M.map (negEmb N) = M' := by
    simp only [M, Multiset.map_map, Function.comp_def, negEmb, Function.Embedding.coeFn_mk,
      neg_neg, Multiset.map_id']
  have hSupp : ∀ x ∈ M, x ∈ A := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨z, hzM', rfl⟩
    rcases Finset.mem_map.mp (hSupp' z hzM') with ⟨a, haA, haEq⟩
    have hEq : a = -z := by
      simp only [negEmb, Function.Embedding.coeFn_mk] at haEq; linear_combination -haEq
    exact hEq ▸ haA
  have hCard : M.card = n := by simpa [M] using hCard'
  have hSum : M.sum = ∑ x ∈ A, x := by
    have hM' : M'.sum = -M.sum := by rw [← hMapBack]; exact L2_multiset_neg_sum M
    have hA' : (∑ z ∈ A.map (negEmb N), z) = -(∑ x ∈ A, x) := by
      rw [← L2_finset_val_sum (A.map (negEmb N)), ← L2_finset_val_sum A]
      change (A.val.map (fun y => -y)).sum = _
      exact L2_multiset_neg_sum A.val
    rw [hM', hA'] at hSum'; linear_combination -hSum'
  rw [← hMapBack, hValid.2 M hSupp hCard hSum]; rfl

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
      rw [← L2_finset_val_sum A, hValA, Multiset.sum_add]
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

/-- Unified Pure-Integer Fiber-Pigeonhole Cap on `ZMod 1032` (proves BOTH `c_6 ≤ 3` and `c_3 ≤ 4`!). -/
lemma L3_fiber_pigeonhole_1032 {g q m : ℕ} (hg : 0 < g) (hProd : g * q = 1032)
    (hmLo : 1 ≤ m) (hmHi : m ≤ 11)
    (hExceed : q < ((2 ^ (11 - m) + g - 1) / g) * 2 ^ (m - 1))
    {A : Finset (ZMod 1032)} (hValid : ValidFonSet 1032 11 A) (s : ℕ) :
    (A.filter (fun x : ZMod 1032 => x.val % g = s)).card < m := by
  by_contra hGe
  set As := A.filter (fun x : ZMod 1032 => x.val % g = s)
  obtain ⟨a0, ha0As⟩ := Finset.card_pos.mp (by omega : 0 < As.card)
  rcases Finset.mem_filter.mp ha0As with ⟨ha0A, ha0M⟩
  obtain ⟨h0', hVal'⟩ := L2_translate_zero hValid ha0A
  set B := (A.map (translateZeroEmb a0)).erase 0
  have hBCard : B.card = 10 := by rw [Finset.card_erase_of_mem h0', hVal'.1]
  have hDvd : g ∣ 1032 := ⟨q, hProd.symm⟩
  have hSub0 : (As.erase a0).map (translateZeroEmb a0) ⊆ B.filter (fun y => y.val % g = 0) := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hxEr, rfl⟩
    rcases Finset.mem_erase.mp hxEr with ⟨hxa0, hxAs⟩
    rcases Finset.mem_filter.mp hxAs with ⟨hxA, hxM⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hxa0,
      Finset.mem_map.mpr ⟨x, hxA, rfl⟩⟩, ?_⟩
    have hAdd : a0 + translateZeroEmb a0 x = x := add_sub_cancel a0 x
    have hV : x.val = (a0.val + (translateZeroEmb a0 x).val) % 1032 := by
      conv_lhs => rw [← hAdd]; exact ZMod.val_add a0 (translateZeroEmb a0 x)
    have hMg : x.val % g = (a0.val + (translateZeroEmb a0 x).val) % g := by
      rw [hV, Nat.mod_mod_of_dvd _ hDvd]
    have hLt : (translateZeroEmb a0 x).val % g < g := Nat.mod_lt _ hg
    rw [Nat.add_mod, ha0M] at hMg
    have hEqMod : (s + (translateZeroEmb a0 x).val % g) % g = s := by omega
    have hsLt : s < g := by rw [← ha0M]; exact Nat.mod_lt _ hg
    by_cases hSum : s + (translateZeroEmb a0 x).val % g < g
    · rw [Nat.mod_eq_of_lt hSum] at hEqMod; omega
    · have hSub : (s + (translateZeroEmb a0 x).val % g) % g =
          s + (translateZeroEmb a0 x).val % g - g := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hSub] at hEqMod; omega
  have hGeM1 : m - 1 ≤ (B.filter (fun y => y.val % g = 0)).card := by
    have hC := Finset.card_le_card hSub0
    rw [Finset.card_map, Finset.card_erase_of_mem ha0As] at hC; omega
  obtain ⟨B_in, hBinSubF, hBinCard⟩ := Finset.exists_subset_card_eq hGeM1
  have hBinB : B_in ⊆ B := hBinSubF.trans (Finset.filter_subset _ B)
  set B_out := B \ B_in
  have hDisj : Disjoint B_out B_in := Finset.sdiff_disjoint
  have hOutCard : B_out.card = 11 - m := by
    have hU : B_in.card + B_out.card = B.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBinB]
    omega
  let φ : Finset (ZMod 1032) → Fin g := fun U => ⟨(∑ u ∈ U, u).val % g, Nat.mod_lt _ hg⟩
  have hSumPow : (∑ r : Fin g, (B_out.powerset.filter (fun U => φ U = r)).card) = 2 ^ (11 - m) := by
    have hOne : ∀ U ∈ B_out.powerset, (∑ r : Fin g, if φ U = r then (1 : ℕ) else 0) = 1 := by
      intro U _; rw [← Finset.card_filter]
      have hS : Finset.univ.filter (fun r : Fin g => φ U = r) = {φ U} := by ext r; simp [eq_comm]
      rw [hS, Finset.card_singleton]
    calc (∑ r : Fin g, (B_out.powerset.filter (fun U => φ U = r)).card)
        = ∑ r : Fin g, ∑ U ∈ B_out.powerset, (if φ U = r then (1 : ℕ) else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
      _ = ∑ U ∈ B_out.powerset, ∑ r : Fin g, (if φ U = r then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ _U ∈ B_out.powerset, (1 : ℕ) := Finset.sum_congr rfl hOne
      _ = B_out.powerset.card := by simp
      _ = 2 ^ (11 - m) := by rw [Finset.card_powerset, hOutCard]
  let cCeil := (2 ^ (11 - m) + g - 1) / g
  have hExCeil : ∃ r : Fin g, cCeil ≤ (B_out.powerset.filter (fun U => φ U = r)).card := by
    by_contra hN
    have hLt : ∀ r : Fin g, (B_out.powerset.filter (fun U => φ U = r)).card + 1 ≤ cCeil := by
      intro r; have : ¬(cCeil ≤ _) := fun h => hN ⟨r, h⟩; omega
    have hTot : (∑ r : Fin g, (B_out.powerset.filter (fun U => φ U = r)).card) + g ≤ g * cCeil := by
      have hS := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin g))) (fun r _ => hLt r)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, smul_eq_mul, mul_one] at hS
      exact hS
    have hDivBound : g * cCeil ≤ 2 ^ (11 - m) + g - 1 := Nat.mul_div_le (2 ^ (11 - m) + g - 1) g
    omega
  obtain ⟨rStar, hrCeil⟩ := hExCeil
  set P_out := B_out.powerset.filter (fun U => φ U = rStar)
  let comb : Finset (ZMod 1032) × Finset (ZMod 1032) → ZMod 1032 := fun p => ∑ x ∈ (p.1 ∪ p.2), x
  have hCInj : Set.InjOn comb ↑(P_out ×ˢ B_in.powerset) := by
    intro p1 hp1 p2 hp2 hSE
    rcases Finset.mem_product.mp hp1 with ⟨h1O, h1I⟩
    rcases Finset.mem_product.mp hp2 with ⟨h2O, h2I⟩
    have s1O : p1.1 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp h1O).1
    have s2O : p2.1 ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp h2O).1
    have s1I : p1.2 ⊆ B_in := Finset.mem_powerset.mp h1I
    have s2I : p2.2 ⊆ B_in := Finset.mem_powerset.mp h2I
    have hUE : p1.1 ∪ p1.2 = p2.1 ∪ p2.2 :=
      L2_powerset_inj hVal' h0'
        (Finset.mem_powerset.mpr (Finset.union_subset (s1O.trans Finset.sdiff_subset) (s1I.trans hBinB)))
        (Finset.mem_powerset.mpr (Finset.union_subset (s2O.trans Finset.sdiff_subset) (s2I.trans hBinB)))
        (by dsimp only [comb] at hSE; exact hSE)
    have hIO : ∀ U V : Finset (ZMod 1032), U ⊆ B_out → V ⊆ B_in → (U ∪ V) ∩ B_out = U := by
      intro U V hUO hVI; ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hUV, hxO⟩ => hUV.elim id (fun hxV => False.elim (Finset.disjoint_left.mp hDisj hxO (hVI hxV))),
             fun hxU => ⟨Or.inl hxU, hUO hxU⟩⟩
    have hII : ∀ U V : Finset (ZMod 1032), U ⊆ B_out → V ⊆ B_in → (U ∪ V) ∩ B_in = V := by
      intro U V hUO hVI; ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hUV, hxI⟩ => hUV.elim (fun hxU => False.elim (Finset.disjoint_left.mp hDisj (hUO hxU) hxI)) id,
             fun hxV => ⟨Or.inr hxV, hVI hxV⟩⟩
    exact Prod.ext (by rw [← hIO p1.1 p1.2 s1O s1I, hUE, hIO p2.1 p2.2 s2O s2I])
                   (by rw [← hII p1.1 p1.2 s1O s1I, hUE, hII p2.1 p2.2 s2O s2I])
  have hCImg : (P_out ×ˢ B_in.powerset).image comb ⊆
      (Finset.univ : Finset (ZMod 1032)).filter (fun z => z.val % g = rStar.val) := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨⟨U, V⟩, hUV, rfl⟩
    rcases Finset.mem_product.mp hUV with ⟨hU, hV⟩
    have sUO : U ⊆ B_out := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    have sVI : V ⊆ B_in := Finset.mem_powerset.mp hV
    have hVM0 : (∑ v ∈ V, v).val % g = 0 := by
      have hN0 : (∑ v ∈ V, v.val) % g = 0 :=
        Nat.mod_eq_zero_of_dvd (Finset.dvd_sum (fun v hv =>
          Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp (hBinSubF (sVI hv))).2))
      have hC : (((∑ v ∈ V, v.val : ℕ) : ZMod 1032)) = ∑ v ∈ V, v := by
        push_cast; exact Finset.sum_congr rfl (fun v _ => ZMod.natCast_zmod_val v)
      rw [← hC, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hDvd, hN0]
    have hUM : (∑ x ∈ U, x).val % g = rStar.val := Fin.ext_iff.mp (Finset.mem_filter.mp hU).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [comb]
    rw [Finset.sum_union (hDisj.mono sUO sVI), ZMod.val_add,
      Nat.mod_mod_of_dvd _ hDvd, Nat.add_mod, hUM, hVM0, add_zero,
      Nat.mod_eq_of_lt rStar.isLt]
  have hFibCard : ((Finset.univ : Finset (ZMod 1032)).filter (fun z => z.val % g = rStar.val)).card = q := by
    have hBij : ((Finset.range q).image (fun k : ℕ => ((rStar.val + g * k : ℕ) : ZMod 1032))) =
        (Finset.univ : Finset (ZMod 1032)).filter (fun z => z.val % g = rStar.val) := by
      ext z; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hr : rStar.val < g := rStar.isLt
        have hLt : rStar.val + g * k < 1032 := by nlinarith
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hLt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      · intro hzM
        have hzLt : z.val < 1032 := ZMod.val_lt z
        have hDivLt : z.val / g < q := by
          have hDM := Nat.div_add_mod z.val g
          nlinarith
        refine ⟨z.val / g, hDivLt, ?_⟩
        apply ZMod.val_injective 1032
        have hEqZ : rStar.val + g * (z.val / g) = z.val := by
          have hDM := Nat.div_add_mod z.val g; omega
        rw [ZMod.val_natCast, hEqZ, Nat.mod_eq_of_lt hzLt]
    have hInjR : Set.InjOn (fun k : ℕ => ((rStar.val + g * k : ℕ) : ZMod 1032)) ↑(Finset.range q) := by
      intro k1 hk1 k2 hk2 hE
      have hr : rStar.val < g := rStar.isLt
      have h1 : k1 < q := Finset.mem_range.mp hk1
      have h2 : k2 < q := Finset.mem_range.mp hk2
      have hLt1 : rStar.val + g * k1 < 1032 := by nlinarith
      have hLt2 : rStar.val + g * k2 < 1032 := by nlinarith
      have hV := congrArg ZMod.val hE
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hLt1, Nat.mod_eq_of_lt hLt2] at hV
      nlinarith
    rw [← hBij, Finset.card_image_of_injOn hInjR, Finset.card_range]
  have hLeQ := Finset.card_le_card hCImg
  rw [Finset.card_image_of_injOn hCInj, Finset.card_product, Finset.card_powerset,
    hBinCard, hFibCard] at hLeQ
  have hMul := Nat.mul_le_mul_right (2 ^ (m - 1)) hrCeil
  dsimp only [cCeil] at hMul
  omega

/-- Exactness of `vec12Step` on `Finset (ZMod 1032)` for ALL 12 residue fibers `s : ZMod 12`. -/
lemma L4_vec12Step_finset {S : Finset (ZMod 1032)} {x : ZMod 1032} (hx : x ∉ S) {v : Vec12}
    (hv : ∀ s : ZMod 12, v.get s =
      (S.powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 12) = s)).card) :
    ∀ s : ZMod 12, (vec12Step ((x.val : ℕ) : ZMod 12) v).get s =
      ((insert x S).powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 12) = s)).card := by
  intro s
  rw [L2_vec12Step_get, hv s, hv (s - ((x.val : ℕ) : ZMod 12))]
  have hMC : ∀ m : ℕ, (((m % 1032 : ℕ) : ZMod 12)) = (m : ZMod 12) := by
    intro m
    have hDM : (m : ZMod 12) = (((1032 * (m / 1032) + m % 1032 : ℕ) : ZMod 12)) := by
      rw [Nat.div_add_mod]
    rw [hDM]; push_cast; rw [show (1032 : ZMod 12) = 0 by decide, zero_mul, zero_add]
  set F0 := S.powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 12) = s)
  set F1 := S.powerset.filter (fun W =>
    (((∑ y ∈ W, y).val : ℕ) : ZMod 12) = s - ((x.val : ℕ) : ZMod 12))
  have hSplit : ((insert x S).powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 12) = s)) =
      F0 ∪ F1.image (insert x) := by
    ext W; simp only [F0, F1, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hWSub, hWSum⟩
      by_cases hxW : x ∈ W
      · right; refine ⟨W.erase x, ⟨fun u hu => (Finset.mem_insert.mp (hWSub (Finset.mem_of_mem_erase hu))).resolve_left (Finset.mem_erase.mp hu).1, ?_⟩, Finset.insert_erase hxW⟩
        have hIns : (∑ y ∈ W, y) = x + ∑ y ∈ W.erase x, y := by
          conv_lhs => rw [← Finset.insert_erase hxW, Finset.sum_insert (Finset.notMem_erase x W)]
        rw [hIns, ZMod.val_add, hMC] at hWSum; push_cast at hWSum; linear_combination hWSum
      · exact Or.inl ⟨fun u hu => (Finset.mem_insert.mp (hWSub hu)).resolve_left (fun h => hxW (h ▸ hu)), hWSum⟩
    · rintro (⟨hSub, hSum⟩ | ⟨U, ⟨hUSub, hUSum⟩, rfl⟩)
      · exact ⟨hSub.trans (Finset.subset_insert x S), hSum⟩
      · refine ⟨Finset.insert_subset_insert x hUSub, ?_⟩
        rw [Finset.sum_insert (fun h => hx (hUSub h)), ZMod.val_add, hMC]; push_cast; rw [hUSum]; ring
  have hDisj : Disjoint F0 (F1.image (insert x)) := by
    rw [Finset.disjoint_left]; intro W h0 h1
    have hxN : x ∉ W := fun h => hx (Finset.mem_powerset.mp (Finset.mem_filter.mp h0).1 h)
    rcases Finset.mem_image.mp h1 with ⟨U, _, hUW⟩; exact hxN (hUW ▸ Finset.mem_insert_self x U)
  have hInj : Set.InjOn (insert x) (F1 : Set (Finset (ZMod 1032))) := by
    intro U1 h1 U2 h2 hEq
    have h1' : U1 ∈ F1 := Finset.mem_coe.mp h1
    have h2' : U2 ∈ F1 := Finset.mem_coe.mp h2
    have hx1 : x ∉ U1 := fun h => hx (Finset.mem_powerset.mp (Finset.mem_filter.mp h1').1 h)
    have hx2 : x ∉ U2 := fun h => hx (Finset.mem_powerset.mp (Finset.mem_filter.mp h2').1 h)
    have hEr := congrArg (fun T : Finset (ZMod 1032) => T.erase x) hEq
    simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using hEr
  rw [hSplit, Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injOn hInj]

lemma L4_vec12AddMul_slice (d : ZMod 12) :
    ∀ (F S : Finset (ZMod 1032)) (v : Vec12),
      Disjoint F S → (∀ x ∈ F, ((x.val : ℕ) : ZMod 12) = d) →
      (∀ s : ZMod 12, v.get s =
        (S.powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 12) = s)).card) →
      ∀ s : ZMod 12, (vec12AddMul d F.card v).get s =
        ((F ∪ S).powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 12) = s)).card := by
  intro F; induction F using Finset.cons_induction with
  | empty => intro S v _ _ hv s; simpa [vec12AddMul] using hv s
  | cons x F' hxNot ih =>
    intro S v hDisj hMod hv s
    rw [Finset.card_cons, vec12AddMul]
    have hIH := ih S v (Finset.disjoint_of_subset_left (Finset.subset_cons hxNot) hDisj)
      (fun y hy => hMod y (Finset.mem_cons_of_mem hy)) hv
    have hxNotFS : x ∉ F' ∪ S := by
      simp only [Finset.mem_union, not_or]
      exact ⟨hxNot, Finset.disjoint_left.mp hDisj (Finset.mem_cons_self x F')⟩
    have hDx : ((x.val : ℕ) : ZMod 12) = d := hMod x (Finset.mem_cons_self x F')
    have hStep := L4_vec12Step_finset hxNotFS hIH s
    rw [hDx] at hStep
    rw [hStep]
    have hIns : insert x (F' ∪ S) = Finset.cons x F' hxNot ∪ S := by ext y; simp
    rw [hIns]

/-- Exact ALL-12-FIBER DP bridge on `ZMod 1032`: for ANY occupied shift `r0 : ZMod 12` and ANY
    residue fiber `s : ZMod 12`, `(dp12Shift hA r0).get s ≤ 86`! -/
lemma L4_valid1032_all_fibers_le_86 {A : Finset (ZMod 1032)} (hValid : ValidFonSet 1032 11 A)
    (hA : Hist12) (hMatch : ∀ r : ZMod 12, hA.get r = (A.filter (fun x => ((x.val : ℕ) : ZMod 12) = r)).card)
    (r0 : ZMod 12) (hOcc : 1 ≤ hA.get r0) (s : ZMod 12) :
    (dp12Shift hA r0).get s ≤ 86 := by
  have hCardPos : 0 < (A.filter (fun x => ((x.val : ℕ) : ZMod 12) = r0)).card := by
    rw [← hMatch r0]; omega
  obtain ⟨a0, ha0F⟩ := Finset.card_pos.mp hCardPos
  rcases Finset.mem_filter.mp ha0F with ⟨ha0A, ha0Mod⟩
  obtain ⟨h0', hVal'⟩ := L2_translate_zero hValid ha0A
  set B := (A.map (translateZeroEmb a0)).erase 0
  have hMod1032 : ∀ m : ℕ, (((m % 1032 : ℕ) : ZMod 12)) = (m : ZMod 12) := by
    intro m
    have hDM : (m : ZMod 12) = (((1032 * (m / 1032) + m % 1032 : ℕ) : ZMod 12)) := by
      rw [Nat.div_add_mod]
    rw [hDM]; push_cast; rw [show (1032 : ZMod 12) = 0 by decide, zero_mul, zero_add]
  have hCastSub : ∀ x : ZMod 1032,
      (((translateZeroEmb a0 x).val : ℕ) : ZMod 12) = ((x.val : ℕ) : ZMod 12) - r0 := by
    intro x
    have hAdd : a0 + translateZeroEmb a0 x = x := add_sub_cancel a0 x
    have hV : x.val = (a0.val + (translateZeroEmb a0 x).val) % 1032 := by
      conv_lhs => rw [← hAdd]; exact ZMod.val_add a0 (translateZeroEmb a0 x)
    have hC : ((x.val : ℕ) : ZMod 12) =
        ((a0.val : ℕ) : ZMod 12) + (((translateZeroEmb a0 x).val : ℕ) : ZMod 12) := by
      rw [hV, hMod1032]; push_cast; rfl
    rw [ha0Mod] at hC; linear_combination -hC
  let sl : ZMod 12 → Finset (ZMod 1032) := fun d => B.filter (fun y => ((y.val : ℕ) : ZMod 12) = d)
  have hSlCard : ∀ d : ZMod 12,
      (if d = 0 then hA.get r0 - 1 else hA.get (r0 + d)) = (sl d).card := by
    intro d
    rw [hMatch r0, hMatch (r0 + d)]
    by_cases hd0 : d = 0
    · subst hd0; simp only [↓reduceIte]
      have hEq0 : ((A.filter (fun x => ((x.val : ℕ) : ZMod 12) = r0)).erase a0).map (translateZeroEmb a0) =
          sl 0 := by
        ext y; simp only [sl, B, Finset.mem_map, Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨hxa0, hxA, hxM⟩, rfl⟩
          exact ⟨⟨sub_ne_zero.mpr hxa0, ⟨x, hxA, rfl⟩⟩, by rw [hCastSub, hxM, sub_self]⟩
        · rintro ⟨⟨hy0, ⟨x, hxA, rfl⟩⟩, hyM⟩
          rw [hCastSub] at hyM
          exact ⟨x, ⟨fun h => hy0 (h ▸ sub_self a0), hxA, sub_eq_zero.mp hyM⟩, rfl⟩
      rw [← hEq0, Finset.card_map, Finset.card_erase_of_mem ha0F]
    · simp only [hd0, ↓reduceIte]
      have hEqD : (A.filter (fun x => ((x.val : ℕ) : ZMod 12) = r0 + d)).map (translateZeroEmb a0) =
          sl d := by
        ext y; simp only [sl, B, Finset.mem_map, Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨hxA, hxM⟩, rfl⟩
          have hxa0 : x ≠ a0 := by intro h; subst h; rw [ha0Mod] at hxM; exact hd0 (by linear_combination -hxM)
          exact ⟨⟨sub_ne_zero.mpr hxa0, ⟨x, hxA, rfl⟩⟩, by rw [hCastSub, hxM]; ring⟩
        · rintro ⟨⟨_, ⟨x, hxA, rfl⟩⟩, hyM⟩
          rw [hCastSub] at hyM
          exact ⟨x, ⟨hxA, by linear_combination hyM⟩, rfl⟩
      rw [← hEqD, Finset.card_map]
  -- Chain `L4_vec12AddMul_slice` across `d = 0, 1, ..., 11`:
  have hBase : ∀ s' : ZMod 12, vec12Init.get s' =
      ((∅ : Finset (ZMod 1032)).powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 12) = s')).card := by
    intro s'; rw [L2_vec12Init_get, Finset.powerset_empty]
    by_cases hs0 : s' = 0
    · subst hs0; decide
    · simp only [hs0, ↓reduceIte]
      have hE : (({∅} : Finset (Finset (ZMod 1032))).filter
          (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 12) = s')) = ∅ := by
        ext W; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl; simpa using Ne.symm hs0
      rw [hE, Finset.card_empty]
  have hStepSl : ∀ (d : ZMod 12) (S : Finset (ZMod 1032)) (v : Vec12),
      (∀ y ∈ S, ((y.val : ℕ) : ZMod 12) ≠ d) →
      (∀ s' : ZMod 12, v.get s' =
        (S.powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 12) = s')).card) →
      ∀ s' : ZMod 12, (vec12AddMul d (sl d).card v).get s' =
        ((sl d ∪ S).powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 12) = s')).card := by
    intro d S v hDisjP hv
    refine L4_vec12AddMul_slice d (sl d) S v ?_ (fun y hy => (Finset.mem_filter.mp hy).2) hv
    rw [Finset.disjoint_left]; intro y hyD hyS
    exact hDisjP y hyS (Finset.mem_filter.mp hyD).2
  have hD0 := hStepSl 0 ∅ vec12Init (by simp) hBase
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
  have hUnionB : sl 11 ∪ (sl 10 ∪ (sl 9 ∪ (sl 8 ∪ (sl 7 ∪ (sl 6 ∪ (sl 5 ∪ (sl 4 ∪ (sl 3 ∪ (sl 2 ∪ (sl 1 ∪ (sl 0 ∪ ∅))))))))))) = B := by
    ext y; simp only [sl, Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, or_false]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro hy
      have hLt12 : y.val % 12 < 12 := Nat.mod_lt _ (by decide)
      have hCastMod : ((y.val : ℕ) : ZMod 12) = ((y.val % 12 : ℕ) : ZMod 12) := by
        apply ZMod.val_injective 12; simp
      rw [hCastMod]
      interval_cases (y.val % 12) <;> simp [hy]
  have hDpEq : (dp12Shift hA r0).get s =
      (B.powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 12) = s)).card := by
    unfold dp12Shift
    dsimp only
    rw [hSlCard 0, hSlCard 1, hSlCard 2, hSlCard 3, hSlCard 4, hSlCard 5,
        hSlCard 6, hSlCard 7, hSlCard 8, hSlCard 9, hSlCard 10, hSlCard 11,
        hD11 s, hUnionB]
  rw [hDpEq]
  set ZB := B.powerset.filter (fun W => (((∑ y ∈ W, y).val : ℕ) : ZMod 12) = s)
  have hInjSum : Set.InjOn (fun W : Finset (ZMod 1032) => ∑ y ∈ W, y) ↑ZB :=
    fun W1 h1 W2 h2 hE => L2_powerset_inj hVal' h0'
      (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hE
  have hImgSub : ZB.image (fun W : Finset (ZMod 1032) => ∑ y ∈ W, y) ⊆
      (Finset.univ : Finset (ZMod 1032)).filter (fun z => z.val % 12 = s.val) := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨W, hW, rfl⟩
    have hCast : ((((∑ y ∈ W, y).val : ℕ) : ZMod 12)) = s := (Finset.mem_filter.mp hW).2
    have hVal : ((((∑ y ∈ W, y).val : ℕ) : ZMod 12)).val = s.val := congrArg ZMod.val hCast
    rw [ZMod.val_natCast] at hVal
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVal⟩
  have hFib86 : ((Finset.univ : Finset (ZMod 1032)).filter (fun z => z.val % 12 = s.val)).card = 86 := by
    have hEqImg : ((Finset.univ : Finset (ZMod 1032)).filter (fun z => z.val % 12 = s.val)) =
        (Finset.range 86).image (fun k => ((12 * k + s.val : ℕ) : ZMod 1032)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      have hsLt : s.val < 12 := ZMod.val_lt s
      constructor
      · intro hMod
        refine ⟨z.val / 12, ?_, ?_⟩
        · have hzLt : z.val < 1032 := ZMod.val_lt z; omega
        · apply ZMod.val_injective 1032
          have hDiv : 12 * (z.val / 12) + s.val = z.val := by omega
          rw [hDiv, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt z)]
      · rintro ⟨k, hk, rfl⟩
        have hLt : 12 * k + s.val < 1032 := by omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hLt]; omega
    rw [hEqImg, Finset.card_image_of_injOn, Finset.card_range]
    intro k1 hk1 k2 hk2 hEq
    have hk1' := Finset.mem_range.mp hk1
    have hk2' := Finset.mem_range.mp hk2
    have hsLt : s.val < 12 := ZMod.val_lt s
    have hVal := congrArg ZMod.val hEq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hVal
    omega
  have hLe86 := Finset.card_le_card hImgSub
  rw [Finset.card_image_of_injOn hInjSum, hFib86] at hLe86
  exact hLe86

end Vec12AlgebraAndFonollosa

/-- NOTE FOR `Challenge.lean`: Copy `ValidFonSet` and this exact theorem signature! -/
theorem n1032_mod12_multishift_impossible :
    ¬ ∃ A : Finset (ZMod 1032), ValidFonSet 1032 11 A := by
  rintro ⟨A0, hValid0⟩
  let cnt0 : Fin 12 → ℕ := fun r => (A0.filter (fun x => x.val % 12 = r.val)).card
  obtain ⟨rMax, _, hrMaxGe⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 12)) cnt0
    ⟨0, Finset.mem_univ 0⟩
  have hMaxPos : 1 ≤ cnt0 rMax := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by rw [hValid0.1]; decide : 0 < A0.card)
    let rx : Fin 12 := ⟨x0.val % 12, Nat.mod_lt _ (by decide)⟩
    have hPosX : 1 ≤ cnt0 rx := Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr ⟨hx0, rfl⟩⟩
    exact le_trans hPosX (hrMaxGe rx (Finset.mem_univ rx))
  obtain ⟨aMax, haMaxF⟩ := Finset.card_pos.mp (by omega : 0 < cnt0 rMax)
  rcases Finset.mem_filter.mp haMaxF with ⟨haMaxA0, haMaxMod⟩
  obtain ⟨_h0', hVal1⟩ := L2_translate_zero hValid0 haMaxA0
  set A1 := A0.map (translateZeroEmb aMax)
  have hShiftPerm : ∀ d < 12,
      (A1.filter (fun z => z.val % 12 = d)).card =
        cnt0 ⟨(rMax.val + d) % 12, Nat.mod_lt _ (by decide)⟩ := by
    intro d hd
    have hEq : (A0.filter (fun x => x.val % 12 = (rMax.val + d) % 12)).map (translateZeroEmb aMax) =
        A1.filter (fun z => z.val % 12 = d) := by
      ext z; simp only [A1, Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hxA, hxM⟩, rfl⟩
        have hAdd : aMax + translateZeroEmb aMax x = x := add_sub_cancel aMax x
        have hV : x.val = (aMax.val + (translateZeroEmb aMax x).val) % 1032 := by
          conv_lhs => rw [← hAdd]; exact ZMod.val_add aMax (translateZeroEmb aMax x)
        have hM12 : x.val % 12 = (aMax.val + (translateZeroEmb aMax x).val) % 12 := by
          rw [hV, Nat.mod_mod_of_dvd _ ⟨86, by decide⟩]
        have hLt : (translateZeroEmb aMax x).val % 12 < 12 := Nat.mod_lt _ (by decide)
        rw [Nat.add_mod, haMaxMod] at hM12
        exact ⟨⟨x, hxA, rfl⟩, by omega⟩
      · rintro ⟨⟨x, hxA, rfl⟩, hzM⟩
        have hAdd : aMax + translateZeroEmb aMax x = x := add_sub_cancel aMax x
        have hV : x.val = (aMax.val + (translateZeroEmb aMax x).val) % 1032 := by
          conv_lhs => rw [← hAdd]; exact ZMod.val_add aMax (translateZeroEmb aMax x)
        have hM12 : x.val % 12 = (aMax.val + (translateZeroEmb aMax x).val) % 12 := by
          rw [hV, Nat.mod_mod_of_dvd _ ⟨86, by decide⟩]
        exact ⟨x, ⟨hxA, by rw [hM12, Nat.add_mod, haMaxMod, hzM]⟩, rfl⟩
    dsimp only [cnt0]; rw [← hEq, Finset.card_map]
  -- Optionally negate `A1` if `c1(1) > c1(11)` so `c(1) ≤ c(11)` while keeping `c(0)` maximal!
  have hNegBucket : ∀ d < 12,
      ((A1.map (negEmb 1032)).filter (fun z => z.val % 12 = d)).card =
        (A1.filter (fun x => x.val % 12 = (12 - d) % 12)).card := by
    intro d hd
    have hEq : (A1.filter (fun x => x.val % 12 = (12 - d) % 12)).map (negEmb 1032) =
        (A1.map (negEmb 1032)).filter (fun z => z.val % 12 = d) := by
      ext z; simp only [Finset.mem_map, Finset.mem_filter, negEmb, Function.Embedding.coeFn_mk]
      have hNegMod : ∀ x : ZMod 1032, (-x).val % 12 = (12 - x.val % 12) % 12 := by
        intro x
        by_cases hx0 : x = 0
        · subst hx0; decide
        · have hV : (-x).val = 1032 - x.val := by
            have hAdd0 : ((-x + x : ZMod 1032)).val = 0 := by rw [neg_add_cancel]; rfl
            rw [ZMod.val_add] at hAdd0
            have hxPos : 0 < x.val := Nat.pos_of_ne_zero (fun hv => hx0 (ZMod.val_injective 1032 hv))
            have hNegLt : (-x).val < 1032 := ZMod.val_lt (-x)
            have hxLt : x.val < 1032 := ZMod.val_lt x
            omega
          have hxLt : x.val < 1032 := ZMod.val_lt x
          rw [hV]; omega
      constructor
      · rintro ⟨x, ⟨hxA, hxM⟩, rfl⟩
        exact ⟨⟨x, hxA, rfl⟩, by rw [hNegMod, hxM]; omega⟩
      · rintro ⟨⟨x, hxA, rfl⟩, hzM⟩
        rw [hNegMod] at hzM
        exact ⟨x, ⟨hxA, by omega⟩, rfl⟩
    rw [← hEq, Finset.card_map]
  -- Choose `A'` = `A1` or `A1.map (negEmb 1032)` with `c(1) ≤ c(11)` and `∀ d < 12, c(d) ≤ c(0)`:
  have hExA' : ∃ A' : Finset (ZMod 1032), ValidFonSet 1032 11 A' ∧
      1 ≤ (A'.filter (fun z => z.val % 12 = 0)).card ∧
      (∀ d < 12, (A'.filter (fun z => z.val % 12 = d)).card ≤ (A'.filter (fun z => z.val % 12 = 0)).card) ∧
      (A'.filter (fun z => z.val % 12 = 1)).card ≤ (A'.filter (fun z => z.val % 12 = 11)).card := by
    have h1Max : ∀ d < 12, (A1.filter (fun z => z.val % 12 = d)).card ≤
        (A1.filter (fun z => z.val % 12 = 0)).card := by
      intro d hd; rw [hShiftPerm d hd, hShiftPerm 0 (by decide)]
      have h0Eq : (⟨(rMax.val + 0) % 12, Nat.mod_lt _ (by decide)⟩ : Fin 12) = rMax := by
        apply Fin.ext; dsimp only; rw [add_zero, Nat.mod_eq_of_lt rMax.isLt]
      rw [h0Eq]; exact hrMaxGe _ (Finset.mem_univ _)
    have h1Pos : 1 ≤ (A1.filter (fun z => z.val % 12 = 0)).card := by
      rw [hShiftPerm 0 (by decide)]
      have h0Eq : (⟨(rMax.val + 0) % 12, Nat.mod_lt _ (by decide)⟩ : Fin 12) = rMax := by
        apply Fin.ext; dsimp only; rw [add_zero, Nat.mod_eq_of_lt rMax.isLt]
      rw [h0Eq]; exact hMaxPos
    by_cases hOrd : (A1.filter (fun z => z.val % 12 = 1)).card ≤ (A1.filter (fun z => z.val % 12 = 11)).card
    · exact ⟨A1, hVal1, h1Pos, h1Max, hOrd⟩
    · refine ⟨A1.map (negEmb 1032), L2_validFonSet_neg hVal1, ?_, ?_, ?_⟩
      · rw [hNegBucket 0 (by decide)]; exact h1Pos
      · intro d hd; rw [hNegBucket d hd, hNegBucket 0 (by decide)]
        exact h1Max ((12 - d) % 12) (Nat.mod_lt _ (by decide))
      · rw [hNegBucket 1 (by decide), hNegBucket 11 (by decide)]; norm_num at *; omega
  obtain ⟨A', hVal', hc0Pos, hcLe0, hc1Le11⟩ := hExA'
  let c : ℕ → ℕ := fun d => (A'.filter (fun z => z.val % 12 = d)).card
  have hMod6Cap : ∀ s < 6, (A'.filter (fun z => z.val % 6 = s)).card ≤ 3 := by
    intro s _
    have hLt := L3_fiber_pigeonhole_1032 (g := 6) (q := 172) (m := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) hVal' s
    omega
  have hMod3Cap : ∀ t < 3, (A'.filter (fun z => z.val % 3 = t)).card ≤ 4 := by
    intro t _
    have hLt := L3_fiber_pigeonhole_1032 (g := 3) (q := 344) (m := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) hVal' t
    omega
  have hPair6 : ∀ s < 6, c s + c (s + 6) = (A'.filter (fun z => z.val % 6 = s)).card := by
    intro s hs
    have hDisj : Disjoint (A'.filter (fun z => z.val % 12 = s))
        (A'.filter (fun z => z.val % 12 = s + 6)) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have m1 := (Finset.mem_filter.mp h1).2; have m2 := (Finset.mem_filter.mp h2).2; omega
    have hUn : (A'.filter (fun z => z.val % 12 = s)) ∪
        (A'.filter (fun z => z.val % 12 = s + 6)) = A'.filter (fun z => z.val % 6 = s) := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter]
      have hLt12 : z.val % 12 < 12 := Nat.mod_lt _ (by decide)
      have hM6 : z.val % 6 = (z.val % 12) % 6 := (Nat.mod_mod_of_dvd z.val ⟨2, by decide⟩).symm
      constructor
      · rintro (⟨hz, h1⟩ | ⟨hz, h2⟩) <;> exact ⟨hz, by omega⟩
      · rintro ⟨hz, h6⟩; by_cases hL : z.val % 12 < 6
        · exact Or.inl ⟨hz, by omega⟩
        · exact Or.inr ⟨hz, by omega⟩
    dsimp only [c]; rw [← Finset.card_union_of_disjoint hDisj, hUn]
  have hAntLe3 : ∀ s < 6, c s + c (s + 6) ≤ 3 :=
    fun s hs => (hPair6 s hs).trans_le (hMod6Cap s hs)
  have hc0Bounds : c 0 = 1 ∨ c 0 = 2 ∨ c 0 = 3 := by
    have h0 := hAntLe3 0 (by decide)
    dsimp only [c] at h0 ⊢
    omega
  have hQuad3 : ∀ t < 3, c t + c (t + 3) + c (t + 6) + c (t + 9) =
      (A'.filter (fun z => z.val % 3 = t)).card := by
    intro t ht
    have h6_1 := hPair6 t (by omega)
    have h6_2 := hPair6 (t + 3) (by omega)
    have hDisj : Disjoint (A'.filter (fun z => z.val % 6 = t))
        (A'.filter (fun z => z.val % 6 = t + 3)) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have m1 := (Finset.mem_filter.mp h1).2; have m2 := (Finset.mem_filter.mp h2).2; omega
    have hUn : (A'.filter (fun z => z.val % 6 = t)) ∪
        (A'.filter (fun z => z.val % 6 = t + 3)) = A'.filter (fun z => z.val % 3 = t) := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter]
      have hLt6 : z.val % 6 < 6 := Nat.mod_lt _ (by decide)
      have hM3 : z.val % 3 = (z.val % 6) % 3 := (Nat.mod_mod_of_dvd z.val ⟨2, by decide⟩).symm
      constructor
      · rintro (⟨hz, h1⟩ | ⟨hz, h2⟩) <;> exact ⟨hz, by omega⟩
      · rintro ⟨hz, h3⟩; by_cases hL : z.val % 6 < 3
        · exact Or.inl ⟨hz, by omega⟩
        · exact Or.inr ⟨hz, by omega⟩
    rw [show t + 3 + 6 = t + 9 by omega] at h6_2
    have hCardU : (A'.filter (fun z => z.val % 6 = t)).card +
        (A'.filter (fun z => z.val % 6 = t + 3)).card =
        (A'.filter (fun z => z.val % 3 = t)).card := by
      rw [← Finset.card_union_of_disjoint hDisj, hUn]
    omega
  set s0 := (A'.filter (fun z => z.val % 3 = 0)).card
  set s1 := (A'.filter (fun z => z.val % 3 = 1)).card
  set s2 := (A'.filter (fun z => z.val % 3 = 2)).card
  have hs0Le4 : s0 ≤ 4 := hMod3Cap 0 (by decide)
  have hs1Le4 : s1 ≤ 4 := hMod3Cap 1 (by decide)
  have hs2Le4 : s2 ≤ 4 := hMod3Cap 2 (by decide)
  have hSum3Eq11 : s0 + s1 + s2 = 11 := by
    have hD01 : Disjoint (A'.filter (fun z => z.val % 3 = 0))
        (A'.filter (fun z => z.val % 3 = 1)) := by
      rw [Finset.disjoint_left]; intro z h0 h1
      have m0 := (Finset.mem_filter.mp h0).2; have m1 := (Finset.mem_filter.mp h1).2; omega
    have hD01_2 : Disjoint ((A'.filter (fun z => z.val % 3 = 0)) ∪
        (A'.filter (fun z => z.val % 3 = 1))) (A'.filter (fun z => z.val % 3 = 2)) := by
      rw [Finset.disjoint_left]; intro z h01 h2
      have m2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have m0 := (Finset.mem_filter.mp h0).2; omega
      · have m1 := (Finset.mem_filter.mp h1).2; omega
    have hUAll : ((A'.filter (fun z => z.val % 3 = 0)) ∪
        (A'.filter (fun z => z.val % 3 = 1))) ∪ (A'.filter (fun z => z.val % 3 = 2)) = A' := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => by rcases h with ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz,
             fun hz => by have : z.val % 3 = 0 ∨ z.val % 3 = 1 ∨ z.val % 3 = 2 := by omega
                          rcases this with h0 | h1 | h2
                          · exact Or.inl (Or.inl ⟨hz, h0⟩)
                          · exact Or.inl (Or.inr ⟨hz, h1⟩)
                          · exact Or.inr ⟨hz, h2⟩⟩
    dsimp only [s0, s1, s2]
    rw [← Finset.card_union_of_disjoint hD01, ← Finset.card_union_of_disjoint hD01_2, hUAll, hVal'.1]
  have hsCases : (s0 = 3 ∧ s1 = 4 ∧ s2 = 4) ∨ (s0 = 4 ∧ s1 = 3 ∧ s2 = 4) ∨ (s0 = 4 ∧ s1 = 4 ∧ s2 = 3) := by omega
  let q0 := (c 0, c 3, c 6, c 9)
  let q1 := (c 1, c 4, c 7, c 10)
  let q2 := (c 2, c 5, c 8, c 11)
  have hq0 : q0 ∈ genMod3QuadsFixed0 (c 0) s0 :=
    List.mem_filter.mpr ⟨L1_mem_genMod3Quads le_rfl (hcLe0 3 (by decide))
      (hcLe0 6 (by decide)) (hcLe0 9 (by decide)) (hAntLe3 0 (by decide))
      (hAntLe3 3 (by decide)) (hQuad3 0 (by decide)), decide_eq_true rfl⟩
  have hq1 : q1 ∈ genMod3Quads (c 0) s1 :=
    L1_mem_genMod3Quads (hcLe0 1 (by decide)) (hcLe0 4 (by decide))
      (hcLe0 7 (by decide)) (hcLe0 10 (by decide)) (hAntLe3 1 (by decide))
      (hAntLe3 4 (by decide)) (hQuad3 1 (by decide))
  have hq2 : q2 ∈ genMod3Quads (c 0) s2 :=
    L1_mem_genMod3Quads (hcLe0 2 (by decide)) (hcLe0 5 (by decide))
      (hcLe0 8 (by decide)) (hcLe0 11 (by decide)) (hAntLe3 2 (by decide))
      (hAntLe3 5 (by decide)) (hQuad3 2 (by decide))
  let hA' : Hist12 := makeHist12 q0 q1 q2
  have hKilled : kills86Hist12 hA' = true :=
    L1_all_norm_slices_killed hc0Bounds hsCases hq0 hq1 hq2 hc1Le11
  have hMatch : ∀ r : ZMod 12, hA'.get r = (A'.filter (fun x => ((x.val : ℕ) : ZMod 12) = r)).card := by
    intro r
    have hEqF : A'.filter (fun x => ((x.val : ℕ) : ZMod 12) = r) =
        A'.filter (fun x => x.val % 12 = r.val) := by
      ext x; simp only [Finset.mem_filter, and_congr_right_iff]
      intro _; constructor
      · intro h; have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast] at hv
      · intro h; apply ZMod.val_injective 12; rw [ZMod.val_natCast, h]
    rw [hEqF]
    fin_cases r <;> rfl
  have hContra : ∀ r0 : ZMod 12, 1 ≤ hA'.get r0 → (dp12Shift hA' r0).anyGt 86 = true → False := by
    intro r0 hOcc hGt
    obtain ⟨s, hsGt⟩ := (L2_vec12_anyGt_iff _ 86).mp hGt
    have hLe := L4_valid1032_all_fibers_le_86 hVal' hA' hMatch r0 hOcc s
    omega
  unfold kills86Hist12 at hKilled
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hKilled
  rcases hKilled with (((((((((((⟨hO,hG⟩|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)|⟨hO,hG⟩)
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

/-- Mandatory Exact-Sharpness Mutant (`M46`, sharp by `+1`!):
    Raising the mod-12 fiber threshold from `86` (`N = 1,032`) to `87` (`N = 1,044`) FAILS:
    `hW = ⟨2, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 2⟩` (`sum = 11, c_6 ≤ 3, c_3 ≤ 4`) survives
    ALL 12 occupied shifts across ALL 12 residue fibers (`max ≤ 87`)! -/
theorem mutant_M46_q87_permits_mod12_histogram :
    ∃ hW : Hist12,
      (hW.h0, hW.h3, hW.h6, hW.h9) ∈ genMod3QuadsFixed0 2 4 ∧
      (hW.h1, hW.h4, hW.h7, hW.h10) ∈ genMod3Quads 2 3 ∧
      (hW.h2, hW.h5, hW.h8, hW.h11) ∈ genMod3Quads 2 4 ∧
      hW.h1 ≤ hW.h11 ∧
      ¬ (∃ r0 : ZMod 12, 1 ≤ hW.get r0 ∧ (dp12Shift hW r0).anyGt 87 = true) := by
  refine ⟨makeHist12 (2, 1, 1, 0) (0, 1, 1, 1) (0, 1, 1, 2), ?_, ?_, ?_, by decide, ?_⟩
  · exact List.mem_filter.mpr ⟨L1_mem_genMod3Quads (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), by decide⟩
  · exact L1_mem_genMod3Quads (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact L1_mem_genMod3Quads (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · rintro ⟨r0, hOcc, hGt⟩
    fin_cases r0 <;> (revert hOcc hGt; decide)

#print axioms n1032_mod12_multishift_impossible
#print axioms mutant_M46_q87_permits_mod12_histogram
