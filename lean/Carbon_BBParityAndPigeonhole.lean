import Mathlib

open scoped Matrix

/-!
# Carbon_BBParityAndPigeonhole — Tier-1 Dual-Kernel Proof #11 (Lean 4.36.0 + nanoda_bin)
Machine-certifies BOTH algebraic reductions behind QForge's 0-byte-DRAT exact BB prover:
1. Even-Right-Weight Parity Theorem: Over `ZMod 2`, if every column of `A` sums to `0`
   and every column of `B` sums to `1`, then `A *ᵥ eL = B *ᵥ eR` forces `∑ j, eR j = 0`.
2. `y`-Pigeonhole Translation Anchor Theorem: On `ZMod (2 * r) × ZMod m` (`1 ≤ r`, `1 ≤ m`),
   any `Finset` `S` with `m < S.card` admits a translate `S - g0` (`translateSub S g0`)
   containing BOTH `(0, 0)` and `((dx : ZMod (2 * r)), 0)` with `1 ≤ dx ∧ dx ≤ r`.
-/

/-- Exact group translate `S - g0 = {x - g0 | x ∈ S}` without requiring `DecidableEq`. -/
def translateSub {G : Type*} [AddCommGroup G] (S : Finset G) (g0 : G) : Finset G :=
  S.map ⟨fun x => x - g0, fun a b h => by
    calc a = a - g0 + g0 := (sub_add_cancel a g0).symm
      _ = b - g0 + g0 := congrArg (fun z => z + g0) h
      _ = b := sub_add_cancel b g0⟩

section HelperLemmas

/-- L1: Column-sum identity `∑ i, (M *ᵥ v) i = ∑ j, (∑ i, M i j) * v j` over any `CommRing`. -/
lemma L1_sum_mulVec_eq_colSum {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]
    (M : Matrix I J R) (v : J → R) :
    (∑ i : I, Matrix.mulVec M v i) = ∑ j : J, (∑ i : I, M i j) * v j := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_comm

/-- L2: Lee half-cycle folding on `ZMod (2 * r)` (`1 ≤ r`): for `a ≠ b`, either `b - a = ↑dx`
    or `a - b = ↑dx` with `1 ≤ dx ∧ dx ≤ r`. -/
lemma L2_zmod_even_half_range {r : ℕ} (hr : 1 ≤ r)
    (a b : ZMod (2 * r)) (hne : a ≠ b) :
    (∃ dx : ℕ, 1 ≤ dx ∧ dx ≤ r ∧ b - a = (dx : ZMod (2 * r))) ∨
    (∃ dx : ℕ, 1 ≤ dx ∧ dx ≤ r ∧ a - b = (dx : ZMod (2 * r))) := by
  have : NeZero (2 * r) := ⟨by omega⟩
  set d : ZMod (2 * r) := b - a
  have hd_ne0 : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hd_val_ne0 : d.val ≠ 0 := by
    intro h0
    apply hd_ne0
    rw [← ZMod.natCast_zmod_val d, h0, Nat.cast_zero]
  have hd_lt : d.val < 2 * r := ZMod.val_lt d
  by_cases hle : d.val ≤ r
  · exact Or.inl ⟨d.val, by omega, hle, (ZMod.natCast_zmod_val d).symm⟩
  · refine Or.inr ⟨2 * r - d.val, by omega, by omega, ?_⟩
    have hNat : d.val + (2 * r - d.val) = 2 * r := by omega
    have hSum : (d.val : ZMod (2 * r)) + ((2 * r - d.val : ℕ) : ZMod (2 * r)) = 0 := by
      rw [← Nat.cast_add, hNat, ZMod.natCast_self]
    have hd_cast : (d.val : ZMod (2 * r)) = b - a := ZMod.natCast_zmod_val d
    rw [hd_cast] at hSum
    linear_combination -hSum

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `translateSub` and this exact theorem signature! -/
theorem bb_even_right_parity_and_y_pigeonhole_translate
    {I JL JR : Type*} [Fintype I] [Fintype JL] [Fintype JR]
    (A : Matrix I JL (ZMod 2)) (B : Matrix I JR (ZMod 2))
    (eL : JL → ZMod 2) (eR : JR → ZMod 2)
    (hColA : ∀ j : JL, (∑ i : I, A i j) = 0)
    (hColB : ∀ j : JR, (∑ i : I, B i j) = 1)
    (hSyzygy : Matrix.mulVec A eL = Matrix.mulVec B eR)
    (r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (S : Finset (ZMod (2 * r) × ZMod m)) (hCard : m < S.card) :
    ((∑ j : JR, eR j) = 0) ∧
    (∃ (g0 : ZMod (2 * r) × ZMod m) (dx : ℕ),
      1 ≤ dx ∧ dx ≤ r ∧
      (0, 0) ∈ translateSub S g0 ∧
      ((dx : ZMod (2 * r)), 0) ∈ translateSub S g0) := by
  constructor
  · have hA : (∑ i : I, Matrix.mulVec A eL i) = ∑ j : JL, (∑ i : I, A i j) * eL j :=
      L1_sum_mulVec_eq_colSum A eL
    have hB : (∑ i : I, Matrix.mulVec B eR i) = ∑ j : JR, (∑ i : I, B i j) * eR j :=
      L1_sum_mulVec_eq_colSum B eR
    have hEq : (∑ j : JL, (∑ i : I, A i j) * eL j) = (∑ j : JR, (∑ i : I, B i j) * eR j) := by
      rw [← hA, ← hB, hSyzygy]
    simp only [hColA, zero_mul, Finset.sum_const_zero, hColB, one_mul] at hEq
    exact hEq.symm
  · have : NeZero m := ⟨by omega⟩
    have hUnivCard : (Finset.univ : Finset (ZMod m)).card < S.card := by
      rw [Finset.card_univ, ZMod.card]
      exact hCard
    obtain ⟨p, hpS, q, hqS, hpq_ne, hy_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hUnivCard
        (fun x (_ : x ∈ S) => Finset.mem_univ x.2)
    have hx_ne : p.1 ≠ q.1 := fun hx_eq => hpq_ne (Prod.ext hx_eq hy_eq)
    rcases L2_zmod_even_half_range hr p.1 q.1 hx_ne with ⟨dx, h1, h2, hqp⟩ | ⟨dx, h1, h2, hpq⟩
    · refine ⟨p, dx, h1, h2, ?_, ?_⟩
      · exact Finset.mem_map.mpr ⟨p, hpS, sub_self p⟩
      · refine Finset.mem_map.mpr ⟨q, hqS, ?_⟩
        exact Prod.ext hqp (sub_eq_zero.mpr hy_eq.symm)
    · refine ⟨q, dx, h1, h2, ?_, ?_⟩
      · exact Finset.mem_map.mpr ⟨q, hqS, sub_self q⟩
      · refine Finset.mem_map.mpr ⟨p, hpS, ?_⟩
        exact Prod.ext hpq (sub_eq_zero.mpr hy_eq)

/-- Mandatory In-Kernel Non-Vacuity Mutant (`M11`):
    Proves on `ZMod 4 × ZMod 2` (`r = 2, m = 2`) that relaxing `m < S.card` to `m ≤ S.card`
    FAILS on `S = {(0, 0), (0, 1)}` (`S.card = 2 = m`). -/
theorem mutant_M11_card_eq_m_fails :
    ¬ (∀ S : Finset (ZMod 4 × ZMod 2), 2 ≤ S.card →
        ∃ (g0 : ZMod 4 × ZMod 2) (dx : ℕ),
          1 ≤ dx ∧ dx ≤ 2 ∧
          (0, 0) ∈ translateSub S g0 ∧
          ((dx : ZMod 4), 0) ∈ translateSub S g0) := by
  intro hMut
  have hne01 : ((0 : ZMod 4), (0 : ZMod 2)) ≠ (0, 1) := by
    intro hEq
    exact (by decide : (0 : ZMod 2) ≠ 1) (congrArg Prod.snd hEq)
  let S2 : Finset (ZMod 4 × ZMod 2) := {(0, 0), (0, 1)}
  have hCard2 : 2 ≤ S2.card := by
    rw [Finset.card_pair hne01]
  obtain ⟨g0, dx, h1, h2, h0, hDx⟩ := hMut S2 hCard2
  rcases Finset.mem_map.mp h0 with ⟨p, hpS, hpEq⟩
  rcases Finset.mem_map.mp hDx with ⟨q, hqS, hqEq⟩
  have hp1 : p.1 = 0 := by
    rcases Finset.mem_insert.mp hpS with rfl | hpSing
    · rfl
    · rw [Finset.mem_singleton.mp hpSing]
  have hq1 : q.1 = 0 := by
    rcases Finset.mem_insert.mp hqS with rfl | hqSing
    · rfl
    · rw [Finset.mem_singleton.mp hqSing]
  have hpSub : p - g0 = (0, 0) := hpEq
  have hqSub : q - g0 = ((dx : ZMod 4), 0) := hqEq
  have hg0_1 : p.1 - g0.1 = 0 := congrArg Prod.fst hpSub
  have hdx_eq : q.1 - g0.1 = (dx : ZMod 4) := congrArg Prod.fst hqSub
  rw [hp1] at hg0_1
  rw [hq1, hg0_1] at hdx_eq
  have hdx_cases : dx = 1 ∨ dx = 2 := by omega
  rcases hdx_cases with rfl | rfl
  · exact (by decide : (0 : ZMod 4) ≠ ((1 : ℕ) : ZMod 4)) hdx_eq
  · exact (by decide : (0 : ZMod 4) ≠ ((2 : ℕ) : ZMod 4)) hdx_eq

#print axioms bb_even_right_parity_and_y_pigeonhole_translate
#print axioms mutant_M11_card_eq_m_fails
