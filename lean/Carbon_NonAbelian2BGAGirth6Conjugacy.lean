import Mathlib

/-!
# Carbon_NonAbelian2BGAGirth6Conjugacy — Tier-1 Dual-Kernel Proof #12 (Lean 4.36.0 + nanoda_bin)
Machine-certifies the Non-Abelian 2BGA Girth-6 Conjugacy-Class Disjointness Theorem:
For any group `G` and finite subsets `SA SB : Finset G`, if:
1. Off-diagonal left quotients `(a1, a2) ↦ a1⁻¹ * a2` on `SA` are injective,
2. Off-diagonal right quotients `(b1, b2) ↦ b1 * b2⁻¹` on `SB` are injective, and
3. No `a1⁻¹ * a2` (`a1 ≠ a2 ∈ SA`) is conjugate (`IsConj`) in `G` to `b2 * b1⁻¹` (`b1 ≠ b2 ∈ SB`),
then NO two distinct checks `g1 ≠ g2` share `≥ 2` qubits across `[L(SA) | R(SB)]`:
`|(leftCheckNbr SA g1 ∩ leftCheckNbr SA g2)| + |(rightCheckNbr SB g1 ∩ rightCheckNbr SB g2)| ≤ 1`.
Includes mandatory in-kernel `mutant_M12` on `Equiv.Perm (Fin 3)` (`S_3`) proving that dropping
conjugacy disjointness allows a cross-block 4-cycle (`card + card = 2`).
-/

/-- Left-block check neighborhood `{g * a | a ∈ SA}` in `[L(SA) | R(SB)]`. -/
def leftCheckNbr {G : Type*} [Group G] [DecidableEq G] (SA : Finset G) (g : G) : Finset G :=
  SA.image (fun a => g * a)

/-- Right-block check neighborhood `{b * g | b ∈ SB}` in `[L(SA) | R(SB)]`. -/
def rightCheckNbr {G : Type*} [Group G] [DecidableEq G] (SB : Finset G) (g : G) : Finset G :=
  SB.image (fun b => b * g)

section HelperLemmas

/-- L1: Injectivity of off-diagonal `a1⁻¹ * a3` forces `|L_nbr(g1) ∩ L_nbr(g2)| ≤ 1` (`g1 ≠ g2`). -/
lemma L1_left_inter_le_one {G : Type*} [Group G] [DecidableEq G]
    (SA : Finset G)
    (hLeftInj : ∀ a1 ∈ SA, ∀ a2 ∈ SA, ∀ a3 ∈ SA, ∀ a4 ∈ SA,
      a1 ≠ a2 → a3 ≠ a4 → a1⁻¹ * a2 = a3⁻¹ * a4 → a1 = a3 ∧ a2 = a4)
    {g1 g2 : G} (hg : g1 ≠ g2) :
    (leftCheckNbr SA g1 ∩ leftCheckNbr SA g2).card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun q hq q' hq' => ?_)
  by_contra hqq'
  rcases Finset.mem_inter.mp hq with ⟨hq1, hq2⟩
  rcases Finset.mem_inter.mp hq' with ⟨hq'1, hq'2⟩
  rcases Finset.mem_image.mp hq1 with ⟨a1, ha1, hq_g1⟩
  rcases Finset.mem_image.mp hq2 with ⟨a2, ha2, hq_g2⟩
  rcases Finset.mem_image.mp hq'1 with ⟨a3, ha3, hq'_g1⟩
  rcases Finset.mem_image.mp hq'2 with ⟨a4, ha4, hq'_g2⟩
  have ha13 : a1 ≠ a3 := by
    intro hSame
    apply hqq'
    rw [← hq_g1, ← hq'_g1, hSame]
  have ha24 : a2 ≠ a4 := by
    intro hSame
    apply hqq'
    rw [← hq_g2, ← hq'_g2, hSame]
  have hQuot : a1⁻¹ * a3 = a2⁻¹ * a4 := by
    calc a1⁻¹ * a3 = (g1 * a1)⁻¹ * (g1 * a3) := by group
      _ = q⁻¹ * q' := by rw [hq_g1, hq'_g1]
      _ = (g2 * a2)⁻¹ * (g2 * a4) := by rw [← hq_g2, ← hq'_g2]
      _ = a2⁻¹ * a4 := by group
  have hPair := hLeftInj a1 ha1 a3 ha3 a2 ha2 a4 ha4 ha13 ha24 hQuot
  have hgEq : g1 * a1 = g2 * a1 := by
    calc g1 * a1 = q := hq_g1
      _ = g2 * a2 := hq_g2.symm
      _ = g2 * a1 := by rw [← hPair.1]
  exact hg (mul_right_cancel hgEq)

/-- L2: Injectivity of off-diagonal `b1 * b3⁻¹` forces `|R_nbr(g1) ∩ R_nbr(g2)| ≤ 1` (`g1 ≠ g2`). -/
lemma L2_right_inter_le_one {G : Type*} [Group G] [DecidableEq G]
    (SB : Finset G)
    (hRightInj : ∀ b1 ∈ SB, ∀ b2 ∈ SB, ∀ b3 ∈ SB, ∀ b4 ∈ SB,
      b1 ≠ b2 → b3 ≠ b4 → b1 * b2⁻¹ = b3 * b4⁻¹ → b1 = b3 ∧ b2 = b4)
    {g1 g2 : G} (hg : g1 ≠ g2) :
    (rightCheckNbr SB g1 ∩ rightCheckNbr SB g2).card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun q hq q' hq' => ?_)
  by_contra hqq'
  rcases Finset.mem_inter.mp hq with ⟨hq1, hq2⟩
  rcases Finset.mem_inter.mp hq' with ⟨hq'1, hq'2⟩
  rcases Finset.mem_image.mp hq1 with ⟨b1, hb1, hq_g1⟩
  rcases Finset.mem_image.mp hq2 with ⟨b2, hb2, hq_g2⟩
  rcases Finset.mem_image.mp hq'1 with ⟨b3, hb3, hq'_g1⟩
  rcases Finset.mem_image.mp hq'2 with ⟨b4, hb4, hq'_g2⟩
  have hb13 : b1 ≠ b3 := by
    intro hSame
    apply hqq'
    rw [← hq_g1, ← hq'_g1, hSame]
  have hb24 : b2 ≠ b4 := by
    intro hSame
    apply hqq'
    rw [← hq_g2, ← hq'_g2, hSame]
  have hQuot : b1 * b3⁻¹ = b2 * b4⁻¹ := by
    calc b1 * b3⁻¹ = (b1 * g1) * (b3 * g1)⁻¹ := by group
      _ = q * q'⁻¹ := by rw [hq_g1, hq'_g1]
      _ = (b2 * g2) * (b4 * g2)⁻¹ := by rw [← hq_g2, ← hq'_g2]
      _ = b2 * b4⁻¹ := by group
  have hPair := hRightInj b1 hb1 b3 hb3 b2 hb2 b4 hb4 hb13 hb24 hQuot
  have hgEq : b1 * g1 = b1 * g2 := by
    calc b1 * g1 = q := hq_g1
      _ = b2 * g2 := hq_g2.symm
      _ = b1 * g2 := by rw [← hPair.1]
  exact hg (mul_left_cancel hgEq)

/-- L3: Any simultaneous `L`-overlap and `R`-overlap between `g1 ≠ g2` forces
    `IsConj (a1⁻¹ * a2) (b2 * b1⁻¹)` for `a1 ≠ a2 ∈ SA` and `b1 ≠ b2 ∈ SB`! -/
lemma L3_cross_block_forces_isConj {G : Type*} [Group G] [DecidableEq G]
    (SA SB : Finset G) {g1 g2 qL qR : G} (hg : g1 ≠ g2)
    (hqL : qL ∈ leftCheckNbr SA g1 ∩ leftCheckNbr SA g2)
    (hqR : qR ∈ rightCheckNbr SB g1 ∩ rightCheckNbr SB g2) :
    ∃ a1 ∈ SA, ∃ a2 ∈ SA, a1 ≠ a2 ∧
      ∃ b1 ∈ SB, ∃ b2 ∈ SB, b1 ≠ b2 ∧ IsConj (a1⁻¹ * a2) (b2 * b1⁻¹) := by
  rcases Finset.mem_inter.mp hqL with ⟨hL1, hL2⟩
  rcases Finset.mem_inter.mp hqR with ⟨hR1, hR2⟩
  rcases Finset.mem_image.mp hL1 with ⟨a1, ha1, hEqL1⟩
  rcases Finset.mem_image.mp hL2 with ⟨a2, ha2, hEqL2⟩
  rcases Finset.mem_image.mp hR1 with ⟨b1, hb1, hEqR1⟩
  rcases Finset.mem_image.mp hR2 with ⟨b2, hb2, hEqR2⟩
  have hL : g1 * a1 = g2 * a2 := hEqL1.trans hEqL2.symm
  have hR : b1 * g1 = b2 * g2 := hEqR1.trans hEqR2.symm
  have ha12 : a1 ≠ a2 := by
    intro hSame
    rw [hSame] at hL
    exact hg (mul_right_cancel hL)
  have hb12 : b1 ≠ b2 := by
    intro hSame
    rw [hSame] at hR
    exact hg (mul_left_cancel hR)
  refine ⟨a1, ha1, a2, ha2, ha12, b1, hb1, b2, hb2, hb12, ?_⟩
  rw [isConj_iff]
  refine ⟨b2 * g2 * a1, ?_⟩
  have hConj :
      (b2 * g2 * a1) * (a1⁻¹ * a2) * (b2 * g2 * a1)⁻¹ = b2 * b1⁻¹ := by
    calc (b2 * g2 * a1) * (a1⁻¹ * a2) * (b2 * g2 * a1)⁻¹
        = b2 * (g2 * a2) * a1⁻¹ * g2⁻¹ * b2⁻¹ := by group
      _ = b2 * (g1 * a1) * a1⁻¹ * g2⁻¹ * b2⁻¹ := by rw [← hL]
      _ = (b2 * g1) * g2⁻¹ * b2⁻¹ := by group
      _ = b2 * (b1⁻¹ * (b1 * g1)) * g2⁻¹ * b2⁻¹ := by group
      _ = b2 * (b1⁻¹ * (b2 * g2)) * g2⁻¹ * b2⁻¹ := by rw [hR]
      _ = b2 * b1⁻¹ := by group
  exact hConj

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `leftCheckNbr`, `rightCheckNbr`, and this exact signature! -/
theorem nonabelian_2bga_girth6_of_conjugacy_disjoint
    {G : Type*} [Group G] [DecidableEq G]
    (SA SB : Finset G)
    (hLeftInj : ∀ a1 ∈ SA, ∀ a2 ∈ SA, ∀ a3 ∈ SA, ∀ a4 ∈ SA,
      a1 ≠ a2 → a3 ≠ a4 → a1⁻¹ * a2 = a3⁻¹ * a4 → a1 = a3 ∧ a2 = a4)
    (hRightInj : ∀ b1 ∈ SB, ∀ b2 ∈ SB, ∀ b3 ∈ SB, ∀ b4 ∈ SB,
      b1 ≠ b2 → b3 ≠ b4 → b1 * b2⁻¹ = b3 * b4⁻¹ → b1 = b3 ∧ b2 = b4)
    (hConjDisj : ∀ a1 ∈ SA, ∀ a2 ∈ SA, a1 ≠ a2 →
      ∀ b1 ∈ SB, ∀ b2 ∈ SB, b1 ≠ b2 → ¬ IsConj (a1⁻¹ * a2) (b2 * b1⁻¹))
    {g1 g2 : G} (hg : g1 ≠ g2) :
    (leftCheckNbr SA g1 ∩ leftCheckNbr SA g2).card +
      (rightCheckNbr SB g1 ∩ rightCheckNbr SB g2).card ≤ 1 := by
  have hL_le : (leftCheckNbr SA g1 ∩ leftCheckNbr SA g2).card ≤ 1 :=
    L1_left_inter_le_one SA hLeftInj hg
  have hR_le : (rightCheckNbr SB g1 ∩ rightCheckNbr SB g2).card ≤ 1 :=
    L2_right_inter_le_one SB hRightInj hg
  by_cases hL0 : (leftCheckNbr SA g1 ∩ leftCheckNbr SA g2).card = 0
  · omega
  · by_cases hR0 : (rightCheckNbr SB g1 ∩ rightCheckNbr SB g2).card = 0
    · omega
    · obtain ⟨qL, hqL⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hL0)
      obtain ⟨qR, hqR⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hR0)
      obtain ⟨a1, ha1, a2, ha2, ha12, b1, hb1, b2, hb2, hb12, hConj⟩ :=
        L3_cross_block_forces_isConj SA SB hg hqL hqR
      exact False.elim (hConjDisj a1 ha1 a2 ha2 ha12 b1 hb1 b2 hb2 hb12 hConj)

/-- Mandatory In-Kernel Non-Vacuity Mutant (`M12`):
    On `S_3 = Equiv.Perm (Fin 3)`, take `SA = {1, c3}` and `SB = {1, c3}` where `c3 = (0 1 2)`
    has order `3` (so `SA` has 2 distinct off-diagonal left quotients `{c3, c3⁻¹}` and `SB` has 2
    distinct off-diagonal right quotients `{c3, c3⁻¹}`, satisfying `hLeftInj` and `hRightInj`!).
    Dropping `hConjDisj` FAILS: checks `g1 = 1 ≠ g2 = c3` share `2` qubits (`c3` in `L` and `c3` in `R`)! -/
theorem mutant_M12_drop_conjugacy_disjoint_fails_on_S3 :
    ¬ (∀ (SA SB : Finset (Equiv.Perm (Fin 3))),
        (∀ a1 ∈ SA, ∀ a2 ∈ SA, ∀ a3 ∈ SA, ∀ a4 ∈ SA,
          a1 ≠ a2 → a3 ≠ a4 → a1⁻¹ * a2 = a3⁻¹ * a4 → a1 = a3 ∧ a2 = a4) →
        (∀ b1 ∈ SB, ∀ b2 ∈ SB, ∀ b3 ∈ SB, ∀ b4 ∈ SB,
          b1 ≠ b2 → b3 ≠ b4 → b1 * b2⁻¹ = b3 * b4⁻¹ → b1 = b3 ∧ b2 = b4) →
        ∀ g1 g2 : Equiv.Perm (Fin 3), g1 ≠ g2 →
          (leftCheckNbr SA g1 ∩ leftCheckNbr SA g2).card +
            (rightCheckNbr SB g1 ∩ rightCheckNbr SB g2).card ≤ 1) := by
  intro hMut
  let c3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let S : Finset (Equiv.Perm (Fin 3)) := {1, c3}
  have hLeft : ∀ a1 ∈ S, ∀ a2 ∈ S, ∀ a3 ∈ S, ∀ a4 ∈ S,
      a1 ≠ a2 → a3 ≠ a4 → a1⁻¹ * a2 = a3⁻¹ * a4 → a1 = a3 ∧ a2 = a4 := by
    decide
  have hRight : ∀ b1 ∈ S, ∀ b2 ∈ S, ∀ b3 ∈ S, ∀ b4 ∈ S,
      b1 ≠ b2 → b3 ≠ b4 → b1 * b2⁻¹ = b3 * b4⁻¹ → b1 = b3 ∧ b2 = b4 := by
    decide
  have h1ne : (1 : Equiv.Perm (Fin 3)) ≠ c3 := by decide
  have hBad := hMut S S hLeft hRight 1 c3 h1ne
  have hTwo :
      (leftCheckNbr S 1 ∩ leftCheckNbr S c3).card +
        (rightCheckNbr S 1 ∩ rightCheckNbr S c3).card = 2 := by
    decide
  omega

#print axioms nonabelian_2bga_girth6_of_conjugacy_disjoint
#print axioms mutant_M12_drop_conjugacy_disjoint_fails_on_S3
