import Mathlib

/-!
# Carbon_Wave53_ConjugacyDisjointSidon_And_WireCost — Tier-1 Dual-Kernel Proof #73
Machine-certifies two structural theorems harvested from the Dec 12 campaign:
1. **Conjugacy-Disjoint 2BGA Sidon / Girth-6 Theorem (`SL(2, F_8)` & Families `196/197`):**
   Any two-vertex or shared-vertex 2BGA left/right 4-cycle forces `IsConj (a1⁻¹ * a2) (b1⁻¹ * b2)`;
   consequently, conjugacy-disjoint difference sets `(A⁻¹A \ {1})` and `(B⁻¹B \ {1})` eliminate all
   mixed left/right 4-cycles unconditionally in every group `G`.
2. **Planar Steiner Half-Perimeter Wire-Capacity Bound (Family `382`):**
   Any ordered terminal cycle `p : Fin m → ℝ × ℝ` (`m ≥ 2`) routed through any hub `s : ℝ × ℝ`
   satisfies `(1 / 2) * ∑ i, dist (p i) (p (i + 1 mod m)) ≤ ∑ i, dist (p i) s`.
3. **Mandatory Sharpness Mutant (`M73`):**
   Explicit non-Abelian `Equiv.Perm (Fin 3)` witness where conjugacy overlap produces a 4-cycle
   with distinct generators (`a2 ≠ b2`), plus tightness of the half-perimeter wire bound.
-/

section ConjugacyDisjoint2BGA53

/-- Two-vertex 2BGA 4-cycle conjugacy consequence: whenever `g * b1 = a1 * h` and `g * b2 = a2 * h`
    in any group `G`, the left difference `a1⁻¹ * a2` is conjugate to the right difference `b1⁻¹ * b2`. -/
theorem two_vertex_2bga_four_cycle_implies_isConj
    {G : Type*} [Group G] {g h a1 a2 b1 b2 : G}
    (h1 : g * b1 = a1 * h) (h2 : g * b2 = a2 * h) :
    IsConj (a1⁻¹ * a2) (b1⁻¹ * b2) := by
  rw [isConj_iff]
  refine ⟨h⁻¹, ?_⟩
  have hInv1 : h⁻¹ * a1⁻¹ = b1⁻¹ * g⁻¹ := by
    calc
      h⁻¹ * a1⁻¹ = (a1 * h)⁻¹ := (mul_inv_rev a1 h).symm
      _ = (g * b1)⁻¹ := by rw [h1]
      _ = b1⁻¹ * g⁻¹ := mul_inv_rev g b1
  calc
    h⁻¹ * (a1⁻¹ * a2) * (h⁻¹)⁻¹
        = (h⁻¹ * a1⁻¹) * (a2 * h) := by rw [inv_inv]; group
    _ = (b1⁻¹ * g⁻¹) * (g * b2) := by rw [hInv1, ← h2]
    _ = b1⁻¹ * b2 := by group

/-- Shared-vertex 2BGA 4-cycle conjugacy consequence (`h = g`). -/
theorem shared_vertex_2bga_four_cycle_implies_isConj
    {G : Type*} [Group G] {g a1 a2 b1 b2 : G}
    (h : g * b1 = a1 * g ∧ g * b2 = a2 * g) :
    IsConj (a1⁻¹ * a2) (b1⁻¹ * b2) :=
  two_vertex_2bga_four_cycle_implies_isConj h.1 h.2

/-- **Theorem A (Conjugacy-Disjoint 2BGA Sidon / Girth-6 Theorem):**
    If `A, B ⊆ G` have conjugacy-disjoint non-identity quotient sets
    `∀ a1 a2 ∈ A, a1 ≠ a2 → ∀ b1 b2 ∈ B, b1 ≠ b2 → ¬ IsConj (a1⁻¹ * a2) (b1⁻¹ * b2)`,
    then no vertex pair `(g, h)` — and in particular no single vertex `g : G` — admits two distinct
    left/right 2BGA coincidences `g * b1 = a1 * h ∧ g * b2 = a2 * h`. -/
theorem conjugacy_disjoint_2bga_sidon_girth6
    {G : Type*} [Group G] (A B : Set G)
    (hDisj : ∀ a1 ∈ A, ∀ a2 ∈ A, a1 ≠ a2 → ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 →
      ¬ IsConj (a1⁻¹ * a2) (b1⁻¹ * b2)) :
    (¬ ∃ g h : G, ∃ a1 ∈ A, ∃ a2 ∈ A, ∃ b1 ∈ B, ∃ b2 ∈ B,
        a1 ≠ a2 ∧ b1 ≠ b2 ∧ g * b1 = a1 * h ∧ g * b2 = a2 * h) ∧
    (∀ g : G, ¬ ∃ a1 ∈ A, ∃ a2 ∈ A, ∃ b1 ∈ B, ∃ b2 ∈ B,
        a1 ≠ a2 ∧ b1 ≠ b2 ∧ g * b1 = a1 * g ∧ g * b2 = a2 * g) := by
  have hTwo : ¬ ∃ g h : G, ∃ a1 ∈ A, ∃ a2 ∈ A, ∃ b1 ∈ B, ∃ b2 ∈ B,
      a1 ≠ a2 ∧ b1 ≠ b2 ∧ g * b1 = a1 * h ∧ g * b2 = a2 * h := by
    rintro ⟨g, h, a1, ha1, a2, ha2, b1, hb1, b2, hb2, haNe, hbNe, hc1, hc2⟩
    exact hDisj a1 ha1 a2 ha2 haNe b1 hb1 b2 hb2 hbNe
      (two_vertex_2bga_four_cycle_implies_isConj hc1 hc2)
  refine ⟨hTwo, fun g => ?_⟩
  rintro ⟨a1, ha1, a2, ha2, b1, hb1, b2, hb2, haNe, hbNe, hc1, hc2⟩
  exact hTwo ⟨g, g, a1, ha1, a2, ha2, b1, hb1, b2, hb2, haNe, hbNe, hc1, hc2⟩

end ConjugacyDisjoint2BGA53

section PlanarSteinerWireCost53

/-- Cyclic successor permutation on `Fin m` (`m > 0`). -/
def cycNextEquiv53 (m : ℕ) (h : 0 < m) : Fin m ≃ Fin m where
  toFun i := ⟨(i.val + 1) % m, Nat.mod_lt _ h⟩
  invFun i := ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ h⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hEq : i.val + 1 + (m - 1) = i.val + m := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    apply Fin.ext
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hEq : i.val + (m - 1) + 1 = i.val + m := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- General metric-space half-perimeter hub routing inequality. -/
theorem metric_steiner_half_perimeter_wire_bound
    {X : Type*} [PseudoMetricSpace X] {m : ℕ} (h : 0 < m)
    (p : Fin m → X) (s : X) :
    (1 / 2 : ℝ) * ∑ i : Fin m, dist (p i) (p ⟨(i.val + 1) % m, Nat.mod_lt _ h⟩) ≤
      ∑ i : Fin m, dist (p i) s := by
  have hTri : ∀ i : Fin m,
      dist (p i) (p (cycNextEquiv53 m h i)) ≤
        dist (p i) s + dist (p (cycNextEquiv53 m h i)) s :=
    fun i => dist_triangle_right (p i) (p (cycNextEquiv53 m h i)) s
  have hSumLe :
      ∑ i : Fin m, dist (p i) (p (cycNextEquiv53 m h i)) ≤
        (∑ i : Fin m, dist (p i) s) + ∑ i : Fin m, dist (p (cycNextEquiv53 m h i)) s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => hTri i)
  have hShift :
      ∑ i : Fin m, dist (p (cycNextEquiv53 m h i)) s = ∑ i : Fin m, dist (p i) s :=
    Equiv.sum_comp (cycNextEquiv53 m h) (fun i => dist (p i) s)
  rw [hShift] at hSumLe
  change (1 / 2 : ℝ) * ∑ i : Fin m, dist (p i) (p (cycNextEquiv53 m h i)) ≤
    ∑ i : Fin m, dist (p i) s
  linarith

/-- **Theorem B (Planar Steiner Half-Perimeter Wire-Capacity Bound):**
    For any ordered planar terminal cycle `p : Fin m → ℝ × ℝ` (`m ≥ 2`, `h : 0 < m`) routed via any
    hub `s : ℝ × ℝ`, the total hub wire length is at least half the cycle perimeter. -/
theorem planar_steiner_half_perimeter_wire_bound
    {m : ℕ} (hm2 : 2 ≤ m) (h : 0 < m)
    (p : Fin m → ℝ × ℝ) (s : ℝ × ℝ) :
    (1 / 2 : ℝ) * ∑ i : Fin m, dist (p i) (p ⟨(i.val + 1) % m, Nat.mod_lt _ h⟩) ≤
      ∑ i : Fin m, dist (p i) s := by
  have _ : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm2
  exact metric_steiner_half_perimeter_wire_bound h p s

end PlanarSteinerWireCost53

section SharpnessMutantM73

/-- **Mandatory Sharpness Mutant (`M73`):**
    1. In the non-Abelian group `Equiv.Perm (Fin 3)`, dropping conjugacy disjointness produces an
       explicit 4-cycle `g * b1 = a1 * g ∧ g * b2 = a2 * g` with `a1 ≠ a2`, `b1 ≠ b2`, and even
       disjoint non-identity generators `a2 ≠ b2` (lying in the transposition conjugacy class).
    2. In `ℝ × ℝ`, the half-perimeter wire bound is exact (attained with equality at midpoint hub
       `s = (1, 0)` for terminals `(0, 0)` and `(2, 0)`), and strictly fails if the factor `1 / 2`
       is strengthened to `3 / 4`. -/
theorem mutant_M73_non_disjoint_sym3_four_cycle_and_wire_tightness :
    (∃ a1 a2 b1 b2 g : Equiv.Perm (Fin 3),
        a1 ≠ a2 ∧ b1 ≠ b2 ∧ a2 ≠ b2 ∧ g * b1 = a1 * g ∧ g * b2 = a2 * g) ∧
    (∃ s : ℝ × ℝ,
        (1 / 2 : ℝ) * (dist ((0 : ℝ), (0 : ℝ)) ((2 : ℝ), (0 : ℝ)) +
          dist ((2 : ℝ), (0 : ℝ)) ((0 : ℝ), (0 : ℝ))) =
          dist ((0 : ℝ), (0 : ℝ)) s + dist ((2 : ℝ), (0 : ℝ)) s ∧
        dist ((0 : ℝ), (0 : ℝ)) s + dist ((2 : ℝ), (0 : ℝ)) s <
          (3 / 4 : ℝ) * (dist ((0 : ℝ), (0 : ℝ)) ((2 : ℝ), (0 : ℝ)) +
            dist ((2 : ℝ), (0 : ℝ)) ((0 : ℝ), (0 : ℝ)))) := by
  refine ⟨?_, ?_⟩
  · refine ⟨1, Equiv.swap (2 : Fin 3) 1, 1, Equiv.swap (0 : Fin 3) 1, Equiv.swap (0 : Fin 3) 2,
      by decide, by decide, by decide, by decide, by decide⟩
  · have h02 : dist ((0 : ℝ), (0 : ℝ)) ((2 : ℝ), (0 : ℝ)) = 2 := by
      simp [Prod.dist_eq, Real.dist_eq]
    have h20 : dist ((2 : ℝ), (0 : ℝ)) ((0 : ℝ), (0 : ℝ)) = 2 := by
      simp [Prod.dist_eq]
    have h01 : dist ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) = 1 := by
      simp [Prod.dist_eq]
    have h21 : dist ((2 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) = 1 := by
      simp [Prod.dist_eq, Real.dist_eq]; norm_num
    refine ⟨((1 : ℝ), (0 : ℝ)), ?_, ?_⟩ <;> linarith

end SharpnessMutantM73

#print axioms two_vertex_2bga_four_cycle_implies_isConj
#print axioms shared_vertex_2bga_four_cycle_implies_isConj
#print axioms conjugacy_disjoint_2bga_sidon_girth6
#print axioms metric_steiner_half_perimeter_wire_bound
#print axioms planar_steiner_half_perimeter_wire_bound
#print axioms mutant_M73_non_disjoint_sym3_four_cycle_and_wire_tightness
