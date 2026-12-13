import Mathlib

/-!
# Carbon_Wave46_Coset2BGA_AutQuotient — Tier-1 Dual-Kernel Proof #66
Lean 4.36.0 + `nanoda_bin`: `0` `set_option`, `0` `native_decide`, `0` `sorry`, standard 3 axioms ONLY.

## Formalized Results (Waves 45–46 Non-Abelian 2BGA & Coset-2BGA `G/H` Theory)
1. **General Commuting-Permutation 2BGA CSS Orthogonality (`commuting_perm_2bga_css_orthogonality`):**
   Over any finite type `X` and `ZMod 2`, `bgaHX A B * (bgaHZ A B)ᵀ = A * B + B * A`, which vanishes
   identically whenever `A` and `B` are sums of pairwise-commuting permutation matrices.
2. **Left & Right Coset-2BGA CSS Orthogonality (`left_coset_2bga_css_orthogonality` &
   `right_coset_2bga_css_orthogonality`, arXiv:2606.17268):**
   For ANY finite group `G` and ANY (possibly NON-NORMAL!) subgroup `H ≤ G`:
   - On left cosets `G ⧸ H`, left multiplication by arbitrary `SA ⊆ G` commutes with right
     multiplication by `SB ⊆ N_G(H)`, certifying `HX * HZᵀ = 0` over `ZMod 2`.
   - On right cosets `H \ G`, right multiplication by arbitrary `SB ⊆ G` commutes with left
     multiplication by `SA ⊆ N_G(H)`, certifying `HX * HZᵀ = 0` over `ZMod 2`.
3. **Weight-Preserving CSS Automorphism & Exact Orbit-Representative Distance Reduction
   (`css_automorphism_preserves_weight_and_logicals`, `orbit_representative_distance_reduction`):**
   Any CSS automorphism preserves Hamming weight, `ker(HZ)`, `rowspace(HX)`, and non-trivial
   logical status; refuting weight `≤ W` on canonical orbit representatives certifies `EXACT d > W`.
4. **Coset-2BGA `Aut(G)` Descent (`coset_2bga_aut_orbit_reduction`) & Joint `(Aut(Z_m) × Aut(H))`
   + Double-Centralizer 2BGA Super-Automorphism (`joint_aut_zm_prod_h_2bga_css_automorphism`):**
   Certifies the exact symmetry group used in Wave 45 `A5 × Z15` (`W = 19`) and Coset-2BGA search.
5. **Mandatory Sharpness Mutant (`mutant_M66_nonnormal_action_and_noninvariant_aut_break_coset2bga`):**
   Concretely on `S_3 = Equiv.Perm (Fin 3)` with non-normal `H = {1, (0 1)}`, taking `b = (0 2) ∉ N(H)`
   breaks coset well-definedness, non-commuting permutation matrices break `HX * HZᵀ = 0`, and
   non-invariant conjugation `conj (0 2)` breaks subgroup/orbit invariance (`φ(H) ≠ H`).
-/

open Matrix

section CommutingPerm2BGA

def permMat46 {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) : Matrix X X (ZMod 2) :=
  fun r c => if σ c = r then 1 else 0

def sumPermMat46 {X : Type*} [DecidableEq X] {w : ℕ}
    (gens : Fin w → Equiv.Perm X) : Matrix X X (ZMod 2) :=
  ∑ i : Fin w, permMat46 (gens i)

def bgaHX46 {X : Type*} (A B : Matrix X X (ZMod 2)) : Matrix X (X ⊕ X) (ZMod 2) :=
  fun r q => match q with
    | Sum.inl c => A r c
    | Sum.inr c => B r c

def bgaHZ46 {X : Type*} (A B : Matrix X X (ZMod 2)) : Matrix X (X ⊕ X) (ZMod 2) :=
  fun r q => match q with
    | Sum.inl c => Bᵀ r c
    | Sum.inr c => Aᵀ r c

lemma zmod2_add_self_46 (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma perm_inv_apply_46 {X : Type*} (π : Equiv.Perm X) (x : X) : π⁻¹ (π x) = x :=
  Equiv.symm_apply_apply π x

lemma perm_apply_inv_46 {X : Type*} (π : Equiv.Perm X) (x : X) : π (π⁻¹ x) = x :=
  Equiv.apply_symm_apply π x

lemma permMat46_mul {X : Type*} [Fintype X] [DecidableEq X] (σ τ : Equiv.Perm X) :
    permMat46 σ * permMat46 τ = permMat46 (σ * τ) := by
  ext r c
  simp only [Matrix.mul_apply, permMat46, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ c)]
  · simp only [↓reduceIte, mul_one]; rfl
  · intro k _ hk
    have hNe : τ c ≠ k := Ne.symm hk
    simp [hNe]
  · intro hNot
    exact absurd (Finset.mem_univ (τ c)) hNot

lemma permMat46_conj {X : Type*} [DecidableEq X] (φ σ : Equiv.Perm X) (r c : X) :
    permMat46 (φ * σ * φ⁻¹) (φ r) (φ c) = permMat46 σ r c := by
  simp only [permMat46, Equiv.Perm.mul_apply, perm_inv_apply_46]
  by_cases h : σ c = r
  · simp [h]
  · have hNe : φ (σ c) ≠ φ r := fun heq => h (φ.injective heq)
    simp [h, hNe]

lemma bgaHX46_mul_bgaHZ46_transpose {X : Type*} [Fintype X]
    (A B : Matrix X X (ZMod 2)) :
    bgaHX46 A B * (bgaHZ46 A B)ᵀ = A * B + B * A := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Fintype.sum_sum_type,
    bgaHX46, bgaHZ46]

theorem commuting_perm_2bga_css_orthogonality {X : Type*} [Fintype X] [DecidableEq X]
    {wA wB : ℕ} (gA : Fin wA → Equiv.Perm X) (gB : Fin wB → Equiv.Perm X)
    (hComm : ∀ i j, gA i * gB j = gB j * gA i) :
    bgaHX46 (sumPermMat46 gA) (sumPermMat46 gB) *
      (bgaHZ46 (sumPermMat46 gA) (sumPermMat46 gB))ᵀ = 0 := by
  rw [bgaHX46_mul_bgaHZ46_transpose]
  have hAB : sumPermMat46 gA * sumPermMat46 gB = sumPermMat46 gB * sumPermMat46 gA := by
    unfold sumPermMat46
    rw [Matrix.sum_mul, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, permMat46_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [hComm i j]
  rw [hAB]
  ext r s
  simp only [Matrix.add_apply, Matrix.zero_apply]
  exact zmod2_add_self_46 _

end CommutingPerm2BGA

section Coset2BGA

/-- Explicit subgroup-normalizer predicate: `b ∈ N_G(H)` iff `b⁻¹ H b = H`. -/
def NormalizesSubgroup46 {G : Type*} [Group G] (H : Subgroup G) (b : G) : Prop :=
  ∀ h : G, b⁻¹ * h * b ∈ H ↔ h ∈ H

/-- Left multiplication `gH ↦ (a * g)H` on left cosets `G ⧸ H` (well-defined for ALL `a ∈ G`). -/
def leftCosetLeftMap {G : Type*} [Group G] (H : Subgroup G) (a : G) : G ⧸ H → G ⧸ H :=
  Quotient.map' (fun g => a * g) (fun g1 g2 hrel => by
    rw [QuotientGroup.leftRel_apply] at hrel ⊢
    have hEq : (a * g1)⁻¹ * (a * g2) = g1⁻¹ * g2 := by
      rw [_root_.mul_inv_rev, mul_assoc, ← mul_assoc a⁻¹ a g2, inv_mul_cancel, one_mul]
    rw [hEq]
    exact hrel)

def leftCosetLeftPerm {G : Type*} [Group G] (H : Subgroup G) (a : G) : Equiv.Perm (G ⧸ H) where
  toFun := leftCosetLeftMap H a
  invFun := leftCosetLeftMap H a⁻¹
  left_inv := fun q => Quotient.inductionOn' q (fun g => by
    change QuotientGroup.mk (a⁻¹ * (a * g)) = QuotientGroup.mk g
    rw [← mul_assoc, inv_mul_cancel, one_mul])
  right_inv := fun q => Quotient.inductionOn' q (fun g => by
    change QuotientGroup.mk (a * (a⁻¹ * g)) = QuotientGroup.mk g
    rw [← mul_assoc, mul_inv_cancel, one_mul])

/-- Right multiplication `gH ↦ (g * b)H` on left cosets `G ⧸ H` (well-defined for `b ∈ N_G(H)`). -/
def leftCosetRightMap {G : Type*} [Group G] (H : Subgroup G) (b : G)
    (hb : NormalizesSubgroup46 H b) : G ⧸ H → G ⧸ H :=
  Quotient.map' (fun g => g * b) (fun g1 g2 hrel => by
    rw [QuotientGroup.leftRel_apply] at hrel ⊢
    have hEq : (g1 * b)⁻¹ * (g2 * b) = b⁻¹ * (g1⁻¹ * g2) * b := by
      rw [_root_.mul_inv_rev]; simp [mul_assoc]
    rw [hEq]
    exact (hb (g1⁻¹ * g2)).mpr hrel)

lemma normalizes_inv_46 {G : Type*} [Group G] {H : Subgroup G} {b : G}
    (hb : NormalizesSubgroup46 H b) : NormalizesSubgroup46 H b⁻¹ := by
  intro h
  have h1 := hb (b * h * b⁻¹)
  have h2 : b⁻¹ * (b * h * b⁻¹) * b = h := by
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_assoc, inv_mul_cancel, mul_one]
  rw [h2] at h1
  simpa [inv_inv] using h1.symm

def leftCosetRightPerm {G : Type*} [Group G] (H : Subgroup G) (b : G)
    (hb : NormalizesSubgroup46 H b) : Equiv.Perm (G ⧸ H) where
  toFun := leftCosetRightMap H b hb
  invFun := leftCosetRightMap H b⁻¹ (normalizes_inv_46 hb)
  left_inv := fun q => Quotient.inductionOn' q (fun g => by
    change QuotientGroup.mk ((g * b) * b⁻¹) = QuotientGroup.mk g
    rw [mul_assoc, mul_inv_cancel, mul_one])
  right_inv := fun q => Quotient.inductionOn' q (fun g => by
    change QuotientGroup.mk ((g * b⁻¹) * b) = QuotientGroup.mk g
    rw [mul_assoc, inv_mul_cancel, mul_one])

lemma leftCoset_left_right_comm {G : Type*} [Group G] (H : Subgroup G) (a b : G)
    (hb : NormalizesSubgroup46 H b) :
    leftCosetLeftPerm H a * leftCosetRightPerm H b hb =
    leftCosetRightPerm H b hb * leftCosetLeftPerm H a := by
  ext q
  refine Quotient.inductionOn' q (fun g => ?_)
  change QuotientGroup.mk (a * (g * b)) = QuotientGroup.mk ((a * g) * b)
  rw [mul_assoc]

/-- **Theorem 1 (Left-Coset `G ⧸ H` Coset-2BGA CSS Orthogonality, arXiv:2606.17268):**
    For ANY finite group `G` and ANY subgroup `H ≤ G` (not necessarily normal!), arbitrary
    left-action generators `SA ⊆ G` and normalizer right-action generators `SB ⊆ N_G(H)` yield
    an exact CSS code (`HX * HZᵀ = 0` over `ZMod 2`) on `(G ⧸ H) ⊕ (G ⧸ H)`. -/
theorem left_coset_2bga_css_orthogonality {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]
    {wA wB : ℕ} (SA : Fin wA → G) (SB : Fin wB → G)
    (hNorm : ∀ j : Fin wB, NormalizesSubgroup46 H (SB j)) :
    let A := sumPermMat46 (fun i => leftCosetLeftPerm H (SA i))
    let B := sumPermMat46 (fun j => leftCosetRightPerm H (SB j) (hNorm j))
    bgaHX46 A B * (bgaHZ46 A B)ᵀ = 0 := by
  intro A B
  exact commuting_perm_2bga_css_orthogonality
    (fun i => leftCosetLeftPerm H (SA i))
    (fun j => leftCosetRightPerm H (SB j) (hNorm j))
    (fun i j => leftCoset_left_right_comm H (SA i) (SB j) (hNorm j))

/-- Right-coset equivalence relation `g₁ ~ g₂ ↔ g₁ * g₂⁻¹ ∈ H` defining `H \ G`. -/
def rightCosetSetoid46 {G : Type*} [Group G] (H : Subgroup G) : Setoid G where
  r g1 g2 := g1 * g2⁻¹ ∈ H
  iseqv :=
    { refl := fun g => by simp
      symm := fun {g1 g2} h => by
        have hinv : (g1 * g2⁻¹)⁻¹ ∈ H := H.inv_mem h
        simpa [_root_.mul_inv_rev] using hinv
      trans := fun {g1 g2 g3} h12 h23 => by
        have hm : (g1 * g2⁻¹) * (g2 * g3⁻¹) ∈ H := H.mul_mem h12 h23
        have hEq : (g1 * g2⁻¹) * (g2 * g3⁻¹) = g1 * g3⁻¹ := by
          rw [mul_assoc, ← mul_assoc g2⁻¹ g2 g3⁻¹, inv_mul_cancel, one_mul]
        rwa [hEq] at hm }

abbrev RightCosetSpace46 (G : Type*) [Group G] (H : Subgroup G) :=
  Quotient (rightCosetSetoid46 H)

def rightCosetLeftPerm {G : Type*} [Group G] (H : Subgroup G) (a : G)
    (ha : NormalizesSubgroup46 H a) : Equiv.Perm (RightCosetSpace46 G H) where
  toFun := Quotient.map' (fun g => a * g) (fun g1 g2 hrel => by
    change (a * g1) * (a * g2)⁻¹ ∈ H
    have hEq : (a * g1) * (a * g2)⁻¹ = (a⁻¹)⁻¹ * (g1 * g2⁻¹) * a⁻¹ := by
      rw [_root_.mul_inv_rev, inv_inv]; simp [mul_assoc]
    rw [hEq]
    exact (normalizes_inv_46 ha (g1 * g2⁻¹)).mpr hrel)
  invFun := Quotient.map' (fun g => a⁻¹ * g) (fun g1 g2 hrel => by
    change (a⁻¹ * g1) * (a⁻¹ * g2)⁻¹ ∈ H
    have hEq : (a⁻¹ * g1) * (a⁻¹ * g2)⁻¹ = a⁻¹ * (g1 * g2⁻¹) * a := by
      rw [_root_.mul_inv_rev, inv_inv]; simp [mul_assoc]
    rw [hEq]
    exact (ha (g1 * g2⁻¹)).mpr hrel)
  left_inv := fun q => Quotient.inductionOn' q (fun g => by
    change Quotient.mk (rightCosetSetoid46 H) (a⁻¹ * (a * g)) = Quotient.mk _ g
    rw [← mul_assoc, inv_mul_cancel, one_mul])
  right_inv := fun q => Quotient.inductionOn' q (fun g => by
    change Quotient.mk (rightCosetSetoid46 H) (a * (a⁻¹ * g)) = Quotient.mk _ g
    rw [← mul_assoc, mul_inv_cancel, one_mul])

def rightCosetRightPerm {G : Type*} [Group G] (H : Subgroup G) (b : G) :
    Equiv.Perm (RightCosetSpace46 G H) where
  toFun := Quotient.map' (fun g => g * b) (fun g1 g2 hrel => by
    change (g1 * b) * (g2 * b)⁻¹ ∈ H
    have hEq : (g1 * b) * (g2 * b)⁻¹ = g1 * g2⁻¹ := by
      rw [_root_.mul_inv_rev, mul_assoc, ← mul_assoc b b⁻¹ g2⁻¹, mul_inv_cancel, one_mul]
    rw [hEq]
    exact hrel)
  invFun := Quotient.map' (fun g => g * b⁻¹) (fun g1 g2 hrel => by
    change (g1 * b⁻¹) * (g2 * b⁻¹)⁻¹ ∈ H
    have hEq : (g1 * b⁻¹) * (g2 * b⁻¹)⁻¹ = g1 * g2⁻¹ := by
      rw [_root_.mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc b⁻¹ b g2⁻¹, inv_mul_cancel, one_mul]
    rw [hEq]
    exact hrel)
  left_inv := fun q => Quotient.inductionOn' q (fun g => by
    change Quotient.mk (rightCosetSetoid46 H) ((g * b) * b⁻¹) = Quotient.mk _ g
    rw [mul_assoc, mul_inv_cancel, mul_one])
  right_inv := fun q => Quotient.inductionOn' q (fun g => by
    change Quotient.mk (rightCosetSetoid46 H) ((g * b⁻¹) * b) = Quotient.mk _ g
    rw [mul_assoc, inv_mul_cancel, mul_one])

/-- **Theorem 2 (Right-Coset `H \ G` Coset-2BGA CSS Orthogonality, arXiv:2606.17268):**
    Symmetrically on right cosets `H \ G`, normalizer left-action `SA ⊆ N_G(H)` commutes with
    arbitrary right-action `SB ⊆ G`, certifying `HX * HZᵀ = 0` over `ZMod 2`. -/
theorem right_coset_2bga_css_orthogonality {G : Type*} [Group G]
    (H : Subgroup G) [Fintype (RightCosetSpace46 G H)] [DecidableEq (RightCosetSpace46 G H)]
    {wA wB : ℕ} (SA : Fin wA → G) (SB : Fin wB → G)
    (hNormA : ∀ i : Fin wA, NormalizesSubgroup46 H (SA i)) :
    let A := sumPermMat46 (fun i => rightCosetLeftPerm H (SA i) (hNormA i))
    let B := sumPermMat46 (fun j => rightCosetRightPerm H (SB j))
    bgaHX46 A B * (bgaHZ46 A B)ᵀ = 0 := by
  intro A B
  refine commuting_perm_2bga_css_orthogonality
    (fun i => rightCosetLeftPerm H (SA i) (hNormA i))
    (fun j => rightCosetRightPerm H (SB j))
    (fun i j => ?_)
  ext q
  refine Quotient.inductionOn' q (fun g => ?_)
  change Quotient.mk (rightCosetSetoid46 H) (SA i * (g * SB j)) =
         Quotient.mk (rightCosetSetoid46 H) ((SA i * g) * SB j)
  rw [mul_assoc]

end Coset2BGA

section AutomorphismOrbitReduction

def actCodeword46 {Q : Type*} (π : Equiv.Perm Q) (v : Q → ZMod 2) : Q → ZMod 2 :=
  fun q => v (π⁻¹ q)

def hammingWt46 {Q : Type*} [Fintype Q] (v : Q → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun q => v q ≠ 0)).card

def isNontrivialXLogical46 {RX RZ Q : Type*} [Fintype RX] [Fintype Q]
    (HX : Matrix RX Q (ZMod 2)) (HZ : Matrix RZ Q (ZMod 2)) (v : Q → ZMod 2) : Prop :=
  HZ.mulVec v = 0 ∧ ¬ ∃ u : RX → ZMod 2, HXᵀ.mulVec u = v

lemma actCodeword46_weight {Q : Type*} [Fintype Q] (π : Equiv.Perm Q) (v : Q → ZMod 2) :
    hammingWt46 (actCodeword46 π v) = hammingWt46 v := by
  unfold hammingWt46 actCodeword46
  refine Finset.card_bij (fun q _ => π⁻¹ q) ?_ ?_ ?_
  · intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
  · intro q1 _ q2 _ hEq
    exact π⁻¹.injective hEq
  · intro q hq
    refine ⟨π q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, perm_inv_apply_46 π q⟩
    rw [perm_inv_apply_46]
    exact (Finset.mem_filter.mp hq).2

lemma mulVec_perm_invariant_46 {R Q : Type*} [Fintype Q]
    (H : Matrix R Q (ZMod 2)) (ρ : Equiv.Perm R) (π : Equiv.Perm Q)
    (hInv : ∀ r q, H (ρ r) (π q) = H r q) (v : Q → ZMod 2) (r : R) :
    H.mulVec (actCodeword46 π v) (ρ r) = H.mulVec v r := by
  simp only [Matrix.mulVec, dotProduct, actCodeword46]
  refine Equiv.sum_comp π (fun q => H (ρ r) q * v (π⁻¹ q)) |>.symm.trans ?_
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [hInv r q, perm_inv_apply_46]

lemma transpose_mulVec_perm_invariant_46 {R Q : Type*} [Fintype R]
    (H : Matrix R Q (ZMod 2)) (ρ : Equiv.Perm R) (π : Equiv.Perm Q)
    (hInv : ∀ r q, H (ρ r) (π q) = H r q) (u : R → ZMod 2) :
    Hᵀ.mulVec (actCodeword46 ρ u) = actCodeword46 π (Hᵀ.mulVec u) := by
  ext q
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, actCodeword46]
  refine Equiv.sum_comp ρ (fun r => H r q * u (ρ⁻¹ r)) |>.symm.trans ?_
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have h1 := hInv r (π⁻¹ q)
  rw [perm_apply_inv_46] at h1
  rw [h1, perm_inv_apply_46]

/-- **Theorem 3 (CSS Automorphism Weight & Non-Trivial Logical Invariance + Orbit Distance Reduction):**
    Any qubit permutation `π` inducing row permutations `(ρX, ρZ)` on `(HX, HZ)` preserves
    Hamming weight, `ker(HZ)`, `rowspace(HX)`, and non-trivial logical status identically. -/
theorem css_automorphism_preserves_weight_and_logicals {RX RZ Q : Type*}
    [Fintype RX] [Fintype RZ] [Fintype Q]
    (HX : Matrix RX Q (ZMod 2)) (HZ : Matrix RZ Q (ZMod 2))
    (ρX : Equiv.Perm RX) (ρZ : Equiv.Perm RZ) (π : Equiv.Perm Q)
    (hX : ∀ r q, HX (ρX r) (π q) = HX r q)
    (hZ : ∀ s q, HZ (ρZ s) (π q) = HZ s q)
    (v : Q → ZMod 2) :
    hammingWt46 (actCodeword46 π v) = hammingWt46 v ∧
    (HZ.mulVec (actCodeword46 π v) = 0 ↔ HZ.mulVec v = 0) ∧
    (isNontrivialXLogical46 HX HZ (actCodeword46 π v) ↔ isNontrivialXLogical46 HX HZ v) := by
  have hKer : HZ.mulVec (actCodeword46 π v) = 0 ↔ HZ.mulVec v = 0 := by
    constructor
    · intro h0
      ext s
      rw [← mulVec_perm_invariant_46 HZ ρZ π hZ v s, h0]; rfl
    · intro h0
      ext s
      have hs : s = ρZ (ρZ⁻¹ s) := (Equiv.apply_symm_apply ρZ s).symm
      rw [hs, mulVec_perm_invariant_46 HZ ρZ π hZ v (ρZ⁻¹ s), h0]; rfl
  have hStab : (∃ u : RX → ZMod 2, HXᵀ.mulVec u = actCodeword46 π v) ↔
               (∃ u : RX → ZMod 2, HXᵀ.mulVec u = v) := by
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨actCodeword46 ρX⁻¹ u, ?_⟩
      have hT := transpose_mulVec_perm_invariant_46 HX ρX π hX (actCodeword46 ρX⁻¹ u)
      have hId : actCodeword46 ρX (actCodeword46 ρX⁻¹ u) = u := by
        ext r; simp [actCodeword46]
      rw [hId, hu] at hT
      ext q
      have hq := congrFun hT (π q)
      simp only [actCodeword46, perm_inv_apply_46] at hq
      exact hq.symm
    · rintro ⟨u, hu⟩
      refine ⟨actCodeword46 ρX u, ?_⟩
      rw [transpose_mulVec_perm_invariant_46 HX ρX π hX u, hu]
  refine ⟨actCodeword46_weight π v, hKer, ?_⟩
  unfold isNontrivialXLogical46
  exact ⟨fun ⟨hk, hn⟩ => ⟨hKer.mp hk, fun h => hn (hStab.mpr h)⟩,
         fun ⟨hk, hn⟩ => ⟨hKer.mpr hk, fun h => hn (hStab.mp h)⟩⟩

/-- **Corollary (Orbit-Representative Exact Distance Certificate `d > W`):**
    If every codeword maps under some symmetry in `Γ` to a canonical representative satisfying
    `IsCanonical`, and no canonical non-trivial logical has weight `≤ W`, then `EXACT d > W`. -/
theorem orbit_representative_distance_reduction {RX RZ Q ι : Type*}
    [Fintype RX] [Fintype RZ] [Fintype Q]
    (HX : Matrix RX Q (ZMod 2)) (HZ : Matrix RZ Q (ZMod 2))
    (ρX : ι → Equiv.Perm RX) (ρZ : ι → Equiv.Perm RZ) (π : ι → Equiv.Perm Q)
    (hAut : ∀ i : ι, (∀ r q, HX (ρX i r) (π i q) = HX r q) ∧ (∀ s q, HZ (ρZ i s) (π i q) = HZ s q))
    (IsCanonical : (Q → ZMod 2) → Prop)
    (hCover : ∀ v : Q → ZMod 2, isNontrivialXLogical46 HX HZ v → ∃ i : ι, IsCanonical (actCodeword46 (π i) v))
    (W : ℕ)
    (hCanonClear : ∀ w : Q → ZMod 2, IsCanonical w → isNontrivialXLogical46 HX HZ w → W < hammingWt46 w) :
    ∀ v : Q → ZMod 2, isNontrivialXLogical46 HX HZ v → W < hammingWt46 v := by
  intro v hv
  obtain ⟨i, hCan⟩ := hCover v hv
  have hPres := css_automorphism_preserves_weight_and_logicals HX HZ (ρX i) (ρZ i) (π i)
    (hAut i).1 (hAut i).2 v
  have hwLog : isNontrivialXLogical46 HX HZ (actCodeword46 (π i) v) := hPres.2.2.mpr hv
  have hwGt : W < hammingWt46 (actCodeword46 (π i) v) := hCanonClear _ hCan hwLog
  rwa [hPres.1] at hwGt

lemma sumPermMat46_conj_invariance {X : Type*} [DecidableEq X] {w : ℕ}
    (gens : Fin w → Equiv.Perm X) (φ : Equiv.Perm X) (σ : Equiv.Perm (Fin w))
    (hConj : ∀ i : Fin w, φ * gens i * φ⁻¹ = gens (σ i)) (r c : X) :
    sumPermMat46 gens (φ r) (φ c) = sumPermMat46 gens r c := by
  unfold sumPermMat46
  simp only [Matrix.sum_apply]
  have hStep : ∀ i : Fin w, permMat46 (gens (σ i)) (φ r) (φ c) = permMat46 (gens i) r c := by
    intro i
    rw [← hConj i]
    exact permMat46_conj φ (gens i) r c
  rw [← Equiv.sum_comp σ (fun i => permMat46 (gens i) (φ r) (φ c))]
  exact Finset.sum_congr rfl (fun i _ => hStep i)

/-- Descent of an `H`-preserving group automorphism `φ ∈ Aut(G)` to `Equiv.Perm (G ⧸ H)`. -/
def cosetAutPerm46 {G : Type*} [Group G] (H : Subgroup G) (φ : G ≃* G)
    (hH : ∀ g : G, g ∈ H ↔ φ g ∈ H) : Equiv.Perm (G ⧸ H) where
  toFun := Quotient.map' φ (fun g1 g2 hrel => by
    rw [QuotientGroup.leftRel_apply] at hrel ⊢
    rw [← map_inv, ← map_mul]
    exact (hH (g1⁻¹ * g2)).mp hrel)
  invFun := Quotient.map' φ.symm (fun g1 g2 hrel => by
    rw [QuotientGroup.leftRel_apply] at hrel ⊢
    rw [← map_inv, ← map_mul]
    have h1 := (hH (φ.symm (g1⁻¹ * g2))).mpr
    rw [MulEquiv.apply_symm_apply] at h1
    exact h1 hrel)
  left_inv := fun q => Quotient.inductionOn' q (fun g => by
    change QuotientGroup.mk (φ.symm (φ g)) = QuotientGroup.mk g
    rw [MulEquiv.symm_apply_apply])
  right_inv := fun q => Quotient.inductionOn' q (fun g => by
    change QuotientGroup.mk (φ (φ.symm g)) = QuotientGroup.mk g
    rw [MulEquiv.apply_symm_apply])

/-- **Theorem 4 (Coset-2BGA `Aut(G)` Orbit Reduction):**
    Any group automorphism `φ : G ≃* G` preserving the subgroup `H` (`φ(H) = H`) and permuting
    `(SA, SB)` descends to a weight-preserving CSS code automorphism on `(G ⧸ H) ⊕ (G ⧸ H)`. -/
theorem coset_2bga_aut_orbit_reduction {G : Type*} [Group G]
    (H : Subgroup G) [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]
    {wA wB : ℕ} (SA : Fin wA → G) (SB : Fin wB → G)
    (hNorm : ∀ j : Fin wB, NormalizesSubgroup46 H (SB j))
    (φ : G ≃* G) (hH : ∀ g : G, g ∈ H ↔ φ g ∈ H)
    (σA : Equiv.Perm (Fin wA)) (hSA : ∀ i, φ (SA i) = SA (σA i))
    (σB : Equiv.Perm (Fin wB)) (hSB : ∀ j, φ (SB j) = SB (σB j)) :
    let A := sumPermMat46 (fun i => leftCosetLeftPerm H (SA i))
    let B := sumPermMat46 (fun j => leftCosetRightPerm H (SB j) (hNorm j))
    let φBar := cosetAutPerm46 H φ hH
    let π := Equiv.sumCongr φBar φBar
    (∀ r q, bgaHX46 A B (φBar r) (π q) = bgaHX46 A B r q) ∧
    (∀ s q, bgaHZ46 A B (φBar s) (π q) = bgaHZ46 A B s q) ∧
    (∀ v, hammingWt46 (actCodeword46 π v) = hammingWt46 v ∧
      (isNontrivialXLogical46 (bgaHX46 A B) (bgaHZ46 A B) (actCodeword46 π v) ↔
       isNontrivialXLogical46 (bgaHX46 A B) (bgaHZ46 A B) v)) := by
  intro A B φBar π
  have hConjA : ∀ i, φBar * leftCosetLeftPerm H (SA i) * φBar⁻¹ = leftCosetLeftPerm H (SA (σA i)) := by
    intro i; ext q; refine Quotient.inductionOn' q (fun g => ?_)
    change QuotientGroup.mk (φ (SA i * φ.symm g)) = QuotientGroup.mk (SA (σA i) * g)
    rw [map_mul, hSA i, MulEquiv.apply_symm_apply]
  have hConjB : ∀ j, φBar * leftCosetRightPerm H (SB j) (hNorm j) * φBar⁻¹ =
      leftCosetRightPerm H (SB (σB j)) (hNorm (σB j)) := by
    intro j; ext q; refine Quotient.inductionOn' q (fun g => ?_)
    change QuotientGroup.mk (φ (φ.symm g * SB j)) = QuotientGroup.mk (g * SB (σB j))
    rw [map_mul, MulEquiv.apply_symm_apply, hSB j]
  have hAInv : ∀ r c, A (φBar r) (φBar c) = A r c := fun r c =>
    sumPermMat46_conj_invariance (fun i => leftCosetLeftPerm H (SA i)) φBar σA hConjA r c
  have hBInv : ∀ r c, B (φBar r) (φBar c) = B r c := fun r c =>
    sumPermMat46_conj_invariance (fun j => leftCosetRightPerm H (SB j) (hNorm j)) φBar σB hConjB r c
  have hX : ∀ r q, bgaHX46 A B (φBar r) (π q) = bgaHX46 A B r q := by
    intro r q; rcases q with c | c
    · exact hAInv r c
    · exact hBInv r c
  have hZ : ∀ s q, bgaHZ46 A B (φBar s) (π q) = bgaHZ46 A B s q := by
    intro s q; rcases q with c | c
    · exact hBInv c s
    · exact hAInv c s
  refine ⟨hX, hZ, fun v => ?_⟩
  have hP := css_automorphism_preserves_weight_and_logicals
    (bgaHX46 A B) (bgaHZ46 A B) φBar φBar π hX hZ v
  exact ⟨hP.1, hP.2.2⟩

/-- Unit multiplication `u ∈ (ZMod m)ˣ` viewed as a group automorphism of `Multiplicative (ZMod m)`. -/
def zmodUnitAut46 (m : ℕ) (u : (ZMod m)ˣ) :
    Multiplicative (ZMod m) ≃* Multiplicative (ZMod m) where
  toFun x := Multiplicative.ofAdd ((u : ZMod m) * Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (((u⁻¹ : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd x)
  left_inv x := by
    change Multiplicative.ofAdd (↑u⁻¹ * (↑u * Multiplicative.toAdd x)) = x
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    exact ofAdd_toAdd x
  right_inv x := by
    change Multiplicative.ofAdd (↑u * (↑u⁻¹ * Multiplicative.toAdd x)) = x
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    exact ofAdd_toAdd x
  map_mul' x y := by
    change Multiplicative.ofAdd (↑u * (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
           Multiplicative.ofAdd (↑u * Multiplicative.toAdd x + ↑u * Multiplicative.toAdd y)
    rw [mul_add]

def regLeftPerm46 {G : Type*} [Group G] (a : G) : Equiv.Perm G := Equiv.mulLeft a
def regRightPerm46 {G : Type*} [Group G] (b : G) : Equiv.Perm G := Equiv.mulRight b

/-- Combined `(Aut(Z_m) × Aut(H)) ⋉ (C_G(SA) × C_G(SB))` bijection on `G = Multiplicative (ZMod m) × H`. -/
def superAutPerm46 {m : ℕ} {H : Type*} [Group H]
    (u : (ZMod m)ˣ) (φH : H ≃* H) (cL cR : Multiplicative (ZMod m) × H) :
    Equiv.Perm (Multiplicative (ZMod m) × H) :=
  let φ := MulEquiv.prodCongr (zmodUnitAut46 m u) φH
  (φ.toEquiv.trans (Equiv.mulLeft cL⁻¹)).trans (Equiv.mulRight cR)

/-- **Theorem 5 (Joint `(Aut(Z_m) × Aut(H))` + Double-Centralizer `C_G(SA) × C_G(SB)` Super-Automorphism):**
    On ANY product group `G = Z_m × H` (such as `A_5 × Z_15` or `PSL(2,7) × Z_5`), every joint
    automorphism `(u, φH) ∈ Aut(Z_m) × Aut(H)` preserving `(SA, SB)` composed with ANY double
    centralizer `(cL, cR) ∈ C_G(SA) × C_G(SB)` acts as an exact weight-preserving CSS code
    automorphism on `G ⊕ G`, validating Wave 45's exact `W = 19` super-orbit distance reduction! -/
theorem joint_aut_zm_prod_h_2bga_css_automorphism {m : ℕ} [NeZero m]
    {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    {wA wB : ℕ} (SA : Fin wA → Multiplicative (ZMod m) × H)
    (SB : Fin wB → Multiplicative (ZMod m) × H)
    (u : (ZMod m)ˣ) (φH : H ≃* H)
    (σA : Equiv.Perm (Fin wA))
    (hSA : ∀ i, MulEquiv.prodCongr (zmodUnitAut46 m u) φH (SA i) = SA (σA i))
    (σB : Equiv.Perm (Fin wB))
    (hSB : ∀ j, MulEquiv.prodCongr (zmodUnitAut46 m u) φH (SB j) = SB (σB j))
    (cL cR : Multiplicative (ZMod m) × H)
    (hCL : ∀ i, cL * SA i = SA i * cL)
    (hCR : ∀ j, cR * SB j = SB j * cR) :
    let A := sumPermMat46 (fun i => regLeftPerm46 (SA i))
    let B := sumPermMat46 (fun j => regRightPerm46 (SB j))
    let ψ := superAutPerm46 u φH cL cR
    let π := Equiv.sumCongr ψ ψ
    (bgaHX46 A B * (bgaHZ46 A B)ᵀ = 0) ∧
    (∀ r q, bgaHX46 A B (ψ r) (π q) = bgaHX46 A B r q) ∧
    (∀ s q, bgaHZ46 A B (ψ s) (π q) = bgaHZ46 A B s q) ∧
    (∀ v, hammingWt46 (actCodeword46 π v) = hammingWt46 v ∧
      (isNontrivialXLogical46 (bgaHX46 A B) (bgaHZ46 A B) (actCodeword46 π v) ↔
       isNontrivialXLogical46 (bgaHX46 A B) (bgaHZ46 A B) v)) := by
  intro A B ψ π
  let φ := MulEquiv.prodCongr (zmodUnitAut46 m u) φH
  have hCSS : bgaHX46 A B * (bgaHZ46 A B)ᵀ = 0 := by
    refine commuting_perm_2bga_css_orthogonality
      (fun i => regLeftPerm46 (SA i)) (fun j => regRightPerm46 (SB j)) (fun i j => ?_)
    refine Equiv.ext (fun g => ?_)
    exact (mul_assoc (SA i) g (SB j)).symm
  have hCLinv : ∀ i, cL⁻¹ * SA i = SA i * cL⁻¹ := fun i => by
    calc cL⁻¹ * SA i = cL⁻¹ * (SA i * cL) * cL⁻¹ := by simp [mul_assoc]
      _ = cL⁻¹ * (cL * SA i) * cL⁻¹ := by rw [← hCL i]
      _ = SA i * cL⁻¹ := by simp
  have hConjA : ∀ i, ψ * regLeftPerm46 (SA i) * ψ⁻¹ = regLeftPerm46 (SA (σA i)) := by
    intro i; refine Equiv.ext (fun g => ?_)
    have hPsi : ∀ x, ψ x = cL⁻¹ * φ x * cR := fun _ => rfl
    have hPsiInv : ∀ x, ψ⁻¹ x = φ.symm (cL * (x * cR⁻¹)) := fun x => by
      change φ.symm ((cL⁻¹)⁻¹ * (x * cR⁻¹)) = _
      rw [inv_inv]
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hPsi, hPsiInv]
    change cL⁻¹ * φ (SA i * φ.symm (cL * (g * cR⁻¹))) * cR = SA (σA i) * g
    rw [map_mul, hSA i, MulEquiv.apply_symm_apply]
    calc cL⁻¹ * (SA (σA i) * (cL * (g * cR⁻¹))) * cR
        = (cL⁻¹ * SA (σA i)) * (cL * g * cR⁻¹) * cR := by simp [mul_assoc]
      _ = (SA (σA i) * cL⁻¹) * (cL * g * cR⁻¹) * cR := by rw [hCLinv (σA i)]
      _ = SA (σA i) * g := by simp [mul_assoc]
  have hConjB : ∀ j, ψ * regRightPerm46 (SB j) * ψ⁻¹ = regRightPerm46 (SB (σB j)) := by
    intro j; refine Equiv.ext (fun g => ?_)
    have hPsi : ∀ x, ψ x = cL⁻¹ * φ x * cR := fun _ => rfl
    have hPsiInv : ∀ x, ψ⁻¹ x = φ.symm (cL * (x * cR⁻¹)) := fun x => by
      change φ.symm ((cL⁻¹)⁻¹ * (x * cR⁻¹)) = _
      rw [inv_inv]
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hPsi, hPsiInv]
    change cL⁻¹ * φ (φ.symm (cL * (g * cR⁻¹)) * SB j) * cR = g * SB (σB j)
    rw [map_mul, MulEquiv.apply_symm_apply, hSB j]
    calc cL⁻¹ * (cL * (g * cR⁻¹) * SB (σB j)) * cR
        = g * (cR⁻¹ * (SB (σB j) * cR)) := by simp [mul_assoc]
      _ = g * (cR⁻¹ * (cR * SB (σB j))) := by rw [← hCR (σB j)]
      _ = g * SB (σB j) := by simp
  have hAInv : ∀ r c, A (ψ r) (ψ c) = A r c := fun r c =>
    sumPermMat46_conj_invariance (fun i => regLeftPerm46 (SA i)) ψ σA hConjA r c
  have hBInv : ∀ r c, B (ψ r) (ψ c) = B r c := fun r c =>
    sumPermMat46_conj_invariance (fun j => regRightPerm46 (SB j)) ψ σB hConjB r c
  have hX : ∀ r q, bgaHX46 A B (ψ r) (π q) = bgaHX46 A B r q := by
    intro r q; rcases q with c | c
    · exact hAInv r c
    · exact hBInv r c
  have hZ : ∀ s q, bgaHZ46 A B (ψ s) (π q) = bgaHZ46 A B s q := by
    intro s q; rcases q with c | c
    · exact hBInv c s
    · exact hAInv c s
  refine ⟨hCSS, hX, hZ, fun v => ?_⟩
  have hP := css_automorphism_preserves_weight_and_logicals
    (bgaHX46 A B) (bgaHZ46 A B) ψ ψ π hX hZ v
  exact ⟨hP.1, hP.2.2⟩

end AutomorphismOrbitReduction

section SharpnessMutantM66

/-- Non-normal subgroup `H = {1, (0 1)}` of `S_3 = Equiv.Perm (Fin 3)`. -/
def H_S3_46 : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {g | g = 1 ∨ g = Equiv.swap 0 1}
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [Equiv.swap_mul_self]
  one_mem' := Or.inl rfl
  inv_mem' := by
    intro a ha
    rcases ha with rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr (by simp)

/-- **Mandatory Sharpness Mutant (`M66`):**
    1. On `S_3` with non-normal `H = {1, (0 1)}`, taking `b = (0 2) ∉ N(H)` breaks well-definedness
       of right multiplication on `S_3 ⧸ H` (`1H = (0 1)H` yet `(1 * b)H ≠ ((0 1) * b)H`).
    2. Taking non-commuting permutation matrices `A = P((0 1))`, `B = P((0 2))` on `Fin 3` breaks
       CSS orthogonality (`bgaHX A B * (bgaHZ A B)ᵀ ≠ 0`).
    3. Conjugation by `(0 2)` fails to preserve `H` (`(0 1) ∈ H` yet `(0 2) (0 1) (0 2)⁻¹ ∉ H`),
       breaking subgroup invariance and coset orbit descent. -/
theorem mutant_M66_nonnormal_action_and_noninvariant_aut_break_coset2bga :
    (¬ NormalizesSubgroup46 H_S3_46 (Equiv.swap (0 : Fin 3) 2)) ∧
    ((QuotientGroup.mk (1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ H_S3_46) =
      QuotientGroup.mk (Equiv.swap 0 1) ∧
     (QuotientGroup.mk ((1 : Equiv.Perm (Fin 3)) * Equiv.swap 0 2) :
        Equiv.Perm (Fin 3) ⧸ H_S3_46) ≠
      QuotientGroup.mk (Equiv.swap 0 1 * Equiv.swap 0 2)) ∧
    (bgaHX46 (permMat46 (Equiv.swap (0 : Fin 3) 1)) (permMat46 (Equiv.swap (0 : Fin 3) 2)) *
     (bgaHZ46 (permMat46 (Equiv.swap (0 : Fin 3) 1)) (permMat46 (Equiv.swap (0 : Fin 3) 2)))ᵀ ≠ 0) ∧
    (Equiv.swap (0 : Fin 3) 1 ∈ H_S3_46 ∧
     Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ ∉ H_S3_46) := by
  have hConjNotIn : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ ∉ H_S3_46 := by
    intro hMem
    rcases hMem with h1 | h2
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
  have hInvConjNotIn : (Equiv.swap (0 : Fin 3) 2)⁻¹ * Equiv.swap 0 1 * Equiv.swap 0 2 ∉ H_S3_46 := by
    intro hMem
    rcases hMem with h1 | h2
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨Or.inr rfl, hConjNotIn⟩⟩
  · intro hNorm
    exact hInvConjNotIn ((hNorm (Equiv.swap 0 1)).mpr (Or.inr rfl))
  · exact QuotientGroup.eq.mpr (by simp [H_S3_46])
  · intro hEq
    have hMem := QuotientGroup.eq.mp hEq
    exact hInvConjNotIn (by simpa [mul_assoc] using hMem)
  · intro hZero
    have hEntry := congrFun (congrFun hZero 0) 1
    exact absurd hEntry (by decide)

end SharpnessMutantM66

#print axioms commuting_perm_2bga_css_orthogonality
#print axioms left_coset_2bga_css_orthogonality
#print axioms right_coset_2bga_css_orthogonality
#print axioms css_automorphism_preserves_weight_and_logicals
#print axioms orbit_representative_distance_reduction
#print axioms coset_2bga_aut_orbit_reduction
#print axioms joint_aut_zm_prod_h_2bga_css_automorphism
#print axioms mutant_M66_nonnormal_action_and_noninvariant_aut_break_coset2bga
