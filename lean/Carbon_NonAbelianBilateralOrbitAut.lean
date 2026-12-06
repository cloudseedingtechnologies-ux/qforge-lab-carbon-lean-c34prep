import Mathlib

/-!
# Carbon_NonAbelianBilateralOrbitAut — Tier-1 Dual-Kernel Proof #13 (Lean 4.36.0 + nanoda_bin)
Machine-certifies the Non-Abelian Bilateral Automorphism Equivariance Theorem (`H_aut` Orbit Law):
For ANY group `G`, `SA SB : Finset G`, and any `u v : G` where `u` centralizes `SB`
(`∀ b ∈ SB, u * b = b * u`) and `v` centralizes `SA` (`∀ a ∈ SA, v * a = a * v`),
the bilateral translation `φ(h) = u * h * v` satisfies:
1. `(leftCheckNbr SA g).image (fun h => u * h * v) = leftCheckNbr SA (u * g * v)`,
2. `(rightCheckNbr SB g).image (fun h => u * h * v) = rightCheckNbr SB (u * g * v)`,
3. `Function.Bijective (fun h : G => u * h * v)` (and exact `Finset` weight preservation!).
Includes mandatory in-kernel `mutant_M13` on `Equiv.Perm (Fin 3)` (`S_3`) proving that dropping
the centralizer hypothesis breaks `leftCheckNbr` equivariance.
-/

/-- Left-block check neighborhood `{g * a | a ∈ SA}` in `[L(SA) | R(SB)]`. -/
def leftCheckNbr {G : Type*} [Group G] [DecidableEq G] (SA : Finset G) (g : G) : Finset G :=
  SA.image (fun a => g * a)

/-- Right-block check neighborhood `{b * g | b ∈ SB}` in `[L(SA) | R(SB)]`. -/
def rightCheckNbr {G : Type*} [Group G] [DecidableEq G] (SB : Finset G) (g : G) : Finset G :=
  SB.image (fun b => b * g)

section HelperLemmas

/-- L1: If `v` centralizes `SA`, `h ↦ u * h * v` commutes equivariantly with `leftCheckNbr SA`. -/
lemma L1_bilateral_leftCheckNbr_eq {G : Type*} [Group G] [DecidableEq G]
    (SA : Finset G) (u v g : G) (hCentA : ∀ a ∈ SA, v * a = a * v) :
    (leftCheckNbr SA g).image (fun h => u * h * v) = leftCheckNbr SA (u * g * v) := by
  ext x
  simp only [leftCheckNbr, Finset.mem_image]
  constructor
  · rintro ⟨h, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    calc (u * g * v) * a
        = u * g * (v * a) := by group
      _ = u * g * (a * v) := by rw [hCentA a ha]
      _ = u * (g * a) * v := by group
  · rintro ⟨a, ha, rfl⟩
    refine ⟨g * a, ⟨a, ha, rfl⟩, ?_⟩
    calc u * (g * a) * v
        = u * g * (a * v) := by group
      _ = u * g * (v * a) := by rw [← hCentA a ha]
      _ = (u * g * v) * a := by group

/-- L2: If `u` centralizes `SB`, `h ↦ u * h * v` commutes equivariantly with `rightCheckNbr SB`. -/
lemma L2_bilateral_rightCheckNbr_eq {G : Type*} [Group G] [DecidableEq G]
    (SB : Finset G) (u v g : G) (hCentB : ∀ b ∈ SB, u * b = b * u) :
    (rightCheckNbr SB g).image (fun h => u * h * v) = rightCheckNbr SB (u * g * v) := by
  ext x
  simp only [rightCheckNbr, Finset.mem_image]
  constructor
  · rintro ⟨h, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨b, hb, ?_⟩
    calc b * (u * g * v)
        = (b * u) * g * v := by group
      _ = (u * b) * g * v := by rw [← hCentB b hb]
      _ = u * (b * g) * v := by group
  · rintro ⟨b, hb, rfl⟩
    refine ⟨b * g, ⟨b, hb, rfl⟩, ?_⟩
    calc u * (b * g) * v
        = (u * b) * g * v := by group
      _ = (b * u) * g * v := by rw [hCentB b hb]
      _ = b * (u * g * v) := by group

/-- L3: Bilateral group translation `h ↦ u * h * v` is unconditionally bijective on `G`. -/
lemma L3_bilateral_bijective {G : Type*} [Group G] (u v : G) :
    Function.Bijective (fun h : G => u * h * v) := by
  refine ⟨fun h1 h2 hEq => ?_, fun y => ⟨u⁻¹ * y * v⁻¹, by group⟩⟩
  dsimp only at hEq
  calc h1 = u⁻¹ * (u * h1 * v) * v⁻¹ := by group
    _ = u⁻¹ * (u * h2 * v) * v⁻¹ := by rw [hEq]
    _ = h2 := by group

end HelperLemmas

/-- NOTE FOR `Challenge.lean`: Copy `leftCheckNbr`, `rightCheckNbr`, and this exact signature! -/
theorem nonabelian_bilateral_orbit_automorphism
    {G : Type*} [Group G] [DecidableEq G]
    (SA SB : Finset G) (u v : G)
    (hCentB : ∀ b ∈ SB, u * b = b * u)
    (hCentA : ∀ a ∈ SA, v * a = a * v) :
    (∀ g : G, (leftCheckNbr SA g).image (fun h => u * h * v) = leftCheckNbr SA (u * g * v)) ∧
    (∀ g : G, (rightCheckNbr SB g).image (fun h => u * h * v) = rightCheckNbr SB (u * g * v)) ∧
    Function.Bijective (fun h : G => u * h * v) ∧
    (∀ E : Finset G, (E.image (fun h => u * h * v)).card = E.card) := by
  have hBij : Function.Bijective (fun h : G => u * h * v) := L3_bilateral_bijective u v
  refine ⟨fun g => L1_bilateral_leftCheckNbr_eq SA u v g hCentA,
          fun g => L2_bilateral_rightCheckNbr_eq SB u v g hCentB,
          hBij,
          fun E => Finset.card_image_of_injective E hBij.1⟩

/-- Mandatory In-Kernel Non-Vacuity Mutant (`M13`):
    On `Equiv.Perm (Fin 3)` (`S_3`), dropping `v ∈ C_G(SA)` FAILS: for `SA = {swap 0 1}`,
    `u = 1`, `v = swap 1 2`, `g = 1`, `{swap 0 1 * swap 1 2} ≠ {swap 1 2 * swap 0 1}`! -/
theorem mutant_M13_drop_centralizer_breaks_left_equivariance_on_S3 :
    ¬ (∀ (SA : Finset (Equiv.Perm (Fin 3))) (u v g : Equiv.Perm (Fin 3)),
        (leftCheckNbr SA g).image (fun h => u * h * v) =
          leftCheckNbr SA (u * g * v)) := by
  intro hMut
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hBad := hMut {s01} 1 s12 1
  revert hBad
  decide

#print axioms nonabelian_bilateral_orbit_automorphism
#print axioms mutant_M13_drop_centralizer_breaks_left_equivariance_on_S3
