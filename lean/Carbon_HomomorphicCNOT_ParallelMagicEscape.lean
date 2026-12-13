import Mathlib

/-!
# Carbon_HomomorphicCNOT_ParallelMagicEscape — Tier-1 Dual-Kernel Proof #61
Formalizes parallel Homomorphic CNOT (`hCNOT`) magic-state escape from `m` source blocks (e.g. `[[7,1,3]]`
Steane) into multi-logical qLDPC / non-Abelian `2BGA` host codes over `ZMod 2`.
Lean 4.36.0 + `nanoda_bin`: `0` `set_option`, `0` `native_decide`, `0` `sorry`, standard 3 axioms ONLY.
-/

open Matrix

lemma transpose_triple_zmod2 {a b c d : ℕ}
    (P : Matrix (Fin a) (Fin b) (ZMod 2))
    (Q : Matrix (Fin b) (Fin c) (ZMod 2))
    (R : Matrix (Fin d) (Fin c) (ZMod 2)) :
    (R * Qᵀ) * Pᵀ = ((P * Q) * Rᵀ)ᵀ := by
  rw [Matrix.transpose_mul (P * Q) Rᵀ, Matrix.transpose_transpose,
      Matrix.transpose_mul P Q, Matrix.mul_assoc]

/-- Theorem 1 (Forward-to-Backward `hCNOT` Duality & Automatic Zero Spectator Crosstalk):
    Satisfying the two `X`-forward homomorphic chain maps (`HXS * M = AX * HXH` and
    `LXS * M = TXH + BX * HXH`) under canonical symplectic separation (`TXH * SZHᵀ = 0`)
    automatically enforces backward `Z`-stabilizer closure, backward target-`Z` logical CNOT action,
    and 100% zero crosstalk onto all `kSpec` spectator logical qubits! -/
theorem hcnot_x_forward_implies_z_backward_and_zero_spectator_crosstalk
    {rXS nS m rXH rZH nH kSpec : ℕ}
    (HXS : Matrix (Fin rXS) (Fin nS) (ZMod 2))
    (LXS LZS : Matrix (Fin m) (Fin nS) (ZMod 2))
    (HXH : Matrix (Fin rXH) (Fin nH) (ZMod 2))
    (HZH : Matrix (Fin rZH) (Fin nH) (ZMod 2))
    (TXH TZH : Matrix (Fin m) (Fin nH) (ZMod 2))
    (SZH : Matrix (Fin kSpec) (Fin nH) (ZMod 2))
    (M : Matrix (Fin nS) (Fin nH) (ZMod 2))
    (AX : Matrix (Fin rXS) (Fin rXH) (ZMod 2))
    (BX : Matrix (Fin m) (Fin rXH) (ZMod 2))
    (hCSS_H    : HXH * HZHᵀ = 0)
    (hLZ_S     : HXS * LZSᵀ = 0)
    (hPair_S   : LXS * LZSᵀ = 1)
    (hTX_H     : TXH * HZHᵀ = 0)
    (hTZ_H     : HXH * TZHᵀ = 0)
    (hSZ_H     : HXH * SZHᵀ = 0)
    (hPair_H   : TXH * TZHᵀ = 1)
    (hOrtho_TS : TXH * SZHᵀ = 0)
    (hStabX    : HXS * M = AX * HXH)
    (hLogX     : LXS * M = TXH + BX * HXH) :
    ((HZH * Mᵀ) * HXSᵀ = 0 ∧ (HZH * Mᵀ) * LXSᵀ = 0) ∧
    ((TZH * Mᵀ - LZS) * HXSᵀ = 0 ∧ (TZH * Mᵀ - LZS) * LXSᵀ = 0) ∧
    ((SZH * Mᵀ) * HXSᵀ = 0 ∧ (SZH * Mᵀ) * LXSᵀ = 0 ∧ (LXS * M) * SZHᵀ = 0) := by
  have hFwdSpec : (LXS * M) * SZHᵀ = 0 := by
    rw [hLogX, Matrix.add_mul, hOrtho_TS, Matrix.mul_assoc, hSZ_H, Matrix.mul_zero, add_zero]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, hFwdSpec⟩⟩
  · rw [transpose_triple_zmod2 HXS M HZH, hStabX, Matrix.mul_assoc, hCSS_H,
        Matrix.mul_zero, Matrix.transpose_zero]
  · rw [transpose_triple_zmod2 LXS M HZH, hLogX, Matrix.add_mul, hTX_H, Matrix.mul_assoc,
        hCSS_H, Matrix.mul_zero, add_zero, Matrix.transpose_zero]
  · rw [Matrix.sub_mul, transpose_triple_zmod2 HXS M TZH, hStabX, Matrix.mul_assoc, hTZ_H,
        Matrix.mul_zero, Matrix.transpose_zero]
    have hLZS : LZS * HXSᵀ = (HXS * LZSᵀ)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hLZS, hLZ_S, Matrix.transpose_zero, sub_self]
  · rw [Matrix.sub_mul, transpose_triple_zmod2 LXS M TZH, hLogX, Matrix.add_mul, hPair_H,
        Matrix.mul_assoc, hTZ_H, Matrix.mul_zero, add_zero]
    have hP : LZS * LXSᵀ = (LXS * LZSᵀ)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hP, hPair_S, sub_self]
  · rw [transpose_triple_zmod2 HXS M SZH, hStabX, Matrix.mul_assoc, hSZ_H,
        Matrix.mul_zero, Matrix.transpose_zero]
  · rw [transpose_triple_zmod2 LXS M SZH, hFwdSpec, Matrix.transpose_zero]

/-- Theorem 2 (Symplectic Batch-Rank Conservation):
    Any `hCNOT` coupling matrix `M` preserves the exact `m × m` logical symplectic pairing
    `TXH * TZHᵀ = LXS * LZSᵀ`, forbidding rank-collapsed or cross-wired batch magic injection. -/
theorem hcnot_symplectic_rank_conservation {rZS nS m rXH nH : ℕ}
    (HZS : Matrix (Fin rZS) (Fin nS) (ZMod 2))
    (LXS LZS : Matrix (Fin m) (Fin nS) (ZMod 2))
    (HXH : Matrix (Fin rXH) (Fin nH) (ZMod 2))
    (TXH TZH : Matrix (Fin m) (Fin nH) (ZMod 2))
    (M : Matrix (Fin nS) (Fin nH) (ZMod 2))
    (BX : Matrix (Fin m) (Fin rXH) (ZMod 2))
    (BZ : Matrix (Fin m) (Fin rZS) (ZMod 2))
    (hLX_S : LXS * HZSᵀ = 0)
    (hTZ_H : HXH * TZHᵀ = 0)
    (hLogX : LXS * M = TXH + BX * HXH)
    (hLogZ : TZH * Mᵀ = LZS + BZ * HZS) :
    TXH * TZHᵀ = LXS * LZSᵀ := by
  have hLHS : (LXS * M) * TZHᵀ = TXH * TZHᵀ := by
    rw [hLogX, Matrix.add_mul, Matrix.mul_assoc, hTZ_H, Matrix.mul_zero, add_zero]
  have hRHS : (LXS * M) * TZHᵀ = LXS * LZSᵀ := by
    have hT : M * TZHᵀ = (TZH * Mᵀ)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.mul_assoc, hT, hLogZ, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.mul_add, ← Matrix.mul_assoc LXS HZSᵀ BZᵀ, hLX_S, Matrix.zero_mul, add_zero]
  exact hLHS.symm.trans hRHS

/-- Theorem 3 (Orbit-Disjoint Parallel Batch Host Column-Degree Bound):
    Stacking `m` parallel source injectors `M b` with pairwise disjoint host qubit supports
    caps every host physical qubit's total cross-block CNOT degree at single-injector `Δc`. -/
theorem hcnot_disjoint_batch_host_col_degree_le {m nS nH : ℕ}
    (M : Fin m → Matrix (Fin nS) (Fin nH) (ZMod 2)) (Δc : ℕ)
    (hDisj : ∀ b1 b2 : Fin m, b1 ≠ b2 → ∀ j : Fin nH,
      (∃ i1 : Fin nS, M b1 i1 j ≠ 0) → ∀ i2 : Fin nS, M b2 i2 j = 0)
    (hColDeg : ∀ b : Fin m, ∀ j : Fin nH,
      (Finset.univ.filter (fun i : Fin nS => M b i j ≠ 0)).card ≤ Δc)
    (j : Fin nH) :
    (Finset.univ.filter (fun p : Fin m × Fin nS => M p.1 p.2 j ≠ 0)).card ≤ Δc := by
  by_cases hAny : ∃ b0 : Fin m, ∃ i0 : Fin nS, M b0 i0 j ≠ 0
  · rcases hAny with ⟨b0, i0, h0⟩
    have hSub : Finset.univ.filter (fun p : Fin m × Fin nS => M p.1 p.2 j ≠ 0) ⊆
        (Finset.univ.filter (fun i : Fin nS => M b0 i j ≠ 0)).image (fun i => (b0, i)) := by
      intro p hp
      rcases p with ⟨b, i⟩
      have hpNz : M b i j ≠ 0 := (Finset.mem_filter.mp hp).2
      have hEq : b = b0 := by
        by_contra hNe
        exact hpNz (hDisj b0 b (Ne.symm hNe) j ⟨i0, h0⟩ i)
      subst hEq
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpNz⟩, rfl⟩
    calc (Finset.univ.filter (fun p : Fin m × Fin nS => M p.1 p.2 j ≠ 0)).card
        ≤ ((Finset.univ.filter (fun i : Fin nS => M b0 i j ≠ 0)).image (fun i => (b0, i))).card :=
          Finset.card_le_card hSub
      _ ≤ (Finset.univ.filter (fun i : Fin nS => M b0 i j ≠ 0)).card := Finset.card_image_le
      _ ≤ Δc := hColDeg b0 j
  · have hEmpty : Finset.univ.filter (fun p : Fin m × Fin nS => M p.1 p.2 j ≠ 0) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr (fun p _ => ?_)
      by_contra hNz
      exact hAny ⟨p.1, p.2, hNz⟩
    rw [hEmpty, Finset.card_empty]
    exact Nat.zero_le Δc

/-- Mandatory Sharpness Mutant (`M61`):
    On a 3-qubit CSS host (`HXH = [1,1,0]`, valid spectator `SZH = [1,1,1]` with `HXH * SZHᵀ = 0`),
    omitting symplectic spectator separation (`TXH * SZHᵀ ≠ 0`) causes direct backward
    `Z`-crosstalk `(SZH * Mᵀ) * LXSᵀ ≠ 0` onto the injected source qubit! -/
theorem mutant_M61_unisolated_spectator_causes_crosstalk :
    ((!![1, 1, 0] : Matrix (Fin 1) (Fin 3) (ZMod 2)) * (!![1, 1, 1] : Matrix (Fin 1) (Fin 3) (ZMod 2))ᵀ = 0) ∧
    ((!![1, 1, 0] : Matrix (Fin 1) (Fin 3) (ZMod 2)) * (!![0, 0, 1] : Matrix (Fin 1) (Fin 3) (ZMod 2))ᵀ = 0) ∧
    ((!![1] : Matrix (Fin 1) (Fin 1) (ZMod 2)) * (!![0, 0, 1] : Matrix (Fin 1) (Fin 3) (ZMod 2)) =
      (!![0, 0, 1] : Matrix (Fin 1) (Fin 3) (ZMod 2))) ∧
    ((!![0, 0, 1] : Matrix (Fin 1) (Fin 3) (ZMod 2)) * (!![1, 1, 1] : Matrix (Fin 1) (Fin 3) (ZMod 2))ᵀ ≠ 0) ∧
    (((!![1, 1, 1] : Matrix (Fin 1) (Fin 3) (ZMod 2)) * (!![0, 0, 1] : Matrix (Fin 1) (Fin 3) (ZMod 2))ᵀ) *
      (!![1] : Matrix (Fin 1) (Fin 1) (ZMod 2))ᵀ ≠ 0) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

#print axioms hcnot_x_forward_implies_z_backward_and_zero_spectator_crosstalk
#print axioms hcnot_symplectic_rank_conservation
#print axioms hcnot_disjoint_batch_host_col_degree_le
#print axioms mutant_M61_unisolated_spectator_causes_crosstalk
