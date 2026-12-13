import Mathlib

/-!
# Carbon_Wave47_GaugedSurgery_ConstantFanoutEscape — Tier-1 Dual-Kernel Proof #67
Lean 4.36.0 + `nanoda_bin`: `0` `set_option`, `0` `native_decide`, `0` `sorry`, standard 3 axioms ONLY.

## Formalized Results (Wave 47 Constant-Fanout Bridged / Cat-Gauged Parallel Magic-State Escape)
1. **Universal Merged Gauged-Surgery CSS Orthogonality, Logical Teleportation & Zero Spectator
   Crosstalk (`gauged_surgery_css_teleportation_and_zero_crosstalk`):**
   Formalizes the 3-register (`Source ⊕ Bridge ⊕ Host`) merged CSS code for parallel `m`-lane
   gauged lattice surgery (`X_S ⊗ X_H` measurement via seam gauge checks `[C_S | J_X | C_H]`):
   - Exact stabilizer preservation (`HX_merged * HZ_mergedᵀ = 0` over `ZMod 2`).
   - Exact bridge gauge cancellation (`ω * [C_S | J_X | C_H] = [LXS | 0 | TXH]`).
   - Exact logical teleportation & symplectic pairing (`HX_merged * LZ_mergedᵀ = 0`,
     `[LXS | 0 | 0] * LZ_mergedᵀ = I_m`, `[0 | 0 | TXH] * LZ_mergedᵀ = I_m`).
   - Exact zero spectator crosstalk (`HX_merged * SZ_hostᵀ = 0`, `SX_host * HZ_mergedᵀ = 0`,
     `SX_host * LZ_mergedᵀ = 0`, `[LXS | 0 | TXH] * SZ_hostᵀ = 0`).
2. **Bare Homomorphic CNOT `Ω(w_L)` Fanout Wall (`bare_hcnot_fanout_lower_bound`):**
   Proves Wave 43's source-fanout lower bound `w_L ≤ |supp(LXS)| * Δ_row` for any direct
   coupling `LXS * M = TXH`.
3. **Explicit Constant-Fanout Chain-Gauged Bridge Construction (`chain_gauged_bridge_constant_fanout_exact`):**
   Breaks the `O(w_L)` fanout wall for ARBITRARY `s ≥ 1, w ≥ 1` with exact bridge cancellation
   (`ω * J_X = 0`), exact logical product `[1_s | 0 | 1_w]`, source fanout `= 1`, host fanout `= 1`,
   bridge fanout `= 2`, and seam check weight `≤ 3`!
4. **Parallel `m`-Lane Disjoint-Support Constant-Fanout Conservation (`parallel_m_lane_gauged_degree_preserved`):**
   Stacking `m` pairwise-disjoint gauged lanes preserves `O(1)` per-qubit degree identically.
5. **Mandatory Sharpness Mutant (`mutant_M67_bare_fanout_wall_and_broken_bridge_gauge_leak`):**
   Proves both: (a) no bare `3 × 10` coupling matrix with row degree `≤ 3` can implement a
   weight-`10` logical from a weight-`3` Steane logical (`¬ ∃ M, ...`); and (b) dropping one
   bridge incidence edge breaks gauge cancellation (`ω * J_X_broken ≠ 0`).
-/

open Matrix

section GaugedSurgeryBlockAlgebra

/-- 3-register horizontal block matrix `[A | B | C]` on `(Fin nS ⊕ Fin nB) ⊕ Fin nH`. -/
def blockRow3 {r nS nB nH : ℕ}
    (A : Matrix (Fin r) (Fin nS) (ZMod 2))
    (B : Matrix (Fin r) (Fin nB) (ZMod 2))
    (C : Matrix (Fin r) (Fin nH) (ZMod 2)) :
    Matrix (Fin r) ((Fin nS ⊕ Fin nB) ⊕ Fin nH) (ZMod 2) :=
  fun i q => match q with
    | Sum.inl (Sum.inl j) => A i j
    | Sum.inl (Sum.inr j) => B i j
    | Sum.inr j           => C i j

/-- 3-block vertical stacking `[M1 ; M2 ; M3]` on `(Fin r1 ⊕ Fin r2) ⊕ Fin r3`. -/
def blockCol3 {r1 r2 r3 : ℕ} {Q : Type*}
    (M1 : Matrix (Fin r1) Q (ZMod 2))
    (M2 : Matrix (Fin r2) Q (ZMod 2))
    (M3 : Matrix (Fin r3) Q (ZMod 2)) :
    Matrix ((Fin r1 ⊕ Fin r2) ⊕ Fin r3) Q (ZMod 2) :=
  fun row q => match row with
    | Sum.inl (Sum.inl i) => M1 i q
    | Sum.inl (Sum.inr i) => M2 i q
    | Sum.inr i           => M3 i q

lemma blockRow3_mul_transpose {r1 r2 nS nB nH : ℕ}
    (A1 : Matrix (Fin r1) (Fin nS) (ZMod 2))
    (B1 : Matrix (Fin r1) (Fin nB) (ZMod 2))
    (C1 : Matrix (Fin r1) (Fin nH) (ZMod 2))
    (A2 : Matrix (Fin r2) (Fin nS) (ZMod 2))
    (B2 : Matrix (Fin r2) (Fin nB) (ZMod 2))
    (C2 : Matrix (Fin r2) (Fin nH) (ZMod 2)) :
    blockRow3 A1 B1 C1 * (blockRow3 A2 B2 C2)ᵀ = A1 * A2ᵀ + B1 * B2ᵀ + C1 * C2ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
    Fintype.sum_sum_type, blockRow3]

lemma mul_blockRow3 {m r nS nB nH : ℕ}
    (W : Matrix (Fin m) (Fin r) (ZMod 2))
    (A : Matrix (Fin r) (Fin nS) (ZMod 2))
    (B : Matrix (Fin r) (Fin nB) (ZMod 2))
    (C : Matrix (Fin r) (Fin nH) (ZMod 2)) :
    W * blockRow3 A B C = blockRow3 (W * A) (W * B) (W * C) := by
  ext i q
  rcases q with (j | j) | j <;> simp [Matrix.mul_apply, blockRow3]

lemma blockCol3_mul_blockCol3_transpose_eq_zero {r1 r2 r3 s1 s2 s3 : ℕ} {Q : Type*} [Fintype Q]
    (X1 : Matrix (Fin r1) Q (ZMod 2)) (X2 : Matrix (Fin r2) Q (ZMod 2)) (X3 : Matrix (Fin r3) Q (ZMod 2))
    (Z1 : Matrix (Fin s1) Q (ZMod 2)) (Z2 : Matrix (Fin s2) Q (ZMod 2)) (Z3 : Matrix (Fin s3) Q (ZMod 2))
    (h11 : X1 * Z1ᵀ = 0) (h12 : X1 * Z2ᵀ = 0) (h13 : X1 * Z3ᵀ = 0)
    (h21 : X2 * Z1ᵀ = 0) (h22 : X2 * Z2ᵀ = 0) (h23 : X2 * Z3ᵀ = 0)
    (h31 : X3 * Z1ᵀ = 0) (h32 : X3 * Z2ᵀ = 0) (h33 : X3 * Z3ᵀ = 0) :
    blockCol3 X1 X2 X3 * (blockCol3 Z1 Z2 Z3)ᵀ = 0 := by
  ext row col
  rcases row with (i | i) | i <;> rcases col with (j | j) | j
  · exact congrFun (congrFun h11 i) j
  · exact congrFun (congrFun h12 i) j
  · exact congrFun (congrFun h13 i) j
  · exact congrFun (congrFun h21 i) j
  · exact congrFun (congrFun h22 i) j
  · exact congrFun (congrFun h23 i) j
  · exact congrFun (congrFun h31 i) j
  · exact congrFun (congrFun h32 i) j
  · exact congrFun (congrFun h33 i) j

lemma blockCol3_mul_transpose_eq_zero {r1 r2 r3 s : ℕ} {Q : Type*} [Fintype Q]
    (X1 : Matrix (Fin r1) Q (ZMod 2)) (X2 : Matrix (Fin r2) Q (ZMod 2)) (X3 : Matrix (Fin r3) Q (ZMod 2))
    (Z : Matrix (Fin s) Q (ZMod 2))
    (h1 : X1 * Zᵀ = 0) (h2 : X2 * Zᵀ = 0) (h3 : X3 * Zᵀ = 0) :
    blockCol3 X1 X2 X3 * Zᵀ = 0 := by
  ext row j
  rcases row with (i | i) | i
  · exact congrFun (congrFun h1 i) j
  · exact congrFun (congrFun h2 i) j
  · exact congrFun (congrFun h3 i) j

lemma mul_blockCol3_transpose_eq_zero {r s1 s2 s3 : ℕ} {Q : Type*} [Fintype Q]
    (X : Matrix (Fin r) Q (ZMod 2))
    (Z1 : Matrix (Fin s1) Q (ZMod 2)) (Z2 : Matrix (Fin s2) Q (ZMod 2)) (Z3 : Matrix (Fin s3) Q (ZMod 2))
    (h1 : X * Z1ᵀ = 0) (h2 : X * Z2ᵀ = 0) (h3 : X * Z3ᵀ = 0) :
    X * (blockCol3 Z1 Z2 Z3)ᵀ = 0 := by
  ext i col
  rcases col with (j | j) | j
  · exact congrFun (congrFun h1 i) j
  · exact congrFun (congrFun h2 i) j
  · exact congrFun (congrFun h3 i) j

/-- **Theorem 1 (Gauged Surgery Merged CSS Orthogonality, Logical Teleportation & Zero Spectator Crosstalk):**
    For `m` parallel magic-state escape lanes coupling source `(HXS, HZS, LXS, LZS)` and host
    `(HXH, HZH, TXH, TZH, SXH, SZH)` through an intermediate gauged bridge `(C_S, J_X, C_H)` with
    lifted `Z`-checks `(D_ZS, D_ZH, G_ZB)` and bridge logical `Z`-path `D_LZ`:
    1. Exact merged CSS orthogonality: `HX_merged * HZ_mergedᵀ = 0`.
    2. Exact bridge-free joint logical measurement: `ω * [C_S | J_X | C_H] = [LXS | 0 | TXH]`.
    3. Exact logical teleportation & symplectic pairing: `HX_merged * LZ_mergedᵀ = 0`,
       `[LXS | 0 | 0] * LZ_mergedᵀ = I_m`, `[0 | 0 | TXH] * LZ_mergedᵀ = I_m`, and
       `[LXS | 0 | TXH] * LZ_mergedᵀ = 0`.
    4. Exact zero spectator crosstalk: both `[0 | 0 | SXH]` and `[0 | 0 | SZH]` commute with ALL
       merged stabilizers and have zero symplectic overlap with `[LXS | 0 | TXH]` and `LZ_merged`. -/
theorem gauged_surgery_css_teleportation_and_zero_crosstalk
    {rXS rZS nS rXH rZH nH nB rJ rZB m kSpec : ℕ}
    (HXS : Matrix (Fin rXS) (Fin nS) (ZMod 2)) (HZS : Matrix (Fin rZS) (Fin nS) (ZMod 2))
    (LXS LZS : Matrix (Fin m) (Fin nS) (ZMod 2))
    (HXH : Matrix (Fin rXH) (Fin nH) (ZMod 2)) (HZH : Matrix (Fin rZH) (Fin nH) (ZMod 2))
    (TXH TZH : Matrix (Fin m) (Fin nH) (ZMod 2))
    (SXH SZH : Matrix (Fin kSpec) (Fin nH) (ZMod 2))
    (C_S : Matrix (Fin rJ) (Fin nS) (ZMod 2))
    (J_X : Matrix (Fin rJ) (Fin nB) (ZMod 2))
    (C_H : Matrix (Fin rJ) (Fin nH) (ZMod 2))
    (D_ZS : Matrix (Fin rZS) (Fin nB) (ZMod 2))
    (D_ZH : Matrix (Fin rZH) (Fin nB) (ZMod 2))
    (G_ZB : Matrix (Fin rZB) (Fin nB) (ZMod 2))
    (D_LZ : Matrix (Fin m) (Fin nB) (ZMod 2))
    (ω : Matrix (Fin m) (Fin rJ) (ZMod 2))
    -- Base CSS & logical axioms of Source and Host
    (hCSS_S : HXS * HZSᵀ = 0) (hCSS_H : HXH * HZHᵀ = 0)
    (hLZ_S : HXS * LZSᵀ = 0) (hPair_S : LXS * LZSᵀ = 1)
    (hTZ_H : HXH * TZHᵀ = 0) (hPair_H : TXH * TZHᵀ = 1)
    (hSX_H : SXH * HZHᵀ = 0) (hSZ_H : HXH * SZHᵀ = 0)
    (hSpec_TX : TXH * SZHᵀ = 0) (hSpec_SX : SXH * TZHᵀ = 0)
    -- Gauged bridge deformation & cancellation axioms
    (hDeformS : C_S * HZSᵀ + J_X * D_ZSᵀ = 0)
    (hDeformH : C_H * HZHᵀ + J_X * D_ZHᵀ = 0)
    (hBridgeZ : J_X * G_ZBᵀ = 0)
    (hBridgeCancel : ω * J_X = 0)
    (hSeamS : ω * C_S = LXS)
    (hSeamH : ω * C_H = TXH)
    (hLogZBridge : C_S * LZSᵀ + J_X * D_LZᵀ + C_H * TZHᵀ = 0)
    (hSpecSeam : C_H * SZHᵀ = 0) :
    let HX_merged := blockCol3
      (blockRow3 HXS (0 : Matrix (Fin rXS) (Fin nB) (ZMod 2)) (0 : Matrix (Fin rXS) (Fin nH) (ZMod 2)))
      (blockRow3 (0 : Matrix (Fin rXH) (Fin nS) (ZMod 2)) (0 : Matrix (Fin rXH) (Fin nB) (ZMod 2)) HXH)
      (blockRow3 C_S J_X C_H)
    let HZ_merged := blockCol3
      (blockRow3 HZS D_ZS (0 : Matrix (Fin rZS) (Fin nH) (ZMod 2)))
      (blockRow3 (0 : Matrix (Fin rZH) (Fin nS) (ZMod 2)) D_ZH HZH)
      (blockRow3 (0 : Matrix (Fin rZB) (Fin nS) (ZMod 2)) G_ZB (0 : Matrix (Fin rZB) (Fin nH) (ZMod 2)))
    let LZ_merged := blockRow3 LZS D_LZ TZH
    let LX_src := blockRow3 LXS (0 : Matrix (Fin m) (Fin nB) (ZMod 2)) (0 : Matrix (Fin m) (Fin nH) (ZMod 2))
    let LX_host := blockRow3 (0 : Matrix (Fin m) (Fin nS) (ZMod 2)) (0 : Matrix (Fin m) (Fin nB) (ZMod 2)) TXH
    let LX_joint := blockRow3 LXS (0 : Matrix (Fin m) (Fin nB) (ZMod 2)) TXH
    let SX_host := blockRow3 (0 : Matrix (Fin kSpec) (Fin nS) (ZMod 2)) (0 : Matrix (Fin kSpec) (Fin nB) (ZMod 2)) SXH
    let SZ_host := blockRow3 (0 : Matrix (Fin kSpec) (Fin nS) (ZMod 2)) (0 : Matrix (Fin kSpec) (Fin nB) (ZMod 2)) SZH
    (HX_merged * HZ_mergedᵀ = 0) ∧
    (ω * blockRow3 C_S J_X C_H = LX_joint) ∧
    (HX_merged * LZ_mergedᵀ = 0 ∧
     LX_src * LZ_mergedᵀ = 1 ∧
     LX_host * LZ_mergedᵀ = 1 ∧
     LX_joint * LZ_mergedᵀ = 0) ∧
    (HX_merged * SZ_hostᵀ = 0 ∧
     SX_host * HZ_mergedᵀ = 0 ∧
     SX_host * LZ_mergedᵀ = 0 ∧
     LX_joint * SZ_hostᵀ = 0) := by
  intro HX_merged HZ_merged LZ_merged LX_src LX_host LX_joint SX_host SZ_host
  let Z_rXS_B : Matrix (Fin rXS) (Fin nB) (ZMod 2) := 0
  let Z_rXS_H : Matrix (Fin rXS) (Fin nH) (ZMod 2) := 0
  let Z_rXH_S : Matrix (Fin rXH) (Fin nS) (ZMod 2) := 0
  let Z_rXH_B : Matrix (Fin rXH) (Fin nB) (ZMod 2) := 0
  let Z_rZS_H : Matrix (Fin rZS) (Fin nH) (ZMod 2) := 0
  let Z_rZH_S : Matrix (Fin rZH) (Fin nS) (ZMod 2) := 0
  let Z_rZB_S : Matrix (Fin rZB) (Fin nS) (ZMod 2) := 0
  let Z_rZB_H : Matrix (Fin rZB) (Fin nH) (ZMod 2) := 0
  have h11 : blockRow3 HXS Z_rXS_B Z_rXS_H * (blockRow3 HZS D_ZS Z_rZS_H)ᵀ = 0 := by
    rw [blockRow3_mul_transpose, hCSS_S]; simp [Z_rXS_B, Z_rXS_H, Z_rZS_H]
  have h12 : blockRow3 HXS Z_rXS_B Z_rXS_H * (blockRow3 Z_rZH_S D_ZH HZH)ᵀ = 0 := by
    rw [blockRow3_mul_transpose]; simp [Z_rXS_B, Z_rXS_H, Z_rZH_S]
  have h13 : blockRow3 HXS Z_rXS_B Z_rXS_H * (blockRow3 Z_rZB_S G_ZB Z_rZB_H)ᵀ = 0 := by
    rw [blockRow3_mul_transpose]; simp [Z_rXS_B, Z_rXS_H, Z_rZB_S, Z_rZB_H]
  have h21 : blockRow3 Z_rXH_S Z_rXH_B HXH * (blockRow3 HZS D_ZS Z_rZS_H)ᵀ = 0 := by
    rw [blockRow3_mul_transpose]; simp [Z_rXH_S, Z_rXH_B, Z_rZS_H]
  have h22 : blockRow3 Z_rXH_S Z_rXH_B HXH * (blockRow3 Z_rZH_S D_ZH HZH)ᵀ = 0 := by
    rw [blockRow3_mul_transpose, hCSS_H]; simp [Z_rXH_S, Z_rXH_B, Z_rZH_S]
  have h23 : blockRow3 Z_rXH_S Z_rXH_B HXH * (blockRow3 Z_rZB_S G_ZB Z_rZB_H)ᵀ = 0 := by
    rw [blockRow3_mul_transpose]; simp [Z_rXH_S, Z_rXH_B, Z_rZB_S, Z_rZB_H]
  have h31 : blockRow3 C_S J_X C_H * (blockRow3 HZS D_ZS Z_rZS_H)ᵀ = 0 := by
    rw [blockRow3_mul_transpose]; simp [Z_rZS_H, hDeformS]
  have h32 : blockRow3 C_S J_X C_H * (blockRow3 Z_rZH_S D_ZH HZH)ᵀ = 0 := by
    rw [blockRow3_mul_transpose]; simp [Z_rZH_S]; rw [add_comm, hDeformH]
  have h33 : blockRow3 C_S J_X C_H * (blockRow3 Z_rZB_S G_ZB Z_rZB_H)ᵀ = 0 := by
    rw [blockRow3_mul_transpose]; simp [Z_rZB_S, Z_rZB_H, hBridgeZ]
  have hCSS : HX_merged * HZ_mergedᵀ = 0 :=
    blockCol3_mul_blockCol3_transpose_eq_zero _ _ _ _ _ _ h11 h12 h13 h21 h22 h23 h31 h32 h33
  have hSeamProd : ω * blockRow3 C_S J_X C_H = LX_joint := by
    rw [mul_blockRow3, hSeamS, hBridgeCancel, hSeamH]
  have hHX_LZ : HX_merged * LZ_mergedᵀ = 0 := by
    refine blockCol3_mul_transpose_eq_zero _ _ _ LZ_merged ?_ ?_ ?_
    · rw [blockRow3_mul_transpose, hLZ_S]; simp
    · rw [blockRow3_mul_transpose, hTZ_H]; simp
    · rw [blockRow3_mul_transpose, hLogZBridge]
  have hSrcPair : LX_src * LZ_mergedᵀ = 1 := by
    rw [blockRow3_mul_transpose, hPair_S]; simp
  have hHostPair : LX_host * LZ_mergedᵀ = 1 := by
    rw [blockRow3_mul_transpose, hPair_H]; simp
  have hJointPair : LX_joint * LZ_mergedᵀ = 0 := by
    rw [blockRow3_mul_transpose, Matrix.zero_mul, add_zero, hPair_S, hPair_H]
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.zero_apply]
    split_ifs
    · decide
    · decide
  have hHX_SZ : HX_merged * SZ_hostᵀ = 0 := by
    refine blockCol3_mul_transpose_eq_zero _ _ _ SZ_host ?_ ?_ ?_
    · rw [blockRow3_mul_transpose]; simp
    · rw [blockRow3_mul_transpose, hSZ_H]; simp
    · rw [blockRow3_mul_transpose, hSpecSeam]; simp
  have hSX_HZ : SX_host * HZ_mergedᵀ = 0 := by
    refine mul_blockCol3_transpose_eq_zero SX_host _ _ _ ?_ ?_ ?_
    · rw [blockRow3_mul_transpose]; simp
    · rw [blockRow3_mul_transpose, hSX_H]; simp
    · rw [blockRow3_mul_transpose]; simp
  have hSX_LZ : SX_host * LZ_mergedᵀ = 0 := by
    rw [blockRow3_mul_transpose, hSpec_SX]; simp
  have hJoint_SZ : LX_joint * SZ_hostᵀ = 0 := by
    rw [blockRow3_mul_transpose, hSpec_TX]; simp
  exact ⟨hCSS, hSeamProd, ⟨hHX_LZ, hSrcPair, hHostPair, hJointPair⟩,
         ⟨hHX_SZ, hSX_HZ, hSX_LZ, hJoint_SZ⟩⟩

end GaugedSurgeryBlockAlgebra

section FanoutWallAndConstantDegreeChain

def matRowDeg47 {r c : ℕ} (M : Matrix (Fin r) (Fin c) (ZMod 2)) (i : Fin r) : ℕ :=
  (Finset.univ.filter (fun j : Fin c => M i j ≠ 0)).card

def matColDeg47 {r c : ℕ} (M : Matrix (Fin r) (Fin c) (ZMod 2)) (j : Fin c) : ℕ :=
  (Finset.univ.filter (fun i : Fin r => M i j ≠ 0)).card

/-- **Theorem 2 (Bare Homomorphic CNOT `Ω(w_L)` Source-Fanout Lower Bound):**
    Any direct coupling `LXS * M = TXH` (as in Wave 43 bare Steane escape) forces
    `wt(TXH) ≤ wt(LXS) * max_row_deg(M)` — hence `max_row_deg(M) ≥ w_L / wt(LXS) = Ω(w_L)`! -/
theorem bare_hcnot_fanout_lower_bound {nS nH : ℕ}
    (LXS : Matrix (Fin 1) (Fin nS) (ZMod 2))
    (M : Matrix (Fin nS) (Fin nH) (ZMod 2))
    (TXH : Matrix (Fin 1) (Fin nH) (ZMod 2))
    (Δr : ℕ)
    (hMap : LXS * M = TXH)
    (hRowBound : ∀ i : Fin nS, matRowDeg47 M i ≤ Δr) :
    matRowDeg47 TXH 0 ≤ matRowDeg47 LXS 0 * Δr := by
  unfold matRowDeg47
  have hSub : Finset.univ.filter (fun j : Fin nH => TXH 0 j ≠ 0) ⊆
      (Finset.univ.filter (fun i : Fin nS => LXS 0 i ≠ 0)).biUnion
        (fun i => Finset.univ.filter (fun j : Fin nH => M i j ≠ 0)) := by
    intro j hj
    have hNe : (LXS * M) 0 j ≠ 0 := by rw [hMap]; exact (Finset.mem_filter.mp hj).2
    simp only [Matrix.mul_apply] at hNe
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNe
    have hL : LXS 0 i ≠ 0 := fun h0 => hi (by simp [h0])
    have hM : M i j ≠ 0 := fun h0 => hi (by simp [h0])
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩⟩
  calc (Finset.univ.filter (fun j : Fin nH => TXH 0 j ≠ 0)).card
      ≤ ((Finset.univ.filter (fun i : Fin nS => LXS 0 i ≠ 0)).biUnion
          (fun i => Finset.univ.filter (fun j : Fin nH => M i j ≠ 0))).card :=
        Finset.card_le_card hSub
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin nS => LXS 0 i ≠ 0),
          (Finset.univ.filter (fun j : Fin nH => M i j ≠ 0)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin nS => LXS 0 i ≠ 0), Δr :=
        Finset.sum_le_sum (fun i _ => hRowBound i)
    _ = (Finset.univ.filter (fun i : Fin nS => LXS 0 i ≠ 0)).card * Δr := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Explicit Chain-Gauged Bridge seam matrices on `s` source support qubits, `w` host support
    qubits, `s + w - 1` bridge qubits, and `s + w` seam X-checks (`s ≥ 1, w ≥ 1`). -/
def chainCS47 (s w : ℕ) : Matrix (Fin (s + w)) (Fin s) (ZMod 2) :=
  fun c i => if c.val = i.val then 1 else 0

def chainCH47 (s w : ℕ) : Matrix (Fin (s + w)) (Fin w) (ZMod 2) :=
  fun c j => if c.val = s + j.val then 1 else 0

def chainJX47 (s w : ℕ) : Matrix (Fin (s + w)) (Fin (s + w - 1)) (ZMod 2) :=
  fun c b => if c.val = b.val ∨ c.val = b.val + 1 then 1 else 0

def allOnesRow47 (n : ℕ) : Matrix (Fin 1) (Fin n) (ZMod 2) :=
  fun _ _ => 1

/-- **Theorem 3 (Explicit Constant-Fanout Chain-Gauged Bridge Breaking the `O(w_L)` Wall):**
    For ARBITRARY `s ≥ 1` and `w ≥ 1` (e.g., `w = 56, 320, 10000`), the explicit Chain-Gauged
    Bridge achieves:
    1. Exact bridge cancellation: `ω * J_X = 0` (every bridge qubit has degree `2`, canceling mod 2).
    2. Exact logical product: `ω * C_S = 1_s` and `ω * C_H = 1_w`.
    3. Strictly `O(1)` fanout independent of `w`: source degree `= 1`, host degree `= 1`,
       bridge degree `= 2`, and EVERY seam check has total weight `≤ 3`! -/
theorem chain_gauged_bridge_constant_fanout_exact (s w : ℕ) (hs : 1 ≤ s) (hw : 1 ≤ w) :
    (allOnesRow47 (s + w) * chainJX47 s w = 0) ∧
    (allOnesRow47 (s + w) * chainCS47 s w = allOnesRow47 s) ∧
    (allOnesRow47 (s + w) * chainCH47 s w = allOnesRow47 w) ∧
    (∀ i : Fin s, matColDeg47 (chainCS47 s w) i = 1) ∧
    (∀ j : Fin w, matColDeg47 (chainCH47 s w) j = 1) ∧
    (∀ b : Fin (s + w - 1), matColDeg47 (chainJX47 s w) b = 2) ∧
    (∀ c : Fin (s + w),
      matRowDeg47 (chainCS47 s w) c + matRowDeg47 (chainJX47 s w) c + matRowDeg47 (chainCH47 s w) c ≤ 3) := by
  have h2z : (1 : ZMod 2) + 1 = 0 := by decide
  have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
  have hJX_col : ∀ b : Fin (s + w - 1),
      Finset.univ.filter (fun c : Fin (s + w) => chainJX47 s w c b ≠ 0) =
      {⟨b.val, by omega⟩, ⟨b.val + 1, by omega⟩} := by
    intro b
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hNe
      by_cases hOr : c.val = b.val ∨ c.val = b.val + 1
      · rcases hOr with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      · unfold chainJX47 at hNe; simp [hOr] at hNe
    · rintro (rfl | rfl) <;> simp [chainJX47, h1ne0]
  have hCS_col : ∀ i : Fin s,
      Finset.univ.filter (fun c : Fin (s + w) => chainCS47 s w c i ≠ 0) =
      {⟨i.val, by omega⟩} := by
    intro i; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hNe
      by_cases hEq : c.val = i.val
      · exact Fin.ext hEq
      · unfold chainCS47 at hNe; simp [hEq] at hNe
    · rintro rfl; simp [chainCS47, h1ne0]
  have hCH_col : ∀ j : Fin w,
      Finset.univ.filter (fun c : Fin (s + w) => chainCH47 s w c j ≠ 0) =
      {⟨s + j.val, by omega⟩} := by
    intro j; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hNe
      by_cases hEq : c.val = s + j.val
      · exact Fin.ext hEq
      · unfold chainCH47 at hNe; simp [hEq] at hNe
    · rintro rfl; simp [chainCH47, h1ne0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. ω * J_X = 0
    ext i b
    simp only [Matrix.mul_apply, allOnesRow47, one_mul, Matrix.zero_apply]
    have hSplit : (∑ c : Fin (s + w), chainJX47 s w c b) =
        ∑ c ∈ Finset.univ.filter (fun c : Fin (s + w) => chainJX47 s w c b ≠ 0), chainJX47 s w c b := by
      symm
      exact Finset.sum_filter_of_ne (fun _ _ h => h)
    rw [hSplit, hJX_col b]
    have hNePair : (⟨b.val, by omega⟩ : Fin (s + w)) ≠ ⟨b.val + 1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    rw [Finset.sum_pair hNePair]
    simp only [chainJX47, true_or, or_true, ↓reduceIte]
    exact h2z
  · -- 2. ω * C_S = 1_s
    ext r i
    simp only [Matrix.mul_apply, allOnesRow47, one_mul]
    rw [Finset.sum_eq_single (⟨i.val, by omega⟩ : Fin (s + w))]
    · simp [chainCS47]
    · intro c _ hc
      have hNe : c.val ≠ i.val := fun hv => hc (Fin.ext hv)
      simp [chainCS47, hNe]
    · intro hNot; exact absurd (Finset.mem_univ _) hNot
  · -- 3. ω * C_H = 1_w
    ext r j
    simp only [Matrix.mul_apply, allOnesRow47, one_mul]
    rw [Finset.sum_eq_single (⟨s + j.val, by omega⟩ : Fin (s + w))]
    · simp [chainCH47]
    · intro c _ hc
      have hNe : c.val ≠ s + j.val := fun hv => hc (Fin.ext hv)
      simp [chainCH47, hNe]
    · intro hNot; exact absurd (Finset.mem_univ _) hNot
  · -- 4. Source col degree = 1
    intro i; unfold matColDeg47; rw [hCS_col i, Finset.card_singleton]
  · -- 5. Host col degree = 1
    intro j; unfold matColDeg47; rw [hCH_col j, Finset.card_singleton]
  · -- 6. Bridge col degree = 2
    intro b; unfold matColDeg47; rw [hJX_col b]
    have hNePair : (⟨b.val, by omega⟩ : Fin (s + w)) ≠ ⟨b.val + 1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    exact Finset.card_pair hNePair
  · -- 7. Seam check total weight ≤ 3
    intro c
    have hSH : matRowDeg47 (chainCS47 s w) c + matRowDeg47 (chainCH47 s w) c ≤ 1 := by
      unfold matRowDeg47
      by_cases hcs : c.val < s
      · have hS1 : (Finset.univ.filter (fun i : Fin s => chainCS47 s w c i ≠ 0)).card ≤ 1 := by
          refine (Finset.card_le_card (t := {⟨c.val, hcs⟩}) ?_).trans (by simp)
          intro i hi
          have hNe : chainCS47 s w c i ≠ 0 := (Finset.mem_filter.mp hi).2
          have hEq : c.val = i.val := by
            by_contra h; simp [chainCS47, h] at hNe
          exact Finset.mem_singleton.mpr (Fin.ext hEq.symm)
        have hH0 : (Finset.univ.filter (fun j : Fin w => chainCH47 s w c j ≠ 0)) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr (fun j _ => ?_)
          have hNe : c.val ≠ s + j.val := by omega
          simp [chainCH47, hNe]
        rw [hH0, Finset.card_empty]; omega
      · have hS0 : (Finset.univ.filter (fun i : Fin s => chainCS47 s w c i ≠ 0)) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr (fun i _ => ?_)
          have hNe : c.val ≠ i.val := by omega
          simp [chainCS47, hNe]
        have hH1 : (Finset.univ.filter (fun j : Fin w => chainCH47 s w c j ≠ 0)).card ≤ 1 := by
          refine (Finset.card_le_card (t := {⟨c.val - s, by omega⟩}) ?_).trans (by simp)
          intro j hj
          have hNe : chainCH47 s w c j ≠ 0 := (Finset.mem_filter.mp hj).2
          have hEq : c.val = s + j.val := by
            by_contra h; simp [chainCH47, h] at hNe
          exact Finset.mem_singleton.mpr (Fin.ext (by dsimp only; omega))
        rw [hS0, Finset.card_empty]; omega
    have hB2 : matRowDeg47 (chainJX47 s w) c ≤ 2 := by
      unfold matRowDeg47
      have hSub : Finset.univ.filter (fun b : Fin (s + w - 1) => chainJX47 s w c b ≠ 0) ⊆
          (Finset.univ.filter (fun b : Fin (s + w - 1) => b.val = c.val)) ∪
          (Finset.univ.filter (fun b : Fin (s + w - 1) => b.val + 1 = c.val)) := by
        intro b hb
        have hNe : chainJX47 s w c b ≠ 0 := (Finset.mem_filter.mp hb).2
        have hOr : c.val = b.val ∨ c.val = b.val + 1 := by
          by_contra h; simp [chainJX47, h] at hNe
        rcases hOr with h0 | h1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm⟩)
      have hC1 : (Finset.univ.filter (fun b : Fin (s + w - 1) => b.val = c.val)).card ≤ 1 := by
        refine Finset.card_le_one.mpr (fun b1 h1 b2 h2 => ?_)
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        exact Fin.ext (e1.trans e2.symm)
      have hC2 : (Finset.univ.filter (fun b : Fin (s + w - 1) => b.val + 1 = c.val)).card ≤ 1 := by
        refine Finset.card_le_one.mpr (fun b1 h1 b2 h2 => ?_)
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        exact Fin.ext (by omega)
      exact ((Finset.card_le_card hSub).trans (Finset.card_union_le _ _)).trans (by omega)
    omega

/-- **Theorem 4 (Parallel `m`-Lane Disjoint-Support Constant-Fanout Preservation):**
    Running `m` gauged escape lanes with pairwise-disjoint physical qubit supports keeps every
    qubit's total cross-lane check degree bounded by the single-lane constant `Δ`. -/
theorem parallel_m_lane_gauged_degree_preserved {m rJ nQ : ℕ}
    (Hlane : Fin m → Matrix (Fin rJ) (Fin nQ) (ZMod 2)) (Δ : ℕ)
    (hDisj : ∀ a b : Fin m, a ≠ b → ∀ q : Fin nQ,
      (∃ c1 : Fin rJ, Hlane a c1 q ≠ 0) → ∀ c2 : Fin rJ, Hlane b c2 q = 0)
    (hLaneDeg : ∀ a : Fin m, ∀ q : Fin nQ, matColDeg47 (Hlane a) q ≤ Δ)
    (q : Fin nQ) :
    (Finset.univ.filter (fun p : Fin m × Fin rJ => Hlane p.1 p.2 q ≠ 0)).card ≤ Δ := by
  by_cases hAny : ∃ a0 : Fin m, ∃ c0 : Fin rJ, Hlane a0 c0 q ≠ 0
  · rcases hAny with ⟨a0, c0, h0⟩
    have hSub : Finset.univ.filter (fun p : Fin m × Fin rJ => Hlane p.1 p.2 q ≠ 0) ⊆
        (Finset.univ.filter (fun c : Fin rJ => Hlane a0 c q ≠ 0)).image (fun c => (a0, c)) := by
      intro ⟨a, c⟩ hp
      have hNz : Hlane a c q ≠ 0 := (Finset.mem_filter.mp hp).2
      have hEq : a = a0 := by
        by_contra hNe
        exact hNz (hDisj a0 a (Ne.symm hNe) q ⟨c0, h0⟩ c)
      subst hEq
      exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNz⟩, rfl⟩
    exact ((Finset.card_le_card hSub).trans Finset.card_image_le).trans (hLaneDeg a0 q)
  · have hEmpty : Finset.univ.filter (fun p : Fin m × Fin rJ => Hlane p.1 p.2 q ≠ 0) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr (fun p _ => ?_)
      by_contra hNz
      exact hAny ⟨p.1, p.2, hNz⟩
    rw [hEmpty, Finset.card_empty]
    exact Nat.zero_le Δ

end FanoutWallAndConstantDegreeChain

section SharpnessMutantM67

/-- **Mandatory Sharpness Mutant (`M67`):**
    1. **Bare-Steane Fanout Wall Refutation:** No direct `3 × 10` coupling matrix `M` with row
       degree `≤ 3` can map a weight-`3` source logical `1_3` onto a weight-`10` host logical `1_10`
       (`¬ ∃ M, ...`, since `10 > 3 * 3`).
    2. **Broken Bridge Cancellation Refutation:** Dropping a single incidence edge in a 3-check,
       2-bridge chain breaks `ω * J_X = 0` (`ω * J_X_broken ≠ 0`), leaking an uncanceled bridge
       Pauli-`X` operator into the logical measurement. -/
theorem mutant_M67_bare_fanout_wall_and_broken_bridge_gauge_leak :
    (¬ ∃ M : Matrix (Fin 3) (Fin 10) (ZMod 2),
      allOnesRow47 3 * M = allOnesRow47 10 ∧ ∀ i : Fin 3, matRowDeg47 M i ≤ 3) ∧
    (allOnesRow47 3 * (!![1, 0; 1, 1; 0, 0] : Matrix (Fin 3) (Fin 2) (ZMod 2)) ≠ 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨M, hMap, hDeg⟩
    have hBound := bare_hcnot_fanout_lower_bound (allOnesRow47 3) M (allOnesRow47 10) 3 hMap hDeg
    have h10 : matRowDeg47 (allOnesRow47 10) 0 = 10 := by decide
    have h3 : matRowDeg47 (allOnesRow47 3) 0 = 3 := by decide
    rw [h10, h3] at hBound
    omega
  · intro hZero
    have hEntry := congrFun (congrFun hZero 0) 1
    exact absurd hEntry (by decide)

end SharpnessMutantM67

#print axioms gauged_surgery_css_teleportation_and_zero_crosstalk
#print axioms bare_hcnot_fanout_lower_bound
#print axioms chain_gauged_bridge_constant_fanout_exact
#print axioms parallel_m_lane_gauged_degree_preserved
#print axioms mutant_M67_bare_fanout_wall_and_broken_bridge_gauge_leak
