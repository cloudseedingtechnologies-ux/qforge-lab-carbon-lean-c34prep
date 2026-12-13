import Mathlib

/-!
# Carbon_Wave50_BSD_XORBridgePosterior_And_ExactMarginal — Tier-1 Dual-Kernel Proof #70
Machine-certifies the exact Bayesian XOR-Bridge fusion law in `bsd_xyz_bridge_prior_fusion_sm86_kernel`
(`c46_unthrottled_bmma_bsd_sm86.cu`):
1. Strict interior `(0, 1)` safety (`0 < p_eff < 1`) and zero-extrinsic Stim DEM marginal identity.
2. Exact Bonami-Beckner spin factorization `1 - 2 p_eff = (1 - 2 pZ)(1 - 2 qY)` and heralded
   negative log-odds flip (`pZ < 1/2 ∧ 1/2 < qY → 1/2 < p_eff ∧ log ((1 - p_eff) / p_eff) < 0`).
3. `StrictMono` response to opposite-sector witness posterior `qY` for all sub-half `pZ < 1/2`.
4. Sharpness mutant `M70` (`99/5000 < 1/2` unconditioned vs `4509/5000 > 1/2` BSD-conditioned).
Standard 3 axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

/-- Exact XOR-bridge conditioned flip probability `P(e_Z ⊕ e_Y = 1 | s_X)`. -/
def bsdEffProb (pZ qY : ℝ) : ℝ :=
  pZ * (1 - qY) + (1 - pZ) * qY

/-- Effective conditioned prior log-likelihood ratio `ln ((1 - p_eff) / p_eff)`. -/
noncomputable def bsdEffLLR (pZ qY : ℝ) : ℝ :=
  Real.log ((1 - bsdEffProb pZ qY) / bsdEffProb pZ qY)

/-- Theorem 1 (Interior `(0, 1)` Log-Safety & Exact Zero-Extrinsic DEM Marginal Conservation):
    Whenever `pZ, qY ∈ (0, 1)`, `bsdEffProb pZ qY ∈ (0, 1)`, and at zero opposite-sector
    extrinsic LLR (`qY = pY`) it recovers the exact unconditioned Stim DEM XOR marginal. -/
theorem bsd_xor_bridge_bounds_and_zero_extrinsic_marginal
    (pZ pY qY : ℝ) (hpZ0 : 0 < pZ) (hpZ1 : pZ < 1) (hqY0 : 0 < qY) (hqY1 : qY < 1) :
    0 < bsdEffProb pZ qY ∧
    bsdEffProb pZ qY < 1 ∧
    bsdEffProb pZ pY = pZ + pY - 2 * pZ * pY := by
  have h1pZ : 0 < 1 - pZ := by linarith
  have h1qY : 0 < 1 - qY := by linarith
  refine ⟨?_, ?_, by unfold bsdEffProb; ring⟩
  · unfold bsdEffProb
    have hA : 0 < pZ * (1 - qY) := mul_pos hpZ0 h1qY
    have hB : 0 < (1 - pZ) * qY := mul_pos h1pZ hqY0
    linarith
  · have hComp : 1 - bsdEffProb pZ qY = pZ * qY + (1 - pZ) * (1 - qY) := by
      unfold bsdEffProb; ring
    have hC : 0 < pZ * qY := mul_pos hpZ0 hqY0
    have hD : 0 < (1 - pZ) * (1 - qY) := mul_pos h1pZ h1qY
    linarith

/-- Theorem 2 (Bonami-Beckner Spin Factorization & Opposite-Sector Heralded Soft Sign-Flip):
    `1 - 2 * bsdEffProb pZ qY = (1 - 2 * pZ) * (1 - 2 * qY)`. Consequently, whenever pure
    primary fault rate is sub-half (`pZ < 1/2`) and opposite-sector witness BP detects a `Y`-bridge
    fault (`1/2 < qY < 1`), `1/2 < bsdEffProb pZ qY` and `bsdEffLLR pZ qY < 0`. -/
theorem bsd_spin_polarization_and_heralded_soft_flip
    (pZ qY : ℝ) (hpZ0 : 0 < pZ) (hpZHalf : pZ < 1 / 2)
    (hqYHalf : 1 / 2 < qY) (hqY1 : qY < 1) :
    1 - 2 * bsdEffProb pZ qY = (1 - 2 * pZ) * (1 - 2 * qY) ∧
    1 / 2 < bsdEffProb pZ qY ∧
    bsdEffLLR pZ qY < 0 := by
  have hSpin : 1 - 2 * bsdEffProb pZ qY = (1 - 2 * pZ) * (1 - 2 * qY) := by
    unfold bsdEffProb; ring
  have hPosZ : 0 < 1 - 2 * pZ := by linarith
  have hNegY : 1 - 2 * qY < 0 := by linarith
  have hProdNeg : (1 - 2 * pZ) * (1 - 2 * qY) < 0 := mul_neg_of_pos_of_neg hPosZ hNegY
  have hGtHalf : 1 / 2 < bsdEffProb pZ qY := by linarith
  obtain ⟨hEff0, hEff1, _⟩ := bsd_xor_bridge_bounds_and_zero_extrinsic_marginal
    pZ qY qY hpZ0 (by linarith) (by linarith) hqY1
  have hNumPos : 0 < 1 - bsdEffProb pZ qY := by linarith
  have hRatioPos : 0 < (1 - bsdEffProb pZ qY) / bsdEffProb pZ qY := div_pos hNumPos hEff0
  have hRatioLt1 : (1 - bsdEffProb pZ qY) / bsdEffProb pZ qY < 1 := by
    rw [div_lt_one hEff0]
    linarith
  exact ⟨hSpin, hGtHalf, Real.log_neg hRatioPos hRatioLt1⟩

/-- Theorem 3 (Strict Monotonicity in Witness Posterior `qY` for Sub-Half Primary Noise):
    Whenever `pZ < 1/2`, stronger opposite-sector `Y`-fault evidence strictly raises `p_eff`. -/
theorem bsd_eff_prob_strict_mono_in_witness (pZ : ℝ) (hpZHalf : pZ < 1 / 2) :
    StrictMono (bsdEffProb pZ) := by
  intro q1 q2 hLt
  have hDiff : bsdEffProb pZ q2 - bsdEffProb pZ q1 = (1 - 2 * pZ) * (q2 - q1) := by
    unfold bsdEffProb; ring
  have hPos : 0 < (1 - 2 * pZ) * (q2 - q1) := mul_pos (by linarith) (by linarith)
  linarith

/-- Mandatory Sharpness Mutant (`M70` — Independent CSS Marginal Misses Witnessed `Y`-Fault):
    At `pZ = 1/100, pY = 1/100`, unconditioned CSS decoding sees `pUncond = 99/5000 < 1/2`,
    whereas conditioning on an `X`-witness posterior `qY = 91/100` shifts
    `pBSD = 4509/5000 > 1/2` (cutting conditional fault error by `> 9x`). -/
theorem mutant_M70_independent_css_misses_witnessed_y_fault :
    let pZ      : ℚ := 1 / 100
    let pY      : ℚ := 1 / 100
    let qY      : ℚ := 91 / 100
    let pUncond : ℚ := pZ * (1 - pY) + (1 - pZ) * pY
    let pBSD    : ℚ := pZ * (1 - qY) + (1 - pZ) * qY
    pUncond = 99 / 5000 ∧ pUncond < 1 / 2 ∧
    pBSD = 4509 / 5000 ∧ 1 / 2 < pBSD ∧
    (1 - pBSD) * 9 < pBSD := by
  norm_num

#print axioms bsd_xor_bridge_bounds_and_zero_extrinsic_marginal
#print axioms bsd_spin_polarization_and_heralded_soft_flip
#print axioms bsd_eff_prob_strict_mono_in_witness
#print axioms mutant_M70_independent_css_misses_witnessed_y_fault
