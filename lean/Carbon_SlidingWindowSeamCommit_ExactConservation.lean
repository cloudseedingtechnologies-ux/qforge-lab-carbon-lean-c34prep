import Mathlib

/-!
# Carbon_SlidingWindowSeamCommit_ExactConservation — Tier-1 Dual-Kernel Proof #62
Machine-certifies dynamic variable-stride (`+2 / +1` Gap-Guarded) Parallel-Window `r_min` fault
partitioning, `K ≤ R` Terhal-backlog horizon termination, and stateful `ZMod 2` (`atomicXor`)
seam-syndrome & logical-observable conservation for `c44_parallel_window_tc_peel_streamer.py`.
Lean 4.36.0 + `nanoda_bin`: `0` `set_option`, `0` `native_decide`, `0` `sorry`, standard 3 axioms ONLY.
-/

open Matrix

lemma exists_interval_of_lt {K : ℕ} (b : Fin (K + 1) → ℕ) (hb0 : b 0 = 0) (x : ℕ) :
    ∀ (n : ℕ) (hn : n ≤ K), x < b ⟨n, Nat.lt_succ_of_le hn⟩ →
      ∃ t : Fin K, b t.castSucc ≤ x ∧ x < b t.succ := by
  intro n
  induction n with
  | zero =>
    intro hn hx
    have h0 : (⟨0, Nat.lt_succ_of_le hn⟩ : Fin (K + 1)) = 0 := Fin.ext (by simp)
    rw [h0, hb0] at hx
    omega
  | succ m ih =>
    intro hm1 hx
    have hm : m ≤ K := Nat.le_of_succ_le hm1
    by_cases hxm : x < b ⟨m, Nat.lt_succ_of_le hm⟩
    · exact ih hm hxm
    · refine ⟨⟨m, hm1⟩, ?_, ?_⟩
      · have hcs : (⟨m, hm1⟩ : Fin K).castSucc = ⟨m, Nat.lt_succ_of_le hm⟩ := Fin.ext (by simp)
        rw [hcs]; omega
      · have hs : (⟨m, hm1⟩ : Fin K).succ = ⟨m + 1, Nat.lt_succ_of_le hm1⟩ := Fin.ext (by simp)
        rw [hs]; exact hx

/-- Theorem 1 (Variable-Stride `r_min` Commit Partition Uniqueness):
    Under any strictly increasing commit boundary schedule `0 = b 0 < ... < b K = R`, every
    spacetime fault `v` belongs to a unique commit window `[b t, b (t + 1))`. -/
theorem variable_stride_rmin_partition_unique {V K R : ℕ}
    (b : Fin (K + 1) → ℕ) (hb0 : b 0 = 0) (hbK : b (Fin.last K) = R) (hMono : StrictMono b)
    (rmin : Fin V → Fin R) (v : Fin V) :
    ∃! t : Fin K, b t.castSucc ≤ (rmin v).val ∧ (rmin v).val < b t.succ := by
  have hLast : (⟨K, Nat.lt_succ_of_le (le_refl K)⟩ : Fin (K + 1)) = Fin.last K := Fin.ext (by simp)
  have hr : (rmin v).val < b ⟨K, Nat.lt_succ_of_le (le_refl K)⟩ := by
    rw [hLast, hbK]; exact (rmin v).isLt
  obtain ⟨t, ht⟩ := exists_interval_of_lt b hb0 (rmin v).val K (le_refl K) hr
  refine ⟨t, ht, fun t' ht' => ?_⟩
  rcases lt_trichotomy t' t with hLt | rfl | hGt
  · have hVal : t'.val < t.val := hLt
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hVal) with hS | hE
    · have hFinLt : t'.succ < t.castSucc := by
        show (t'.succ).val < (t.castSucc).val; simp; exact hS
      have hbLt : b t'.succ < b t.castSucc := hMono hFinLt
      omega
    · have hFinEq : t'.succ = t.castSucc := Fin.ext (by simp; omega)
      have hbEq : b t'.succ = b t.castSucc := congrArg b hFinEq
      omega
  · rfl
  · have hVal : t.val < t'.val := hGt
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hVal) with hS | hE
    · have hFinLt : t.succ < t'.castSucc := by
        show (t.succ).val < (t'.castSucc).val; simp; exact hS
      have hbLt : b t.succ < b t'.castSucc := hMono hFinLt
      omega
    · have hFinEq : t.succ = t'.castSucc := Fin.ext (by simp; omega)
      have hbEq : b t.succ = b t'.castSucc := congrArg b hFinEq
      omega

/-- Theorem 2 (Bounded-Horizon Terhal Backlog Elimination):
    Retiring `≥ 1` round per dynamic Gap-Guarded step (`StrictMono b`) guarantees `K ≤ R`. -/
theorem gap_guarded_positive_stride_no_terhal_backlog {K R : ℕ}
    (b : Fin (K + 1) → ℕ) (hbK : b (Fin.last K) = R) (hMono : StrictMono b) :
    K ≤ R := by
  have hStep : ∀ (n : ℕ) (hn : n ≤ K), n ≤ b ⟨n, Nat.lt_succ_of_le hn⟩ := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm1
      have hm : m ≤ K := Nat.le_of_succ_le hm1
      have huv : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (K + 1)) < ⟨m + 1, Nat.lt_succ_of_le hm1⟩ := by
        show m < m + 1; exact Nat.lt_succ_self m
      have hbuv : b ⟨m, Nat.lt_succ_of_le hm⟩ < b ⟨m + 1, Nat.lt_succ_of_le hm1⟩ := hMono huv
      have hih : m ≤ b ⟨m, Nat.lt_succ_of_le hm⟩ := ih hm
      omega
  have hK := hStep K (le_refl K)
  have hLast : (⟨K, Nat.lt_succ_of_le (le_refl K)⟩ : Fin (K + 1)) = Fin.last K := Fin.ext (by simp)
  rw [hLast, hbK] at hK
  exact hK

/-! ### Part 2: Stateful `ZMod 2` (`atomicXor`) Seam-Syndrome & Observable Conservation -/

def commitSlice {V K R : ℕ} (b : Fin (K + 1) → ℕ) (rmin : Fin V → Fin R)
    (wSol : ℕ → Fin V → ZMod 2) (t : ℕ) (v : Fin V) : ZMod 2 :=
  if h : t < K then
    if b (⟨t, h⟩ : Fin K).castSucc ≤ (rmin v).val ∧ (rmin v).val < b (⟨t, h⟩ : Fin K).succ then
      wSol t v
    else 0
  else 0

def streamSynStep {M V : ℕ} (H : Matrix (Fin M) (Fin V) (ZMod 2))
    (e : ℕ → Fin V → ZMod 2) : ℕ → (Fin M → ZMod 2) → (Fin M → ZMod 2)
  | 0,     syn0 => syn0
  | t + 1, syn0 => streamSynStep H e t syn0 + H.mulVec (e t)

def streamObsStep {kObs V : ℕ} (L : Matrix (Fin kObs) (Fin V) (ZMod 2))
    (e : ℕ → Fin V → ZMod 2) : ℕ → (Fin kObs → ZMod 2)
  | 0     => 0
  | t + 1 => streamObsStep L e t + L.mulVec (e t)

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma zmod2_vec_eq_of_add_eq_zero {α : Type*} (u v : α → ZMod 2) (h : u + v = 0) :
    v = u := by
  funext i
  have hi : u i + v i = 0 := congrFun h i
  have h2 : u i + (u i + v i) = u i + 0 := congrArg (fun z => u i + z) hi
  rw [← add_assoc, zmod2_add_self (u i), zero_add, add_zero] at h2
  exact h2

lemma sum_range_apply {α : Type*} (f : ℕ → α → ZMod 2) (n : ℕ) (v : α) :
    (∑ t ∈ Finset.range n, f t) v = ∑ t ∈ Finset.range n, f t v := by
  induction n with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Pi.add_apply, ih]

lemma streamSynStep_eq {M V : ℕ} (H : Matrix (Fin M) (Fin V) (ZMod 2))
    (e : ℕ → Fin V → ZMod 2) (n : ℕ) (syn0 : Fin M → ZMod 2) :
    streamSynStep H e n syn0 = syn0 + H.mulVec (∑ t ∈ Finset.range n, e t) := by
  induction n with
  | zero => simp [streamSynStep, Matrix.mulVec_zero]
  | succ m ih => rw [streamSynStep, ih, add_assoc, ← Matrix.mulVec_add, ← Finset.sum_range_succ]

lemma streamObsStep_eq {kObs V : ℕ} (L : Matrix (Fin kObs) (Fin V) (ZMod 2))
    (e : ℕ → Fin V → ZMod 2) (n : ℕ) :
    streamObsStep L e n = L.mulVec (∑ t ∈ Finset.range n, e t) := by
  induction n with
  | zero => simp [streamObsStep, Matrix.mulVec_zero]
  | succ m ih => rw [streamObsStep, ih, ← Matrix.mulVec_add, ← Finset.sum_range_succ]

/-- Theorem 3 (Stateful `atomicXor` Seam-Propagation & Global Observable Conservation):
    Across `K` variable-stride window commits, each fault `v` is selected from its unique owner
    window `t*`, and terminal zero residual syndrome (`streamSynStep ... K syn0 = 0`) certifies
    `H.mulVec eTotal = syn0` and `streamObsStep ... K = L.mulVec eTotal`. -/
theorem sliding_window_seam_xor_and_obs_conservation {M kObs V K R : ℕ}
    (H : Matrix (Fin M) (Fin V) (ZMod 2))
    (L : Matrix (Fin kObs) (Fin V) (ZMod 2))
    (b : Fin (K + 1) → ℕ) (hb0 : b 0 = 0) (hbK : b (Fin.last K) = R) (hMono : StrictMono b)
    (rmin : Fin V → Fin R) (wSol : ℕ → Fin V → ZMod 2) (syn0 : Fin M → ZMod 2)
    (hZeroTerm : streamSynStep H (commitSlice b rmin wSol) K syn0 = 0) :
    H.mulVec (∑ t ∈ Finset.range K, commitSlice b rmin wSol t) = syn0 ∧
    streamObsStep L (commitSlice b rmin wSol) K =
      L.mulVec (∑ t ∈ Finset.range K, commitSlice b rmin wSol t) ∧
    (∀ (v : Fin V) (tStar : Fin K),
      b tStar.castSucc ≤ (rmin v).val ∧ (rmin v).val < b tStar.succ →
      (∑ t ∈ Finset.range K, commitSlice b rmin wSol t) v = wSol tStar.val v) := by
  rw [streamSynStep_eq] at hZeroTerm
  refine ⟨zmod2_vec_eq_of_add_eq_zero syn0 _ hZeroTerm, streamObsStep_eq L _ K, ?_⟩
  intro v tStar hStar
  obtain ⟨tU, _, hUniq⟩ := variable_stride_rmin_partition_unique b hb0 hbK hMono rmin v
  have hStarEq : tStar = tU := hUniq tStar hStar
  rw [sum_range_apply, Finset.sum_eq_single tStar.val]
  · simp only [commitSlice, tStar.isLt, ↓reduceDIte]
    have hEta : (⟨tStar.val, tStar.isLt⟩ : Fin K) = tStar := Fin.ext rfl
    rw [hEta]
    split_ifs
    rfl
  · intro t ht hNe
    have htLt : t < K := Finset.mem_range.mp ht
    simp only [commitSlice, htLt, ↓reduceDIte]
    by_cases hCond : b (⟨t, htLt⟩ : Fin K).castSucc ≤ (rmin v).val ∧ (rmin v).val < b (⟨t, htLt⟩ : Fin K).succ
    · exfalso
      have hEq : (⟨t, htLt⟩ : Fin K) = tStar := (hUniq ⟨t, htLt⟩ hCond).trans hStarEq.symm
      exact hNe (congrArg Fin.val hEq)
    · simp only [hCond, ↓reduceIte]
  · intro hNotMem
    exact absurd (Finset.mem_range.mpr tStar.isLt) hNotMem

/-- Mandatory Sharpness Mutant (`M62`):
    Omitting the `r_min` commit partition on a 2-round cross-seam fault (`H = !![1; 1]`, `L = !![1]`)
    so both windows commit `![1]` causes `1 + 1 = 0` observable self-cancellation (`0 ≠ 1`)
    and leaves an unretired phantom syndrome (`1 ≠ 0`). -/
theorem mutant_M62_unpartitioned_seam_fault_cancels_observable :
    ((!![1; 1] : Matrix (Fin 2) (Fin 1) (ZMod 2)).mulVec ![1] = ![1, 1]) ∧
    (streamSynStep (!![1; 1] : Matrix (Fin 2) (Fin 1) (ZMod 2)) (fun _ => ![1]) 2 ![1, 1] 0 ≠ 0) ∧
    (streamObsStep (!![1] : Matrix (Fin 1) (Fin 1) (ZMod 2)) (fun _ => ![1]) 2 0 ≠
      ((!![1] : Matrix (Fin 1) (Fin 1) (ZMod 2)).mulVec ![1]) 0) := by
  exact ⟨by decide, by decide, by decide⟩

#print axioms variable_stride_rmin_partition_unique
#print axioms gap_guarded_positive_stride_no_terhal_backlog
#print axioms sliding_window_seam_xor_and_obs_conservation
#print axioms mutant_M62_unpartitioned_seam_fault_cancels_observable
