import Mathlib

/-!
# Carbon_Wave48_DynamicBinnedWindow_Conservation — Tier-1 Dual-Kernel Proof #68
Lean 4.36.0 + `nanoda_bin`: `0` `set_option`, `0` `native_decide`, `0` `sorry`, standard 3 axioms ONLY.

## Formalized Results (Wave 48 `B`-Stream Asynchronous Dynamic Round-Cursor Binned Streaming)
Extends Wave 44 Proof `#62` from a single strictly advancing stream to `B` parallel asynchronous
streams (`s : Fin B`, e.g. `B = 256`) scheduled by dynamic round-cursor (`r0_s`) binning across
`T` launch epochs with variable per-stream strides `C_s ∈ {1, 2}`:
1. **Asynchronous Monotone Cursor `r_min`-Partition Uniqueness (`binned_async_rmin_partition_unique`):**
   Even with arbitrary idle epochs (`r0 (t+1) s = r0 t s`) where stream `s` sits outside the active
   round bin, every spacetime fault `v` (`(rmin v).val < R`) is owned by a UNIQUE active epoch
   `t* : Fin T` (`r0 t*.val s ≤ (rmin v).val < r0 (t*.val + 1) s`).
2. **Exact Per-Stream Global Syndrome & Observable Conservation (`binned_stream_exact_conservation`):**
   With active-bin-only stateful `ZMod 2` batch updates (`binnedSynStep48`, `binnedObsStep48`),
   terminal zero residual syndrome on stream `s` certifies `H.mulVec (eTotal s) = syn0 s`,
   `binnedObsStep48 ... T s = L.mulVec (eTotal s)`, and single-owner fault integrity
   `eTotal s v = wSol t*.val s v` with zero cross-stream or idle-epoch contamination!
3. **Variable-Stride `C_s ∈ {1, 2}` Accounting, Terhal Horizon & Bin-Packing Launch Bound
   (`binned_variable_stride_c12_accounting_and_termination`):**
   Certifies `2 * #(stride-2) + #(stride-1) = R`, per-stream active steps `≤ R`, total active
   work `∑ t < T, |Active(t)| = ∑ s, activeCount(s) ≤ B * R`, finite deadlock-free termination
   `T ≤ B * R`, and bin-occupancy speedup `T * K_min ≤ B * R`!
4. **Mandatory Sharpness Mutant (`mutant_M68_desynced_cursor_bin_drops_round1_fault`):**
   Demonstrates concretely on `B = 2, R = 3` that committing stream 1 with stream 0's desynchronized
   cursor (`[0,1)` then `[2,3)`, skipping round `1`) drops a round-1 fault (`eTotal = 0`), leaving
   an unretired global syndrome (`≠ 0`) and flipped logical observable (`0 ≠ 1`).
-/

open Matrix

section AsyncBinnedPartition

lemma exists_async_epoch_of_lt (f : ℕ → ℕ) (hf0 : f 0 = 0) (x : ℕ) :
    ∀ n : ℕ, x < f n → ∃ t : Fin n, f t.val ≤ x ∧ x < f (t.val + 1) := by
  intro n
  induction n with
  | zero =>
    intro hx
    rw [hf0] at hx
    omega
  | succ m ih =>
    intro hx
    by_cases hxm : x < f m
    · obtain ⟨t, ht1, ht2⟩ := ih hxm
      exact ⟨⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, ht1, ht2⟩
    · exact ⟨⟨m, Nat.lt_succ_self m⟩, by dsimp only; omega, hx⟩

lemma monotone_le_of_step {f : ℕ → ℕ} {T : ℕ} (hStep : ∀ t < T, f t ≤ f (t + 1)) :
    ∀ a b : ℕ, a ≤ b → b ≤ T → f a ≤ f b := by
  intro a b hab hbT
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_refl _
  | succ k ih =>
    by_cases hak : a ≤ k
    · exact (ih hak (by omega)).trans (hStep k (by omega))
    · have ha : a = k + 1 := by omega
      subst ha; exact le_refl _

/-- **Theorem 1 (Asynchronous Dynamic Round-Cursor `r_min`-Partition Uniqueness):**
    For any stream `s : Fin B` with monotone cursor trace `r0 0 s = 0 ≤ ... ≤ r0 T s = R`
    (allowing arbitrary idle epochs where `active t s = false` and `r0 (t+1) s = r0 t s`),
    every fault `v` belongs to a UNIQUE commit epoch `t* : Fin T`, which is necessarily active. -/
theorem binned_async_rmin_partition_unique {B V T R : ℕ}
    (active : ℕ → Fin B → Bool)
    (r0 : ℕ → Fin B → ℕ) (s : Fin B)
    (hr0 : r0 0 s = 0) (hrT : r0 T s = R)
    (hMono : ∀ t < T, r0 t s ≤ r0 (t + 1) s)
    (hIdle : ∀ t < T, active t s = false → r0 (t + 1) s = r0 t s)
    (rmin : Fin V → Fin R) (v : Fin V) :
    (∃! t : Fin T, r0 t.val s ≤ (rmin v).val ∧ (rmin v).val < r0 (t.val + 1) s) ∧
    (∀ t : Fin T, r0 t.val s ≤ (rmin v).val ∧ (rmin v).val < r0 (t.val + 1) s →
      active t.val s = true) := by
  have hr : (rmin v).val < r0 T s := by rw [hrT]; exact (rmin v).isLt
  obtain ⟨t0, ht0⟩ := exists_async_epoch_of_lt (fun t => r0 t s) hr0 (rmin v).val T hr
  refine ⟨⟨t0, ht0, fun t' ht' => ?_⟩, fun t ht => ?_⟩
  · rcases lt_trichotomy t'.val t0.val with hLt | hEq | hGt
    · have hLe := monotone_le_of_step hMono (t'.val + 1) t0.val (by omega) (by omega)
      omega
    · exact Fin.ext hEq
    · have hLe := monotone_le_of_step hMono (t0.val + 1) t'.val (by omega) (by omega)
      omega
  · by_cases hAct : active t.val s = true
    · exact hAct
    · have hFalse : active t.val s = false := Bool.eq_false_iff.mpr hAct
      have hEq := hIdle t.val t.isLt hFalse
      omega

end AsyncBinnedPartition

section BinnedBatchConservation

def binnedCommitSlice48 {B V R : ℕ}
    (active : ℕ → Fin B → Bool) (r0 : ℕ → Fin B → ℕ)
    (rmin : Fin V → Fin R) (wSol : ℕ → Fin B → Fin V → ZMod 2)
    (t : ℕ) (s : Fin B) (v : Fin V) : ZMod 2 :=
  if active t s = true ∧ r0 t s ≤ (rmin v).val ∧ (rmin v).val < r0 (t + 1) s then
    wSol t s v
  else 0

/-- Stateful `B`-stream batch residual-syndrome accumulator: ONLY active streams in the current
    round bin are updated at epoch `t`; idle streams remain untouched! -/
def binnedSynStep48 {B M V R : ℕ}
    (H : Matrix (Fin M) (Fin V) (ZMod 2))
    (active : ℕ → Fin B → Bool) (r0 : ℕ → Fin B → ℕ)
    (rmin : Fin V → Fin R) (wSol : ℕ → Fin B → Fin V → ZMod 2) :
    ℕ → (Fin B → Fin M → ZMod 2) → (Fin B → Fin M → ZMod 2)
  | 0,     syn0 => syn0
  | t + 1, syn0 =>
    fun s =>
      if active t s = true then
        binnedSynStep48 H active r0 rmin wSol t syn0 s +
          H.mulVec (binnedCommitSlice48 active r0 rmin wSol t s)
      else
        binnedSynStep48 H active r0 rmin wSol t syn0 s

/-- Stateful `B`-stream batch logical-observable accumulator across active-bin launches. -/
def binnedObsStep48 {B kObs V R : ℕ}
    (L : Matrix (Fin kObs) (Fin V) (ZMod 2))
    (active : ℕ → Fin B → Bool) (r0 : ℕ → Fin B → ℕ)
    (rmin : Fin V → Fin R) (wSol : ℕ → Fin B → Fin V → ZMod 2) :
    ℕ → (Fin B → Fin kObs → ZMod 2)
  | 0     => fun _ => 0
  | t + 1 =>
    fun s =>
      if active t s = true then
        binnedObsStep48 L active r0 rmin wSol t s +
          L.mulVec (binnedCommitSlice48 active r0 rmin wSol t s)
      else
        binnedObsStep48 L active r0 rmin wSol t s

lemma zmod2_add_self_48 (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma zmod2_vec_eq_of_add_zero_48 {α : Type*} (u v : α → ZMod 2) (h : u + v = 0) :
    v = u := by
  funext i
  have hi : u i + v i = 0 := congrFun h i
  have h2 : u i + (u i + v i) = u i + 0 := congrArg (fun z => u i + z) hi
  rw [← add_assoc, zmod2_add_self_48 (u i), zero_add, add_zero] at h2
  exact h2

lemma sum_range_apply_48 {α : Type*} (f : ℕ → α → ZMod 2) (n : ℕ) (v : α) :
    (∑ t ∈ Finset.range n, f t) v = ∑ t ∈ Finset.range n, f t v := by
  induction n with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Pi.add_apply, ih]

lemma binnedCommitSlice48_eq_zero_of_inactive {B V R : ℕ}
    (active : ℕ → Fin B → Bool) (r0 : ℕ → Fin B → ℕ)
    (rmin : Fin V → Fin R) (wSol : ℕ → Fin B → Fin V → ZMod 2)
    (t : ℕ) (s : Fin B) (hInact : active t s ≠ true) :
    binnedCommitSlice48 active r0 rmin wSol t s = 0 := by
  ext v
  simp [binnedCommitSlice48, hInact]

lemma binnedSynStep48_eq {B M V R : ℕ}
    (H : Matrix (Fin M) (Fin V) (ZMod 2))
    (active : ℕ → Fin B → Bool) (r0 : ℕ → Fin B → ℕ)
    (rmin : Fin V → Fin R) (wSol : ℕ → Fin B → Fin V → ZMod 2)
    (n : ℕ) (syn0 : Fin B → Fin M → ZMod 2) (s : Fin B) :
    binnedSynStep48 H active r0 rmin wSol n syn0 s =
      syn0 s + H.mulVec (∑ t ∈ Finset.range n, binnedCommitSlice48 active r0 rmin wSol t s) := by
  induction n with
  | zero => simp [binnedSynStep48, Matrix.mulVec_zero]
  | succ m ih =>
    simp only [binnedSynStep48]
    by_cases hAct : active m s = true
    · simp only [hAct, ↓reduceIte, ih, add_assoc, ← Matrix.mulVec_add, ← Finset.sum_range_succ]
    · simp only [hAct, Bool.false_eq_true, ↓reduceIte, ih, Finset.sum_range_succ,
        binnedCommitSlice48_eq_zero_of_inactive active r0 rmin wSol m s hAct, add_zero]

lemma binnedObsStep48_eq {B kObs V R : ℕ}
    (L : Matrix (Fin kObs) (Fin V) (ZMod 2))
    (active : ℕ → Fin B → Bool) (r0 : ℕ → Fin B → ℕ)
    (rmin : Fin V → Fin R) (wSol : ℕ → Fin B → Fin V → ZMod 2)
    (n : ℕ) (s : Fin B) :
    binnedObsStep48 L active r0 rmin wSol n s =
      L.mulVec (∑ t ∈ Finset.range n, binnedCommitSlice48 active r0 rmin wSol t s) := by
  induction n with
  | zero => simp [binnedObsStep48, Matrix.mulVec_zero]
  | succ m ih =>
    simp only [binnedObsStep48]
    by_cases hAct : active m s = true
    · simp only [hAct, ↓reduceIte, ih, ← Matrix.mulVec_add, ← Finset.sum_range_succ]
    · simp only [hAct, Bool.false_eq_true, ↓reduceIte, ih, Finset.sum_range_succ,
        binnedCommitSlice48_eq_zero_of_inactive active r0 rmin wSol m s hAct, add_zero]

/-- **Theorem 2 (Exact Per-Stream Global Syndrome & Observable Conservation under Dynamic Binning):**
    Across `B` parallel asynchronous streams committing variable-stride `r_min`-partitioned fault
    prefixes in dynamically binned epochs `0..T-1`, for EVERY stream `s : Fin B`:
    1. Terminal zero residual syndrome (`binnedSynStep48 ... T syn0 s = 0`) guarantees exact
       global syndrome satisfaction `H.mulVec (eTotal s) = syn0 s`.
    2. Accumulated streamed observable equals the exact global observable `L.mulVec (eTotal s)`.
    3. Every fault `v` is committed strictly once at its unique active owner epoch `t*`
       (`eTotal s v = wSol t*.val s v`), with zero cross-stream or idle-epoch leakage! -/
theorem binned_stream_exact_conservation {B M kObs V T R : ℕ}
    (H : Matrix (Fin M) (Fin V) (ZMod 2))
    (L : Matrix (Fin kObs) (Fin V) (ZMod 2))
    (active : ℕ → Fin B → Bool) (r0 : ℕ → Fin B → ℕ)
    (hZero : ∀ s : Fin B, r0 0 s = 0)
    (hTerm : ∀ s : Fin B, r0 T s = R)
    (hMono : ∀ s : Fin B, ∀ t < T, r0 t s ≤ r0 (t + 1) s)
    (hIdle : ∀ s : Fin B, ∀ t < T, active t s = false → r0 (t + 1) s = r0 t s)
    (rmin : Fin V → Fin R) (wSol : ℕ → Fin B → Fin V → ZMod 2)
    (syn0 : Fin B → Fin M → ZMod 2)
    (s : Fin B)
    (hZeroRes : binnedSynStep48 H active r0 rmin wSol T syn0 s = 0) :
    let eTotal := ∑ t ∈ Finset.range T, binnedCommitSlice48 active r0 rmin wSol t s
    H.mulVec eTotal = syn0 s ∧
    binnedObsStep48 L active r0 rmin wSol T s = L.mulVec eTotal ∧
    (∀ (v : Fin V) (tStar : Fin T),
      r0 tStar.val s ≤ (rmin v).val ∧ (rmin v).val < r0 (tStar.val + 1) s →
      active tStar.val s = true ∧ eTotal v = wSol tStar.val s v) := by
  intro eTotal
  rw [binnedSynStep48_eq] at hZeroRes
  refine ⟨zmod2_vec_eq_of_add_zero_48 (syn0 s) _ hZeroRes, binnedObsStep48_eq L _ _ _ _ T s, ?_⟩
  intro v tStar hStar
  obtain ⟨⟨tU, _, hUniq⟩, hActAll⟩ :=
    binned_async_rmin_partition_unique active r0 s (hZero s) (hTerm s) (hMono s) (hIdle s) rmin v
  have hStarAct : active tStar.val s = true := hActAll tStar hStar
  have hStarEq : tStar = tU := hUniq tStar hStar
  refine ⟨hStarAct, ?_⟩
  dsimp only [eTotal]
  rw [sum_range_apply_48, Finset.sum_eq_single tStar.val]
  · simp only [binnedCommitSlice48, hStarAct, hStar.1, hStar.2, and_self, ↓reduceIte]
  · intro t ht hNe
    have htLt : t < T := Finset.mem_range.mp ht
    by_cases hCond : active t s = true ∧ r0 t s ≤ (rmin v).val ∧ (rmin v).val < r0 (t + 1) s
    · exfalso
      have hEq : (⟨t, htLt⟩ : Fin T) = tStar := (hUniq ⟨t, htLt⟩ hCond.2).trans hStarEq.symm
      exact hNe (congrArg Fin.val hEq)
    · simp only [binnedCommitSlice48, hCond, ↓reduceIte]
  · intro hNotMem
    exact absurd (Finset.mem_range.mpr tStar.isLt) hNotMem

end BinnedBatchConservation

section VariableStrideAccountingAndBinPacking

lemma telescoping_nat_sum (f : ℕ → ℕ) (hMono : ∀ t, f t ≤ f (t + 1)) (n : ℕ) :
    (∑ t ∈ Finset.range n, (f (t + 1) - f t)) + f 0 = f n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hLe := hMono m
    omega

/-- **Theorem 3 (Variable-Stride `C_s ∈ {1, 2}` Exact Accounting, Terhal Horizon & Bin-Packing Launch Bound):**
    Across `B` asynchronous streams where every active commit advances `r0_s` by `C_s ∈ {1, 2}`
    and idle streams hold `r0_s` constant (`r0 0 s = 0`, `r0 T s = R`):
    1. Exact per-stream stride accounting: `2 * #(stride-2) + #(stride-1) = R`.
    2. Per-stream active commit horizon: `#(active epochs of s) ≤ R`.
    3. Batch work conservation: `∑ t < T, |Active(t)| = ∑ s, #(active epochs of s) ≤ B * R`.
    4. Bin-occupancy launch bound: if every epoch schedules `≥ K_min` active streams, then
       `T * K_min ≤ B * R` (in particular for `K_min = 1`, guaranteed termination `T ≤ B * R`!). -/
theorem binned_variable_stride_c12_accounting_and_termination {B T R : ℕ}
    (active : ℕ → Fin B → Bool) (r0 : ℕ → Fin B → ℕ)
    (hZero : ∀ s : Fin B, r0 0 s = 0)
    (hTerm : ∀ s : Fin B, r0 T s = R)
    (hStep : ∀ s : Fin B, ∀ t < T,
      if active t s = true then
        r0 (t + 1) s = r0 t s + 1 ∨ r0 (t + 1) s = r0 t s + 2
      else
        r0 (t + 1) s = r0 t s)
    (Kmin : ℕ)
    (hOcc : ∀ t < T, Kmin ≤ (Finset.univ.filter (fun s : Fin B => active t s = true)).card) :
    (∀ s : Fin B,
      2 * ((Finset.range T).filter (fun t => active t s = true ∧ r0 (t + 1) s = r0 t s + 2)).card +
      ((Finset.range T).filter (fun t => active t s = true ∧ r0 (t + 1) s = r0 t s + 1)).card = R) ∧
    (∀ s : Fin B, ((Finset.range T).filter (fun t => active t s = true)).card ≤ R) ∧
    (∑ t ∈ Finset.range T, (Finset.univ.filter (fun s : Fin B => active t s = true)).card =
      ∑ s : Fin B, ((Finset.range T).filter (fun t => active t s = true)).card) ∧
    (T * Kmin ≤ B * R) := by
  have hDiffSum : ∀ s : Fin B, (∑ t ∈ Finset.range T, (r0 (t + 1) s - r0 t s)) = R := by
    intro s
    let f : ℕ → ℕ := fun t => if t ≤ T then r0 t s else R
    have hfMono : ∀ t, f t ≤ f (t + 1) := by
      intro t
      by_cases ht : t < T
      · have h1 : t ≤ T := by omega
        have h2 : t + 1 ≤ T := by omega
        simp only [f, h1, h2, ↓reduceIte]
        have hs := hStep s t ht
        by_cases hA : active t s = true
        · simp only [hA, ↓reduceIte] at hs; omega
        · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hs; omega
      · by_cases he : t = T
        · subst he; simp [f, hTerm s]
        · have h1 : ¬ t ≤ T := by omega
          have h2 : ¬ t + 1 ≤ T := by omega
          simp [f, h1, h2]
    have hTel := telescoping_nat_sum f hfMono T
    have hf0 : f 0 = 0 := by simp [f, hZero s]
    have hfT : f T = R := by simp [f, hTerm s]
    rw [hf0, hfT, add_zero] at hTel
    rw [← hTel]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have htLt : t < T := Finset.mem_range.mp ht
    have h1 : t ≤ T := by omega
    have h2 : t + 1 ≤ T := by omega
    simp only [f, h1, h2, ↓reduceIte]
  have hAcc : ∀ s : Fin B,
      2 * ((Finset.range T).filter (fun t => active t s = true ∧ r0 (t + 1) s = r0 t s + 2)).card +
      ((Finset.range T).filter (fun t => active t s = true ∧ r0 (t + 1) s = r0 t s + 1)).card = R := by
    intro s
    rw [← hDiffSum s]
    have hPoint : ∀ t ∈ Finset.range T,
        r0 (t + 1) s - r0 t s =
        (if active t s = true ∧ r0 (t + 1) s = r0 t s + 2 then 2 else 0) +
        (if active t s = true ∧ r0 (t + 1) s = r0 t s + 1 then 1 else 0) := by
      intro t ht
      have hs := hStep s t (Finset.mem_range.mp ht)
      by_cases hA : active t s = true
      · simp only [hA, ↓reduceIte] at hs
        rcases hs with h1 | h2
        · simp [hA, h1]
        · simp [hA, h2]
      · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hs
        simp [hA, hs]
    rw [Finset.sum_congr rfl hPoint, Finset.sum_add_distrib]
    have hS2 : (∑ t ∈ Finset.range T, if active t s = true ∧ r0 (t + 1) s = r0 t s + 2 then (2 : ℕ) else 0) =
        2 * ((Finset.range T).filter (fun t => active t s = true ∧ r0 (t + 1) s = r0 t s + 2)).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    have hS1 : (∑ t ∈ Finset.range T, if active t s = true ∧ r0 (t + 1) s = r0 t s + 1 then (1 : ℕ) else 0) =
        ((Finset.range T).filter (fun t => active t s = true ∧ r0 (t + 1) s = r0 t s + 1)).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hS2, hS1]
  have hActLe : ∀ s : Fin B, ((Finset.range T).filter (fun t => active t s = true)).card ≤ R := by
    intro s
    have hSub : (Finset.range T).filter (fun t => active t s = true) ⊆
        ((Finset.range T).filter (fun t => active t s = true ∧ r0 (t + 1) s = r0 t s + 2)) ∪
        ((Finset.range T).filter (fun t => active t s = true ∧ r0 (t + 1) s = r0 t s + 1)) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htR, hA⟩
      have hs := hStep s t (Finset.mem_range.mp htR)
      simp only [hA, ↓reduceIte] at hs
      rcases hs with h1 | h2
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htR, hA, h1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htR, hA, h2⟩)
    have hU := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
    have hE := hAcc s
    omega
  have hSwap : ∑ t ∈ Finset.range T, (Finset.univ.filter (fun s : Fin B => active t s = true)).card =
      ∑ s : Fin B, ((Finset.range T).filter (fun t => active t s = true)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hWorkLe : ∑ t ∈ Finset.range T, (Finset.univ.filter (fun s : Fin B => active t s = true)).card ≤ B * R := by
    rw [hSwap]
    calc ∑ s : Fin B, ((Finset.range T).filter (fun t => active t s = true)).card
        ≤ ∑ _s : Fin B, R := Finset.sum_le_sum (fun s _ => hActLe s)
      _ = B * R := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hOccSum : T * Kmin ≤ ∑ t ∈ Finset.range T, (Finset.univ.filter (fun s : Fin B => active t s = true)).card := by
    calc T * Kmin = ∑ _t ∈ Finset.range T, Kmin := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T, (Finset.univ.filter (fun s : Fin B => active t s = true)).card :=
        Finset.sum_le_sum (fun t ht => hOcc t (Finset.mem_range.mp ht))
  exact ⟨hAcc, hActLe, hSwap, hOccSum.trans hWorkLe⟩

end VariableStrideAccountingAndBinPacking

section SharpnessMutantM68

/-- Valid asynchronous cursor table on `B = 2, R = 3`:
    stream 0 advances `0 → 2 → 3`; stream 1 advances `0 → 1 → 3`. -/
def asyncR0_48 : ℕ → Fin 2 → ℕ
  | 0, _ => 0
  | 1, 0 => 2
  | 1, 1 => 1
  | _, _ => 3

/-- Buggy active mask violating `hIdle`: stream 1 is masked INACTIVE at epoch 1 (`false`)
    even though its cursor advances `1 → 3` (desynchronized bin advance!). -/
def buggyActive48 : ℕ → Fin 2 → Bool
  | 1, 1 => false
  | _, _ => true

/-- **Mandatory Sharpness Mutant (`M68`):**
    On `B = 2, R = 3`, stream 0 (always active across `[0,2) ∪ [2,3)`) retires a round-1 fault
    cleanly (`syn = 0, obs = 1`), whereas violating `hIdle` on stream 1 (`buggyActive48 1 1 = false`
    while `asyncR0_48` advances `1 → 3`) drops the round-1 fault (`commit = 0` at both epochs),
    leaving an unretired non-zero global syndrome (`≠ 0`) and flipped logical observable (`0 ≠ 1`)! -/
theorem mutant_M68_desynced_cursor_bin_drops_round1_fault :
    let H : Matrix (Fin 2) (Fin 1) (ZMod 2) := !![1; 1]
    let L : Matrix (Fin 1) (Fin 1) (ZMod 2) := !![1]
    let rmin : Fin 1 → Fin 3 := fun _ => ⟨1, by decide⟩
    let wSol : ℕ → Fin 2 → Fin 1 → ZMod 2 := fun _ _ _ => 1
    let syn0 : Fin 2 → Fin 2 → ZMod 2 := fun _ => ![1, 1]
    (binnedSynStep48 H buggyActive48 asyncR0_48 rmin wSol 2 syn0 0 = 0) ∧
    (binnedObsStep48 L buggyActive48 asyncR0_48 rmin wSol 2 0 0 = 1) ∧
    (binnedCommitSlice48 buggyActive48 asyncR0_48 rmin wSol 0 1 0 = 0) ∧
    (binnedCommitSlice48 buggyActive48 asyncR0_48 rmin wSol 1 1 0 = 0) ∧
    (binnedSynStep48 H buggyActive48 asyncR0_48 rmin wSol 2 syn0 1 0 ≠ 0) ∧
    (binnedObsStep48 L buggyActive48 asyncR0_48 rmin wSol 2 1 0 ≠ 1) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end SharpnessMutantM68

#print axioms binned_async_rmin_partition_unique
#print axioms binned_stream_exact_conservation
#print axioms binned_variable_stride_c12_accounting_and_termination
#print axioms mutant_M68_desynced_cursor_bin_drops_round1_fault
