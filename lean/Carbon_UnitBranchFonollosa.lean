import Mathlib

/-!
# UnitBranchFonollosa — Tier-1 Dual-Kernel Proof (Lean 4.36.0 + nanoda)
Teamwork-LEAP DAG:
   L1_anchor_partition ──► L2_exchange_multiset ──► L3_forbidden_interval ──► L4_block_disjoint ──┐
                                                                                                   ├──► Main
                                                    L5_double_b_exclusion ◄────────────────────────┘
-/

/-- Literal Fonollosa multiset uniqueness predicate over `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = ∑ x ∈ A, x → M = A.val

section HelperLemmas

/-- L1: Partition `A = insert 0 (insert 1 B)` with disjoint anchors `0, 1 ∉ B`. -/
lemma L1_anchor_partition {N : ℕ} (A : Finset (ZMod N))
    (h0 : (0 : ZMod N) ∈ A) (h1 : (1 : ZMod N) ∈ A) (h01 : (0 : ZMod N) ≠ 1) :
    let B := (A.erase 0).erase 1
    (0 : ZMod N) ∉ B ∧
    (1 : ZMod N) ∉ B ∧
    A = insert 0 (insert 1 B) ∧
    B.card + 2 = A.card ∧
    (∑ x ∈ A, x) = 1 + ∑ x ∈ B, x := by
  intro B
  have h1_er0 : (1 : ZMod N) ∈ A.erase 0 := Finset.mem_erase.mpr ⟨h01.symm, h1⟩
  have h0B : (0 : ZMod N) ∉ B := by
    intro hmem
    exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1 rfl
  have h1B : (1 : ZMod N) ∉ B := Finset.notMem_erase 1 (A.erase 0)
  have hins1 : insert (1 : ZMod N) B = A.erase 0 := Finset.insert_erase h1_er0
  have hA_eq : A = insert 0 (insert 1 B) := by
    rw [hins1, Finset.insert_erase h0]
  have h0_not_ins1 : (0 : ZMod N) ∉ insert 1 B := by
    rw [Finset.mem_insert, not_or]
    exact ⟨h01, h0B⟩
  have hcard : B.card + 2 = A.card := by
    rw [hA_eq, Finset.card_insert_of_notMem h0_not_ins1, Finset.card_insert_of_notMem h1B]
  have hsum : (∑ x ∈ A, x) = 1 + ∑ x ∈ B, x := by
    conv_lhs => rw [hA_eq]
    rw [Finset.sum_insert h0_not_ins1, Finset.sum_insert h1B, zero_add]
  exact ⟨h0B, h1B, hA_eq, hcard, hsum⟩

/-- Subset sum additivity for `U \ V` vs `U`. -/
lemma L2_sdiff_sum_sub {N : ℕ} (U V : Finset (ZMod N)) :
    (∑ x ∈ U \ V, x) - (∑ x ∈ V \ U, x) = (∑ x ∈ U, x) - (∑ x ∈ V, x) := by
  have hU : ∑ x ∈ U, x = (∑ x ∈ U \ V, x) + (∑ x ∈ U ∩ V, x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter U V), Finset.sdiff_union_inter]
  have hV : ∑ x ∈ V, x = (∑ x ∈ V \ U, x) + (∑ x ∈ V ∩ U, x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter V U), Finset.sdiff_union_inter]
  have hInter : U ∩ V = V ∩ U := Finset.inter_comm U V
  rw [hU, hV, hInter]
  ring

/-- Subset cardinality difference identity for `V \ U` and `U \ V`. -/
lemma L2_sdiff_card_eq {α : Type*} [DecidableEq α] (U V : Finset α) (hUV : U.card ≤ V.card) :
    (U \ V).card ≤ (V \ U).card ∧
    (V \ U).card - (U \ V).card = V.card - U.card := by
  have hU : (U \ V).card + (U ∩ V).card = U.card := Finset.card_sdiff_add_card_inter U V
  have hV : (V \ U).card + (V ∩ U).card = V.card := Finset.card_sdiff_add_card_inter V U
  have hI : (U ∩ V).card = (V ∩ U).card := by rw [Finset.inter_comm]
  omega

/-- L3: Part 1 — Asymmetric Forbidden Interval Law across all distinct `U, V ⊆ B`. -/
lemma L3_forbidden_interval
    (N n : ℕ) [NeZero N] (A : Finset (ZMod N))
    (hValid : ValidFonSet N n A)
    (h0 : (0 : ZMod N) ∈ A) (h1 : (1 : ZMod N) ∈ A) (h01 : (0 : ZMod N) ≠ 1) :
    let B := (A.erase 0).erase 1
    ∀ U ⊆ B, ∀ V ⊆ B, U ≠ V → U.card ≤ V.card →
      ∀ c : ℤ, -1 ≤ c → c ≤ (V.card : ℤ) - (U.card : ℤ) + 1 →
        (∑ x ∈ V, x) - (∑ x ∈ U, x) ≠ (c : ZMod N) := by
  intro B U hUB V hVB hne hcard_le c hc_low hc_high hEq
  obtain ⟨h0B, h1B, hA_eq, hBcard, hAsum⟩ := L1_anchor_partition A h0 h1 h01
  change B.card + 2 = A.card at hBcard
  set U' := U \ V
  set V' := V \ U
  have hV'B : V' ⊆ B := Finset.sdiff_subset.trans hVB
  have hU'B : U' ⊆ B := Finset.sdiff_subset.trans hUB
  obtain ⟨hU'V'_le, hdiff_eq⟩ := L2_sdiff_card_eq U V hcard_le
  change U'.card ≤ V'.card at hU'V'_le
  change V'.card - U'.card = V.card - U.card at hdiff_eq
  set m1 : ℕ := (c + 1).toNat
  set m0 : ℕ := (2 + V'.card - U'.card) - m1
  have hm1_z : (m1 : ℤ) = c + 1 := Int.toNat_of_nonneg (by omega)
  have hm1_le : m1 ≤ 2 + V'.card - U'.card := by omega
  have hm01 : m0 + m1 = 2 + V'.card - U'.card := Nat.sub_add_cancel hm1_le
  set M : Multiset (ZMod N) :=
    Multiset.replicate m0 0 + Multiset.replicate m1 1 + (B \ V').val + U'.val
  -- 1. Support in A
  have hSupp : ∀ x ∈ M, x ∈ A := by
    intro x hx
    rw [hA_eq]
    simp only [M, Multiset.mem_add, Finset.mem_val] at hx
    rcases hx with ((hx0 | hx1) | hxBV') | hxU'
    · rw [Multiset.mem_replicate.mp hx0 |>.2]
      exact Finset.mem_insert_self 0 _
    · rw [Multiset.mem_replicate.mp hx1 |>.2]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 B)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.sdiff_subset hxBV'))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hU'B hxU'))
  -- 2. Exact cardinality `n`
  have hV'_le_B : V'.card ≤ B.card := Finset.card_le_card hV'B
  have hBV'_card : (B \ V').card = B.card - V'.card := Finset.card_sdiff_of_subset hV'B
  have hMcard : M.card = n := by
    simp only [M, Multiset.card_add, Multiset.card_replicate, ← Finset.card_def]
    rw [hBV'_card]
    have hAcard : A.card = n := hValid.1
    omega
  -- 3. Sum equals `∑ x ∈ A, x`
  have hMsum : M.sum = ∑ x ∈ A, x := by
    simp only [M, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add, mul_one]
    have hval1 : (B \ V').val.sum = ∑ x ∈ B \ V', x := by
      rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
    have hval2 : U'.val.sum = ∑ x ∈ U', x := by
      rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
    rw [hval1, hval2]
    have hm1_cast : (m1 : ZMod N) = (c : ZMod N) + 1 := by
      have hcast : ((m1 : ℤ) : ZMod N) = ((c + 1 : ℤ) : ZMod N) := congrArg Int.cast hm1_z
      simpa [Int.cast_natCast, Int.cast_add, Int.cast_one] using hcast
    have hBV'_split : (∑ x ∈ B \ V', x) + (∑ x ∈ V', x) = ∑ x ∈ B, x := Finset.sum_sdiff hV'B
    rw [hm1_cast, hAsum]
    have hc_eq : (c : ZMod N) = (∑ x ∈ V', x) - (∑ x ∈ U', x) := by
      rw [← hEq]
      have hsub := L2_sdiff_sum_sub V U
      simpa using hsub.symm
    rw [hc_eq]
    linear_combination hBV'_split
  -- 4. Apply ValidFonSet uniqueness to get `M = A.val`, then derive contradiction on `V'`!
  have hMA : M = A.val := hValid.2 M hSupp hMcard hMsum
  have hV'_nonempty : V'.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hV'0 : V'.card = 0 := by rw [hEmpty, Finset.card_empty]
    have hU'0 : U'.card = 0 := by omega
    have hU'empty : U' = ∅ := Finset.card_eq_zero.mp hU'0
    have hVU : V ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hEmpty
    have hUV : U ⊆ V := Finset.sdiff_eq_empty_iff_subset.mp hU'empty
    exact hne (Finset.Subset.antisymm hUV hVU)
  obtain ⟨y, hyV'⟩ := hV'_nonempty
  have hyB : y ∈ B := hV'B hyV'
  have hyA : y ∈ A := by
    rw [hA_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyB)
  have hy_not_M : y ∉ M := by
    simp only [M, Multiset.mem_add, Finset.mem_val, not_or]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro h
      have hy0 : y = 0 := (Multiset.mem_replicate.mp h).2
      exact h0B (Eq.subst (motive := fun z => z ∈ B) hy0 hyB)
    · intro h
      have hy1 : y = 1 := (Multiset.mem_replicate.mp h).2
      exact h1B (Eq.subst (motive := fun z => z ∈ B) hy1 hyB)
    · intro h
      exact (Finset.mem_sdiff.mp h).2 hyV'
    · intro h
      have hyU : y ∈ U := (Finset.mem_sdiff.mp h).1
      exact (Finset.mem_sdiff.mp hyV').2 hyU
  exact hy_not_M (hMA ▸ Finset.mem_def.mp hyA)

/-- L4: Immediate corollary of L3 — 2-element `{0,1}`-blocks `S(U) + δ` are pairwise disjoint! -/
lemma L4_block_disjoint
    (N n : ℕ) [NeZero N] (A : Finset (ZMod N))
    (hValid : ValidFonSet N n A)
    (h0 : (0 : ZMod N) ∈ A) (h1 : (1 : ZMod N) ∈ A) (h01 : (0 : ZMod N) ≠ 1) :
    let B := (A.erase 0).erase 1
    ∀ U ⊆ B, ∀ V ⊆ B, U ≠ V →
      ∀ dU dV : ZMod N, (dU = 0 ∨ dU = 1) → (dV = 0 ∨ dV = 1) →
        (∑ x ∈ U, x) + dU ≠ (∑ x ∈ V, x) + dV := by
  intro B U hUB V hVB hne dU dV hdU hdV hEq
  wlog hle : U.card ≤ V.card generalizing U V dU dV
  · exact this V hVB U hUB hne.symm dV dU hdV hdU hEq.symm (by omega)
  have hL3 := L3_forbidden_interval N n A hValid h0 h1 h01 U hUB V hVB hne hle
  rcases hdU with rfl | rfl <;> rcases hdV with rfl | rfl
  · refine hL3 0 (by omega) (by omega) ?_
    simp only [Int.cast_zero]
    linear_combination -hEq
  · refine hL3 (-1) (by omega) (by omega) ?_
    simp only [Int.cast_neg, Int.cast_one]
    linear_combination -hEq
  · refine hL3 1 (by omega) (by omega) ?_
    simp only [Int.cast_one]
    linear_combination -hEq
  · refine hL3 0 (by omega) (by omega) ?_
    simp only [Int.cast_zero]
    linear_combination -hEq

/-- L5: Part 2 — Universal `2 * b ∉ S_0` Exclusion Law whenever `2 * b ≠ 0`. -/
lemma L5_double_b_exclusion
    (N n : ℕ) [NeZero N] (A : Finset (ZMod N))
    (hValid : ValidFonSet N n A)
    (h0 : (0 : ZMod N) ∈ A) (h1 : (1 : ZMod N) ∈ A) (h01 : (0 : ZMod N) ≠ 1) :
    let B := (A.erase 0).erase 1
    ∀ b ∈ B, (2 : ZMod N) * b ≠ 0 →
      ∀ W ⊆ B, ∀ δ : ZMod N, (δ = 0 ∨ δ = 1) →
        (2 : ZMod N) * b ≠ (∑ x ∈ W, x) + δ := by
  intro B b hbB h2b W hWB δ hδ hEq
  obtain ⟨h0B, h1B, hA_eq, hBcard, hAsum⟩ := L1_anchor_partition A h0 h1 h01
  change B.card + 2 = A.card at hBcard
  by_cases hbW : b ∈ W
  · -- Branch 5a: `b ∈ W` reduces to `{b}` vs `W.erase b` colliding in `S_0`!
    have hSplit : (∑ x ∈ W, x) = b + ∑ x ∈ W.erase b, x := (Finset.add_sum_erase W id hbW).symm
    have hSub : ({b} : Finset (ZMod N)) ⊆ B := Finset.singleton_subset_iff.mpr hbB
    have hErSub : W.erase b ⊆ B := (Finset.erase_subset b W).trans hWB
    have hNeSet : ({b} : Finset (ZMod N)) ≠ W.erase b := by
      intro hSame
      have hbIn : b ∈ W.erase b := hSame ▸ Finset.mem_singleton_self b
      exact (Finset.mem_erase.mp hbIn).1 rfl
    have hColl : (∑ x ∈ ({b} : Finset (ZMod N)), x) + 0 = (∑ x ∈ W.erase b, x) + δ := by
      rw [Finset.sum_singleton]
      rw [hSplit] at hEq
      linear_combination hEq
    exact L4_block_disjoint N n A hValid h0 h1 h01 {b} hSub (W.erase b) hErSub hNeSet 0 δ
      (Or.inl rfl) hδ hColl
  · -- Branch 5b: `b ∉ W` builds an explicit multiset replacing `W` (and `1` if `δ = 1`) with `2 • {b}`!
    rcases hδ with rfl | rfl
    · -- Subcase `δ = 0`: `W` cannot be empty since `2 * b ≠ 0`!
      have hW_pos : 1 ≤ W.card := by
        by_contra h0card
        have hWempty : W = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hWempty, Finset.sum_empty, add_zero] at hEq
        exact h2b hEq
      set M : Multiset (ZMod N) :=
        Multiset.replicate (W.card - 1) 0 + Multiset.replicate 1 1 + (B \ W).val + Multiset.replicate 2 b
      have hSupp : ∀ x ∈ M, x ∈ A := by
        intro x hx
        rw [hA_eq]
        simp only [M, Multiset.mem_add, Finset.mem_val] at hx
        rcases hx with ((hx0 | hx1) | hxBW) | hxb
        · rw [(Multiset.mem_replicate.mp hx0).2]; exact Finset.mem_insert_self 0 _
        · rw [(Multiset.mem_replicate.mp hx1).2]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 B)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.sdiff_subset hxBW))
        · rw [(Multiset.mem_replicate.mp hxb).2]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbB)
      have hW_le_B : W.card ≤ B.card := Finset.card_le_card hWB
      have hMcard : M.card = n := by
        simp only [M, Multiset.card_add, Multiset.card_replicate, ← Finset.card_def,
          Finset.card_sdiff_of_subset hWB]
        have hAcard : A.card = n := hValid.1
        omega
      have hMsum : M.sum = ∑ x ∈ A, x := by
        simp only [M, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add,
          mul_one, Nat.cast_ofNat, Nat.cast_one]
        have hval : (B \ W).val.sum = ∑ x ∈ B \ W, x := by
          rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
        rw [hval]
        have hBW_split : (∑ x ∈ B \ W, x) + (∑ x ∈ W, x) = ∑ x ∈ B, x := Finset.sum_sdiff hWB
        rw [add_zero] at hEq
        rw [hEq, hAsum]
        linear_combination hBW_split
      have hMA : M = A.val := hValid.2 M hSupp hMcard hMsum
      have hbBW : b ∈ B \ W := Finset.mem_sdiff.mpr ⟨hbB, hbW⟩
      have hcntA : A.val.count b = 1 := Multiset.count_eq_one_of_mem A.nodup (by
        change b ∈ A; rw [hA_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbB))
      have hcntBW : (B \ W).val.count b = 1 := Multiset.count_eq_one_of_mem (B \ W).nodup hbBW
      have hb_ne0 : b ≠ 0 := fun h => h0B (Eq.subst (motive := fun z => z ∈ B) h hbB)
      have hb_ne1 : b ≠ 1 := fun h => h1B (Eq.subst (motive := fun z => z ∈ B) h hbB)
      have hcntM : M.count b = 3 := by
        simp only [M, Multiset.count_add, Multiset.count_replicate, hcntBW]
        simp [hb_ne0.symm, hb_ne1.symm]
      have hEqCnt : M.count b = A.val.count b := congrArg (fun S => S.count b) hMA
      omega
    · -- Subcase `δ = 1`
      set M : Multiset (ZMod N) :=
        Multiset.replicate W.card 0 + (B \ W).val + Multiset.replicate 2 b
      have hSupp : ∀ x ∈ M, x ∈ A := by
        intro x hx
        rw [hA_eq]
        simp only [M, Multiset.mem_add, Finset.mem_val] at hx
        rcases hx with (hx0 | hxBW) | hxb
        · rw [(Multiset.mem_replicate.mp hx0).2]; exact Finset.mem_insert_self 0 _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.sdiff_subset hxBW))
        · rw [(Multiset.mem_replicate.mp hxb).2]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbB)
      have hW_le_B : W.card ≤ B.card := Finset.card_le_card hWB
      have hMcard : M.card = n := by
        simp only [M, Multiset.card_add, Multiset.card_replicate, ← Finset.card_def,
          Finset.card_sdiff_of_subset hWB]
        have hAcard : A.card = n := hValid.1
        omega
      have hMsum : M.sum = ∑ x ∈ A, x := by
        simp only [M, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_zero, zero_add,
          Nat.cast_ofNat]
        have hval : (B \ W).val.sum = ∑ x ∈ B \ W, x := by
          rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
        rw [hval]
        have hBW_split : (∑ x ∈ B \ W, x) + (∑ x ∈ W, x) = ∑ x ∈ B, x := Finset.sum_sdiff hWB
        rw [hEq, hAsum]
        linear_combination hBW_split
      have hMA : M = A.val := hValid.2 M hSupp hMcard hMsum
      have hbBW : b ∈ B \ W := Finset.mem_sdiff.mpr ⟨hbB, hbW⟩
      have hcntA : A.val.count b = 1 := Multiset.count_eq_one_of_mem A.nodup (by
        change b ∈ A; rw [hA_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbB))
      have hcntBW : (B \ W).val.count b = 1 := Multiset.count_eq_one_of_mem (B \ W).nodup hbBW
      have hb_ne0 : b ≠ 0 := fun h => h0B (Eq.subst (motive := fun z => z ∈ B) h hbB)
      have hcntM : M.count b = 3 := by
        simp only [M, Multiset.count_add, Multiset.count_replicate, hcntBW]
        simp [hb_ne0.symm]
      have hEqCnt : M.count b = A.val.count b := congrArg (fun S => S.count b) hMA
      omega

end HelperLemmas

/-- Main Tier-1 Theorem: Unit-Branch Forbidden Interval Law & Universal `2b` Exclusion Law. -/
theorem unit_branch_forbidden_interval_and_double_exclusion
    (N n : ℕ) [NeZero N] (hn : 4 ≤ n) (A : Finset (ZMod N))
    (hValid : ValidFonSet N n A)
    (h0 : (0 : ZMod N) ∈ A) (h1 : (1 : ZMod N) ∈ A) (h01 : (0 : ZMod N) ≠ 1) :
    let B := (A.erase 0).erase 1
    (∀ U ⊆ B, ∀ V ⊆ B, U ≠ V → U.card ≤ V.card →
      ∀ c : ℤ, -1 ≤ c → c ≤ (V.card : ℤ) - (U.card : ℤ) + 1 →
        (∑ x ∈ V, x) - (∑ x ∈ U, x) ≠ (c : ZMod N)) ∧
    (∀ b ∈ B, (2 : ZMod N) * b ≠ 0 →
      ∀ W ⊆ B, ∀ δ : ZMod N, (δ = 0 ∨ δ = 1) →
        (2 : ZMod N) * b ≠ (∑ x ∈ W, x) + δ) := by
  have _ := hn
  exact ⟨L3_forbidden_interval N n A hValid h0 h1 h01,
         L5_double_b_exclusion N n A hValid h0 h1 h01⟩

/-- Adversarial Mutant Refutation (`M1_widen_upper_endpoint_by_one`):
    Proves in-kernel via `A = {0, 1, 3, 7} ⊆ ZMod 12` (`ValidFonSet 12 4 A`) that widening
    `c ≤ V.card - U.card + 1` to `c ≤ V.card - U.card + 2` makes the theorem FALSE! -/
theorem mutant_M1_widened_upper_endpoint_is_false :
    ¬ (∀ (N n : ℕ) [NeZero N], 4 ≤ n → ∀ (A : Finset (ZMod N)),
        ValidFonSet N n A → (0 : ZMod N) ∈ A → (1 : ZMod N) ∈ A → (0 : ZMod N) ≠ 1 →
        let B := (A.erase 0).erase 1
        ∀ U ⊆ B, ∀ V ⊆ B, U ≠ V → U.card ≤ V.card →
          ∀ c : ℤ, -1 ≤ c → c ≤ (V.card : ℤ) - (U.card : ℤ) + 2 →
             (∑ x ∈ V, x) - (∑ x ∈ U, x) ≠ (c : ZMod N)) := by
  intro hMut
  let A4 : Finset (ZMod 12) := {0, 1, 3, 7}
  have hVal4 : ValidFonSet 12 4 A4 := by
    refine ⟨by decide, ?_⟩
    intro M hSupp hCard hSum
    obtain ⟨x0, x1, x2, x3, rfl⟩ : ∃ a b c d, M = {a, b, c, d} := by
      rcases M with ⟨l⟩
      have hl : l.length = 4 := hCard
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hl
      exact ⟨a, b, c, d, rfl⟩
    have hx0 : x0 ∈ A4 := hSupp x0 (by simp)
    have hx1 : x1 ∈ A4 := hSupp x1 (by simp)
    have hx2 : x2 ∈ A4 := hSupp x2 (by simp)
    have hx3 : x3 ∈ A4 := hSupp x3 (by simp)
    revert hSum
    fin_cases hx0 <;> fin_cases hx1 <;> fin_cases hx2 <;> fin_cases hx3 <;> decide
  let B4 : Finset (ZMod 12) := (A4.erase 0).erase 1
  have hFalse := @hMut 12 4 ⟨by decide⟩ (by decide) A4 hVal4
    (by decide) (by decide) (by decide)
    ∅ (Finset.empty_subset B4) ({3} : Finset (ZMod 12)) (by decide)
    (by decide) (by decide) 3 (by decide) (by decide)
  exact hFalse (by decide)

#print axioms unit_branch_forbidden_interval_and_double_exclusion
#print axioms mutant_M1_widened_upper_endpoint_is_false
