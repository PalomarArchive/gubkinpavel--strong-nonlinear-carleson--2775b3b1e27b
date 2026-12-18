module

public import StrongCarleson.SelectionInvariants

/-!
# The selection process of Lemma 6.4: operations

Lemma 6.4 of the manuscript, paragraph "Counting the list", case (II). The operations of step
`n` are the gaps filled by the merging and the intervals `(σ - 2kD, σ + 6kD)` around the selected
cuts. Each operation has length at most `12 * k * 2 ^ n`, there are at most twice as many
operations as selections (only singleton insertions create intervals, so the mergers are at most
as many as the selections), and every candidate of step `n` lies in an operation of some step
`i ≤ n`.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

variable {k : ℕ} {II : Bool} {c : ℕ → Finset ℕ} {n : ℕ}

theorem mem_selOpsL {o : ℕ × ℕ} :
    o ∈ selOpsL k II c n ↔
      o ∈ selMergeOps (4 * selR k n) (selSortL (selStateL k II c n)) ∨
        ∃ σ ∈ selSelL k II c n, (σ - selR k n, σ + 3 * selR k n) = o := by
  simp [selOpsL]

/-- Item 9: an operation of step `n` has length at most `12 * k * 2 ^ n`. -/
theorem selOps_length_le {o : ℕ × ℕ} (ho : o ∈ selOps k II c n) :
    o.2 ≤ o.1 + 12 * k * 2 ^ n := by
  have h6 : 6 * selR k n = 12 * k * 2 ^ n := by unfold selR; ring
  rw [← h6]
  rcases mem_selOpsL.mp (List.mem_toFinset.mp ho) with h | ⟨σ, _, rfl⟩
  · have := (mem_selMergeOps _ _ o h).1
    omega
  · simp only
    omega

/-- The number of mergers up to step `n` plus the number of intervals of `S_n` is at most the
number of selections: only singleton insertions create intervals. -/
theorem sum_selMergeOps_add_length_le (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n,
        (selMergeOps (4 * selR k i) (selSortL (selStateL k II c i))).length +
      (selStateL k II c n).length ≤ ∑ i ∈ Finset.range n, (selSelL k II c i).length := by
  induction n with
  | zero => simp [selStateL]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (selMergedL k II c n).length +
        (selMergeOps (4 * selR k n) (selSortL (selStateL k II c n))).length =
        (selSortL (selStateL k II c n)).length := length_selMergeL_add _ _
    have h2 := (selSortL_perm (selStateL k II c n)).length_eq
    have h3 : (selStateL k II c (n + 1)).length ≤
        (selMergedL k II c n).length + (selSelL k II c n).length := length_selUpdate_le _ _ _
    omega

/-- Item 9: there are at most twice as many operations as selections. -/
theorem sum_card_selOps_le (hk : 1 ≤ k) (II : Bool) (c : ℕ → Finset ℕ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (selOps k II c i).card ≤
      2 * ∑ i ∈ Finset.range (m + 1), (selSel k II c i).card := by
  have h1 := sum_selMergeOps_add_length_le k II c (m + 1)
  have h2 : ∑ i ∈ Finset.range (m + 1), (selOps k II c i).card ≤
      ∑ i ∈ Finset.range (m + 1),
        ((selMergeOps (4 * selR k i) (selSortL (selStateL k II c i))).length +
          (selSelL k II c i).length) :=
    Finset.sum_le_sum fun i _ => by
      refine le_trans (List.toFinset_card_le _) ?_
      simp [selOpsL]
  rw [Finset.sum_add_distrib] at h2
  have h3 : ∑ i ∈ Finset.range (m + 1), (selSel k II c i).card =
      ∑ i ∈ Finset.range (m + 1), (selSelL k II c i).length :=
    Finset.sum_congr rfl fun i _ => card_selSel hk II c i
  omega

/-- If covered cuts of `S_n` lie in earlier operations, then covered cuts of `Mg_n` lie in
operations of steps `i ≤ n`. -/
theorem selCov_selMergedL_ops_of (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ)
    (hS : ∀ j, SelCov (selStateL k II c n) j →
      ∃ i < n, ∃ o ∈ selOpsL k II c i, o.1 ≤ j ∧ j ≤ o.2)
    {j : ℕ} (hj : SelCov (selMergedL k II c n) j) :
    ∃ i ≤ n, ∃ o ∈ selOpsL k II c i, o.1 ≤ j ∧ j ≤ o.2 := by
  rcases selCov_selMergeL_cases _ _ hj with h | ⟨o, ho, ho1, ho2⟩
  · obtain ⟨i, hi, o, ho, h1, h2⟩ := hS j (selCov_selSortL.mp h)
    exact ⟨i, hi.le, o, ho, h1, h2⟩
  · exact ⟨n, le_rfl, o, mem_selOpsL.mpr (Or.inl ho), ho1, ho2⟩

/-- A covered cut of `S_n` lies in an operation of an earlier step: the operation that first
covered it. -/
theorem selCov_selStateL_ops (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) :
    ∀ n j, SelCov (selStateL k II c n) j →
      ∃ i < n, ∃ o ∈ selOpsL k II c i, o.1 ≤ j ∧ j ≤ o.2 := by
  intro n
  induction n with
  | zero =>
    rintro j ⟨p, hp, -⟩
    simp [selStateL] at hp
  | succ n ih =>
    intro j hj
    rw [selStateL_succ] at hj
    rcases selCov_selUpdate_cases hj with h | ⟨σ, hσ, h1, h2⟩
    · obtain ⟨i, hi, o, ho, h1, h2⟩ := selCov_selMergedL_ops_of k II c n ih h
      exact ⟨i, Nat.lt_succ_of_le hi, o, ho, h1, h2⟩
    · exact ⟨n, Nat.lt_succ_self n, _, mem_selOpsL.mpr (Or.inr ⟨σ, hσ, rfl⟩),
        by simp only; omega, by simp only; omega⟩

/-- A covered cut of `Mg_n` lies in an operation of a step `i ≤ n`. -/
theorem selCov_selMergedL_ops (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) {j : ℕ}
    (hj : SelCov (selMergedL k II c n) j) :
    ∃ i ≤ n, ∃ o ∈ selOpsL k II c i, o.1 ≤ j ∧ j ≤ o.2 :=
  selCov_selMergedL_ops_of k II c n (selCov_selStateL_ops k II c n) hj

/-- Item 9. Lemma 6.4, "Counting the list", case (II): every candidate of step `n` lies in an
operation of some step `i ≤ n`: the operation that first covered it, or a selection of step `n`
within `6 * k * 2 ^ n`. -/
theorem exists_selOps_covering (k : ℕ) (c : ℕ → Finset ℕ) {n j : ℕ} (hj : j ∈ c n) :
    ∃ i ≤ n, ∃ o ∈ selOps k true c i, o.1 ≤ j ∧ j ≤ o.2 := by
  by_cases hcov : SelCov (selMergedL k true c n) j
  · obtain ⟨i, hi, o, ho, h1, h2⟩ := selCov_selMergedL_ops k true c n hcov
    exact ⟨i, hi, o, List.mem_toFinset.mpr ho, h1, h2⟩
  · have hfar : ∀ p ∈ selMergedOf k n (selStateL k true c n),
        j + (if true then 0 else selR k n) < p.1 ∨ p.2 + (if true then 0 else selR k n) < j := by
      intro p hp
      have : ¬ (p.1 ≤ j ∧ j ≤ p.2) := fun h => hcov ⟨p, hp, h⟩
      simp only [ite_true]
      omega
    obtain ⟨σ, hσ, h1, h2⟩ := exists_selSelOf_near (II := true) hj hfar
    exact ⟨n, le_rfl, _, List.mem_toFinset.mpr (mem_selOpsL.mpr (Or.inr ⟨σ, hσ, rfl⟩)),
      by simp only; omega, by simp only; omega⟩

end StrongCarleson
