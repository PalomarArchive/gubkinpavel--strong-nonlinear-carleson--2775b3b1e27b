module

public import StrongCarleson.SelectionPotential

/-!
# The selection process of Lemma 6.4: counting in case (I)

Lemma 6.4 of the manuscript, paragraph "Counting the list", case (I). In this case the endpoints
of all intervals are cuts selected earlier, and every covered cut of `Mg_n` is within
`4 * k * 2 ^ n` of an earlier selection. Hence every candidate of step `n` is within
`6 * k * 2 ^ n` of a cut selected by that step (`exists_selSel_near_caseI`), and a list of
candidates separated by more than `12 * k * max (2 ^ n) (2 ^ n')` is no longer than the total
number of selections (`card_le_sum_card_selSel_caseI`).
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

variable {k : ℕ} {c : ℕ → Finset ℕ} {n N : ℕ}

/-- In case (I) the endpoints of all intervals are cuts selected earlier. -/
theorem selStateL_endpoints_caseI (hk : 1 ≤ k) (c : ℕ → Finset ℕ) :
    ∀ n, ∀ p ∈ selStateL k false c n,
      (∃ i < n, p.1 ∈ selSelL k false c i) ∧ ∃ i < n, p.2 ∈ selSelL k false c i := by
  intro n
  induction n with
  | zero => simp [selStateL]
  | succ n ih =>
    intro p hp
    rw [selStateL_succ_caseI hk, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨⟨y, hy, hy1⟩, ⟨z, hz, hz2⟩⟩ := selMergedL_endpoints hp
      obtain ⟨i, hi, h1⟩ := (ih y hy).1
      obtain ⟨i', hi', h2⟩ := (ih z hz).2
      exact ⟨⟨i, Nat.lt_succ_of_lt hi, hy1 ▸ h1⟩, ⟨i', Nat.lt_succ_of_lt hi', hz2 ▸ h2⟩⟩
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hp
      exact ⟨⟨n, Nat.lt_succ_self n, hσ⟩, ⟨n, Nat.lt_succ_self n, hσ⟩⟩

/-- Case (I): if covered cuts of `S_n` are within `2kD` of an earlier selection, then covered
cuts of `Mg_n` are within `4kD` of an earlier selection, since each filled gap is shorter than
`8kD` and has selected endpoints. -/
theorem selCov_selMergedL_caseI_of (hk : 1 ≤ k) (c : ℕ → Finset ℕ) (n : ℕ)
    (hS : ∀ j, SelCov (selStateL k false c n) j →
      ∃ i < n, ∃ σ ∈ selSelL k false c i, j ≤ σ + selR k n ∧ σ ≤ j + selR k n)
    {j : ℕ} (hj : SelCov (selMergedL k false c n) j) :
    ∃ i < n, ∃ σ ∈ selSelL k false c i, j ≤ σ + 2 * selR k n ∧ σ ≤ j + 2 * selR k n := by
  rcases selCov_selMergeL_cases _ _ hj with h | ⟨o, ho, ho1, ho2⟩
  · obtain ⟨i, hi, σ, hσ, h1, h2⟩ := hS j (selCov_selSortL.mp h)
    exact ⟨i, hi, σ, hσ, by omega, by omega⟩
  · obtain ⟨hlen, ⟨p, hp, hp2⟩, ⟨q, hq, hq1⟩⟩ := mem_selMergeOps _ _ o ho
    by_cases hmid : j ≤ o.1 + 2 * selR k n
    · obtain ⟨i, hi, h1⟩ := (selStateL_endpoints_caseI hk c n p (mem_selSortL.mp hp)).2
      exact ⟨i, hi, o.1, hp2 ▸ h1, hmid, by omega⟩
    · obtain ⟨i, hi, h1⟩ := (selStateL_endpoints_caseI hk c n q (mem_selSortL.mp hq)).1
      exact ⟨i, hi, o.2, hq1 ▸ h1, by omega, by omega⟩

/-- Case (I): a covered cut of `S_n` is within `k * 2 ^ n` of an earlier selection. -/
theorem selCov_selStateL_caseI (hk : 1 ≤ k) (c : ℕ → Finset ℕ) :
    ∀ n j, SelCov (selStateL k false c n) j →
      ∃ i < n, ∃ σ ∈ selSelL k false c i, j ≤ σ + selR k n ∧ σ ≤ j + selR k n := by
  intro n
  induction n with
  | zero =>
    rintro j ⟨p, hp, -⟩
    simp [selStateL] at hp
  | succ n ih =>
    rintro j ⟨p, hp, hp1, hp2⟩
    rw [selStateL_succ_caseI hk, List.mem_append] at hp
    rw [selR_succ]
    rcases hp with hp | hp
    · obtain ⟨i, hi, σ, hσ, h1, h2⟩ := selCov_selMergedL_caseI_of hk c n ih ⟨p, hp, hp1, hp2⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, σ, hσ, h1, h2⟩
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hp
      simp only at hp1 hp2
      exact ⟨n, Nat.lt_succ_self n, σ, hσ, by omega, by omega⟩

/-- Case (I): a covered cut of `Mg_n` is within `4 * k * 2 ^ n` of an earlier selection
(Lemma 6.4, "Counting the list"). -/
theorem selCov_selMergedL_caseI (hk : 1 ≤ k) (c : ℕ → Finset ℕ) (n : ℕ) {j : ℕ}
    (hj : SelCov (selMergedL k false c n) j) :
    ∃ i < n, ∃ σ ∈ selSelL k false c i, j ≤ σ + 2 * selR k n ∧ σ ≤ j + 2 * selR k n :=
  selCov_selMergedL_caseI_of hk c n (selCov_selStateL_caseI hk c n) hj

/-- Item 7. Lemma 6.4, "Counting the list", case (I): every candidate of step `n` is within
`6 * k * 2 ^ n` of a cut selected at some step `i ≤ n`. -/
theorem exists_selSel_near_caseI (hk : 1 ≤ k) (c : ℕ → Finset ℕ) {n j : ℕ} (hj : j ∈ c n) :
    ∃ i ≤ n, ∃ σ ∈ selSel k false c i, j ≤ σ + 6 * k * 2 ^ n ∧ σ ≤ j + 6 * k * 2 ^ n := by
  rw [← three_selR]
  by_cases hcov : SelCov (selMergedL k false c n) j
  · obtain ⟨i, hi, σ, hσ, h1, h2⟩ := selCov_selMergedL_caseI hk c n hcov
    exact ⟨i, hi.le, σ, List.mem_toFinset.mpr hσ, by omega, by omega⟩
  · by_cases hfar : ∀ p ∈ selMergedL k false c n, j + selR k n < p.1 ∨ p.2 + selR k n < j
    · obtain ⟨σ, hσ, h1, h2⟩ := exists_selSelOf_near (II := false) (S := selStateL k false c n)
        hj (fun p hp => by simpa using hfar p hp)
      exact ⟨n, le_rfl, σ, List.mem_toFinset.mpr hσ, h2, by omega⟩
    · push Not at hfar
      obtain ⟨p, hp, hp1, hp2⟩ := hfar
      have hnc : ¬ (p.1 ≤ j ∧ j ≤ p.2) := fun h => hcov ⟨p, hp, h⟩
      obtain ⟨⟨y, hy, hy1⟩, ⟨z, hz, hz2⟩⟩ := selMergedL_endpoints hp
      by_cases hl : j < p.1
      · obtain ⟨i, hi, h1⟩ := (selStateL_endpoints_caseI hk c n y hy).1
        exact ⟨i, hi.le, p.1, List.mem_toFinset.mpr (hy1 ▸ h1), by omega, by omega⟩
      · obtain ⟨i, hi, h1⟩ := (selStateL_endpoints_caseI hk c n z hz).2
        exact ⟨i, hi.le, p.2, List.mem_toFinset.mpr (hz2 ▸ h1), by omega, by omega⟩

/-- Item 8. Lemma 6.4, "Counting the list", case (I): a list of pairs (candidate cut, step)
whose cuts are separated by more than `12 * k * max (2 ^ n) (2 ^ n')` has at most as many
members as there are selections up to step `m`. -/
theorem card_le_sum_card_selSel_caseI (hk : 1 ≤ k) (c : ℕ → Finset ℕ) {m : ℕ}
    (L : Finset (ℕ × ℕ)) (hL : ∀ x ∈ L, x.2 ≤ m ∧ x.1 ∈ c x.2)
    (hsep : ∀ x ∈ L, ∀ y ∈ L, x ≠ y →
      x.1 + 12 * k * max (2 ^ x.2) (2 ^ y.2) < y.1 ∨
        y.1 + 12 * k * max (2 ^ x.2) (2 ^ y.2) < x.1) :
    L.card ≤ ∑ i ∈ Finset.range (m + 1), (selSel k false c i).card := by
  have hex : ∀ x ∈ L, ∃ σ, (∃ i ≤ x.2, σ ∈ selSel k false c i) ∧
      x.1 ≤ σ + 6 * k * 2 ^ x.2 ∧ σ ≤ x.1 + 6 * k * 2 ^ x.2 := by
    intro x hx
    obtain ⟨i, hi, σ, hσ, h1, h2⟩ := exists_selSel_near_caseI hk c (hL x hx).2
    exact ⟨σ, ⟨i, hi, hσ⟩, h1, h2⟩
  choose! f hf using hex
  refine le_trans (Finset.card_le_card_of_injOn f ?_ ?_)
    (Finset.card_biUnion_le (s := Finset.range (m + 1)) (t := fun i => selSel k false c i))
  · intro x hx
    obtain ⟨i, hi, hσ⟩ := (hf x hx).1
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_range.mpr (by have := (hL x hx).1; omega), hσ⟩)
  · intro x hx y hy hxy
    by_contra hne
    have hx' := (hf x hx).2
    have hy' := (hf y hy).2
    have hs := hsep x hx y hy hne
    rw [hxy] at hx'
    have hA : 6 * k * 2 ^ x.2 ≤ 6 * k * max (2 ^ x.2) (2 ^ y.2) :=
      Nat.mul_le_mul_left _ (le_max_left _ _)
    have hB : 6 * k * 2 ^ y.2 ≤ 6 * k * max (2 ^ x.2) (2 ^ y.2) :=
      Nat.mul_le_mul_left _ (le_max_right _ _)
    have hM : 12 * k * max (2 ^ x.2) (2 ^ y.2) =
        6 * k * max (2 ^ x.2) (2 ^ y.2) + 6 * k * max (2 ^ x.2) (2 ^ y.2) := by ring
    omega

end StrongCarleson
