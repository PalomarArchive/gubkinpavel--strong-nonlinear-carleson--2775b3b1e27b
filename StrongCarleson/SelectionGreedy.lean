module

public import StrongCarleson.SelectionMerge

/-!
# The selection process of Lemma 6.4: considered candidates and the greedy choice

Properties of `selConsidered` and `selGreedy` (Lemma 6.4 of the manuscript, paragraph
"Selection"): the selected cuts form a sublist of the considered ones, consecutive selected cuts
differ by more than `W`, and every considered cut lies in `[σ, σ + W]` for a selected `σ`
(maximality). The structure `SelUpd` collects the hypotheses under which the update is analysed.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

variable {W r : ℕ}

/-- Two distinct members of a pairwise related list are related in one of the two orders. -/
theorem selPairwise_or {α : Type*} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) : R x y ∨ R y x := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact Or.inl (h1 y hy')
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr (h1 x hx')
      · exact ih h2 hx' hy'

/-! ### Greedy choice -/

theorem selGreedyAux_sublist (W : ℕ) :
    ∀ (l : List ℕ) (x : ℕ), (selGreedyAux W x l).Sublist l
  | [], x => by simp [selGreedyAux]
  | j :: l, x => by
    simp only [selGreedyAux]
    split_ifs
    · exact (selGreedyAux_sublist W l j).cons_cons j
    · exact (selGreedyAux_sublist W l x).cons j

theorem selGreedy_sublist (W : ℕ) : ∀ l : List ℕ, (selGreedy W l).Sublist l
  | [] => by simp [selGreedy]
  | j :: l => (selGreedyAux_sublist W l j).cons_cons j

theorem lt_of_mem_selGreedyAux (W : ℕ) :
    ∀ (l : List ℕ) (x y : ℕ), y ∈ selGreedyAux W x l → x + W < y
  | [], x, y, h => by simp [selGreedyAux] at h
  | j :: l, x, y, h => by
    simp only [selGreedyAux] at h
    split_ifs at h with hc
    · rcases List.mem_cons.mp h with rfl | h
      · exact hc
      · have := lt_of_mem_selGreedyAux W l j y h
        omega
    · exact lt_of_mem_selGreedyAux W l x y h

theorem selGreedyAux_pairwise (W : ℕ) :
    ∀ (l : List ℕ) (x : ℕ), (selGreedyAux W x l).Pairwise (fun a b => a + W < b)
  | [], x => by simp [selGreedyAux]
  | j :: l, x => by
    simp only [selGreedyAux]
    split_ifs
    · exact List.pairwise_cons.mpr
        ⟨fun y hy => lt_of_mem_selGreedyAux W l j y hy, selGreedyAux_pairwise W l j⟩
    · exact selGreedyAux_pairwise W l x

/-- Selected cuts are pairwise more than `W` apart. -/
theorem selGreedy_pairwise (W : ℕ) :
    ∀ l : List ℕ, (selGreedy W l).Pairwise (fun a b => a + W < b)
  | [] => by simp [selGreedy]
  | j :: l => List.pairwise_cons.mpr
      ⟨fun y hy => lt_of_mem_selGreedyAux W l j y hy, selGreedyAux_pairwise W l j⟩

theorem selGreedyAux_max (W : ℕ) :
    ∀ (l : List ℕ) (x : ℕ), (x :: l).Pairwise (· ≤ ·) →
      ∀ j ∈ l, ∃ σ ∈ x :: selGreedyAux W x l, σ ≤ j ∧ j ≤ σ + W
  | [], x, _, j, hj => by simp at hj
  | j0 :: l, x, hs, j, hj => by
    obtain ⟨hx, hs'⟩ := List.pairwise_cons.mp hs
    obtain ⟨hj0, hl⟩ := List.pairwise_cons.mp hs'
    simp only [selGreedyAux]
    split_ifs with hc
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨j, by simp, le_rfl, Nat.le_add_right _ _⟩
      · obtain ⟨σ, hσ, h1, h2⟩ := selGreedyAux_max W l j0 hs' j hj
        exact ⟨σ, List.mem_cons_of_mem _ hσ, h1, h2⟩
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨x, by simp, hx j (by simp), by omega⟩
      · exact selGreedyAux_max W l x
          (List.pairwise_cons.mpr ⟨fun y hy => hx y (List.mem_cons_of_mem _ hy), hl⟩) j hj

/-- Maximality of the greedy choice: every cut of an increasing list lies in `[σ, σ + W]` for
some selected `σ`. -/
theorem selGreedy_max (W : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    ∀ j ∈ l, ∃ σ ∈ selGreedy W l, σ ≤ j ∧ j ≤ σ + W := by
  cases l with
  | nil => simp
  | cons j0 l =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨j, by simp [selGreedy], le_rfl, Nat.le_add_right _ _⟩
    · exact selGreedyAux_max W l j0 hl j hj

/-! ### Considered candidates -/

theorem mem_selConsidered {r : ℕ} {Mg : List (ℕ × ℕ)} {C : Finset ℕ} {j : ℕ} :
    j ∈ selConsidered r Mg C ↔ j ∈ C ∧ ∀ p ∈ Mg, j + r < p.1 ∨ p.2 + r < j := by
  simp [selConsidered]

theorem selConsidered_pairwise (r : ℕ) (Mg : List (ℕ × ℕ)) (C : Finset ℕ) :
    (selConsidered r Mg C).Pairwise (· ≤ ·) :=
  (Finset.pairwise_sort C (· ≤ ·)).filter _

/-! ### One step -/

/-- The hypotheses on the merged family and the selected cuts under which the update is
analysed: gaps at least `4 * r`, selected cuts more than `3 * r` apart and uncovered. -/
structure SelUpd (r : ℕ) (Mg : List (ℕ × ℕ)) (sel : List ℕ) : Prop where
  good : SelGood (4 * r) Mg
  sep : sel.Pairwise (fun a b => a + 3 * r < b)
  unc : ∀ σ ∈ sel, ¬ SelCov Mg σ

theorem SelUpd.nodup {Mg : List (ℕ × ℕ)} {sel : List ℕ} (h : SelUpd r Mg sel) : sel.Nodup :=
  h.sep.imp fun hab => by omega

theorem SelUpd.apart {Mg : List (ℕ × ℕ)} {sel : List ℕ} (h : SelUpd r Mg sel) {σ τ : ℕ}
    (hσ : σ ∈ sel) (hτ : τ ∈ sel) (hne : σ ≠ τ) : σ + 3 * r < τ ∨ τ + 3 * r < σ :=
  selPairwise_or h.sep hσ hτ hne

theorem mem_selSelOf {k : ℕ} {II : Bool} {n : ℕ} {S : List (ℕ × ℕ)} {C : Finset ℕ} {σ : ℕ}
    (hσ : σ ∈ selSelOf k II n S C) :
    σ ∈ C ∧ ∀ p ∈ selMergedOf k n S,
      σ + (if II then 0 else selR k n) < p.1 ∨ p.2 + (if II then 0 else selR k n) < σ :=
  mem_selConsidered.mp ((selGreedy_sublist _ _).subset hσ)

theorem not_selCov_of_mem_selSelOf {k : ℕ} {II : Bool} {n : ℕ} {S : List (ℕ × ℕ)}
    {C : Finset ℕ} {σ : ℕ} (hσ : σ ∈ selSelOf k II n S C) : ¬ SelCov (selMergedOf k n S) σ := by
  rintro ⟨p, hp, h1, h2⟩
  have := (mem_selSelOf hσ).2 p hp
  omega

/-- The merged family is increasing with gaps at least `8 * k * 2 ^ n`. -/
theorem selGood_selMergedOf {k n g : ℕ} {S : List (ℕ × ℕ)} (hS : SelSep g S) (hg : 1 ≤ g) :
    SelGood (4 * selR k n) (selMergedOf k n S) :=
  selGood_selMergeL _ (selGood_selSortL hS hg)

/-- The merged family and the selected cuts of a step satisfy the hypotheses of the update. -/
theorem selUpd_step {k n g : ℕ} (II : Bool) {S : List (ℕ × ℕ)} (C : Finset ℕ)
    (hS : SelSep g S) (hg : 1 ≤ g) :
    SelUpd (selR k n) (selMergedOf k n S) (selSelOf k II n S C) :=
  ⟨selGood_selMergedOf hS hg, selGreedy_pairwise _ _, fun _ hσ => not_selCov_of_mem_selSelOf hσ⟩

/-- Maximality at a step: a considered candidate lies in `[σ, σ + 6kD]` for a selected `σ`. -/
theorem exists_selSelOf_near {k : ℕ} {II : Bool} {n : ℕ} {S : List (ℕ × ℕ)} {C : Finset ℕ}
    {j : ℕ} (hj : j ∈ C)
    (hfar : ∀ p ∈ selMergedOf k n S,
      j + (if II then 0 else selR k n) < p.1 ∨ p.2 + (if II then 0 else selR k n) < j) :
    ∃ σ ∈ selSelOf k II n S C, σ ≤ j ∧ j ≤ σ + 3 * selR k n :=
  selGreedy_max _ (selConsidered_pairwise _ _ _) j (mem_selConsidered.mpr ⟨hj, hfar⟩)

end StrongCarleson
