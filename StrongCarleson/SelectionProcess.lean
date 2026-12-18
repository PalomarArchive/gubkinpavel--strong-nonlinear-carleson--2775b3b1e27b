module

public import Mathlib

/-!
# The selection process of Lemma 6.4: definitions

Lemma 6.4 of the manuscript (paragraph "Selection" of its proof) maintains a finite family of
pairwise disjoint closed intervals `[s,t] ⊆ ℕ` of cuts. This file defines the deterministic
process. A family is a `List (ℕ × ℕ)`; the pair `(s,t)` stands for `[s,t]`.

Step `n` has resolution `D = 2 ^ n` and radius `selR k n = 2 * k * D`:

* *merging* (`selMergeL`): the family is sorted by left endpoints and every maximal run of
  neighbouring intervals with gaps `< 8 * k * D` is merged into one interval;
* *considered candidates* (`selConsidered`): in case (I) (`II = false`) the candidates farther
  than `2 * k * D` from all merged intervals, in case (II) (`II = true`) all uncovered candidates;
* *greedy choice* (`selGreedy`): in increasing order, a considered cut is selected when it exceeds
  the last selected cut by more than `6 * k * D`;
* *update* (`selUpdate`): a selected cut within `2 * k * D` of a merged interval becomes its new
  endpoint on that side, the other selected cuts form singletons.

The `Finset`-valued functions `selState`, `selMerged`, `selSel`, `selOps` are the interface used
by the probabilistic part of the proof.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

/-! ### Families of intervals -/

/-- The cut `j` is covered by the family `l` of closed intervals. -/
def SelCov (l : List (ℕ × ℕ)) (j : ℕ) : Prop := ∃ p ∈ l, p.1 ≤ j ∧ j ≤ p.2

/-- A family of intervals listed in increasing order with all gaps at least `g`. -/
def SelGood (g : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  l.Pairwise (fun p q => p.2 + g ≤ q.1) ∧ ∀ p ∈ l, p.1 ≤ p.2

/-- A family of intervals, in any order, with all gaps at least `g`. -/
def SelSep (g : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  l.Pairwise (fun p q => p.2 + g ≤ q.1 ∨ q.2 + g ≤ p.1) ∧ ∀ p ∈ l, p.1 ≤ p.2

/-! ### Merging -/

/-- Put the interval `p` in front of an already merged family, merging it with the first
interval if the gap is less than `G`. -/
def selMergeStep (G : ℕ) (p : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [p]
  | q :: r => if q.1 < p.2 + G then (p.1, q.2) :: r else p :: q :: r

/-- Merge every maximal run of neighbouring intervals with gaps less than `G`. -/
def selMergeL (G : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.foldr (selMergeStep G) []

/-- The gaps `(t, s')` filled by `selMergeL G`: one for each pair of neighbours with gap `< G`. -/
def selMergeOps (G : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | [_] => []
  | p :: q :: l =>
    if q.1 < p.2 + G then (p.2, q.1) :: selMergeOps G (q :: l) else selMergeOps G (q :: l)

/-- Sort a family by left endpoints. -/
def selSortL (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.insertionSort (fun p q => p.1 ≤ q.1)

/-! ### Considered candidates and the greedy choice -/

/-- The candidates of `C` at distance more than `r` from every interval of `Mg`, in increasing
order. For `r = 0` these are the uncovered candidates. -/
def selConsidered (r : ℕ) (Mg : List (ℕ × ℕ)) (C : Finset ℕ) : List ℕ :=
  (C.sort (· ≤ ·)).filter (fun j => decide (∀ p ∈ Mg, j + r < p.1 ∨ p.2 + r < j))

/-- Greedy choice after the last selected cut `x`. -/
def selGreedyAux (W : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | x, j :: l => if x + W < j then j :: selGreedyAux W j l else selGreedyAux W x l

/-- Greedy choice: the first cut is selected, a later one is selected if it exceeds the last
selected cut by more than `W`. -/
def selGreedy (W : ℕ) : List ℕ → List ℕ
  | [] => []
  | j :: l => j :: selGreedyAux W j l

/-! ### Update -/

/-- The new left endpoint of `p`: the selected cut in `[p.1 - r, p.1)`, if there is one. -/
def selNewL (r : ℕ) (sel : List ℕ) (p : ℕ × ℕ) : ℕ :=
  (sel.find? (fun σ => decide (σ < p.1 ∧ p.1 ≤ σ + r))).getD p.1

/-- The new right endpoint of `p`: the selected cut in `(p.2, p.2 + r]`, if there is one. -/
def selNewR (r : ℕ) (sel : List ℕ) (p : ℕ × ℕ) : ℕ :=
  (sel.find? (fun σ => decide (p.2 < σ ∧ σ ≤ p.2 + r))).getD p.2

/-- The uncovered cut `σ` is within `r` of the interval `p`. -/
def SelNear (r σ : ℕ) (p : ℕ × ℕ) : Prop :=
  (σ < p.1 ∧ p.1 ≤ σ + r) ∨ (p.2 < σ ∧ σ ≤ p.2 + r)

instance (r σ : ℕ) (p : ℕ × ℕ) : Decidable (SelNear r σ p) := by
  unfold SelNear; infer_instance

/-- The selected cuts that are not within `r` of any interval. -/
def selSingles (r : ℕ) (Mg : List (ℕ × ℕ)) (sel : List ℕ) : List ℕ :=
  sel.filter (fun σ => decide (∀ p ∈ Mg, ¬ SelNear r σ p))

/-- The simultaneous update: endpoints move to nearby selected cuts, the other selected cuts
form singletons. -/
def selUpdate (r : ℕ) (Mg : List (ℕ × ℕ)) (sel : List ℕ) : List (ℕ × ℕ) :=
  Mg.map (fun p => (selNewL r sel p, selNewR r sel p)) ++
    (selSingles r Mg sel).map (fun σ => (σ, σ))

/-! ### The process -/

/-- The radius `2 * k * 2 ^ n` of step `n`. -/
def selR (k n : ℕ) : ℕ := 2 * k * 2 ^ n

/-- The merged family of step `n`, computed from the family `S` before the step. -/
def selMergedOf (k n : ℕ) (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  selMergeL (4 * selR k n) (selSortL S)

/-- The cuts selected at step `n` from the candidates `C`. -/
def selSelOf (k : ℕ) (II : Bool) (n : ℕ) (S : List (ℕ × ℕ)) (C : Finset ℕ) : List ℕ :=
  selGreedy (3 * selR k n) (selConsidered (if II then 0 else selR k n) (selMergedOf k n S) C)

/-- The family after step `n`. -/
def selNextOf (k : ℕ) (II : Bool) (n : ℕ) (S : List (ℕ × ℕ)) (C : Finset ℕ) : List (ℕ × ℕ) :=
  selUpdate (selR k n) (selMergedOf k n S) (selSelOf k II n S C)

/-- The family of intervals just before step `n`, as a list. -/
def selStateL (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => selNextOf k II n (selStateL k II c n) (c n)

/-- The family after the merging of step `n`, as a list in increasing order. -/
def selMergedL (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) : List (ℕ × ℕ) :=
  selMergedOf k n (selStateL k II c n)

/-- The cuts selected at step `n`, as a list in increasing order. -/
def selSelL (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) : List ℕ :=
  selSelOf k II n (selStateL k II c n) (c n)

/-- The operations of step `n`, as a list: the gaps filled by the merging and, for each
selected cut `σ`, the interval `(σ - 2kD, σ + 6kD)`. -/
def selOpsL (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) : List (ℕ × ℕ) :=
  selMergeOps (4 * selR k n) (selSortL (selStateL k II c n)) ++
    (selSelL k II c n).map (fun σ => (σ - selR k n, σ + 3 * selR k n))

/-- `S_n`: the family of intervals just before step `n` (Lemma 6.4, "Selection"). -/
def selState (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (selStateL k II c n).toFinset

/-- `Mg_n`: the family after the merging of step `n`. -/
def selMerged (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (selMergedL k II c n).toFinset

/-- `Sel_n`: the cuts selected at step `n`. -/
def selSel (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) : Finset ℕ :=
  (selSelL k II c n).toFinset

/-- The operations of step `n`: filled gaps `(t, s')` and intervals `(σ - 2kD, σ + 6kD)` around
the selected cuts (Lemma 6.4, "Counting the list", case (II)). -/
def selOps (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (selOpsL k II c n).toFinset

/-- The compensated sum `∑ (b t - a s - c0)` over the intervals `[s,t]` of a family. -/
def selPhi (a b : ℕ → ℝ) (c0 : ℝ) (S : Finset (ℕ × ℕ)) : ℝ := ∑ p ∈ S, (b p.2 - a p.1 - c0)

/-! ### Elementary identities -/

theorem selR_pos {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : 1 ≤ selR k n := by
  unfold selR
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  nlinarith

theorem four_selR (k n : ℕ) : 4 * selR k n = 8 * k * 2 ^ n := by unfold selR; ring

theorem three_selR (k n : ℕ) : 3 * selR k n = 6 * k * 2 ^ n := by unfold selR; ring

theorem selR_eq (k n : ℕ) : selR k n = k * 2 ^ (n + 1) := by unfold selR; ring

theorem selR_succ (k n : ℕ) : selR k (n + 1) = 2 * selR k n := by unfold selR; ring

theorem selR_mono (k : ℕ) {i n : ℕ} (h : i ≤ n) : selR k i ≤ selR k n := by
  unfold selR
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h)

/-- Item 1: the initial family is empty. -/
@[simp] theorem selState_zero (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) : selState k II c 0 = ∅ := by
  simp [selState, selStateL]

theorem selStateL_succ (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) :
    selStateL k II c (n + 1) =
      selUpdate (selR k n) (selMergedL k II c n) (selSelL k II c n) := rfl

/-! ### Dependence on the past -/

/-- Item 0: `S_n` depends only on the candidate sets of the steps before `n`. -/
theorem selStateL_congr {k : ℕ} {II : Bool} {c c' : ℕ → Finset ℕ} {n : ℕ}
    (h : ∀ i < n, c i = c' i) : selStateL k II c n = selStateL k II c' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [selStateL]
    rw [ih fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem selState_congr {k : ℕ} {II : Bool} {c c' : ℕ → Finset ℕ} {n : ℕ}
    (h : ∀ i < n, c i = c' i) : selState k II c n = selState k II c' n := by
  simp only [selState, selStateL_congr h]

theorem selMerged_congr {k : ℕ} {II : Bool} {c c' : ℕ → Finset ℕ} {n : ℕ}
    (h : ∀ i ≤ n, c i = c' i) : selMerged k II c n = selMerged k II c' n := by
  simp only [selMerged, selMergedL, selStateL_congr fun i hi => h i (Nat.le_of_lt hi)]

theorem selSel_congr {k : ℕ} {II : Bool} {c c' : ℕ → Finset ℕ} {n : ℕ}
    (h : ∀ i ≤ n, c i = c' i) : selSel k II c n = selSel k II c' n := by
  simp only [selSel, selSelL, selStateL_congr fun i hi => h i (Nat.le_of_lt hi), h n le_rfl]

theorem selState_succ_congr {k : ℕ} {II : Bool} {c c' : ℕ → Finset ℕ} {n : ℕ}
    (h : ∀ i ≤ n, c i = c' i) : selState k II c (n + 1) = selState k II c' (n + 1) :=
  selState_congr fun i hi => h i (Nat.le_of_lt_succ hi)

theorem selOps_congr {k : ℕ} {II : Bool} {c c' : ℕ → Finset ℕ} {n : ℕ}
    (h : ∀ i ≤ n, c i = c' i) : selOps k II c n = selOps k II c' n := by
  simp only [selOps, selOpsL, selSelL, selStateL_congr fun i hi => h i (Nat.le_of_lt hi),
    h n le_rfl]

end StrongCarleson
