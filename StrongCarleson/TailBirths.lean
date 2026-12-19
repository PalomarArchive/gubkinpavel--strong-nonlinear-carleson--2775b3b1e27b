module

public import StrongCarleson.Grouping
public import StrongCarleson.TreeCount
public import StrongCarleson.CountDefs

/-!
# Counting the births of the grouping algorithm: combinatorics

Section 11.3 of the manuscript, for the grouping algorithm of `Grouping.lean` with arbitrary
heights `ht` and parameters `σ`, `L`, `θ`, on a finite set `𝒯` of arcs.

* `grpBirths … 𝒯` is the finite set of births `(j, I)`, `I ∈ 𝒯`; `grpRootBirths … 𝒯` are the
  root births and `grpChildrenOf … 𝒯 a` the births that are children of the birth `a`;
* `grpRootList … 𝒯 x` are the root births at the arcs through `x`; these lists are
  `BranchLists` and are `Separated θ` (condition (10.2)), by (G4);
* `card_filter_grpChildrenOf_le`, `sum_len_grpChildrenOf_le`: on a branch a birth has at most
  two children, by (G5), so the lengths of the children of `(j, I)` sum to at most twice the
  measure of the arcs `Q ⊆ I` of `𝒯` with `L ≤ ht Q j`;
* `sum_len_grpBirths_le`: if the children of every birth `(j, I)` have total length at most
  `|I|/2`, the total length of all births is at most twice that of the root births (11.9).
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace StrongCarleson

variable {N : ℕ} {ht : Arc → ℕ → ℝ} {σ L θ : ℝ} {𝒯 : Finset Arc}

/-! ### The sets of births -/

/-- The births `(j, I)`: the representative `j` is born at the arc `I` of `𝒯`. -/
def grpBirths (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (𝒯 : Finset Arc) : Finset (ℕ × Arc) :=
  𝒯.biUnion fun I => (grpBirth N ht σ L θ I).image fun j => (j, I)

theorem mem_grpBirths {p : ℕ × Arc} :
    p ∈ grpBirths N ht σ L θ 𝒯 ↔ p.2 ∈ 𝒯 ∧ p.1 ∈ grpBirth N ht σ L θ p.2 := by
  obtain ⟨j, I⟩ := p
  simp only [grpBirths, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨I', hI', j', hj', rfl, rfl⟩
    exact ⟨hI', hj'⟩
  · rintro ⟨h1, h2⟩
    exact ⟨I, h1, j, h2, rfl, rfl⟩

/-- The root births: births of root representatives (rule (R1)). -/
def grpRootBirths (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (𝒯 : Finset Arc) :
    Finset (ℕ × Arc) :=
  (grpBirths N ht σ L θ 𝒯).filter fun p => grpPar N ht σ L θ p.2 p.1 = none

theorem mem_grpRootBirths {p : ℕ × Arc} : p ∈ grpRootBirths N ht σ L θ 𝒯 ↔
    (p.2 ∈ 𝒯 ∧ p.1 ∈ grpBirth N ht σ L θ p.2) ∧ grpPar N ht σ L θ p.2 p.1 = none := by
  simp only [grpRootBirths, Finset.mem_filter, mem_grpBirths]

open Classical in
/-- The births that are children of the birth `a = (j, I)`: births `(b, Q)` with `Q ⊆ I`
whose parent is `j` (rule (R3)). -/
def grpChildrenOf (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (𝒯 : Finset Arc) (a : ℕ × Arc) :
    Finset (ℕ × Arc) :=
  (grpBirths N ht σ L θ 𝒯).filter fun p => grpPar N ht σ L θ p.2 p.1 = some a.1 ∧ p.2 ≤ a.2

theorem mem_grpChildrenOf {a c : ℕ × Arc} : c ∈ grpChildrenOf N ht σ L θ 𝒯 a ↔
    (c.2 ∈ 𝒯 ∧ c.1 ∈ grpBirth N ht σ L θ c.2) ∧
      grpPar N ht σ L θ c.2 c.1 = some a.1 ∧ c.2 ≤ a.2 := by
  simp only [grpChildrenOf, Finset.mem_filter, mem_grpBirths]

theorem grpChildrenOf_subset (a : ℕ × Arc) :
    grpChildrenOf N ht σ L θ 𝒯 a ⊆ grpBirths N ht σ L θ 𝒯 :=
  fun _ hc => mem_grpBirths.mpr (mem_grpChildrenOf.mp hc).1

open Classical in
/-- The root births at the arcs containing `x`. -/
def grpRootList (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (𝒯 : Finset Arc) (x : UnitAddCircle) :
    Finset (ℕ × Arc) :=
  (grpRootBirths N ht σ L θ 𝒯).filter fun p => x ∈ p.2.set

theorem mem_grpRootList {x : UnitAddCircle} {p : ℕ × Arc} :
    p ∈ grpRootList N ht σ L θ 𝒯 x ↔ p ∈ grpRootBirths N ht σ L θ 𝒯 ∧ x ∈ p.2.set := by
  simp only [grpRootList, Finset.mem_filter]

/-! ### Root births -/

/-- The lists of root births are lists of pairs along the branches. -/
theorem branchLists_grpRootList {n₁ : ℕ} (h𝒯 : ∀ J ∈ 𝒯, J.gen ≤ n₁) :
    BranchLists N n₁ (grpRootList N ht σ L θ 𝒯) where
  mem := by
    intro x p hp
    obtain ⟨hp, hx⟩ := mem_grpRootList.mp hp
    obtain ⟨⟨h1, h2⟩, -⟩ := mem_grpRootBirths.mp hp
    exact ⟨hx, h𝒯 _ h1, (mem_grpBirth.mp h2).1⟩
  const := by
    classical
    intro x y hxy
    unfold grpRootList
    refine Finset.filter_congr fun p hp => ?_
    have hg : p.2.gen ≤ n₁ := h𝒯 _ (mem_grpRootBirths.mp hp).1.1
    rw [Arc.mem_set_iff_arcOf, Arc.mem_set_iff_arcOf, arcOf_eq_of_le hg hxy]

/-- (G4) on a branch: the root births at the arcs through a point satisfy (10.2). -/
theorem separated_grpRootList : Separated θ (grpRootList N ht σ L θ 𝒯) := by
  intro x p hp p' hp' hne
  obtain ⟨hp, hx⟩ := mem_grpRootList.mp hp
  obtain ⟨hp', hx'⟩ := mem_grpRootList.mp hp'
  obtain ⟨⟨-, hb⟩, hpar⟩ := mem_grpRootBirths.mp hp
  obtain ⟨⟨-, hb'⟩, hpar'⟩ := mem_grpRootBirths.mp hp'
  have hne' : p.2 ≠ p'.2 ∨ p.1 ≠ p'.1 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hne (Prod.ext hcon.2 hcon.1)
  rcases Arc.le_or_le_of_mem hx hx' with hle | hle
  · have h := grpBirth_root_sep hle hb hpar hb' hpar' hne'
    rwa [max_eq_left (pow_le_pow_right₀ one_le_two (Arc.gen_le_of_le hle))]
  · have h := grpBirth_root_sep hle hb' hpar' hb hpar (hne'.imp Ne.symm Ne.symm)
    rwa [max_eq_right (pow_le_pow_right₀ one_le_two (Arc.gen_le_of_le hle)), abs_sub_comm]

/-- The integrated count of the root births is the sum of the lengths of their arcs. -/
theorem lintegral_card_grpRootList :
    ∫⁻ x, ((grpRootList N ht σ L θ 𝒯 x).card : ℝ≥0∞) ∂mT =
      ∑ p ∈ grpRootBirths N ht σ L θ 𝒯, ENNReal.ofReal p.2.len := by
  classical
  exact lintegral_card_filter_arc _

/-! ### Children -/

/-- (G5) on a branch: a birth has at most two children at the arcs through a point, one on
each side. -/
theorem card_filter_grpChildrenOf_le (a : ℕ × Arc) (x : UnitAddCircle)
    [DecidablePred fun c : ℕ × Arc => x ∈ c.2.set] :
    ((grpChildrenOf N ht σ L θ 𝒯 a).filter fun c => x ∈ c.2.set).card ≤ 2 := by
  have h := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset Bool))
    (s := (grpChildrenOf N ht σ L θ 𝒯 a).filter fun c => x ∈ c.2.set)
    (fun c => decide (a.1 < c.1)) (fun _ _ => Finset.mem_univ _) ?_
  · simpa using h
  intro c hc c' hc' hcc
  obtain ⟨hc, hx⟩ := Finset.mem_filter.mp hc
  obtain ⟨hc', hx'⟩ := Finset.mem_filter.mp hc'
  obtain ⟨⟨-, hb⟩, hpar, -⟩ := mem_grpChildrenOf.mp hc
  obtain ⟨⟨-, hb'⟩, hpar', -⟩ := mem_grpChildrenOf.mp hc'
  have hside : a.1 < c.1 ↔ a.1 < c'.1 := decide_eq_decide.mp hcc
  rcases Arc.le_or_le_of_mem hx hx' with hle | hle
  · obtain ⟨h1, h2⟩ := grpBirth_child_unique hle hb hb' hpar hpar' hside
    exact Prod.ext h2 h1
  · obtain ⟨h1, h2⟩ := grpBirth_child_unique hle hb' hb hpar' hpar hside.symm
    exact Prod.ext h2.symm h1.symm

/-- The lengths of the children of the birth `(j, I)` sum to at most twice the measure of the
union of the arcs `Q ⊆ I` of `𝒯` with `L ≤ ht Q j`: children are born at such arcs, at most
two on a branch. -/
theorem sum_len_grpChildrenOf_le (a : ℕ × Arc) :
    ∑ c ∈ grpChildrenOf N ht σ L θ 𝒯 a, ENNReal.ofReal c.2.len ≤
      2 * mT (⋃ Q ∈ {Q : Arc | Q ∈ 𝒯 ∧ Q ≤ a.2 ∧ L ≤ ht Q a.1}, Q.set) := by
  classical
  rw [← lintegral_card_filter_arc]
  refine (lintegral_mono fun x => ?_).trans (lintegral_indicator_const_le _ 2)
  by_cases hx : x ∈ ⋃ Q ∈ {Q : Arc | Q ∈ 𝒯 ∧ Q ≤ a.2 ∧ L ≤ ht Q a.1}, Q.set
  · rw [Set.indicator_of_mem hx]
    exact_mod_cast card_filter_grpChildrenOf_le a x
  · rw [Set.indicator_of_notMem hx]
    have hempty : ((grpChildrenOf N ht σ L θ 𝒯 a).filter fun c => x ∈ c.2.set) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun c hc hxc => hx ?_
      obtain ⟨⟨h𝒯, hb⟩, hpar, hle⟩ := mem_grpChildrenOf.mp hc
      exact Set.mem_biUnion (x := c.2) ⟨h𝒯, hle, (grpBirth_child hb hpar).2.2.1.le⟩ hxc
    simp [hempty]

/-- Every birth that is not a root birth is a child of a birth of the tree. -/
theorem exists_mem_grpChildrenOf (hanc : ∀ J ∈ 𝒯, ∀ K : Arc, J ≤ K → K ∈ 𝒯) {c : ℕ × Arc}
    (hc : c ∈ grpBirths N ht σ L θ 𝒯) (hpar : grpPar N ht σ L θ c.2 c.1 ≠ none) :
    ∃ a ∈ grpBirths N ht σ L θ 𝒯, c ∈ grpChildrenOf N ht σ L θ 𝒯 a := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hpar
  obtain ⟨h𝒯, hb⟩ := mem_grpBirths.mp hc
  obtain ⟨I, hI, hjI⟩ := exists_grpBirth (grpBirth_child hb hj).2.1
  exact ⟨(j, I), mem_grpBirths.mpr ⟨hanc _ h𝒯 I hI, hjI⟩,
    mem_grpChildrenOf.mpr ⟨⟨h𝒯, hb⟩, hj, hI⟩⟩

/-! ### The geometric series (11.9) -/

/-- The total length of the births that are not root births is at most the sum over all
births of the total lengths of their children. -/
theorem sum_len_not_root_le (hanc : ∀ J ∈ 𝒯, ∀ K : Arc, J ≤ K → K ∈ 𝒯) :
    ∑ c ∈ (grpBirths N ht σ L θ 𝒯).filter (fun p => ¬grpPar N ht σ L θ p.2 p.1 = none),
        c.2.len ≤
      ∑ a ∈ grpBirths N ht σ L θ 𝒯, ∑ c ∈ grpChildrenOf N ht σ L θ 𝒯 a, c.2.len := by
  classical
  set B := grpBirths N ht σ L θ 𝒯 with hB
  calc ∑ c ∈ B.filter (fun p => ¬grpPar N ht σ L θ p.2 p.1 = none), c.2.len
      ≤ ∑ c ∈ B.filter (fun p => ¬grpPar N ht σ L θ p.2 p.1 = none),
          ∑ a ∈ B, if c ∈ grpChildrenOf N ht σ L θ 𝒯 a then c.2.len else 0 := by
        refine Finset.sum_le_sum fun c hc => ?_
        obtain ⟨hcB, hpar⟩ := Finset.mem_filter.mp hc
        obtain ⟨a, ha, hca⟩ := exists_mem_grpChildrenOf hanc hcB hpar
        refine le_trans (by simp [hca])
          (Finset.single_le_sum (f := fun a => if c ∈ grpChildrenOf N ht σ L θ 𝒯 a then
            c.2.len else 0) (fun a _ => ?_) ha)
        split_ifs
        · exact c.2.len_pos.le
        · exact le_rfl
    _ ≤ ∑ c ∈ B, ∑ a ∈ B, if c ∈ grpChildrenOf N ht σ L θ 𝒯 a then c.2.len else 0 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c _ _ =>
          Finset.sum_nonneg fun a _ => ?_
        split_ifs
        · exact c.2.len_pos.le
        · exact le_rfl
    _ = ∑ a ∈ B, ∑ c ∈ B, if c ∈ grpChildrenOf N ht σ L θ 𝒯 a then c.2.len else 0 :=
        Finset.sum_comm
    _ = ∑ a ∈ B, ∑ c ∈ grpChildrenOf N ht σ L θ 𝒯 a, c.2.len := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (grpChildrenOf_subset a)]

/-- The geometric series of (11.9): if the children of every birth `(j, I)` have total length
at most `|I|/2`, then the total length of all births is at most twice the total length of
the root births. -/
theorem sum_len_grpBirths_le (hanc : ∀ J ∈ 𝒯, ∀ K : Arc, J ≤ K → K ∈ 𝒯)
    (hchild : ∀ a ∈ grpBirths N ht σ L θ 𝒯,
      ∑ c ∈ grpChildrenOf N ht σ L θ 𝒯 a, c.2.len ≤ a.2.len / 2) :
    ∑ a ∈ grpBirths N ht σ L θ 𝒯, a.2.len ≤
      2 * ∑ a ∈ grpRootBirths N ht σ L θ 𝒯, a.2.len := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (grpBirths N ht σ L θ 𝒯)
    (fun p => grpPar N ht σ L θ p.2 p.1 = none) (fun p => p.2.len)
  have h1 := sum_len_not_root_le (N := N) (ht := ht) (σ := σ) (L := L) (θ := θ) hanc
  have h2 := Finset.sum_le_sum hchild
  rw [← Finset.sum_div] at h2
  unfold grpRootBirths
  linarith

end StrongCarleson
