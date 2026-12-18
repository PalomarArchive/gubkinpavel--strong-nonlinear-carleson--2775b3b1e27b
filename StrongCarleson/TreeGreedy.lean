module

public import StrongCarleson.DyadicArcs

/-!
# The greedy acceptance rule along the dyadic tree

Section 9.1 of the manuscript, paragraph "Offers and acceptances". For an arbitrary family of
offers `offer : Arc → Finset ℕ` and a threshold `Θ`, the arcs are processed from the root
downward and, at each arc, the offers in increasing order of the cut `b`. An offer `(b, J)` is
accepted if `|b - b'| > Θ * 2 ^ J.gen` (this is (9.5), with `Λ_J = 2 ^ J.gen`) for every pair
`(b', J')` accepted before on the same branch.

* `greedySep D prior S` is the greedy selection inside one arc: the elements of `S` are scanned
  in increasing order and an element is kept if it is `D`-separated from `prior` and from the
  elements kept before.
* `accAt offer Θ J` is the set of cuts accepted at the arc `J`.
* `mem_accAt_iff` is the rule (9.5); `accAt_sep_of_le`, `accAt_sep_of_mem` are property (A1);
  `exists_accAt_near` is property (A2); `accAt_congr` is the locality of the rule;
  `sum_card_accAt_arcOf_le` is the bound `𝒩 ≤ N + 1` on a branch.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

/-! ### Greedy selection inside one arc -/

/-- The elements below `n` kept by the greedy scan of `S`: an element `b ∈ S` is kept if its
distance to every element of `prior` and to every element kept before exceeds `D`. -/
def greedyUpTo (D : ℝ) (prior S : Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
    if n ∈ S ∧ ∀ b' ∈ prior ∪ greedyUpTo D prior S n, D < |(n : ℝ) - b'| then
      insert n (greedyUpTo D prior S n)
    else greedyUpTo D prior S n

section Greedy

variable {D : ℝ} {prior S : Finset ℕ} {b m n : ℕ}

theorem mem_greedyUpTo_succ :
    b ∈ greedyUpTo D prior S (n + 1) ↔
      (b = n ∧ n ∈ S ∧ ∀ b' ∈ prior ∪ greedyUpTo D prior S n, D < |(n : ℝ) - b'|) ∨
        b ∈ greedyUpTo D prior S n := by
  rw [greedyUpTo]
  split_ifs with h
  · rw [Finset.mem_insert]
    exact or_congr_left ⟨fun hb => ⟨hb, h⟩, fun hb => hb.1⟩
  · constructor
    · exact Or.inr
    · rintro (⟨-, h'⟩ | h')
      · exact absurd h' h
      · exact h'

theorem lt_of_mem_greedyUpTo (h : b ∈ greedyUpTo D prior S n) : b < n := by
  induction n with
  | zero => simp [greedyUpTo] at h
  | succ n ih =>
    rcases mem_greedyUpTo_succ.1 h with ⟨rfl, -⟩ | h
    · exact Nat.lt_succ_self _
    · exact (ih h).trans (Nat.lt_succ_self _)

theorem greedyUpTo_mono (h : m ≤ n) : greedyUpTo D prior S m ⊆ greedyUpTo D prior S n := by
  induction n, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact ih.trans fun b hb => mem_greedyUpTo_succ.2 (Or.inr hb)

/-- Membership in the greedy scan: the decision on `b` depends only on the scan below `b`. -/
theorem mem_greedyUpTo_iff :
    b ∈ greedyUpTo D prior S n ↔
      b < n ∧ b ∈ S ∧ (∀ b' ∈ prior, D < |(b : ℝ) - b'|) ∧
        ∀ b' ∈ greedyUpTo D prior S b, D < |(b : ℝ) - b'| := by
  induction n with
  | zero => simp [greedyUpTo]
  | succ n ih =>
    rw [mem_greedyUpTo_succ, ih]
    constructor
    · rintro (⟨rfl, hS, h⟩ | ⟨hlt, h⟩)
      · exact ⟨Nat.lt_succ_self _, hS, fun b' hb' => h b' (Finset.mem_union_left _ hb'),
          fun b' hb' => h b' (Finset.mem_union_right _ hb')⟩
      · exact ⟨hlt.trans (Nat.lt_succ_self _), h⟩
    · rintro ⟨hlt, hS, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | rfl
      · exact Or.inr ⟨hlt, hS, h1, h2⟩
      · refine Or.inl ⟨rfl, hS, fun b' hb' => ?_⟩
        rcases Finset.mem_union.1 hb' with hb' | hb'
        exacts [h1 b' hb', h2 b' hb']

end Greedy

/-- Greedy `D`-separated selection from `S` after `prior`: the elements of `S` are scanned in
increasing order; an element is kept if its distance to every element of `prior` and to every
element kept before exceeds `D`. -/
def greedySep (D : ℝ) (prior S : Finset ℕ) : Finset ℕ := greedyUpTo D prior S (S.sup id + 1)

section Greedy

variable {D : ℝ} {prior S : Finset ℕ} {b : ℕ}

/-- The defining property of the greedy selection. -/
theorem mem_greedySep_iff :
    b ∈ greedySep D prior S ↔
      b ∈ S ∧ (∀ b' ∈ prior, D < |(b : ℝ) - b'|) ∧
        ∀ b' ∈ greedySep D prior S, b' < b → D < |(b : ℝ) - b'| := by
  unfold greedySep
  constructor
  · intro hb
    obtain ⟨-, hS, h1, h2⟩ := mem_greedyUpTo_iff.1 hb
    refine ⟨hS, h1, fun b' hb' hlt => h2 b' ?_⟩
    exact mem_greedyUpTo_iff.2 ⟨hlt, (mem_greedyUpTo_iff.1 hb').2⟩
  · rintro ⟨hS, h1, h2⟩
    have hb : b < S.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hS)
    exact mem_greedyUpTo_iff.2 ⟨hb, hS, h1, fun b' hb' =>
      h2 b' (greedyUpTo_mono hb.le hb') (lt_of_mem_greedyUpTo hb')⟩

theorem greedySep_subset : greedySep D prior S ⊆ S := fun _ hb => (mem_greedySep_iff.1 hb).1

end Greedy

/-! ### The acceptance rule along the tree -/

/-- Cuts accepted at the arc `J`, rule (9.5): the offers at `J` are scanned in increasing order
and an offer `b` is accepted if `|b - b'| > Θ * 2 ^ J.gen` for every cut `b'` accepted at a
strict ancestor of `J` or accepted before at `J`. -/
def accAt (offer : Arc → Finset ℕ) (Θ : ℝ) (J : Arc) : Finset ℕ :=
  greedySep (Θ * 2 ^ J.gen)
    ((Finset.range J.gen).biUnion fun k =>
      if h : J.gen - (k + 1) < J.gen then accAt offer Θ (J.anc (k + 1)) else ∅)
    (offer J)
termination_by J.gen
decreasing_by exact h

/-- The cuts accepted at the strict ancestors of `J`. -/
def accPrior (offer : Arc → Finset ℕ) (Θ : ℝ) (J : Arc) : Finset ℕ :=
  (Finset.range J.gen).biUnion fun k => accAt offer Θ (J.anc (k + 1))

variable {offer : Arc → Finset ℕ} {Θ : ℝ} {J K : Arc} {b b' : ℕ} {x : UnitAddCircle}

/-- The unfolding of `accAt`: greedy selection among the offers at `J` after the cuts accepted
at the strict ancestors of `J`. -/
theorem accAt_eq (offer : Arc → Finset ℕ) (Θ : ℝ) (J : Arc) :
    accAt offer Θ J = greedySep (Θ * 2 ^ J.gen) (accPrior offer Θ J) (offer J) := by
  rw [accAt, accPrior]
  congr 1
  refine Finset.biUnion_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [dite_eq_left (by omega)]

theorem mem_accPrior_iff :
    b ∈ accPrior offer Θ J ↔ ∃ K, J ≤ K ∧ K ≠ J ∧ b ∈ accAt offer Θ K := by
  simp only [accPrior, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, hb⟩
    refine ⟨J.anc (k + 1), J.le_anc _, fun h => ?_, hb⟩
    have hg := congrArg Arc.gen h
    rw [Arc.anc_gen] at hg
    omega
  · rintro ⟨K, hle, hne, hb⟩
    have hg : K.gen < J.gen := Arc.gen_lt_of_lt (lt_of_le_of_ne hle hne.symm)
    refine ⟨J.gen - K.gen - 1, by omega, ?_⟩
    have h1 : J.gen - K.gen - 1 + 1 = J.gen - K.gen := by omega
    rw [h1, hle.2]
    exact hb

/-- Accepted cuts are offers. -/
theorem accAt_subset : accAt offer Θ J ⊆ offer J := by
  rw [accAt_eq]
  exact greedySep_subset

/-- The acceptance rule (9.5): an offer `(b, J)` is accepted if and only if
`|b - b'| > Θ Λ_J` for every pair `(b', K)` accepted before on the same branch, that is with
`K` a strict ancestor of `J`, or with `K = J` and `b' < b`. -/
theorem mem_accAt_iff :
    b ∈ accAt offer Θ J ↔
      b ∈ offer J ∧
        (∀ K, J ≤ K → K ≠ J → ∀ b' ∈ accAt offer Θ K, Θ * 2 ^ J.gen < |(b : ℝ) - b'|) ∧
          ∀ b' ∈ accAt offer Θ J, b' < b → Θ * 2 ^ J.gen < |(b : ℝ) - b'| := by
  have h := mem_greedySep_iff (b := b) (D := Θ * 2 ^ J.gen) (prior := accPrior offer Θ J)
    (S := offer J)
  rw [← accAt_eq] at h
  rw [h]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro h K hle hne b' hb'
    exact h b' (mem_accPrior_iff.2 ⟨K, hle, hne, hb'⟩)
  · intro h b' hb'
    obtain ⟨K, hle, hne, hb'⟩ := mem_accPrior_iff.1 hb'
    exact h K hle hne b' hb'

/-- Property (A1) for nested arcs: two distinct accepted pairs `(b, J)`, `(b', K)` with
`J ⊆ K` satisfy `|b - b'| > Θ Λ_J`; here `Λ_J = max (Λ_J, Λ_K)`. -/
theorem accAt_sep_of_le (hle : J ≤ K) (hb : b ∈ accAt offer Θ J) (hb' : b' ∈ accAt offer Θ K)
    (hne : J ≠ K ∨ b ≠ b') : Θ * 2 ^ J.gen < |(b : ℝ) - b'| := by
  by_cases hJK : J = K
  · subst hJK
    have hbb : b ≠ b' := hne.resolve_left fun h => h rfl
    rcases lt_or_gt_of_ne hbb with h | h
    · rw [abs_sub_comm]
      exact (mem_accAt_iff.1 hb').2.2 b hb h
    · exact (mem_accAt_iff.1 hb).2.2 b' hb' h
  · exact (mem_accAt_iff.1 hb).2.1 K hle (Ne.symm hJK) b' hb'

/-- Property (A1): two distinct accepted pairs `(b, J)`, `(b', K)` on one branch (the arcs
have a common point) satisfy `|b - b'| > Θ max (Λ_J, Λ_K)`. -/
theorem accAt_sep_of_mem (hJ : x ∈ J.set) (hK : x ∈ K.set) (hb : b ∈ accAt offer Θ J)
    (hb' : b' ∈ accAt offer Θ K) (hne : J ≠ K ∨ b ≠ b') :
    Θ * max (2 ^ J.gen) (2 ^ K.gen) < |(b : ℝ) - b'| := by
  rcases Arc.le_or_le_of_mem hJ hK with h | h
  · rw [max_eq_left (pow_le_pow_right₀ one_le_two h.1)]
    exact accAt_sep_of_le h hb hb' hne
  · rw [max_eq_right (pow_le_pow_right₀ one_le_two h.1), abs_sub_comm]
    exact accAt_sep_of_le h hb' hb (hne.imp Ne.symm Ne.symm)

/-- For `Θ ≥ 0` a cut is accepted at most once on a branch (nested arcs). -/
theorem eq_of_mem_accAt_of_le (hΘ : 0 ≤ Θ) (hle : J ≤ K) (hb : b ∈ accAt offer Θ J)
    (hb' : b ∈ accAt offer Θ K) : J = K := by
  by_contra hne
  have h := accAt_sep_of_le hle hb hb' (Or.inl hne)
  rw [sub_self, abs_zero] at h
  have h0 : 0 ≤ Θ * 2 ^ J.gen := by positivity
  linarith

/-- For `Θ ≥ 0` a cut is accepted at most once on a branch (arcs with a common point). -/
theorem eq_of_mem_accAt_of_mem (hΘ : 0 ≤ Θ) (hJ : x ∈ J.set) (hK : x ∈ K.set)
    (hb : b ∈ accAt offer Θ J) (hb' : b ∈ accAt offer Θ K) : J = K := by
  rcases Arc.le_or_le_of_mem hJ hK with h | h
  · exact eq_of_mem_accAt_of_le hΘ h hb hb'
  · exact (eq_of_mem_accAt_of_le hΘ h hb' hb).symm

/-- Property (A2): for every offer `(b, J)` there is an accepted pair `(b', K)` with `K ⊇ J`
and `|b - b'| ≤ Θ Λ_J` (possibly the offer itself). -/
theorem exists_accAt_near (hΘ : 0 ≤ Θ) (hb : b ∈ offer J) :
    ∃ K, J ≤ K ∧ ∃ b' ∈ accAt offer Θ K, |(b : ℝ) - b'| ≤ Θ * 2 ^ J.gen := by
  by_contra hcon
  push Not at hcon
  have hacc : b ∈ accAt offer Θ J :=
    mem_accAt_iff.2 ⟨hb, fun K hle _ b' hb' => hcon K hle b' hb',
      fun b' hb' _ => hcon J le_rfl b' hb'⟩
  have h := hcon J le_rfl b hacc
  rw [sub_self, abs_zero] at h
  have h0 : 0 ≤ Θ * 2 ^ J.gen := by positivity
  linarith

/-- Locality: whether an offer at `J` is accepted depends only on the offers at `J` and at its
ancestors. -/
theorem accAt_congr {offer offer' : Arc → Finset ℕ} (h : ∀ K, J ≤ K → offer K = offer' K) :
    accAt offer Θ J = accAt offer' Θ J := by
  induction hn : J.gen using Nat.strong_induction_on generalizing J with
  | _ n ih =>
    rw [accAt_eq, accAt_eq, h J le_rfl, accPrior, accPrior]
    congr 1
    refine Finset.biUnion_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    exact ih (J.anc (k + 1)).gen (by rw [Arc.anc_gen]; omega)
      (fun K hK => h K ((J.le_anc _).trans hK)) rfl

/-- The sets of cuts accepted at the arcs of one branch are pairwise disjoint (`Θ ≥ 0`). -/
theorem disjoint_accAt_arcOf (hΘ : 0 ≤ Θ) (x : UnitAddCircle) {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (accAt offer Θ (arcOf m x)) (accAt offer Θ (arcOf n x)) := by
  rw [Finset.disjoint_left]
  intro b hb hb'
  exact hmn (congrArg Arc.gen
    (eq_of_mem_accAt_of_mem hΘ (mem_arcOf_set m x) (mem_arcOf_set n x) hb hb'))

/-- On a branch every cut is accepted at most once: if all offers are cuts `≤ N`, then the
number of pairs accepted at the arcs of the branch of `x` is at most `N + 1`
(the bound `𝒩_ℓ ≤ N + 1` of Section 9.1). -/
theorem sum_card_accAt_arcOf_le {N : ℕ} (hΘ : 0 ≤ Θ)
    (hoffer : ∀ J, offer J ⊆ Finset.range (N + 1)) (x : UnitAddCircle) (n₁ : ℕ) :
    ∑ n ∈ Finset.range (n₁ + 1), (accAt offer Θ (arcOf n x)).card ≤ N + 1 := by
  rw [← Finset.card_biUnion fun m _ n _ hmn => disjoint_accAt_arcOf hΘ x hmn]
  calc ((Finset.range (n₁ + 1)).biUnion fun n => accAt offer Θ (arcOf n x)).card
      ≤ (Finset.range (N + 1)).card := Finset.card_le_card fun b hb => by
        obtain ⟨n, -, hb⟩ := Finset.mem_biUnion.1 hb
        exact hoffer _ (accAt_subset hb)
    _ = N + 1 := Finset.card_range _

end StrongCarleson
