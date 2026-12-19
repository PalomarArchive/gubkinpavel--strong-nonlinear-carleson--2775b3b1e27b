module

public import StrongCarleson.GroupingDefs

/-!
# The grouping algorithm: one firing

Section 11.2 of the manuscript. The invariant `GInv` of the states of the grouping algorithm
(the classes of the representatives are intervals containing their representative; a child and
its parent are joined by covered cuts; a representative has at most one child on each side) is
preserved by every firing `GTrans`. The key observation of the manuscript is
`GNear.rep_between`: no foreign interval intervenes between a firing cut and its nearest
representative.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

/-- The invariant of the states of the grouping algorithm. -/
structure GInv (N : ℕ) (s : GState) : Prop where
  /-- A representative represents itself. -/
  rep_self : ∀ i j, s.rep i = some j → s.rep j = some j
  /-- Covered cuts and representatives are cuts. -/
  le : ∀ i j, s.rep i = some j → i ≤ N ∧ j ≤ N
  /-- The class of a representative is an interval containing it. -/
  convex : ∀ i j r, s.rep i = some j → min i j ≤ r → r ≤ max i j → s.rep r = some j
  /-- A child and its parent are distinct representatives. -/
  par_rep : ∀ b j, s.par b = some j → s.rep b = some b ∧ s.rep j = some j ∧ j ≠ b
  /-- All cuts between a child and its parent are covered. -/
  par_cov : ∀ b j r, s.par b = some j → min b j ≤ r → r ≤ max b j → s.rep r ≠ none
  /-- A representative has at most one child on each side. -/
  par_inj : ∀ b b' j, s.par b = some j → s.par b' = some j → (j < b ↔ j < b') → b = b'

variable {N : ℕ} {h : ℕ → ℝ} {L D : ℝ} {s s' : GState} {b j t i x r r' c c' : ℕ}

theorem grpEmpty_inv (N : ℕ) : GInv N grpEmpty := by
  constructor <;> intros <;> simp_all [grpEmpty]

/-! ### The nearest representative -/

theorem GNear.ne (hn : GNear N D s b j) (hb : s.rep b = none) : j ≠ b := by
  rintro rfl
  rw [hn.rep] at hb
  cases hb

/-- No foreign interval intervenes: a cut between the firing cut `b` and its nearest
representative `j` is uncovered or belongs to `j`. -/
theorem GNear.rep_between (hn : GNear N D s b j) (hI : GInv N s) (hb : s.rep b = none)
    (h1 : min b j ≤ r) (h2 : r ≤ max b j) : s.rep r = none ∨ s.rep r = some j := by
  rcases hr : s.rep r with _ | x
  · exact Or.inl rfl
  · right
    have hx := hI.rep_self r x hr
    by_cases h3 : min r x ≤ b ∧ b ≤ max r x
    · have h5 := hI.convex r x b hr h3.1 h3.2
      rw [hb] at h5
      cases h5
    by_cases h4 : min r x ≤ j ∧ j ≤ max r x
    · have h5 := hI.convex r x j hr h4.1 h4.2
      rw [hn.rep] at h5
      exact h5.symm
    · exact absurd (by omega) (hn.nob x hx)

/-- The uncovered cuts between the firing cut `b` and its nearest representative `j` form an
interval containing `b`. -/
theorem GNear.none_between (hn : GNear N D s b j) (hI : GInv N s) (hb : s.rep b = none)
    (h1 : min b j ≤ r) (h2 : r ≤ max b j) (hr : s.rep r = none)
    (h3 : min r b ≤ r') (h4 : r' ≤ max r b) : s.rep r' = none := by
  rcases hn.rep_between hI hb (r := r') (by omega) (by omega) with h5 | h5
  · exact h5
  · have h6 := hI.convex r' j r h5 (by omega) (by omega)
    rw [hr] at h6
    cases h6

/-- The nearest representative of an uncovered cut `b` has no child on the side of `b`. -/
theorem GNear.no_child (hn : GNear N D s b j) (hI : GInv N s) (hb : s.rep b = none)
    (hc : s.par c = some j) (hside : j < b ↔ j < c) : False := by
  obtain ⟨hcc, -, hne⟩ := hI.par_rep c j hc
  have hjb := hn.ne hb
  by_cases hbt : min c j ≤ b ∧ b ≤ max c j
  · exact hI.par_cov c j b hc hbt.1 hbt.2 hb
  · exact hn.nob c hcc (by omega)

/-! ### Side conditions of a filling -/

/-- The side conditions under which `grpFill s.rep b j t` preserves the structure of the
classes. -/
structure GFillOK (N : ℕ) (s : GState) (b j t : ℕ) : Prop where
  /-- The firing cut is a cut. -/
  hbN : b ≤ N
  /-- The other endpoint is a cut. -/
  hjN : j ≤ N
  /-- The firing cut is uncovered. -/
  hb : s.rep b = none
  /-- The target is the firing cut or the existing representative `j`. -/
  ht : t = b ∨ (t = j ∧ s.rep j = some j)
  /-- The cuts between a newly assigned cut and the target are newly assigned or already belong
  to the target. -/
  hfill : ∀ i r, s.rep i = none → min b j ≤ i → i ≤ max b j → min i t ≤ r → r ≤ max i t →
    (s.rep r = none ∧ min b j ≤ r ∧ r ≤ max b j) ∨ s.rep r = some t

theorem GFillOK.target (hf : GFillOK N s b j t) :
    grpFill s.rep b j t t = some t ∧ t ≤ N := by
  rcases hf.ht with rfl | ⟨rfl, hj⟩
  · exact ⟨grpFill_of_none hf.hb (by omega) (by omega), hf.hbN⟩
  · exact ⟨grpFill_of_some hj, hf.hjN⟩

/-- A new self-representative is the firing cut. -/
theorem GFillOK.self_cases (hf : GFillOK N s b j t) (hx : grpFill s.rep b j t x = some x) :
    s.rep x = some x ∨ (s.rep x = none ∧ x = b ∧ t = b) := by
  rcases grpFill_eq_some hx with h1 | ⟨h1, -, -, h4⟩
  · exact Or.inl h1
  · rcases hf.ht with rfl | ⟨rfl, hj⟩
    · exact Or.inr ⟨h1, h4, rfl⟩
    · rw [h4, hj] at h1
      cases h1

theorem GFillOK.rep_self (hf : GFillOK N s b j t) (hI : GInv N s)
    (hi : grpFill s.rep b j t i = some x) : grpFill s.rep b j t x = some x := by
  rcases grpFill_eq_some hi with h1 | ⟨-, -, -, rfl⟩
  · exact grpFill_of_some (hI.rep_self i x h1)
  · exact hf.target.1

theorem GFillOK.le (hf : GFillOK N s b j t) (hI : GInv N s)
    (hi : grpFill s.rep b j t i = some x) : i ≤ N ∧ x ≤ N := by
  rcases grpFill_eq_some hi with h1 | ⟨-, h2, h3, rfl⟩
  · exact hI.le i x h1
  · have := hf.hbN
    have := hf.hjN
    exact ⟨by omega, hf.target.2⟩

theorem GFillOK.convex (hf : GFillOK N s b j t) (hI : GInv N s)
    (hi : grpFill s.rep b j t i = some x) (h1 : min i x ≤ r) (h2 : r ≤ max i x) :
    grpFill s.rep b j t r = some x := by
  rcases grpFill_eq_some hi with h3 | ⟨h3, h4, h5, rfl⟩
  · exact grpFill_of_some (hI.convex i x r h3 h1 h2)
  · rcases hf.hfill i r h3 h4 h5 h1 h2 with ⟨h6, h7, h8⟩ | h6
    · exact grpFill_of_none h6 h7 h8
    · exact grpFill_of_some h6

/-! ### Firings -/

/-- The representatives after a firing are obtained by a filling with good side conditions. -/
theorem GTrans.fillOK (htr : GTrans N h L D s b s') (hI : GInv N s) (hbN : b ≤ N)
    (hb : s.rep b = none) : ∃ j t, GFillOK N s b j t ∧ s'.rep = grpFill s.rep b j t := by
  rcases htr with hfar | ⟨j, hn, hL⟩ | ⟨j, hn, hL⟩
  · refine ⟨b, b, ⟨hbN, hbN, hb, Or.inl rfl, fun i r hi h1 h2 h3 h4 => Or.inl ?_⟩, rfl⟩
    have hir : r = b := by omega
    subst hir
    exact ⟨hb, by omega, by omega⟩
  · refine ⟨j, j, ⟨hbN, hn.le, hb, Or.inr ⟨rfl, hn.rep⟩, fun i r hi h1 h2 h3 h4 => ?_⟩, rfl⟩
    rcases hn.rep_between hI hb (r := r) (by omega) (by omega) with h5 | h5
    · exact Or.inl ⟨h5, by omega, by omega⟩
    · exact Or.inr h5
  · refine ⟨j, b, ⟨hbN, hn.le, hb, Or.inl rfl, fun i r hi h1 h2 h3 h4 => Or.inl ?_⟩, rfl⟩
    exact ⟨hn.none_between hI hb h1 h2 hi h3 h4, by omega, by omega⟩

/-- Assignments are never changed by a firing. -/
theorem GTrans.rep_mono (htr : GTrans N h L D s b s') (hi : s.rep i = some x) :
    s'.rep i = some x := by
  rcases htr with hfar | ⟨j, hn, hL⟩ | ⟨j, hn, hL⟩ <;> exact grpFill_of_some hi

theorem GTrans.rep_ne_none (htr : GTrans N h L D s b s') (hi : s.rep i ≠ none) :
    s'.rep i ≠ none := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hi
  rw [htr.rep_mono hy]
  exact Option.some_ne_none y

/-- The firing cut is covered after the firing. -/
theorem GTrans.rep_fired (htr : GTrans N h L D s b s') (hb : s.rep b = none) :
    s'.rep b ≠ none := by
  have key : ∀ j t, grpFill s.rep b j t b ≠ none := fun j t =>
    (grpFill_of_none (t := t) hb (Nat.min_le_left b j) (Nat.le_max_left b j)).symm ▸
      Option.some_ne_none t
  rcases htr with hfar | ⟨j, hn, hL⟩ | ⟨j, hn, hL⟩ <;> exact key _ _

/-- A representative after a firing is an old representative or the firing cut. -/
theorem GTrans.self_cases (htr : GTrans N h L D s b s') (hI : GInv N s) (hbN : b ≤ N)
    (hb : s.rep b = none) (hx : s'.rep x = some x) : s.rep x = some x ∨ x = b := by
  obtain ⟨j, t, hf, hrep⟩ := htr.fillOK hI hbN hb
  rw [hrep] at hx
  rcases hf.self_cases hx with h1 | ⟨-, h2, -⟩
  · exact Or.inl h1
  · exact Or.inr h2

/-- The parent of a cut other than the firing cut is not changed. -/
theorem GTrans.par_of_ne (htr : GTrans N h L D s b s') (hc : c ≠ b) : s'.par c = s.par c := by
  rcases htr with hfar | ⟨j, hn, hL⟩ | ⟨j, hn, hL⟩
  · exact Function.update_of_ne hc _ _
  · rfl
  · exact Function.update_of_ne hc _ _

/-- The parent of a covered cut is not changed. -/
theorem GTrans.par_of_covered (htr : GTrans N h L D s b s') (hb : s.rep b = none)
    (hc : s.rep c ≠ none) : s'.par c = s.par c :=
  htr.par_of_ne fun hcb => hc (hcb ▸ hb)

/-- If the firing cut has a parent after the firing, then rule (R3) fired. -/
theorem GTrans.par_fired (htr : GTrans N h L D s b s') (hI : GInv N s) (hb : s.rep b = none)
    (hx : s'.par b = some x) : GNear N D s b x ∧ L < h x ∧ s'.rep = grpFill s.rep b x b := by
  rcases htr with hfar | ⟨j, hn, hL⟩ | ⟨j, hn, hL⟩
  · simp at hx
  · have h1 := (hI.par_rep b x hx).1
    rw [hb] at h1
    cases h1
  · simp only [Function.update_self, Option.some.injEq] at hx
    subst hx
    exact ⟨hn, hL, rfl⟩

/-- If the firing cut becomes a root representative, then rule (R1) fired: no representative
lies within `D` of it. -/
theorem GTrans.far (htr : GTrans N h L D s b s') (hb : s.rep b = none)
    (hbb : s'.rep b = some b) (hpar : s'.par b = none) :
    ∀ x ≤ N, s.rep x = some x → D < |(b : ℝ) - x| := by
  rcases htr with hfar | ⟨j, hn, hL⟩ | ⟨j, hn, hL⟩
  · exact hfar
  · have h1 : grpFill s.rep b j j b = some j :=
      grpFill_of_none hb (Nat.min_le_left b j) (Nat.le_max_left b j)
    exact absurd (Option.some.inj (h1.symm.trans hbb)) (hn.ne hb)
  · simp at hpar

/-! ### Preservation of the invariant -/

theorem GTrans.par_rep (htr : GTrans N h L D s b s') (hI : GInv N s) (hb : s.rep b = none)
    (hc : s'.par c = some x) : s'.rep c = some c ∧ s'.rep x = some x ∧ x ≠ c := by
  by_cases hcb : c = b
  · subst hcb
    obtain ⟨hn, -, hrep⟩ := htr.par_fired hI hb hc
    refine ⟨?_, htr.rep_mono hn.rep, hn.ne hb⟩
    rw [hrep]
    exact grpFill_of_none hb (Nat.min_le_left c x) (Nat.le_max_left c x)
  · rw [htr.par_of_ne hcb] at hc
    obtain ⟨h1, h2, h3⟩ := hI.par_rep c x hc
    exact ⟨htr.rep_mono h1, htr.rep_mono h2, h3⟩

theorem GTrans.par_cov (htr : GTrans N h L D s b s') (hI : GInv N s) (hb : s.rep b = none)
    (hc : s'.par c = some x) (h1 : min c x ≤ r) (h2 : r ≤ max c x) : s'.rep r ≠ none := by
  by_cases hcb : c = b
  · subst hcb
    obtain ⟨hn, -, hrep⟩ := htr.par_fired hI hb hc
    by_cases hr : s.rep r = none
    · rw [hrep, grpFill_of_none hr h1 h2]
      exact Option.some_ne_none _
    · exact htr.rep_ne_none hr
  · rw [htr.par_of_ne hcb] at hc
    exact htr.rep_ne_none (hI.par_cov c x r hc h1 h2)

theorem GTrans.par_inj (htr : GTrans N h L D s b s') (hI : GInv N s) (hb : s.rep b = none)
    (hc : s'.par c = some x) (hc' : s'.par c' = some x) (hside : x < c ↔ x < c') : c = c' := by
  by_cases hcb : c = b
  · by_cases hcb' : c' = b
    · rw [hcb, hcb']
    · subst hcb
      rw [htr.par_of_ne hcb'] at hc'
      exact ((htr.par_fired hI hb hc).1.no_child hI hb hc' hside).elim
  · by_cases hcb' : c' = b
    · subst hcb'
      rw [htr.par_of_ne hcb] at hc
      exact ((htr.par_fired hI hb hc').1.no_child hI hb hc hside.symm).elim
    · rw [htr.par_of_ne hcb] at hc
      rw [htr.par_of_ne hcb'] at hc'
      exact hI.par_inj c c' x hc hc' hside

/-- A firing preserves the invariant. -/
theorem GTrans.inv (htr : GTrans N h L D s b s') (hI : GInv N s) (hbN : b ≤ N)
    (hb : s.rep b = none) : GInv N s' := by
  obtain ⟨j, t, hf, hrep⟩ := htr.fillOK hI hbN hb
  refine ⟨?_, ?_, ?_, fun c x => htr.par_rep hI hb, fun c x r => htr.par_cov hI hb,
    fun c c' x => htr.par_inj hI hb⟩
  · intro i x hi
    rw [hrep] at hi ⊢
    exact hf.rep_self hI hi
  · intro i x hi
    rw [hrep] at hi
    exact hf.le hI hi
  · intro i x r hi h1 h2
    rw [hrep] at hi ⊢
    exact hf.convex hI hi h1 h2

/-! ### Induction on the updates -/

/-- One firing in the induction on the updates (Lemma 11.3 of the manuscript): a property `P`
of the pairs (cut, representative) which holds on the diagonal and propagates along the rules
is preserved. Here `s₀` is the state on arrival at the arc. -/
theorem GTrans.ind {P : ℕ → ℕ → Prop} {s₀ : GState} (htr : GTrans N h L D s b s')
    (hI : GInv N s) (hbN : b ≤ N) (hb : s.rep b = none)
    (h0 : ∀ r, s.rep r = none → s₀.rep r = none) (hrefl : ∀ j, P j j)
    (hstep : ∀ i j, i ≤ N → j ≤ N → |(i : ℝ) - j| ≤ D →
      (∀ r, min i j ≤ r → r ≤ max i j → s₀.rep r = none ∨ P r j) →
      (s₀.rep j = none ∨ h j ≤ L) → P i j)
    (hP : ∀ i x, s.rep i = some x → P i x) : ∀ i x, s'.rep i = some x → P i x := by
  intro i x hi
  rcases htr with hfar | ⟨j, hn, hL⟩ | ⟨j, hn, hL⟩
  · rcases grpFill_eq_some hi with h1 | ⟨h1, h2, h3, h4⟩
    · exact hP i x h1
    · have h5 : i = b := by omega
      rw [h4, h5]
      exact hrefl b
  · rcases grpFill_eq_some hi with h1 | ⟨h1, h2, h3, h4⟩
    · exact hP i x h1
    · have hjN := hn.le
      rw [h4]
      refine hstep i j (by omega) hjN ((abs_sub_le_of_between h2 h3).2.trans hn.dist)
        (fun r h5 h6 => ?_) (Or.inr hL)
      rcases hn.rep_between hI hb (r := r) (by omega) (by omega) with h7 | h7
      · exact Or.inl (h0 r h7)
      · exact Or.inr (hP r j h7)
  · rcases grpFill_eq_some hi with h1 | ⟨h1, h2, h3, h4⟩
    · exact hP i x h1
    · have hjN := hn.le
      rw [h4]
      refine hstep i b (by omega) hbN ?_
        (fun r h5 h6 => Or.inl (h0 r (hn.none_between hI hb h2 h3 h1 h5 h6)))
        (Or.inl (h0 b hb))
      rw [abs_sub_comm]
      exact (abs_sub_le_of_between h2 h3).1.trans hn.dist

end StrongCarleson
