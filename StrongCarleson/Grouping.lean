module

public import StrongCarleson.GroupingArc

/-!
# The grouping algorithm: properties

Section 11.2 and Section 11.3 of the manuscript, combinatorial part. For the grouping algorithm
(R1)–(R3) of `GroupingDefs.lean` we prove:

* (G0) `grpPrev_root`, `grpPrev_of_pos`: the state on arrival;
* (G1) `grpRep_isSome`, `ht_parent_lt_of_grpPrev_eq_none`: after an arc has been processed all
  cuts of height at least `σ` are covered;
* (G2) `grpRep_self`, `grpRep_mono`, `grpRep_of_grpPrev`, `grpPar_eq_of_le`, `grpRep_of_grpPar`,
  `grpRep_convex`: structure and persistence of the assignments;
* (G3) `le_ht_of_mem_grpBirth`, `exists_grpBirth`, `grpBirth_unique`: births;
* (G4) `grpBirth_root_sep`: the root births on a branch are separated;
* (G5) `grpBirth_child`, `grpBirth_child_unique`: children, at most one on each side on a branch;
* (G6) `grpRep_induction`: the induction on the updates used in Lemma 11.3.

No assumption on the sign of `θ` is needed.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

namespace Arc

/-- An arc below `W` is `W` or a non-root arc whose parent is below `W`. -/
theorem eq_or_parent_le_of_le {Q W : Arc} (h : Q ≤ W) : Q = W ∨ (1 ≤ Q.gen ∧ Q.parent ≤ W) := by
  have hg := gen_le_of_le h
  have ha := (eq_anc_of_le h).symm
  by_cases hgen : Q.gen = W.gen
  · left
    rw [hgen, Nat.sub_self, anc_zero] at ha
    exact ha
  · right
    refine ⟨by omega, le_iff_exists_anc.2 ⟨Q.gen - 1 - W.gen, by rw [parent_gen]; omega, ?_⟩⟩
    unfold parent
    rw [anc_anc, show 1 + (Q.gen - 1 - W.gen) = Q.gen - W.gen by omega]
    exact ha

/-- Induction from the root downward along parents. -/
theorem induction_parent {motive : Arc → Prop} (root : motive Arc.root)
    (step : ∀ Q : Arc, 1 ≤ Q.gen → motive Q.parent → motive Q) (Q : Arc) : motive Q := by
  suffices H : ∀ n (Q : Arc), Q.gen = n → motive Q from H _ Q rfl
  intro n
  induction n with
  | zero =>
    intro Q hQ
    rw [eq_root_of_gen_eq_zero hQ]
    exact root
  | succ n ih =>
    intro Q hQ
    exact step Q (by omega) (ih Q.parent (by rw [parent_gen]; omega))

/-- Induction from `W` downward along parents. -/
theorem le_induction_parent {W : Arc} {motive : Arc → Prop} (base : motive W)
    (step : ∀ Q : Arc, 1 ≤ Q.gen → Q.parent ≤ W → motive Q.parent → motive Q) {Q : Arc}
    (h : Q ≤ W) : motive Q := by
  suffices H : ∀ n (Q : Arc), Q.gen = n → Q ≤ W → motive Q from H _ Q rfl h
  intro n
  induction n with
  | zero =>
    intro Q hQ hle
    rcases eq_or_parent_le_of_le hle with h1 | ⟨h1, -⟩
    · rw [h1]
      exact base
    · omega
  | succ n ih =>
    intro Q hQ hle
    rcases eq_or_parent_le_of_le hle with h1 | ⟨h1, h2⟩
    · rw [h1]
      exact base
    · exact step Q h1 h2 (ih Q.parent (by rw [parent_gen]; omega) h2)

end Arc

variable {N : ℕ} {ht : Arc → ℕ → ℝ} {σ L θ : ℝ} {Q Q' W I I' : Arc} {i j b b' r x : ℕ}

/-! ### The state on arrival and the state after processing -/

theorem grpPrevState_root : grpPrevState N ht σ L θ Arc.root = grpEmpty := by
  simp [grpPrevState]

theorem grpPrevState_of_pos (h : 1 ≤ Q.gen) :
    grpPrevState N ht σ L θ Q = grpState N ht σ L θ Q.parent := by
  unfold grpPrevState
  exact ite_eq_right (by omega)

/-- The state after `Q` is obtained by processing `Q` from the state on arrival. -/
theorem grpState_eq (Q : Arc) : grpState N ht σ L θ Q =
    grpProcess N (ht Q) σ L (θ * 2 ^ Q.gen) (grpPrevState N ht σ L θ Q) := by
  rcases Nat.eq_zero_or_pos Q.gen with h0 | hpos
  · unfold grpState grpPrevState
    rw [ite_eq_left h0]
    have h1 : grpChain N ht σ L θ Q.gen Q = grpChain N ht σ L θ 0 Q := by rw [h0]
    rw [h1]
    rfl
  · obtain ⟨n, hn⟩ : ∃ n, Q.gen = n + 1 := ⟨Q.gen - 1, by omega⟩
    unfold grpPrevState grpState
    rw [ite_eq_right (by omega)]
    have h1 : grpChain N ht σ L θ Q.gen Q = grpChain N ht σ L θ (n + 1) Q := by rw [hn]
    have h2 : Q.parent.gen = n := by rw [Arc.parent_gen]; omega
    rw [h1, h2]
    rfl

/-- (G0) On arrival at the root no cut is covered. -/
theorem grpPrev_root : grpPrev N ht σ L θ Arc.root = fun _ => none := by
  unfold grpPrev
  rw [grpPrevState_root]
  rfl

/-- (G0) The state on arrival at a non-root arc is the state after its parent. -/
theorem grpPrev_of_pos (h : 1 ≤ Q.gen) :
    grpPrev N ht σ L θ Q = grpRep N ht σ L θ Q.parent := by
  unfold grpPrev grpRep
  rw [grpPrevState_of_pos h]

theorem grpChain_inv : ∀ (n : ℕ) (Q : Arc), GInv N (grpChain N ht σ L θ n Q)
  | 0, _ => (grpProcess_trace (grpEmpty_inv N)).inv
  | n + 1, Q => (grpProcess_trace (grpChain_inv n Q.parent)).inv

/-- The invariant holds after every arc. -/
theorem grpState_inv (Q : Arc) : GInv N (grpState N ht σ L θ Q) := grpChain_inv _ Q

theorem grpPrevState_inv (Q : Arc) : GInv N (grpPrevState N ht σ L θ Q) := by
  unfold grpPrevState
  split_ifs
  · exact grpEmpty_inv N
  · exact grpState_inv _

/-- The relation between the state on arrival at `Q` and the state after `Q`. -/
theorem grpState_trace (Q : Arc) : GTrace N (ht Q) σ L (θ * 2 ^ Q.gen)
    (grpPrevState N ht σ L θ Q) (grpState N ht σ L θ Q) (N + 1) := by
  rw [grpState_eq Q]
  exact grpProcess_trace (grpPrevState_inv Q)

/-! ### (G1) Covering -/

/-- (G1) After `Q` has been processed, all cuts of height at least `σ` are covered. -/
theorem grpRep_isSome (hb : b ≤ N) (hσ : σ ≤ ht Q b) : (grpRep N ht σ L θ Q b).isSome :=
  Option.isSome_iff_ne_none.2 ((grpState_trace Q).cover b (Nat.lt_succ_of_le hb) hσ)

/-- (G1) A cut uncovered on arrival at a non-root arc had height below `σ` at its parent. -/
theorem ht_parent_lt_of_grpPrev_eq_none (hQ : 1 ≤ Q.gen) (hr : r ≤ N)
    (h : grpPrev N ht σ L θ Q r = none) : ht Q.parent r < σ := by
  by_contra hc
  have h1 : (grpRep N ht σ L θ Q.parent r).isSome := grpRep_isSome hr (not_lt.1 hc)
  rw [← grpPrev_of_pos hQ, h] at h1
  cases h1

/-! ### (G2) Structure and persistence -/

/-- (G2) A representative represents itself; covered cuts and representatives are cuts. -/
theorem grpRep_self (h : grpRep N ht σ L θ Q i = some j) :
    grpRep N ht σ L θ Q j = some j ∧ i ≤ N ∧ j ≤ N :=
  ⟨(grpState_inv Q).rep_self i j h, (grpState_inv Q).le i j h⟩

/-- The class of a representative is an interval containing it. -/
theorem grpRep_convex (h : grpRep N ht σ L θ Q i = some j) (h1 : min i j ≤ r)
    (h2 : r ≤ max i j) : grpRep N ht σ L θ Q r = some j :=
  (grpState_inv Q).convex i j r h h1 h2

/-- (G2) An assignment present on arrival at `Q` is present after `Q`. -/
theorem grpRep_of_grpPrev (h : grpPrev N ht σ L θ Q i = some j) :
    grpRep N ht σ L θ Q i = some j :=
  (grpState_trace Q).rep_mono i j h

/-- (G2) Assignments persist down the branch. -/
theorem grpRep_mono (hQW : Q ≤ W) (h : grpRep N ht σ L θ W i = some j) :
    grpRep N ht σ L θ Q i = some j := by
  refine Arc.le_induction_parent (motive := fun Q => grpRep N ht σ L θ Q i = some j) h
    (fun Q h1 _ ih => ?_) hQW
  exact grpRep_of_grpPrev (by rw [grpPrev_of_pos h1]; exact ih)

/-- (G2) The parent of a representative does not change down the branch. -/
theorem grpPar_eq_of_le (hQW : Q ≤ W) (h : grpRep N ht σ L θ W b = some b) :
    grpPar N ht σ L θ Q b = grpPar N ht σ L θ W b := by
  refine Arc.le_induction_parent
    (motive := fun Q => grpPar N ht σ L θ Q b = grpPar N ht σ L θ W b) rfl
    (fun Q h1 h2 ih => ?_) hQW
  have h3 : grpPrev N ht σ L θ Q b ≠ none := by
    rw [grpPrev_of_pos h1, grpRep_mono h2 h]
    exact Option.some_ne_none b
  have h4 := (grpState_trace Q).par_mono b h3
  rw [grpPrevState_of_pos h1] at h4
  exact h4.trans ih

/-- (G2) Only representatives have a parent. -/
theorem grpRep_of_grpPar (h : grpPar N ht σ L θ Q b = some j) :
    grpRep N ht σ L θ Q b = some b :=
  ((grpState_inv Q).par_rep b j h).1

/-! ### (G3) Births -/

theorem mem_grpBirth : b ∈ grpBirth N ht σ L θ Q ↔
    b ≤ N ∧ grpRep N ht σ L θ Q b = some b ∧ grpPrev N ht σ L θ Q b = none := by
  simp [grpBirth]

/-- (G3) A representative has height at least `σ` at its birth arc. -/
theorem le_ht_of_mem_grpBirth (h : j ∈ grpBirth N ht σ L θ I) : σ ≤ ht I j := by
  obtain ⟨-, h1, h2⟩ := mem_grpBirth.1 h
  exact ((grpState_trace I).birth j h1 h2).2

/-- (G3) Every representative was born at an arc of the branch. -/
theorem exists_grpBirth (h : grpRep N ht σ L θ Q i = some j) :
    ∃ I, Q ≤ I ∧ j ∈ grpBirth N ht σ L θ I := by
  obtain ⟨hj, -, hjN⟩ := grpRep_self h
  refine Arc.induction_parent
    (motive := fun Q => grpRep N ht σ L θ Q j = some j → ∃ I, Q ≤ I ∧ j ∈ grpBirth N ht σ L θ I)
    (fun hj => ⟨Arc.root, le_rfl, mem_grpBirth.2 ⟨hjN, hj, by rw [grpPrev_root]⟩⟩)
    (fun Q h1 ih hj => ?_) Q hj
  rcases hp : grpPrev N ht σ L θ Q j with _ | y
  · exact ⟨Q, le_rfl, mem_grpBirth.2 ⟨hjN, hj, hp⟩⟩
  · have hy : y = j := Option.some.inj ((grpRep_of_grpPrev hp).symm.trans hj)
    rw [hy, grpPrev_of_pos h1] at hp
    obtain ⟨I, hI, hb⟩ := ih hp
    exact ⟨I, (Arc.le_parent Q).trans hI, hb⟩

/-- (G3) A representative is born only once on a branch. -/
theorem grpBirth_unique (h : j ∈ grpBirth N ht σ L θ I) (h' : j ∈ grpBirth N ht σ L θ I')
    (hle : I ≤ I') : I = I' := by
  rcases Arc.eq_or_parent_le_of_le hle with h1 | ⟨h1, h2⟩
  · exact h1
  · obtain ⟨-, -, h3⟩ := mem_grpBirth.1 h
    obtain ⟨-, h4, -⟩ := mem_grpBirth.1 h'
    rw [grpPrev_of_pos h1, grpRep_mono h2 h4] at h3
    cases h3

/-! ### (G4) Root births -/

/-- A root representative born at `Q` is farther than `θ Λ_Q` from every representative which
existed on arrival at `Q` or was born at `Q` to the left of it. -/
theorem grpBirth_root_far (hb : b ∈ grpBirth N ht σ L θ Q) (hpar : grpPar N ht σ L θ Q b = none)
    (hx : grpRep N ht σ L θ Q x = some x) (hx' : grpPrev N ht σ L θ Q x = some x ∨ x < b) :
    θ * 2 ^ Q.gen < |(b : ℝ) - x| := by
  obtain ⟨-, h1, h2⟩ := mem_grpBirth.1 hb
  exact (grpState_trace Q).root_sep b x h1 h2 hpar hx hx'

/-- (G4) The root births on a branch are separated: condition (10.2) of the manuscript. -/
theorem grpBirth_root_sep (hQ : Q ≤ Q') (hb : b ∈ grpBirth N ht σ L θ Q)
    (hpar : grpPar N ht σ L θ Q b = none) (hb' : b' ∈ grpBirth N ht σ L θ Q')
    (hpar' : grpPar N ht σ L θ Q' b' = none) (hne : Q ≠ Q' ∨ b ≠ b') :
    θ * 2 ^ Q.gen < |(b : ℝ) - b'| := by
  obtain ⟨-, h1, -⟩ := mem_grpBirth.1 hb
  obtain ⟨-, h1', -⟩ := mem_grpBirth.1 hb'
  rcases Arc.eq_or_parent_le_of_le hQ with h2 | ⟨h2, h3⟩
  · subst h2
    have hbb : b ≠ b' := hne.resolve_left fun h => h rfl
    rcases lt_or_gt_of_ne hbb with hlt | hlt
    · rw [abs_sub_comm]
      exact grpBirth_root_far hb' hpar' h1 (Or.inr hlt)
    · exact grpBirth_root_far hb hpar h1' (Or.inr hlt)
  · refine grpBirth_root_far hb hpar (grpRep_mono hQ h1') (Or.inl ?_)
    rw [grpPrev_of_pos h2]
    exact grpRep_mono h3 h1'

/-! ### (G5) Children -/

/-- (G5) A child is born within `θ Λ_Q` of its parent, which is a representative of height
greater than `L` at the birth arc of the child. -/
theorem grpBirth_child (hb : b ∈ grpBirth N ht σ L θ Q)
    (hpar : grpPar N ht σ L θ Q b = some j) :
    j ≠ b ∧ grpRep N ht σ L θ Q j = some j ∧ L < ht Q j ∧
      |(b : ℝ) - j| ≤ θ * 2 ^ Q.gen := by
  obtain ⟨-, h1, h2⟩ := mem_grpBirth.1 hb
  obtain ⟨-, h3, h4⟩ := (grpState_inv Q).par_rep b j hpar
  exact ⟨h4, h3, (grpState_trace Q).child b j h1 h2 hpar⟩

/-- (G5) On a branch a representative has at most one child on each side. -/
theorem grpBirth_child_unique (hQ : Q ≤ Q') (hb : b ∈ grpBirth N ht σ L θ Q)
    (hb' : b' ∈ grpBirth N ht σ L θ Q') (hpar : grpPar N ht σ L θ Q b = some j)
    (hpar' : grpPar N ht σ L θ Q' b' = some j) (hside : j < b ↔ j < b') :
    Q = Q' ∧ b = b' := by
  obtain ⟨-, h1', -⟩ := mem_grpBirth.1 hb'
  have h2 : grpPar N ht σ L θ Q b' = some j := by
    rw [grpPar_eq_of_le hQ h1']
    exact hpar'
  have hbb : b = b' := (grpState_inv Q).par_inj b b' j hpar h2 hside
  subst hbb
  exact ⟨grpBirth_unique hb hb' hQ, rfl⟩

/-! ### (G6) Induction on the updates -/

/-- (G6) Induction on the updates along a branch (Lemma 11.3 of the manuscript). Let `P i j W`
be inherited by the arcs below `W`, hold on the diagonal, and hold whenever `i` and `j` are
within `θ Λ_W`, every cut between them was uncovered on arrival at `W` or satisfies `P · j W`,
and `j` was uncovered on arrival at `W` or has height at most `L` at `W`. Then `P i j Q` holds
whenever `i` is assigned to `j` after `Q`. -/
theorem grpRep_induction {P : ℕ → ℕ → Arc → Prop}
    (hmono : ∀ i j W W', W' ≤ W → P i j W → P i j W')
    (hrefl : ∀ j W, P j j W)
    (hstep : ∀ W i j, i ≤ N → j ≤ N → |(i : ℝ) - j| ≤ θ * 2 ^ W.gen →
      (∀ r, min i j ≤ r → r ≤ max i j → grpPrev N ht σ L θ W r = none ∨ P r j W) →
      (grpPrev N ht σ L θ W j = none ∨ ht W j ≤ L) → P i j W) :
    ∀ Q i j, grpRep N ht σ L θ Q i = some j → P i j Q := by
  have key : ∀ Q, (∀ i j, grpPrev N ht σ L θ Q i = some j → P i j Q) →
      ∀ i j, grpRep N ht σ L θ Q i = some j → P i j Q := by
    intro Q h0 i j hij
    unfold grpRep at hij
    rw [grpState_eq Q] at hij
    exact grpProcess_ind (P := fun i j => P i j Q) (grpPrevState_inv Q) (fun j => hrefl j Q)
      (hstep Q) h0 i j hij
  intro Q
  refine Arc.induction_parent
    (motive := fun Q => ∀ i j, grpRep N ht σ L θ Q i = some j → P i j Q) ?_ ?_ Q
  · refine key _ fun i j h => ?_
    simp [grpPrev_root] at h
  · intro Q h1 ih
    refine key Q fun i j h => hmono i j _ _ (Arc.le_parent Q) (ih i j ?_)
    rw [← grpPrev_of_pos h1]
    exact h

end StrongCarleson
