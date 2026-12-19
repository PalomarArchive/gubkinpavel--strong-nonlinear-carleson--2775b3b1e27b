module

public import StrongCarleson.DyadicArcs

/-!
# The grouping algorithm: definitions

Section 11.2 of the manuscript, rules (R1)–(R3), combinatorial part. The cuts are the numbers
`0, …, N`; the heights `ht : Arc → ℕ → ℝ` are an arbitrary function (in the application
`ht Q b = d(u_b(z_Q))`), and `Λ_Q = 2 ^ Q.gen`.

A state `GState` records, for every cut, its representative (`rep`, `none` for an uncovered cut)
and, for a child representative, its parent (`par`). An uncovered cut `b` with `σ ≤ ht Q b` fires
one rule at the arc `Q` (`grpFire`, with `D = θ * 2 ^ Q.gen`):

* (R1) no representative within `D` of `b`: `b` becomes a root representative;
* (R2) the nearest representative `j` within `D` (ties to the left) has `ht Q j ≤ L`: all
  uncovered cuts between `b` and `j` are assigned to `j`;
* (R3) the nearest representative `j` has `L < ht Q j`: all uncovered cuts between `b` and `j`
  are assigned to `b`, a child of `j`.

`grpProcess` processes the cuts `0, …, N` of one arc in increasing order; `grpState` is the state
after the arc has been processed, the state on arrival being empty at the root and the state of
the parent otherwise. The interface is `grpPrev`, `grpRep`, `grpPar`, `grpBirth`.

`GTrans` is the specification of one firing, `grpFire_trans` shows that `grpFire` satisfies it.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

/-- A state of the grouping algorithm: `rep i` is the representative of the cut `i` (`none` if
`i` is not covered), `par b` is the parent of the child representative `b`. -/
structure GState where
  /-- The representative of a covered cut. -/
  rep : ℕ → Option ℕ
  /-- The parent of a child representative. -/
  par : ℕ → Option ℕ

/-- The empty state: no cut is covered. -/
def grpEmpty : GState := ⟨fun _ => none, fun _ => none⟩

/-- Assign the representative `t` to all uncovered cuts between `b` and `j` (inclusive). -/
def grpFill (rep : ℕ → Option ℕ) (b j t : ℕ) : ℕ → Option ℕ :=
  fun r => if rep r = none ∧ min b j ≤ r ∧ r ≤ max b j then some t else rep r

/-- The representatives within distance `D` of the cut `b`. -/
def grpNear (N : ℕ) (D : ℝ) (s : GState) (b : ℕ) : Finset ℕ :=
  {j ∈ Finset.range (N + 1) | s.rep j = some j ∧ |(b : ℝ) - j| ≤ D}

/-- The key minimized by the nearest representative: twice the distance to `b`, plus one for the
cuts to the right of `b`, so that ties are broken to the left. -/
def grpKey (b j : ℕ) : ℕ := 2 * ((b - j) + (j - b)) + if b < j then 1 else 0

/-- The element of `C` nearest to `b`, ties broken to the left. -/
def grpNearest (C : Finset ℕ) (b : ℕ) (hC : C.Nonempty) : ℕ :=
  Classical.choose (C.exists_min_image (grpKey b) hC)

/-- The firing of an uncovered cut `b`: rules (R1)–(R3) with heights `h`, threshold `L` and
distance `D`. -/
def grpFire (N : ℕ) (h : ℕ → ℝ) (L D : ℝ) (s : GState) (b : ℕ) : GState :=
  if hC : (grpNear N D s b).Nonempty then
    if h (grpNearest (grpNear N D s b) b hC) ≤ L then
      ⟨grpFill s.rep b (grpNearest (grpNear N D s b) b hC) (grpNearest (grpNear N D s b) b hC),
        s.par⟩
    else
      ⟨grpFill s.rep b (grpNearest (grpNear N D s b) b hC) b,
        Function.update s.par b (some (grpNearest (grpNear N D s b) b hC))⟩
  else ⟨Function.update s.rep b (some b), Function.update s.par b none⟩

/-- One step of the processing of an arc: the cut `b` fires if its height is at least `σ` and it
is not covered. -/
def grpStep (N : ℕ) (h : ℕ → ℝ) (σ L D : ℝ) (s : GState) (b : ℕ) : GState :=
  if σ ≤ h b ∧ s.rep b = none then grpFire N h L D s b else s

/-- The state after the cuts `0, …, k - 1` of an arc have been processed, starting from `s₀`. -/
def grpIter (N : ℕ) (h : ℕ → ℝ) (σ L D : ℝ) (s₀ : GState) : ℕ → GState
  | 0 => s₀
  | k + 1 => grpStep N h σ L D (grpIter N h σ L D s₀ k) k

/-- The processing of an arc: the cuts `0, …, N` in increasing order. -/
def grpProcess (N : ℕ) (h : ℕ → ℝ) (σ L D : ℝ) (s₀ : GState) : GState :=
  grpIter N h σ L D s₀ (N + 1)

/-- The state after processing `Q` when `Q` has `n` proper ancestors. -/
def grpChain (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) : ℕ → Arc → GState
  | 0, Q => grpProcess N (ht Q) σ L (θ * 2 ^ Q.gen) grpEmpty
  | n + 1, Q => grpProcess N (ht Q) σ L (θ * 2 ^ Q.gen) (grpChain N ht σ L θ n Q.parent)

/-- The state of the grouping algorithm after the arc `Q` has been processed. -/
def grpState (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (Q : Arc) : GState :=
  grpChain N ht σ L θ Q.gen Q

/-- The state on arrival at `Q`: empty at the root, the state of the parent otherwise. -/
def grpPrevState (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (Q : Arc) : GState :=
  if Q.gen = 0 then grpEmpty else grpState N ht σ L θ Q.parent

/-- The representatives on arrival at `Q`. -/
def grpPrev (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (Q : Arc) : ℕ → Option ℕ :=
  (grpPrevState N ht σ L θ Q).rep

/-- The representatives after `Q` has been processed. -/
def grpRep (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (Q : Arc) : ℕ → Option ℕ :=
  (grpState N ht σ L θ Q).rep

/-- The parents of the child representatives after `Q` has been processed. -/
def grpPar (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (Q : Arc) : ℕ → Option ℕ :=
  (grpState N ht σ L θ Q).par

/-- Representatives born at `Q`. -/
def grpBirth (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (Q : Arc) : Finset ℕ :=
  {b ∈ Finset.range (N + 1) | grpRep N ht σ L θ Q b = some b ∧ grpPrev N ht σ L θ Q b = none}

variable {N : ℕ} {h : ℕ → ℝ} {σ L D : ℝ} {s s' : GState} {b j t i x r : ℕ}
  {rep : ℕ → Option ℕ}

/-! ### The filling operation -/

theorem grpFill_of_some (hi : rep i = some x) : grpFill rep b j t i = some x := by
  simp [grpFill, hi]

theorem grpFill_of_none (hi : rep i = none) (h1 : min b j ≤ i) (h2 : i ≤ max b j) :
    grpFill rep b j t i = some t := by
  simp only [grpFill]
  exact ite_eq_left ⟨hi, h1, h2⟩

theorem grpFill_eq_some (hi : grpFill rep b j t i = some x) :
    rep i = some x ∨ (rep i = none ∧ min b j ≤ i ∧ i ≤ max b j ∧ x = t) := by
  simp only [grpFill] at hi
  split_ifs at hi with hc
  · exact Or.inr ⟨hc.1, hc.2.1, hc.2.2, (Option.some.inj hi).symm⟩
  · exact Or.inl hi

theorem grpFill_ne_none (hi : rep i ≠ none) : grpFill rep b j t i ≠ none := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hi
  rw [grpFill_of_some hy]
  exact Option.some_ne_none y

theorem update_eq_grpFill (hb : rep b = none) :
    Function.update rep b (some b) = grpFill rep b b b := by
  funext r
  by_cases hr : r = b
  · subst hr
    rw [Function.update_self, grpFill_of_none hb (by simp) (by simp)]
  · rw [Function.update_of_ne hr]
    simp only [grpFill]
    refine (ite_eq_right fun hc => hr ?_).symm
    have h1 := hc.2.1
    have h2 := hc.2.2
    omega

/-! ### Distances -/

/-- A cut between `b` and `j` is at most as far from each of them as they are from each
other. -/
theorem abs_sub_le_of_between (h1 : min b j ≤ r) (h2 : r ≤ max b j) :
    |(b : ℝ) - r| ≤ |(b : ℝ) - j| ∧ |(r : ℝ) - j| ≤ |(b : ℝ) - j| := by
  have h3 := neg_abs_le ((b : ℝ) - j)
  have h4 := le_abs_self ((b : ℝ) - j)
  have h5 := abs_nonneg ((b : ℝ) - j)
  rcases le_total b j with hbj | hbj
  · have hbr : (b : ℝ) ≤ r := by exact_mod_cast (by omega : b ≤ r)
    have hrj : (r : ℝ) ≤ j := by exact_mod_cast (by omega : r ≤ j)
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · have hbr : (r : ℝ) ≤ b := by exact_mod_cast (by omega : r ≤ b)
    have hrj : (j : ℝ) ≤ r := by exact_mod_cast (by omega : j ≤ r)
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-! ### The nearest representative -/

theorem grpNearest_mem (C : Finset ℕ) (b : ℕ) (hC : C.Nonempty) : grpNearest C b hC ∈ C :=
  (Classical.choose_spec (C.exists_min_image (grpKey b) hC)).1

theorem grpNearest_le (C : Finset ℕ) (b : ℕ) (hC : C.Nonempty) (hx : x ∈ C) :
    grpKey b (grpNearest C b hC) ≤ grpKey b x :=
  (Classical.choose_spec (C.exists_min_image (grpKey b) hC)).2 x hx

theorem mem_grpNear : j ∈ grpNear N D s b ↔ j ≤ N ∧ s.rep j = some j ∧ |(b : ℝ) - j| ≤ D := by
  simp [grpNear]

/-- `j` is a representative within distance `D` of the cut `b`, and no representative lies
strictly between `b` and `j`. -/
structure GNear (N : ℕ) (D : ℝ) (s : GState) (b j : ℕ) : Prop where
  /-- `j` is a cut. -/
  le : j ≤ N
  /-- `j` is a representative. -/
  rep : s.rep j = some j
  /-- `j` is within `D` of `b`. -/
  dist : |(b : ℝ) - j| ≤ D
  /-- No representative lies strictly between `b` and `j`. -/
  nob : ∀ x, s.rep x = some x → ¬(min b j < x ∧ x < max b j)

/-- The nearest representative within `D` of `b` is a representative within `D` of `b`, and no
representative lies strictly between it and `b`. -/
theorem grpNearest_near (hbN : b ≤ N) (hC : (grpNear N D s b).Nonempty) :
    GNear N D s b (grpNearest (grpNear N D s b) b hC) := by
  have hmem := mem_grpNear.1 (grpNearest_mem _ b hC)
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, fun x hx hbtw => ?_⟩
  have hxC : x ∈ grpNear N D s b :=
    mem_grpNear.2 ⟨by omega, hx,
      (abs_sub_le_of_between (by omega) (by omega)).1.trans hmem.2.2⟩
  have hkey := grpNearest_le _ b hC hxC
  unfold grpKey at hkey
  split_ifs at hkey <;> omega

/-- The nearest representative minimizes the distance to `b` among the representatives within
`D`, and among those at the same distance it is the smallest. -/
theorem grpNearest_key_le (hC : (grpNear N D s b).Nonempty) (hxN : x ≤ N)
    (hx : s.rep x = some x) (hd : |(b : ℝ) - x| ≤ D) :
    grpKey b (grpNearest (grpNear N D s b) b hC) ≤ grpKey b x :=
  grpNearest_le _ b hC (mem_grpNear.2 ⟨hxN, hx, hd⟩)

/-! ### The specification of a firing -/

/-- The specification of the firing of the cut `b`: one of the rules (R1), (R2), (R3). -/
inductive GTrans (N : ℕ) (h : ℕ → ℝ) (L D : ℝ) (s : GState) (b : ℕ) : GState → Prop
  /-- (R1): no representative within `D`; `b` becomes a root representative. -/
  | r1 (hfar : ∀ x ≤ N, s.rep x = some x → D < |(b : ℝ) - x|) :
      GTrans N h L D s b ⟨grpFill s.rep b b b, Function.update s.par b none⟩
  /-- (R2): the nearest representative `j` is low; its interval is extended through `b`. -/
  | r2 (j : ℕ) (hn : GNear N D s b j) (hL : h j ≤ L) :
      GTrans N h L D s b ⟨grpFill s.rep b j j, s.par⟩
  /-- (R3): the nearest representative `j` is high; `b` becomes a child of `j`. -/
  | r3 (j : ℕ) (hn : GNear N D s b j) (hL : L < h j) :
      GTrans N h L D s b ⟨grpFill s.rep b j b, Function.update s.par b (some j)⟩

/-- The firing of an uncovered cut follows one of the rules (R1)–(R3). -/
theorem grpFire_trans (hbN : b ≤ N) (hb : s.rep b = none) :
    GTrans N h L D s b (grpFire N h L D s b) := by
  unfold grpFire
  split_ifs with hC hL
  · exact GTrans.r2 _ (grpNearest_near hbN hC) hL
  · exact GTrans.r3 _ (grpNearest_near hbN hC) (not_le.1 hL)
  · rw [update_eq_grpFill hb]
    refine GTrans.r1 fun x hxN hx => ?_
    by_contra hd
    exact hC ⟨x, mem_grpNear.2 ⟨hxN, hx, not_lt.1 hd⟩⟩

end StrongCarleson
