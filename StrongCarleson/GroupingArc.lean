module

public import StrongCarleson.GroupingStep

/-!
# The grouping algorithm: processing one arc

Section 11.2 of the manuscript. `GTrace N h σ L D s₀ s k` collects what is known about the state
`s` reached from the state `s₀` on arrival at an arc after the cuts `0, …, k - 1` have been
processed: the invariant, the persistence of the assignments, the covering of the cuts of height
at least `σ`, and the properties of the representatives born at the arc. `grpProcess_trace` is
the resulting statement for the whole arc, `grpProcess_ind` the induction on the updates.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

/-- The relation between the state `s₀` on arrival at an arc and the state `s` after the cuts
`0, …, k - 1` have been processed. -/
structure GTrace (N : ℕ) (h : ℕ → ℝ) (σ L D : ℝ) (s₀ s : GState) (k : ℕ) : Prop where
  /-- The invariant holds. -/
  inv : GInv N s
  /-- Assignments persist. -/
  rep_mono : ∀ i x, s₀.rep i = some x → s.rep i = some x
  /-- The parent of a covered cut does not change. -/
  par_mono : ∀ c, s₀.rep c ≠ none → s.par c = s₀.par c
  /-- The processed cuts of height at least `σ` are covered. -/
  cover : ∀ b, b < k → σ ≤ h b → s.rep b ≠ none
  /-- A representative born at the arc is a processed cut of height at least `σ`. -/
  birth : ∀ b, s.rep b = some b → s₀.rep b = none → b < k ∧ σ ≤ h b
  /-- A root representative born at the arc is farther than `D` from the representatives
  existing at its birth. -/
  root_sep : ∀ b x, s.rep b = some b → s₀.rep b = none → s.par b = none → s.rep x = some x →
    (s₀.rep x = some x ∨ x < b) → D < |(b : ℝ) - x|
  /-- The parent of a child born at the arc is high and within `D` of the child. -/
  child : ∀ b x, s.rep b = some b → s₀.rep b = none → s.par b = some x →
    L < h x ∧ |(b : ℝ) - x| ≤ D

variable {N : ℕ} {h : ℕ → ℝ} {σ L D : ℝ} {s₀ s s' : GState} {k b x r : ℕ}

theorem GTrace.refl (hI : GInv N s₀) : GTrace N h σ L D s₀ s₀ 0 := by
  refine ⟨hI, fun _ _ hi => hi, fun _ _ => rfl, fun b hb => absurd hb (Nat.not_lt_zero b),
    fun b h1 h2 => ?_, fun b x h1 h2 => ?_, fun b x h1 h2 => ?_⟩ <;>
  · rw [h2] at h1
    cases h1

/-- A cut uncovered now was uncovered on arrival. -/
theorem GTrace.none_of_none (ht : GTrace N h σ L D s₀ s k) (hr : s.rep r = none) :
    s₀.rep r = none := by
  rcases h0 : s₀.rep r with _ | y
  · rfl
  · rw [ht.rep_mono r y h0] at hr
    cases hr

theorem GTrace.ne_none (ht : GTrace N h σ L D s₀ s k) (hr : s₀.rep r ≠ none) :
    s.rep r ≠ none := fun h0 => hr (ht.none_of_none h0)

/-- A step at which the cut `k` does not fire. -/
theorem GTrace.skip (ht : GTrace N h σ L D s₀ s k) (hk : ¬(σ ≤ h k ∧ s.rep k = none)) :
    GTrace N h σ L D s₀ s (k + 1) := by
  refine ⟨ht.inv, ht.rep_mono, ht.par_mono, fun b hb hσ => ?_, fun b h1 h2 => ?_, ht.root_sep,
    ht.child⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
    · exact ht.cover b hb hσ
    · exact fun h0 => hk ⟨hσ, h0⟩
  · exact ⟨(ht.birth b h1 h2).1.trans (Nat.lt_succ_self k), (ht.birth b h1 h2).2⟩

theorem GTrace.fire_birth (ht : GTrace N h σ L D s₀ s k) (hk : k ≤ N) (hσ : σ ≤ h k)
    (hb : s.rep k = none) (htr : GTrans N h L D s k s') (h1 : s'.rep b = some b)
    (h2 : s₀.rep b = none) : b < k + 1 ∧ σ ≤ h b := by
  rcases htr.self_cases ht.inv hk hb h1 with h3 | rfl
  · exact ⟨(ht.birth b h3 h2).1.trans (Nat.lt_succ_self k), (ht.birth b h3 h2).2⟩
  · exact ⟨Nat.lt_succ_self _, hσ⟩

theorem GTrace.fire_root_sep (ht : GTrace N h σ L D s₀ s k) (hk : k ≤ N)
    (hb : s.rep k = none) (htr : GTrans N h L D s k s') (h1 : s'.rep b = some b)
    (h2 : s₀.rep b = none) (hpar : s'.par b = none) (hxx : s'.rep x = some x)
    (hx : s₀.rep x = some x ∨ x < b) : D < |(b : ℝ) - x| := by
  have hk0 := ht.none_of_none hb
  rcases htr.self_cases ht.inv hk hb h1 with h3 | rfl
  · have hbk := (ht.birth b h3 h2).1
    rw [htr.par_of_covered hb (by rw [h3]; exact Option.some_ne_none b)] at hpar
    rcases htr.self_cases ht.inv hk hb hxx with h4 | rfl
    · exact ht.root_sep b x h3 h2 hpar h4 hx
    · rcases hx with hx | hx
      · rw [hk0] at hx
        cases hx
      · omega
  · rcases htr.self_cases ht.inv hk hb hxx with h4 | rfl
    · exact htr.far hb h1 hpar x (ht.inv.le x x h4).1 h4
    · rcases hx with hx | hx
      · rw [hk0] at hx
        cases hx
      · omega

theorem GTrace.fire_child (ht : GTrace N h σ L D s₀ s k) (hk : k ≤ N)
    (hb : s.rep k = none) (htr : GTrans N h L D s k s') (h1 : s'.rep b = some b)
    (h2 : s₀.rep b = none) (hpar : s'.par b = some x) : L < h x ∧ |(b : ℝ) - x| ≤ D := by
  rcases htr.self_cases ht.inv hk hb h1 with h3 | rfl
  · rw [htr.par_of_covered hb (by rw [h3]; exact Option.some_ne_none b)] at hpar
    exact ht.child b x h3 h2 hpar
  · obtain ⟨hn, hL, -⟩ := htr.par_fired ht.inv hb hpar
    exact ⟨hL, hn.dist⟩

/-- A step at which the cut `k` fires. -/
theorem GTrace.fire (ht : GTrace N h σ L D s₀ s k) (hk : k ≤ N) (hσ : σ ≤ h k)
    (hb : s.rep k = none) (htr : GTrans N h L D s k s') :
    GTrace N h σ L D s₀ s' (k + 1) := by
  refine ⟨htr.inv ht.inv hk hb, fun i x hi => htr.rep_mono (ht.rep_mono i x hi), fun c hc => ?_,
    fun b hbk hσb => ?_, fun b => ht.fire_birth hk hσ hb htr,
    fun b x => ht.fire_root_sep hk hb htr, fun b x => ht.fire_child hk hb htr⟩
  · rw [htr.par_of_covered hb (ht.ne_none hc)]
    exact ht.par_mono c hc
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hbk with hbk | rfl
    · exact htr.rep_ne_none (ht.cover b hbk hσb)
    · exact htr.rep_fired hb

theorem grpStep_trace (ht : GTrace N h σ L D s₀ s k) (hk : k ≤ N) :
    GTrace N h σ L D s₀ (grpStep N h σ L D s k) (k + 1) := by
  unfold grpStep
  split_ifs with hc
  · exact ht.fire hk hc.1 hc.2 (grpFire_trans hk hc.2)
  · exact ht.skip hc

theorem grpIter_trace (hI : GInv N s₀) :
    ∀ k, k ≤ N + 1 → GTrace N h σ L D s₀ (grpIter N h σ L D s₀ k) k
  | 0, _ => GTrace.refl hI
  | k + 1, hk => grpStep_trace (grpIter_trace hI k (by omega)) (by omega)

/-- The processing of an arc: the relation between the state on arrival and the state after the
arc has been processed. -/
theorem grpProcess_trace (hI : GInv N s₀) :
    GTrace N h σ L D s₀ (grpProcess N h σ L D s₀) (N + 1) :=
  grpIter_trace hI _ le_rfl

theorem grpIter_ind {P : ℕ → ℕ → Prop} (hI : GInv N s₀) (hrefl : ∀ j, P j j)
    (hstep : ∀ i j, i ≤ N → j ≤ N → |(i : ℝ) - j| ≤ D →
      (∀ r, min i j ≤ r → r ≤ max i j → s₀.rep r = none ∨ P r j) →
      (s₀.rep j = none ∨ h j ≤ L) → P i j)
    (h0 : ∀ i x, s₀.rep i = some x → P i x) :
    ∀ k, k ≤ N + 1 → ∀ i x, (grpIter N h σ L D s₀ k).rep i = some x → P i x
  | 0, _ => h0
  | k + 1, hk => by
    have ht : GTrace N h σ L D s₀ (grpIter N h σ L D s₀ k) k := grpIter_trace hI k (by omega)
    have ih := grpIter_ind hI hrefl hstep h0 k (by omega)
    show ∀ i x, (grpStep N h σ L D (grpIter N h σ L D s₀ k) k).rep i = some x → P i x
    unfold grpStep
    split_ifs with hc
    · exact (grpFire_trans (by omega) hc.2).ind ht.inv (by omega) hc.2
        (fun r => ht.none_of_none) hrefl hstep ih
    · exact ih

/-- Induction on the updates at one arc (Lemma 11.3 of the manuscript): a property of the pairs
(cut, representative) which holds on arrival, holds on the diagonal and propagates along the
rules holds after the arc has been processed. -/
theorem grpProcess_ind {P : ℕ → ℕ → Prop} (hI : GInv N s₀) (hrefl : ∀ j, P j j)
    (hstep : ∀ i j, i ≤ N → j ≤ N → |(i : ℝ) - j| ≤ D →
      (∀ r, min i j ≤ r → r ≤ max i j → s₀.rep r = none ∨ P r j) →
      (s₀.rep j = none ∨ h j ≤ L) → P i j)
    (h0 : ∀ i x, s₀.rep i = some x → P i x) :
    ∀ i x, (grpProcess N h σ L D s₀).rep i = some x → P i x :=
  grpIter_ind hI hrefl hstep h0 _ le_rfl

end StrongCarleson
