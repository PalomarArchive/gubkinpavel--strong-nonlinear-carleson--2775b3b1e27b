module

public import StrongCarleson.SelectionGreedy

/-!
# The selection process of Lemma 6.4: the update

Structural properties of `selUpdate` (Lemma 6.4 of the manuscript, paragraph "Selection"): at
most one selected cut moves a given endpoint, the updated family has gaps at least `r`, covered
cuts stay covered, every selected cut becomes covered, a newly covered cut is within `r` of a
selected cut, and if no selected cut is near an interval then the update only adds singletons.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

variable {r : ℕ} {Mg : List (ℕ × ℕ)} {sel : List ℕ}

/-! ### New endpoints -/

theorem selNewL_cases (r : ℕ) (sel : List ℕ) (p : ℕ × ℕ) :
    selNewL r sel p = p.1 ∨
      (selNewL r sel p ∈ sel ∧ selNewL r sel p < p.1 ∧ p.1 ≤ selNewL r sel p + r) := by
  unfold selNewL
  cases h : sel.find? (fun σ => decide (σ < p.1 ∧ p.1 ≤ σ + r)) with
  | none => exact Or.inl rfl
  | some σ =>
    have h1 := List.find?_some h
    simp only [decide_eq_true_eq] at h1
    exact Or.inr ⟨List.mem_of_find?_eq_some h, h1⟩

theorem selNewR_cases (r : ℕ) (sel : List ℕ) (p : ℕ × ℕ) :
    selNewR r sel p = p.2 ∨
      (selNewR r sel p ∈ sel ∧ p.2 < selNewR r sel p ∧ selNewR r sel p ≤ p.2 + r) := by
  unfold selNewR
  cases h : sel.find? (fun σ => decide (p.2 < σ ∧ σ ≤ p.2 + r)) with
  | none => exact Or.inl rfl
  | some σ =>
    have h1 := List.find?_some h
    simp only [decide_eq_true_eq] at h1
    exact Or.inr ⟨List.mem_of_find?_eq_some h, h1⟩

theorem selNewL_le (r : ℕ) (sel : List ℕ) (p : ℕ × ℕ) : selNewL r sel p ≤ p.1 := by
  rcases selNewL_cases r sel p with h | h <;> omega

theorem le_selNewL_add (r : ℕ) (sel : List ℕ) (p : ℕ × ℕ) : p.1 ≤ selNewL r sel p + r := by
  rcases selNewL_cases r sel p with h | h <;> omega

theorem le_selNewR (r : ℕ) (sel : List ℕ) (p : ℕ × ℕ) : p.2 ≤ selNewR r sel p := by
  rcases selNewR_cases r sel p with h | h <;> omega

theorem selNewR_le_add (r : ℕ) (sel : List ℕ) (p : ℕ × ℕ) : selNewR r sel p ≤ p.2 + r := by
  rcases selNewR_cases r sel p with h | h <;> omega

/-- The selected cut just to the left of `p` is its new left endpoint (at most one update per
endpoint). -/
theorem SelUpd.selNewL_eq (h : SelUpd r Mg sel) {σ : ℕ} {p : ℕ × ℕ} (hσ : σ ∈ sel)
    (h1 : σ < p.1) (h2 : p.1 ≤ σ + r) : selNewL r sel p = σ := by
  unfold selNewL
  cases hf : sel.find? (fun σ => decide (σ < p.1 ∧ p.1 ≤ σ + r)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp [h1, h2]) (hf σ hσ)
  | some τ =>
    have h3 := List.find?_some hf
    simp only [decide_eq_true_eq] at h3
    by_contra hne
    rcases h.apart (List.mem_of_find?_eq_some hf) hσ hne with h4 | h4 <;> omega

/-- The selected cut just to the right of `p` is its new right endpoint. -/
theorem SelUpd.selNewR_eq (h : SelUpd r Mg sel) {σ : ℕ} {p : ℕ × ℕ} (hσ : σ ∈ sel)
    (h1 : p.2 < σ) (h2 : σ ≤ p.2 + r) : selNewR r sel p = σ := by
  unfold selNewR
  cases hf : sel.find? (fun σ => decide (p.2 < σ ∧ σ ≤ p.2 + r)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp [h1, h2]) (hf σ hσ)
  | some τ =>
    have h3 := List.find?_some hf
    simp only [decide_eq_true_eq] at h3
    by_contra hne
    rcases h.apart (List.mem_of_find?_eq_some hf) hσ hne with h4 | h4 <;> omega

/-! ### Membership -/

theorem mem_selSingles {σ : ℕ} :
    σ ∈ selSingles r Mg sel ↔ σ ∈ sel ∧ ∀ p ∈ Mg, ¬ SelNear r σ p := by
  simp [selSingles]

theorem mem_selUpdate {x : ℕ × ℕ} :
    x ∈ selUpdate r Mg sel ↔
      (∃ p ∈ Mg, (selNewL r sel p, selNewR r sel p) = x) ∨
        ∃ σ ∈ selSingles r Mg sel, (σ, σ) = x := by
  simp [selUpdate]

theorem mem_selUpdate_of_mem {p : ℕ × ℕ} (hp : p ∈ Mg) :
    (selNewL r sel p, selNewR r sel p) ∈ selUpdate r Mg sel :=
  mem_selUpdate.mpr (Or.inl ⟨p, hp, rfl⟩)

/-- Endpoints of the updated family are selected cuts or old endpoints. -/
theorem mem_selUpdate_endpoints {x : ℕ × ℕ} (hx : x ∈ selUpdate r Mg sel) :
    (x.1 ∈ sel ∨ ∃ p ∈ Mg, p.1 = x.1) ∧ (x.2 ∈ sel ∨ ∃ p ∈ Mg, p.2 = x.2) := by
  rcases mem_selUpdate.mp hx with ⟨p, hp, rfl⟩ | ⟨σ, hσ, rfl⟩
  · constructor
    · rcases selNewL_cases r sel p with h | h
      · exact Or.inr ⟨p, hp, h.symm⟩
      · exact Or.inl h.1
    · rcases selNewR_cases r sel p with h | h
      · exact Or.inr ⟨p, hp, h.symm⟩
      · exact Or.inl h.1
  · exact ⟨Or.inl (mem_selSingles.mp hσ).1, Or.inl (mem_selSingles.mp hσ).1⟩

theorem length_selUpdate_le (r : ℕ) (Mg : List (ℕ × ℕ)) (sel : List ℕ) :
    (selUpdate r Mg sel).length ≤ Mg.length + sel.length := by
  simp only [selUpdate, List.length_append, List.length_map, selSingles]
  exact Nat.add_le_add_left (List.length_filter_le _ _) _

/-! ### Separation and coverage -/

/-- A singleton cut is farther than `r` from every interval. -/
theorem SelUpd.far_of_single (h : SelUpd r Mg sel) {σ : ℕ} (hσ : σ ∈ selSingles r Mg sel)
    {p : ℕ × ℕ} (hp : p ∈ Mg) : σ + r < p.1 ∨ p.2 + r < σ := by
  obtain ⟨hs, hn⟩ := mem_selSingles.mp hσ
  have h1 := hn p hp
  have h2 : ¬ (p.1 ≤ σ ∧ σ ≤ p.2) := fun hc => h.unc σ hs ⟨p, hp, hc⟩
  unfold SelNear at h1
  omega

/-- After the update all gaps are at least `r` (Lemma 6.4, "Selection"). -/
theorem SelUpd.selSep_selUpdate (h : SelUpd r Mg sel) : SelSep r (selUpdate r Mg sel) := by
  constructor
  · rw [selUpdate, List.pairwise_append]
    refine ⟨List.pairwise_map.mpr (h.good.1.imp ?_), List.pairwise_map.mpr ?_, ?_⟩
    · intro p q hpq
      have := selNewR_le_add r sel p
      have := le_selNewL_add r sel q
      left; simp only; omega
    · refine (h.sep.filter _).imp ?_
      intro σ τ hστ
      left; simp only; omega
    · intro x hx y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hy
      have hs := (mem_selSingles.mp hσ).1
      simp only
      rcases h.far_of_single hσ hp with hf | hf
      · right
        rcases selNewL_cases r sel p with h1 | ⟨h1, h2, h3⟩
        · omega
        · by_cases hne : σ = selNewL r sel p
          · omega
          · rcases h.apart hs h1 hne with h4 | h4 <;> omega
      · left
        rcases selNewR_cases r sel p with h1 | ⟨h1, h2, h3⟩
        · omega
        · by_cases hne : σ = selNewR r sel p
          · omega
          · rcases h.apart hs h1 hne with h4 | h4 <;> omega
  · intro x hx
    rcases mem_selUpdate.mp hx with ⟨p, hp, rfl⟩ | ⟨σ, hσ, rfl⟩
    · have := selNewL_le r sel p
      have := le_selNewR r sel p
      have := h.good.2 p hp
      simp only; omega
    · exact le_rfl

/-- Covered cuts stay covered after the update. -/
theorem selCov_selUpdate {j : ℕ} (hj : SelCov Mg j) : SelCov (selUpdate r Mg sel) j := by
  obtain ⟨p, hp, h1, h2⟩ := hj
  exact ⟨_, mem_selUpdate_of_mem hp, (selNewL_le r sel p).trans h1,
    h2.trans (le_selNewR r sel p)⟩

/-- Every selected cut is covered after the update, as an endpoint. -/
theorem SelUpd.selCov_of_mem (h : SelUpd r Mg sel) {σ : ℕ} (hσ : σ ∈ sel) :
    SelCov (selUpdate r Mg sel) σ := by
  by_cases hs : σ ∈ selSingles r Mg sel
  · exact ⟨(σ, σ), mem_selUpdate.mpr (Or.inr ⟨σ, hs, rfl⟩), le_rfl, le_rfl⟩
  · rw [mem_selSingles] at hs
    push Not at hs
    obtain ⟨p, hp, hn⟩ := hs hσ
    have hv := h.good.2 p hp
    refine ⟨_, mem_selUpdate_of_mem hp, ?_, ?_⟩
    · rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (h.selNewL_eq hσ h1 h2).le
      · have := selNewL_le r sel p
        simp only; omega
    · rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := le_selNewR r sel p
        simp only; omega
      · exact (h.selNewR_eq hσ h1 h2).ge

/-- A cut covered after the update was covered before or is within `r` of a selected cut. -/
theorem selCov_selUpdate_cases {j : ℕ} (hj : SelCov (selUpdate r Mg sel) j) :
    SelCov Mg j ∨ ∃ σ ∈ sel, σ ≤ j + r ∧ j ≤ σ + r := by
  obtain ⟨x, hx, h1, h2⟩ := hj
  rcases mem_selUpdate.mp hx with ⟨p, hp, rfl⟩ | ⟨σ, hσ, rfl⟩
  · simp only at h1 h2
    by_cases hc : p.1 ≤ j ∧ j ≤ p.2
    · exact Or.inl ⟨p, hp, hc⟩
    · right
      by_cases hl : j < p.1
      · rcases selNewL_cases r sel p with h3 | ⟨h3, h4, h5⟩
        · omega
        · exact ⟨_, h3, by omega, by omega⟩
      · rcases selNewR_cases r sel p with h3 | ⟨h3, h4, h5⟩
        · omega
        · exact ⟨_, h3, by omega, by omega⟩
  · simp only at h1 h2
    exact Or.inr ⟨σ, (mem_selSingles.mp hσ).1, by omega, by omega⟩

/-! ### The update without nearby selections (case (I)) -/

/-- If no selected cut is within `r` of an interval, the update only adds singletons. -/
theorem selUpdate_eq_of_far (hfar : ∀ σ ∈ sel, ∀ p ∈ Mg, ¬ SelNear r σ p) :
    selUpdate r Mg sel = Mg ++ sel.map (fun σ => (σ, σ)) := by
  have h1 : selSingles r Mg sel = sel := by
    rw [selSingles, List.filter_eq_self]
    intro σ hσ
    simpa using hfar σ hσ
  have h2 : Mg.map (fun p => (selNewL r sel p, selNewR r sel p)) = Mg := by
    conv_rhs => rw [← List.map_id Mg]
    refine List.map_congr_left fun p hp => ?_
    have hL : selNewL r sel p = p.1 := by
      rcases selNewL_cases r sel p with h | ⟨h3, h4, h5⟩
      · exact h
      · exact absurd (Or.inl ⟨h4, h5⟩) (hfar _ h3 p hp)
    have hR : selNewR r sel p = p.2 := by
      rcases selNewR_cases r sel p with h | ⟨h3, h4, h5⟩
      · exact h
      · exact absurd (Or.inr ⟨h4, h5⟩) (hfar _ h3 p hp)
    rw [hL, hR]; rfl
  rw [selUpdate, h1, h2]

end StrongCarleson
