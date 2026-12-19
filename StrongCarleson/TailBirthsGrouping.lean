module

public import StrongCarleson.Grouping
public import StrongCarleson.TailGroupingStep

/-!
# Lemma 11.3: the grouping algorithm on the forward heights

Section 11.2 of the manuscript. The grouping algorithm of `Grouping.lean` is run with the
heights `fwdHt α Q b = d(u_b(z_Q))`, the thresholds `σ`, `𝖫 = 10σ` and `θ = e^{-C₇𝖫}`
(`tailTheta σ`, (11.1)).

* `fwdHt_le_of_grpPrev_eq_none`: a cut uncovered on arrival at `Q` has height at most
  `σ + 2ϱ₀` at `Q` ((11.6); at the root all forward responses vanish);
* `fwdHt_le_of_grpRep`: Lemma 11.3, estimate (11.7), with `C₉ = groupC9`, obtained from the
  induction (G6) on the updates and the propagation step `grouping_step_explicit`.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

/-- The forward height `d(u_b(z_Q))` of the cut `b` at the center of the arc `Q`. -/
def fwdHt (α : ℕ → ℂ) (Q : Arc) (b : ℕ) : ℝ := dH (fwd α b Q.center)

/-- The parameter `θ = e^{-C₇𝖫}`, `𝖫 = 10σ`, of (11.1). -/
def tailTheta (σ : ℝ) : ℝ := Real.exp (-groupC7 * (10 * σ))

theorem tailTheta_pos (σ : ℝ) : 0 < tailTheta σ := Real.exp_pos _

theorem tailTheta_le_one {σ : ℝ} (hσ : 0 ≤ σ) : tailTheta σ ≤ 1 := by
  refine Real.exp_le_one_iff.mpr ?_
  have := mul_nonneg groupC7_pos.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hσ)
  linarith

variable {α : ℕ → ℂ} {N : ℕ} {δ σ L θ : ℝ}

section

variable (hα : ∀ j, ‖α j‖ < 1)

include hα

/-- (11.6) for the algorithm: a cut that is uncovered on arrival at `Q` has forward height at
most `σ + 2ϱ₀` at `Q`. At the root all forward heights vanish; at a non-root arc the height
at the parent is below `σ` by (G1). -/
theorem fwdHt_le_of_grpPrev_eq_none (hσ : 0 ≤ σ) {Q : Arc} {r : ℕ} (hr : r ≤ N)
    (h : grpPrev N (fwdHt α) σ L θ Q r = none) : fwdHt α Q r ≤ σ + 2 * rho0 := by
  by_cases hQ : Q.gen = 0
  · rw [Arc.eq_root_of_gen_eq_zero hQ]
    unfold fwdHt
    rw [dH_fwd_root_center]
    have := rho0_nonneg
    linarith
  · have hQ' : 1 ≤ Q.gen := Nat.one_le_iff_ne_zero.mpr hQ
    exact dH_fwd_center_le_of_parent hα r hQ' (ht_parent_lt_of_grpPrev_eq_none hQ' hr h)

/-- A representative has forward height at most `σ + 2ϱ₀` at its birth arc. -/
theorem fwdHt_le_of_mem_grpBirth (hσ : 0 ≤ σ) {I : Arc} {j : ℕ}
    (h : j ∈ grpBirth N (fwdHt α) σ L θ I) : fwdHt α I j ≤ σ + 2 * rho0 :=
  fwdHt_le_of_grpPrev_eq_none hα hσ (mem_grpBirth.mp h).1 (mem_grpBirth.mp h).2.2

/-- The step of the induction (G6) for Lemma 11.3. -/
theorem fwdHt_grouping_step (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hσ : 1 ≤ σ) {𝒯 : Finset Arc}
    (hT : CappedTree α N δ σ 𝒯) (W : Arc) (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N)
    (hij : |(i : ℝ) - j| ≤ tailTheta σ * 2 ^ W.gen)
    (hr : ∀ r, min i j ≤ r → r ≤ max i j →
      grpPrev N (fwdHt α) σ (10 * σ) (tailTheta σ) W r = none ∨
        ∀ Q ∈ 𝒯, Q ≤ W → fwdHt α Q r ≤ fwdHt α Q j + groupC9 * (10 * σ))
    (hjW : grpPrev N (fwdHt α) σ (10 * σ) (tailTheta σ) W j = none ∨ fwdHt α W j ≤ 10 * σ) :
    ∀ Q ∈ 𝒯, Q ≤ W → fwdHt α Q i ≤ fwdHt α Q j + groupC9 * (10 * σ) := by
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hρ := rho0_nonneg
  have h9 := mul_nonneg groupC9_pos.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hσ0)
  rcases hr i (min_le_left _ _) (le_max_left _ _) with hi0 | hiP
  swap
  · exact hiP
  intro Q hQ hQW
  have hW : W ∈ 𝒯 := hT.anc Q hQ W hQW
  have hiW : fwdHt α W i ≤ 10 * σ + 2 * rho0 := by
    have := fwdHt_le_of_grpPrev_eq_none hα hσ0 hi hi0
    linarith
  have hjW' : fwdHt α W j ≤ 10 * σ + 2 * rho0 := by
    rcases hjW with h | h
    · have := fwdHt_le_of_grpPrev_eq_none hα hσ0 hj h
      linarith
    · linarith
  refine grouping_step_explicit hα hδ hδ1 hσ hT hW hi hj hij hiW hjW' (fun r h1 h2 => ?_) hQ hQW
  have hrN : r ≤ N := h2.trans (max_le hi hj)
  rcases hr r h1 h2 with h | h
  · have := fwdHt_le_of_grpPrev_eq_none hα hσ0 hrN h
    change fwdHt α W r ≤ _
    nlinarith
  · have := h W hW le_rfl
    change fwdHt α W r ≤ _
    linarith

/-- Lemma 11.3, estimate (11.7): if the cut `i` is assigned to the representative `j` after
the arc `W` has been processed, then `d(u_i(z_Q)) ≤ d(u_j(z_Q)) + C₉𝖫` for every `Q ⊆ W` of
the tree, with `C₉ = groupC9`, `𝖫 = 10σ`, `θ = e^{-C₇𝖫}`, `C₇ = groupC7`. -/
theorem fwdHt_le_of_grpRep (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hσ : 1 ≤ σ) {𝒯 : Finset Arc}
    (hT : CappedTree α N δ σ 𝒯) {W : Arc} {i j : ℕ}
    (h : grpRep N (fwdHt α) σ (10 * σ) (tailTheta σ) W i = some j) {Q : Arc} (hQ : Q ∈ 𝒯)
    (hQW : Q ≤ W) : fwdHt α Q i ≤ fwdHt α Q j + groupC9 * (10 * σ) := by
  have h9 : 0 ≤ groupC9 * (10 * σ) :=
    mul_nonneg groupC9_pos.le (mul_nonneg (by norm_num) (by linarith))
  exact grpRep_induction
    (P := fun i j W => ∀ Q ∈ 𝒯, Q ≤ W → fwdHt α Q i ≤ fwdHt α Q j + groupC9 * (10 * σ))
    (fun i j W W' hW' hP Q hQ hQW' => hP Q hQ (hQW'.trans hW'))
    (fun j W Q _ _ => by linarith)
    (fun W i j hi hj hij hr hjW => fwdHt_grouping_step hα hδ hδ1 hσ hT W i j hi hj hij hr hjW)
    W i j h Q hQ hQW

end

end StrongCarleson
