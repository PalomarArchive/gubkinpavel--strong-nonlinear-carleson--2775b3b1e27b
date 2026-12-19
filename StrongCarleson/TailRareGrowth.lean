module

public import StrongCarleson.TailPfun
public import StrongCarleson.CountDefs
public import StrongCarleson.SchwarzPick
public import StrongCarleson.HyperbolicRr
public import StrongCarleson.DyadicHyperbolic

/-!
# Rare growth at a fixed cut

Section 11.1 and formula (11.6) of the manuscript.

* `rare_growth` is Lemma 11.2: if `d(u_j(z_I)) ≤ σ + 2ϱ₀` at an arc `I` of a tree with the caps
  (10.1), then the arcs `Q ⊆ I` of the tree with `d(u_j(z_Q)) ≥ t` cover a set of measure at
  most `C₈ e^{(1+δ)σ - t} |I|`, `C₈ = 4 C₅ e^{2ϱ₀}`. It is Lemma 5.2 (`ArcWeakType`) for the
  positive harmonic function `𝖯_j`.
* `dH_fwd_center_le_of_parent` is (11.6): a forward height below `σ` at the parent is at most
  `σ + 2ϱ₀` at the arc, by the Schwarz–Pick lemma and (5.1).
-/

@[expose] public section

noncomputable section

open ComplexConjugate MeasureTheory Metric
open scoped ENNReal

namespace StrongCarleson

variable {α : ℕ → ℂ}

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

/-- The forward responses are complex differentiable on the open disk. -/
theorem differentiableOn_fwd (j : ℕ) : DifferentiableOn ℂ (fwd α j) (ball 0 1) := fun z hz =>
  (analyticAt_fwd hα j (z := z) (by simpa using (mem_ball_zero_iff.mp hz).le)).differentiableAt
    |>.differentiableWithinAt

/-- The forward responses map the open disk into itself. -/
theorem mapsTo_fwd (j : ℕ) : Set.MapsTo (fwd α j) (ball 0 1) (ball 0 1) := fun _ hz =>
  mem_ball_zero_iff.mpr (norm_fwd_lt_one hα j (mem_ball_zero_iff.mp hz).le)

/-- Schwarz–Pick for the forward response: `β(u_j(z), u_j(w)) ≤ β(z, w)`. -/
theorem hdist_fwd_le (j : ℕ) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    hdist (fwd α j z) (fwd α j w) ≤ hdist z w :=
  hdist_map_le (differentiableOn_fwd hα j) (mapsTo_fwd hα j) hz hw

/-- Estimate (11.6): a forward height below `σ` at the parent arc is at most `σ + 2ϱ₀` at the
arc itself. -/
theorem dH_fwd_center_le_of_parent (b : ℕ) {Q : Arc} (hQ : 1 ≤ Q.gen) {σ : ℝ}
    (h : dH (fwd α b Q.parent.center) < σ) : dH (fwd α b Q.center) ≤ σ + 2 * rho0 :=
  dH_le_add_of_hdist_le (norm_fwd_lt_one hα b Q.norm_center_lt_one.le)
    (norm_fwd_lt_one hα b Q.parent.norm_center_lt_one.le) h.le
    ((hdist_fwd_le hα b Q.norm_center_lt_one Q.parent.norm_center_lt_one).trans
      (Arc.hdist_center_parent_center_le hQ))

omit hα in
/-- At the root all forward responses vanish. -/
theorem dH_fwd_root_center (α : ℕ → ℂ) (b : ℕ) : dH (fwd α b Arc.root.center) = 0 := by
  simp

/-- On a tree with the caps (10.1) the mismatch is at most `δσ` at the centers. -/
theorem CappedTree.Dmis_le {N : ℕ} {δ σ : ℝ} {𝒯 : Finset Arc} (hT : CappedTree α N δ σ 𝒯)
    {j : ℕ} (hj : j ≤ N) {Q : Arc} (hQ : Q ∈ 𝒯) : Dmis α N j Q.center ≤ δ * σ :=
  (Dmis_le_Gfun hα hj Q.norm_center_lt_one).trans (hT.G_le Q hQ)

set_option linter.unusedVariables false in
/-- Lemma 11.2 (rare growth), with `C₈ = 4 C₅ e^{2ϱ₀}`. The hypotheses `hδ`, `hσ`, `hI` of the
lemma are kept as in the manuscript; the proof does not use them, and `t` is any real number. -/
theorem rare_growth {N : ℕ} {C₅ : ℝ} (hC : 0 < C₅) (h5 : ArcWeakType C₅) {δ σ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) {𝒯 : Finset Arc} (hT : CappedTree α N δ σ 𝒯) {j : ℕ}
    (hj : j ≤ N) {I : Arc} (hI : I ∈ 𝒯) (hjI : dH (fwd α j I.center) ≤ σ + 2 * rho0) (t : ℝ) :
    mT (⋃ Q ∈ {Q : Arc | Q ∈ 𝒯 ∧ Q ≤ I ∧ t ≤ dH (fwd α j Q.center)}, Q.set) ≤
      ENNReal.ofReal (4 * C₅ * Real.exp (2 * rho0) * Real.exp ((1 + δ) * σ - t) * I.len) := by
  classical
  set 𝒬 : Finset Arc := 𝒯.filter fun Q => Q ≤ I ∧ t ≤ dH (fwd α j Q.center) with h𝒬
  have hset : (⋃ Q ∈ {Q : Arc | Q ∈ 𝒯 ∧ Q ≤ I ∧ t ≤ dH (fwd α j Q.center)}, Q.set) =
      ⋃ Q ∈ 𝒬, Q.set := by
    ext x
    simp [h𝒬]
  rw [hset]
  have hlam : 0 < Real.exp (t - δ * σ) := Real.exp_pos _
  have h𝒬' : ∀ Q ∈ 𝒬, Q ≤ I ∧
      Real.exp (t - δ * σ) ≤ poissonInt (fun x => Pfun α N j (circ x)) Q.center := by
    intro Q hQ
    obtain ⟨hQT, hQI, hQt⟩ : Q ∈ 𝒯 ∧ Q ≤ I ∧ t ≤ dH (fwd α j Q.center) := by
      simpa [h𝒬] using hQ
    refine ⟨hQI, ?_⟩
    rw [poissonInt_Pfun hα N j Q.norm_center_lt_one]
    refine le_trans (Real.exp_le_exp.mpr ?_) (exp_sub_le_Pfun hα hj Q.norm_center_lt_one.le)
    have := hT.Dmis_le hα hj hQT
    linarith
  refine (h5 (fun x => Pfun α N j (circ x)) (continuous_Pfun_circ hα N j)
    (Pfun_circ_nonneg hα N j) I _ hlam 𝒬 h𝒬').trans (ENNReal.ofReal_le_ofReal ?_)
  rw [poissonInt_Pfun hα N j I.norm_center_lt_one, div_le_iff₀ hlam]
  have h1 : Pfun α N j I.center ≤ 4 * Real.exp (σ + 2 * rho0) :=
    (Pfun_le hα N j I.norm_center_lt_one.le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hjI) (by norm_num))
  have e : 4 * C₅ * Real.exp (2 * rho0) * Real.exp ((1 + δ) * σ - t) * I.len *
      Real.exp (t - δ * σ) = C₅ * I.len * (4 * Real.exp (σ + 2 * rho0)) := by
    have e1 : Real.exp (σ + 2 * rho0) =
        Real.exp (2 * rho0) * Real.exp ((1 + δ) * σ - t) * Real.exp (t - δ * σ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [e1]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hC.le I.len_pos.le)

end

end StrongCarleson
