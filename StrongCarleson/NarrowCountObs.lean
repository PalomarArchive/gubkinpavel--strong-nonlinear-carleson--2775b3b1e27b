module

public import StrongCarleson.NarrowCountGeom
public import StrongCarleson.Propagation
public import StrongCarleson.MaximalBounds

/-!
# Active cuts and the simultaneous gain (10.3)

Section 10.2 of the manuscript, proof of Lemma 10.2. Fix the number `l` of generations
between an arc `J` and its coarser ancestor `U = J.anc l`. The cut `b` is *active* at `J` if
`d(u_b(z_U)) < σ/4` and `d(u_b(z_J)) ≥ σ` (`NarrowActive`). If moreover `𝖦 ≤ 2^{-10} σ` at
both centers, then both responses travel at least `Ψ(σ)/8` between `z_U` and `z_J`
(`NarrowActive.hdist_fwd_ge`, `NarrowActive.hdist_bwd_ge`), and for every `z ∈ Γ_J` one
observation of the Poisson chain gains at least `a = 2^{-l} σ / 102400` for both endpoint
terms (formula (10.3), `NarrowActive.gain_fwd`, `NarrowActive.gain_bwd`).
-/

@[expose] public section

noncomputable section

open ComplexConjugate MeasureTheory Metric

namespace StrongCarleson

/-- The gain `a = c₂ 2^{-l} σ` of (10.3), with `c₂ = 1/102400`. -/
def obsGain (l : ℕ) (σ : ℝ) : ℝ := (2⁻¹ : ℝ) ^ l * σ / 102400

theorem obsGain_pos (l : ℕ) {σ : ℝ} (hσ : 0 < σ) : 0 < obsGain l σ := by
  unfold obsGain
  positivity

/-- The cut `b` is active at the arc `J`: the forward height is below `σ/4` at the center of
the ancestor `l` generations above `J` and at least `σ` at the center of `J`. -/
def NarrowActive (α : ℕ → ℂ) (σ : ℝ) (l b : ℕ) (J : Arc) : Prop :=
  dH (fwd α b (J.anc l).center) < σ / 4 ∧ σ ≤ dH (fwd α b J.center)

/-- If the forward height is positive at the center of `J`, then `J` is not the root. -/
theorem one_le_gen_of_dH_fwd_pos {α : ℕ → ℂ} {b : ℕ} {J : Arc}
    (h : 0 < dH (fwd α b J.center)) : 1 ≤ J.gen := by
  by_contra hJ
  have h0 : J.gen = 0 := by omega
  rw [Arc.center_eq_zero_iff.mpr h0, fwd_at_zero, dH_zero] at h
  exact lt_irrefl _ h

/-- The ancestor `l` generations above `J` is at most `2^l` times longer. -/
theorem Arc.anc_len_le (J : Arc) (l : ℕ) : (J.anc l).len ≤ 2 ^ l * J.len := by
  rw [Arc.len, Arc.len, Arc.anc_gen, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The length ratio between `J` and its ancestor `l` generations above. -/
theorem Arc.inv_two_pow_le_len_div (J : Arc) (l : ℕ) :
    (2⁻¹ : ℝ) ^ l / 400 ≤ J.len / (400 * (J.anc l).len) := by
  have hU := (J.anc l).len_pos
  have h := J.anc_len_le l
  rw [div_le_div_iff₀ (by norm_num) (by positivity), inv_pow]
  have h2 : ((2 : ℝ) ^ l)⁻¹ * (J.anc l).len ≤ J.len := by
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h
  nlinarith

/-- If two points of the disk are at hyperbolic distance at least `Ψ(σ)/8`, then every point
of the disk is at `d`-distance at least `σ/256` from one of them (by (2.8)). -/
theorem dd_ge_or_dd_ge {p q₁ q₂ : ℂ} (hp : ‖p‖ < 1) (hq₁ : ‖q₁‖ < 1) (hq₂ : ‖q₂‖ < 1) {σ : ℝ}
    (hσ : 0 ≤ σ) (h : Psi σ / 8 ≤ hdist q₁ q₂) : σ / 256 ≤ dd p q₁ ∨ σ / 256 ≤ dd p q₂ := by
  have htri := hdist_triangle hq₁ hq₂ hp
  rw [hdist_comm q₁ p] at htri
  have hcase : 1 / 16 * Psi σ ≤ hdist p q₁ ∨ 1 / 16 * Psi σ ≤ hdist p q₂ := by
    by_contra hcon
    push Not at hcon
    linarith
  rcases hcase with h1 | h1
  · left
    have := dd_ge_of_hdist_ge hp hq₁ (by norm_num) (by norm_num) hσ h1
    linarith
  · right
    have := dd_ge_of_hdist_ge hp hq₂ (by norm_num) (by norm_num) hσ h1
    linarith

/-- `2 𝔯(2^{-10} σ) ≤ Ψ(σ)/16`. -/
theorem two_mul_rr_le {σ : ℝ} (hσ : 0 ≤ σ) : 2 * rr ((2⁻¹ : ℝ) ^ 10 * σ) ≤ Psi σ / 16 := by
  have h1 : rr ((2⁻¹ : ℝ) ^ 10 * σ) ≤ Psi ((2⁻¹ : ℝ) ^ 10 * σ) := rr_le_Psi (by positivity)
  have h2 := Psi_mul_le (c := (2⁻¹ : ℝ) ^ 10) (by positivity) hσ
  have h3 : Real.sqrt ((2⁻¹ : ℝ) ^ 10) = (2⁻¹ : ℝ) ^ 5 := by
    rw [show ((2⁻¹ : ℝ) ^ 10) = ((2⁻¹ : ℝ) ^ 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [h3, max_eq_right (by norm_num)] at h2
  have h4 := Psi_nonneg hσ
  norm_num at h2
  linarith

variable {α : ℕ → ℂ}

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

namespace NarrowActive

variable {σ : ℝ} {l b : ℕ} {J : Arc}

omit hα in
/-- An arc with an active cut is not the root. -/
theorem one_le_gen (hσ : 0 < σ) (h : NarrowActive α σ l b J) : 1 ≤ J.gen :=
  one_le_gen_of_dH_fwd_pos (hσ.trans_le h.2)

/-- The forward response of an active cut moves by at least `3Ψ(σ)/16` between the two
centers. -/
theorem hdist_fwd_ge (hσ : 0 ≤ σ) (h : NarrowActive α σ l b J) :
    3 / 16 * Psi σ ≤ hdist (fwd α b (J.anc l).center) (fwd α b J.center) := by
  have hU := norm_fwd_lt_one hα b (J.anc l).norm_center_lt_one.le
  have hJ := norm_fwd_lt_one hα b J.norm_center_lt_one.le
  have htri := hdist_triangle (p := 0) (by simp) hJ hU
  rw [hdist_zero_left_eq_rr hJ, hdist_zero_left_eq_rr hU] at htri
  have h1 := rr_le_rr h.2
  have h2 := rr_le_rr h.1.le
  have h3 := rr_sub_rr_quarter hσ
  linarith

/-- The backward response of an active cut moves by at least `Ψ(σ)/8` between the two
centers, if the mismatch is at most `2^{-10} σ` at both of them. -/
theorem hdist_bwd_ge {N : ℕ} (hb : b ≤ N) (hσ : 0 ≤ σ) (h : NarrowActive α σ l b J)
    (hDU : Dmis α N b (J.anc l).center ≤ (2⁻¹ : ℝ) ^ 10 * σ)
    (hDJ : Dmis α N b J.center ≤ (2⁻¹ : ℝ) ^ 10 * σ) :
    Psi σ / 8 ≤ hdist (bwd α N b (J.anc l).center) (bwd α N b J.center) := by
  have h1 := abs_hdist_fwd_sub_hdist_bwd hα hb (J.anc l).norm_center_lt_one.le
    J.norm_center_lt_one.le
  have h2 := rr_le_rr hDU
  have h3 := rr_le_rr hDJ
  have h4 := two_mul_rr_le hσ
  have h5 := h.hdist_fwd_ge hα hσ
  have h6 := (abs_le.mp h1).2
  linarith

/-- Formula (10.3) for the forward response: at every point of `Γ_J` one observation gains at
least `a` for `-F_b`. -/
theorem gain_fwd (hσ : 0 ≤ σ) (h : NarrowActive α σ l b J) {z : ℂ} (hz : z ∈ J.cone) :
    obsGain l σ ≤ Ffun α b z - stepAvg J.gen (Ffun α b) z := by
  have hp := norm_fwd_lt_one hα b (Arc.norm_lt_one_of_mem_cone hz).le
  have hU := norm_fwd_lt_one hα b (J.anc l).norm_center_lt_one.le
  have hJ := norm_fwd_lt_one hα b J.norm_center_lt_one.le
  have hd : Psi σ / 8 ≤ hdist (fwd α b (J.anc l).center) (fwd α b J.center) := by
    have := h.hdist_fwd_ge hα hσ
    have := Psi_nonneg hσ
    linarith
  have hl : (0 : ℝ) < (2⁻¹ : ℝ) ^ l := by positivity
  have hl1 : ((2⁻¹ : ℝ) ^ l) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rcases dd_ge_or_dd_ge hp hU hJ hσ hd with h1 | h1
  · have h2 := obs_gain_fwd hα b (J.le_anc l) hz
    have h3 := J.inv_two_pow_le_len_div l
    have h4 : (2⁻¹ : ℝ) ^ l / 400 * (σ / 256) ≤
        J.len / (400 * (J.anc l).len) * dd (fwd α b z) (fwd α b (J.anc l).center) :=
      mul_le_mul h3 h1 (by positivity) (le_trans (by positivity) h3)
    rw [obsGain]
    linarith
  · have h2 := obs_gain_fwd hα b (le_refl J) hz
    have h3 : (2⁻¹ : ℝ) ^ l / 400 ≤ J.len / (400 * J.len) := by
      rw [div_mul_eq_div_div_swap, div_self J.len_pos.ne']
      linarith
    have h4 : (2⁻¹ : ℝ) ^ l / 400 * (σ / 256) ≤
        J.len / (400 * J.len) * dd (fwd α b z) (fwd α b J.center) :=
      mul_le_mul h3 h1 (by positivity) (le_trans (by positivity) h3)
    rw [obsGain]
    linarith

/-- Formula (10.3) for the backward response: at every point of `Γ_J` one observation gains
at least `a` for `R_b`. -/
theorem gain_bwd {N : ℕ} (hb : b ≤ N) (hσ : 0 ≤ σ) (h : NarrowActive α σ l b J)
    (hDU : Dmis α N b (J.anc l).center ≤ (2⁻¹ : ℝ) ^ 10 * σ)
    (hDJ : Dmis α N b J.center ≤ (2⁻¹ : ℝ) ^ 10 * σ) {z : ℂ} (hz : z ∈ J.cone) :
    obsGain l σ ≤ stepAvg J.gen (Rfun α N b) z - Rfun α N b z := by
  have hp := norm_bwd_lt_one hα N b (Arc.norm_lt_one_of_mem_cone hz).le
  have hU := norm_bwd_lt_one hα N b (J.anc l).norm_center_lt_one.le
  have hJ := norm_bwd_lt_one hα N b J.norm_center_lt_one.le
  have hd := h.hdist_bwd_ge hα hb hσ hDU hDJ
  have hl : (0 : ℝ) < (2⁻¹ : ℝ) ^ l := by positivity
  have hl1 : ((2⁻¹ : ℝ) ^ l) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rcases dd_ge_or_dd_ge hp hU hJ hσ hd with h1 | h1
  · have h2 := obs_gain_bwd hα N b (J.le_anc l) hz
    have h3 := J.inv_two_pow_le_len_div l
    have h4 : (2⁻¹ : ℝ) ^ l / 400 * (σ / 256) ≤
        J.len / (400 * (J.anc l).len) * dd (bwd α N b z) (bwd α N b (J.anc l).center) :=
      mul_le_mul h3 h1 (by positivity) (le_trans (by positivity) h3)
    rw [obsGain]
    linarith
  · have h2 := obs_gain_bwd hα N b (le_refl J) hz
    have h3 : (2⁻¹ : ℝ) ^ l / 400 ≤ J.len / (400 * J.len) := by
      rw [div_mul_eq_div_div_swap, div_self J.len_pos.ne']
      linarith
    have h4 : (2⁻¹ : ℝ) ^ l / 400 * (σ / 256) ≤
        J.len / (400 * J.len) * dd (bwd α N b z) (bwd α N b J.center) :=
      mul_le_mul h3 h1 (by positivity) (le_trans (by positivity) h3)
    rw [obsGain]
    linarith

end NarrowActive

end

end StrongCarleson
