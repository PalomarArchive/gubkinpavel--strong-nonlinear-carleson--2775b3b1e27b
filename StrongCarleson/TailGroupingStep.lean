module

public import StrongCarleson.TailRareGrowth
public import StrongCarleson.Propagation
public import StrongCarleson.Motion
public import StrongCarleson.DyadicGeometry

/-!
# The step of the grouping lemma

Lemma 11.3 of the manuscript, in the form of one application of Lemma 7.1: if two cuts `i`, `j`
are within `θ Λ_W` of each other at an arc `W` of a tree with the caps (10.1), their forward
heights at `z_W` are at most `𝖫 + 2ϱ₀` and the forward heights of the cuts between them are at
most `(1 + C₉)𝖫 + 2ϱ₀`, then `d(u_i(z_Q)) ≤ d(u_j(z_Q)) + C₉𝖫` for all `Q ⊆ W` of the tree.
Here `𝖫 = 10σ`, `θ = e^{-C₇𝖫}`.

The constants are explicit: `C₉ = 4 + ϱ₀` (`groupC9`), `C₁₀ = 2(1 + C₉) + ϱ₀ + 1` (`groupC10`,
both responses at the intermediate cuts have height at most `H = C₁₀𝖫`), and
`C₇ = 2C₁₀ + 2` (`groupC7`), chosen in this order.
-/

@[expose] public section

noncomputable section

open ComplexConjugate MeasureTheory Metric

namespace StrongCarleson

/-- The constant `C₉` of Lemma 11.3. -/
def groupC9 : ℝ := 4 + rho0

/-- The constant `C₁₀` of the proof of Lemma 11.3: the heights of both responses at the
intermediate cuts are at most `C₁₀𝖫`. -/
def groupC10 : ℝ := 2 * (1 + groupC9) + rho0 + 1

/-- The constant `C₇` of (11.1) and Lemma 11.3. -/
def groupC7 : ℝ := 2 * groupC10 + 2

theorem groupC9_pos : 0 < groupC9 := by
  have := rho0_nonneg
  unfold groupC9
  linarith

theorem groupC10_pos : 0 < groupC10 := by
  have := rho0_nonneg
  have := groupC9_pos
  unfold groupC10
  linarith

theorem groupC7_pos : 0 < groupC7 := by
  have := groupC10_pos
  unfold groupC7
  linarith

/-! ### Numerical inequalities for the constants -/

/-- The choice of `C₉`: `2(2𝔯(𝖫 + 2ϱ₀) + 1 + 4𝔯(δσ)) ≤ C₉𝖫`. -/
theorem two_mul_error_le_groupC9 {δ σ : ℝ} (hδ1 : δ ≤ 1) (hσ : 1 ≤ σ) :
    2 * (2 * rr (10 * σ + 2 * rho0) + (1 + 4 * rr (δ * σ))) ≤ groupC9 * (10 * σ) := by
  have h1 := rr_le_half_add_log_two (10 * σ + 2 * rho0)
  have h2 := rr_le_half_add_log_two (δ * σ)
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h4 := rho0_nonneg
  have h5 : δ * σ ≤ σ := by nlinarith
  have h6 : 0 ≤ rho0 * (σ - 1) := mul_nonneg h4 (by linarith)
  unfold groupC9
  nlinarith

/-- The choice of `C₁₀` for the forward heights. -/
theorem fwd_height_le_groupC10 {σ : ℝ} (hσ : 1 ≤ σ) :
    (1 + groupC9) * (10 * σ) + 2 * rho0 ≤ groupC10 * (10 * σ) := by
  have h4 := rho0_nonneg
  have h6 : 0 ≤ rho0 * (σ - 1) := mul_nonneg h4 (by linarith)
  have h7 := groupC9_pos
  have h8 : 0 ≤ groupC9 * (σ - 1) := mul_nonneg h7.le (by linarith)
  unfold groupC10
  nlinarith

/-- The choice of `C₁₀` for the backward heights. -/
theorem bwd_height_le_groupC10 {δ σ : ℝ} (hδ1 : δ ≤ 1) (hσ : 1 ≤ σ) :
    2 * ((1 + groupC9) * (10 * σ) + 2 * rho0) + 2 * (δ * σ) ≤ groupC10 * (10 * σ) := by
  have h4 := rho0_nonneg
  have h5 : δ * σ ≤ σ := by nlinarith
  have h6 : 0 ≤ rho0 * (σ - 1) := mul_nonneg h4 (by linarith)
  unfold groupC10
  nlinarith

/-- The first condition on `C₇`: `2θ ≤ e^{-H}/2`. -/
theorem two_mul_theta_le {σ : ℝ} (hσ : 1 ≤ σ) :
    2 * Real.exp (-groupC7 * (10 * σ)) ≤ Real.exp (-(groupC10 * (10 * σ))) / 2 := by
  have h1 : (4 : ℝ) ≤ Real.exp 3 := by
    have := Real.add_one_le_exp (3 : ℝ)
    linarith
  have h2 : Real.exp 3 * Real.exp (-groupC7 * (10 * σ)) ≤ Real.exp (-(groupC10 * (10 * σ))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := groupC10_pos
    have : 0 ≤ groupC10 * (σ - 1) := mul_nonneg groupC10_pos.le (by linarith)
    unfold groupC7
    nlinarith
  have h3 := Real.exp_pos (-groupC7 * (10 * σ))
  nlinarith

/-- The second condition on `C₇`: `2√2 A θ √H e^H ≤ 1` with `A = 1 + π`, in the form used
with `|i - j| y ≤ θ`. -/
theorem propagation_error_le_one {σ : ℝ} (hσ : 1 ≤ σ) {y d : ℝ} (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hdy : d * y ≤ Real.exp (-groupC7 * (10 * σ))) :
    2 * Real.sqrt 2 * (1 + Real.pi) * d * y * Real.sqrt (groupC10 * (10 * σ)) *
      Real.exp (groupC10 * (10 * σ)) ≤ 1 := by
  set H := groupC10 * (10 * σ) with hH
  have hH0 : 0 ≤ H := mul_nonneg groupC10_pos.le (by linarith)
  have h1 : 2 * Real.sqrt 2 * (1 + Real.pi) ≤ Real.exp 12 := by
    have hs : Real.sqrt 2 ≤ 1.5 := by
      rw [Real.sqrt_le_iff]
      norm_num
    have hs0 := Real.sqrt_nonneg 2
    have hp := Real.pi_lt_d2
    have hp0 := Real.pi_pos
    have := Real.add_one_le_exp (12 : ℝ)
    nlinarith
  have h2 : Real.sqrt H ≤ Real.exp H := by
    rw [Real.sqrt_le_iff]
    refine ⟨(Real.exp_pos _).le, ?_⟩
    have h := Real.add_one_le_exp H
    nlinarith [Real.exp_pos H]
  have h3 : Real.exp 12 * Real.exp (-groupC7 * (10 * σ)) * Real.exp H * Real.exp H ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    refine Real.exp_le_exp.mpr ?_
    rw [hH]
    unfold groupC7
    nlinarith
  have hdy0 : 0 ≤ d * y := mul_nonneg hd hy
  calc 2 * Real.sqrt 2 * (1 + Real.pi) * d * y * Real.sqrt H * Real.exp H
      = 2 * Real.sqrt 2 * (1 + Real.pi) * (d * y) * Real.sqrt H * Real.exp H := by ring
    _ ≤ Real.exp 12 * Real.exp (-groupC7 * (10 * σ)) * Real.exp H * Real.exp H := by
        gcongr
    _ ≤ 1 := h3

/-! ### Geometry of the pair `(Q, W)` -/

/-- `1 - |z_W|² ≤ 2|W|`. -/
theorem Arc.one_sub_norm_center_sq_le (W : Arc) : 1 - ‖W.center‖ ^ 2 ≤ 2 * W.len := by
  rw [W.norm_center]
  nlinarith [W.len_pos]

/-- `|z_Q - z_W| ≤ (1 + π)(1 - |z_W|)` for `Q ⊆ W`. -/
theorem Arc.norm_center_sub_center_le' {Q W : Arc} (h : Q ≤ W) :
    ‖Q.center - W.center‖ ≤ (1 + Real.pi) * (1 - ‖W.center‖) := by
  rw [W.norm_center, sub_sub_cancel]
  refine (Arc.norm_center_sub_center_le h).trans ?_
  have := Real.pi_pos
  exact mul_le_mul_of_nonneg_left (by linarith [Q.len_pos]) (by linarith)

/-- Distinct cuts within `θ Λ_W` of each other: `|W| ≤ θ` and `|i - j| |W| ≤ θ`. -/
theorem Arc.len_le_of_abs_sub_le {W : Arc} {i j : ℕ} (hne : i ≠ j) {θ : ℝ}
    (hij : |(i : ℝ) - j| ≤ θ * 2 ^ W.gen) : W.len ≤ θ ∧ |(i : ℝ) - j| * W.len ≤ θ := by
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    have h : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
    exact_mod_cast h
  have h2 : (0 : ℝ) < 2 ^ W.gen := by positivity
  have h3 : |(i : ℝ) - j| * W.len ≤ θ := by
    rw [Arc.len, ← div_eq_mul_inv, div_le_iff₀ h2]
    exact hij
  refine ⟨?_, h3⟩
  nlinarith [W.len_pos]

/-! ### From distances to heights -/

/-- If `𝔯(a) ≤ 𝔯(s) + r`, then `a ≤ s + 2r`: the function `2 log cosh` is `2`-Lipschitz. -/
theorem le_add_of_rr_le {a s r : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (h : rr a ≤ rr s + r) : a ≤ s + 2 * r :=
  calc a = 2 * Real.log (Real.cosh (rr a)) := (two_log_cosh_rr ha).symm
    _ ≤ 2 * Real.log (Real.cosh (rr s + r)) := two_log_cosh_le (rr_nonneg ha) h
    _ ≤ s + 2 * r := two_log_cosh_rr_add_le hs hr

variable {α : ℕ → ℂ}

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

/-- Consequence of (4.11): `d(s_j) ≤ 2 d(u_j) + 2 𝒟_j`. -/
theorem dH_bwd_le_two_mul {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    dH (bwd α N j z) ≤ 2 * dH (fwd α j z) + 2 * Dmis α N j z := by
  have h := dH_bwd_le_sq hα hj hz
  have ha := dH_nonneg (norm_fwd_lt_one hα j hz)
  have hb := Dmis_nonneg hα hj hz
  nlinarith [sq_nonneg (Real.sqrt (dH (fwd α j z)) - Real.sqrt (Dmis α N j z)),
    Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- The triangle inequality at both cuts: a bound `𝘅_i ≤ 𝘅_j + E` for the distances between
the responses at `z` and `w` gives `d(u_i(z)) ≤ d(u_j(z)) + 2(2𝔯(S) + E)` if both heights at
`w` are at most `S`. -/
theorem dH_fwd_le_of_hdist_le {i j : ℕ} {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) {S E : ℝ}
    (hE : 0 ≤ E) (hi : dH (fwd α i w) ≤ S) (hj : dH (fwd α j w) ≤ S)
    (hx : hdist (fwd α i z) (fwd α i w) ≤ hdist (fwd α j z) (fwd α j w) + E) :
    dH (fwd α i z) ≤ dH (fwd α j z) + 2 * (2 * rr S + E) := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hiz := norm_fwd_lt_one hα i hz
  have hiw := norm_fwd_lt_one hα i hw
  have hjz := norm_fwd_lt_one hα j hz
  have hjw := norm_fwd_lt_one hα j hw
  have t1 := hdist_triangle h0 hiz hiw
  have t2 := hdist_triangle hjz hjw h0
  rw [hdist_zero_left_eq_rr hiz, hdist_zero_left_eq_rr hiw,
    hdist_comm (fwd α i w) (fwd α i z)] at t1
  rw [hdist_comm (fwd α j z) 0, hdist_zero_left_eq_rr hjz, hdist_zero_left_eq_rr hjw] at t2
  have r1 := rr_le_rr hi
  have r2 := rr_le_rr hj
  have hS : 0 ≤ S := (dH_nonneg hiw).trans hi
  have hrS := rr_nonneg hS
  exact le_add_of_rr_le (dH_nonneg hiz) (dH_nonneg hjz) (by linarith) (by linarith)

/-! ### Lemma 7.1 with error at most one -/

/-- Lemma 7.1 forward with error at most one, under the choice of `C₇`. -/
theorem hdist_fwd_le_add_one {σ : ℝ} (hσ : 1 ≤ σ) {W Q : Arc} (hQW : Q ≤ W) {a b : ℕ}
    (hab : a ≤ b) (hlen : W.len ≤ Real.exp (-groupC7 * (10 * σ)))
    (hd : ((b : ℝ) - a) * W.len ≤ Real.exp (-groupC7 * (10 * σ)))
    (hu : ∀ r, a ≤ r → r < b → dH (fwd α (r + 1) W.center) ≤ groupC10 * (10 * σ)) :
    hdist (fwd α b Q.center) (fwd α b W.center) ≤
      hdist (fwd α a Q.center) (fwd α a W.center) + 1 := by
  have hH : 0 < groupC10 * (10 * σ) := mul_pos groupC10_pos (by linarith)
  have hA : (0 : ℝ) ≤ 1 + Real.pi := by linarith [Real.pi_pos]
  have hwH : 1 - ‖W.center‖ ^ 2 ≤ Real.exp (-(groupC10 * (10 * σ))) / 2 :=
    (W.one_sub_norm_center_sq_le.trans (by linarith)).trans (two_mul_theta_le hσ)
  have h := propagation_fwd hα hab W.norm_center_lt_one Q.norm_center_lt_one.le hA hH
    (Arc.norm_center_sub_center_le' hQW) hwH hu
  have hy : 1 - ‖W.center‖ = W.len := by rw [W.norm_center]; ring
  have he := propagation_error_le_one hσ W.len_pos.le (sub_nonneg.mpr (Nat.cast_le.mpr hab)) hd
  rw [hy] at h
  linarith

/-- Lemma 7.1 backward with error at most one, under the choice of `C₇`. -/
theorem hdist_bwd_le_add_one {N : ℕ} {σ : ℝ} (hσ : 1 ≤ σ) {W Q : Arc} (hQW : Q ≤ W)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) (hlen : W.len ≤ Real.exp (-groupC7 * (10 * σ)))
    (hd : ((b : ℝ) - a) * W.len ≤ Real.exp (-groupC7 * (10 * σ)))
    (hs : ∀ r, a ≤ r → r < b → dH (bwd α N (r + 1) W.center) ≤ groupC10 * (10 * σ)) :
    hdist (bwd α N a Q.center) (bwd α N a W.center) ≤
      hdist (bwd α N b Q.center) (bwd α N b W.center) + 1 := by
  have hH : 0 < groupC10 * (10 * σ) := mul_pos groupC10_pos (by linarith)
  have hA : (0 : ℝ) ≤ 1 + Real.pi := by linarith [Real.pi_pos]
  have hwH : 1 - ‖W.center‖ ^ 2 ≤ Real.exp (-(groupC10 * (10 * σ))) / 2 :=
    (W.one_sub_norm_center_sq_le.trans (by linarith)).trans (two_mul_theta_le hσ)
  have h := propagation_bwd hα hab W.norm_center_lt_one Q.norm_center_lt_one.le hA hH
    (Arc.norm_center_sub_center_le' hQW) hwH hb hs
  have hy : 1 - ‖W.center‖ = W.len := by rw [W.norm_center]; ring
  have he := propagation_error_le_one hσ W.len_pos.le (sub_nonneg.mpr (Nat.cast_le.mpr hab)) hd
  rw [hy] at h
  linarith

/-! ### The step of Lemma 11.3 -/

/-- The propagation bound of Lemma 11.3: `𝘅_i ≤ 𝘅_j + 1 + 4𝔯(δσ)` for distinct cuts within
`θ Λ_W` of each other, by Lemma 7.1, (7.2) and the caps (10.1). -/
theorem hdist_fwd_le_add_error {N : ℕ} {δ σ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hσ : 1 ≤ σ)
    {𝒯 : Finset Arc} (hT : CappedTree α N δ σ 𝒯) {W : Arc} (hW : W ∈ 𝒯) {i j : ℕ}
    (hi : i ≤ N) (hj : j ≤ N) (hne : i ≠ j)
    (hij : |(i : ℝ) - j| ≤ Real.exp (-groupC7 * (10 * σ)) * 2 ^ W.gen)
    (hr : ∀ r, min i j ≤ r → r ≤ max i j →
      dH (fwd α r W.center) ≤ (1 + groupC9) * (10 * σ) + 2 * rho0)
    {Q : Arc} (hQ : Q ∈ 𝒯) (hQW : Q ≤ W) :
    hdist (fwd α i Q.center) (fwd α i W.center) ≤
      hdist (fwd α j Q.center) (fwd α j W.center) + (1 + 4 * rr (δ * σ)) := by
  obtain ⟨hlen, hd⟩ := Arc.len_le_of_abs_sub_le hne hij
  have hδσ : 0 ≤ δ * σ := by positivity
  rcases lt_or_gt_of_ne hne with h | h
  · -- `i < j`: propagate the backward responses and compare by (7.2)
    have hd' : ((j : ℝ) - i) * W.len ≤ Real.exp (-groupC7 * (10 * σ)) := by
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.le))] at hd
    have hbw : ∀ r, i ≤ r → r < j → dH (bwd α N (r + 1) W.center) ≤ groupC10 * (10 * σ) := by
      intro r h1 h2
      have hrN : r + 1 ≤ N := by omega
      have e1 := dH_bwd_le_two_mul hα hrN W.norm_center_lt_one.le
      have e2 := hr (r + 1) ((min_le_left i j).trans (by omega))
        (le_trans (by omega) (le_max_right i j))
      have e3 := hT.Dmis_le hα hrN hW
      have e4 := bwd_height_le_groupC10 hδ1 hσ
      linarith
    have h1 := hdist_bwd_le_add_one hα hσ hQW h.le hj hlen hd' hbw
    have h2 := abs_le.mp (abs_hdist_fwd_sub_hdist_bwd hα hi Q.norm_center_lt_one.le
      W.norm_center_lt_one.le)
    have h3 := abs_le.mp (abs_hdist_fwd_sub_hdist_bwd hα hj Q.norm_center_lt_one.le
      W.norm_center_lt_one.le)
    have r1 := rr_le_rr (hT.Dmis_le hα hi hQ)
    have r2 := rr_le_rr (hT.Dmis_le hα hi hW)
    have r3 := rr_le_rr (hT.Dmis_le hα hj hQ)
    have r4 := rr_le_rr (hT.Dmis_le hα hj hW)
    linarith [h2.2, h3.1]
  · -- `j < i`: propagate the forward responses
    have hd' : ((i : ℝ) - j) * W.len ≤ Real.exp (-groupC7 * (10 * σ)) := by
      rwa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.le))] at hd
    have hfw : ∀ r, j ≤ r → r < i → dH (fwd α (r + 1) W.center) ≤ groupC10 * (10 * σ) :=
      fun r h1 h2 => (hr (r + 1) ((min_le_right i j).trans (by omega))
        (le_trans (by omega) (le_max_left i j))).trans (fwd_height_le_groupC10 hσ)
    have h1 := hdist_fwd_le_add_one hα hσ hQW h.le hlen hd' hfw
    linarith [rr_nonneg hδσ]

/-- The step of Lemma 11.3 with the explicit constants `C₉ = groupC9`, `C₇ = groupC7`. -/
theorem grouping_step_explicit {N : ℕ} {δ σ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hσ : 1 ≤ σ)
    {𝒯 : Finset Arc} (hT : CappedTree α N δ σ 𝒯) {W : Arc} (hW : W ∈ 𝒯) {i j : ℕ}
    (hi : i ≤ N) (hj : j ≤ N)
    (hij : |(i : ℝ) - j| ≤ Real.exp (-groupC7 * (10 * σ)) * 2 ^ W.gen)
    (hiW : dH (fwd α i W.center) ≤ 10 * σ + 2 * rho0)
    (hjW : dH (fwd α j W.center) ≤ 10 * σ + 2 * rho0)
    (hr : ∀ r, min i j ≤ r → r ≤ max i j →
      dH (fwd α r W.center) ≤ (1 + groupC9) * (10 * σ) + 2 * rho0)
    {Q : Arc} (hQ : Q ∈ 𝒯) (hQW : Q ≤ W) :
    dH (fwd α i Q.center) ≤ dH (fwd α j Q.center) + groupC9 * (10 * σ) := by
  rcases eq_or_ne i j with rfl | hne
  · have := mul_nonneg groupC9_pos.le (by linarith : (0 : ℝ) ≤ 10 * σ)
    linarith
  have hδσ : 0 ≤ δ * σ := by positivity
  have hx := hdist_fwd_le_add_error hα hδ hδ1 hσ hT hW hi hj hne hij hr hQ hQW
  have h := dH_fwd_le_of_hdist_le hα Q.norm_center_lt_one.le W.norm_center_lt_one.le
    (by linarith [rr_nonneg hδσ]) hiW hjW hx
  exact h.trans (by linarith [two_mul_error_le_groupC9 hδ1 hσ])

end

/-- Lemma 11.3 (grouping), one step: absolute constants `C₉`, `C₇` such that a cut `i` within
`θ Λ_W` of a cut `j` at `W` satisfies `d(u_i(z_Q)) ≤ d(u_j(z_Q)) + C₉𝖫` at all `Q ⊆ W` of the
tree, provided the heights of `i`, `j` at `z_W` are at most `𝖫 + 2ϱ₀` and those of the cuts
between them at most `(1 + C₉)𝖫 + 2ϱ₀`. Here `𝖫 = 10σ`, `θ = e^{-C₇𝖫}`. -/
theorem grouping_step : ∃ C₉ : ℝ, 0 < C₉ ∧ ∃ C₇ : ℝ, 0 < C₇ ∧
    ∀ (α : ℕ → ℂ) (N : ℕ), (∀ j, ‖α j‖ < 1) → ∀ δ σ : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ σ →
    ∀ 𝒯 : Finset Arc, CappedTree α N δ σ 𝒯 → ∀ W ∈ 𝒯, ∀ i j : ℕ, i ≤ N → j ≤ N →
      |(i : ℝ) - j| ≤ Real.exp (-C₇ * (10 * σ)) * 2 ^ W.gen →
      dH (fwd α i W.center) ≤ 10 * σ + 2 * rho0 →
      dH (fwd α j W.center) ≤ 10 * σ + 2 * rho0 →
      (∀ r, min i j ≤ r → r ≤ max i j →
        dH (fwd α r W.center) ≤ (1 + C₉) * (10 * σ) + 2 * rho0) →
      ∀ Q ∈ 𝒯, Q ≤ W → dH (fwd α i Q.center) ≤ dH (fwd α j Q.center) + C₉ * (10 * σ) :=
  ⟨groupC9, groupC9_pos, groupC7, groupC7_pos,
    fun _ _ hα _ _ hδ hδ1 hσ _ hT _ hW _ _ hi hj hij hiW hjW hr _ hQ hQW =>
      grouping_step_explicit hα hδ hδ1 hσ hT hW hi hj hij hiW hjW hr hQ hQW⟩

end StrongCarleson
