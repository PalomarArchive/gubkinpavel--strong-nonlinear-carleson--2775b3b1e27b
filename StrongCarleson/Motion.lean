module

public import StrongCarleson.EntropyHarmonic
public import StrongCarleson.HyperbolicRr
public import StrongCarleson.TestDefs
public import StrongCarleson.DyadicArcs
public import StrongCarleson.HarnackBall

/-!
# A passing test freezes the responses

Section 7.3 of the manuscript. If the cut `j` passes the test of cost `q` at the dyadic arc `J`,
then on the hyperbolic ball of radius `ϱ` about the center `z_J` both responses stay within
hyperbolic distance `C'_ϱ Ψ(q)` of their values at `z_J`, with `C'_ϱ = 2 𝖧_ϱ` (Lemma 7.2,
inequality (7.3)).

* `motionFn α N j q J` is the harmonic function
  `𝔟(ξ) = d(𝔭, u_j(ξ)) + d(𝔳, s_j(ξ)) - 𝒟_j(ξ) + q`, `𝔭 = u_j(z_J)`, `𝔳 = s_j(z_J)`;
* `motion_dd` is the intermediate bound `d(𝔭, u_j(z)) + d(𝔳, s_j(z)) ≤ 𝖧_ϱ q`;
* `motion` is Lemma 7.2.
-/

@[expose] public section

noncomputable section

open ComplexConjugate InnerProductSpace Metric

namespace StrongCarleson

/-! ## The center of a dyadic arc -/

/-- `|z_J| = 1 - |J|`. -/
theorem Arc.norm_center' (J : Arc) : ‖J.center‖ = 1 - J.len := by
  have h : 0 ≤ 1 - J.len := by linarith [J.len_le_one]
  rw [Arc.center, norm_mul, Complex.norm_real, Real.norm_of_nonneg h, Arc.mid, norm_circ, mul_one]

/-- The center `z_J` lies in the open unit disk. -/
theorem Arc.norm_center_lt_one' (J : Arc) : ‖J.center‖ < 1 := by
  rw [J.norm_center']
  linarith [J.len_pos]

/-- The center `z_J` lies in the ball `𝔹_J`. -/
theorem Arc.center_mem_testBall' {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (J : Arc) : J.center ∈ testBall ϱ J := by
  refine ⟨J.norm_center_lt_one', ?_⟩
  rw [hdist_self]
  linarith

/-- A point at hyperbolic distance at most `ϱ` from `z_J` lies in the ball `𝔹_J`. -/
theorem mem_testBall_of_hdist_le' {ϱ : ℝ} {J : Arc} {z : ℂ} (hz : ‖z‖ < 1)
    (hzJ : hdist z J.center ≤ ϱ) : z ∈ testBall ϱ J :=
  ⟨hz, by linarith⟩

/-! ## From `d` to `β` -/

/-- If `d(p,p') + d(v,v') ≤ K q` with `K ≥ 1`, then `β(p,p') + β(v,v') ≤ 2 K Ψ(q)`:
`β = 𝔯(d)` and `𝔯(K q) ≤ Ψ(K q) ≤ K Ψ(q)`. -/
theorem hdist_add_hdist_le_of_dd_add_dd_le {p p' v v' : ℂ} (hp : ‖p‖ < 1) (hp' : ‖p'‖ < 1)
    (hv : ‖v‖ < 1) (hv' : ‖v'‖ < 1) {K q : ℝ} (hK : 1 ≤ K) (hq : 0 ≤ q)
    (h : dd p p' + dd v v' ≤ K * q) : hdist p p' + hdist v v' ≤ 2 * K * Psi q := by
  have h0 : 0 ≤ K := by linarith
  have hmax : max K (Real.sqrt K) = K :=
    max_eq_left (Real.sqrt_le_iff.mpr ⟨h0, by nlinarith⟩)
  have hrr : rr (K * q) ≤ K * Psi q := by
    have h1 := rr_le_Psi (mul_nonneg h0 hq)
    have h2 := Psi_mul_le h0 hq
    rw [hmax] at h2
    linarith
  have h1 : hdist p p' ≤ rr (K * q) := by
    rw [hdist_eq_rr_dd hp hp']
    exact rr_le_rr (by linarith [dd_nonneg hv hv'])
  have h2 : hdist v v' ≤ rr (K * q) := by
    rw [hdist_eq_rr_dd hv hv']
    exact rr_le_rr (by linarith [dd_nonneg hp hp'])
  linarith

/-- `𝖧_ϱ ≥ 1` for `ϱ ≥ 0`. -/
theorem one_le_harnackConst {ϱ : ℝ} (hϱ : 0 ≤ ϱ) : 1 ≤ harnackConst ϱ := by
  have hs : 0 < Real.sinh 2 := Real.sinh_pos_iff.mpr two_pos
  have h1 : Real.cosh 2 ≤ Real.cosh (ϱ + 2) := by
    rw [Real.cosh_le_cosh, abs_of_pos two_pos, abs_of_nonneg (by linarith)]
    linarith
  have h2 : 1 ≤ Real.cosh ϱ := Real.one_le_cosh ϱ
  have h3 : Real.sinh 2 < Real.cosh 2 := Real.sinh_lt_cosh 2
  have h4 : 0 < Real.cosh 2 := Real.cosh_pos 2
  rw [harnackConst, le_div_iff₀ hs]
  nlinarith

/-! ## The harmonic majorant -/

/-- The function `𝔟(ξ) = d(𝔭, u_j(ξ)) + d(𝔳, s_j(ξ)) - 𝒟_j(ξ) + q` from the proof of
Lemma 7.2, with `𝔭 = u_j(z_J)` and `𝔳 = s_j(z_J)`. -/
def motionFn (α : ℕ → ℂ) (N j : ℕ) (q : ℝ) (J : Arc) (ξ : ℂ) : ℝ :=
  dd (fwd α j J.center) (fwd α j ξ) + dd (bwd α N j J.center) (bwd α N j ξ) - Dmis α N j ξ + q

variable {α : ℕ → ℂ}

/-- At the center both distances vanish: `𝔟(z_J) = q - 𝒟_j(z_J)`. -/
theorem motionFn_center (N j : ℕ) (q : ℝ) (J : Arc) :
    motionFn α N j q J J.center = q - Dmis α N j J.center := by
  simp only [motionFn, dd_self]
  ring

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

/-- By (4.4), `𝔟` is harmonic in the open unit disk. -/
theorem harmonicOnNhd_motionFn {N j : ℕ} (hj : j ≤ N) (q : ℝ) (J : Arc) :
    HarmonicOnNhd (motionFn α N j q J) (ball 0 1) := by
  intro ξ hξ
  have hξ1 : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ
  have hc := J.norm_center_lt_one'
  exact (harmonicAt_dd_add_dd_sub_Dmis hα hj hξ1 (norm_fwd_lt_one hα j hc.le)
    (norm_bwd_lt_one hα N j hc.le)).add (harmonicAt_const q)

/-- `𝔟(z_J) ≤ q`. -/
theorem motionFn_center_le {N j : ℕ} (hj : j ≤ N) (q : ℝ) (J : Arc) :
    motionFn α N j q J J.center ≤ q := by
  rw [motionFn_center]
  linarith [Dmis_nonneg hα hj J.norm_center_lt_one'.le]

omit hα in
/-- On the ball `𝔹_J` a passing test gives `𝔟 ≥ d(𝔭, u_j) + d(𝔳, s_j)`. -/
theorem dd_add_dd_le_motionFn {N j : ℕ} {ϱ q : ℝ} {J : Arc} (hpass : Passes α N ϱ q j J)
    {ξ : ℂ} (hξ : ξ ∈ testBall ϱ J) :
    dd (fwd α j J.center) (fwd α j ξ) + dd (bwd α N j J.center) (bwd α N j ξ) ≤
      motionFn α N j q J ξ := by
  have := hpass ξ hξ
  simp only [motionFn]
  linarith

/-- On the ball `𝔹_J` a passing test gives `𝔟 ≥ 0`. -/
theorem motionFn_nonneg {N j : ℕ} {ϱ q : ℝ} {J : Arc} (hpass : Passes α N ϱ q j J)
    {ξ : ℂ} (hξ : ξ ∈ testBall ϱ J) : 0 ≤ motionFn α N j q J ξ :=
  (dd_add_dd_nonneg hα N j hξ.1.le (norm_fwd_lt_one hα j J.norm_center_lt_one'.le)
    (norm_bwd_lt_one hα N j J.norm_center_lt_one'.le)).trans (dd_add_dd_le_motionFn hpass hξ)

/-- Lemma 7.2, the bound for `d`: if `j` passes the test of cost `q` at `J`, then
`d(u_j(z_J), u_j(z)) + d(s_j(z_J), s_j(z)) ≤ 𝖧_ϱ q` for `β(z, z_J) ≤ ϱ`. -/
theorem motion_dd {N j : ℕ} (hj : j ≤ N) {ϱ q : ℝ} (hϱ : 0 ≤ ϱ) {J : Arc}
    (hpass : Passes α N ϱ q j J) {z : ℂ} (hz : ‖z‖ < 1) (hzJ : hdist z J.center ≤ ϱ) :
    dd (fwd α j J.center) (fwd α j z) + dd (bwd α N j J.center) (bwd α N j z) ≤
      harnackConst ϱ * q := by
  have hharm : HarmonicOnNhd (motionFn α N j q J) (testBall ϱ J) :=
    (harmonicOnNhd_motionFn hα hj q J).mono fun ξ hξ => mem_ball_zero_iff.mpr hξ.1
  have hH := harnack_hypBall J.norm_center_lt_one' hϱ hharm
    (fun ξ hξ => motionFn_nonneg hα hpass hξ) hz hzJ
  have h1 := dd_add_dd_le_motionFn hpass (mem_testBall_of_hdist_le' hz hzJ)
  have h2 := mul_le_mul_of_nonneg_left (motionFn_center_le hα hj q J) (harnackConst_pos ϱ).le
  linarith

/-- Lemma 7.2 (motion), inequality (7.3): if `j` passes the test of cost `q` at the dyadic arc
`J`, then for every `z` with `β(z, z_J) ≤ ϱ`
`β(u_j(z), u_j(z_J)) + β(s_j(z), s_j(z_J)) ≤ C'_ϱ Ψ(q)` with `C'_ϱ = 2 𝖧_ϱ`. -/
theorem motion {N j : ℕ} (hj : j ≤ N) {ϱ q : ℝ} (hϱ : 0 ≤ ϱ) (hq : 0 ≤ q) {J : Arc}
    (hpass : Passes α N ϱ q j J) {z : ℂ} (hz : ‖z‖ < 1) (hzJ : hdist z J.center ≤ ϱ) :
    hdist (fwd α j z) (fwd α j J.center) + hdist (bwd α N j z) (bwd α N j J.center) ≤
      2 * harnackConst ϱ * Psi q := by
  have hc := J.norm_center_lt_one'
  rw [hdist_comm (fwd α j z), hdist_comm (bwd α N j z)]
  exact hdist_add_hdist_le_of_dd_add_dd_le (norm_fwd_lt_one hα j hc.le)
    (norm_fwd_lt_one hα j hz.le) (norm_bwd_lt_one hα N j hc.le) (norm_bwd_lt_one hα N j hz.le)
    (one_le_harnackConst hϱ) hq (motion_dd hα hj hϱ hpass hz hzJ)

end

end StrongCarleson
