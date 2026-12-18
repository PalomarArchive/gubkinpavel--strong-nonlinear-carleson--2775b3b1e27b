module

public import StrongCarleson.Entropy

/-!
# Harmonic combinations of the responses

Formula (4.4) of the manuscript: for fixed points `𝔭`, `𝔳` of the disk the function
`d(𝔭, u_j) + d(𝔳, s_j) - 𝒟_j` is harmonic in the open disk. The same computation shows that
`d(v) - d(𝔭, v)` is harmonic for every analytic `v` with values in the disk.
-/

@[expose] public section

noncomputable section

open ComplexConjugate InnerProductSpace Metric

namespace StrongCarleson

variable {α : ℕ → ℂ}

/-- `d(𝔭, v) - d(v)` is harmonic where `v` is analytic with values in the disk. -/
theorem harmonicAt_dd_sub_dH {v : ℂ → ℂ} {z 𝔭 : ℂ} (hv : AnalyticAt ℂ v z)
    (hvz : ‖v z‖ < 1) (h𝔭 : ‖𝔭‖ < 1) :
    HarmonicAt (fun w => dd 𝔭 (v w) - dH (v w)) z := by
  have h1 : AnalyticAt ℂ (fun w => 1 - conj 𝔭 * v w) z :=
    analyticAt_const.sub (analyticAt_const.mul hv)
  have h2 := harmonicAt_log_norm_sq h1 (one_sub_conj_mul_ne_zero h𝔭 hvz)
  have h3 : HarmonicAt ((fun _ : ℂ => dH 𝔭) + fun w => Real.log (‖1 - conj 𝔭 * v w‖ ^ 2)) z :=
    (harmonicAt_const _).add h2
  refine (harmonicAt_congr_nhds (Filter.Eventually.of_forall fun w => ?_)).mp h3
  simp only [Pi.add_apply, dd, Real.log_pow]
  push_cast
  ring

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

/-- Formula (4.4): `d(𝔭, u_j) + d(𝔳, s_j) - 𝒟_j` is harmonic in the open disk. -/
theorem harmonicAt_dd_add_dd_sub_Dmis {N j : ℕ} (hj : j ≤ N) {z 𝔭 𝔳 : ℂ} (hz : ‖z‖ < 1)
    (h𝔭 : ‖𝔭‖ < 1) (h𝔳 : ‖𝔳‖ < 1) :
    HarmonicAt (fun w => dd 𝔭 (fwd α j w) + dd 𝔳 (bwd α N j w) - Dmis α N j w) z := by
  have hu := analyticAt_fwd hα j hz.le
  have hs := analyticAt_bwd hα N j hz.le
  have h1 := harmonicAt_dd_sub_dH hu (norm_fwd_lt_one hα j hz.le) h𝔭
  have h2 := harmonicAt_dd_sub_dH hs (norm_bwd_lt_one hα N j hz.le) h𝔳
  have h3 := harmonicAt_log_norm_sq (f := fun w => 1 + fwd α j w * bwd α N j w)
    (analyticAt_const.add (hu.mul hs)) (one_add_fwd_mul_bwd_ne_zero hα N j hz.le)
  have h4 := (h1.add h2).sub h3
  refine (harmonicAt_congr_nhds ?_).mp h4
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
  have hw' : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw).le
  simp only [Pi.add_apply, Pi.sub_apply, Dmis_eq_log hα hj hw', Real.log_pow]
  push_cast
  ring

/-- The harmonic function of (4.4) dominates `-𝒟_j`. -/
theorem dd_add_dd_nonneg (N j : ℕ) {z 𝔭 𝔳 : ℂ} (hz : ‖z‖ ≤ 1)
    (h𝔭 : ‖𝔭‖ < 1) (h𝔳 : ‖𝔳‖ < 1) :
    0 ≤ dd 𝔭 (fwd α j z) + dd 𝔳 (bwd α N j z) := by
  have h1 := dd_nonneg h𝔭 (norm_fwd_lt_one hα j hz)
  have h2 := dd_nonneg h𝔳 (norm_bwd_lt_one hα N j hz)
  linarith

end

end StrongCarleson
