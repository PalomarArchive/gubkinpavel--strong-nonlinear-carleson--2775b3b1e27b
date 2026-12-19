module

public import StrongCarleson.DyadicSeparation
public import StrongCarleson.DyadicHyperbolic

/-!
# The Poisson sum of a family of dyadic arcs

Section 8 of the manuscript, proof of Lemma 8.1. For a finite family `𝒥` of dyadic arcs the
function `𝗵_𝒥(z) = ∑_{J ∈ 𝒥} |J| (1 - |z|²) / |z - ζ_J|²` is the Poisson integral of the point
masses `|J| δ_{ζ_J}`. It is harmonic away from the midpoints `ζ_J`, vanishes on the unit circle,
and satisfies the lower bound (8.1) at the center of a common ancestor and the upper bounds
(8.2).
-/

@[expose] public section

noncomputable section

open ComplexConjugate InnerProductSpace Metric

namespace StrongCarleson

/-- The Poisson sum `𝗵_𝒥(z) = ∑_{J ∈ 𝒥} |J| (1 - |z|²) / |z - ζ_J|²`. -/
def hker (𝒥 : Finset Arc) (z : ℂ) : ℝ := ∑ J ∈ 𝒥, J.len * (1 - ‖z‖ ^ 2) / ‖z - J.mid‖ ^ 2

/-- The Poisson kernel as a real part: `Re ((ζ + w) / (ζ - w)) = (1 - |w|²) / |w - ζ|²` for
`|ζ| = 1` (both sides vanish at `w = ζ`). -/
theorem re_add_div_sub {ζ : ℂ} (hζ : ‖ζ‖ = 1) (w : ℂ) :
    ((ζ + w) / (ζ - w)).re = (1 - ‖w‖ ^ 2) / ‖w - ζ‖ ^ 2 := by
  have h1 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    have h := Complex.normSq_eq_norm_sq ζ
    rw [hζ, Complex.normSq_apply] at h
    linarith
  rw [Complex.div_re, ← add_div, norm_sub_rev w ζ, ← Complex.normSq_eq_norm_sq (ζ - w),
    ← Complex.normSq_eq_norm_sq w, Complex.normSq_apply w]
  congr 1
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
  linear_combination h1

/-- `𝗵_𝒥` as a sum of real parts of analytic functions. -/
theorem hker_eq_sum_re (𝒥 : Finset Arc) (z : ℂ) :
    hker 𝒥 z = ∑ J ∈ 𝒥, J.len * ((J.mid + z) / (J.mid - z)).re := by
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [re_add_div_sub J.norm_mid, mul_div_assoc]

/-- `𝗵_𝒥` is harmonic at every point that is not one of the midpoints `ζ_J`. -/
theorem harmonicAt_hker {𝒥 : Finset Arc} {z : ℂ} (hz : ∀ J ∈ 𝒥, z ≠ J.mid) :
    HarmonicAt (hker 𝒥) z := by
  have h1 : HarmonicAt (∑ J ∈ 𝒥, fun w : ℂ => J.len * ((J.mid + w) / (J.mid - w)).re) z := by
    refine Finset.sum_induction _ (fun g : ℂ → ℝ => HarmonicAt g z) (fun _ _ ha hb => ha.add hb)
      (harmonicAt_const (0 : ℝ)) fun J hJ => ?_
    have han : AnalyticAt ℂ (fun w : ℂ => (J.mid + w) / (J.mid - w)) z :=
      (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id)
        (sub_ne_zero.mpr (hz J hJ).symm)
    exact han.harmonicAt_re.const_smul (c := J.len)
  refine (harmonicAt_congr_nhds (Filter.Eventually.of_forall fun w => ?_)).mp h1
  rw [hker_eq_sum_re, Finset.sum_apply]

/-- `𝗵_𝒥` is continuous at every point that is not one of the midpoints `ζ_J`. -/
theorem continuousAt_hker {𝒥 : Finset Arc} {z : ℂ} (hz : ∀ J ∈ 𝒥, z ≠ J.mid) :
    ContinuousAt (hker 𝒥) z :=
  (harmonicAt_hker hz).1.continuousAt

/-- `𝗵_𝒥` vanishes on the unit circle. -/
theorem hker_eq_zero_of_norm_eq_one (𝒥 : Finset Arc) {z : ℂ} (hz : ‖z‖ = 1) : hker 𝒥 z = 0 := by
  simp [hker, hz]

/-- `𝗵_𝒥 ≥ 0` in the closed disk. -/
theorem hker_nonneg (𝒥 : Finset Arc) {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ hker 𝒥 z := by
  refine Finset.sum_nonneg fun J _ => ?_
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h2 := J.len_pos
  positivity

/-- The Poisson sum of the empty family vanishes. -/
@[simp] theorem hker_empty (z : ℂ) : hker ∅ z = 0 := by simp [hker]

/-- The distance from a point of the disk to a point of the circle is at least the depth. -/
theorem one_sub_norm_le_norm_sub_mid (J : Arc) (z : ℂ) : 1 - ‖z‖ ≤ ‖z - J.mid‖ := by
  have h := norm_sub_norm_le J.mid z
  rw [J.norm_mid, norm_sub_rev] at h
  exact h

/-- Estimate (8.1): `∑_{J ∈ 𝒥} |J| ≤ (1 + π)² |J₀| 𝗵_𝒥(z_{J₀})` if all arcs of `𝒥` lie in
`J₀`. -/
theorem sum_len_le_hker_center {𝒥 : Finset Arc} {J₀ : Arc} (h : ∀ J ∈ 𝒥, J ≤ J₀) :
    ∑ J ∈ 𝒥, J.len ≤ (1 + Real.pi) ^ 2 * J₀.len * hker 𝒥 J₀.center := by
  rw [hker, Finset.mul_sum]
  refine Finset.sum_le_sum fun J hJ => ?_
  have hy0 := J₀.len_pos
  have hy1 := J₀.len_le_one
  have hl := J.len_pos
  have hpi := Real.pi_pos
  have hd1 : ‖J₀.center - J.mid‖ ≤ (1 + Real.pi) * J₀.len := by
    rw [J.mid_eq]
    exact Arc.norm_center_sub_circ_le (Arc.set_subset_of_le (h J hJ) J.midPt_mem_set)
  have hd0 : J₀.len ≤ ‖J₀.center - J.mid‖ := by
    have := one_sub_norm_le_norm_sub_mid J J₀.center
    rwa [J₀.norm_center, sub_sub_cancel] at this
  have hd : 0 < ‖J₀.center - J.mid‖ := hy0.trans_le hd0
  have hnum : J₀.len ≤ 1 - ‖J₀.center‖ ^ 2 := by
    rw [J₀.norm_center]; nlinarith
  have hsq : ‖J₀.center - J.mid‖ ^ 2 ≤ ((1 + Real.pi) * J₀.len) ^ 2 :=
    pow_le_pow_left₀ hd.le hd1 2
  rw [show (1 + Real.pi) ^ 2 * J₀.len * (J.len * (1 - ‖J₀.center‖ ^ 2) /
      ‖J₀.center - J.mid‖ ^ 2) = J.len * ((1 + Real.pi) ^ 2 * J₀.len * (1 - ‖J₀.center‖ ^ 2)) /
      ‖J₀.center - J.mid‖ ^ 2 by ring, le_div_iff₀ (by positivity)]
  have h3 : ((1 + Real.pi) * J₀.len) ^ 2 ≤
      (1 + Real.pi) ^ 2 * J₀.len * (1 - ‖J₀.center‖ ^ 2) := by
    rw [mul_pow, sq J₀.len, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hnum (by positivity)
  exact mul_le_mul_of_nonneg_left (hsq.trans h3) hl.le

/-- Estimate (8.2), second part: `𝗵_𝒥(z) ≤ 2 y₀ / (1 - |z|)` if the total length of `𝒥` is at
most `y₀`. -/
theorem hker_le_two_mul_div {𝒥 : Finset Arc} {z : ℂ} {y₀ : ℝ} (hz : ‖z‖ < 1)
    (hsum : ∑ J ∈ 𝒥, J.len ≤ y₀) : hker 𝒥 z ≤ 2 * y₀ / (1 - ‖z‖) := by
  have hy : 0 < 1 - ‖z‖ := by linarith
  have h1 : hker 𝒥 z ≤ ∑ J ∈ 𝒥, J.len * (2 / (1 - ‖z‖)) := by
    refine Finset.sum_le_sum fun J _ => ?_
    have hd := one_sub_norm_le_norm_sub_mid J z
    have hl := J.len_pos
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hl.le
    have hdpos : 0 < ‖z - J.mid‖ := hy.trans_le hd
    rw [div_le_div_iff₀ (by positivity) hy]
    have h2 : (1 - ‖z‖) ^ 2 ≤ ‖z - J.mid‖ ^ 2 := pow_le_pow_left₀ hy.le hd 2
    nlinarith [norm_nonneg z]
  rw [← Finset.sum_mul] at h1
  calc hker 𝒥 z ≤ (∑ J ∈ 𝒥, J.len) * (2 / (1 - ‖z‖)) := h1
    _ ≤ y₀ * (2 / (1 - ‖z‖)) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = 2 * y₀ / (1 - ‖z‖) := by ring

end StrongCarleson
