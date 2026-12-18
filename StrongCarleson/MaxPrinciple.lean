module

public import Mathlib

/-!
# The maximum principle for real harmonic functions

Fact (F3) of Section 2.1 of the manuscript: a function that is harmonic in a bounded open set,
continuous on its closure and nonpositive on the boundary is nonpositive inside. Harmonicity is
`InnerProductSpace.HarmonicOnNhd` from Mathlib, assumed in a neighbourhood of the closure.

The proof uses the mean value property. The set where the maximum over the closure is attained
is compact and does not meet the boundary. At its point with the largest real part the mean
value property forces the function to be equal to the maximum on a small circle, which contains
a point with a larger real part.

* `eq_of_le_of_circleAverage_eq`: a continuous function on a circle that is bounded by its
  circle average is constant on the circle;
* `harmonic_le_of_frontier_le`: the maximum principle with a bound `c` on the boundary;
* `harmonic_nonpos_of_frontier_nonpos`: the maximum principle, (F3).
-/

@[expose] public section

noncomputable section

open Metric InnerProductSpace

namespace StrongCarleson

/-- A continuous function on the circle `sphere c |R|` that is bounded above by `M` and has
circle average `M` is equal to `M` at every point of the circle. -/
theorem eq_of_le_of_circleAverage_eq {f : ℂ → ℝ} {c : ℂ} {R M : ℝ}
    (hf : ContinuousOn f (sphere c |R|)) (hle : ∀ z ∈ sphere c |R|, f z ≤ M)
    (havg : Real.circleAverage f c R = M) (θ : ℝ) : f (circleMap c R θ) = M := by
  have hgc : Continuous fun θ : ℝ => M - f (circleMap c R θ) :=
    continuous_const.sub
      (hf.comp_continuous (continuous_circleMap c R) (circleMap_mem_sphere' c R))
  have hfc : Continuous fun θ : ℝ => f (circleMap c R θ) :=
    hf.comp_continuous (continuous_circleMap c R) (circleMap_mem_sphere' c R)
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hint : ∫ θ in (0 : ℝ)..2 * Real.pi, (M - f (circleMap c R θ)) = 0 := by
    have h1 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f (circleMap c R θ) = M := by
      simpa [Real.circleAverage_def] using havg
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hfc.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have h2 : ∫ θ in (0 : ℝ)..2 * Real.pi, f (circleMap c R θ) = 2 * Real.pi * M := by
      rw [← h1]; field_simp
    linarith
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hpi.le
    (Filter.Eventually.of_forall fun θ => sub_nonneg.2 (hle _ (circleMap_mem_sphere' c R θ)))
    (hgc.intervalIntegrable _ _)).1 hint
  have heq := MeasureTheory.Measure.eqOn_Ioc_of_ae_eq MeasureTheory.volume hae hgc.continuousOn
    continuousOn_const
  have hmem := toIocMod_mem_Ioc hpi 0 θ
  rw [zero_add] at hmem
  have h3 : M - f (circleMap c R (toIocMod hpi 0 θ)) = 0 := heq hmem
  rw [← self_sub_toIocDiv_zsmul, (periodic_circleMap c R).sub_zsmul_eq] at h3
  linarith

/-- The maximum principle, (F3) of the manuscript, with an arbitrary bound: if `h` is harmonic
in a neighbourhood of the closure of a bounded open set `Ω` and `h ≤ c` on the boundary of `Ω`,
then `h ≤ c` in `Ω`. -/
theorem harmonic_le_of_frontier_le {Ω : Set ℂ} {h : ℂ → ℝ} {c : ℝ} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hh : HarmonicOnNhd h (closure Ω))
    (hfr : ∀ z ∈ frontier Ω, h z ≤ c) : ∀ z ∈ Ω, h z ≤ c := by
  intro z hz
  have hK : IsCompact (closure Ω) := hb.isCompact_closure
  have hcont : ContinuousOn h (closure Ω) := hh.continuousOn
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn ⟨z, subset_closure hz⟩ hcont
  by_contra hcon
  have hM : c < h z₀ := (not_le.1 hcon).trans_le (hmax (subset_closure hz))
  have hAcl : IsClosed (closure Ω ∩ h ⁻¹' {h z₀}) :=
    hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hAc : IsCompact (closure Ω ∩ h ⁻¹' {h z₀}) :=
    hK.of_isClosed_subset hAcl Set.inter_subset_left
  obtain ⟨z₁, hz₁, hre⟩ := hAc.exists_isMaxOn ⟨z₀, hz₀, rfl⟩ Complex.continuous_re.continuousOn
  have hz₁Ω : z₁ ∈ Ω := by
    by_contra hnot
    have hfz : z₁ ∈ frontier Ω := ⟨hz₁.1, by rwa [hΩ.interior_eq]⟩
    have h1 := hfr z₁ hfz
    have h2 : h z₁ = h z₀ := hz₁.2
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hz₁Ω)
  have hsub : closedBall z₁ |r| ⊆ closure Ω := by
    rw [abs_of_pos hr]; exact hball.trans subset_closure
  have havg : Real.circleAverage h z₁ r = h z₀ := by
    rw [InnerProductSpace.HarmonicOnNhd.circleAverage_eq (hh.mono hsub)]; exact hz₁.2
  have hpt := eq_of_le_of_circleAverage_eq
    (hcont.mono (sphere_subset_closedBall.trans hsub))
    (fun w hw => hmax (hsub (sphere_subset_closedBall hw))) havg 0
  have hmem : circleMap z₁ r 0 ∈ closure Ω ∩ h ⁻¹' {h z₀} :=
    ⟨hsub (sphere_subset_closedBall (circleMap_mem_sphere' z₁ r 0)), hpt⟩
  have h4 : (circleMap z₁ r 0).re ≤ z₁.re := hre hmem
  simp [circleMap] at h4
  linarith

/-- The maximum principle, (F3) of the manuscript: a function that is harmonic in a
neighbourhood of the closure of a bounded open set and nonpositive on its boundary is
nonpositive inside. -/
theorem harmonic_nonpos_of_frontier_nonpos {Ω : Set ℂ} {h : ℂ → ℝ} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hh : HarmonicOnNhd h (closure Ω))
    (hfr : ∀ z ∈ frontier Ω, h z ≤ 0) : ∀ z ∈ Ω, h z ≤ 0 :=
  harmonic_le_of_frontier_le hΩ hb hh hfr

end StrongCarleson
