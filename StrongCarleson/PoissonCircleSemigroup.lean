module

public import StrongCarleson.PoissonCircleBasic

/-!
# Reproduction of harmonic functions, continuity and the semigroup property

* `circleAverage_poissonKernel_smul_of_harmonicOnNhd`, `poissonInt_harmonic`: the Poisson
  formula for vector-valued harmonic functions (Mathlib states it for real-valued ones);
* `continuousOn_poissonInt`: the Poisson integral is continuous in the open disk;
* `circleAverage_poissonKernel_smul_poissonInt`: the Poisson integral reproduces itself from
  its values on any circle `|z| = r < 1` (the semigroup property of the Poisson kernel);
* `subMean_poissonInt`, `superMean_poissonInt`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric InnerProductSpace
open scoped Topology

namespace StrongCarleson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The Poisson formula for vector-valued harmonic functions -/

/-- The **Poisson integral formula** for harmonic functions with values in a Banach space. -/
theorem circleAverage_poissonKernel_smul_of_harmonicOnNhd [CompleteSpace E] {f : ℂ → E}
    {c w : ℂ} {R : ℝ} (hf : HarmonicOnNhd f (closedBall c R)) (hw : w ∈ ball c R) :
    Real.circleAverage (poissonKernel c w • f) c R = f w := by
  have hR : 0 < R := pos_of_mem_ball hw
  have hci : CircleIntegrable (poissonKernel c w • f) c R := by
    refine ContinuousOn.circleIntegrable' (ContinuousOn.smul ?_ ?_)
    · refine continuousOn_poissonKernel_sphere fun h => ?_
      rw [abs_of_pos hR, mem_sphere] at h
      exact (mem_ball.mp hw).ne h
    · intro z hz
      rw [abs_of_pos hR] at hz
      exact (hf z (sphere_subset_closedBall hz)).1.continuousAt.continuousWithinAt
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro L
  rw [← L.circleAverage_comp_comm hci]
  have he : (L ∘ (poissonKernel c w • f)) = poissonKernel c w • (L ∘ f) := by
    ext z
    simp
  rw [he]
  exact (hf.comp_CLM L).circleAverage_poissonKernel_smul hw

/-- A function harmonic in a neighbourhood of the closed unit disk is the Poisson integral of
its boundary values. -/
theorem poissonInt_harmonic [CompleteSpace E] {f : ℂ → E}
    (hf : HarmonicOnNhd f (closedBall 0 1)) {w : ℂ} (hw : ‖w‖ < 1) :
    poissonInt (fun x => f (circ x)) w = f w := by
  rw [← circleAverage_poissonKernel_smul_one]
  exact circleAverage_poissonKernel_smul_of_harmonicOnNhd hf (by simpa using hw)

/-! ### Continuity -/

theorem norm_mul_circ (r : ℝ) (x : UnitAddCircle) : ‖(r : ℂ) * circ x‖ = |r| := by
  rw [norm_mul, Complex.norm_real, norm_circ, mul_one, Real.norm_eq_abs]

/-- The Poisson integral is continuous at every point of the open disk. -/
theorem continuousAt_poissonInt (φ : UnitAddCircle → E) {w₀ : ℂ} (hw₀ : ‖w₀‖ < 1) :
    ContinuousAt (poissonInt φ) w₀ := by
  have hmem : ball (0 : ℂ) 1 ∈ 𝓝 w₀ := isOpen_ball.mem_nhds (by simpa using hw₀)
  by_cases hφ : Integrable φ mT
  swap
  · have h0 : poissonInt φ =ᶠ[𝓝 w₀] fun _ => 0 := by
      filter_upwards [hmem] with w hw
      exact poissonInt_of_not_integrable (by simpa using hw) hφ
    exact continuousAt_const.congr h0.symm
  obtain ⟨ρ, hρ0, hρ1⟩ := exists_between hw₀
  have hnhds : ∀ᶠ w in 𝓝 w₀, ‖w‖ < ρ :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hρ0
  change ContinuousAt (fun w => ∫ x, poissonKernel 0 w (circ x) • φ x ∂mT) w₀
  refine continuousAt_of_dominated (bound := fun x => (1 + ρ) / (1 - ρ) * ‖φ x‖) ?_ ?_ ?_ ?_
  · filter_upwards [hnhds] with w hw
    exact (integrable_poissonKernel_smul (hw.trans hρ1) hφ).aestronglyMeasurable
  · filter_upwards [hnhds] with w hw
    refine ae_of_all _ fun x => ?_
    rw [norm_smul, Real.norm_of_nonneg (poissonKernel_circ_nonneg (hw.trans hρ1) x)]
    exact mul_le_mul_of_nonneg_right (poissonKernel_circ_le_of_norm_le hw.le hρ1 x)
      (norm_nonneg _)
  · exact hφ.norm.const_mul _
  · refine ae_of_all _ fun x => ?_
    exact ((continuousOn_poissonKernel_circ_left x).continuousAt hmem).smul continuousAt_const

/-- The Poisson integral is continuous in the open disk. -/
theorem continuousOn_poissonInt (φ : UnitAddCircle → E) :
    ContinuousOn (poissonInt φ) (ball (0 : ℂ) 1) := fun _ hw =>
  (continuousAt_poissonInt φ (by simpa using hw)).continuousWithinAt

/-- The restriction of the Poisson integral to a circle `|z| = r < 1` is continuous. -/
theorem continuous_poissonInt_mul_circ (φ : UnitAddCircle → E) {r : ℝ} (hr : |r| < 1) :
    Continuous fun x : UnitAddCircle => poissonInt φ (r * circ x) :=
  (continuousOn_poissonInt φ).comp_continuous (by fun_prop [continuous_circ]) fun x => by
    simpa [norm_mul_circ] using hr

/-! ### The semigroup property -/

/-- The Poisson kernel reproduces itself: `∫ P(u,y) P(r e(y), x) dm(y) = P(ru, x)`. -/
theorem integral_poissonKernel_mul_poissonKernel {r : ℝ} (hr0 : 0 < r) (hr : r < 1) {u : ℂ}
    (hu : ‖u‖ < 1) (x : UnitAddCircle) :
    ∫ y, poissonKernel 0 u (circ y) * poissonKernel 0 (r * circ y) (circ x) ∂mT =
      poissonKernel 0 (r * u) (circ x) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hw : ‖(r : ℂ) * u‖ < r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith
  have h := WeakCarleson.poissonTransition_comp (u := circ x) hw (by rw [norm_circ]; exact hr)
  rw [circleAverage_poissonKernel_smul hr0, mul_div_cancel_left₀ _ hrc] at h
  exact h

theorem continuous_poissonKernel_mul_circ_circ {r : ℝ} (hr : |r| < 1) :
    Continuous fun p : UnitAddCircle × UnitAddCircle =>
      poissonKernel 0 (r * circ p.1) (circ p.2) :=
  continuousOn_poissonKernel_circ.comp_continuous
    (f := fun p : UnitAddCircle × UnitAddCircle => ((r : ℂ) * circ p.1, p.2))
    ((continuous_const.mul (continuous_circ.comp continuous_fst)).prodMk continuous_snd)
    fun p => ⟨by simpa [norm_mul_circ] using hr, Set.mem_univ _⟩

/-- Integrability on the product, for Fubini's theorem in the semigroup property. -/
theorem integrable_poissonKernel_poissonKernel_smul {r : ℝ} (hr0 : 0 < r) (hr : r < 1) {u : ℂ}
    (hu : ‖u‖ < 1) {φ : UnitAddCircle → E} (hφ : Integrable φ mT) :
    Integrable (fun p : UnitAddCircle × UnitAddCircle =>
      (poissonKernel 0 u (circ p.1) * poissonKernel 0 (r * circ p.1) (circ p.2)) • φ p.2)
      (mT.prod mT) := by
  have hr' : |r| < 1 := by rwa [abs_of_pos hr0]
  have hc : Continuous fun p : UnitAddCircle × UnitAddCircle =>
      poissonKernel 0 u (circ p.1) * poissonKernel 0 (r * circ p.1) (circ p.2) :=
    ((continuous_poissonKernel_circ hu).comp continuous_fst).mul
      (continuous_poissonKernel_mul_circ_circ hr')
  refine (hφ.comp_snd mT).bdd_smul ((1 + ‖u‖) / (1 - ‖u‖) * ((1 + r) / (1 - r)))
    hc.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have hn : ‖(r : ℂ) * circ p.1‖ ≤ r := by rw [norm_mul_circ, abs_of_pos hr0]
  have h1 := poissonKernel_circ_le hu p.1
  have h2 := poissonKernel_circ_le_of_norm_le hn hr p.2
  have h3 := poissonKernel_circ_nonneg hu p.1
  have h4 := poissonKernel_circ_nonneg (hn.trans_lt hr) p.2
  rw [Real.norm_of_nonneg (mul_nonneg h3 h4)]
  exact mul_le_mul h1 h2 h4 (h3.trans h1)

/-- The semigroup property in terms of Poisson integrals:
`P[P[φ](r ·)](u) = P[φ](ru)` for `0 < r < 1`. -/
theorem poissonInt_poissonInt_mul_circ [CompleteSpace E] {r : ℝ} (hr0 : 0 < r) (hr : r < 1)
    {u : ℂ} (hu : ‖u‖ < 1) {φ : UnitAddCircle → E} (hφ : Integrable φ mT) :
    poissonInt (fun y => poissonInt φ (r * circ y)) u = poissonInt φ (r * u) := by
  have hint := integrable_poissonKernel_poissonKernel_smul hr0 hr hu hφ
  calc poissonInt (fun y => poissonInt φ (r * circ y)) u
      = ∫ y, ∫ x, (poissonKernel 0 u (circ y) * poissonKernel 0 (r * circ y) (circ x)) • φ x
          ∂mT ∂mT := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [poissonInt, ← integral_smul, smul_smul]
    _ = ∫ x, ∫ y, (poissonKernel 0 u (circ y) * poissonKernel 0 (r * circ y) (circ x)) • φ x
          ∂mT ∂mT := integral_integral_swap hint
    _ = poissonInt φ (r * u) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [integral_smul_const, integral_poissonKernel_mul_poissonKernel hr0 hr hu]

/-- **Semigroup property** (mean value property of Poisson integrals): the Poisson integral
is recovered from its values on the circle `|z| = r < 1` by the Poisson formula. -/
theorem circleAverage_poissonKernel_smul_poissonInt (φ : UnitAddCircle → E) {r : ℝ}
    (hr : r < 1) {w : ℂ} (hw : ‖w‖ < r) :
    Real.circleAverage (poissonKernel 0 w • poissonInt φ) 0 r = poissonInt φ w := by
  have hr0 : 0 < r := (norm_nonneg w).trans_lt hw
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hu : ‖w / r‖ < 1 := by
    rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_lt_one hr0]
  rw [circleAverage_poissonKernel_smul hr0]
  by_cases hE : CompleteSpace E
  swap
  · simp only [poissonInt, integral_of_not_completeSpace hE]
  by_cases hφ : Integrable φ mT
  swap
  · have h0 : (fun x : UnitAddCircle => poissonInt φ (r * circ x)) = fun _ => 0 :=
      funext fun x => poissonInt_of_not_integrable
        (by rw [norm_mul_circ, abs_of_pos hr0]; exact hr) hφ
    rw [poissonInt_of_not_integrable (hw.trans hr) hφ, h0, poissonInt_zero]
  rw [poissonInt_poissonInt_mul_circ hr0 hr hu hφ, mul_div_cancel₀ _ hrc]

/-- The Poisson integral of a real function satisfies the sub-mean value inequality (with
equality). -/
theorem subMean_poissonInt (φ : UnitAddCircle → ℝ) : SubMean (poissonInt φ) :=
  fun _ _ hr hw => (circleAverage_poissonKernel_smul_poissonInt φ hr hw).ge

/-- The Poisson integral of a real function satisfies the super-mean value inequality (with
equality). -/
theorem superMean_poissonInt (φ : UnitAddCircle → ℝ) : SuperMean (poissonInt φ) := by
  have h : (fun z => -poissonInt φ z) = poissonInt fun x => -φ x :=
    funext fun z => (poissonInt_neg φ z).symm
  rw [SuperMean, h]
  exact subMean_poissonInt _

end StrongCarleson
