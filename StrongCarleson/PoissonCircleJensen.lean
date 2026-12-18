module

public import StrongCarleson.PoissonCircleSemigroup

/-!
# Harmonic measure and Jensen's inequality for Poisson integrals

* `poissonMeasure w` is the harmonic measure `ω_w = P(w, ·) dm`, a probability measure with
  `∫ φ dω_w = poissonInt φ w`;
* `convexOn_map_poissonInt_le`: Jensen's inequality `g(P[φ]) ≤ P[g ∘ φ]`;
* `rpow_poissonInt_le`, `norm_poissonInt_rpow_le`, `norm_poissonInt_sq_le`:
  `P[φ]^p ≤ P[φ^p]` and `‖P[φ]‖^p ≤ P[‖φ‖^p]` for `p ≥ 1`;
* `poissonInt_rpow_inv_le`: monotonicity of the power means `P[φ^s]^{1/s}` in `s`, with the two
  cases used in Section 5: `poissonInt_sqrt_sq_le`, `poissonInt_rpow_three_quarters_le`;
* `subMean_norm_poissonInt_rpow`, `subMean_norm_poissonInt_sq`: `‖P[W]‖^p` satisfies the
  sub-mean value inequality.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal

namespace StrongCarleson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Harmonic measure -/

/-- The harmonic measure `ω_w = P(w, ·) dm` of the point `w` of the unit disk. -/
def poissonMeasure (w : ℂ) : Measure UnitAddCircle :=
  mT.withDensity fun x => ENNReal.ofReal (poissonKernel 0 w (circ x))

theorem measurable_ofReal_poissonKernel_circ {w : ℂ} (hw : ‖w‖ < 1) :
    Measurable fun x : UnitAddCircle => ENNReal.ofReal (poissonKernel 0 w (circ x)) :=
  (continuous_poissonKernel_circ hw).measurable.ennreal_ofReal

theorem poissonMeasure_absolutelyContinuous (w : ℂ) : poissonMeasure w ≪ mT :=
  withDensity_absolutelyContinuous _ _

/-- Integration against harmonic measure is the Poisson integral. -/
theorem integral_poissonMeasure {w : ℂ} (hw : ‖w‖ < 1) (φ : UnitAddCircle → E) :
    ∫ x, φ x ∂poissonMeasure w = poissonInt φ w := by
  rw [poissonMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_ofReal_poissonKernel_circ hw) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (poissonKernel_circ_nonneg hw x)]

theorem integrable_poissonMeasure_iff {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → E} :
    Integrable φ (poissonMeasure w) ↔ Integrable φ mT := by
  rw [poissonMeasure, integrable_withDensity_iff_integrable_smul'
    (measurable_ofReal_poissonKernel_circ hw) (ae_of_all _ fun x => ENNReal.ofReal_lt_top),
    ← integrable_poissonKernel_smul_iff hw (φ := φ)]
  refine integrable_congr (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (poissonKernel_circ_nonneg hw x)]

/-- The harmonic measure of a set, as a lower Lebesgue integral of the Poisson kernel. -/
theorem poissonMeasure_apply (w : ℂ) {S : Set UnitAddCircle} (hS : MeasurableSet S) :
    poissonMeasure w S = ∫⁻ x in S, ENNReal.ofReal (poissonKernel 0 w (circ x)) ∂mT :=
  withDensity_apply _ hS

theorem isProbabilityMeasure_poissonMeasure {w : ℂ} (hw : ‖w‖ < 1) :
    IsProbabilityMeasure (poissonMeasure w) := by
  refine ⟨?_⟩
  rw [poissonMeasure_apply w MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_poissonKernel_circ hw)
      (ae_of_all _ fun x => poissonKernel_circ_nonneg hw x),
    integral_poissonKernel_circ hw, ENNReal.ofReal_one]

/-- The harmonic measure of a measurable set as a Bochner integral of the Poisson kernel. -/
theorem poissonMeasure_real_apply {w : ℂ} (hw : ‖w‖ < 1) {S : Set UnitAddCircle}
    (hS : MeasurableSet S) :
    (poissonMeasure w).real S = ∫ x in S, poissonKernel 0 w (circ x) ∂mT := by
  rw [Measure.real, poissonMeasure_apply w hS,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_poissonKernel_circ hw).integrableOn
      (ae_of_all _ fun x => poissonKernel_circ_nonneg hw x),
    ENNReal.toReal_ofReal (integral_nonneg fun x => poissonKernel_circ_nonneg hw x)]

omit [NormedSpace ℝ E] in
/-- Continuous functions on the circle are integrable. -/
theorem integrable_of_continuous {f : UnitAddCircle → E} (hf : Continuous f) : Integrable f mT :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ### Jensen's inequality -/

/-- **Jensen's inequality** for the Poisson integral: `g(P[φ]) ≤ P[g ∘ φ]` for convex `g`. -/
theorem convexOn_map_poissonInt_le [CompleteSpace E] {s : Set E} {g : E → ℝ}
    (hg : ConvexOn ℝ s g) (hgc : ContinuousOn g s) (hsc : IsClosed s) {w : ℂ} (hw : ‖w‖ < 1)
    {φ : UnitAddCircle → E} (hφs : ∀ᵐ x ∂mT, φ x ∈ s) (hφ : Integrable φ mT)
    (hgφ : Integrable (fun x => g (φ x)) mT) :
    g (poissonInt φ w) ≤ poissonInt (fun x => g (φ x)) w := by
  have := isProbabilityMeasure_poissonMeasure hw
  rw [← integral_poissonMeasure hw, ← integral_poissonMeasure hw]
  exact hg.map_integral_le hgc hsc ((poissonMeasure_absolutelyContinuous w).ae_le hφs)
    ((integrable_poissonMeasure_iff hw).mpr hφ) ((integrable_poissonMeasure_iff hw).mpr hgφ)

/-- On the circle, integrability of `φ^t` implies integrability of `φ^s` for `0 < s ≤ t`. -/
theorem integrable_rpow_of_le {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) {φ : UnitAddCircle → ℝ}
    (h0 : 0 ≤ᵐ[mT] φ) (hφt : Integrable (fun x => φ x ^ t) mT) :
    Integrable (fun x => φ x ^ s) mT := by
  have ht : 0 < t := hs.trans_le hst
  have hm : AEStronglyMeasurable (fun x => φ x ^ s) mT := by
    refine (hφt.aestronglyMeasurable.aemeasurable.pow_const (s / t)).aestronglyMeasurable.congr
      (h0.mono fun x hx => ?_)
    change (φ x ^ t) ^ (s / t) = φ x ^ s
    rw [← Real.rpow_mul hx, mul_div_cancel₀ _ ht.ne']
  refine ((integrable_const (1 : ℝ)).add hφt).mono' hm (h0.mono fun x hx => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx s)]
  rcases le_total (φ x) 1 with h1 | h1
  · exact (Real.rpow_le_one hx h1 hs.le).trans (le_add_of_nonneg_right (Real.rpow_nonneg hx t))
  · exact (Real.rpow_le_rpow_of_exponent_le h1 hst).trans (le_add_of_nonneg_left zero_le_one)

/-- Jensen: `P[φ]^p ≤ P[φ^p]` for `p ≥ 1` and `φ ≥ 0`. -/
theorem rpow_poissonInt_le {w : ℂ} (hw : ‖w‖ < 1) {p : ℝ} (hp : 1 ≤ p) {φ : UnitAddCircle → ℝ}
    (h0 : 0 ≤ᵐ[mT] φ) (hφp : Integrable (fun x => φ x ^ p) mT) :
    poissonInt φ w ^ p ≤ poissonInt (fun x => φ x ^ p) w := by
  have hφ : Integrable φ mT := by
    simpa using integrable_rpow_of_le one_pos hp h0 hφp
  exact convexOn_map_poissonInt_le (convexOn_rpow hp)
    (Real.continuous_rpow_const (zero_le_one.trans hp)).continuousOn isClosed_Ici hw h0 hφ hφp

/-- Jensen for the norm: `‖P[φ]‖^p ≤ P[‖φ‖^p]` for `p ≥ 1`. -/
theorem norm_poissonInt_rpow_le {w : ℂ} (hw : ‖w‖ < 1) {p : ℝ} (hp : 1 ≤ p)
    {φ : UnitAddCircle → E} (hφp : Integrable (fun x => ‖φ x‖ ^ p) mT) :
    ‖poissonInt φ w‖ ^ p ≤ poissonInt (fun x => ‖φ x‖ ^ p) w :=
  (Real.rpow_le_rpow (norm_nonneg _) (norm_poissonInt_le hw φ) (zero_le_one.trans hp)).trans
    (rpow_poissonInt_le hw hp (ae_of_all _ fun x => norm_nonneg (φ x)) hφp)

/-- Jensen for the square of the norm, in terms of integrability of `‖φ‖²`. -/
theorem norm_poissonInt_sq_le_of_integrable {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → E}
    (hφ : Integrable (fun x => ‖φ x‖ ^ 2) mT) :
    ‖poissonInt φ w‖ ^ 2 ≤ poissonInt (fun x => ‖φ x‖ ^ 2) w := by
  have h := norm_poissonInt_rpow_le hw (p := 2) one_le_two (φ := φ)
    (by simpa only [Real.rpow_two] using hφ)
  simpa only [Real.rpow_two] using h

/-- Jensen for the square of the norm: `‖P[φ]‖² ≤ P[‖φ‖²]` for `φ ∈ L²`. -/
theorem norm_poissonInt_sq_le {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → E}
    (hφ : MemLp φ 2 mT) : ‖poissonInt φ w‖ ^ 2 ≤ poissonInt (fun x => ‖φ x‖ ^ 2) w :=
  norm_poissonInt_sq_le_of_integrable hw
    ((memLp_two_iff_integrable_sq_norm hφ.aestronglyMeasurable).mp hφ)

/-! ### Monotonicity of power means -/

/-- The power means `P[φ^s]^{1/s}` of a nonnegative function increase with `s`. -/
theorem poissonInt_rpow_inv_le {w : ℂ} (hw : ‖w‖ < 1) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    {φ : UnitAddCircle → ℝ} (h0 : 0 ≤ᵐ[mT] φ) (hφt : Integrable (fun x => φ x ^ t) mT) :
    poissonInt (fun x => φ x ^ s) w ^ (1 / s) ≤ poissonInt (fun x => φ x ^ t) w ^ (1 / t) := by
  have ht : 0 < t := hs.trans_le hst
  have hp : 1 ≤ t / s := (one_le_div hs).mpr hst
  have h0s : 0 ≤ᵐ[mT] fun x => φ x ^ s := h0.mono fun x hx => Real.rpow_nonneg hx s
  have he : (fun x => (φ x ^ s) ^ (t / s)) =ᵐ[mT] fun x => φ x ^ t := h0.mono fun x hx => by
    change (φ x ^ s) ^ (t / s) = φ x ^ t
    rw [← Real.rpow_mul hx, mul_div_cancel₀ _ hs.ne']
  have hJ := rpow_poissonInt_le hw hp h0s (hφt.congr he.symm)
  rw [poissonInt_congr_ae he] at hJ
  have hnn : 0 ≤ poissonInt (fun x => φ x ^ s) w := poissonInt_nonneg hw h0s
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hJ (one_div_nonneg.mpr ht.le)
  have hexp : t / s * (1 / t) = 1 / s := by field_simp
  rwa [← Real.rpow_mul hnn, hexp] at h1

/-- `P[√φ]² ≤ P[φ^{3/4}]^{4/3}` for `φ ≥ 0`. -/
theorem poissonInt_sqrt_sq_le {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → ℝ} (h0 : 0 ≤ᵐ[mT] φ)
    (hφ : Integrable (fun x => φ x ^ (3 / 4 : ℝ)) mT) :
    poissonInt (fun x => Real.sqrt (φ x)) w ^ 2 ≤
      poissonInt (fun x => φ x ^ (3 / 4 : ℝ)) w ^ (4 / 3 : ℝ) := by
  have h := poissonInt_rpow_inv_le hw (s := 1 / 2) (t := 3 / 4) (by norm_num) (by norm_num) h0 hφ
  simp only [← Real.sqrt_eq_rpow] at h
  rw [one_div_one_div, Real.rpow_two] at h
  convert h using 2
  norm_num

/-- `P[φ^{3/4}]^{4/3} ≤ P[φ]` for `φ ≥ 0`. -/
theorem poissonInt_rpow_three_quarters_le {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → ℝ}
    (h0 : 0 ≤ᵐ[mT] φ) (hφ : Integrable φ mT) :
    poissonInt (fun x => φ x ^ (3 / 4 : ℝ)) w ^ (4 / 3 : ℝ) ≤ poissonInt φ w := by
  have h := poissonInt_rpow_inv_le hw (s := 3 / 4) (t := 1) (by norm_num) (by norm_num) h0
    (by simpa using hφ)
  simp only [Real.rpow_one, div_one] at h
  convert h using 2
  norm_num

/-- `P[√φ]² ≤ P[φ]` for `φ ≥ 0`. -/
theorem poissonInt_sqrt_sq_le_poissonInt {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → ℝ}
    (h0 : 0 ≤ᵐ[mT] φ) (hφ : Integrable φ mT) :
    poissonInt (fun x => Real.sqrt (φ x)) w ^ 2 ≤ poissonInt φ w :=
  (poissonInt_sqrt_sq_le hw h0
    (integrable_rpow_of_le (s := 3 / 4) (t := 1) (by norm_num) (by norm_num) h0
      (by simpa using hφ))).trans
    (poissonInt_rpow_three_quarters_le hw h0 hφ)

/-- Monotonicity of the power means for `φ ∈ L^t`. -/
theorem poissonInt_rpow_inv_le_of_memLp {w : ℂ} (hw : ‖w‖ < 1) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) {φ : UnitAddCircle → ℝ} (h0 : 0 ≤ᵐ[mT] φ)
    (hφ : MemLp φ (ENNReal.ofReal t) mT) :
    poissonInt (fun x => φ x ^ s) w ^ (1 / s) ≤ poissonInt (fun x => φ x ^ t) w ^ (1 / t) := by
  refine poissonInt_rpow_inv_le hw hs hst h0 ?_
  have h := hφ.integrable_norm_rpow'
  rw [ENNReal.toReal_ofReal (hs.le.trans hst)] at h
  exact h.congr (h0.mono fun x hx => by simp only [Real.norm_of_nonneg hx])

/-! ### The same inequalities for continuous functions -/

theorem rpow_poissonInt_le_of_continuous {w : ℂ} (hw : ‖w‖ < 1) {p : ℝ} (hp : 1 ≤ p)
    {φ : UnitAddCircle → ℝ} (hc : Continuous φ) (h0 : ∀ x, 0 ≤ φ x) :
    poissonInt φ w ^ p ≤ poissonInt (fun x => φ x ^ p) w :=
  rpow_poissonInt_le hw hp (ae_of_all _ h0)
    (integrable_of_continuous (hc.rpow_const fun _ => Or.inr (zero_le_one.trans hp)))

theorem poissonInt_sqrt_sq_le_of_continuous {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → ℝ}
    (hc : Continuous φ) (h0 : ∀ x, 0 ≤ φ x) :
    poissonInt (fun x => Real.sqrt (φ x)) w ^ 2 ≤
      poissonInt (fun x => φ x ^ (3 / 4 : ℝ)) w ^ (4 / 3 : ℝ) :=
  poissonInt_sqrt_sq_le hw (ae_of_all _ h0)
    (integrable_of_continuous (hc.rpow_const fun _ => Or.inr (by norm_num)))

theorem poissonInt_rpow_three_quarters_le_of_continuous {w : ℂ} (hw : ‖w‖ < 1)
    {φ : UnitAddCircle → ℝ} (hc : Continuous φ) (h0 : ∀ x, 0 ≤ φ x) :
    poissonInt (fun x => φ x ^ (3 / 4 : ℝ)) w ^ (4 / 3 : ℝ) ≤ poissonInt φ w :=
  poissonInt_rpow_three_quarters_le hw (ae_of_all _ h0) (integrable_of_continuous hc)

/-! ### The sub-mean value inequality for powers of the norm -/

/-- For `p ≥ 1` the function `‖P[W]‖^p` satisfies the sub-mean value inequality. -/
theorem subMean_norm_poissonInt_rpow (W : UnitAddCircle → E) {p : ℝ} (hp : 1 ≤ p) :
    SubMean fun z => ‖poissonInt W z‖ ^ p := by
  intro r w hr hw
  have hr0 : 0 < r := (norm_nonneg w).trans_lt hw
  have hr' : |r| < 1 := by rwa [abs_of_pos hr0]
  have hu : ‖w / r‖ < 1 := by
    rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_lt_one hr0]
  have hc := continuous_poissonInt_mul_circ W hr'
  have hsg := circleAverage_poissonKernel_smul_poissonInt W hr hw
  rw [circleAverage_poissonKernel_smul hr0] at hsg
  rw [circleAverage_poissonKernel_smul hr0]
  change ‖poissonInt W w‖ ^ p ≤ _
  rw [← hsg]
  exact norm_poissonInt_rpow_le hu hp
    (integrable_of_continuous (hc.norm.rpow_const fun _ => Or.inr (zero_le_one.trans hp)))

/-- The function `‖P[W]‖²` satisfies the sub-mean value inequality. -/
theorem subMean_norm_poissonInt_sq (W : UnitAddCircle → E) :
    SubMean fun z => ‖poissonInt W z‖ ^ 2 := by
  have h := subMean_norm_poissonInt_rpow W (p := 2) one_le_two
  simpa only [Real.rpow_two] using h

end StrongCarleson
