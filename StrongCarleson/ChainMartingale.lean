module

public import StrongCarleson.ChainLaw

/-!
# The Poisson chain: the Markov property and the mean value inequalities

Lemma 5.1 (i) of the manuscript. Given the history `𝓕_k` of the Poisson chain, the conditional
expectation of a function of `Z_{k+1}` is its Poisson average from the point `Z_k` over the next
circle (`condExp_chainPt_succ_eq_circleAverage`, `condExp_chainPt_succ`). Hence a function with
the sub-mean value property is a submartingale along the chain, and a function satisfying the
Poisson formula is a martingale. All statements are given almost surely and in integral form
over `𝓕_k`-measurable sets; the case `k = 0` (`Z_0 = 0`, trivial `𝓕_0`) is included.
-/

@[expose] public section

noncomputable section

open MeasureTheory AveragedCuts Set

namespace StrongCarleson

variable {E : Type*} [NormedAddCommGroup E]

/-! ### Measurability and integrability of functions of the chain -/

theorem stronglyMeasurable_comp_circleMap {f : ℂ → E} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (Metric.sphere 0 r)) :
    StronglyMeasurable fun t => f (circleMap 0 r t) :=
  (hf.comp_continuous (continuous_circleMap 0 r)
    fun t => circleMap_mem_sphere 0 hr t).stronglyMeasurable

/-- A function continuous on the circle of `Z_{k+1}` is integrable along the chain. -/
theorem integrable_comp_chainPt_succ (n k : ℕ) {f : ℂ → E}
    (hf : ContinuousOn f (Metric.sphere 0 (chainRadius n k))) :
    Integrable (fun θ => f (chainPt n (k + 1) θ)) (chainMeasure n) := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) (chainRadius n k)).exists_bound_of_continuousOn hf
  refine Integrable.of_bound ((stronglyMeasurable_comp_circleMap (chainRadius_nonneg n k)
    hf).comp_measurable (measurable_pi_apply k)).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun θ => hC _ ?_)
  exact circleMap_mem_sphere 0 (chainRadius_nonneg n k) (θ k)

/-- The circle of `Z_k`, `k ≤ n`, lies in the closed disk bounded by the circle of `Z_{k+1}`. -/
theorem sphere_chainRadius_subset (n k : ℕ) :
    Metric.sphere (0 : ℂ) (chainRadius n k) ⊆ Metric.closedBall 0 (chainRadius n (k + 1)) :=
  Metric.sphere_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (chainRadius_lt_succ n k).le)

theorem closedBall_chainRadius_subset {n k : ℕ} (hk : k < n) :
    Metric.closedBall (0 : ℂ) (chainRadius n k) ⊆ Metric.ball 0 1 :=
  Metric.closedBall_subset_ball (chainRadius_lt_one hk)

/-- A function continuous on the closed disk bounded by the circle of `Z_{k+1}` is integrable at
`Z_k`. -/
theorem integrable_comp_chainPt_of_closedBall (n k : ℕ) {f : ℂ → E}
    (hf : ContinuousOn f (Metric.closedBall 0 (chainRadius n k))) :
    Integrable (fun θ => f (chainPt n k θ)) (chainMeasure n) := by
  cases k with
  | zero => exact integrable_const (f 0)
  | succ k => exact integrable_comp_chainPt_succ n k (hf.mono (sphere_chainRadius_subset n k))

/-- A function continuous on the open unit disk is integrable at the points `Z_0, …, Z_n`. -/
theorem integrable_comp_chainPt {n k : ℕ} (hk : k ≤ n) {f : ℂ → E}
    (hf : ContinuousOn f (Metric.ball 0 1)) :
    Integrable (fun θ => f (chainPt n k θ)) (chainMeasure n) := by
  cases k with
  | zero => exact integrable_const (f 0)
  | succ k =>
    exact integrable_comp_chainPt_succ n k (hf.mono
      (Metric.sphere_subset_closedBall.trans (closedBall_chainRadius_subset hk)))

variable [NormedSpace ℝ E]

/-- The Poisson average of `h` from the point `z` over the circle `|w| = 1 - 2^{-(k+1)}`, the
circle that carries `Z_{k+1}`. -/
def stepAvg (k : ℕ) (h : ℂ → E) (z : ℂ) : E :=
  Real.circleAverage (poissonKernel 0 z • h) 0 (1 - ((2 : ℝ) ^ (k + 1))⁻¹)

theorem stepAvg_eq {n k : ℕ} (hk : k < n) (h : ℂ → E) (z : ℂ) :
    stepAvg k h z = Real.circleAverage (poissonKernel 0 z • h) 0 (chainRadius n k) := by
  rw [stepAvg, chainRadius_of_lt hk]

/-- The Poisson kernel of the origin is `1` on every circle centered at the origin. -/
theorem circleAverage_poissonKernel_zero_smul (f : ℂ → E) {r : ℝ} (hr : r ≠ 0) :
    Real.circleAverage (poissonKernel 0 0 • f) 0 r = Real.circleAverage f 0 r := by
  apply Real.circleAverage_congr_sphere
  intro z hz
  have hz' : ‖z‖ ≠ 0 := by
    rw [mem_sphere_zero_iff_norm.mp hz]
    exact abs_ne_zero.mpr hr
  simp [poissonKernel_def, hz']

theorem stepAvg_zero (k : ℕ) (h : ℂ → E) :
    stepAvg k h 0 = Real.circleAverage h 0 (1 - ((2 : ℝ) ^ (k + 1))⁻¹) := by
  have h2 : ((2 : ℝ) ^ (k + 1))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero k))
  exact circleAverage_poissonKernel_zero_smul h (by linarith : (1 : ℝ) - (2 ^ (k + 1))⁻¹ ≠ 0)

variable [CompleteSpace E]

/-- The expectation of a function with the mean value property at any point of the chain is its
value at the origin. -/
theorem integral_chainPt_of_mean {n k : ℕ} (hk : k ≤ n) {f : ℂ → E}
    (hf : ContinuousOn f (Metric.ball 0 1))
    (hmean : ∀ r : ℝ, 0 < r → r < 1 → Real.circleAverage f 0 r = f 0) :
    ∫ θ, f (chainPt n k θ) ∂chainMeasure n = f 0 := by
  cases k with
  | zero => simp only [chainPt_zero, integral_const, probReal_univ, one_smul]
  | succ k =>
    rw [integral_chainPt_succ_eq_circleAverage n k
      (stronglyMeasurable_comp_circleMap (chainRadius_nonneg n k) (hf.mono
        (Metric.sphere_subset_closedBall.trans
          (closedBall_chainRadius_subset hk)))).aestronglyMeasurable]
    exact hmean _ (chainRadius_pos n k) (chainRadius_lt_one hk)

/-! ### The Markov property -/

/-- The Markov property of the Poisson chain in its general form: the conditional expectation of
a function of `Z_{k+1}` given `𝓕_k` is the Poisson average from `Z_k`. -/
theorem condExp_chainPt_succ_of_integrable (n k : ℕ) (f : ℂ → E)
    (hf : StronglyMeasurable fun t => f (circleMap 0 (chainRadius n k) t))
    (hi : Integrable (fun θ => f (chainPt n (k + 1) θ)) (chainMeasure n)) :
    (chainMeasure n)[fun θ => f (chainPt n (k + 1) θ) | chainFiltration k] =ᵐ[chainMeasure n]
      fun θ => Real.circleAverage (poissonKernel 0 (chainPt n k θ) • f) 0 (chainRadius n k) := by
  cases k with
  | zero =>
    rw [chainFiltration_zero, condExp_bot]
    refine Filter.EventuallyEq.of_eq (funext fun θ => ?_)
    rw [chainPt_zero, circleAverage_poissonKernel_zero_smul f (chainRadius_pos n 0).ne']
    exact integral_poissonPath_zero (chainRadius n) (chainRadius_lt n) f hf
  | succ k => exact condExp_poissonPath (chainRadius_lt n) k f hf hi

/-- The Markov property for a function continuous on the circle of `Z_{k+1}`. -/
theorem condExp_chainPt_succ_eq_circleAverage (n k : ℕ) {f : ℂ → E}
    (hf : ContinuousOn f (Metric.sphere 0 (chainRadius n k))) :
    (chainMeasure n)[fun θ => f (chainPt n (k + 1) θ) | chainFiltration k] =ᵐ[chainMeasure n]
      fun θ => Real.circleAverage (poissonKernel 0 (chainPt n k θ) • f) 0 (chainRadius n k) :=
  condExp_chainPt_succ_of_integrable n k f
    (stronglyMeasurable_comp_circleMap (chainRadius_nonneg n k) hf)
    (integrable_comp_chainPt_succ n k hf)

/-- The integral form of the Markov property over a set of the history. -/
theorem setIntegral_chainPt_succ_eq_circleAverage (n k : ℕ) {f : ℂ → E}
    (hf : ContinuousOn f (Metric.sphere 0 (chainRadius n k))) {S : Set (ℕ → ℝ)}
    (hS : MeasurableSet[chainFiltration k] S) :
    ∫ θ in S, f (chainPt n (k + 1) θ) ∂chainMeasure n =
      ∫ θ in S, Real.circleAverage (poissonKernel 0 (chainPt n k θ) • f) 0 (chainRadius n k)
        ∂chainMeasure n := by
  rw [← setIntegral_condExp (chainFiltration.le k) (integrable_comp_chainPt_succ n k hf) hS]
  exact integral_congr_ae (ae_restrict_of_ae (condExp_chainPt_succ_eq_circleAverage n k hf))

/-- **The exact Markov identity.** For `h` continuous on the open unit disk and `0 ≤ k < n`,
`E[h(Z_{k+1}) | 𝓕_k] = stepAvg k h (Z_k)` almost surely. -/
theorem condExp_chainPt_succ {n k : ℕ} (hk : k < n) {h : ℂ → E}
    (hh : ContinuousOn h (Metric.ball 0 1)) :
    (chainMeasure n)[fun θ => h (chainPt n (k + 1) θ) | chainFiltration k] =ᵐ[chainMeasure n]
      fun θ => stepAvg k h (chainPt n k θ) := by
  simp_rw [stepAvg_eq hk]
  exact condExp_chainPt_succ_eq_circleAverage n k
    (hh.mono (Metric.sphere_subset_closedBall.trans (closedBall_chainRadius_subset hk)))

/-- **The exact Markov identity in integral form**: for an `𝓕_k`-measurable set `S`,
`∫_S h(Z_{k+1}) = ∫_S stepAvg k h (Z_k)`. -/
theorem setIntegral_chainPt_succ {n k : ℕ} (hk : k < n) {h : ℂ → E}
    (hh : ContinuousOn h (Metric.ball 0 1)) {S : Set (ℕ → ℝ)}
    (hS : MeasurableSet[chainFiltration k] S) :
    ∫ θ in S, h (chainPt n (k + 1) θ) ∂chainMeasure n =
      ∫ θ in S, stepAvg k h (chainPt n k θ) ∂chainMeasure n := by
  simp_rw [stepAvg_eq hk]
  exact setIntegral_chainPt_succ_eq_circleAverage n k
    (hh.mono (Metric.sphere_subset_closedBall.trans (closedBall_chainRadius_subset hk))) hS

/-- The Markov identity for the full expectation: `E h(Z_{k+1}) = E stepAvg k h (Z_k)`. -/
theorem integral_chainPt_succ {n k : ℕ} (hk : k < n) {h : ℂ → E}
    (hh : ContinuousOn h (Metric.ball 0 1)) :
    ∫ θ, h (chainPt n (k + 1) θ) ∂chainMeasure n =
      ∫ θ, stepAvg k h (chainPt n k θ) ∂chainMeasure n := by
  simpa using setIntegral_chainPt_succ hk hh (S := univ) MeasurableSet.univ

/-! ### Martingales: functions satisfying the Poisson formula -/

/-- A function satisfying the Poisson formula on the circle of `Z_{k+1}` is a martingale at
step `k`. The case `k = n` is the step to the boundary. -/
theorem condExp_chainPt_succ_of_poisson_at (n k : ℕ) {U : ℂ → E}
    (hU : ContinuousOn U (Metric.sphere 0 (chainRadius n k)))
    (hP : ∀ w : ℂ, ‖w‖ < chainRadius n k →
      Real.circleAverage (poissonKernel 0 w • U) 0 (chainRadius n k) = U w) :
    (chainMeasure n)[fun θ => U (chainPt n (k + 1) θ) | chainFiltration k] =ᵐ[chainMeasure n]
      fun θ => U (chainPt n k θ) :=
  (condExp_chainPt_succ_eq_circleAverage n k hU).trans
    (Filter.Eventually.of_forall fun θ => hP _ (norm_chainPt_lt n k θ))

/-- **Lemma 5.1 (i), equality.** If `U` is continuous on the open unit disk and satisfies the
Poisson formula on the circles `|z| = r < 1`, then `E[U(Z_{k+1}) | 𝓕_k] = U(Z_k)` almost surely
for `0 ≤ k < n`. -/
theorem condExp_chainPt_succ_of_poisson {n k : ℕ} (hk : k < n) {U : ℂ → E}
    (hU : ContinuousOn U (Metric.ball 0 1))
    (hP : ∀ (r : ℝ) (w : ℂ), r < 1 → ‖w‖ < r →
      Real.circleAverage (poissonKernel 0 w • U) 0 r = U w) :
    (chainMeasure n)[fun θ => U (chainPt n (k + 1) θ) | chainFiltration k] =ᵐ[chainMeasure n]
      fun θ => U (chainPt n k θ) :=
  condExp_chainPt_succ_of_poisson_at n k
    (hU.mono (Metric.sphere_subset_closedBall.trans (closedBall_chainRadius_subset hk)))
    fun w hw => hP _ w (chainRadius_lt_one hk) hw

/-- **Lemma 5.1 (i), equality, integral form.** -/
theorem setIntegral_chainPt_succ_of_poisson {n k : ℕ} (hk : k < n) {U : ℂ → E}
    (hU : ContinuousOn U (Metric.ball 0 1))
    (hP : ∀ (r : ℝ) (w : ℂ), r < 1 → ‖w‖ < r →
      Real.circleAverage (poissonKernel 0 w • U) 0 r = U w)
    {S : Set (ℕ → ℝ)} (hS : MeasurableSet[chainFiltration k] S) :
    ∫ θ in S, U (chainPt n (k + 1) θ) ∂chainMeasure n =
      ∫ θ in S, U (chainPt n k θ) ∂chainMeasure n := by
  rw [← setIntegral_condExp (chainFiltration.le k)
    (integrable_comp_chainPt (Nat.succ_le_of_lt hk) hU) hS]
  exact integral_congr_ae (ae_restrict_of_ae (condExp_chainPt_succ_of_poisson hk hU hP))

/-- The step to the boundary for a function satisfying the Poisson formula on the unit circle:
`E[U(e(X)) | 𝓕_n] = U(Z_n)` almost surely. -/
theorem condExp_chainEnd_of_poisson (n : ℕ) {U : ℂ → E}
    (hU : ContinuousOn U (Metric.sphere 0 1))
    (hP : ∀ w : ℂ, ‖w‖ < 1 → Real.circleAverage (poissonKernel 0 w • U) 0 1 = U w) :
    (chainMeasure n)[fun θ => U (circ (chainEnd n θ)) | chainFiltration n] =ᵐ[chainMeasure n]
      fun θ => U (chainPt n n θ) := by
  simp_rw [← chainPt_succ_self]
  exact condExp_chainPt_succ_of_poisson_at n n (by rwa [chainRadius_self])
    (by simpa only [chainRadius_self] using hP)

end StrongCarleson
