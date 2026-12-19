module

public import StrongCarleson.ChainMartingale

/-!
# The Poisson chain: sub-mean value functions are submartingales

Lemma 5.1 (i) of the manuscript, inequality (5.8). If `V` satisfies the sub-mean value
inequality with Poisson weights, then `E[V(Z_{k+1}) | 𝓕_k] ≥ V(Z_k)` almost surely, and
`∫_S V(Z_k) ≤ ∫_S V(Z_{k+1})` for every `𝓕_k`-measurable set `S`. The inequalities are reversed
for `SuperMean V`. The lemmas with the suffix `_at` treat one step under a hypothesis on the
single circle of `Z_{k+1}`; for `k = n` this is the step to the boundary.
-/

@[expose] public section

noncomputable section

open MeasureTheory WeakCarleson Set

namespace StrongCarleson

/-! ### One step, with the hypothesis on one circle -/

/-- One step of (5.8): if `V` satisfies the sub-mean value inequality on the circle of `Z_{k+1}`,
then `V(Z_k) ≤ E[V(Z_{k+1}) | 𝓕_k]` almost surely. -/
theorem le_condExp_chainPt_succ_of_mean_at (n k : ℕ) {V : ℂ → ℝ}
    (hV : ContinuousOn V (Metric.sphere 0 (chainRadius n k)))
    (hmean : ∀ w : ℂ, ‖w‖ < chainRadius n k →
      V w ≤ Real.circleAverage (poissonKernel 0 w • V) 0 (chainRadius n k)) :
    ∀ᵐ θ ∂chainMeasure n, V (chainPt n k θ) ≤
      (chainMeasure n)[fun θ => V (chainPt n (k + 1) θ) | chainFiltration k] θ := by
  filter_upwards [condExp_chainPt_succ_eq_circleAverage n k hV] with θ hθ
  rw [hθ]
  exact hmean _ (norm_chainPt_lt n k θ)

/-- One step of (5.8) with the reversed inequality. -/
theorem condExp_chainPt_succ_le_of_mean_at (n k : ℕ) {V : ℂ → ℝ}
    (hV : ContinuousOn V (Metric.sphere 0 (chainRadius n k)))
    (hmean : ∀ w : ℂ, ‖w‖ < chainRadius n k →
      Real.circleAverage (poissonKernel 0 w • V) 0 (chainRadius n k) ≤ V w) :
    ∀ᵐ θ ∂chainMeasure n,
      (chainMeasure n)[fun θ => V (chainPt n (k + 1) θ) | chainFiltration k] θ ≤
        V (chainPt n k θ) := by
  filter_upwards [condExp_chainPt_succ_eq_circleAverage n k hV] with θ hθ
  rw [hθ]
  exact hmean _ (norm_chainPt_lt n k θ)

/-- One step of (5.8) in integral form over a set of the history. -/
theorem setIntegral_chainPt_le_of_mean_at (n k : ℕ) {V : ℂ → ℝ}
    (hV : ContinuousOn V (Metric.closedBall 0 (chainRadius n k)))
    (hmean : ∀ w : ℂ, ‖w‖ < chainRadius n k →
      V w ≤ Real.circleAverage (poissonKernel 0 w • V) 0 (chainRadius n k))
    {S : Set (ℕ → ℝ)} (hS : MeasurableSet[chainFiltration k] S) :
    ∫ θ in S, V (chainPt n k θ) ∂chainMeasure n ≤
      ∫ θ in S, V (chainPt n (k + 1) θ) ∂chainMeasure n := by
  have hV' := hV.mono Metric.sphere_subset_closedBall
  rw [← setIntegral_condExp (chainFiltration.le k) (integrable_comp_chainPt_succ n k hV') hS]
  exact setIntegral_mono_ae (integrable_comp_chainPt_of_closedBall n k hV).integrableOn
    integrable_condExp.integrableOn (le_condExp_chainPt_succ_of_mean_at n k hV' hmean)

/-- One step of (5.8) in integral form, with the reversed inequality. -/
theorem setIntegral_chainPt_succ_le_of_mean_at (n k : ℕ) {V : ℂ → ℝ}
    (hV : ContinuousOn V (Metric.closedBall 0 (chainRadius n k)))
    (hmean : ∀ w : ℂ, ‖w‖ < chainRadius n k →
      Real.circleAverage (poissonKernel 0 w • V) 0 (chainRadius n k) ≤ V w)
    {S : Set (ℕ → ℝ)} (hS : MeasurableSet[chainFiltration k] S) :
    ∫ θ in S, V (chainPt n (k + 1) θ) ∂chainMeasure n ≤
      ∫ θ in S, V (chainPt n k θ) ∂chainMeasure n := by
  have hV' := hV.mono Metric.sphere_subset_closedBall
  rw [← setIntegral_condExp (chainFiltration.le k) (integrable_comp_chainPt_succ n k hV') hS]
  exact setIntegral_mono_ae integrable_condExp.integrableOn
    (integrable_comp_chainPt_of_closedBall n k hV).integrableOn
    (condExp_chainPt_succ_le_of_mean_at n k hV' hmean)

/-! ### Interior steps for `SubMean` and `SuperMean` -/

/-- The super-mean value inequality, written for `V` itself. -/
theorem SuperMean.circleAverage_le {V : ℂ → ℝ} (hV : SuperMean V) {r : ℝ} {w : ℂ} (hr : r < 1)
    (hw : ‖w‖ < r) : Real.circleAverage (poissonKernel 0 w • V) 0 r ≤ V w := by
  have h := hV r w hr hw
  have he : (poissonKernel 0 w • fun z => -V z) = (-1 : ℝ) • (poissonKernel 0 w • V) := by
    funext z
    simp
  rw [he, Real.circleAverage_smul] at h
  simpa using h

/-- **Lemma 5.1 (i), inequality (5.8).** For `V` continuous on the open unit disk with the
sub-mean value property and `0 ≤ k < n`: `V(Z_k) ≤ E[V(Z_{k+1}) | 𝓕_k]` almost surely. -/
theorem SubMean.le_condExp_chainPt_succ {V : ℂ → ℝ} (hV : SubMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n k : ℕ} (hk : k < n) :
    ∀ᵐ θ ∂chainMeasure n, V (chainPt n k θ) ≤
      (chainMeasure n)[fun θ => V (chainPt n (k + 1) θ) | chainFiltration k] θ :=
  le_condExp_chainPt_succ_of_mean_at n k
    (hc.mono (Metric.sphere_subset_closedBall.trans (closedBall_chainRadius_subset hk)))
    fun w hw => hV _ w (chainRadius_lt_one hk) hw

/-- **Lemma 5.1 (i), inequality (5.8), integral form.** For an `𝓕_k`-measurable set `S` and
`0 ≤ k < n`: `∫_S V(Z_k) ≤ ∫_S V(Z_{k+1})`. -/
theorem SubMean.setIntegral_chainPt_le {V : ℂ → ℝ} (hV : SubMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n k : ℕ} (hk : k < n) {S : Set (ℕ → ℝ)}
    (hS : MeasurableSet[chainFiltration k] S) :
    ∫ θ in S, V (chainPt n k θ) ∂chainMeasure n ≤
      ∫ θ in S, V (chainPt n (k + 1) θ) ∂chainMeasure n :=
  setIntegral_chainPt_le_of_mean_at n k (hc.mono (closedBall_chainRadius_subset hk))
    (fun w hw => hV _ w (chainRadius_lt_one hk) hw) hS

/-- The expectations `E V(Z_k)` increase with `k` for `0 ≤ k < n`. -/
theorem SubMean.integral_chainPt_le_succ {V : ℂ → ℝ} (hV : SubMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n k : ℕ} (hk : k < n) :
    ∫ θ, V (chainPt n k θ) ∂chainMeasure n ≤ ∫ θ, V (chainPt n (k + 1) θ) ∂chainMeasure n := by
  simpa using hV.setIntegral_chainPt_le hc hk (S := univ) MeasurableSet.univ

/-- `E V(Z_j) ≤ E V(Z_k)` for `j ≤ k ≤ n`. -/
theorem SubMean.integral_chainPt_mono {V : ℂ → ℝ} (hV : SubMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) :
    ∫ θ, V (chainPt n j θ) ∂chainMeasure n ≤ ∫ θ, V (chainPt n k θ) ∂chainMeasure n := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih => exact (ih (by omega)).trans (hV.integral_chainPt_le_succ hc (by omega))

/-- **Lemma 5.1 (i) at `k = 0`.** `V(0) ≤ E V(Z_k)` for `k ≤ n`; in particular
`V(0) ≤ E V(Z_1)` when `n ≥ 1`. -/
theorem SubMean.le_integral_chainPt {V : ℂ → ℝ} (hV : SubMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n k : ℕ} (hk : k ≤ n) :
    V 0 ≤ ∫ θ, V (chainPt n k θ) ∂chainMeasure n := by
  simpa using hV.integral_chainPt_mono hc (Nat.zero_le k) hk

/-- **Lemma 5.1 (i) for superharmonic functions.** For `V` continuous on the open unit disk with
the super-mean value property and `0 ≤ k < n`: `E[V(Z_{k+1}) | 𝓕_k] ≤ V(Z_k)` almost surely. -/
theorem SuperMean.condExp_chainPt_succ_le {V : ℂ → ℝ} (hV : SuperMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n k : ℕ} (hk : k < n) :
    ∀ᵐ θ ∂chainMeasure n,
      (chainMeasure n)[fun θ => V (chainPt n (k + 1) θ) | chainFiltration k] θ ≤
        V (chainPt n k θ) :=
  condExp_chainPt_succ_le_of_mean_at n k
    (hc.mono (Metric.sphere_subset_closedBall.trans (closedBall_chainRadius_subset hk)))
    fun _ hw => hV.circleAverage_le (chainRadius_lt_one hk) hw

/-- **Lemma 5.1 (i) for superharmonic functions, integral form.** -/
theorem SuperMean.setIntegral_chainPt_succ_le {V : ℂ → ℝ} (hV : SuperMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n k : ℕ} (hk : k < n) {S : Set (ℕ → ℝ)}
    (hS : MeasurableSet[chainFiltration k] S) :
    ∫ θ in S, V (chainPt n (k + 1) θ) ∂chainMeasure n ≤
      ∫ θ in S, V (chainPt n k θ) ∂chainMeasure n :=
  setIntegral_chainPt_succ_le_of_mean_at n k (hc.mono (closedBall_chainRadius_subset hk))
    (fun _ hw => hV.circleAverage_le (chainRadius_lt_one hk) hw) hS

/-- `E V(Z_k) ≤ E V(Z_j)` for `j ≤ k ≤ n` and `SuperMean V`. -/
theorem SuperMean.integral_chainPt_anti {V : ℂ → ℝ} (hV : SuperMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) :
    ∫ θ, V (chainPt n k θ) ∂chainMeasure n ≤ ∫ θ, V (chainPt n j θ) ∂chainMeasure n := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih =>
    refine le_trans ?_ (ih (by omega))
    simpa using hV.setIntegral_chainPt_succ_le hc (by omega : k < n) (S := univ) MeasurableSet.univ

/-- `E V(Z_k) ≤ V(0)` for `k ≤ n` and `SuperMean V`. -/
theorem SuperMean.integral_chainPt_le {V : ℂ → ℝ} (hV : SuperMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n k : ℕ} (hk : k ≤ n) :
    ∫ θ, V (chainPt n k θ) ∂chainMeasure n ≤ V 0 := by
  simpa using hV.integral_chainPt_anti hc (Nat.zero_le k) hk

/-! ### The step to the boundary -/

/-- **Lemma 5.1 (i) at `k = n`.** If `V` is continuous on the unit circle and satisfies the
sub-mean value inequality with `r = 1`, then `V(Z_n) ≤ E[V(e(X)) | 𝓕_n]` almost surely. -/
theorem le_condExp_chainEnd_of_mean (n : ℕ) {V : ℂ → ℝ}
    (hV : ContinuousOn V (Metric.sphere 0 1))
    (hmean : ∀ w : ℂ, ‖w‖ < 1 → V w ≤ Real.circleAverage (poissonKernel 0 w • V) 0 1) :
    ∀ᵐ θ ∂chainMeasure n, V (chainPt n n θ) ≤
      (chainMeasure n)[fun θ => V (circ (chainEnd n θ)) | chainFiltration n] θ := by
  simp_rw [← chainPt_succ_self]
  exact le_condExp_chainPt_succ_of_mean_at n n (by rwa [chainRadius_self])
    (by simpa only [chainRadius_self] using hmean)

/-- **Lemma 5.1 (i) at `k = n`, integral form.** For `V` continuous on the closed unit disk with
the sub-mean value inequality at `r = 1` and an `𝓕_n`-measurable set `S`:
`∫_S V(Z_n) ≤ ∫_S V(e(X))`. -/
theorem setIntegral_chainPt_le_chainEnd_of_mean (n : ℕ) {V : ℂ → ℝ}
    (hV : ContinuousOn V (Metric.closedBall 0 1))
    (hmean : ∀ w : ℂ, ‖w‖ < 1 → V w ≤ Real.circleAverage (poissonKernel 0 w • V) 0 1)
    {S : Set (ℕ → ℝ)} (hS : MeasurableSet[chainFiltration n] S) :
    ∫ θ in S, V (chainPt n n θ) ∂chainMeasure n ≤
      ∫ θ in S, V (circ (chainEnd n θ)) ∂chainMeasure n := by
  simp_rw [← chainPt_succ_self]
  exact setIntegral_chainPt_le_of_mean_at n n (by rwa [chainRadius_self])
    (by simpa only [chainRadius_self] using hmean) hS

end StrongCarleson
