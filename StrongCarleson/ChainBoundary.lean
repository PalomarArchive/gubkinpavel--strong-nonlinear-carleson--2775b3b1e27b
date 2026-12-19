module

public import StrongCarleson.ChainMartingale

/-!
# The Poisson chain: the conditional law of the endpoint

Proof of Lemma 5.1 (iii) of the manuscript, first step: for an integrable boundary function `φ`
and `0 ≤ k ≤ n`,
`E[φ(X) | 𝓕_k] = P[φ](Z_k)` almost surely (`condExp_chainEnd`),
that is, the conditional law of the endpoint `X` given the history through `Z_k` is the harmonic
measure `ω_{Z_k}`. The integral form over `𝓕_k`-measurable sets is `setIntegral_chainEnd`.

The trajectory measure of `WeakCarleson` gives this for bounded functions of an angle
(`WeakCarleson.condExp_poissonAngle`); `condExp_poissonPath_angle` extends it to integrable
functions, using that the Poisson kernel between two circles is bounded.
-/

@[expose] public section

noncomputable section

open MeasureTheory WeakCarleson ProbabilityTheory Set

namespace StrongCarleson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The Poisson kernel between two circles -/

theorem poissonKernel_circleMap_nonneg {r R : ℝ} (hr : |r| < R) (θ t : ℝ) :
    0 ≤ poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R t) := by
  have hR : 0 < R := (abs_nonneg r).trans_lt hr
  simp only [poissonKernel_def, sub_zero, norm_circleMap_zero, abs_of_pos hR]
  exact div_nonneg (by nlinarith [abs_nonneg r]) (sq_nonneg _)

theorem poissonKernel_circleMap_le {r R : ℝ} (hr : |r| < R) (θ t : ℝ) :
    poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R t) ≤ (R + |r|) / (R - |r|) := by
  have hR : 0 < R := (abs_nonneg r).trans_lt hr
  have hpos : 0 < R - |r| := sub_pos.mpr hr
  have hd : R - |r| ≤ ‖circleMap 0 R t - circleMap 0 r θ‖ := by
    simpa [abs_of_pos hR] using norm_sub_norm_le (circleMap 0 R t) (circleMap 0 r θ)
  simp only [poissonKernel_def, sub_zero, norm_circleMap_zero, abs_of_pos hR]
  calc (R ^ 2 - |r| ^ 2) / ‖circleMap 0 R t - circleMap 0 r θ‖ ^ 2
      ≤ (R ^ 2 - |r| ^ 2) / (R - |r|) ^ 2 :=
        div_le_div_of_nonneg_left (by nlinarith [abs_nonneg r]) (by positivity)
          (pow_le_pow_left₀ hpos.le hd 2)
    _ = (R + |r|) / (R - |r|) := by
        rw [div_eq_div_iff (pow_ne_zero 2 hpos.ne') hpos.ne']
        ring

theorem measurable_poissonKernel (w : ℂ) : Measurable (poissonKernel 0 w) := by
  have he : poissonKernel 0 w = fun z => (‖z - 0‖ ^ 2 - ‖w - 0‖ ^ 2) / ‖z - 0 - (w - 0)‖ ^ 2 :=
    funext fun z => poissonKernel_def 0 w z
  rw [he]
  fun_prop

theorem measurable_angularPoissonDensity_right (r R θ : ℝ) :
    Measurable (angularPoissonDensity r R θ) :=
  ((measurable_poissonKernel _).comp (continuous_circleMap 0 R).measurable).ennreal_ofReal

theorem toReal_angularPoissonDensity {r R : ℝ} (hr : |r| < R) (θ t : ℝ) :
    (angularPoissonDensity r R θ t).toReal =
      poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R t) :=
  ENNReal.toReal_ofReal (poissonKernel_circleMap_nonneg hr θ t)

theorem integrable_poissonKernel_circleMap_smul {r R : ℝ} (hr : |r| < R) (θ : ℝ) {f : ℝ → E}
    (hf : Integrable f uniformAngleLaw) :
    Integrable (fun t => poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R t) • f t)
      uniformAngleLaw := by
  refine hf.bdd_smul ((R + |r|) / (R - |r|))
    ((measurable_poissonKernel _).comp (continuous_circleMap 0 R).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (poissonKernel_circleMap_nonneg hr θ t)]
  exact poissonKernel_circleMap_le hr θ t

/-- A function integrable for the uniform law is integrable for every Poisson transition. -/
theorem integrable_poissonAngleKernel {r R : ℝ} (hr : |r| < R) (θ : ℝ) {f : ℝ → E}
    (hf : Integrable f uniformAngleLaw) : Integrable f (poissonAngleKernel r R θ) := by
  rw [poissonAngleKernel_uniform_density, integrable_withDensity_iff_integrable_smul'
    (measurable_angularPoissonDensity_right r R θ)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [toReal_angularPoissonDensity hr]
  exact integrable_poissonKernel_circleMap_smul hr θ hf

theorem integral_poissonAngleKernel_eq {r R : ℝ} (hr : |r| < R) (θ : ℝ) (f : ℝ → E) :
    ∫ t, f t ∂poissonAngleKernel r R θ =
      ∫ t, poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R t) • f t ∂uniformAngleLaw := by
  rw [poissonAngleKernel_uniform_density, integral_withDensity_eq_integral_toReal_smul
    (measurable_angularPoissonDensity_right r R θ)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [toReal_angularPoissonDensity hr]

theorem norm_integral_poissonAngleKernel_le {r R : ℝ} (hr : |r| < R) (θ : ℝ) {f : ℝ → E}
    (hf : Integrable f uniformAngleLaw) :
    ‖∫ t, f t ∂poissonAngleKernel r R θ‖ ≤
      (R + |r|) / (R - |r|) * ∫ t, ‖f t‖ ∂uniformAngleLaw := by
  rw [integral_poissonAngleKernel_eq hr, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (integrable_poissonKernel_circleMap_smul hr θ hf).norm (hf.norm.const_mul _) fun t => ?_)
  change ‖poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R t) • f t‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (poissonKernel_circleMap_nonneg hr θ t)]
  exact mul_le_mul_of_nonneg_right (poissonKernel_circleMap_le hr θ t) (norm_nonneg _)

/-- The Poisson transition to the unit circle, written on `UnitAddCircle`, is the Poisson
integral. -/
theorem integral_poissonAngleKernel_angleT {r : ℝ} (hr : |r| < 1) (θ : ℝ)
    {φ : UnitAddCircle → E} (hφ : AEStronglyMeasurable φ mT) :
    ∫ t, φ (angleT t) ∂poissonAngleKernel r 1 θ = poissonInt φ (circleMap 0 r θ) := by
  have hm : AEStronglyMeasurable (fun x => poissonKernel 0 (circleMap 0 r θ) (circ x) • φ x)
      (uniformAngleLaw.map angleT) := by
    rw [map_uniformAngleLaw_angleT]
    exact ((measurable_poissonKernel _).comp continuous_circ.measurable).aestronglyMeasurable.smul
      hφ
  have h := integral_map measurable_angleT.aemeasurable hm
  rw [map_uniformAngleLaw_angleT] at h
  rw [integral_poissonAngleKernel_eq hr, poissonInt, h]
  simp_rw [circ_angleT]

/-! ### Conditional expectations of integrable functions of a later angle -/

variable [CompleteSpace E]

/-- The Markov property of `WeakCarleson.poissonPathMeasure` over several steps, for an
integrable function of a later angle. -/
theorem condExp_poissonPath_angle {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i) (h : ∀ i, |r i| < r (i + 1))
    {i j : ℕ} (hij : i < j) {f : ℝ → E} (hf : StronglyMeasurable f)
    (hfi : Integrable f uniformAngleLaw) :
    (poissonPathMeasure r h)[fun x => f (x j) | Filtration.piLE i] =ᵐ[poissonPathMeasure r h]
      fun x => ∫ φ, f φ ∂poissonAngleKernel (r i) (r j) (x i) := by
  let μ := poissonPathMeasure r h
  let _ := poissonPathMeasure_isProbability r h
  have hmono : StrictMono r := strictMono_nat_of_lt_succ fun k => (le_abs_self _).trans_lt (h k)
  have habs (j : ℕ) (hj : i < j) : |r i| < r j := (h i).trans_le (hmono.monotone hj)
  have hint (k : ℕ) : Integrable (fun x : ℕ → ℝ => f (x k)) μ := by
    have hm : Measurable (fun x : ℕ → ℝ => x k) := measurable_pi_apply k
    have hk : Integrable f (μ.map fun x => x k) := by
      rw [poissonPathMeasure_uniform_marginal hr h k]
      exact hfi
    exact hk.comp_measurable hm
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rcases (Nat.lt_succ_iff.mp hij).eq_or_lt with rfl | hij'
  · exact condExp_poissonAngle_succ h i hf (hint _)
  · let g (θ : ℝ) := ∫ φ, f φ ∂poissonAngleKernel (r j) (r (j + 1)) θ
    let _ := poissonAngleKernel_isMarkov (h j)
    let _ := poissonAngleKernel_isMarkov (habs j hij')
    let _ := poissonAngleKernel_isMarkov (habs (j + 1) hij)
    have hg : StronglyMeasurable g := hf.integral_kernel
    have hgC (θ : ℝ) : ‖g θ‖ ≤ (r (j + 1) + |r j|) / (r (j + 1) - |r j|) *
        ∫ t, ‖f t‖ ∂uniformAngleLaw := norm_integral_poissonAngleKernel_le (h j) θ hfi
    let F : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) := Filtration.piLE
    refine (condExp_condExp_of_le (μ := μ) (F.mono hij'.le) (F.le j)).symm.trans ?_
    refine (condExp_congr_ae (condExp_poissonAngle_succ h j hf (hint _))).trans ?_
    refine (condExp_poissonAngle h hij' hg hgC).trans (Filter.Eventually.of_forall fun x => ?_)
    have hcomp := poissonAngleKernel_comp (habs j hij') (hmono (Nat.lt_succ_self j))
    have hfi' : Integrable f
        ((poissonAngleKernel (r j) (r (j + 1)) ∘ₖ poissonAngleKernel (r i) (r j)) (x i)) := by
      rw [hcomp]
      exact integrable_poissonAngleKernel (habs (j + 1) hij) _ hfi
    exact (Kernel.integral_comp hfi').symm.trans (by rw [hcomp])

/-! ### The conditional law of the endpoint -/

omit [CompleteSpace E] in
/-- The Poisson integral at the origin is the mean. -/
theorem poissonInt_origin {φ : UnitAddCircle → E} : poissonInt φ 0 = ∫ x, φ x ∂mT := by
  rw [poissonInt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [poissonKernel_def]

/-- **Lemma 5.1 (iii), conditional law of the endpoint.** For an integrable boundary function
`φ` and `0 ≤ k ≤ n`: `E[φ(X) | 𝓕_k] = P[φ](Z_k)` almost surely. -/
theorem condExp_chainEnd {n k : ℕ} (hk : k ≤ n) {φ : UnitAddCircle → E} (hφ : Integrable φ mT) :
    (chainMeasure n)[fun θ => φ (chainEnd n θ) | chainFiltration k] =ᵐ[chainMeasure n]
      fun θ => poissonInt φ (chainPt n k θ) := by
  let ψ := hφ.aestronglyMeasurable.mk φ
  have hψ : StronglyMeasurable ψ := hφ.aestronglyMeasurable.stronglyMeasurable_mk
  have hφψ : φ =ᵐ[mT] ψ := hφ.aestronglyMeasurable.ae_eq_mk
  have hψi : Integrable ψ mT := hφ.congr hφψ
  have h1 : (fun θ => φ (chainEnd n θ)) =ᵐ[chainMeasure n] fun θ => ψ (chainEnd n θ) :=
    ae_eq_comp_chainDir n (n + 1) hφψ
  have h2 : poissonInt φ = poissonInt ψ := funext fun w => integral_congr_ae
    (hφψ.mono fun x hx => congrArg (fun v => poissonKernel 0 w (circ x) • v) hx)
  rw [h2]
  refine (condExp_congr_ae h1).trans ?_
  cases k with
  | zero =>
    rw [chainFiltration_zero, condExp_bot]
    refine Filter.EventuallyEq.of_eq (funext fun θ => ?_)
    rw [chainPt_zero, poissonInt_origin]
    exact integral_chainEnd n hψ.aestronglyMeasurable
  | succ k =>
    have hkn : k < n := hk
    have hfi : Integrable (fun t => ψ (angleT t)) uniformAngleLaw := by
      rw [← map_uniformAngleLaw_angleT] at hψi
      exact hψi.comp_measurable measurable_angleT
    refine (condExp_poissonPath_angle (chainRadius_nonneg n) (chainRadius_lt n) hkn
      (hψ.comp_measurable measurable_angleT) hfi).trans (Filter.Eventually.of_forall fun x => ?_)
    change ∫ t, ψ (angleT t) ∂poissonAngleKernel (chainRadius n k) (chainRadius n n) (x k) =
      poissonInt ψ (circleMap 0 (chainRadius n k) (x k))
    rw [chainRadius_self]
    exact integral_poissonAngleKernel_angleT
      (by rw [abs_of_pos (chainRadius_pos n k)]; exact chainRadius_lt_one hkn) _
      hψ.aestronglyMeasurable

/-- **Lemma 5.1 (iii), conditional law of the endpoint, integral form.** For an
`𝓕_k`-measurable set `S`, `0 ≤ k ≤ n`: `∫_S φ(X) = ∫_S P[φ](Z_k)`. -/
theorem setIntegral_chainEnd {n k : ℕ} (hk : k ≤ n) {φ : UnitAddCircle → E}
    (hφ : Integrable φ mT) {S : Set (ℕ → ℝ)} (hS : MeasurableSet[chainFiltration k] S) :
    ∫ θ in S, φ (chainEnd n θ) ∂chainMeasure n =
      ∫ θ in S, poissonInt φ (chainPt n k θ) ∂chainMeasure n := by
  rw [← setIntegral_condExp (chainFiltration.le k) (integrable_comp_chainEnd n hφ) hS]
  exact integral_congr_ae (ae_restrict_of_ae (condExp_chainEnd hk hφ))

/-- The Poisson integral of an integrable boundary function is a martingale along the chain. -/
theorem condExp_poissonInt_chainPt_succ {n k : ℕ} (hk : k < n) {φ : UnitAddCircle → E}
    (hφ : Integrable φ mT) :
    (chainMeasure n)[fun θ => poissonInt φ (chainPt n (k + 1) θ) | chainFiltration k]
      =ᵐ[chainMeasure n] fun θ => poissonInt φ (chainPt n k θ) :=
  (condExp_congr_ae (condExp_chainEnd (Nat.succ_le_of_lt hk) hφ)).symm.trans
    ((condExp_condExp_of_le (chainFiltration.mono (Nat.le_succ k))
      (chainFiltration.le (k + 1))).trans (condExp_chainEnd hk.le hφ))

/-- The probability of an event of the history together with `X ∈ A` is the integral of the
harmonic measure `ω_{Z_k}(A) = P[1_A](Z_k)` over the event. -/
theorem chainMeasure_inter_chainEnd {n k : ℕ} (hk : k ≤ n) {S : Set (ℕ → ℝ)}
    (hS : MeasurableSet[chainFiltration k] S) {A : Set UnitAddCircle} (hA : MeasurableSet A) :
    (chainMeasure n).real (S ∩ chainEnd n ⁻¹' A) =
      ∫ θ in S, poissonInt (A.indicator fun _ => (1 : ℝ)) (chainPt n k θ) ∂chainMeasure n := by
  rw [← setIntegral_chainEnd hk ((integrable_const (1 : ℝ)).indicator hA) hS]
  have hB : MeasurableSet (chainEnd n ⁻¹' A) := measurable_chainEnd n hA
  change (chainMeasure n).real (S ∩ chainEnd n ⁻¹' A) =
    ∫ θ, (chainEnd n ⁻¹' A).indicator (fun _ => (1 : ℝ)) θ ∂(chainMeasure n).restrict S
  refine Eq.symm ((integral_indicator_one (μ := (chainMeasure n).restrict S) hB).trans ?_)
  rw [measureReal_restrict_apply hB, Set.inter_comm]

end StrongCarleson
