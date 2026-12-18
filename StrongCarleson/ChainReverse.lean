module

public import StrongCarleson.ChainLaw

/-!
# The Poisson chain: the joint law of a point and the endpoint, and its reversal

Lemma 5.1 (iii) of the manuscript, formula (5.10). For `1 ≤ k ≤ n` the pair `(Y_k, X)`, where
`Y_k` is the direction of `Z_k` and `X` is the endpoint, has the density
`P(r_k e(y), e(x)) = P(r_k e(x), e(y))` with respect to `m × m`, `r_k = 1 - 2^{-k}`. Read in
the second form, the conditional law of `Y_k` given `X = x` is the harmonic measure `ω_{r_k x}`.
Conditional probabilities given `X = x` are stated in integral form:
`P(Y_k ∈ S, X ∈ A) = ∫_A ω_{r_k x}(S) dm(x)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory AveragedCuts Set
open scoped ENNReal

namespace StrongCarleson

/-- Pushing forward a measure with a density that factors through the map. -/
theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) {f : α → β} (hf : Measurable f) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (ν.withDensity (g ∘ f)).map f = (ν.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hg hf]
  rfl

theorem angleT_surjective : Function.Surjective angleT := by
  intro x
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨u * (2 * Real.pi), by rw [angleT, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']⟩

/-- The symmetry of the Poisson kernel behind the reversal (5.10):
`P(r e(x), e(y)) = P(r e(y), e(x))`. -/
theorem poissonKernel_mul_circ_symm {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (x y : UnitAddCircle) :
    poissonKernel 0 ((r : ℂ) * circ x) (circ y) = poissonKernel 0 ((r : ℂ) * circ y) (circ x) := by
  obtain ⟨s, rfl⟩ := angleT_surjective x
  obtain ⟨t, rfl⟩ := angleT_surjective y
  rw [← circleMap_eq_mul_circ_angleT, ← circleMap_eq_mul_circ_angleT, circ_angleT, circ_angleT]
  exact poissonKernel_circleMap_ang_symm hr hr1 s t

theorem measurable_poissonKernel_circ (c : ℂ) :
    Measurable fun p : UnitAddCircle × UnitAddCircle =>
      ENNReal.ofReal (poissonKernel 0 (c * circ p.2) (circ p.1)) := by
  have hm : Measurable fun q : ℂ × ℂ => poissonKernel 0 q.1 q.2 := by
    simp only [poissonKernel_def]
    fun_prop
  have hc : Measurable circ := continuous_circ.measurable
  exact (hm.comp ((measurable_const.mul (hc.comp measurable_snd)).prodMk
    (hc.comp measurable_fst))).ennreal_ofReal

/-- **Formula (5.10): the joint law of `(Y_k, X)`.** For `1 ≤ k ≤ n` the pair formed by the
direction of `Z_k` and the endpoint `X` has the density `(y, x) ↦ P(r_k e(x), e(y))` with respect
to `m × m`. -/
theorem map_chainDir_chainEnd {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (chainMeasure n).map (fun θ => (chainDir k θ, chainEnd n θ)) =
      (mT.prod mT).withDensity fun p => ENNReal.ofReal
        (poissonKernel 0 (((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ p.2) (circ p.1)) := by
  set G : UnitAddCircle × UnitAddCircle → ℝ≥0∞ := fun p => ENNReal.ofReal
    (poissonKernel 0 (((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ p.2) (circ p.1)) with hG
  have hGm : Measurable G := measurable_poissonKernel_circ _
  have hpair := poissonPathMeasure_pair_density (chainRadius_nonneg n) (chainRadius_lt n)
    (show k - 1 < n by omega)
  have hr0 : 0 ≤ 1 - ((2 : ℝ) ^ k)⁻¹ := by
    rw [← chainRadius_pred hk hkn]
    exact chainRadius_nonneg n _
  have hr1 : 1 - ((2 : ℝ) ^ k)⁻¹ < 1 := by
    have : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := by positivity
    linarith
  have hd : (fun z : ℝ × ℝ => angularPoissonDensity (chainRadius n (k - 1)) (chainRadius n n)
      z.1 z.2) = G ∘ Prod.map angleT angleT := by
    funext z
    simp only [angularPoissonDensity, Function.comp_apply, Prod.map_fst, Prod.map_snd, hG]
    rw [chainRadius_self, chainRadius_pred hk hkn, poissonKernel_circleMap_ang_symm hr0 hr1,
      circleMap_eq_mul_circ_angleT, circ_angleT, circ_angleT]
  have hmap : Measurable (Prod.map angleT angleT) := measurable_angleT.prodMap measurable_angleT
  have hev : Measurable fun x : ℕ → ℝ => (x (k - 1), x n) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  change (chainMeasure n).map (Prod.map angleT angleT ∘ fun x => (x (k - 1), x n)) = _
  rw [← Measure.map_map hmap hev]
  change ((poissonPathMeasure (chainRadius n) (chainRadius_lt n)).map
    (fun x => (x (k - 1), x n))).map (Prod.map angleT angleT) = _
  rw [hpair, hd, map_withDensity_comp _ hmap hGm,
    ← Measure.map_prod_map _ _ measurable_angleT measurable_angleT, map_uniformAngleLaw_angleT]

/-- **Formula (5.10) for nonnegative functions**: for `1 ≤ k ≤ n` and measurable `F ≥ 0`,
`E F(Y_k, X) = ∫ (∫ F(y, x) dω_{r_k x}(y)) dm(x)`. -/
theorem lintegral_chainDir_chainEnd {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {F : UnitAddCircle × UnitAddCircle → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ θ, F (chainDir k θ, chainEnd n θ) ∂chainMeasure n =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal
        (poissonKernel 0 (((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ x) (circ y)) * F (y, x)
          ∂mT ∂mT := by
  have hGm := measurable_poissonKernel_circ ((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ)
  have hev : Measurable fun θ => (chainDir k θ, chainEnd n θ) :=
    (measurable_chainDir k).prodMk (measurable_chainEnd n)
  rw [← lintegral_map hF hev, map_chainDir_chainEnd hk hkn,
    lintegral_withDensity_eq_lintegral_mul _ hGm hF, lintegral_prod_symm' _ (hGm.mul hF)]
  rfl

/-- **Formula (5.10) in integral form.** For Borel sets `S`, `A` of the circle and `1 ≤ k ≤ n`:
`P(Y_k ∈ S, X ∈ A) = ∫_A ω_{r_k x}(S) dm(x)`, where `Y_k` is the direction of `Z_k`. -/
theorem chainMeasure_chainDir_chainEnd {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {S A : Set UnitAddCircle} (hS : MeasurableSet S) (hA : MeasurableSet A) :
    chainMeasure n {θ | chainDir k θ ∈ S ∧ chainEnd n θ ∈ A} =
      ∫⁻ x in A, ∫⁻ y in S, ENNReal.ofReal
        (poissonKernel 0 (((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ x) (circ y)) ∂mT ∂mT := by
  have hGm := measurable_poissonKernel_circ ((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ)
  have hev : Measurable fun θ => (chainDir k θ, chainEnd n θ) :=
    (measurable_chainDir k).prodMk (measurable_chainEnd n)
  change chainMeasure n ((fun θ => (chainDir k θ, chainEnd n θ)) ⁻¹' S ×ˢ A) = _
  rw [← Measure.map_apply hev (hS.prod hA), map_chainDir_chainEnd hk hkn,
    withDensity_apply _ (hS.prod hA), setLIntegral_prod_symm _ hGm.aemeasurable]

/-- Formula (5.10) for a nonnegative function of the endpoint on the event `Y_k ∈ S`:
`E[f(X); Y_k ∈ S, X ∈ A] = ∫_A ω_{r_k x}(S) f(x) dm(x)`. -/
theorem setLIntegral_chainDir_chainEnd {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {S A : Set UnitAddCircle} (hS : MeasurableSet S) (hA : MeasurableSet A)
    {f : UnitAddCircle → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ in {θ | chainDir k θ ∈ S ∧ chainEnd n θ ∈ A}, f (chainEnd n θ) ∂chainMeasure n =
      ∫⁻ x in A, (∫⁻ y in S, ENNReal.ofReal
        (poissonKernel 0 (((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ x) (circ y)) ∂mT) * f x
          ∂mT := by
  have hGm := measurable_poissonKernel_circ ((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ)
  have hev : Measurable fun θ => (chainDir k θ, chainEnd n θ) :=
    (measurable_chainDir k).prodMk (measurable_chainEnd n)
  have hg : Measurable fun p : UnitAddCircle × UnitAddCircle => f p.2 := hf.comp measurable_snd
  change ∫⁻ θ in (fun θ => (chainDir k θ, chainEnd n θ)) ⁻¹' S ×ˢ A,
    (fun p : UnitAddCircle × UnitAddCircle => f p.2) (chainDir k θ, chainEnd n θ)
      ∂chainMeasure n = _
  rw [← setLIntegral_map (hS.prod hA) hg hev, map_chainDir_chainEnd hk hkn,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hGm hg (hS.prod hA),
    setLIntegral_prod_symm _ (hGm.mul hg).aemeasurable]
  refine lintegral_congr fun x => ?_
  exact lintegral_mul_const (f x) (hGm.comp (measurable_id.prodMk measurable_const))

end StrongCarleson
