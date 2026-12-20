module

public import StrongCarleson.MainTheoremLayer

/-!
# The range of large heights in Section 11.5

For `T ≥ K₁σ_*` the proof of (11.11) in Section 11.5 substitutes `T = K₁σ` and applies Proposition 11.1 and
the two maximal estimates (5.11), (5.12). This file contains this step for a general function `H`
and general `ℝ≥0∞`-valued functions `G`, `g` on a finite measure space, with the three estimates
as hypotheses (`lintegral_Ioi_meas_lt_le_tail`).

Instead of the integrals `∫ σ^{-2} dσ` and `∫ e^{-σ} σ^{-1} dσ` of the manuscript we bound both
integrands by a multiple of `T^{-2}`; this changes only the constant.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace StrongCarleson

/-- The term of (5.11) with `λ = σ²`, `σ = T / K`. -/
theorem tail_weak_term {K T : ℝ} (hK : 0 < K) (hT : 1 ≤ T) :
    1 / (T / K) ^ 2 = K ^ 2 * T ^ (-2 : ℝ) := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  rw [Real.rpow_neg hT0.le, Real.rpow_two]
  field_simp

/-- The exponential term of Proposition 11.1 with `σ = T / K`. -/
theorem tail_exp_term {K T : ℝ} (hK : 0 < K) (hT : 1 ≤ T) :
    Real.exp (-(T / K)) / (T / K) ≤ K ^ 2 * T ^ (-2 : ℝ) := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hσ : 0 < T / K := div_pos hT0 hK
  have hexp : Real.exp (-(T / K)) ≤ K / T := by
    rw [Real.exp_neg, ← inv_div T K]
    exact inv_anti₀ hσ (by linarith [Real.add_one_le_exp (T / K)])
  rw [Real.rpow_neg hT0.le, Real.rpow_two]
  calc Real.exp (-(T / K)) / (T / K) ≤ K / T / (T / K) :=
        div_le_div_of_nonneg_right hexp hσ.le
    _ = K ^ 2 * (T ^ 2)⁻¹ := by field_simp

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {H : X → ℝ}
  {G g : X → ℝ≥0∞}

/-- Pointwise form of the tail estimate: Proposition 11.1 at `σ = t / K` and (5.11) at
`λ = σ²`. -/
theorem tail_pointwise {δ σs K E C₂ C₃ t : ℝ} (hK : 0 < K) (hE : 0 ≤ E)
    (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃)
    (hT : ∀ σ : ℝ, σs ≤ σ → (μ {x | K * σ < H x}).toReal ≤
      (μ {x | ENNReal.ofReal (δ * σ) < G x}).toReal +
        (μ {x | ENNReal.ofReal (σ ^ 2) < g x}).toReal + C₂ * Real.exp (-σ) * E / σ)
    (hW : ∀ lam : ℝ, 0 < lam → (μ {x | ENNReal.ofReal lam < g x}).toReal ≤ C₃ * E / lam)
    (ht1 : 1 ≤ t) (htσ : K * σs ≤ t) :
    μ {x | t < H x} ≤
      μ {x | ENNReal.ofReal (δ / K * t) < G x} +
        ENNReal.ofReal ((C₃ + C₂) * K ^ 2 * E) * ENNReal.ofReal (t ^ (-2 : ℝ)) := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  have hσ : σs ≤ t / K := by
    rw [le_div_iff₀ hK]
    linarith
  have h := hT (t / K) hσ
  rw [show K * (t / K) = t by field_simp, show δ * (t / K) = δ / K * t by ring] at h
  have hw := hW ((t / K) ^ 2) (pow_pos (div_pos ht0 hK) 2)
  have hQ : 0 ≤ t ^ (-2 : ℝ) := Real.rpow_nonneg ht0.le _
  have hD : 0 ≤ (C₃ + C₂) * K ^ 2 * E := mul_nonneg (mul_nonneg (add_nonneg h3 h2)
    (sq_nonneg K)) hE
  have hreal : (μ {x | t < H x}).toReal ≤
      (μ {x | ENNReal.ofReal (δ / K * t) < G x}).toReal +
        (C₃ + C₂) * K ^ 2 * E * t ^ (-2 : ℝ) := by
    have h5 : C₃ * E / (t / K) ^ 2 = C₃ * E * (K ^ 2 * t ^ (-2 : ℝ)) := by
      rw [← tail_weak_term hK ht1]
      ring
    have h6 : C₂ * Real.exp (-(t / K)) * E / (t / K) ≤ C₂ * E * (K ^ 2 * t ^ (-2 : ℝ)) := by
      calc C₂ * Real.exp (-(t / K)) * E / (t / K)
          = C₂ * E * (Real.exp (-(t / K)) / (t / K)) := by ring
        _ ≤ C₂ * E * (K ^ 2 * t ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (tail_exp_term hK ht1) (mul_nonneg h2 hE)
    rw [h5] at hw
    linarith
  calc μ {x | t < H x} = ENNReal.ofReal (μ {x | t < H x}).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    _ ≤ ENNReal.ofReal ((μ {x | ENNReal.ofReal (δ / K * t) < G x}).toReal +
          (C₃ + C₂) * K ^ 2 * E * t ^ (-2 : ℝ)) := ENNReal.ofReal_le_ofReal hreal
    _ = μ {x | ENNReal.ofReal (δ / K * t) < G x} +
          ENNReal.ofReal ((C₃ + C₂) * K ^ 2 * E) * ENNReal.ofReal (t ^ (-2 : ℝ)) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hD hQ),
          ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_mul hD]

/-- The range `T > A ≥ max(1, K σ_*)` of Section 11.5: Proposition 11.1, (5.11) and (5.12)
bound the layer cake integral by a multiple of `E`. -/
theorem lintegral_Ioi_meas_lt_le_tail (hG : Measurable G) {δ σs K A E C₂ C₃ C₄ : ℝ}
    (hδ : 0 < δ) (hK : 0 < K) (hA : 1 ≤ A) (hAσ : K * σs ≤ A) (hE : 0 ≤ E)
    (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃) (h4 : 0 ≤ C₄)
    (hT : ∀ σ : ℝ, σs ≤ σ → (μ {x | K * σ < H x}).toReal ≤
      (μ {x | ENNReal.ofReal (δ * σ) < G x}).toReal +
        (μ {x | ENNReal.ofReal (σ ^ 2) < g x}).toReal + C₂ * Real.exp (-σ) * E / σ)
    (hW : ∀ lam : ℝ, 0 < lam → (μ {x | ENNReal.ofReal lam < g x}).toReal ≤ C₃ * E / lam)
    (hS : ∫⁻ x, G x ∂μ ≤ ENNReal.ofReal (C₄ * E)) :
    ∫⁻ t in Ioi A, μ {x | t < H x} ≤
      ENNReal.ofReal (((δ / K)⁻¹ * C₄ + (C₃ + C₂) * K ^ 2) * E) := by
  have hc : 0 < δ / K := div_pos hδ hK
  have hD : 0 ≤ (C₃ + C₂) * K ^ 2 * E := mul_nonneg (mul_nonneg (add_nonneg h3 h2)
    (sq_nonneg K)) hE
  have hc0 : 0 ≤ (δ / K)⁻¹ := inv_nonneg.2 hc.le
  have hmeas : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (-2 : ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  calc ∫⁻ t in Ioi A, μ {x | t < H x}
      ≤ ∫⁻ t in Ioi A, (μ {x | ENNReal.ofReal (δ / K * t) < G x} +
          ENNReal.ofReal ((C₃ + C₂) * K ^ 2 * E) * ENNReal.ofReal (t ^ (-2 : ℝ))) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht =>
          tail_pointwise μ hK hE h2 h3 hT hW (hA.trans (le_of_lt ht)) (hAσ.trans (le_of_lt ht))
    _ = (∫⁻ t in Ioi A, μ {x | ENNReal.ofReal (δ / K * t) < G x}) +
          ∫⁻ t in Ioi A, ENNReal.ofReal ((C₃ + C₂) * K ^ 2 * E) *
            ENNReal.ofReal (t ^ (-2 : ℝ)) :=
        lintegral_add_right _ (hmeas.const_mul _)
    _ ≤ ENNReal.ofReal (δ / K)⁻¹ * ENNReal.ofReal (C₄ * E) +
          ENNReal.ofReal ((C₃ + C₂) * K ^ 2 * E) * 1 := by
        refine add_le_add ?_ ?_
        · exact ((lintegral_mono_set (Ioi_subset_Ioi (zero_le_one.trans hA))).trans
            (lintegral_meas_lt_mul_le μ hG hc)).trans (mul_le_mul' le_rfl hS)
        · rw [lintegral_const_mul _ hmeas]
          exact mul_le_mul' le_rfl (lintegral_Ioi_rpow_neg_two_le hA)
    _ = ENNReal.ofReal (((δ / K)⁻¹ * C₄ + (C₃ + C₂) * K ^ 2) * E) := by
        rw [mul_one, ← ENNReal.ofReal_mul hc0,
          ← ENNReal.ofReal_add (mul_nonneg hc0 (mul_nonneg h4 hE)) hD]
        congr 1
        ring

end StrongCarleson
