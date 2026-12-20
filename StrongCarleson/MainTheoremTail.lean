module

public import StrongCarleson.MainTheoremLayer

/-!
# The range of large heights in Section 11.5

For `T ≥ K₁σ_*` the proof of Theorem 1.3 substitutes `T = K₁σ` and applies Proposition 11.1 and
the two maximal estimates (5.11), (5.12). This file contains this step for a general function `H`
and general `ℝ≥0∞`-valued functions `G`, `g` on a finite measure space, with the three estimates
as hypotheses (`lintegral_Ioi_meas_lt_le_tail`).

Instead of the integrals `∫ σ^{-p-1} dσ` and `∫ e^{-σ} σ^{-1} dσ` of the manuscript we bound both
integrands by a multiple of `T^{-2}`; this changes only the constant.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace StrongCarleson

/-- The term of (5.11) with `λ = σ²`, `σ = T / K`, multiplied by `T^{p-1}`. -/
theorem tail_weak_term {p K T : ℝ} (hp : 1 ≤ p) (hK : 0 < K) (hT : 1 ≤ T) :
    1 / ((T / K) ^ 2) ^ p * T ^ (p - 1) ≤ (K ^ p) ^ 2 * T ^ (-2 : ℝ) := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hX : T ≤ T ^ p := Real.self_le_rpow_of_one_le hT hp
  have hKp : 0 < K ^ p := Real.rpow_pos_of_pos hK p
  have hXpos : 0 < T ^ p := Real.rpow_pos_of_pos hT0 p
  have hσ : 0 ≤ T / K := (div_pos hT0 hK).le
  have e1 : ((T / K) ^ 2) ^ p = (T ^ p / K ^ p) ^ 2 := by
    rw [← Real.div_rpow hT0.le hK.le, ← Real.rpow_natCast ((T / K) ^ p) 2,
      ← Real.rpow_natCast (T / K) 2, ← Real.rpow_mul hσ, ← Real.rpow_mul hσ, mul_comm]
  have e3 : T ^ (-2 : ℝ) = (T ^ 2)⁻¹ := by
    rw [Real.rpow_neg hT0.le, Real.rpow_two]
  rw [e1, Real.rpow_sub_one hT0.ne', e3]
  have e4 : 1 / (T ^ p / K ^ p) ^ 2 * (T ^ p / T) = (K ^ p) ^ 2 * (T ^ p * T)⁻¹ := by
    field_simp
  rw [e4]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by positivity)
  nlinarith

/-- The exponential term of Proposition 11.1 with `σ = T / K`, multiplied by `T^{p-1}`. -/
theorem tail_exp_term {p K T : ℝ} (hK : 0 < K) (hT : 1 ≤ T) :
    Real.exp (-(T / K)) / (T / K) ^ p * T ^ (p - 1) ≤ K ^ p * K * T ^ (-2 : ℝ) := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hKp : 0 < K ^ p := Real.rpow_pos_of_pos hK p
  have hXpos : 0 < T ^ p := Real.rpow_pos_of_pos hT0 p
  have hσ : 0 < T / K := div_pos hT0 hK
  have hexp : Real.exp (-(T / K)) ≤ K / T := by
    rw [Real.exp_neg, ← inv_div T K]
    exact inv_anti₀ hσ (by linarith [Real.add_one_le_exp (T / K)])
  have e3 : T ^ (-2 : ℝ) = (T ^ 2)⁻¹ := by
    rw [Real.rpow_neg hT0.le, Real.rpow_two]
  rw [Real.div_rpow hT0.le hK.le, Real.rpow_sub_one hT0.ne', e3]
  have e4 : Real.exp (-(T / K)) / (T ^ p / K ^ p) * (T ^ p / T) =
      Real.exp (-(T / K)) * (K ^ p / T) := by
    field_simp
  rw [e4]
  calc Real.exp (-(T / K)) * (K ^ p / T) ≤ K / T * (K ^ p / T) :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = K ^ p * K * (T ^ 2)⁻¹ := by field_simp

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {H : X → ℝ}
  {G g : X → ℝ≥0∞}

/-- Pointwise form of the tail estimate: Proposition 11.1 at `σ = t / K` and (5.11) at
`λ = σ²`, multiplied by `t^{p-1}`. -/
theorem tail_pointwise {p δ σs K E C₂ C₃ t : ℝ} (hp : 1 ≤ p) (hK : 0 < K) (hE : 0 ≤ E)
    (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃)
    (hT : ∀ σ : ℝ, σs ≤ σ → (μ {x | K * σ < H x}).toReal ≤
      (μ {x | ENNReal.ofReal (δ * σ) < G x}).toReal +
        (μ {x | ENNReal.ofReal (σ ^ 2) < g x}).toReal + C₂ * Real.exp (-σ) * E / σ ^ p)
    (hW : ∀ lam : ℝ, 0 < lam → (μ {x | ENNReal.ofReal lam < g x}).toReal ≤ C₃ * E / lam ^ p)
    (ht1 : 1 ≤ t) (htσ : K * σs ≤ t) :
    μ {x | t < H x} * ENNReal.ofReal (t ^ (p - 1)) ≤
      μ {x | ENNReal.ofReal (δ / K * t) < G x} * ENNReal.ofReal (t ^ (p - 1)) +
        ENNReal.ofReal ((C₃ * (K ^ p) ^ 2 + C₂ * (K ^ p * K)) * E) *
          ENNReal.ofReal (t ^ (-2 : ℝ)) := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  have hσ : σs ≤ t / K := by
    rw [le_div_iff₀ hK]
    linarith
  have h := hT (t / K) hσ
  rw [show K * (t / K) = t by field_simp, show δ * (t / K) = δ / K * t by ring] at h
  have hw := hW ((t / K) ^ 2) (pow_pos (div_pos ht0 hK) 2)
  have hP : 0 ≤ t ^ (p - 1) := Real.rpow_nonneg ht0.le _
  have hQ : 0 ≤ t ^ (-2 : ℝ) := Real.rpow_nonneg ht0.le _
  have hKp : 0 ≤ K ^ p := Real.rpow_nonneg hK.le p
  have hD : 0 ≤ (C₃ * (K ^ p) ^ 2 + C₂ * (K ^ p * K)) * E :=
    mul_nonneg (add_nonneg (mul_nonneg h3 (sq_nonneg _))
      (mul_nonneg h2 (mul_nonneg hKp hK.le))) hE
  have hreal : (μ {x | t < H x}).toReal * t ^ (p - 1) ≤
      (μ {x | ENNReal.ofReal (δ / K * t) < G x}).toReal * t ^ (p - 1) +
        (C₃ * (K ^ p) ^ 2 + C₂ * (K ^ p * K)) * E * t ^ (-2 : ℝ) := by
    have h5 : (μ {x | ENNReal.ofReal ((t / K) ^ 2) < g x}).toReal * t ^ (p - 1) ≤
        C₃ * E * ((K ^ p) ^ 2 * t ^ (-2 : ℝ)) := by
      calc (μ {x | ENNReal.ofReal ((t / K) ^ 2) < g x}).toReal * t ^ (p - 1)
          ≤ C₃ * E / ((t / K) ^ 2) ^ p * t ^ (p - 1) := mul_le_mul_of_nonneg_right hw hP
        _ = C₃ * E * (1 / ((t / K) ^ 2) ^ p * t ^ (p - 1)) := by ring
        _ ≤ C₃ * E * ((K ^ p) ^ 2 * t ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (tail_weak_term hp hK ht1) (mul_nonneg h3 hE)
    have h6 : C₂ * Real.exp (-(t / K)) * E / (t / K) ^ p * t ^ (p - 1) ≤
        C₂ * E * (K ^ p * K * t ^ (-2 : ℝ)) := by
      calc C₂ * Real.exp (-(t / K)) * E / (t / K) ^ p * t ^ (p - 1)
          = C₂ * E * (Real.exp (-(t / K)) / (t / K) ^ p * t ^ (p - 1)) := by ring
        _ ≤ C₂ * E * (K ^ p * K * t ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (tail_exp_term hK ht1) (mul_nonneg h2 hE)
    have h7 := mul_le_mul_of_nonneg_right h hP
    linarith
  calc μ {x | t < H x} * ENNReal.ofReal (t ^ (p - 1))
      = ENNReal.ofReal ((μ {x | t < H x}).toReal * t ^ (p - 1)) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    _ ≤ ENNReal.ofReal ((μ {x | ENNReal.ofReal (δ / K * t) < G x}).toReal * t ^ (p - 1) +
          (C₃ * (K ^ p) ^ 2 + C₂ * (K ^ p * K)) * E * t ^ (-2 : ℝ)) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = μ {x | ENNReal.ofReal (δ / K * t) < G x} * ENNReal.ofReal (t ^ (p - 1)) +
          ENNReal.ofReal ((C₃ * (K ^ p) ^ 2 + C₂ * (K ^ p * K)) * E) *
            ENNReal.ofReal (t ^ (-2 : ℝ)) := by
        rw [ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg hP) (mul_nonneg hD hQ),
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top μ _),
          ENNReal.ofReal_mul hD]

/-- The range `T > A ≥ max(1, K σ_*)` of Section 11.5: Proposition 11.1, (5.11) and (5.12)
bound the layer cake integral by a multiple of `E`. -/
theorem lintegral_Ioi_meas_lt_le_tail (hG : Measurable G) {p δ σs K A E C₂ C₃ C₄ : ℝ}
    (hp : 1 ≤ p) (hδ : 0 < δ) (hK : 0 < K) (hA : 1 ≤ A) (hAσ : K * σs ≤ A) (hE : 0 ≤ E)
    (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃) (h4 : 0 ≤ C₄)
    (hT : ∀ σ : ℝ, σs ≤ σ → (μ {x | K * σ < H x}).toReal ≤
      (μ {x | ENNReal.ofReal (δ * σ) < G x}).toReal +
        (μ {x | ENNReal.ofReal (σ ^ 2) < g x}).toReal + C₂ * Real.exp (-σ) * E / σ ^ p)
    (hW : ∀ lam : ℝ, 0 < lam → (μ {x | ENNReal.ofReal lam < g x}).toReal ≤ C₃ * E / lam ^ p)
    (hS : ∫⁻ x, G x ^ p ∂μ ≤ ENNReal.ofReal (C₄ * E)) :
    ∫⁻ t in Ioi A, μ {x | t < H x} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (((p * (δ / K) ^ p)⁻¹ * C₄ +
        (C₃ * (K ^ p) ^ 2 + C₂ * (K ^ p * K))) * E) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hc : 0 < δ / K := div_pos hδ hK
  have hKp : 0 ≤ K ^ p := Real.rpow_nonneg hK.le p
  have hD : 0 ≤ (C₃ * (K ^ p) ^ 2 + C₂ * (K ^ p * K)) * E :=
    mul_nonneg (add_nonneg (mul_nonneg h3 (sq_nonneg _))
      (mul_nonneg h2 (mul_nonneg hKp hK.le))) hE
  have hc0 : 0 ≤ (p * (δ / K) ^ p)⁻¹ :=
    inv_nonneg.2 (mul_nonneg hp0.le (Real.rpow_nonneg hc.le p))
  have hmeas : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (-2 : ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  calc ∫⁻ t in Ioi A, μ {x | t < H x} * ENNReal.ofReal (t ^ (p - 1))
      ≤ ∫⁻ t in Ioi A, (μ {x | ENNReal.ofReal (δ / K * t) < G x} * ENNReal.ofReal (t ^ (p - 1)) +
          ENNReal.ofReal ((C₃ * (K ^ p) ^ 2 + C₂ * (K ^ p * K)) * E) *
            ENNReal.ofReal (t ^ (-2 : ℝ))) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht =>
          tail_pointwise μ hp hK hE h2 h3 hT hW (hA.trans (le_of_lt ht)) (hAσ.trans (le_of_lt ht))
    _ = (∫⁻ t in Ioi A, μ {x | ENNReal.ofReal (δ / K * t) < G x} * ENNReal.ofReal (t ^ (p - 1))) +
          ∫⁻ t in Ioi A, ENNReal.ofReal ((C₃ * (K ^ p) ^ 2 + C₂ * (K ^ p * K)) * E) *
            ENNReal.ofReal (t ^ (-2 : ℝ)) :=
        lintegral_add_right _ (hmeas.const_mul _)
    _ ≤ ENNReal.ofReal (p * (δ / K) ^ p)⁻¹ * ENNReal.ofReal (C₄ * E) +
          ENNReal.ofReal ((C₃ * (K ^ p) ^ 2 + C₂ * (K ^ p * K)) * E) * 1 := by
        refine add_le_add ?_ ?_
        · exact ((lintegral_mono_set (Ioi_subset_Ioi (zero_le_one.trans hA))).trans
            (lintegral_meas_lt_mul_le μ hG hp0 hc)).trans (mul_le_mul' le_rfl hS)
        · rw [lintegral_const_mul _ hmeas]
          exact mul_le_mul' le_rfl (lintegral_Ioi_rpow_neg_two_le hA)
    _ = ENNReal.ofReal (((p * (δ / K) ^ p)⁻¹ * C₄ +
          (C₃ * (K ^ p) ^ 2 + C₂ * (K ^ p * K))) * E) := by
        rw [mul_one, ← ENNReal.ofReal_mul hc0,
          ← ENNReal.ofReal_add (mul_nonneg hc0 (mul_nonneg h4 hE)) hD]
        congr 1
        ring

end StrongCarleson
