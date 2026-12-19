module

public import StrongCarleson.TailBirthsGrouping
public import StrongCarleson.CountDefs

/-!
# The constants of Proposition 11.1

Sections 11.3 and 11.4 of the manuscript, numerical part.

* `tailC11 p C₀` is the exponent `C_{11,p}` of (11.8): for `σ ≥ 1` and `θ = e^{-C₇𝖫}` the
  factor `(1 + σ²)^{2p+3} + (k/θ)^{p+1}` of Lemma 10.2 is at most `e^{C₁₁σ}`
  (`narrow_factor_le`);
* `tailK1 p C₀ = C₁₁ + 10C₉ + 3` is the constant `K₁`;
* `tailSigma p C₀ C₅` is the threshold `σ_*`: it exceeds `K₁`, is at least `1`, and for
  `σ ≥ σ_*` the factor `2C₈e^{(1+δ)σ-10σ}` of the estimate for the children is at most `1/2`
  (`children_factor_le`), where `C₈ = 4C₅e^{2ϱ₀}`.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

/-- The exponent `C_{11,p}` of (11.8). -/
def tailC11 (p C₀ : ℝ) : ℝ :=
  2 * (2 * p + 3) + (C₀ * (2 + 10 * groupC7) + 1 + 10 * groupC7) * (p + 1) + 1

/-- The constant `K₁ = C_{11,p} + 10C₉ + 3` of Proposition 11.1. -/
def tailK1 (p C₀ : ℝ) : ℝ := tailC11 p C₀ + 10 * groupC9 + 3

/-- The threshold `σ_*` of Proposition 11.1. -/
def tailSigma (p C₀ C₅ : ℝ) : ℝ := max (tailK1 p C₀ + 1) (16 * C₅ * Real.exp (2 * rho0))

theorem tailC11_nonneg {p C₀ : ℝ} (hp : 1 ≤ p) (hC₀ : 0 < C₀) : 0 ≤ tailC11 p C₀ := by
  have h7 := groupC7_pos
  have h1 : 0 ≤ C₀ * (2 + 10 * groupC7) + 1 + 10 * groupC7 := by positivity
  have h2 : 0 ≤ (C₀ * (2 + 10 * groupC7) + 1 + 10 * groupC7) * (p + 1) :=
    mul_nonneg h1 (by linarith)
  unfold tailC11
  linarith

theorem three_le_tailK1 {p C₀ : ℝ} (hp : 1 ≤ p) (hC₀ : 0 < C₀) : 3 ≤ tailK1 p C₀ := by
  have h1 := tailC11_nonneg hp hC₀
  have h9 := groupC9_pos
  unfold tailK1
  linarith

theorem tailK1_lt_tailSigma (p C₀ C₅ : ℝ) : tailK1 p C₀ < tailSigma p C₀ C₅ :=
  (lt_add_one _).trans_le (le_max_left _ _)

theorem one_le_tailSigma {p C₀ : ℝ} (hp : 1 ≤ p) (hC₀ : 0 < C₀) (C₅ : ℝ) :
    1 ≤ tailSigma p C₀ C₅ := by
  have := three_le_tailK1 hp hC₀
  have := tailK1_lt_tailSigma p C₀ C₅
  linarith

/-- `1 + σ² ≤ e^{2σ}`. -/
theorem one_add_sq_le_exp {σ : ℝ} (hσ : 0 ≤ σ) : 1 + σ ^ 2 ≤ Real.exp (2 * σ) := by
  have h1 := Real.add_one_le_exp σ
  have h2 : Real.exp (2 * σ) = Real.exp σ ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  rw [h2]
  nlinarith

/-- The integer `k` of Lemma 10.2 for `θ = e^{-C₇𝖫}` is at most linear in `σ`. -/
theorem narrowK_tailTheta_le {C₀ σ : ℝ} (hC₀ : 0 < C₀) (hσ : 1 ≤ σ) :
    (narrowK C₀ σ (tailTheta σ) : ℝ) ≤ (C₀ * (2 + 10 * groupC7) + 1) * σ := by
  have h7 := groupC7_pos
  have hlog : Real.log (1 / tailTheta σ) = groupC7 * (10 * σ) := by
    rw [tailTheta, one_div, ← Real.exp_neg, Real.log_exp]
    ring
  have hlσ : Real.log σ ≤ σ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlσ0 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have hx : 0 ≤ C₀ * (1 + Real.log σ + Real.log (1 / tailTheta σ)) := by
    rw [hlog]
    have : 0 ≤ groupC7 * (10 * σ) := by positivity
    exact mul_nonneg hC₀.le (by linarith)
  have hceil := (Nat.ceil_lt_add_one hx).le
  unfold narrowK
  refine hceil.trans ?_
  rw [hlog]
  have h3 : C₀ * (1 + Real.log σ + groupC7 * (10 * σ)) ≤ C₀ * (σ + σ + groupC7 * (10 * σ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC₀.le
  linarith

/-- The factor `k/θ` of Lemma 10.2 for `θ = e^{-C₇𝖫}` is at most exponential in `σ`. -/
theorem narrowK_div_tailTheta_le {C₀ σ : ℝ} (hC₀ : 0 < C₀) (hσ : 1 ≤ σ) :
    (narrowK C₀ σ (tailTheta σ) : ℝ) / tailTheta σ ≤
      Real.exp ((C₀ * (2 + 10 * groupC7) + 1 + 10 * groupC7) * σ) := by
  have hk := narrowK_tailTheta_le hC₀ hσ
  have h1 : (C₀ * (2 + 10 * groupC7) + 1) * σ ≤ Real.exp ((C₀ * (2 + 10 * groupC7) + 1) * σ) :=
    (by linarith : _ ≤ (C₀ * (2 + 10 * groupC7) + 1) * σ + 1).trans (Real.add_one_le_exp _)
  have h2 : (tailTheta σ)⁻¹ = Real.exp (10 * groupC7 * σ) := by
    rw [tailTheta, ← Real.exp_neg]
    congr 1
    ring
  rw [div_eq_mul_inv, h2, show (C₀ * (2 + 10 * groupC7) + 1 + 10 * groupC7) * σ =
    (C₀ * (2 + 10 * groupC7) + 1) * σ + 10 * groupC7 * σ by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (hk.trans h1) (Real.exp_pos _).le

/-- (11.8), the choice of `C_{11,p}`: the factor of Lemma 10.2 for `θ = e^{-C₇𝖫}` is at most
`e^{C₁₁σ}`. -/
theorem narrow_factor_le {p C₀ σ : ℝ} (hp : 1 ≤ p) (hC₀ : 0 < C₀) (hσ : 1 ≤ σ) :
    (1 + σ ^ 2) ^ (2 * p + 3) + (narrowK C₀ σ (tailTheta σ) / tailTheta σ) ^ (p + 1) ≤
      Real.exp (tailC11 p C₀ * σ) := by
  have h7 := groupC7_pos
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  set A : ℝ := C₀ * (2 + 10 * groupC7) + 1 + 10 * groupC7 with hA
  have hA0 : 0 ≤ A := by positivity
  have h1 : (1 + σ ^ 2) ^ (2 * p + 3) ≤ Real.exp (2 * σ * (2 * p + 3)) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow (by positivity) (one_add_sq_le_exp hσ0) (by linarith)
  have h2 : (narrowK C₀ σ (tailTheta σ) / tailTheta σ) ^ (p + 1) ≤
      Real.exp (A * σ * (p + 1)) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (tailTheta_pos σ).le)
      (narrowK_div_tailTheta_le hC₀ hσ) (by linarith)
  have ha : 0 ≤ 2 * σ * (2 * p + 3) := mul_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ A * σ * (p + 1) := mul_nonneg (mul_nonneg hA0 hσ0) (by linarith)
  have h3 : Real.exp (2 * σ * (2 * p + 3)) ≤
      Real.exp (2 * σ * (2 * p + 3) + A * σ * (p + 1)) := Real.exp_le_exp.mpr (by linarith)
  have h4 : Real.exp (A * σ * (p + 1)) ≤
      Real.exp (2 * σ * (2 * p + 3) + A * σ * (p + 1)) := Real.exp_le_exp.mpr (by linarith)
  have h5 : (2 : ℝ) ≤ Real.exp σ := by
    have := Real.add_one_le_exp σ
    linarith
  have h6 : tailC11 p C₀ * σ = σ + (2 * σ * (2 * p + 3) + A * σ * (p + 1)) := by
    rw [tailC11, hA]
    ring
  rw [h6, Real.exp_add]
  have hE := Real.exp_pos (2 * σ * (2 * p + 3) + A * σ * (p + 1))
  nlinarith

/-- The choice of `σ_*` for the children: `2C₈e^{(1+δ)σ-10σ} ≤ 1/2` with `C₈ = 4C₅e^{2ϱ₀}`. -/
theorem children_factor_le {δ σ C₅ : ℝ} (hδ1 : δ ≤ 1) (hC₅ : 0 < C₅) (hσ0 : 0 ≤ σ)
    (hσ : 16 * C₅ * Real.exp (2 * rho0) ≤ σ) :
    2 * (4 * C₅ * Real.exp (2 * rho0) * Real.exp ((1 + δ) * σ - 10 * σ)) ≤ 1 / 2 := by
  have h1 : Real.exp ((1 + δ) * σ - 10 * σ) ≤ Real.exp (-σ) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : σ * Real.exp (-σ) ≤ 1 := by
    have h := Real.add_one_le_exp σ
    have h' : Real.exp σ * Real.exp (-σ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpos := Real.exp_pos (-σ)
    nlinarith
  have hX : 0 ≤ 4 * C₅ * Real.exp (2 * rho0) := by positivity
  have hpos := Real.exp_pos (-σ)
  have h3 : 4 * C₅ * Real.exp (2 * rho0) * Real.exp ((1 + δ) * σ - 10 * σ) ≤
      4 * C₅ * Real.exp (2 * rho0) * Real.exp (-σ) := mul_le_mul_of_nonneg_left h1 hX
  have h4 : 4 * (4 * C₅ * Real.exp (2 * rho0)) * Real.exp (-σ) ≤ σ * Real.exp (-σ) :=
    mul_le_mul_of_nonneg_right (by linarith) hpos.le
  linarith

/-- The exponents of (11.10): with `K₁ = C₁₁ + 10C₉ + 3` and `t = (K₁ - 10C₉)σ`,
`e^{(1+δ)σ - t} e^{C₁₁σ} ≤ e^{-σ}`. -/
theorem tail_exponent_le {p C₀ δ σ : ℝ} (hδ1 : δ ≤ 1) (hσ0 : 0 ≤ σ) :
    Real.exp ((1 + δ) * σ - (tailK1 p C₀ * σ - groupC9 * (10 * σ))) *
      Real.exp (tailC11 p C₀ * σ) ≤ Real.exp (-σ) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  unfold tailK1
  nlinarith

end StrongCarleson
