module

public import StrongCarleson.NarrowCountObs
public import StrongCarleson.ChainArc
public import StrongCarleson.CountDefs

/-!
# The constants of Lemma 10.2

Section 10.2 of the manuscript. With `C₀ = max(80, C₆/1024)`, `k = ⌈C₀(1 + log σ + log(1/θ))⌉`
and an integer `l` such that `1024k/θ ≤ 2^l ≤ 2048k/θ`:

* `narrowK_ge`, `narrowK_sep`: `k ≥ C₀` and `C₆(1 + log σ) ≤ θ 2^l`, the separation needed by
  the coarse count;
* `narrow_small`: condition (10.4), `e^{-k} e^{2ϱ₀} σ² ≤ a/8` with `a = 2^{-l} σ / 102400`;
* `narrow_active_bound`: the bound of Lemma 6.4 (II) is at most
  `52 (1 + 2π)² 838860800^p σ^{-p} (k/θ)^{p+1} E_p`.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

/-- The constant `C_{0,p}` of Lemma 10.2 for a given constant `C₆` of Lemma 10.1. -/
def narrowC0 (C₆ : ℝ) : ℝ := max 80 (C₆ / 1024)

/-- The constant of the estimate of Lemma 10.2 for a given constant `C'` of Lemma 10.1. -/
def narrowConst (p C' : ℝ) : ℝ := C' + 52 * chainConst⁻¹ * (838860800 : ℝ) ^ p

theorem narrowC0_ge (C₆ : ℝ) : 80 ≤ narrowC0 C₆ := le_max_left _ _

theorem narrowC0_pos (C₆ : ℝ) : 0 < narrowC0 C₆ := lt_of_lt_of_le (by norm_num) (narrowC0_ge C₆)

theorem narrowConst_pos {p C' : ℝ} (hC' : 0 < C') : 0 < narrowConst p C' := by
  have := chainConst_pos
  unfold narrowConst
  positivity

/-- `e^{2ϱ₀} ≤ 64`. -/
theorem exp_two_mul_rho0_le : Real.exp (2 * rho0) ≤ 64 := by
  have h1 : Real.exp rho0 ≤ 8 := by
    rw [rho0, Real.exp_arsinh]
    have h2 : Real.sqrt (1 + Real.pi ^ 2) ≤ 4 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      nlinarith [Real.pi_lt_d2, Real.pi_pos]
    linarith [Real.pi_lt_d2]
  have h3 : Real.exp (2 * rho0) = Real.exp rho0 ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [h3]
  nlinarith [Real.exp_pos rho0]

/-- There is an integer `l` with `x ≤ 2^l ≤ 2x`, for `x ≥ 1`. -/
theorem exists_two_pow_between {x : ℝ} (hx : 1 ≤ x) : ∃ l : ℕ, x ≤ 2 ^ l ∧ (2 : ℝ) ^ l ≤ 2 * x := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hx (one_lt_two (α := ℝ))
  exact ⟨n + 1, h2.le, by rw [pow_succ]; linarith⟩

section

variable {C₀ σ θ : ℝ}

theorem le_narrowK (C₀ σ θ : ℝ) :
    C₀ * (1 + Real.log σ + Real.log (1 / θ)) ≤ narrowK C₀ σ θ := Nat.le_ceil _

theorem log_one_div_nonneg (hθ : 0 < θ) (hθ1 : θ ≤ 1) : 0 ≤ Real.log (1 / θ) :=
  Real.log_nonneg ((one_le_div hθ).2 hθ1)

/-- `k ≥ C₀`. -/
theorem narrowK_ge (hC₀ : 0 ≤ C₀) (hσ : 1 ≤ σ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    C₀ ≤ narrowK C₀ σ θ := by
  have h1 := le_narrowK C₀ σ θ
  have h2 := Real.log_nonneg hσ
  have h3 := log_one_div_nonneg hθ hθ1
  nlinarith

/-- `σ/θ ≤ e^{k/4}` if `C₀ ≥ 4`. -/
theorem div_le_exp_narrowK (hC₀ : 4 ≤ C₀) (hσ : 1 ≤ σ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    σ / θ ≤ Real.exp ((narrowK C₀ σ θ : ℝ) / 4) := by
  have h1 := le_narrowK C₀ σ θ
  have h2 := Real.log_nonneg hσ
  have h3 := log_one_div_nonneg hθ hθ1
  have hσ0 : 0 < σ := lt_of_lt_of_le one_pos hσ
  have h4 : Real.log (σ / θ) = Real.log σ + Real.log (1 / θ) := by
    rw [Real.log_div hσ0.ne' hθ.ne', Real.log_div one_ne_zero hθ.ne', Real.log_one]
    ring
  have h5 : Real.log (σ / θ) ≤ (narrowK C₀ σ θ : ℝ) / 4 := by
    rw [h4]
    nlinarith
  calc σ / θ = Real.exp (Real.log (σ / θ)) := (Real.exp_log (div_pos hσ0 hθ)).symm
    _ ≤ _ := Real.exp_le_exp.2 h5

/-- The separation of the coarse pairs: `C₆(1 + log σ) ≤ θ 2^l` if `C₀ ≥ C₆/1024` and
`1024k/θ ≤ 2^l`. -/
theorem narrowK_sep {C₆ : ℝ} (hC₀ : 0 ≤ C₀) (hC₆ : C₆ / 1024 ≤ C₀) (hσ : 1 ≤ σ) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) {l : ℕ} (hl : 1024 * (narrowK C₀ σ θ : ℝ) / θ ≤ 2 ^ l) :
    C₆ * (1 + Real.log σ) ≤ θ * 2 ^ l := by
  have h1 := le_narrowK C₀ σ θ
  have h2 := Real.log_nonneg hσ
  have h3 := log_one_div_nonneg hθ hθ1
  have h4 : 1024 * (narrowK C₀ σ θ : ℝ) ≤ θ * 2 ^ l := by
    rw [div_le_iff₀ hθ] at hl
    linarith
  have h5 : C₀ * (1 + Real.log σ) ≤ C₀ * (1 + Real.log σ + Real.log (1 / θ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC₀
  have h6 : C₆ / 1024 * (1 + Real.log σ) ≤ C₀ * (1 + Real.log σ) :=
    mul_le_mul_of_nonneg_right hC₆ (by linarith)
  linarith

end

/-- Condition (10.4): `e^{-k} e^{2ϱ₀} σ² ≤ a/8` for `k ≥ 80`, `σ/θ ≤ e^{k/4}` and
`2^l ≤ 2048k/θ`. -/
theorem narrow_small {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) {k l : ℕ} (hk : (80 : ℝ) ≤ k)
    (hkσ : σ / θ ≤ Real.exp ((k : ℝ) / 4)) (hl : (2 : ℝ) ^ l ≤ 2048 * k / θ) :
    Real.exp (-(k : ℝ)) * (Real.exp (2 * rho0) * σ ^ 2) ≤ obsGain l σ / 8 := by
  have hk0 : (0 : ℝ) < k := by linarith
  have h1 : (2 : ℝ) ^ 40 ≤ Real.exp ((k : ℝ) / 2) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc (2 : ℝ) ^ 40 ≤ Real.exp 1 ^ 40 := pow_le_pow_left₀ (by norm_num) h2 40
      _ = Real.exp (40 : ℕ) := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ Real.exp ((k : ℝ) / 2) := Real.exp_le_exp.2 (by push_cast; linarith)
  have h2 : (k : ℝ) / 4 ≤ Real.exp ((k : ℝ) / 4) := by
    linarith [Real.add_one_le_exp ((k : ℝ) / 4)]
  have h4 : Real.exp (k : ℝ) =
      Real.exp ((k : ℝ) / 2) * Real.exp ((k : ℝ) / 4) * Real.exp ((k : ℝ) / 4) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h5 : 107374182400 * (k : ℝ) * (σ / θ) ≤ Real.exp (k : ℝ) := by
    rw [h4]
    calc 107374182400 * (k : ℝ) * (σ / θ) ≤ (2 : ℝ) ^ 40 * ((k : ℝ) / 4) * (σ / θ) := by
          have : 0 ≤ (k : ℝ) * (σ / θ) := by positivity
          nlinarith
      _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le) hkσ
          (by positivity) (by positivity)
  have hT : θ / (2048 * k) ≤ ((2 : ℝ) ^ l)⁻¹ := by
    rw [show θ / (2048 * (k : ℝ)) = (2048 * k / θ)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) hl
  have h6 : σ / 2048 ≤ (k : ℝ) * (σ / θ) * ((2 : ℝ) ^ l)⁻¹ := by
    calc σ / 2048 = (k : ℝ) * (σ / θ) * (θ / (2048 * k)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hT (by positivity)
  have h7 := exp_two_mul_rho0_le
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), obsGain, inv_pow]
  calc Real.exp (2 * rho0) * σ ^ 2 ≤ 64 * σ ^ 2 := by gcongr
    _ = 107374182400 * (σ / 2048) * (σ / 102400 / 8) := by ring
    _ ≤ 107374182400 * ((k : ℝ) * (σ / θ) * ((2 : ℝ) ^ l)⁻¹) * (σ / 102400 / 8) := by gcongr
    _ = 107374182400 * (k : ℝ) * (σ / θ) * (((2 : ℝ) ^ l)⁻¹ * σ / 102400 / 8) := by ring
    _ ≤ Real.exp (k : ℝ) * (((2 : ℝ) ^ l)⁻¹ * σ / 102400 / 8) := by gcongr

/-- The bound of Lemma 6.4 (II) in the proof of Lemma 10.2, in terms of `σ`, `k/θ` and
`E_p`. -/
theorem narrow_active_bound {σ θ p : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hp : 1 ≤ p)
    {k l : ℕ} (hk : 1 ≤ k) (hl : (2 : ℝ) ^ l ≤ 2048 * k / θ) {E : ℝ} (hE : 0 ≤ E) :
    chainConst⁻¹ * (2 * (1 + 12 * k / θ) *
        ((obsGain l σ / 4) ^ (1 - p) * E / (obsGain l σ / 8))) ≤
      52 * chainConst⁻¹ * (838860800 : ℝ) ^ p * σ ^ (-p) * ((k : ℝ) / θ) ^ (p + 1) * E := by
  have hc := chainConst_pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkθ : 1 ≤ (k : ℝ) / θ := (one_le_div hθ).2 (hθ1.trans hk1)
  have hkθ0 : 0 < (k : ℝ) / θ := lt_of_lt_of_le one_pos hkθ
  have hp0 : 0 ≤ p := by linarith
  set Y := obsGain l σ / 4 with hY
  have hY0 : 0 < Y := by
    have := obsGain_pos l hσ
    positivity
  have h1 : Y ^ (1 - p) * E / (obsGain l σ / 8) = 2 * Y⁻¹ ^ p * E := by
    have hY8 : obsGain l σ / 8 = Y / 2 := by rw [hY]; ring
    have hYp : 0 < Y ^ p := Real.rpow_pos_of_pos hY0 p
    rw [hY8, Real.rpow_sub hY0, Real.rpow_one, Real.inv_rpow hY0.le]
    field_simp
  have h2 : Y⁻¹ ≤ 838860800 * ((k : ℝ) / θ) * σ⁻¹ := by
    have hYeq : Y⁻¹ = 409600 * (2 : ℝ) ^ l * σ⁻¹ := by
      rw [hY, obsGain, inv_pow]
      field_simp
      norm_num
    rw [hYeq]
    have : 409600 * (2 : ℝ) ^ l ≤ 838860800 * ((k : ℝ) / θ) := by
      have : (2048 : ℝ) * k / θ = 2048 * (k / θ) := by ring
      linarith
    exact mul_le_mul_of_nonneg_right this (inv_pos.2 hσ).le
  have h3 : Y⁻¹ ^ p ≤ (838860800 : ℝ) ^ p * ((k : ℝ) / θ) ^ p * σ ^ (-p) := by
    calc Y⁻¹ ^ p ≤ (838860800 * ((k : ℝ) / θ) * σ⁻¹) ^ p :=
          Real.rpow_le_rpow (inv_pos.2 hY0).le h2 hp0
      _ = (838860800 : ℝ) ^ p * ((k : ℝ) / θ) ^ p * σ ^ (-p) := by
          rw [Real.mul_rpow (by positivity) (inv_pos.2 hσ).le,
            Real.mul_rpow (by norm_num) hkθ0.le, Real.inv_rpow hσ.le, Real.rpow_neg hσ.le]
  have h4 : 2 * (1 + 12 * (k : ℝ) / θ) ≤ 26 * ((k : ℝ) / θ) := by
    have : 12 * (k : ℝ) / θ = 12 * ((k : ℝ) / θ) := by ring
    linarith
  have h5 : ((k : ℝ) / θ) ^ (p + 1) = ((k : ℝ) / θ) ^ p * ((k : ℝ) / θ) :=
    Real.rpow_add_one hkθ0.ne' p
  have hσp : 0 < σ ^ (-p) := Real.rpow_pos_of_pos hσ _
  have hkp : 0 < ((k : ℝ) / θ) ^ p := Real.rpow_pos_of_pos hkθ0 _
  have hMp : 0 < (838860800 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) _
  rw [h1, h5]
  calc chainConst⁻¹ * (2 * (1 + 12 * (k : ℝ) / θ) * (2 * Y⁻¹ ^ p * E))
      ≤ chainConst⁻¹ * (26 * ((k : ℝ) / θ) *
          (2 * ((838860800 : ℝ) ^ p * ((k : ℝ) / θ) ^ p * σ ^ (-p)) * E)) := by
        gcongr
    _ = _ := by ring

end StrongCarleson
