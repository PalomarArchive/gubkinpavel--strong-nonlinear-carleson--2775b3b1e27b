module

public import StrongCarleson.StoppedDefs
public import StrongCarleson.HyperbolicRr

/-!
# Proposition 9.2: the parameters (9.4)

Elementary properties of the parameters `σ_ℓ`, `𝗺_ℓ`, `q_ℓ`, `Ξ_ℓ`, `k_ℓ`, `Θ_ℓ` of (9.4) used
in the proof of Proposition 9.2.

* `sigL_succ`: `σ_{ℓ+1} = σ_ℓ / 4`; `sqrt_sigL`: `√σ_ℓ · 2^{ℓ+1} = √σ`.
* `qL_le_eps`, `Psi_qL_le`: `q_ℓ ≤ ε₀ σ_ℓ` and `𝖬₀ (𝗺_ℓ + 1) Ψ(q_ℓ) ≤ Ψ(σ_ℓ)`.
* `four_le_kL`, `ThetaL_sub_two`: `k_ℓ ≥ 4` and `Θ_ℓ - 2 ≥ 12 · 2^{d_*} k_ℓ`.
* `four_exp_le_two_pow_waitL`: `4 e^{4B} ≤ 2^{𝗺_ℓ}`.
* `ThetaL_le`: `Θ_ℓ ≤ C_ϱ 𝗺_ℓ²`, a crude form of `Θ_ℓ ≲ 1 + ℓ + log 𝖬₀ + log(1 + B)`.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

variable {ϱ σ B : ℝ} {M0 ℓ : ℕ}

/-! ### The thresholds `σ_ℓ` -/

theorem sigL_pos (hσ : 0 < σ) (ℓ : ℕ) : 0 < sigL σ ℓ := by
  unfold sigL
  positivity

theorem sigL_succ (σ : ℝ) (ℓ : ℕ) : sigL σ (ℓ + 1) = sigL σ ℓ / 4 := by
  unfold sigL
  rw [pow_succ]
  ring

theorem sigL_le (hσ : 0 ≤ σ) (ℓ : ℕ) : sigL σ ℓ ≤ σ := by
  unfold sigL
  have h : (4 : ℝ)⁻¹ ^ (ℓ + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

/-- `√σ_ℓ · 2^{ℓ+1} = √σ`. -/
theorem sqrt_sigL (hσ : 0 ≤ σ) (ℓ : ℕ) : Real.sqrt (sigL σ ℓ) * 2 ^ (ℓ + 1) = Real.sqrt σ := by
  unfold sigL
  have h4 : ((4 : ℝ)⁻¹) ^ (ℓ + 1) = ((2 : ℝ)⁻¹ ^ (ℓ + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [Real.sqrt_mul hσ, h4, Real.sqrt_sq (by positivity), mul_assoc, ← mul_pow]
  norm_num

/-! ### The waiting time `𝗺_ℓ` -/

theorem waitL_cast (M0 : ℕ) (B : ℝ) (ℓ : ℕ) :
    (waitL M0 B ℓ : ℝ) = (M0 : ℝ) + (⌈20 * max 1 B⌉₊ : ℝ) + 2 * (ℓ : ℝ) := by
  unfold waitL
  push_cast
  ring

theorem waitL_ge (M0 : ℕ) (B : ℝ) (ℓ : ℕ) :
    (M0 : ℝ) + 20 * max 1 B + 2 * (ℓ : ℝ) ≤ (waitL M0 B ℓ : ℝ) := by
  rw [waitL_cast]
  linarith [Nat.le_ceil (20 * max 1 B)]

theorem waitL_succ (M0 : ℕ) (B : ℝ) (ℓ : ℕ) : waitL M0 B (ℓ + 1) = waitL M0 B ℓ + 2 := by
  unfold waitL
  ring

/-- `e^{2n/3} ≤ 2^n`. -/
theorem exp_two_thirds_mul_le_two_pow (n : ℕ) : Real.exp (2 / 3 * n) ≤ (2 : ℝ) ^ n := by
  have h : Real.exp (2 / 3) ≤ 2 := by
    have h1 : Real.exp (2 / 3) ≤ Real.exp (Real.log 2) :=
      Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])
    rwa [Real.exp_log (by norm_num)] at h1
  rw [mul_comm, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h n

/-- Requirement (v): `2^{2 - 𝗺_ℓ} ≤ e^{-4B}`, in the form `4 e^{4B} ≤ 2^{𝗺_ℓ}`. -/
theorem four_exp_le_two_pow_waitL (M0 : ℕ) (B : ℝ) (ℓ : ℕ) :
    4 * Real.exp (4 * B) ≤ (2 : ℝ) ^ waitL M0 B ℓ := by
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hw := waitL_ge M0 B ℓ
  have h1 : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  have h2 : B ≤ max 1 B := le_max_right _ _
  have hM : (0 : ℝ) ≤ M0 := Nat.cast_nonneg _
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  calc 4 * Real.exp (4 * B) ≤ Real.exp 2 * Real.exp (4 * B) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = Real.exp (2 + 4 * B) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 / 3 * (waitL M0 B ℓ : ℝ)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 2 ^ waitL M0 B ℓ := exp_two_thirds_mul_le_two_pow _

/-! ### The test cost `q_ℓ` -/

theorem qL_eq_div_sq (M0 : ℕ) (σ B : ℝ) (ℓ : ℕ) :
    qL M0 σ B ℓ = sigL σ ℓ / ((M0 : ℝ) * ((waitL M0 B ℓ : ℝ) + 1)) ^ 2 := by
  unfold qL
  rw [mul_pow]

theorem one_le_mul_waitL (hM : 1 ≤ M0) (B : ℝ) (ℓ : ℕ) :
    (1 : ℝ) ≤ (M0 : ℝ) * ((waitL M0 B ℓ : ℝ) + 1) := by
  have h1 : (1 : ℝ) ≤ M0 := by exact_mod_cast hM
  have h2 : (0 : ℝ) ≤ (waitL M0 B ℓ : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem qL_pos_of_one_le (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) : 0 < qL M0 σ B ℓ := by
  rw [qL_eq_div_sq]
  have := one_le_mul_waitL hM B ℓ
  have := sigL_pos hσ ℓ
  positivity

theorem qL_le_sigL (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) : qL M0 σ B ℓ ≤ sigL σ ℓ := by
  rw [qL_eq_div_sq]
  have h := one_le_mul_waitL hM B ℓ
  exact div_le_self (sigL_pos hσ ℓ).le (by nlinarith)

/-- `q_ℓ ≤ ε₀ σ_ℓ` if `𝖬₀^{-2} ≤ ε₀`. -/
theorem qL_le_eps {ε₀ : ℝ} (hM : 1 ≤ M0) (hε : 1 ≤ ε₀ * (M0 : ℝ) ^ 2) (hσ : 0 < σ) (B : ℝ)
    (ℓ : ℕ) : qL M0 σ B ℓ ≤ ε₀ * sigL σ ℓ := by
  unfold qL
  have h1 : (1 : ℝ) ≤ M0 := by exact_mod_cast hM
  have h2 : (0 : ℝ) ≤ (waitL M0 B ℓ : ℝ) := Nat.cast_nonneg _
  have hς := sigL_pos hσ ℓ
  have hε0 : 0 ≤ ε₀ := by
    by_contra h
    nlinarith [sq_nonneg (M0 : ℝ)]
  have hD : 0 < (M0 : ℝ) ^ 2 * ((waitL M0 B ℓ : ℝ) + 1) ^ 2 := by positivity
  rw [div_le_iff₀ hD]
  have h3 : (1 : ℝ) ≤ ((waitL M0 B ℓ : ℝ) + 1) ^ 2 := by nlinarith
  have h4 : 1 ≤ ε₀ * (M0 : ℝ) ^ 2 * ((waitL M0 B ℓ : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith

/-- `𝖬₀ (𝗺_ℓ + 1) Ψ(q_ℓ) ≤ Ψ(σ_ℓ)`. -/
theorem Psi_qL_le (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) :
    (M0 : ℝ) * ((waitL M0 B ℓ : ℝ) + 1) * Psi (qL M0 σ B ℓ) ≤ Psi (sigL σ ℓ) := by
  have hD := one_le_mul_waitL hM B ℓ
  have hς := sigL_pos hσ ℓ
  set D : ℝ := (M0 : ℝ) * ((waitL M0 B ℓ : ℝ) + 1) with hDdef
  have hD0 : 0 < D := by linarith
  rw [qL_eq_div_sq, ← hDdef]
  unfold Psi
  rw [Real.sqrt_div hς.le, Real.sqrt_sq hD0.le, mul_add, mul_div_cancel₀ _ hD0.ne']
  have h1 : D * (sigL σ ℓ / D ^ 2) = sigL σ ℓ / D := by
    field_simp
  rw [h1]
  have h2 : sigL σ ℓ / D ≤ sigL σ ℓ := div_le_self hς.le hD
  linarith

/-! ### `Ξ_ℓ`, `k_ℓ`, `Θ_ℓ` -/

theorem one_le_div_qL (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) : 1 ≤ σ / qL M0 σ B ℓ := by
  rw [one_le_div (qL_pos_of_one_le hM hσ B ℓ)]
  exact (qL_le_sigL hM hσ B ℓ).trans (sigL_le hσ.le ℓ)

theorem one_le_XiL (hϱ : 0 ≤ ϱ) (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) :
    1 ≤ XiL ϱ M0 σ B ℓ := by
  unfold XiL Xi
  have h1 : (1 : ℝ) ≤ Real.exp (4 * (ϱ + 2)) := Real.one_le_exp (by positivity)
  have h2 : (1 : ℝ) ≤ (σ / qL M0 σ B ℓ) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow (one_le_div_qL hM hσ B ℓ) (by norm_num)
  nlinarith

/-- `k_ℓ ≥ 4`. -/
theorem four_le_kL (hϱ : 0 ≤ ϱ) (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) :
    (4 : ℝ) ≤ kL ϱ M0 σ B ℓ := by
  have h := Nat.le_ceil (4 * (1 + Real.log (XiL ϱ M0 σ B ℓ)))
  have hlog := Real.log_nonneg (one_le_XiL hϱ hM hσ B ℓ)
  unfold kL
  linarith

/-- The hypothesis of Lemma 6.6 on `k_ℓ`. -/
theorem le_kL (ϱ : ℝ) (M0 : ℕ) (σ B : ℝ) (ℓ : ℕ) :
    4 * (1 + Real.log (Xi ϱ (qL M0 σ B ℓ) σ)) ≤ kL ϱ M0 σ B ℓ :=
  Nat.le_ceil _

/-- Requirement (vi): `Θ_ℓ - 2 ≥ 12 · 2^{d_*} k_ℓ`. -/
theorem ThetaL_sub_two (hϱ : 0 ≤ ϱ) (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) :
    12 * 2 ^ dRho ϱ * (kL ϱ M0 σ B ℓ : ℝ) ≤ ThetaL ϱ M0 σ B ℓ - 2 := by
  have hk := four_le_kL hϱ hM hσ B ℓ
  have h2 : (1 : ℝ) ≤ 2 ^ dRho ϱ := one_le_pow₀ (by norm_num)
  unfold ThetaL
  nlinarith

theorem two_le_ThetaL (hϱ : 0 ≤ ϱ) (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) :
    2 ≤ ThetaL ϱ M0 σ B ℓ := by
  have h := ThetaL_sub_two hϱ hM hσ B ℓ
  have : (0 : ℝ) ≤ 12 * 2 ^ dRho ϱ * (kL ϱ M0 σ B ℓ : ℝ) := by positivity
  linarith

/-- The constant in the bound `Θ_ℓ ≤ C_ϱ 𝗺_ℓ²`. -/
def thetaConst (ϱ : ℝ) : ℝ := 100 * 2 ^ dRho ϱ * (16 * ϱ + 333)

theorem thetaConst_pos (hϱ : 0 ≤ ϱ) : 0 < thetaConst ϱ := by
  unfold thetaConst
  positivity

/-- `σ / q_ℓ = 4^{ℓ+1} (𝖬₀ (𝗺_ℓ + 1))²`. -/
theorem div_qL_eq (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) :
    σ / qL M0 σ B ℓ = 4 ^ (ℓ + 1) * ((M0 : ℝ) * ((waitL M0 B ℓ : ℝ) + 1)) ^ 2 := by
  have hD := one_le_mul_waitL hM B ℓ
  rw [qL_eq_div_sq]
  unfold sigL
  rw [inv_pow]
  field_simp

/-- `log (σ / q_ℓ) ≤ 7 𝗺_ℓ²`. -/
theorem log_div_qL_le (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) :
    Real.log (σ / qL M0 σ B ℓ) ≤ 7 * (waitL M0 B ℓ : ℝ) ^ 2 := by
  have hD := one_le_mul_waitL hM B ℓ
  have hw := waitL_ge M0 B ℓ
  have h1 : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  have hM' : (1 : ℝ) ≤ M0 := by exact_mod_cast hM
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  set u : ℝ := (waitL M0 B ℓ : ℝ) with hu
  rw [div_qL_eq hM hσ, ← hu, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow]
  have h4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hlogD : Real.log ((M0 : ℝ) * (u + 1)) ≤ (M0 : ℝ) * (u + 1) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (M0 : ℝ) * (u + 1))
    linarith
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  push_cast
  have e1 : ((ℓ : ℝ) + 1) * Real.log 4 ≤ u * 3 :=
    mul_le_mul (by linarith) h4 hlog4 (by linarith)
  have e2 : (M0 : ℝ) * (u + 1) ≤ u * (2 * u) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

/-- `Θ_ℓ ≤ C_ϱ 𝗺_ℓ²`, a crude form of `Θ_ℓ ≲ 1 + ℓ + log 𝖬₀ + log(1 + B)`. -/
theorem ThetaL_le (hϱ : 0 ≤ ϱ) (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) :
    ThetaL ϱ M0 σ B ℓ ≤ thetaConst ϱ * (waitL M0 B ℓ : ℝ) ^ 2 := by
  have hw := waitL_ge M0 B ℓ
  have h1 : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  have hM' : (1 : ℝ) ≤ M0 := by exact_mod_cast hM
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hX := one_le_div_qL hM hσ B ℓ
  have hlogX := log_div_qL_le hM hσ B ℓ
  have hΞ := one_le_XiL hϱ hM hσ B ℓ
  set u : ℝ := (waitL M0 B ℓ : ℝ) with hu
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have hlogΞ : Real.log (XiL ϱ M0 σ B ℓ) =
      Real.log 64 + 4 * (ϱ + 2) + 3 / 2 * Real.log (σ / qL M0 σ B ℓ) := by
    unfold XiL Xi
    have hpos : 0 < σ / qL M0 σ B ℓ := by linarith
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp, Real.log_rpow hpos]
  have h64 : Real.log 64 ≤ 63 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 64)
    linarith
  have hk : (kL ϱ M0 σ B ℓ : ℝ) ≤ (16 * ϱ + 333) * u ^ 2 := by
    have hc := Nat.ceil_lt_add_one (R := ℝ)
      (a := 4 * (1 + Real.log (XiL ϱ M0 σ B ℓ))) (by
        have := Real.log_nonneg hΞ
        positivity)
    unfold kL
    nlinarith
  unfold ThetaL thetaConst
  have h2 : (0 : ℝ) < 100 * 2 ^ dRho ϱ := by positivity
  calc 100 * 2 ^ dRho ϱ * (kL ϱ M0 σ B ℓ : ℝ)
      ≤ 100 * 2 ^ dRho ϱ * ((16 * ϱ + 333) * u ^ 2) := mul_le_mul_of_nonneg_left hk h2.le
    _ = 100 * 2 ^ dRho ϱ * (16 * ϱ + 333) * u ^ 2 := by ring

end StrongCarleson
