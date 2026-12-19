module

public import StrongCarleson.RecursionParams
public import StrongCarleson.HarnackBall

/-!
# Proposition 9.2: the choice of `𝖬₀`

The requirements on the integer `𝖬₀` in the proof of Proposition 9.2 are collected in the
structure `LargeM0`; `exists_largeM0` shows that they hold for all sufficiently large `𝖬₀`.
The only nontrivial one is (9.11),
`Θ_{ℓ+1} 2^{-𝗺_ℓ} √B e^{4B} ≤ 𝖬₀^{-1} √σ_ℓ` uniformly in `σ` and `ℓ` (`theta_wait_le`):
with `u = 𝗺_ℓ` we have `Θ_{ℓ+1} ≤ 4 C_ϱ u²`, `√B ≤ u √σ`, `𝖬₀ ≤ u` and
`e^{4B} 2^{ℓ+1} ≤ 2^u e^{-u/4}`, so that it suffices to have `4 C_ϱ u⁴ e^{-u/4} ≤ 1`.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

/-- The requirements on `𝖬₀` in the proof of Proposition 9.2: (i) `C'_ϱ / 𝖬₀ ≤ c/4`,
(ii) `(4√2(1+π) + 4)/𝖬₀ ≤ c_*`, (iii) `𝖬₀^{-2} ≤ ε₀`, (iv) inequality (9.11). -/
structure LargeM0 (ϱ ε₀ : ℝ) (M0 : ℕ) : Prop where
  one_le : 1 ≤ M0
  harnack : 2 * harnackConst ϱ ≤ 3 / 64 * (M0 : ℝ)
  transfer : 4 * Real.sqrt 2 * (1 + Real.pi) + 4 ≤ 3 / 64 * (M0 : ℝ)
  eps : 1 ≤ ε₀ * (M0 : ℝ) ^ 2
  wait : ∀ σ : ℝ, 0 < σ → ∀ ℓ : ℕ,
    ThetaL ϱ M0 σ (max σ (σ ^ 2)) (ℓ + 1) *
        (Real.sqrt (max σ (σ ^ 2)) * Real.exp (4 * max σ (σ ^ 2))) * M0 ≤
      Real.sqrt (sigL σ ℓ) * 2 ^ waitL M0 (max σ (σ ^ 2)) ℓ

/-- `2^n ≤ e^{7n/10}`. -/
theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (7 / 10 * n) := by
  have h : (2 : ℝ) ≤ Real.exp (7 / 10) := by
    have h1 : Real.exp (Real.log 2) ≤ Real.exp (7 / 10) :=
      Real.exp_le_exp.2 (by linarith [Real.log_two_lt_d9])
    rwa [Real.exp_log (by norm_num)] at h1
  rw [mul_comm, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num) h n

/-- `√B ≤ (1 + B) √σ` for `B = max(σ, σ²)`. -/
theorem sqrt_max_le {σ : ℝ} (hσ : 0 < σ) :
    Real.sqrt (max σ (σ ^ 2)) ≤ (1 + max σ (σ ^ 2)) * Real.sqrt σ := by
  have hB : σ ≤ max σ (σ ^ 2) := le_max_left _ _
  have h : max σ (σ ^ 2) ≤ (1 + max σ (σ ^ 2)) ^ 2 * σ := by
    have h1 : 1 ≤ (1 + max σ (σ ^ 2)) ^ 2 := by nlinarith
    have h2 : σ ≤ (1 + max σ (σ ^ 2)) ^ 2 := by nlinarith
    refine max_le ?_ ?_
    · calc σ = 1 * σ := (one_mul σ).symm
        _ ≤ (1 + max σ (σ ^ 2)) ^ 2 * σ := mul_le_mul_of_nonneg_right h1 hσ.le
    · calc σ ^ 2 = σ * σ := sq σ
        _ ≤ (1 + max σ (σ ^ 2)) ^ 2 * σ := mul_le_mul_of_nonneg_right h2 hσ.le
  calc Real.sqrt (max σ (σ ^ 2)) ≤ Real.sqrt ((1 + max σ (σ ^ 2)) ^ 2 * σ) :=
        Real.sqrt_le_sqrt h
    _ = (1 + max σ (σ ^ 2)) * Real.sqrt σ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]

/-- `e^{4B} 2^{ℓ+1} e^{𝗺_ℓ/4} ≤ 2^{𝗺_ℓ}`. -/
theorem exp_mul_two_pow_le (M0 : ℕ) (B : ℝ) (ℓ : ℕ) :
    Real.exp (4 * B) * 2 ^ (ℓ + 1) * Real.exp ((waitL M0 B ℓ : ℝ) / 4) ≤
      (2 : ℝ) ^ waitL M0 B ℓ := by
  have hw := waitL_ge M0 B ℓ
  have h1 : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  have h2 : B ≤ max 1 B := le_max_right _ _
  have hM : (0 : ℝ) ≤ M0 := Nat.cast_nonneg _
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hp := two_pow_le_exp (ℓ + 1)
  calc Real.exp (4 * B) * 2 ^ (ℓ + 1) * Real.exp ((waitL M0 B ℓ : ℝ) / 4)
      ≤ Real.exp (4 * B) * Real.exp (7 / 10 * ((ℓ + 1 : ℕ) : ℝ)) *
          Real.exp ((waitL M0 B ℓ : ℝ) / 4) := by
        gcongr
    _ = Real.exp (4 * B + 7 / 10 * ((ℓ + 1 : ℕ) : ℝ) + (waitL M0 B ℓ : ℝ) / 4) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (2 / 3 * (waitL M0 B ℓ : ℝ)) := by
        refine Real.exp_le_exp.2 ?_
        push_cast
        linarith
    _ ≤ 2 ^ waitL M0 B ℓ := exp_two_thirds_mul_le_two_pow _

/-- Inequality (9.11), reduced to the smallness of `4 C_ϱ u⁴ e^{-u/4}` at `u = 𝗺_ℓ`. -/
theorem theta_wait_le {ϱ σ : ℝ} {M0 : ℕ} (hϱ : 0 ≤ ϱ) (hM : 1 ≤ M0) (hσ : 0 < σ) (ℓ : ℕ)
    (hsmall : 4 * thetaConst ϱ * (waitL M0 (max σ (σ ^ 2)) ℓ : ℝ) ^ 4 *
      Real.exp (-((waitL M0 (max σ (σ ^ 2)) ℓ : ℝ) / 4)) ≤ 1) :
    ThetaL ϱ M0 σ (max σ (σ ^ 2)) (ℓ + 1) *
        (Real.sqrt (max σ (σ ^ 2)) * Real.exp (4 * max σ (σ ^ 2))) * M0 ≤
      Real.sqrt (sigL σ ℓ) * 2 ^ waitL M0 (max σ (σ ^ 2)) ℓ := by
  set B : ℝ := max σ (σ ^ 2) with hBdef
  have hB : 0 < B := hσ.trans_le (le_max_left _ _)
  have hw := waitL_ge M0 B ℓ
  have h1 : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  have h2 : B ≤ max 1 B := le_max_right _ _
  have hM' : (1 : ℝ) ≤ M0 := by exact_mod_cast hM
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hθ := ThetaL_le hϱ hM hσ B (ℓ + 1)
  rw [waitL_succ] at hθ
  push_cast at hθ
  have hC := thetaConst_pos hϱ
  have hexp := exp_mul_two_pow_le M0 B ℓ
  have hsq := sqrt_sigL hσ.le ℓ
  have hsqB := sqrt_max_le hσ
  rw [← hBdef] at hsqB
  set u : ℝ := (waitL M0 B ℓ : ℝ) with hu
  set s : ℝ := Real.sqrt (sigL σ ℓ) with hs
  set E : ℝ := Real.exp (4 * B) with hE
  set W : ℝ := (2 : ℝ) ^ waitL M0 B ℓ with hW
  set X : ℝ := Real.exp (-(u / 4)) with hX
  have hXY : Real.exp (u / 4) * X = 1 := by rw [hX, ← Real.exp_add]; simp
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hE0 : 0 < E := Real.exp_pos _
  have hX0 : 0 < X := Real.exp_pos _
  have hW0 : 0 < W := by positivity
  have hP0 : (0 : ℝ) < 2 ^ (ℓ + 1) := by positivity
  have hu20 : (20 : ℝ) ≤ u := by linarith
  -- `Θ_{ℓ+1} ≤ 4 C u²`, `√B ≤ u s 2^{ℓ+1}`, `𝖬₀ ≤ u`
  have a1 : ThetaL ϱ M0 σ B (ℓ + 1) ≤ 4 * thetaConst ϱ * u ^ 2 := by
    have h4 : (u + 2) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
    calc ThetaL ϱ M0 σ B (ℓ + 1) ≤ thetaConst ϱ * (u + 2) ^ 2 := hθ
      _ ≤ thetaConst ϱ * (4 * u ^ 2) := mul_le_mul_of_nonneg_left h4 hC.le
      _ = 4 * thetaConst ϱ * u ^ 2 := by ring
  have a2 : Real.sqrt B ≤ u * (s * 2 ^ (ℓ + 1)) := by
    rw [hsq]
    exact hsqB.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have a3 : (M0 : ℝ) ≤ u := by linarith
  -- `2^{ℓ+1} E ≤ W X`
  have a4 : 2 ^ (ℓ + 1) * E ≤ W * X := by
    have := mul_le_mul_of_nonneg_right hexp hX0.le
    rw [mul_assoc, hXY, mul_one] at this
    linarith
  have hθ0 : 0 ≤ ThetaL ϱ M0 σ B (ℓ + 1) := by unfold ThetaL; positivity
  calc ThetaL ϱ M0 σ B (ℓ + 1) * (Real.sqrt B * E) * M0
      ≤ 4 * thetaConst ϱ * u ^ 2 * (u * (s * 2 ^ (ℓ + 1)) * E) * u := by
        gcongr
    _ = 4 * thetaConst ϱ * u ^ 4 * s * (2 ^ (ℓ + 1) * E) := by ring
    _ ≤ 4 * thetaConst ϱ * u ^ 4 * s * (W * X) := by gcongr
    _ = s * W * (4 * thetaConst ϱ * u ^ 4 * X) := by ring
    _ ≤ s * W * 1 := by gcongr
    _ = s * W := mul_one _

/-- `C u⁴ e^{-u/4} ≤ 1` for all large `u`. -/
theorem exists_pow_four_exp_small {C : ℝ} (hC : 0 < C) :
    ∃ M₁ : ℕ, ∀ u : ℝ, (M₁ : ℝ) ≤ u → C * u ^ 4 * Real.exp (-(u / 4)) ≤ 1 := by
  have hev := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (256 * C) by positivity))
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨⌈4 * x₀⌉₊, fun u hu => ?_⟩
  have h1 : x₀ ≤ u / 4 := by linarith [Nat.le_ceil (4 * x₀)]
  have h2 := hx₀ (u / 4) h1
  rw [lt_div_iff₀ (by positivity)] at h2
  have h3 : C * u ^ 4 * Real.exp (-(u / 4)) =
      (u / 4) ^ 4 * Real.exp (-(u / 4)) * (256 * C) := by ring
  rw [h3]
  exact h2.le

/-- All requirements on `𝖬₀` hold for sufficiently large `𝖬₀`. -/
theorem exists_largeM0 {ϱ ε₀ : ℝ} (hϱ : 0 ≤ ϱ) (hε : 0 < ε₀) :
    ∃ M₁ : ℕ, ∀ M0 : ℕ, M₁ ≤ M0 → LargeM0 ϱ ε₀ M0 := by
  obtain ⟨Ma, hMa⟩ := exists_pow_four_exp_small
    (show 0 < 4 * thetaConst ϱ by have := thetaConst_pos hϱ; positivity)
  refine ⟨Ma + ⌈64 / 3 * (2 * harnackConst ϱ)⌉₊ +
    ⌈64 / 3 * (4 * Real.sqrt 2 * (1 + Real.pi) + 4)⌉₊ + ⌈1 / ε₀⌉₊ + 1, fun M0 hM0 => ?_⟩
  have hcast : (Ma : ℝ) + (⌈64 / 3 * (2 * harnackConst ϱ)⌉₊ : ℝ) +
      (⌈64 / 3 * (4 * Real.sqrt 2 * (1 + Real.pi) + 4)⌉₊ : ℝ) + (⌈1 / ε₀⌉₊ : ℝ) + 1 ≤ M0 := by
    exact_mod_cast hM0
  have ha : (0 : ℝ) ≤ Ma := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ (⌈64 / 3 * (2 * harnackConst ϱ)⌉₊ : ℝ) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ (⌈64 / 3 * (4 * Real.sqrt 2 * (1 + Real.pi) + 4)⌉₊ : ℝ) :=
    Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ (⌈1 / ε₀⌉₊ : ℝ) := Nat.cast_nonneg _
  have hb := Nat.le_ceil (64 / 3 * (2 * harnackConst ϱ))
  have hc := Nat.le_ceil (64 / 3 * (4 * Real.sqrt 2 * (1 + Real.pi) + 4))
  have hd := Nat.le_ceil (1 / ε₀)
  have hM1 : 1 ≤ M0 := by omega
  have hM1' : (1 : ℝ) ≤ M0 := by exact_mod_cast hM1
  refine ⟨hM1, by linarith, by linarith, ?_, fun σ hσ ℓ => theta_wait_le hϱ hM1 hσ ℓ ?_⟩
  · have h1 : 1 / ε₀ ≤ (M0 : ℝ) := by linarith
    rw [div_le_iff₀ hε] at h1
    nlinarith
  · refine hMa _ ?_
    have := waitL_ge M0 (max σ (σ ^ 2)) ℓ
    have h1 : (1 : ℝ) ≤ max 1 (max σ (σ ^ 2)) := le_max_left _ _
    have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    linarith

end StrongCarleson
