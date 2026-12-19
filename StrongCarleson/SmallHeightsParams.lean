module

public import StrongCarleson.StoppedDefs

/-!
# The parameters (9.4): the ratio `σ/q_ℓ` and its growth

Elementary estimates for the parameters (9.4) of the manuscript used in the paragraph
"Iteration" of the proof of Proposition 9.2:

* `AL M0 B ℓ = 4^{ℓ+1} 𝖬₀² (𝗺_ℓ+1)²` is the ratio `σ/q_ℓ` (`div_qL`); it does not depend on `σ`,
  and for `B ≤ 1` it does not depend on `B` (`AL_of_le_one`);
* `AL_le`: `σ/q_ℓ ≤ 4𝖬₀²(𝖬₀+22)² · 4^ℓ (1+B)² (1+ℓ)²`;
* `pstar_pow_mul_AL_rpow_le`: the general term of the series in (9.12) is dominated by
  `(1/2)^ℓ (1+ℓ)^{2p+3}` when `p_* 4^{p+3/2} ≤ 1/2`;
* `summable_geomWeight`: the series `∑ (1/2)^ℓ (1+ℓ)^s` converges;
* `ThetaL_zero_le`: the second bound in (9.7), `Θ₀ ≲ 1 + log(1+B)`.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

variable {M0 : ℕ} {σ B ϱ p pstar : ℝ} {ℓ : ℕ}

/-- The ratio `A_ℓ = σ/q_ℓ = 4^{ℓ+1} 𝖬₀² (𝗺_ℓ+1)²` of (9.4). -/
def AL (M0 : ℕ) (B : ℝ) (ℓ : ℕ) : ℝ :=
  4 ^ (ℓ + 1) * ((M0 : ℝ) ^ 2 * ((waitL M0 B ℓ : ℝ) + 1) ^ 2)

/-- The constant `4𝖬₀²(𝖬₀+22)²` in the bound for `σ/q_ℓ`. -/
def aConst (M0 : ℕ) : ℝ := 4 * (M0 : ℝ) ^ 2 * ((M0 : ℝ) + 22) ^ 2

theorem one_le_aConst (hM0 : 1 ≤ M0) : 1 ≤ aConst M0 := by
  have h : (1 : ℝ) ≤ M0 := by exact_mod_cast hM0
  unfold aConst
  nlinarith [mul_pos (show (0 : ℝ) < M0 by linarith) (show (0 : ℝ) < M0 by linarith),
    sq_nonneg ((M0 : ℝ) + 22), sq_nonneg ((M0 : ℝ) - 1)]

theorem one_le_AL (hM0 : 1 ≤ M0) : 1 ≤ AL M0 B ℓ := by
  have h : (1 : ℝ) ≤ M0 := by exact_mod_cast hM0
  have h1 : (1 : ℝ) ≤ 4 ^ (ℓ + 1) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (M0 : ℝ) ^ 2 := one_le_pow₀ h
  have h3 : (1 : ℝ) ≤ ((waitL M0 B ℓ : ℝ) + 1) ^ 2 :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg (waitL M0 B ℓ) : (0 : ℝ) ≤ _)])
  unfold AL
  calc (1 : ℝ) = 1 * (1 * 1) := by norm_num
    _ ≤ _ := mul_le_mul h1 (mul_le_mul h2 h3 zero_le_one (by linarith)) (by norm_num)
        (by linarith)

theorem AL_pos (hM0 : 1 ≤ M0) : 0 < AL M0 B ℓ := lt_of_lt_of_le one_pos (one_le_AL hM0)

/-- `q_ℓ = σ/A_ℓ`. -/
theorem qL_eq (M0 : ℕ) (σ B : ℝ) (ℓ : ℕ) : qL M0 σ B ℓ = σ / AL M0 B ℓ := by
  unfold qL sigL AL
  rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  simp only [mul_inv]

theorem qL_pos (hM0 : 1 ≤ M0) (hσ : 0 < σ) : 0 < qL M0 σ B ℓ := by
  rw [qL_eq]
  exact div_pos hσ (AL_pos hM0)

/-- `σ/q_ℓ = A_ℓ`. -/
theorem div_qL (hσ : 0 < σ) : σ / qL M0 σ B ℓ = AL M0 B ℓ := by
  rw [qL_eq, div_div_cancel₀ hσ.ne']

/-- `Ξ_ℓ = 64 e^{4(ϱ+2)} A_ℓ^{3/2}`. -/
theorem XiL_eq (hσ : 0 < σ) :
    XiL ϱ M0 σ B ℓ = 64 * Real.exp (4 * (ϱ + 2)) * AL M0 B ℓ ^ (3 / 2 : ℝ) := by
  rw [XiL, Xi, div_qL hσ]

/-- For `B ≤ 1` the waiting time does not depend on `B`. -/
theorem waitL_of_le_one (hB : B ≤ 1) : waitL M0 B ℓ = waitL M0 1 ℓ := by
  unfold waitL
  rw [max_eq_left hB, max_self]

/-- For `B ≤ 1` the ratio `σ/q_ℓ` does not depend on `B`. -/
theorem AL_of_le_one (hB : B ≤ 1) : AL M0 B ℓ = AL M0 1 ℓ := by
  unfold AL
  rw [waitL_of_le_one hB]

/-- `𝗺_ℓ + 1 ≤ (𝖬₀ + 22)(1 + B)(1 + ℓ)`. -/
theorem waitL_add_one_le (hB : 0 ≤ B) :
    (waitL M0 B ℓ : ℝ) + 1 ≤ ((M0 : ℝ) + 22) * ((1 + B) * (1 + ℓ)) := by
  have hc : (⌈20 * max 1 B⌉₊ : ℝ) < 20 * max 1 B + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hm : max 1 B ≤ 1 + B := max_le (by linarith) (by linarith)
  have hM : (0 : ℝ) ≤ M0 := Nat.cast_nonneg _
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have huv : 0 ≤ B * (ℓ : ℝ) := mul_nonneg hB hl
  unfold waitL
  push_cast
  nlinarith [mul_nonneg hM hB, mul_nonneg hM hl, mul_nonneg hM huv]

/-- `σ/q_ℓ ≤ 4𝖬₀²(𝖬₀+22)² · 4^ℓ (1+B)² (1+ℓ)²`. -/
theorem AL_le (hB : 0 ≤ B) :
    AL M0 B ℓ ≤ aConst M0 * (4 ^ ℓ * ((1 + B) ^ 2 * (1 + (ℓ : ℝ)) ^ 2)) := by
  have h1 := waitL_add_one_le (M0 := M0) (ℓ := ℓ) hB
  have h0 : (0 : ℝ) ≤ (waitL M0 B ℓ : ℝ) + 1 := by positivity
  have h2 : ((waitL M0 B ℓ : ℝ) + 1) ^ 2 ≤ (((M0 : ℝ) + 22) * ((1 + B) * (1 + ℓ))) ^ 2 :=
    pow_le_pow_left₀ h0 h1 2
  unfold AL aConst
  calc (4 : ℝ) ^ (ℓ + 1) * ((M0 : ℝ) ^ 2 * ((waitL M0 B ℓ : ℝ) + 1) ^ 2)
      ≤ 4 ^ (ℓ + 1) * ((M0 : ℝ) ^ 2 * (((M0 : ℝ) + 22) * ((1 + B) * (1 + ℓ))) ^ 2) := by
        gcongr
    _ = _ := by ring

/-- The general term of the series in (9.12): if `p_* 4^{p+3/2} ≤ 1/2`, then
`p_*^ℓ (σ/q_ℓ)^{p+3/2} ≤ a^{p+3/2} (1+B)^{2p+3} (1/2)^ℓ (1+ℓ)^{2p+3}`. -/
theorem pstar_pow_mul_AL_rpow_le (hp : 1 ≤ p) (hps0 : 0 ≤ pstar)
    (hps : pstar * 4 ^ (p + 3 / 2 : ℝ) ≤ 1 / 2) (hM0 : 1 ≤ M0) (hB : 0 ≤ B) :
    pstar ^ ℓ * AL M0 B ℓ ^ (p + 3 / 2 : ℝ) ≤
      aConst M0 ^ (p + 3 / 2 : ℝ) * (1 + B) ^ (2 * p + 3) *
        ((1 / 2 : ℝ) ^ ℓ * (1 + (ℓ : ℝ)) ^ (2 * p + 3)) := by
  have hs : (0 : ℝ) ≤ p + 3 / 2 := by linarith
  have ha : 0 ≤ aConst M0 := by linarith [one_le_aConst hM0]
  have hu : (0 : ℝ) ≤ 1 + B := by linarith
  have hv : (0 : ℝ) ≤ 1 + (ℓ : ℝ) := by positivity
  have h4 : (0 : ℝ) ≤ 4 ^ ℓ := by positivity
  have hsq : ∀ t : ℝ, 0 ≤ t → (t ^ 2) ^ (p + 3 / 2 : ℝ) = t ^ (2 * p + 3) := fun t ht => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
    congr 1
    push_cast
    ring
  have h1 : AL M0 B ℓ ^ (p + 3 / 2 : ℝ) ≤
      aConst M0 ^ (p + 3 / 2 : ℝ) * ((4 ^ (p + 3 / 2 : ℝ)) ^ ℓ *
        ((1 + B) ^ (2 * p + 3) * (1 + (ℓ : ℝ)) ^ (2 * p + 3))) := by
    refine (Real.rpow_le_rpow (AL_pos hM0).le (AL_le hB) hs).trans (le_of_eq ?_)
    rw [Real.mul_rpow ha (by positivity), Real.mul_rpow h4 (by positivity),
      Real.mul_rpow (by positivity) (by positivity), hsq _ hu, hsq _ hv,
      ← Real.rpow_natCast (4 : ℝ) ℓ, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (4 ^ (p + 3 / 2 : ℝ)) ℓ, ← Real.rpow_mul (by norm_num), mul_comm (ℓ : ℝ)]
  have h2 : (pstar * 4 ^ (p + 3 / 2 : ℝ)) ^ ℓ ≤ (1 / 2 : ℝ) ^ ℓ :=
    pow_le_pow_left₀ (by positivity) hps ℓ
  have h3 : 0 ≤ aConst M0 ^ (p + 3 / 2 : ℝ) * (1 + B) ^ (2 * p + 3) *
      (1 + (ℓ : ℝ)) ^ (2 * p + 3) := by positivity
  calc pstar ^ ℓ * AL M0 B ℓ ^ (p + 3 / 2 : ℝ)
      ≤ pstar ^ ℓ * (aConst M0 ^ (p + 3 / 2 : ℝ) * ((4 ^ (p + 3 / 2 : ℝ)) ^ ℓ *
        ((1 + B) ^ (2 * p + 3) * (1 + (ℓ : ℝ)) ^ (2 * p + 3)))) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hps0 ℓ)
    _ = (pstar * 4 ^ (p + 3 / 2 : ℝ)) ^ ℓ * (aConst M0 ^ (p + 3 / 2 : ℝ) *
        (1 + B) ^ (2 * p + 3) * (1 + (ℓ : ℝ)) ^ (2 * p + 3)) := by
        rw [mul_pow]; ring
    _ ≤ (1 / 2 : ℝ) ^ ℓ * (aConst M0 ^ (p + 3 / 2 : ℝ) *
        (1 + B) ^ (2 * p + 3) * (1 + (ℓ : ℝ)) ^ (2 * p + 3)) :=
        mul_le_mul_of_nonneg_right h2 h3
    _ = _ := by ring

/-- The series `∑ (1/2)^ℓ (1+ℓ)^s` converges. -/
theorem summable_geomWeight (s : ℝ) :
    Summable fun ℓ : ℕ => (1 / 2 : ℝ) ^ ℓ * (1 + (ℓ : ℝ)) ^ s := by
  have h1 : Summable fun n : ℕ => ((n : ℝ) ^ ⌈s⌉₊ * (1 / 2 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one ⌈s⌉₊ (by norm_num)
  have h2 := ((summable_nat_add_iff 1).2 h1).mul_left 2
  refine Summable.of_nonneg_of_le (fun ℓ => by positivity) (fun ℓ => ?_) h2
  have hb : (1 : ℝ) ≤ 1 + (ℓ : ℝ) := by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  have h3 : (1 + (ℓ : ℝ)) ^ s ≤ (1 + (ℓ : ℝ)) ^ ⌈s⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil s)
  calc (1 / 2 : ℝ) ^ ℓ * (1 + (ℓ : ℝ)) ^ s ≤ (1 / 2 : ℝ) ^ ℓ * (1 + (ℓ : ℝ)) ^ ⌈s⌉₊ :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 * (((ℓ + 1 : ℕ) : ℝ) ^ ⌈s⌉₊ * (1 / 2 : ℝ) ^ (ℓ + 1)) := by
        push_cast
        ring

/-- The sum `∑ (1/2)^ℓ (1+ℓ)^s`. -/
def geomWeight (s : ℝ) : ℝ := ∑' ℓ : ℕ, (1 / 2 : ℝ) ^ ℓ * (1 + (ℓ : ℝ)) ^ s

theorem geomWeight_nonneg (s : ℝ) : 0 ≤ geomWeight s :=
  tsum_nonneg fun ℓ => by positivity

theorem sum_geomWeight_le (s : ℝ) (n : ℕ) :
    ∑ ℓ ∈ Finset.range n, (1 / 2 : ℝ) ^ ℓ * (1 + (ℓ : ℝ)) ^ s ≤ geomWeight s :=
  (summable_geomWeight s).sum_le_tsum _ fun ℓ _ => by positivity

theorem ThetaL_nonneg (ϱ : ℝ) (M0 : ℕ) (σ B : ℝ) (ℓ : ℕ) : 0 ≤ ThetaL ϱ M0 σ B ℓ := by
  unfold ThetaL
  positivity

/-- The second bound in (9.7): `Θ₀ ≤ C (1 + log(1 + B))`. -/
theorem ThetaL_zero_le (hϱ : 0 ≤ ϱ) (hM0 : 1 ≤ M0) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ σ B : ℝ, 0 < σ → 0 ≤ B →
      ThetaL ϱ M0 σ B 0 ≤ C₂ * (1 + Real.log (1 + B)) := by
  have ha := one_le_aConst hM0
  have hla : 0 ≤ Real.log (aConst M0) := Real.log_nonneg ha
  have h64 : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
  set c0 : ℝ := 5 + 4 * Real.log 64 + 16 * (ϱ + 2) + 6 * Real.log (aConst M0) with hc0
  have hc0' : 0 ≤ c0 := by positivity
  refine ⟨100 * 2 ^ dRho ϱ * (c0 + 12), by positivity, fun σ B hσ hB => ?_⟩
  have hL : 0 ≤ Real.log (1 + B) := Real.log_nonneg (by linarith)
  have hA1 : 1 ≤ AL M0 B 0 := one_le_AL hM0
  have hA0 : 0 < AL M0 B 0 := by linarith
  have hA : AL M0 B 0 ≤ aConst M0 * (1 + B) ^ 2 := by
    have h := AL_le (M0 := M0) (ℓ := 0) hB
    simpa using h
  have hlA : Real.log (AL M0 B 0) ≤ Real.log (aConst M0) + 2 * Real.log (1 + B) := by
    refine (Real.log_le_log hA0 hA).trans (le_of_eq ?_)
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    push_cast
    ring
  have hlA0 : 0 ≤ Real.log (AL M0 B 0) := Real.log_nonneg hA1
  have hXi : Real.log (XiL ϱ M0 σ B 0) =
      Real.log 64 + 4 * (ϱ + 2) + 3 / 2 * Real.log (AL M0 B 0) := by
    rw [XiL_eq hσ, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_rpow hA0]
  have hk : (kL ϱ M0 σ B 0 : ℝ) < 4 * (1 + Real.log (XiL ϱ M0 σ B 0)) + 1 := by
    refine Nat.ceil_lt_add_one ?_
    rw [hXi]
    positivity
  have h2d : (0 : ℝ) < 100 * 2 ^ dRho ϱ := by positivity
  unfold ThetaL
  rw [mul_assoc (100 * 2 ^ dRho ϱ)]
  refine mul_le_mul_of_nonneg_left ?_ h2d.le
  rw [hXi] at hk
  nlinarith [mul_nonneg hc0' hL]

end StrongCarleson
