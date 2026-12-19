module

public import StrongCarleson.MaximalBounds

/-!
# Lemma 5.3: the sum over powers of four

Estimate (5.13) of the manuscript: for `c > 0`

`∑_T T^p m{𝖦^* > cT} ≤ C c^{-p} E_p`,

the sum being over the thresholds `T = 4^{-n}`, `n ≥ 0` (the only ones used in
Proposition 9.1), with `C = (4/3) · strongMaxConst p`.

At each point the sum of `T^p` over the powers of four with `cT < 𝖦^*(x)` is at most
`(4/3) (𝖦^*(x)/c)^p` (`sum_rpow_ite_le`, proved by telescoping
`min(𝖦^*(x)/c, T)^p`); integrating and using (5.12) gives the claim.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace StrongCarleson

/-- The sum of `T^p` over the powers of four `T = 4^{-n}` with `cT < g` is at most
`(4/3) (g/c)^p`. -/
theorem sum_rpow_ite_le {p c g : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (hg : 0 ≤ g) (M : ℕ) :
    ∑ n ∈ Finset.range M, ((4 : ℝ)⁻¹ ^ n) ^ p * (if c * (4 : ℝ)⁻¹ ^ n < g then 1 else 0) ≤
      4 / 3 * (g / c) ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hu : 0 ≤ g / c := div_nonneg hg hc.le
  have hT : ∀ n : ℕ, (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ n := fun n => by positivity
  have hmin : ∀ n : ℕ, 0 ≤ min (g / c) ((4 : ℝ)⁻¹ ^ n) := fun n => le_min hu (hT n)
  have hstep : ∀ n : ℕ, ((4 : ℝ)⁻¹ ^ n) ^ p * (if c * (4 : ℝ)⁻¹ ^ n < g then 1 else 0) ≤
      4 / 3 * (min (g / c) ((4 : ℝ)⁻¹ ^ n) ^ p - min (g / c) ((4 : ℝ)⁻¹ ^ (n + 1)) ^ p) := by
    intro n
    have hdec : (4 : ℝ)⁻¹ ^ (n + 1) ≤ (4 : ℝ)⁻¹ ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    split_ifs with h
    · have hlt : (4 : ℝ)⁻¹ ^ n < g / c := by
        rw [lt_div_iff₀ hc, mul_comm]
        exact h
      rw [min_eq_right hlt.le, min_eq_right (hdec.trans hlt.le), pow_succ,
        Real.mul_rpow (hT n) (by norm_num), mul_one]
      have ha : (4 : ℝ)⁻¹ ^ p ≤ 4⁻¹ := by
        have h1 := Real.rpow_le_rpow_of_exponent_ge (x := (4 : ℝ)⁻¹) (by norm_num) (by norm_num) hp
        rwa [Real.rpow_one] at h1
      have hb : 0 ≤ ((4 : ℝ)⁻¹ ^ n) ^ p := Real.rpow_nonneg (hT n) p
      nlinarith [mul_le_mul_of_nonneg_left ha hb]
    · rw [mul_zero]
      have hmono := Real.rpow_le_rpow (hmin (n + 1)) (min_le_min le_rfl hdec) hp0
      linarith
  calc ∑ n ∈ Finset.range M, ((4 : ℝ)⁻¹ ^ n) ^ p * (if c * (4 : ℝ)⁻¹ ^ n < g then 1 else 0)
      ≤ ∑ n ∈ Finset.range M, 4 / 3 *
          (min (g / c) ((4 : ℝ)⁻¹ ^ n) ^ p - min (g / c) ((4 : ℝ)⁻¹ ^ (n + 1)) ^ p) :=
        Finset.sum_le_sum fun n _ => hstep n
    _ = 4 / 3 * (min (g / c) ((4 : ℝ)⁻¹ ^ 0) ^ p - min (g / c) ((4 : ℝ)⁻¹ ^ M) ^ p) := by
        rw [← Finset.mul_sum,
          Finset.sum_range_sub' (fun n => min (g / c) ((4 : ℝ)⁻¹ ^ n) ^ p) M]
    _ ≤ 4 / 3 * (g / c) ^ p := by
        have h1 := Real.rpow_nonneg (hmin M) p
        have h2 := Real.rpow_le_rpow (hmin 0) (min_le_left (g / c) ((4 : ℝ)⁻¹ ^ 0)) hp0
        linarith

/-- The pointwise step of (5.13) for a value `G ∈ [0, ∞]`. -/
theorem sum_ofReal_ite_le {p c : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (G : ℝ≥0∞) (M : ℕ) :
    ∑ n ∈ Finset.range M, ENNReal.ofReal (((4 : ℝ)⁻¹ ^ n) ^ p) *
        (if ENNReal.ofReal (c * (4 : ℝ)⁻¹ ^ n) < G then 1 else 0) ≤
      ENNReal.ofReal (4 / 3 * c ^ (-p)) * G ^ p := by
  have hp0 : 0 < p := by linarith
  have hcp : 0 < 4 / 3 * c ^ (-p) := by
    have := Real.rpow_pos_of_pos hc (-p)
    positivity
  rcases eq_or_ne G ∞ with rfl | hG
  · rw [ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcp).ne']
    exact le_top
  · obtain ⟨g, hg, rfl⟩ : ∃ g : ℝ, 0 ≤ g ∧ G = ENNReal.ofReal g :=
      ⟨G.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hG).symm⟩
    have hterm : ∀ n ∈ Finset.range M, ENNReal.ofReal (((4 : ℝ)⁻¹ ^ n) ^ p) *
        (if ENNReal.ofReal (c * (4 : ℝ)⁻¹ ^ n) < ENNReal.ofReal g then 1 else 0) =
        ENNReal.ofReal (((4 : ℝ)⁻¹ ^ n) ^ p * (if c * (4 : ℝ)⁻¹ ^ n < g then 1 else 0)) := by
      intro n _
      have hiff := ENNReal.ofReal_lt_ofReal_iff_of_nonneg (p := c * (4 : ℝ)⁻¹ ^ n) (q := g)
        (by positivity)
      by_cases h : c * (4 : ℝ)⁻¹ ^ n < g
      · rw [ite_eq_left h, ite_eq_left (hiff.mpr h), mul_one, mul_one]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h), mul_zero, mul_zero, ENNReal.ofReal_zero]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun n _ =>
      mul_nonneg (Real.rpow_nonneg (by positivity) p) (by split_ifs <;> norm_num)]
    refine (ENNReal.ofReal_le_ofReal (sum_rpow_ite_le hp hc hg M)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg hg hp0.le, ← ENNReal.ofReal_mul hcp.le,
      Real.div_rpow hg hc.le, Real.rpow_neg hc.le]
    congr 1
    ring

/-- The layer sum over the thresholds `c 4^{-n}` is controlled by the `p`th moment. -/
theorem sum_meas_lt_le_lintegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F : X → ℝ≥0∞} (hF : Measurable F) {p c : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (M : ℕ) :
    ∑ n ∈ Finset.range M, ENNReal.ofReal (((4 : ℝ)⁻¹ ^ n) ^ p) *
        μ {x | ENNReal.ofReal (c * (4 : ℝ)⁻¹ ^ n) < F x} ≤
      ENNReal.ofReal (4 / 3 * c ^ (-p)) * ∫⁻ x, F x ^ p ∂μ := by
  have hms : ∀ n : ℕ, MeasurableSet {x | ENNReal.ofReal (c * (4 : ℝ)⁻¹ ^ n) < F x} := fun n =>
    measurableSet_lt measurable_const hF
  have hterm : ∀ n ∈ Finset.range M, ENNReal.ofReal (((4 : ℝ)⁻¹ ^ n) ^ p) *
      μ {x | ENNReal.ofReal (c * (4 : ℝ)⁻¹ ^ n) < F x} =
      ∫⁻ x, ENNReal.ofReal (((4 : ℝ)⁻¹ ^ n) ^ p) *
        {x | ENNReal.ofReal (c * (4 : ℝ)⁻¹ ^ n) < F x}.indicator 1 x ∂μ := by
    intro n _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_one (hms n)]
  calc ∑ n ∈ Finset.range M, ENNReal.ofReal (((4 : ℝ)⁻¹ ^ n) ^ p) *
        μ {x | ENNReal.ofReal (c * (4 : ℝ)⁻¹ ^ n) < F x}
      = ∑ n ∈ Finset.range M, ∫⁻ x, ENNReal.ofReal (((4 : ℝ)⁻¹ ^ n) ^ p) *
          {x | ENNReal.ofReal (c * (4 : ℝ)⁻¹ ^ n) < F x}.indicator 1 x ∂μ :=
        Finset.sum_congr rfl hterm
    _ = ∫⁻ x, ∑ n ∈ Finset.range M, ENNReal.ofReal (((4 : ℝ)⁻¹ ^ n) ^ p) *
          {x | ENNReal.ofReal (c * (4 : ℝ)⁻¹ ^ n) < F x}.indicator 1 x ∂μ :=
        (lintegral_finsetSum _ fun n _ =>
          (measurable_const.indicator (hms n)).const_mul _).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (4 / 3 * c ^ (-p)) * F x ^ p ∂μ := by
        refine lintegral_mono fun x => ?_
        refine le_of_eq_of_le (Finset.sum_congr rfl fun n _ => ?_)
          (sum_ofReal_ite_le hp hc (F x) M)
        rw [indicator_apply]
        rfl
    _ = ENNReal.ofReal (4 / 3 * c ^ (-p)) * ∫⁻ x, F x ^ p ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

variable {α : ℕ → ℂ} {N : ℕ}

/-- Estimate (5.13) of Lemma 5.3 for the thresholds `T = 4^{-n}`, `n ≥ 0`:
`∑ T^p m{𝖦^* > cT} ≤ (4/3) C c^{-p} E_p`, with `C` the constant of (5.12). -/
theorem sum_meas_dyadMax_Gfun_le {p : ℝ} (hp : 1 ≤ p) (hα : ∀ j < N, ‖α j‖ < 1) {c : ℝ}
    (hc : 0 < c) (M : ℕ) :
    ∑ n ∈ Finset.range M, ((4 : ℝ)⁻¹ ^ n) ^ p *
        (mT {x | ENNReal.ofReal (c * (4 : ℝ)⁻¹ ^ n) < dyadMax (Gfun α N) x}).toReal ≤
      4 / 3 * strongMaxConst p * c ^ (-p) * Ep p α N := by
  have hcp : 0 < c ^ (-p) := Real.rpow_pos_of_pos hc (-p)
  have hE := Ep_nonneg hα p
  have hS := strongMaxConst_pos hp
  have h1 := (sum_meas_lt_le_lintegral mT (measurable_dyadMax (Gfun α N)) hp hc M).trans
    (mul_le_mul' le_rfl (strongMaxBound_strongMaxConst hp N α hα))
  rw [← ENNReal.ofReal_mul (by positivity)] at h1
  have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  rw [ENNReal.toReal_sum fun n _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)] at h2
  refine le_of_eq_of_le (Finset.sum_congr rfl fun n _ => ?_) (h2.trans (le_of_eq (by ring)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) p)]

/-- Estimate (5.13) of Lemma 5.3, for the thresholds `T = 4^{-n}`, `n ≥ 0`. -/
theorem smallMaxBound {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) → ∀ c : ℝ, 0 < c → ∀ M : ℕ,
      ∑ n ∈ Finset.range M, ((4 : ℝ)⁻¹ ^ n) ^ p *
          (mT {x | ENNReal.ofReal (c * (4 : ℝ)⁻¹ ^ n) < dyadMax (Gfun α N) x}).toReal ≤
        C * c ^ (-p) * Ep p α N :=
  ⟨4 / 3 * strongMaxConst p, mul_pos (by norm_num) (strongMaxConst_pos hp),
    fun _ _ hα _ hc M => sum_meas_dyadMax_Gfun_le hp hα hc M⟩

end StrongCarleson
