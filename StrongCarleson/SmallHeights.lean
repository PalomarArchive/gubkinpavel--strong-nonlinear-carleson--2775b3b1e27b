module

public import StrongCarleson.SmallHeightsTree
public import StrongCarleson.SmallHeightsBands
public import StrongCarleson.MainTheoremLayer

/-!
# Proposition 9.1: the small heights

Section 9.2 of the manuscript. For `T = 4^{-n}` and `σ = B = T`, the estimate (9.13)
(`rpow_mul_measure_maxHeight_gt_le`) follows from (9.12) on the trees `shTree`. Summing over
`n`, the band integrals are controlled by the bounded multiplicity of the bands
(`sum_weight_band_le`) and the terms with `𝖦^*` by the strong maximal bound (5.12). The result
is `smallHeights_of`: Proposition 9.1 from the recursion of Proposition 9.2 and from (5.12).
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace StrongCarleson

variable {α : ℕ → ℂ} {N M0 : ℕ} {p pstar ϱ C T : ℝ}

/-- The estimate (9.13) with the remainder after `k` iterations of the recursion. -/
theorem rpow_mul_measure_maxHeight_gt_le (hp : 1 ≤ p) (hps0 : 0 ≤ pstar) (hC : 0 ≤ C)
    (hM0 : 1 ≤ M0) (hR : RecursionStep pstar ϱ C M0) (hα : ∀ j, ‖α j‖ < 1) (hT : 0 < T)
    (hT1 : T ≤ 1) (k : ℕ) :
    T ^ p * (mT {x | T < maxHeight α N x}).toReal ≤
      T ^ p * (mT {x | ENNReal.ofReal T < dyadMax (Gfun α N) x}).toReal +
        (C * 64 ^ p * Real.exp (4 * (ϱ + 2)) *
            ∑ ℓ ∈ Finset.range k, pstar ^ ℓ * AL M0 1 ℓ ^ (p + 3 / 2 : ℝ) *
              ∫ x in band α N ϱ (qL M0 T T ℓ) T, height α N x ^ p ∂mT +
          T ^ p * (pstar ^ k * (N + 1))) := by
  have hTp : 0 < T ^ p := Real.rpow_pos_of_pos hT p
  have hB : T = max T (T ^ 2) := (max_eq_left (by nlinarith)).symm
  set R : ℝ := C * 64 ^ p * Real.exp (4 * (ϱ + 2)) *
      ∑ ℓ ∈ Finset.range k, pstar ^ ℓ * AL M0 1 ℓ ^ (p + 3 / 2 : ℝ) *
        ∫ x in band α N ϱ (qL M0 T T ℓ) T, height α N x ^ p ∂mT +
    T ^ p * (pstar ^ k * (N + 1)) with hRdef
  have hb : ∀ n₁, Lcount α N (shTree α N T n₁) ϱ M0 T T 0 ≤ R / T ^ p := fun n₁ => by
    rw [le_div_iff₀' hTp]
    have h := rpow_mul_Lcount_zero_le hp hps0 hC hM0 hR hα hT hB
      (stoppedTree_shTree α N T n₁) k
    simp only [AL_of_le_one hT1] at h
    exact h
  have h1 := measure_maxHeight_gt_le (ϱ := ϱ) (M0 := M0) hα hT hb
  have h2 := mul_le_mul_of_nonneg_left h1 hTp.le
  rwa [mul_add, mul_div_cancel₀ _ hTp.ne'] at h2

/-- The sum over the levels and over the thresholds of the band integrals in (9.13). -/
theorem sum_weight_band_le (hp : 1 ≤ p) (hps0 : 0 ≤ pstar)
    (hps : pstar * 4 ^ (p + 3 / 2 : ℝ) ≤ 1 / 2) (hM0 : 1 ≤ M0) (hα : ∀ j < N, ‖α j‖ < 1)
    {D₀ : ℕ} (hD₀ : ∀ ℓ : ℕ,
      64 * (64 * Real.exp (4 * (ϱ + 2)) * AL M0 1 ℓ ^ (3 / 2 : ℝ)) ^ 2 ≤ 4 ^ (D₀ + 6 * ℓ))
    (k M : ℕ) :
    ∑ ℓ ∈ Finset.range k, pstar ^ ℓ * AL M0 1 ℓ ^ (p + 3 / 2 : ℝ) *
        ∑ n ∈ Finset.range M,
          ∫ x in band α N ϱ (qL M0 ((4 : ℝ)⁻¹ ^ n) ((4 : ℝ)⁻¹ ^ n) ℓ) ((4 : ℝ)⁻¹ ^ n),
            height α N x ^ p ∂mT ≤
      aConst M0 ^ (p + 3 / 2 : ℝ) * (1 + 1) ^ (2 * p + 3) * ((D₀ : ℝ) + 6) *
        geomWeight (2 * p + 4) * Ep p α N := by
  have hE : 0 ≤ Ep p α N := Ep_nonneg hα p
  have ha : 0 ≤ aConst M0 := by linarith [one_le_aConst hM0]
  set c : ℝ := aConst M0 ^ (p + 3 / 2 : ℝ) * (1 + 1) ^ (2 * p + 3) * ((D₀ : ℝ) + 6) * Ep p α N
    with hc
  have hc0 : 0 ≤ c := by positivity
  have hterm : ∀ ℓ : ℕ, pstar ^ ℓ * AL M0 1 ℓ ^ (p + 3 / 2 : ℝ) *
      ∑ n ∈ Finset.range M,
        ∫ x in band α N ϱ (qL M0 ((4 : ℝ)⁻¹ ^ n) ((4 : ℝ)⁻¹ ^ n) ℓ) ((4 : ℝ)⁻¹ ^ n),
          height α N x ^ p ∂mT ≤
      c * ((1 / 2 : ℝ) ^ ℓ * (1 + (ℓ : ℝ)) ^ (2 * p + 4)) := fun ℓ => by
    have h1 := pstar_pow_mul_AL_rpow_le (M0 := M0) (ℓ := ℓ) hp hps0 hps hM0 zero_le_one
    have h2 := sum_setIntegral_band_le (p := p) hα (by linarith) hM0 (hD₀ ℓ) M
    have h3 : ((D₀ + 6 * ℓ + 1 : ℕ) : ℝ) ≤ ((D₀ : ℝ) + 6) * (1 + (ℓ : ℝ)) := by
      push_cast
      nlinarith [(Nat.cast_nonneg D₀ : (0 : ℝ) ≤ D₀), (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
    have h4 : (1 + (ℓ : ℝ)) ^ (2 * p + 4) = (1 + (ℓ : ℝ)) ^ (2 * p + 3) * (1 + (ℓ : ℝ)) := by
      rw [← Real.rpow_add_one (by positivity)]
      congr 1
      ring
    have h5 : 0 ≤ ∑ n ∈ Finset.range M,
        ∫ x in band α N ϱ (qL M0 ((4 : ℝ)⁻¹ ^ n) ((4 : ℝ)⁻¹ ^ n) ℓ) ((4 : ℝ)⁻¹ ^ n),
          height α N x ^ p ∂mT :=
      Finset.sum_nonneg fun n _ => setIntegral_band_rpow_nonneg hα _ _ _ _
    calc _ ≤ aConst M0 ^ (p + 3 / 2 : ℝ) * (1 + 1) ^ (2 * p + 3) *
          ((1 / 2 : ℝ) ^ ℓ * (1 + (ℓ : ℝ)) ^ (2 * p + 3)) *
            ((((D₀ : ℝ) + 6) * (1 + (ℓ : ℝ))) * Ep p α N) :=
          mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_right h3 hE)) h5 (by positivity)
      _ = _ := by rw [h4, hc]; ring
  calc _ ≤ ∑ ℓ ∈ Finset.range k, c * ((1 / 2 : ℝ) ^ ℓ * (1 + (ℓ : ℝ)) ^ (2 * p + 4)) :=
        Finset.sum_le_sum fun ℓ _ => hterm ℓ
    _ = c * ∑ ℓ ∈ Finset.range k, (1 / 2 : ℝ) ^ ℓ * (1 + (ℓ : ℝ)) ^ (2 * p + 4) := by
        rw [Finset.mul_sum]
    _ ≤ c * geomWeight (2 * p + 4) := mul_le_mul_of_nonneg_left (sum_geomWeight_le _ k) hc0
    _ = _ := by rw [hc]; ring

/-- The constant of Proposition 9.1. -/
def shConst (p ϱ C C₄ : ℝ) (M0 D₀ : ℕ) : ℝ :=
  4 / 3 * max C₄ 0 + C * 64 ^ p * Real.exp (4 * (ϱ + 2)) *
    (aConst M0 ^ (p + 3 / 2 : ℝ) * (1 + 1) ^ (2 * p + 3) * ((D₀ : ℝ) + 6) *
      geomWeight (2 * p + 4))

/-- Proposition 9.1 with the remainder after `k` iterations, for coefficients in the disk. -/
theorem sum_rpow_mul_measure_maxHeight_gt_le (hp : 1 ≤ p) (hps0 : 0 ≤ pstar)
    (hps : pstar * 4 ^ (p + 3 / 2 : ℝ) ≤ 1 / 2) (hC : 0 ≤ C) (hM0 : 1 ≤ M0)
    (hR : RecursionStep pstar ϱ C M0) (hα : ∀ j, ‖α j‖ < 1) {C₄ : ℝ}
    (hI : ∫⁻ x, dyadMax (Gfun α N) x ^ p ∂mT ≤ ENNReal.ofReal (C₄ * Ep p α N)) {D₀ : ℕ}
    (hD₀ : ∀ ℓ : ℕ,
      64 * (64 * Real.exp (4 * (ϱ + 2)) * AL M0 1 ℓ ^ (3 / 2 : ℝ)) ^ 2 ≤ 4 ^ (D₀ + 6 * ℓ))
    (k M : ℕ) :
    ∑ n ∈ Finset.range M,
        ((4 : ℝ)⁻¹ ^ n) ^ p * (mT {x | (4 : ℝ)⁻¹ ^ n < maxHeight α N x}).toReal ≤
      shConst p ϱ C C₄ M0 D₀ * Ep p α N + M * (pstar ^ k * (N + 1)) := by
  have hα' : ∀ j < N, ‖α j‖ < 1 := fun j _ => hα j
  have hE : 0 ≤ Ep p α N := Ep_nonneg hα' p
  have hK : 0 ≤ C * 64 ^ p * Real.exp (4 * (ϱ + 2)) := by positivity
  have hr : 0 ≤ pstar ^ k * ((N : ℝ) + 1) := by positivity
  have hI' : ∫⁻ x, dyadMax (Gfun α N) x ^ p ∂mT ≤ ENNReal.ofReal (max C₄ 0 * Ep p α N) :=
    hI.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hE))
  have hG := sum_rpow_mul_measure_lt_le mT (measurable_dyadMax (Gfun α N)) hp
    (mul_nonneg (le_max_right C₄ 0) hE) hI' M
  have hW := sum_weight_band_le (ϱ := ϱ) hp hps0 hps hM0 hα' hD₀ k M
  have hrem : ∑ n ∈ Finset.range M, ((4 : ℝ)⁻¹ ^ n) ^ p * (pstar ^ k * ((N : ℝ) + 1)) ≤
      M * (pstar ^ k * (N + 1)) := by
    have h : ∀ n ∈ Finset.range M, ((4 : ℝ)⁻¹ ^ n) ^ p * (pstar ^ k * ((N : ℝ) + 1)) ≤
        pstar ^ k * (N + 1) := fun n _ =>
      mul_le_of_le_one_left hr (Real.rpow_le_one (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)) (by linarith))
    simpa using Finset.sum_le_sum h
  have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.range M) =>
    rpow_mul_measure_maxHeight_gt_le (N := N) (T := (4 : ℝ)⁻¹ ^ n) hp hps0 hC hM0 hR hα
      (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at hsum
  simp only [← Finset.mul_sum] at hsum
  have hW' := mul_le_mul_of_nonneg_left hW hK
  unfold shConst
  linarith

/-- **Proposition 9.1**, from the recursion of Proposition 9.2 and the strong maximal bound
(5.12). -/
theorem smallHeights_of {p pstar ϱ C C₄ : ℝ} {M0 : ℕ} (hp : 1 ≤ p) (hpstar : 0 < pstar)
    (hps : pstar * 4 ^ (p + 3 / 2 : ℝ) ≤ 1 / 2) (hC : 0 < C) (hM0 : 1 ≤ M0)
    (hR : RecursionStep pstar ϱ C M0) (hS : StrongMaxBound p C₄) : ∃ C', SmallHeights p C' := by
  obtain ⟨D₀, hD₀⟩ := exists_bandDepth ϱ hM0
  refine ⟨shConst p ϱ C C₄ M0 D₀, fun N α hα M => ?_⟩
  have hβ : ∀ j, ‖truncCoeff α N j‖ < 1 := norm_truncCoeff_lt_one hα
  have hEp : Ep p (truncCoeff α N) N = Ep p α N := by
    simp only [Ep, height_truncCoeff le_rfl]
  have hI := hS N (truncCoeff α N) fun j _ => hβ j
  have hmain : ∀ k : ℕ, ∑ n ∈ Finset.range M,
      ((4 : ℝ)⁻¹ ^ n) ^ p * (mT {x | (4 : ℝ)⁻¹ ^ n < maxHeight α N x}).toReal ≤
      shConst p ϱ C C₄ M0 D₀ * Ep p α N + M * (pstar ^ k * (N + 1)) := fun k => by
    have h := sum_rpow_mul_measure_maxHeight_gt_le hp hpstar.le hps hC.le hM0 hR hβ hI hD₀ k M
    simpa only [maxHeight_truncCoeff, hEp] using h
  have hlim : Filter.Tendsto (fun k : ℕ =>
      shConst p ϱ C C₄ M0 D₀ * Ep p α N + M * (pstar ^ k * ((N : ℝ) + 1))) Filter.atTop
      (nhds (shConst p ϱ C C₄ M0 D₀ * Ep p α N + M * (0 * ((N : ℝ) + 1)))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hpstar.le
      (lt_of_le_of_lt (pstar_le_half hp hpstar.le hps) (by norm_num))).mul_const _).const_mul
        _).const_add _
  have h := ge_of_tendsto' hlim hmain
  simpa using h

end StrongCarleson
