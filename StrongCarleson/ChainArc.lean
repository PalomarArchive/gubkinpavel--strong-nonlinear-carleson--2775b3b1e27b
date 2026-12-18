module

public import StrongCarleson.ChainReverse
public import StrongCarleson.DyadicGeometry

/-!
# The Poisson chain sees every dyadic arc

Lemma 5.1 (iii) of the manuscript, inequality (5.9). If `J` is a dyadic arc of generation `k`,
`0 ≤ k ≤ n`, then given `X = x ∈ J` the chain passes through the observation arc `Γ_J` at step
`k` with probability at least `(1 + 2π)^{-2}`. In integral form: for every Borel set `A ⊆ J`,
`P(Z_k ∈ Γ_J, X ∈ A) ≥ (1 + 2π)^{-2} m(A)`. At the root (`k = 0`) the event is certain.

The proof integrates a lower bound for the density of (5.10): for `x, y ∈ J` one has
`|e(y) - r_k e(x)| ≤ (1 + 2π)|J|` and `1 - r_k² ≥ |J|`.
-/

@[expose] public section

noncomputable section

open MeasureTheory AveragedCuts Set
open scoped ENNReal

namespace StrongCarleson

/-- The constant `(1 + 2π)^{-2}` of (5.9). -/
def chainConst : ℝ := ((1 + 2 * Real.pi) ^ 2)⁻¹

theorem chainConst_pos : 0 < chainConst := by
  have := Real.pi_pos
  unfold chainConst
  positivity

theorem chainConst_le_one : chainConst ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.pi_pos]))

/-- The lower bound for the density of (5.10) on a dyadic arc: for `x, y ∈ J`,
`P((1 - |J|) e(x), e(y)) ≥ (1 + 2π)^{-2} |J|^{-1}`. -/
theorem Arc.le_poissonKernel {J : Arc} {x y : UnitAddCircle} (hx : x ∈ J.set) (hy : y ∈ J.set) :
    chainConst / J.len ≤ poissonKernel 0 (((1 - J.len : ℝ) : ℂ) * circ x) (circ y) := by
  have hL := J.len_pos
  have hL1 := J.len_le_one
  have hpi := Real.pi_pos
  have hr : 0 ≤ 1 - J.len := sub_nonneg.mpr hL1
  set D := ‖circ y - ((1 - J.len : ℝ) : ℂ) * circ x‖ with hD
  have hlow : J.len ≤ D := by
    have h := norm_sub_norm_le (circ y) (((1 - J.len : ℝ) : ℂ) * circ x)
    rw [norm_mul, norm_circ, norm_circ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr] at h
    linarith
  have hupp : D ≤ (1 + 2 * Real.pi) * J.len := by
    have he : circ y - ((1 - J.len : ℝ) : ℂ) * circ x =
        (circ y - circ x) + ((J.len : ℝ) : ℂ) * circ x := by
      push_cast
      ring
    have h2 : ‖((J.len : ℝ) : ℂ) * circ x‖ = J.len := by
      rw [norm_mul, norm_circ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    calc D ≤ ‖circ y - circ x‖ + ‖((J.len : ℝ) : ℂ) * circ x‖ := by
          rw [hD, he]
          exact norm_add_le _ _
      _ ≤ 2 * Real.pi * J.len + J.len := by
          rw [h2]
          exact add_le_add_left (Arc.norm_circ_sub_circ_le hy hx) _
      _ = (1 + 2 * Real.pi) * J.len := by ring
  have hDpos : 0 < D := hL.trans_le hlow
  have hk : poissonKernel 0 (((1 - J.len : ℝ) : ℂ) * circ x) (circ y) =
      (1 - (1 - J.len) ^ 2) / D ^ 2 := by
    rw [poissonKernel_def]
    simp only [sub_zero, norm_mul, norm_circ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr, one_pow, hD]
  rw [hk, chainConst, le_div_iff₀ (by positivity)]
  have hsq : D ^ 2 ≤ ((1 + 2 * Real.pi) * J.len) ^ 2 := pow_le_pow_left₀ hDpos.le hupp 2
  calc ((1 + 2 * Real.pi) ^ 2)⁻¹ / J.len * D ^ 2
      ≤ ((1 + 2 * Real.pi) ^ 2)⁻¹ / J.len * ((1 + 2 * Real.pi) * J.len) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = J.len := by
        field_simp
    _ ≤ 1 - (1 - J.len) ^ 2 := by nlinarith

/-- For `x ∈ J` the harmonic measure of `J` from the point `(1 - |J|) e(x)` is at least
`(1 + 2π)^{-2}`. -/
theorem Arc.chainConst_le_harmonicMeasure {J : Arc} {x : UnitAddCircle} (hx : x ∈ J.set) :
    ENNReal.ofReal chainConst ≤ ∫⁻ y in J.set, ENNReal.ofReal
      (poissonKernel 0 (((1 - J.len : ℝ) : ℂ) * circ x) (circ y)) ∂mT := by
  have hL := J.len_pos
  calc ENNReal.ofReal chainConst
      = ENNReal.ofReal (chainConst / J.len) * mT J.set := by
        rw [J.measure_set, ← ENNReal.ofReal_mul (div_nonneg chainConst_pos.le hL.le),
          div_mul_cancel₀ _ hL.ne']
    _ = ∫⁻ _ in J.set, ENNReal.ofReal (chainConst / J.len) ∂mT := (setLIntegral_const _ _).symm
    _ ≤ _ := setLIntegral_mono' J.measurableSet_set fun y hy =>
        ENNReal.ofReal_le_ofReal (Arc.le_poissonKernel hx hy)

/-- For an arc `J` of generation `1 ≤ k ≤ n` the event `Z_k ∈ Γ_J` is the event that the
direction of `Z_k` lies in `J`. -/
theorem chainPt_mem_cone_iff {n : ℕ} {J : Arc} (hJ : 1 ≤ J.gen) (hJn : J.gen ≤ n) (θ : ℕ → ℝ) :
    chainPt n J.gen θ ∈ J.cone ↔ chainDir J.gen θ ∈ J.set := by
  rw [chainPt_eq_mul_circ hJ hJn, Arc.cone]
  constructor
  · rintro ⟨x, hx, hxe⟩
    have hc : ((1 - J.len : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [Arc.len_le_half hJ] : (1 : ℝ) - J.len ≠ 0)
    have h1 : circ x = circ (chainDir J.gen θ) := mul_left_cancel₀ hc hxe
    have h2 : x = chainDir J.gen θ := AddCircle.injective_toCircle one_ne_zero (Circle.ext h1)
    rwa [← h2]
  · intro h
    exact ⟨_, h, rfl⟩

/-- The event `Z_k ∈ Γ_J` belongs to `𝓕_k`, `k` being the generation of `J`. -/
theorem measurableSet_chainPt_mem_cone {n : ℕ} {J : Arc} (hJ : 1 ≤ J.gen) (hJn : J.gen ≤ n) :
    MeasurableSet[chainFiltration J.gen] {θ | chainPt n J.gen θ ∈ J.cone} := by
  simp_rw [chainPt_mem_cone_iff hJ hJn]
  exact measurable_chainDir_chainFiltration hJ le_rfl J.measurableSet_set

/-- Inequality (5.9) for arcs of generation at least one. -/
theorem chainConst_mul_le_chainMeasure_of_pos {n : ℕ} {J : Arc} (hJ : 1 ≤ J.gen)
    (hJn : J.gen ≤ n) {A : Set UnitAddCircle} (hA : MeasurableSet A) (hAJ : A ⊆ J.set) :
    ENNReal.ofReal chainConst * mT A ≤
      chainMeasure n {θ | chainPt n J.gen θ ∈ J.cone ∧ chainEnd n θ ∈ A} := by
  simp_rw [chainPt_mem_cone_iff hJ hJn]
  rw [chainMeasure_chainDir_chainEnd hJ hJn J.measurableSet_set hA, ← setLIntegral_const]
  exact setLIntegral_mono' hA fun x hx => Arc.chainConst_le_harmonicMeasure (hAJ hx)

/-- At the root the event `Z_0 ∈ Γ_J` is certain. -/
theorem chainPt_mem_cone_of_gen_eq_zero {J : Arc} (hJ : J.gen = 0) (n : ℕ) (θ : ℕ → ℝ) :
    chainPt n J.gen θ ∈ J.cone := by
  have h0 : chainPt n J.gen θ = 0 := by rw [hJ]; rfl
  obtain ⟨x, hx⟩ := J.set_nonempty
  refine ⟨x, hx, ?_⟩
  change ((1 - J.len : ℝ) : ℂ) * circ x = chainPt n J.gen θ
  rw [h0, Arc.len_eq_one_iff.mpr hJ, sub_self, Complex.ofReal_zero, zero_mul]

/-- **Lemma 5.1 (iii), inequality (5.9), integral form.** Let `J` be a dyadic arc of generation
`k`, `0 ≤ k ≤ n`, and `A ⊆ J` a Borel set. Then
`P(Z_k ∈ Γ_J, X ∈ A) ≥ (1 + 2π)^{-2} m(A)`. -/
theorem chainConst_mul_le_chainMeasure {n : ℕ} {J : Arc} (hJn : J.gen ≤ n)
    {A : Set UnitAddCircle} (hA : MeasurableSet A) (hAJ : A ⊆ J.set) :
    ENNReal.ofReal chainConst * mT A ≤
      chainMeasure n {θ | chainPt n J.gen θ ∈ J.cone ∧ chainEnd n θ ∈ A} := by
  rcases Nat.eq_zero_or_pos J.gen with hJ | hJ
  · simp only [chainPt_mem_cone_of_gen_eq_zero hJ, true_and]
    rw [chainMeasure_chainEnd_mem n hA]
    calc ENNReal.ofReal chainConst * mT A ≤ 1 * mT A :=
          mul_le_mul_left (ENNReal.ofReal_le_one.mpr chainConst_le_one) _
      _ = mT A := one_mul _
  · exact chainConst_mul_le_chainMeasure_of_pos hJ hJn hA hAJ

end StrongCarleson
