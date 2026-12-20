module

public import StrongCarleson.PackingCut
public import StrongCarleson.MainTheoremHeights

/-!
# Restricting the data in Lemma 10.2

Section 10.2 of the manuscript, the paragraph "Restricting the data" in the proof of
Lemma 10.2. Split `𝖴|_𝕋 = V + W` with `V = 𝟙_B 𝖴|_𝕋`, where the terminal height is at most `c`
outside `B`.

* `gainF_Ufull`, `gainT_Ufull`: for the full data the conditional gains of the packing triple
  are the gains of `F_j` and `R_j`;
* `gV_Ucut_compl_le`: the discarded family has `𝗀 = P[𝟙_{Bᶜ} H_N] ≤ c`;
* `gainF_Ucut_ge`, `gainT_Ucut_ge`: a gain `a` for the full data leaves the gain `a/2 - c` for
  the restricted data (the conditional gains are nonnegative quadratic forms bounded by `𝗀`);
* `setIntegral_height_le`, `gV_Ucut_zero_le`: `𝗀(0) = ∫_B H_N dm ≤ 𝓔`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate Metric

namespace StrongCarleson

variable {α : ℕ → ℂ} {N j : ℕ} {r : ℝ} {z : ℂ} {B : Set UnitAddCircle}

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

/-- For the full data the conditional gain of `𝖿_j` is the gain of `F_j`. -/
theorem gainF_Ufull (hj : j ≤ N) (hr : r < 1) (hz : ‖z‖ < r) :
    gainF α (Ufull α N) j r z =
      Ffun α j z - Real.circleAverage (poissonKernel 0 z • Ffun α j) 0 r := by
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hz
  have he : Set.EqOn (poissonKernel 0 z • fV α (Ufull α N) j) (poissonKernel 0 z • Ffun α j)
      (sphere 0 |r|) := by
    intro ξ hξ
    have hξ1 : ‖ξ‖ < 1 := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hξ
      exact hξ.trans_lt hr
    simp only [Pi.smul_apply', fV_Ufull hα hj hξ1]
  rw [gainF, Real.circleAverage_congr_sphere he, fV_Ufull hα hj (hz.trans hr)]

/-- For the full data the conditional gain of `𝗍_j` is the gain of `R_j`. -/
theorem gainT_Ufull (hj : j ≤ N) (hr : r < 1) (hz : ‖z‖ < r) :
    gainT α (Ufull α N) j r z =
      Real.circleAverage (poissonKernel 0 z • Rfun α N j) 0 r - Rfun α N j z := by
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hz
  have he : Set.EqOn (poissonKernel 0 z • tV α (Ufull α N) j) (poissonKernel 0 z • Rfun α N j)
      (sphere 0 |r|) := by
    intro ξ hξ
    have hξ1 : ‖ξ‖ < 1 := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hξ
      exact hξ.trans_lt hr
    simp only [Pi.smul_apply', tV_Ufull hα hj hξ1]
  rw [gainT, Real.circleAverage_congr_sphere he, tV_Ufull hα hj (hz.trans hr)]

/-- The discarded family: `𝗀 = P[𝟙_{Bᶜ} H_N] ≤ c` if `H_N ≤ c` outside `B`. -/
theorem gV_Ucut_compl_le (hB : MeasurableSet B) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∉ B, height α N x ≤ c) (hz : ‖z‖ < 1) :
    gV (Ucut α N Bᶜ hB.compl) z ≤ c := by
  rw [gV_Ucut hα N hB.compl z]
  refine poissonInt_le_const hz
    ((integrable_of_continuous (continuous_height fun j _ => hα j)).indicator hB.compl)
    (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ B
  · simp [hx, hc]
  · rw [Set.indicator_of_mem (by simpa using hx)]
    exact h x hx

/-- A gain `a` of `-F_j` for the full data leaves the gain `a/2 - c` of `-𝖿_j` for the data
restricted to `B`, if `H_N ≤ c` outside `B`. -/
theorem gainF_Ucut_ge (hB : MeasurableSet B) {c a : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∉ B, height α N x ≤ c) (hj : j ≤ N) (hr : r < 1) (hz : ‖z‖ < r)
    (hgain : a ≤ Ffun α j z - Real.circleAverage (poissonKernel 0 z • Ffun α j) 0 r) :
    a / 2 - c ≤ gainF α (Ucut α N B hB) j r z := by
  have h1 := gainF_add_le α (Ucut α N B hB) (Ucut α N Bᶜ hB.compl) j hr hz
  rw [← Ufull_eq_add α N hB, gainF_Ufull hα hj hr hz] at h1
  have h2 := gainF_le_gV α (Ucut α N Bᶜ hB.compl) j hr hz
  have h3 := gV_Ucut_compl_le hα hB hc h (hz.trans hr)
  linarith

/-- A gain `a` of `R_j` for the full data leaves the gain `a/2 - c` of `𝗍_j` for the data
restricted to `B`, if `H_N ≤ c` outside `B`. -/
theorem gainT_Ucut_ge (hB : MeasurableSet B) {c a : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∉ B, height α N x ≤ c) (hj : j ≤ N) (hr : r < 1) (hz : ‖z‖ < r)
    (hgain : a ≤ Real.circleAverage (poissonKernel 0 z • Rfun α N j) 0 r - Rfun α N j z) :
    a / 2 - c ≤ gainT α (Ucut α N B hB) j r z := by
  have h1 := gainT_add_le α (Ucut α N B hB) (Ucut α N Bᶜ hB.compl) j hr hz
  rw [← Ufull_eq_add α N hB, gainT_Ufull hα hj hr hz] at h1
  have h2 := gainT_le_gV α (Ucut α N Bᶜ hB.compl) j hr hz
  have h3 := gV_Ucut_compl_le hα hB hc h (hz.trans hr)
  linarith

/-- `∫_B H_N dm ≤ ∫_𝕋 H_N dm = 𝓔`. -/
theorem setIntegral_height_le : ∫ x in B, height α N x ∂mT ≤ entropy α N := by
  have hα' : ∀ j < N, ‖α j‖ < 1 := fun j _ => hα j
  rw [← integral_height_eq_entropy' α N hα']
  exact setIntegral_le_integral (integrable_height hα')
    (Filter.Eventually.of_forall (height_nonneg hα'))

/-- The restricted data: `𝗀(0) = ∫_B H_N dm ≤ 𝓔`. -/
theorem gV_Ucut_zero_le (hB : MeasurableSet B) : gV (Ucut α N B hB) 0 ≤ entropy α N := by
  rw [gV_Ucut_zero hα N hB]
  exact setIntegral_height_le hα

end

end StrongCarleson
