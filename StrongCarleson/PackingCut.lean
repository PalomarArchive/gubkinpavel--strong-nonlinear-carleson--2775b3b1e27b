module

public import StrongCarleson.PackingFull
public import StrongCarleson.MaximalBounds

/-!
# Restriction of the boundary data to a measurable set

Section 6.1 of the manuscript (the families `𝟙_B 𝖴_j|_𝕋`) and the paragraph "Restricting the
data" in the proof of Lemma 10.2.

* `Ucut α N B hB = 𝟙_B · 𝖴_0|_𝕋`; its family (6.1) is `𝟙_B 𝖴_j|_𝕋` (`famV_Ucut_ae`), because a
  scalar cutoff commutes with the operators in (6.1);
* `gV_Ucut`: `𝗀 = P[𝟙_B H_N]`; `gV_Ucut_zero`: `𝗀(0) = ∫_B H_N dm`; `gV_Ucut_le`: `𝗀 ≤ g`;
* `tV_sub_fV_Ucut`: formula (6.2) for the restricted data;
* `Ufull_eq_add`: the splitting `𝖴|_𝕋 = 𝟙_B 𝖴|_𝕋 + 𝟙_{Bᶜ} 𝖴|_𝕋`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate Metric

namespace StrongCarleson

/-! ### Multiplication by an indicator -/

theorem measurable_indicator_one {B : Set UnitAddCircle} (hB : MeasurableSet B) :
    Measurable (B.indicator (1 : UnitAddCircle → ℝ)) :=
  measurable_one.indicator hB

theorem abs_indicator_one_le (B : Set UnitAddCircle) (x : UnitAddCircle) :
    |B.indicator (1 : UnitAddCircle → ℝ) x| ≤ 1 := by
  by_cases hx : x ∈ B <;> simp [hx]

/-- Multiplication by the indicator of a measurable set on `L²(𝕋; ℓ²)`. -/
def cutL (B : Set UnitAddCircle) (hB : MeasurableSet B) : H0 →L[ℂ] H0 :=
  mulL (B.indicator 1) (measurable_indicator_one hB) 1 (abs_indicator_one_le B)

theorem cutL_ae {B : Set UnitAddCircle} (hB : MeasurableSet B) (h : H0) :
    cutL B hB h =ᵐ[mT] B.indicator (⇑h) := by
  filter_upwards [mulL_ae (measurable_indicator_one hB) (abs_indicator_one_le B) h] with x hx
  rw [cutL, hx]
  by_cases hxB : x ∈ B <;> simp [hxB]

/-- A scalar cutoff commutes with the operators in (6.1). -/
theorem famV_cutL (α : ℕ → ℂ) {B : Set UnitAddCircle} (hB : MeasurableSet B) (V₀ : H0) (j : ℕ) :
    famV α (cutL B hB V₀) j = cutL B hB (famV α V₀ j) :=
  famV_mulL α _ _ V₀ j

theorem cutL_add_cutL_compl {B : Set UnitAddCircle} (hB : MeasurableSet B) (h : H0) :
    cutL B hB h + cutL Bᶜ hB.compl h = h := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (cutL B hB h) (cutL Bᶜ hB.compl h), cutL_ae hB h,
    cutL_ae hB.compl h] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  by_cases hxB : x ∈ B <;> simp [hxB]

/-! ### The restricted data -/

/-- The boundary data restricted to a measurable set `B`: the class of `𝟙_B 𝖴_0|_𝕋`. -/
def Ucut (α : ℕ → ℂ) (N : ℕ) (B : Set UnitAddCircle) (hB : MeasurableSet B) : H0 :=
  mulL (B.indicator 1) (measurable_indicator_one hB) 1 (abs_indicator_one_le B) (Ufull α N)

variable {α : ℕ → ℂ} {z : ℂ} {B : Set UnitAddCircle}

theorem Ucut_eq_cutL (α : ℕ → ℂ) (N : ℕ) (hB : MeasurableSet B) :
    Ucut α N B hB = cutL B hB (Ufull α N) := rfl

/-- The splitting `𝖴|_𝕋 = 𝟙_B 𝖴|_𝕋 + 𝟙_{Bᶜ} 𝖴|_𝕋` of the paragraph "Restricting the data". -/
theorem Ufull_eq_add (α : ℕ → ℂ) (N : ℕ) (hB : MeasurableSet B) :
    Ufull α N = Ucut α N B hB + Ucut α N Bᶜ hB.compl :=
  (cutL_add_cutL_compl hB (Ufull α N)).symm

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

/-- The family (6.1) of the restricted data is `𝟙_B 𝖴_j|_𝕋`. -/
theorem famV_Ucut_ae {N j : ℕ} (hj : j ≤ N) (hB : MeasurableSet B) :
    famV α (Ucut α N B hB) j =ᵐ[mT] B.indicator (fun x => Umis α N j (circ x)) := by
  rw [Ucut_eq_cutL, famV_cutL]
  filter_upwards [cutL_ae hB (famV α (Ufull α N) j), famV_Ufull_ae hα hj] with x h1 h2
  rw [h1]
  by_cases hxB : x ∈ B
  · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB, h2]
  · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB]

/-- For the restricted data `𝗀 = P[𝟙_B H_N]`. -/
theorem gV_Ucut (N : ℕ) (hB : MeasurableSet B) (z : ℂ) :
    gV (Ucut α N B hB) z = poissonInt (B.indicator fun x => height α N x) z := by
  refine poissonInt_congr_ae ?_ z
  filter_upwards [cutL_ae hB (Ufull α N), Ufull_ae hα N] with x h1 h2
  rw [Ucut_eq_cutL, h1]
  by_cases hxB : x ∈ B
  · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB, h2,
      norm_Umis_sq_circle hα (Nat.zero_le N) (norm_circ x),
      gfun_circ_eq_height (fun j _ => hα j) x]
  · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB]
    simp

/-- For the restricted data `𝗀(0) = ∫_B H_N dm`. -/
theorem gV_Ucut_zero (N : ℕ) (hB : MeasurableSet B) :
    gV (Ucut α N B hB) 0 = ∫ x in B, height α N x ∂mT := by
  rw [gV_Ucut hα N hB, poissonInt_zero_center, integral_indicator hB]

/-- For the restricted data `𝗀 ≤ g`. -/
theorem gV_Ucut_le (N : ℕ) (hB : MeasurableSet B) (hz : ‖z‖ < 1) :
    gV (Ucut α N B hB) z ≤ gfun α N z := by
  have e : (fun x => height α N x) = fun x => gfun α N (circ x) :=
    funext fun x => (gfun_circ_eq_height (fun j _ => hα j) x).symm
  have hi : Integrable (fun x : UnitAddCircle => gfun α N (circ x)) mT :=
    integrable_of_continuous (continuous_gfun_circ hα N)
  rw [gV_Ucut hα N hB, ← poissonInt_gfun hα N hz, e]
  refine poissonInt_mono hz (hi.indicator hB) hi fun x => ?_
  exact Set.indicator_le_self' (fun y _ => gfun_circ_nonneg hα N y) x

/-- Formula (6.2) for the restricted data: `𝗍_j - 𝖿_j = ‖P[𝟙_B 𝖴_j]‖²`. -/
theorem tV_sub_fV_Ucut {N j : ℕ} (hj : j ≤ N) (hB : MeasurableSet B) (hz : ‖z‖ < 1) :
    tV α (Ucut α N B hB) j z - fV α (Ucut α N B hB) j z =
      ‖poissonInt (B.indicator fun x => Umis α N j (circ x)) z‖ ^ 2 := by
  rw [tV_sub_fV α _ j hz, poissonL_apply hz, poissonInt_congr_ae (famV_Ucut_ae hα hj hB)]

end

end StrongCarleson
