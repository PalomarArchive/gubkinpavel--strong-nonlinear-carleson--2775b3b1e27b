module

public import StrongCarleson.CountDefs
public import StrongCarleson.PackingCut
public import StrongCarleson.PoissonCircleHarnack

/-!
# Packing of failures: the witness estimate

Step 1 of the proof of Lemma 6.6 of the manuscript (Section 6.4). For the band
`𝖡𝖽 = {q/64 ≤ g ≤ Ξ² q}` of the pair `(q, T)` and the truncated boundary data
`V_j = 𝟙_𝖡𝖽 𝖴_j|_𝕋`:

* `Xi_ge`, `Xi_sq_mul`: `Ξ ≥ 64` and `Ξ² q = (8 e^{2(ϱ+2)} T^{3/4} / √q)⁴`;
* `measurableSet_band_of_norm_lt`: the band is measurable;
* `norm_bandData_le`: `‖V_j‖ ≤ Ξ √q`;
* `half_sqrt_le_norm_poissonInt_band`: estimate (6.9), `‖P[V_j](ξ)‖ ≥ √q / 2` at a witness
  `ξ ∈ 𝔹_J` of a failed test, if `𝖦(z_J) ≤ T`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal

namespace StrongCarleson

/-! ### The amplitude ratio -/

theorem Xi_ge {ϱ q T : ℝ} (hϱ : 0 ≤ ϱ) (hq : 0 < q) (hqT : q ≤ T) : 64 ≤ Xi ϱ q T := by
  have h1 : (1 : ℝ) ≤ Real.exp (4 * (ϱ + 2)) := Real.one_le_exp (by positivity)
  have h2 : (1 : ℝ) ≤ (T / q) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow ((one_le_div hq).2 hqT) (by norm_num)
  have h3 : (1 : ℝ) ≤ Real.exp (4 * (ϱ + 2)) * (T / q) ^ (3 / 2 : ℝ) :=
    one_le_mul_of_one_le_of_one_le h1 h2
  rw [Xi, mul_assoc]
  linarith

theorem Xi_pos {ϱ q T : ℝ} (hϱ : 0 ≤ ϱ) (hq : 0 < q) (hqT : q ≤ T) : 0 < Xi ϱ q T :=
  lt_of_lt_of_le (by norm_num) (Xi_ge hϱ hq hqT)

theorem rpow_three_quarters_pow_four {x : ℝ} (hx : 0 ≤ x) : (x ^ (3 / 4 : ℝ)) ^ 4 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- The upper end of the band: `Ξ² q = (8 e^{2(ϱ+2)} T^{3/4} / √q)⁴`. -/
theorem Xi_sq_mul {ϱ q T : ℝ} (hq : 0 < q) (hT : 0 ≤ T) :
    Xi ϱ q T ^ 2 * q = (8 * Real.exp (2 * (ϱ + 2)) * T ^ (3 / 4 : ℝ) / Real.sqrt q) ^ 4 := by
  have h1 : ((T / q) ^ (3 / 2 : ℝ)) ^ 2 = T ^ 3 / q ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hT hq.le), ← div_pow]
    norm_num
  have h2 : Real.exp (4 * (ϱ + 2)) = Real.exp (2 * (ϱ + 2)) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h3 : Real.sqrt q ^ 4 = q ^ 2 := by
    rw [show Real.sqrt q ^ 4 = (Real.sqrt q ^ 2) ^ 2 by ring, Real.sq_sqrt hq.le]
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hL : Xi ϱ q T ^ 2 * q = 4096 * Real.exp (2 * (ϱ + 2)) ^ 4 * T ^ 3 / q ^ 2 := by
    rw [Xi, mul_pow, mul_pow, h1, h2]
    field_simp
    ring
  rw [hL, div_pow, mul_pow, mul_pow, rpow_three_quarters_pow_four hT, h3]
  ring

/-- Outside the band, above it, `√g ≤ c g^{3/4}` with `c = √q / (8 e^{2(ϱ+2)} T^{3/4})`. -/
theorem sqrt_le_mul_rpow_of_lt {E T q g : ℝ} (hE : 0 < E) (hT : 0 < T) (hq : 0 < q)
    (hg : (8 * E * T ^ (3 / 4 : ℝ) / Real.sqrt q) ^ 4 < g) :
    Real.sqrt g ≤ Real.sqrt q / (8 * E * T ^ (3 / 4 : ℝ)) * g ^ (3 / 4 : ℝ) := by
  have hT' : 0 < T ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hT _
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  set a : ℝ := 8 * E * T ^ (3 / 4 : ℝ) / Real.sqrt q with ha
  have ha0 : 0 < a := by positivity
  have hg0 : 0 < g := lt_trans (by positivity) hg
  set s : ℝ := g ^ (1 / 4 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hg0 _
  have hs4 : s ^ 4 = g := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hg0.le]
    norm_num
  have hs3 : g ^ (3 / 4 : ℝ) = s ^ 3 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hg0.le]
    norm_num
  have hs2 : Real.sqrt g = s ^ 2 := by
    rw [← hs4, show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have has : a < s := lt_of_pow_lt_pow_left₀ 4 hs0.le (by rw [hs4]; exact hg)
  have hc : Real.sqrt q / (8 * E * T ^ (3 / 4 : ℝ)) = 1 / a := by
    rw [ha]
    field_simp
  rw [hc, hs2, hs3, div_mul_eq_mul_div, one_mul, le_div_iff₀ ha0]
  nlinarith [pow_pos hs0 2]

/-! ### The band and the truncated data -/

section

variable {α : ℕ → ℂ} {N : ℕ} {ϱ q T : ℝ} (hα : ∀ j, ‖α j‖ < 1)
include hα

theorem measurableSet_band_of_norm_lt : MeasurableSet (band α N ϱ q T) := by
  have hm : Measurable fun x => height α N x :=
    (continuous_height (n := N) fun j _ => hα j).measurable
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

theorem continuous_Umis_circ (N j : ℕ) :
    Continuous fun x : UnitAddCircle => Umis α N j (circ x) :=
  (continuousOn_Umis hα N j).comp_continuous continuous_circ fun x => by simp

theorem norm_Umis_circ_sq {j : ℕ} (hj : j ≤ N) (x : UnitAddCircle) :
    ‖Umis α N j (circ x)‖ ^ 2 = height α N x := by
  rw [norm_Umis_sq_circle hα hj (norm_circ x), gfun_circ_eq_height (fun j _ => hα j) x]

/-- The truncated data is bounded by `Ξ √q`. -/
theorem norm_bandData_le (hϱ : 0 ≤ ϱ) (hq : 0 < q) (hqT : q ≤ T) {j : ℕ} (hj : j ≤ N)
    (x : UnitAddCircle) :
    ‖(band α N ϱ q T).indicator (fun x => Umis α N j (circ x)) x‖ ≤ Xi ϱ q T * Real.sqrt q := by
  have hΞ := Xi_pos hϱ hq hqT
  by_cases hx : x ∈ band α N ϱ q T
  · rw [Set.indicator_of_mem hx]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [norm_Umis_circ_sq hα hj, mul_pow, Real.sq_sqrt hq.le]
    exact hx.2
  · rw [Set.indicator_of_notMem hx, norm_zero]
    positivity

/-- Outside the band `‖𝖴_j‖ = √g ≤ √q/8 + c g^{3/4}`. -/
theorem norm_indicator_compl_band_le (hq : 0 < q) (hT : 0 < T) {j : ℕ} (hj : j ≤ N)
    (x : UnitAddCircle) :
    ‖(band α N ϱ q T)ᶜ.indicator (fun x => Umis α N j (circ x)) x‖ ≤
      Real.sqrt q / 8 + Real.sqrt q / (8 * Real.exp (2 * (ϱ + 2)) * T ^ (3 / 4 : ℝ)) *
        gfun α N (circ x) ^ (3 / 4 : ℝ) := by
  have hg0 : 0 ≤ gfun α N (circ x) := gfun_circ_nonneg hα N x
  have hc0 : 0 ≤ Real.sqrt q / (8 * Real.exp (2 * (ϱ + 2)) * T ^ (3 / 4 : ℝ)) *
      gfun α N (circ x) ^ (3 / 4 : ℝ) := by positivity
  by_cases hx : x ∈ (band α N ϱ q T)ᶜ
  · rw [Set.indicator_of_mem hx, norm_Umis_circle hα hj (norm_circ x)]
    have hh : height α N x = gfun α N (circ x) := (gfun_circ_eq_height (fun j _ => hα j) x).symm
    have hx' : ¬(q / 64 ≤ gfun α N (circ x) ∧ gfun α N (circ x) ≤ Xi ϱ q T ^ 2 * q) := by
      rw [← hh]; exact hx
    rcases not_and_or.1 hx' with h | h
    · have h1 : Real.sqrt (gfun α N (circ x)) ≤ Real.sqrt q / 8 := by
        rw [show Real.sqrt q / 8 = Real.sqrt (q / 64) by
          rw [Real.sqrt_div' q (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (not_le.1 h).le
      linarith
    · rw [Xi_sq_mul hq hT.le] at h
      have h1 := sqrt_le_mul_rpow_of_lt (Real.exp_pos (2 * (ϱ + 2))) hT hq (not_le.1 h)
      have : 0 ≤ Real.sqrt q / 8 := by positivity
      linarith
  · rw [Set.indicator_of_notMem hx, norm_zero]
    positivity

/-- Estimate (6.9): at a witness `ξ ∈ 𝔹_J` of a failed test of cost `q`, with `𝖦(z_J) ≤ T`, the
Poisson integral of the truncated data `𝟙_𝖡𝖽 𝖴_j` has norm at least `√q / 2`. -/
theorem half_sqrt_le_norm_poissonInt_band (hq : 0 < q) (hqT : q ≤ T) {j : ℕ} (hj : j ≤ N)
    {J : Arc} (hG : Gfun α N J.center ≤ T) {ξ : ℂ} (hξ : ‖ξ‖ < 1)
    (hξJ : hdist ξ J.center ≤ ϱ + 2) (hD : q < Dmis α N j ξ) :
    Real.sqrt q / 2 ≤
      ‖poissonInt ((band α N ϱ q T).indicator fun x => Umis α N j (circ x)) ξ‖ := by
  have hT : 0 < T := lt_of_lt_of_le hq hqT
  have hB : MeasurableSet (band α N ϱ q T) := measurableSet_band_of_norm_lt hα
  have hUi : Integrable (fun x : UnitAddCircle => Umis α N j (circ x)) mT :=
    integrable_of_continuous (continuous_Umis_circ hα N j)
  have hgc : Continuous fun x : UnitAddCircle => gfun α N (circ x) ^ (3 / 4 : ℝ) :=
    (continuous_gfun_circ hα N).rpow_const fun _ => Or.inr (by norm_num)
  have hgi := integrable_of_continuous hgc
  set c : ℝ := Real.sqrt q / (8 * Real.exp (2 * (ϱ + 2)) * T ^ (3 / 4 : ℝ)) with hc
  have hc0 : 0 ≤ c := by positivity
  -- the whole data
  have h1 : Real.sqrt q < ‖poissonInt (fun x => Umis α N j (circ x)) ξ‖ := by
    rw [poissonInt_Umis hα N j hξ, norm_Umis hα hj hξ.le]
    exact Real.sqrt_lt_sqrt hq.le hD
  -- the splitting
  have h2 : poissonInt (fun x => Umis α N j (circ x)) ξ =
      poissonInt ((band α N ϱ q T).indicator fun x => Umis α N j (circ x)) ξ +
        poissonInt ((band α N ϱ q T)ᶜ.indicator fun x => Umis α N j (circ x)) ξ := by
    rw [← poissonInt_add hξ (hUi.indicator hB) (hUi.indicator hB.compl)]
    congr 1
    funext x
    exact (congrFun (Set.indicator_self_add_compl (band α N ϱ q T)
      (fun x => Umis α N j (circ x))) x).symm
  -- the part outside the band
  have h3 : poissonInt (fun x => gfun α N (circ x) ^ (3 / 4 : ℝ)) ξ ≤
      Real.exp (2 * (ϱ + 2)) * T ^ (3 / 4 : ℝ) := by
    have hH := poissonInt_le_exp_mul hξ J.norm_center_lt_one
      (φ := fun x => gfun α N (circ x) ^ (3 / 4 : ℝ))
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (gfun_circ_nonneg hα N x) _)
    have hP0 : 0 ≤ poissonInt (fun x => gfun α N (circ x) ^ (3 / 4 : ℝ)) J.center :=
      poissonInt_nonneg J.norm_center_lt_one
        (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (gfun_circ_nonneg hα N x) _)
    have hGT : poissonInt (fun x => gfun α N (circ x) ^ (3 / 4 : ℝ)) J.center ≤
        T ^ (3 / 4 : ℝ) := by
      have := Real.rpow_le_rpow (Gfun_nonneg hα N J.norm_center_lt_one) hG
        (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rwa [Gfun, ← Real.rpow_mul hP0, show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num,
        Real.rpow_one] at this
    calc poissonInt (fun x => gfun α N (circ x) ^ (3 / 4 : ℝ)) ξ
        ≤ Real.exp (2 * hdist ξ J.center) *
          poissonInt (fun x => gfun α N (circ x) ^ (3 / 4 : ℝ)) J.center := hH
      _ ≤ Real.exp (2 * (ϱ + 2)) * T ^ (3 / 4 : ℝ) :=
          mul_le_mul (Real.exp_le_exp.2 (by linarith)) hGT hP0 (Real.exp_pos _).le
  have h4 : ‖poissonInt ((band α N ϱ q T)ᶜ.indicator fun x => Umis α N j (circ x)) ξ‖ ≤
      Real.sqrt q / 4 := by
    have hi1 : Integrable (fun x => ‖(band α N ϱ q T)ᶜ.indicator
        (fun x => Umis α N j (circ x)) x‖) mT := (hUi.indicator hB.compl).norm
    have hi2 : Integrable (fun x => Real.sqrt q / 8 + c * gfun α N (circ x) ^ (3 / 4 : ℝ)) mT :=
      (integrable_const _).add (hgi.const_mul c)
    have e : poissonInt (fun x => Real.sqrt q / 8 + c * gfun α N (circ x) ^ (3 / 4 : ℝ)) ξ =
        Real.sqrt q / 8 + c * poissonInt (fun x => gfun α N (circ x) ^ (3 / 4 : ℝ)) ξ := by
      rw [poissonInt_add hξ (integrable_const _) (hgi.const_mul c), poissonInt_const hξ,
        poissonInt_const_mul]
    have hcE : c * (Real.exp (2 * (ϱ + 2)) * T ^ (3 / 4 : ℝ)) = Real.sqrt q / 8 := by
      have hT' : 0 < T ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hT _
      rw [hc]
      field_simp
    calc ‖poissonInt ((band α N ϱ q T)ᶜ.indicator fun x => Umis α N j (circ x)) ξ‖
        ≤ poissonInt (fun x => ‖(band α N ϱ q T)ᶜ.indicator
            (fun x => Umis α N j (circ x)) x‖) ξ := norm_poissonInt_le hξ _
      _ ≤ poissonInt (fun x => Real.sqrt q / 8 + c * gfun α N (circ x) ^ (3 / 4 : ℝ)) ξ :=
          poissonInt_mono hξ hi1 hi2 fun x => norm_indicator_compl_band_le hα hq hT hj x
      _ = Real.sqrt q / 8 + c * poissonInt (fun x => gfun α N (circ x) ^ (3 / 4 : ℝ)) ξ := e
      _ ≤ Real.sqrt q / 8 + c * (Real.exp (2 * (ϱ + 2)) * T ^ (3 / 4 : ℝ)) := by
          gcongr
      _ = Real.sqrt q / 4 := by rw [hcE]; ring
  have h5 := norm_add_le
    (poissonInt ((band α N ϱ q T).indicator fun x => Umis α N j (circ x)) ξ)
    (poissonInt ((band α N ϱ q T)ᶜ.indicator fun x => Umis α N j (circ x)) ξ)
  rw [← h2] at h5
  have : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  linarith

end

end StrongCarleson
