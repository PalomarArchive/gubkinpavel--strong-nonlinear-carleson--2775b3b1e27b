module

public import StrongCarleson.PoissonDefs
public import WeakCarleson.Transitions

/-!
# The Poisson kernel on the unit circle and elementary properties of the Poisson integral

Foundations for Sections 4–6 of the manuscript. The Poisson kernel at the boundary point
`circ x` is `P w x = poissonKernel 0 w (circ x) = (1 - |w|²) / |circ x - w|²`, and
`poissonInt φ w = ∫ P w x • φ x dm(x)`.

* the kernel: `poissonKernel_circ`, positivity, the two-sided bound
  `(1 - |w|) / (1 + |w|) ≤ P w x ≤ (1 + |w|) / (1 - |w|)`, continuity, total mass one;
* the bridge between `Real.circleAverage` with Poisson weights and `poissonInt`:
  `circleAverage_poissonKernel_smul_one`, `circleAverage_poissonKernel_smul`;
* linearity, monotonicity and the norm bound for `poissonInt`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric

namespace StrongCarleson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The kernel -/

theorem circ_sub_ne_zero {w : ℂ} (hw : ‖w‖ < 1) (x : UnitAddCircle) : circ x - w ≠ 0 := by
  intro h
  have h1 : ‖w‖ = 1 := by rw [← sub_eq_zero.mp h]; exact norm_circ x
  linarith

/-- The Poisson kernel at a boundary point: `P w x = (1 - |w|²) / |circ x - w|²`. -/
theorem poissonKernel_circ (w : ℂ) (x : UnitAddCircle) :
    poissonKernel 0 w (circ x) = (1 - ‖w‖ ^ 2) / ‖circ x - w‖ ^ 2 := by
  rw [poissonKernel_def, sub_zero, sub_zero, norm_circ, one_pow]

@[simp]
theorem poissonKernel_zero_circ (x : UnitAddCircle) : poissonKernel 0 0 (circ x) = 1 := by
  rw [poissonKernel_circ, sub_zero, norm_circ]; simp

theorem one_sub_norm_le_norm_circ_sub (w : ℂ) (x : UnitAddCircle) : 1 - ‖w‖ ≤ ‖circ x - w‖ := by
  have h := norm_sub_norm_le (circ x) w
  rwa [norm_circ] at h

theorem norm_circ_sub_le (w : ℂ) (x : UnitAddCircle) : ‖circ x - w‖ ≤ 1 + ‖w‖ := by
  have h := norm_sub_le (circ x) w
  rwa [norm_circ] at h

theorem poissonKernel_circ_pos {w : ℂ} (hw : ‖w‖ < 1) (x : UnitAddCircle) :
    0 < poissonKernel 0 w (circ x) := by
  rw [poissonKernel_circ]
  have h1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h2 : 0 < ‖circ x - w‖ := norm_pos_iff.mpr (circ_sub_ne_zero hw x)
  positivity

theorem poissonKernel_circ_nonneg {w : ℂ} (hw : ‖w‖ < 1) (x : UnitAddCircle) :
    0 ≤ poissonKernel 0 w (circ x) := (poissonKernel_circ_pos hw x).le

/-- Upper bound for the Poisson kernel on the circle. -/
theorem poissonKernel_circ_le {w : ℂ} (hw : ‖w‖ < 1) (x : UnitAddCircle) :
    poissonKernel 0 w (circ x) ≤ (1 + ‖w‖) / (1 - ‖w‖) := by
  have h2 : 0 < ‖circ x - w‖ := norm_pos_iff.mpr (circ_sub_ne_zero hw x)
  have h0 : 0 ≤ 1 - ‖w‖ := by linarith
  have h3 : (1 - ‖w‖) ^ 2 ≤ ‖circ x - w‖ ^ 2 :=
    pow_le_pow_left₀ h0 (one_sub_norm_le_norm_circ_sub w x) 2
  rw [poissonKernel_circ, div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 1 + ‖w‖), norm_nonneg w]

/-- Lower bound for the Poisson kernel on the circle. -/
theorem le_poissonKernel_circ {w : ℂ} (hw : ‖w‖ < 1) (x : UnitAddCircle) :
    (1 - ‖w‖) / (1 + ‖w‖) ≤ poissonKernel 0 w (circ x) := by
  have h2 : 0 < ‖circ x - w‖ := norm_pos_iff.mpr (circ_sub_ne_zero hw x)
  have h0 : 0 ≤ 1 - ‖w‖ := by linarith
  have h3 : ‖circ x - w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 :=
    pow_le_pow_left₀ h2.le (norm_circ_sub_le w x) 2
  rw [poissonKernel_circ, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h3 h0, norm_nonneg w]

theorem abs_poissonKernel_circ_le {w : ℂ} (hw : ‖w‖ < 1) (x : UnitAddCircle) :
    |poissonKernel 0 w (circ x)| ≤ (1 + ‖w‖) / (1 - ‖w‖) := by
  rw [abs_of_nonneg (poissonKernel_circ_nonneg hw x)]
  exact poissonKernel_circ_le hw x

/-- A bound uniform in `‖w‖ ≤ ρ < 1`. -/
theorem poissonKernel_circ_le_of_norm_le {w : ℂ} {ρ : ℝ} (hw : ‖w‖ ≤ ρ) (hρ : ρ < 1)
    (x : UnitAddCircle) : poissonKernel 0 w (circ x) ≤ (1 + ρ) / (1 - ρ) := by
  refine (poissonKernel_circ_le (hw.trans_lt hρ) x).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [norm_nonneg w]

/-- Joint continuity of the Poisson kernel in the pole `w` and the boundary point `x`. -/
theorem continuousOn_poissonKernel_circ :
    ContinuousOn (fun p : ℂ × UnitAddCircle => poissonKernel 0 p.1 (circ p.2))
      (ball (0 : ℂ) 1 ×ˢ Set.univ) := by
  simp_rw [poissonKernel_circ]
  have hc : Continuous fun p : ℂ × UnitAddCircle => circ p.2 - p.1 :=
    (continuous_circ.comp continuous_snd).sub continuous_fst
  refine ContinuousOn.div (by fun_prop) (hc.norm.pow 2).continuousOn ?_
  rintro ⟨w, x⟩ ⟨hw, -⟩
  have hw' : ‖w‖ < 1 := by simpa using hw
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (circ_sub_ne_zero hw' x))

/-- Continuity of the Poisson kernel in the boundary point. -/
theorem continuous_poissonKernel_circ {w : ℂ} (hw : ‖w‖ < 1) :
    Continuous fun x : UnitAddCircle => poissonKernel 0 w (circ x) :=
  continuousOn_poissonKernel_circ.comp_continuous (f := fun x : UnitAddCircle => (w, x))
    (by fun_prop) fun x => ⟨by simpa using hw, Set.mem_univ _⟩

/-- Continuity of the Poisson kernel in the pole. -/
theorem continuousOn_poissonKernel_circ_left (x : UnitAddCircle) :
    ContinuousOn (fun w : ℂ => poissonKernel 0 w (circ x)) (ball (0 : ℂ) 1) :=
  continuousOn_poissonKernel_circ.comp (f := fun w : ℂ => (w, x)) (by fun_prop)
    fun _ hw => ⟨hw, Set.mem_univ _⟩

/-- The Poisson kernel has total mass one. -/
theorem integral_poissonKernel_circ {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ x, poissonKernel 0 w (circ x) ∂mT = 1 := by
  rw [← circleAverage_eq_integral_circ (poissonKernel 0 w)]
  exact WeakCarleson.poissonTransition_mass_one hw

theorem integrable_poissonKernel_circ {w : ℂ} (hw : ‖w‖ < 1) :
    Integrable (fun x : UnitAddCircle => poissonKernel 0 w (circ x)) mT :=
  (continuous_poissonKernel_circ hw).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-! ### Circle averages with Poisson weights -/

/-- The circle average over `|z| = r` as an integral against `m`. -/
theorem circleAverage_eq_integral_mul_circ (f : ℂ → E) (r : ℝ) :
    Real.circleAverage f 0 r = ∫ x, f (r * circ x) ∂mT := by
  rw [← circleAverage_eq_integral_circ fun z => f (r * z), Real.circleAverage_def,
    Real.circleAverage_def]
  simp [circleMap]

/-- Scaling of the Poisson kernel: `P(w, rζ) = P(w/r, ζ)`. -/
theorem poissonKernel_mul_circ {r : ℝ} (hr : 0 < r) (w : ℂ) (x : UnitAddCircle) :
    poissonKernel 0 w (r * circ x) = poissonKernel 0 (w / r) (circ x) := by
  have h1 : (r : ℂ) * circ x - w = r * (circ x - w / r) := by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  rw [poissonKernel_circ, poissonKernel_def, sub_zero, sub_zero, h1, norm_mul, norm_mul,
    norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_circ, mul_one, mul_pow,
    ← div_div]
  congr 1
  field_simp

/-- A circle average with Poisson weight over the unit circle is a Poisson integral. -/
theorem circleAverage_poissonKernel_smul_one (V : ℂ → E) (w : ℂ) :
    Real.circleAverage (poissonKernel 0 w • V) 0 1 = poissonInt (fun x => V (circ x)) w := by
  rw [circleAverage_eq_integral_circ]
  rfl

/-- A circle average with Poisson weight over `|z| = r` is a Poisson integral. -/
theorem circleAverage_poissonKernel_smul {r : ℝ} (hr : 0 < r) (V : ℂ → E) (w : ℂ) :
    Real.circleAverage (poissonKernel 0 w • V) 0 r =
      poissonInt (fun x => V (r * circ x)) (w / r) := by
  rw [circleAverage_eq_integral_mul_circ, poissonInt]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.smul_apply', poissonKernel_mul_circ hr]

/-! ### Integrability -/

/-- The Poisson kernel times an integrable function is integrable. -/
theorem integrable_poissonKernel_smul {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → E}
    (hφ : Integrable φ mT) : Integrable (fun x => poissonKernel 0 w (circ x) • φ x) mT :=
  hφ.bdd_smul ((1 + ‖w‖) / (1 - ‖w‖)) (continuous_poissonKernel_circ hw).aestronglyMeasurable
    (ae_of_all _ fun x => abs_poissonKernel_circ_le hw x)

theorem integrable_poissonKernel_smul_iff {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → E} :
    Integrable (fun x => poissonKernel 0 w (circ x) • φ x) mT ↔ Integrable φ mT := by
  refine ⟨fun h => ?_, integrable_poissonKernel_smul hw⟩
  have hc : Continuous fun x : UnitAddCircle => (poissonKernel 0 w (circ x))⁻¹ :=
    (continuous_poissonKernel_circ hw).inv₀ fun x => (poissonKernel_circ_pos hw x).ne'
  have h1 := h.bdd_smul (φ := fun x => (poissonKernel 0 w (circ x))⁻¹) ((1 + ‖w‖) / (1 - ‖w‖))
    hc.aestronglyMeasurable (ae_of_all _ fun x => by
      have hp := poissonKernel_circ_pos hw x
      have hl := le_poissonKernel_circ hw x
      have h0 : 0 < 1 - ‖w‖ := by linarith
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_le_comm₀ hp (by positivity), inv_div]
      exact hl)
  refine h1.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.smul_apply']
  rw [smul_smul, inv_mul_cancel₀ (poissonKernel_circ_pos hw x).ne', one_smul]

theorem poissonInt_of_not_integrable {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → E}
    (hφ : ¬Integrable φ mT) : poissonInt φ w = 0 :=
  integral_undef fun h => hφ ((integrable_poissonKernel_smul_iff hw).mp h)

/-! ### Linearity -/

theorem poissonInt_congr_ae {φ ψ : UnitAddCircle → E} (h : φ =ᵐ[mT] ψ) (w : ℂ) :
    poissonInt φ w = poissonInt ψ w :=
  integral_congr_ae (h.mono fun x hx => by simp only [hx])

/-- The Poisson integral at the origin is the mean value. -/
theorem poissonInt_zero_center (φ : UnitAddCircle → E) : poissonInt φ 0 = ∫ x, φ x ∂mT := by
  simp [poissonInt]

@[simp]
theorem poissonInt_zero (w : ℂ) : poissonInt (fun _ : UnitAddCircle => (0 : E)) w = 0 := by
  simp [poissonInt]

theorem poissonInt_add {w : ℂ} (hw : ‖w‖ < 1) {φ ψ : UnitAddCircle → E} (hφ : Integrable φ mT)
    (hψ : Integrable ψ mT) :
    poissonInt (fun x => φ x + ψ x) w = poissonInt φ w + poissonInt ψ w := by
  simp only [poissonInt, smul_add]
  exact integral_add (integrable_poissonKernel_smul hw hφ) (integrable_poissonKernel_smul hw hψ)

theorem poissonInt_neg (φ : UnitAddCircle → E) (w : ℂ) :
    poissonInt (fun x => -φ x) w = -poissonInt φ w := by
  simp only [poissonInt, smul_neg]
  exact integral_neg _

theorem poissonInt_sub {w : ℂ} (hw : ‖w‖ < 1) {φ ψ : UnitAddCircle → E} (hφ : Integrable φ mT)
    (hψ : Integrable ψ mT) :
    poissonInt (fun x => φ x - ψ x) w = poissonInt φ w - poissonInt ψ w := by
  simp only [poissonInt, smul_sub]
  exact integral_sub (integrable_poissonKernel_smul hw hφ) (integrable_poissonKernel_smul hw hψ)

theorem poissonInt_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (φ : UnitAddCircle → E) (w : ℂ) :
    poissonInt (fun x => c • φ x) w = c • poissonInt φ w := by
  simp only [poissonInt, smul_comm _ c]
  exact integral_smul c _

theorem poissonInt_const_mul (c : ℝ) (φ : UnitAddCircle → ℝ) (w : ℂ) :
    poissonInt (fun x => c * φ x) w = c * poissonInt φ w :=
  poissonInt_smul c φ w

theorem poissonInt_finset_sum {ι : Type*} (s : Finset ι) {w : ℂ} (hw : ‖w‖ < 1)
    {φ : ι → UnitAddCircle → E} (hφ : ∀ i ∈ s, Integrable (φ i) mT) :
    poissonInt (fun x => ∑ i ∈ s, φ i x) w = ∑ i ∈ s, poissonInt (φ i) w := by
  simp only [poissonInt, Finset.smul_sum]
  exact integral_finsetSum s fun i hi => integrable_poissonKernel_smul hw (hφ i hi)

/-- The Poisson integral of a constant is the constant. -/
theorem poissonInt_const [CompleteSpace E] {w : ℂ} (hw : ‖w‖ < 1) (c : E) :
    poissonInt (fun _ : UnitAddCircle => c) w = c := by
  rw [poissonInt, integral_smul_const, integral_poissonKernel_circ hw, one_smul]

/-- The Poisson integral commutes with continuous linear maps. -/
theorem poissonInt_comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
    [CompleteSpace F] {w : ℂ} (hw : ‖w‖ < 1) (L : E →L[ℝ] F) {φ : UnitAddCircle → E}
    (hφ : Integrable φ mT) : poissonInt (fun x => L (φ x)) w = L (poissonInt φ w) := by
  rw [poissonInt, poissonInt, ← L.integral_comp_comm (integrable_poissonKernel_smul hw hφ)]
  simp only [map_smul]

/-! ### Monotonicity and the norm bound -/

theorem poissonInt_nonneg {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → ℝ} (h : 0 ≤ᵐ[mT] φ) :
    0 ≤ poissonInt φ w :=
  integral_nonneg_of_ae (h.mono fun x hx => smul_nonneg (poissonKernel_circ_nonneg hw x) hx)

theorem poissonInt_mono_ae {w : ℂ} (hw : ‖w‖ < 1) {φ ψ : UnitAddCircle → ℝ}
    (hφ : Integrable φ mT) (hψ : Integrable ψ mT) (h : φ ≤ᵐ[mT] ψ) :
    poissonInt φ w ≤ poissonInt ψ w :=
  integral_mono_ae (integrable_poissonKernel_smul hw hφ) (integrable_poissonKernel_smul hw hψ)
    (h.mono fun x hx => smul_le_smul_of_nonneg_left hx (poissonKernel_circ_nonneg hw x))

theorem poissonInt_mono {w : ℂ} (hw : ‖w‖ < 1) {φ ψ : UnitAddCircle → ℝ}
    (hφ : Integrable φ mT) (hψ : Integrable ψ mT) (h : ∀ x, φ x ≤ ψ x) :
    poissonInt φ w ≤ poissonInt ψ w :=
  poissonInt_mono_ae hw hφ hψ (ae_of_all _ h)

/-- If `φ ≤ C` almost everywhere then `P[φ] ≤ C`. -/
theorem poissonInt_le_const {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → ℝ} {C : ℝ}
    (hφ : Integrable φ mT) (h : ∀ᵐ x ∂mT, φ x ≤ C) : poissonInt φ w ≤ C := by
  have h1 := poissonInt_mono_ae hw hφ (integrable_const C) h
  rwa [poissonInt_const hw] at h1

/-- If `C ≤ φ` almost everywhere then `C ≤ P[φ]`. -/
theorem const_le_poissonInt {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → ℝ} {C : ℝ}
    (hφ : Integrable φ mT) (h : ∀ᵐ x ∂mT, C ≤ φ x) : C ≤ poissonInt φ w := by
  have h1 := poissonInt_mono_ae hw (integrable_const C) hφ h
  rwa [poissonInt_const hw] at h1

/-- `‖P[φ](w)‖ ≤ P[‖φ‖](w)`. -/
theorem norm_poissonInt_le {w : ℂ} (hw : ‖w‖ < 1) (φ : UnitAddCircle → E) :
    ‖poissonInt φ w‖ ≤ poissonInt (fun x => ‖φ x‖) w := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [norm_smul, Real.norm_of_nonneg (poissonKernel_circ_nonneg hw x), smul_eq_mul]

end StrongCarleson
