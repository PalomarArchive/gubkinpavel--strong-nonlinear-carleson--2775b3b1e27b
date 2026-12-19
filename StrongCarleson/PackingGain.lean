module

public import StrongCarleson.PackingProj

/-!
# The variance formulas: gains of `𝖿_j` and `𝗍_j` under averaging

Lemma 6.2 (a) of the manuscript and the variance formulas used in Lemma 10.2 (paragraph
"Restricting the data"). For `‖z‖ < r < 1` and `W ∈ L²(𝕋; ℓ²)`

`Var_z(W) - ⨍_{|w| = r} Var_w(W) dω_z = ⨍_{|w| = r} ‖P[W](w) - P[W](z)‖² dω_z`,

where the averages are taken with the Poisson weights of the pole `z` (`gainVar_eq`). Hence the
gains

* `gainF α V₀ j r z = 𝖿_j(z) - ⨍ 𝖿_j dω_z` and
* `gainT α V₀ j r z = ⨍ 𝗍_j dω_z - 𝗍_j(z)`

are nonnegative (`gainF_nonneg`, `gainT_nonneg`: `𝖿_j` is superharmonic and `𝗍_j` is
subharmonic), bounded by `𝗀(z)` (`gainF_le_gV`, `gainT_le_gV`), and satisfy
`Q(V + W) ≤ 2 Q(V) + 2 Q(W)` (`gainF_add_le`, `gainT_add_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate Metric
open scoped InnerProductSpace

namespace StrongCarleson

variable {z : ℂ} {r : ℝ}

/-! ### Auxiliary facts -/

theorem norm_div_ofReal_lt_one (hz : ‖z‖ < r) : ‖z / (r : ℂ)‖ < 1 := by
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hz
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_lt_one hr0]
  exact hz

theorem norm_ofReal_mul_circ_lt_one (hr0 : 0 < r) (hr : r < 1) (x : UnitAddCircle) :
    ‖(r : ℂ) * circ x‖ < 1 := by
  rw [norm_mul_circ, abs_of_pos hr0]
  exact hr

theorem ofReal_mul_div_cancel (hz : ‖z‖ < r) : (r : ℂ) * (z / r) = z := by
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hz
  exact mul_div_cancel₀ z (by exact_mod_cast hr0.ne')

theorem continuous_poissonL_mul_circ (W : H0) (hr0 : 0 < r) (hr : r < 1) :
    Continuous fun x : UnitAddCircle => poissonL (r * circ x) W := by
  have h := continuous_poissonInt_mul_circ (⇑W) (r := r) (by rwa [abs_of_pos hr0])
  refine h.congr fun x => ?_
  rw [poissonL_apply (norm_ofReal_mul_circ_lt_one hr0 hr x)]

theorem continuous_varP_mul_circ (W : H0) (hr0 : 0 < r) (hr : r < 1) :
    Continuous fun x : UnitAddCircle => varP (r * circ x) W :=
  (continuousOn_varP W).comp_continuous (continuous_const.mul continuous_circ) fun x =>
    mem_ball_zero_iff.mpr (norm_ofReal_mul_circ_lt_one hr0 hr x)

theorem norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- The variance formula for a boundary function `T` with values in `ℓ²`:
`P[‖T - P[T](u)‖²](u) = P[‖T‖²](u) - ‖P[T](u)‖²`. -/
theorem poissonInt_norm_sub_sq {u : ℂ} (hu : ‖u‖ < 1) {T : UnitAddCircle → L2}
    (hT : Integrable T mT) (hT2 : Integrable (fun x => ‖T x‖ ^ 2) mT) :
    poissonInt (fun x => ‖T x - poissonInt T u‖ ^ 2) u =
      poissonInt (fun x => ‖T x‖ ^ 2) u - ‖poissonInt T u‖ ^ 2 := by
  set c : L2 := poissonInt T u with hc
  let L : L2 →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ c).restrictScalars ℝ)
  have hLv : ∀ v : L2, L v = RCLike.re ⟪c, v⟫_ℂ := fun v => rfl
  have hL : poissonInt (fun x => L (T x)) u = L c := poissonInt_comp_clm hu L hT
  have e : (fun x => ‖T x - c‖ ^ 2) = fun x => (‖T x‖ ^ 2 - 2 * L (T x)) + ‖c‖ ^ 2 := by
    funext x
    rw [@norm_sub_sq ℂ, ← inner_conj_symm, RCLike.conj_re, hLv]
  have i1 : Integrable (fun x => 2 * L (T x)) mT := (L.integrable_comp hT).const_mul 2
  have i2 : Integrable (fun x => ‖T x‖ ^ 2 - 2 * L (T x)) mT := hT2.sub i1
  have i3 : Integrable (fun _ : UnitAddCircle => ‖c‖ ^ 2) mT := integrable_const _
  rw [e, poissonInt_add hu i2 i3, poissonInt_sub hu hT2 i1, poissonInt_const_mul, hL,
    poissonInt_const hu, hLv, inner_self_eq_norm_sq (𝕜 := ℂ)]
  ring

/-! ### The gain of a variance -/

/-- The gain of the variance of `W` under averaging over the circle `|w| = r` with the
Poisson weights of the pole `z`. -/
def gainVar (W : H0) (r : ℝ) (z : ℂ) : ℝ :=
  varP z W - Real.circleAverage (poissonKernel 0 z • fun w => varP w W) 0 r

/-- The variance formula in terms of the Poisson integral over the unit circle. -/
theorem gainVar_eq_poissonInt (W : H0) (hr : r < 1) (hz : ‖z‖ < r) :
    gainVar W r z =
      poissonInt (fun x => ‖poissonL (r * circ x) W - poissonL z W‖ ^ 2) (z / r) := by
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hz
  have hu := norm_div_ofReal_lt_one hz
  have hin := norm_ofReal_mul_circ_lt_one hr0 hr
  have hTc := continuous_poissonL_mul_circ W hr0 hr
  have hc : poissonInt (fun x => poissonL (r * circ x) W) (z / r) = poissonL z W := by
    have h := poissonInt_poissonInt_mul_circ hr0 hr hu (H0_integrable W)
    rw [ofReal_mul_div_cancel hz, ← poissonL_apply (hz.trans hr)] at h
    rw [← h]
    congr 1
    funext x
    rw [poissonL_apply (hin x)]
  have hΦ := poissonInt_poissonInt_mul_circ hr0 hr hu (H0_integrable_norm_sq W)
  rw [ofReal_mul_div_cancel hz] at hΦ
  have hA : Real.circleAverage (poissonKernel 0 z • fun w => varP w W) 0 r =
      poissonInt (fun x => poissonInt (fun y => ‖W y‖ ^ 2) (r * circ x) -
        ‖poissonL (r * circ x) W‖ ^ 2) (z / r) := by
    rw [circleAverage_poissonKernel_smul hr0]
    rfl
  have i1 : Integrable
      (fun x : UnitAddCircle => poissonInt (fun y => ‖W y‖ ^ 2) (r * circ x)) mT :=
    integrable_of_continuous (continuous_poissonInt_mul_circ _ (by rwa [abs_of_pos hr0]))
  have i2 : Integrable (fun x : UnitAddCircle => ‖poissonL (r * circ x) W‖ ^ 2) mT :=
    integrable_of_continuous (hTc.norm.pow 2)
  rw [gainVar, hA, poissonInt_sub hu i1 i2, hΦ, ← hc,
    poissonInt_norm_sub_sq hu (integrable_of_continuous hTc) i2, varP, hc]
  ring

/-- **The variance formula**: the gain of `Var(W)` is the average of
`‖P[W](w) - P[W](z)‖²`. -/
theorem gainVar_eq (W : H0) (hr : r < 1) (hz : ‖z‖ < r) :
    gainVar W r z = Real.circleAverage
      (poissonKernel 0 z • fun w => ‖poissonL w W - poissonL z W‖ ^ 2) 0 r := by
  rw [gainVar_eq_poissonInt W hr hz, circleAverage_poissonKernel_smul ((norm_nonneg z).trans_lt hz)]

theorem gainVar_nonneg (W : H0) (hr : r < 1) (hz : ‖z‖ < r) : 0 ≤ gainVar W r z := by
  rw [gainVar_eq_poissonInt W hr hz]
  exact poissonInt_nonneg (norm_div_ofReal_lt_one hz)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)

theorem gainVar_le_varP (W : H0) (hr : r < 1) (hz : ‖z‖ < r) : gainVar W r z ≤ varP z W := by
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hz
  rw [gainVar, circleAverage_poissonKernel_smul hr0]
  exact sub_le_self _ (poissonInt_nonneg (norm_div_ofReal_lt_one hz)
    (Filter.Eventually.of_forall fun x => varP_nonneg (norm_ofReal_mul_circ_lt_one hr0 hr x) W))

/-- The gain of a variance is a quadratic form; this is the consequence that is used. -/
theorem gainVar_add_le (V W : H0) (hr : r < 1) (hz : ‖z‖ < r) :
    gainVar (V + W) r z ≤ 2 * gainVar V r z + 2 * gainVar W r z := by
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hz
  have hu := norm_div_ofReal_lt_one hz
  have hc : ∀ U : H0, Integrable
      (fun x : UnitAddCircle => ‖poissonL (r * circ x) U - poissonL z U‖ ^ 2) mT := fun U =>
    integrable_of_continuous
      (((continuous_poissonL_mul_circ U hr0 hr).sub continuous_const).norm.pow 2)
  have hV : Integrable
      (fun x : UnitAddCircle => 2 * ‖poissonL (r * circ x) V - poissonL z V‖ ^ 2) mT :=
    (hc V).const_mul 2
  have hW : Integrable
      (fun x : UnitAddCircle => 2 * ‖poissonL (r * circ x) W - poissonL z W‖ ^ 2) mT :=
    (hc W).const_mul 2
  rw [gainVar_eq_poissonInt _ hr hz, gainVar_eq_poissonInt _ hr hz, gainVar_eq_poissonInt _ hr hz,
    ← poissonInt_const_mul, ← poissonInt_const_mul, ← poissonInt_add hu hV hW]
  refine poissonInt_mono hu (hc (V + W)) (hV.add hW) fun x => ?_
  have e : poissonL (r * circ x) (V + W) - poissonL z (V + W) =
      (poissonL (r * circ x) V - poissonL z V) + (poissonL (r * circ x) W - poissonL z W) := by
    rw [map_add, map_add]
    abel
  rw [e]
  exact norm_add_sq_le_two_mul _ _

/-! ### The gains of `𝖿_j` and `𝗍_j` -/

/-- The gain `𝖿_j(z) - ⨍ 𝖿_j dω_z` of `𝖿_j` on the circle `|w| = r`. -/
def gainF (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (r : ℝ) (z : ℂ) : ℝ :=
  fV α V₀ j z - Real.circleAverage (poissonKernel 0 z • fV α V₀ j) 0 r

/-- The gain `⨍ 𝗍_j dω_z - 𝗍_j(z)` of `𝗍_j` on the circle `|w| = r`. -/
def gainT (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (r : ℝ) (z : ℂ) : ℝ :=
  Real.circleAverage (poissonKernel 0 z • tV α V₀ j) 0 r - tV α V₀ j z

theorem gainF_eq_gainVar (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (r : ℝ) (z : ℂ) :
    gainF α V₀ j r z = gainVar (posPart (famV α V₀ j)) r z := rfl

theorem gainT_eq_gainVar (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    gainT α V₀ j r z = gainVar (negPart (famV α V₀ j)) r z := by
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hz
  have hu := norm_div_ofReal_lt_one hz
  have h1 := circleAverage_poissonKernel_smul_poissonInt (fun x => ‖V₀ x‖ ^ 2) hr hz
  rw [circleAverage_poissonKernel_smul hr0] at h1
  have h2 : Real.circleAverage (poissonKernel 0 z • tV α V₀ j) 0 r =
      poissonInt (fun x => gV V₀ (r * circ x) - varP (r * circ x) (negPart (famV α V₀ j)))
        (z / r) := by
    rw [circleAverage_poissonKernel_smul hr0]
    rfl
  have h3 : Real.circleAverage
      (poissonKernel 0 z • fun w => varP w (negPart (famV α V₀ j))) 0 r =
      poissonInt (fun x => varP (r * circ x) (negPart (famV α V₀ j))) (z / r) :=
    circleAverage_poissonKernel_smul hr0 _ _
  have h4 : poissonInt (fun x : UnitAddCircle => gV V₀ (r * circ x)) (z / r) = gV V₀ z := h1
  have i1 : Integrable (fun x : UnitAddCircle => gV V₀ (r * circ x)) mT :=
    integrable_of_continuous (continuous_poissonInt_mul_circ _ (by rwa [abs_of_pos hr0]))
  have i2 : Integrable
      (fun x : UnitAddCircle => varP (r * circ x) (negPart (famV α V₀ j))) mT :=
    integrable_of_continuous (continuous_varP_mul_circ _ hr0 hr)
  rw [gainT, gainVar, h2, h3, poissonInt_sub hu i1 i2, h4, tV]
  ring

/-- **The variance formula for `𝖿_j`.** -/
theorem gainF_eq (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    gainF α V₀ j r z = Real.circleAverage (poissonKernel 0 z • fun w =>
      ‖poissonL w (posPart (famV α V₀ j)) - poissonL z (posPart (famV α V₀ j))‖ ^ 2) 0 r :=
  gainVar_eq _ hr hz

/-- **The variance formula for `𝗍_j`.** -/
theorem gainT_eq (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    gainT α V₀ j r z = Real.circleAverage (poissonKernel 0 z • fun w =>
      ‖poissonL w (negPart (famV α V₀ j)) - poissonL z (negPart (famV α V₀ j))‖ ^ 2) 0 r := by
  rw [gainT_eq_gainVar α V₀ j hr hz, gainVar_eq _ hr hz]

theorem gainF_nonneg (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    0 ≤ gainF α V₀ j r z :=
  gainVar_nonneg _ hr hz

theorem gainT_nonneg (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    0 ≤ gainT α V₀ j r z := by
  rw [gainT_eq_gainVar α V₀ j hr hz]
  exact gainVar_nonneg _ hr hz

theorem gainF_le_gV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    gainF α V₀ j r z ≤ gV V₀ z :=
  (gainVar_le_varP _ hr hz).trans
    ((fV_le_tV α V₀ j (hz.trans hr)).trans (tV_le_gV α V₀ j (hz.trans hr)))

theorem gainT_le_gV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    gainT α V₀ j r z ≤ gV V₀ z := by
  rw [gainT_eq_gainVar α V₀ j hr hz]
  have h1 := gainVar_le_varP (negPart (famV α V₀ j)) hr hz
  have h2 := fV_le_tV α V₀ j (hz.trans hr)
  have h3 := fV_nonneg α V₀ j (hz.trans hr)
  have h4 : tV α V₀ j z = gV V₀ z - varP z (negPart (famV α V₀ j)) := rfl
  linarith

theorem gainF_add_le (α : ℕ → ℂ) (V W : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    gainF α (V + W) j r z ≤ 2 * gainF α V j r z + 2 * gainF α W j r z := by
  rw [gainF_eq_gainVar, gainF_eq_gainVar, gainF_eq_gainVar, famV_add, posPart_add]
  exact gainVar_add_le _ _ hr hz

theorem gainT_add_le (α : ℕ → ℂ) (V W : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    gainT α (V + W) j r z ≤ 2 * gainT α V j r z + 2 * gainT α W j r z := by
  rw [gainT_eq_gainVar _ _ _ hr hz, gainT_eq_gainVar _ _ _ hr hz, gainT_eq_gainVar _ _ _ hr hz,
    famV_add, negPart_add]
  exact gainVar_add_le _ _ hr hz

/-! ### Property (a) -/

/-- Lemma 6.2 (a): `𝖿_j` is superharmonic. -/
theorem superMean_fV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) : SuperMean (fV α V₀ j) := by
  intro r w hr hw
  have hr0 : 0 < r := (norm_nonneg w).trans_lt hw
  have h := gainF_nonneg α V₀ j hr hw
  have e : Real.circleAverage (poissonKernel 0 w • fun z => -fV α V₀ j z) 0 r =
      -Real.circleAverage (poissonKernel 0 w • fV α V₀ j) 0 r := by
    rw [circleAverage_poissonKernel_smul hr0, circleAverage_poissonKernel_smul hr0,
      poissonInt_neg]
  rw [e]
  rw [gainF] at h
  linarith

/-- Lemma 6.2 (a): `𝗍_j` is subharmonic. -/
theorem subMean_tV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) : SubMean (tV α V₀ j) := by
  intro r w hr hw
  have h := gainT_nonneg α V₀ j hr hw
  rw [gainT] at h
  linarith

end StrongCarleson
