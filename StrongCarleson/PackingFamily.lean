module

public import StrongCarleson.FourierVecEvolution
public import StrongCarleson.PackingDefs

/-!
# The family (6.1) and its variances under harmonic measure

Section 6.1 of the manuscript, the setting of Lemma 6.2 (Fourier splitting).

* `famV α V₀ j` is the family `V_j` of (6.1) with initial vector `V₀ ∈ L²(𝕋; ℓ²)`;
* `varP z W = P[‖W‖²](z) - ‖P[W](z)‖²` is the variance under the harmonic measure `ω_z`;
* `gV`, `fV`, `tV` are the three functions `𝗀`, `𝖿_j`, `𝗍_j` of Lemma 6.2;
* `sqP z hz` is the multiplication by `√P_z`; it realises `L²(ω_z; ℓ²)` inside `L²(𝕋; ℓ²)`:
  `⟪sqP f, sqP g⟫ = P[⟪f, g⟫](z)` (`inner_sqP`);
* `poissonInt_norm_sq_eq`: `P[‖V‖²](z) = Var_z(V⁺) + Var_z(V⁻) + ‖P[V](z)‖²`;
* `tV_sub_fV`: formula (6.2), `𝗍_j - 𝖿_j = ‖P[V_j]‖²`;
* `fV_nonneg`, `fV_le_tV`, `tV_le_gV`: the pointwise bounds `0 ≤ 𝖿_j ≤ 𝗍_j ≤ 𝗀`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate Metric
open scoped InnerProductSpace

namespace StrongCarleson

/-! ### Definitions -/

/-- The family (6.1) with initial vector `V₀`. -/
def famV (α : ℕ → ℂ) (V₀ : H0) : ℕ → H0
  | 0 => V₀
  | j + 1 => evoStep (starRingEnd ℂ (α j)) (famV α V₀ j)

/-- The variance under harmonic measure. -/
def varP (z : ℂ) (W : H0) : ℝ := poissonInt (fun x => ‖W x‖ ^ 2) z - ‖poissonL z W‖ ^ 2

/-- The function `𝗀 = P[‖V_j‖²]` of Lemma 6.2 (it does not depend on `j`). -/
def gV (V₀ : H0) (z : ℂ) : ℝ := poissonInt (fun x => ‖V₀ x‖ ^ 2) z

/-- The function `𝖿_j = Var_z(V_j⁺)` of Lemma 6.2. -/
def fV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (z : ℂ) : ℝ := varP z (posPart (famV α V₀ j))

/-- The function `𝗍_j = 𝗀 - Var_z(V_j⁻)` of Lemma 6.2. -/
def tV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (z : ℂ) : ℝ := gV V₀ z - varP z (negPart (famV α V₀ j))

variable {z : ℂ}

/-! ### The family -/

@[simp] theorem famV_zero (α : ℕ → ℂ) (V₀ : H0) : famV α V₀ 0 = V₀ := rfl

theorem famV_succ (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) :
    famV α V₀ (j + 1) = evoStep (conj (α j)) (famV α V₀ j) := rfl

/-- The families (6.1) form a linear space: additivity in the initial vector. -/
theorem famV_add (α : ℕ → ℂ) (V W : H0) (j : ℕ) :
    famV α (V + W) j = famV α V j + famV α W j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [famV_succ, famV_succ, famV_succ, ih, map_add]

/-- The families (6.1) form a linear space: homogeneity in the initial vector. -/
theorem famV_smul (α : ℕ → ℂ) (t : ℂ) (V : H0) (j : ℕ) : famV α (t • V) j = t • famV α V j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [famV_succ, famV_succ, ih, map_smul]

/-- A scalar cutoff commutes with the operators in (6.1). -/
theorem famV_mulL (α : ℕ → ℂ) {φ : UnitAddCircle → ℝ} {C : ℝ} (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) (V₀ : H0) (j : ℕ) :
    famV α (mulL φ hφ C hC V₀) j = mulL φ hφ C hC (famV α V₀ j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [famV_succ, famV_succ, ih, evoStep_mulL]

/-- The operators in (6.1) are unitary on the circle: `‖V_j(ζ)‖` does not depend on `j`. -/
theorem norm_famV_ae (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) : ∀ᵐ x ∂mT, ‖famV α V₀ j x‖ = ‖V₀ x‖ := by
  induction j with
  | zero => exact Filter.Eventually.of_forall fun x => rfl
  | succ j ih =>
    filter_upwards [ih, norm_evoStep_ae (conj (α j)) (famV α V₀ j)] with x h1 h2
    rw [famV_succ, h2, h1]

theorem norm_famV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) : ‖famV α V₀ j‖ = ‖V₀‖ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [famV_succ, LinearIsometry.norm_map, ih]

/-- `𝗀 = P[‖V_j‖²]` for every `j`. -/
theorem poissonInt_norm_sq_famV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (z : ℂ) :
    poissonInt (fun x => ‖famV α V₀ j x‖ ^ 2) z = gV V₀ z := by
  refine poissonInt_congr_ae ?_ z
  filter_upwards [norm_famV_ae α V₀ j] with x hx
  rw [hx]

/-! ### Multiplication by `√P_z` -/

/-- The square root of the Poisson kernel at a boundary point. -/
def sqrtP (z : ℂ) (x : UnitAddCircle) : ℝ := Real.sqrt (poissonKernel 0 z (circ x))

theorem measurable_sqrtP (z : ℂ) : Measurable (sqrtP z) :=
  (measurable_poissonKernel_circ' z).sqrt

theorem measurable_inv_sqrtP (z : ℂ) : Measurable fun x => (sqrtP z x)⁻¹ :=
  (measurable_sqrtP z).inv

theorem sqrtP_pos (hz : ‖z‖ < 1) (x : UnitAddCircle) : 0 < sqrtP z x :=
  Real.sqrt_pos.2 (poissonKernel_circ_pos hz x)

theorem sqrtP_sq (hz : ‖z‖ < 1) (x : UnitAddCircle) :
    sqrtP z x ^ 2 = poissonKernel 0 z (circ x) :=
  Real.sq_sqrt (poissonKernel_circ_nonneg hz x)

theorem abs_sqrtP_le (hz : ‖z‖ < 1) (x : UnitAddCircle) :
    |sqrtP z x| ≤ Real.sqrt ((1 + ‖z‖) / (1 - ‖z‖)) := by
  rw [sqrtP, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (poissonKernel_circ_le hz x)

theorem abs_inv_sqrtP_le (hz : ‖z‖ < 1) (x : UnitAddCircle) :
    |(sqrtP z x)⁻¹| ≤ Real.sqrt ((1 + ‖z‖) / (1 - ‖z‖)) := by
  rw [sqrtP, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), ← Real.sqrt_inv]
  refine Real.sqrt_le_sqrt ?_
  have h1 : 0 < (1 - ‖z‖) / (1 + ‖z‖) := div_pos (by linarith) (by positivity)
  have h2 := inv_anti₀ h1 (le_poissonKernel_circ hz x)
  rwa [inv_div] at h2

/-- Multiplication by `√P_z`: an isometry of `L²(ω_z; ℓ²)` onto `L²(𝕋; ℓ²)`. -/
def sqP (z : ℂ) (hz : ‖z‖ < 1) : H0 →L[ℂ] H0 :=
  mulL (sqrtP z) (measurable_sqrtP z) (Real.sqrt ((1 + ‖z‖) / (1 - ‖z‖))) (abs_sqrtP_le hz)

/-- Division by `√P_z`, the inverse of `sqP z hz`. -/
def isqP (z : ℂ) (hz : ‖z‖ < 1) : H0 →L[ℂ] H0 :=
  mulL (fun x => (sqrtP z x)⁻¹) (measurable_inv_sqrtP z) (Real.sqrt ((1 + ‖z‖) / (1 - ‖z‖)))
    (abs_inv_sqrtP_le hz)

theorem sqP_ae (hz : ‖z‖ < 1) (h : H0) :
    sqP z hz h =ᵐ[mT] fun x => (sqrtP z x : ℂ) • h x :=
  mulL_ae _ _ h

theorem isqP_ae (hz : ‖z‖ < 1) (h : H0) :
    isqP z hz h =ᵐ[mT] fun x => ((sqrtP z x)⁻¹ : ℝ) • h x := by
  filter_upwards [mulL_ae (measurable_inv_sqrtP z) (abs_inv_sqrtP_le hz) h] with x hx
  rw [isqP, hx, L2_real_smul]

theorem isqP_sqP (hz : ‖z‖ < 1) (h : H0) : isqP z hz (sqP z hz h) = h := by
  apply Lp.ext
  filter_upwards [isqP_ae hz (sqP z hz h), sqP_ae hz h] with x h1 h2
  rw [h1, h2, L2_real_smul, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (sqrtP_pos hz x).ne', Complex.ofReal_one, one_smul]

theorem sqP_isqP (hz : ‖z‖ < 1) (h : H0) : sqP z hz (isqP z hz h) = h := by
  apply Lp.ext
  filter_upwards [sqP_ae hz (isqP z hz h), isqP_ae hz h] with x h1 h2
  rw [h1, h2, L2_real_smul, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (sqrtP_pos hz x).ne', Complex.ofReal_one, one_smul]

/-- The evolution step commutes with the multiplication by `√P_z`. -/
theorem evoStep_sqP (hz : ‖z‖ < 1) (a : ℂ) (h : H0) :
    evoStep a (sqP z hz h) = sqP z hz (evoStep a h) :=
  evoStep_mulL a _ _ h

theorem evoStep_isqP (hz : ‖z‖ < 1) (a : ℂ) (h : H0) :
    evoStep a (isqP z hz h) = isqP z hz (evoStep a h) :=
  evoStep_mulL a _ _ h

/-- The scalar product of `L²(ω_z; ℓ²)`: `⟪√P_z f, √P_z g⟫ = P[⟪f, g⟫](z)`. -/
theorem inner_sqP (hz : ‖z‖ < 1) (f g : H0) :
    ⟪sqP z hz f, sqP z hz g⟫_ℂ = poissonInt (fun x => ⟪f x, g x⟫_ℂ) z := by
  rw [H0_inner, poissonInt]
  refine integral_congr_ae ?_
  filter_upwards [sqP_ae hz f, sqP_ae hz g] with x h1 h2
  rw [h1, h2, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, ← sq, sqrtP_sq hz, Complex.real_smul]

/-- The norm of `L²(ω_z; ℓ²)`: `‖√P_z f‖² = P[‖f‖²](z)`. -/
theorem norm_sqP_sq (hz : ‖z‖ < 1) (f : H0) :
    ‖sqP z hz f‖ ^ 2 = poissonInt (fun x => ‖f x‖ ^ 2) z := by
  rw [sqP, norm_mulL_sq, poissonInt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [sqrtP_sq hz, smul_eq_mul]

/-- The Poisson integral of a constant vector. -/
theorem poissonL_const (hz : ‖z‖ < 1) (c : L2) : poissonL z (monoVec 0 c) = c := by
  simpa using poissonL_monoVec_of_nonneg hz (le_refl (0 : ℤ)) c

/-- The scalar product with a constant vector in `L²(ω_z; ℓ²)`. -/
theorem inner_sqP_const (hz : ‖z‖ < 1) (c : L2) (g : H0) :
    ⟪sqP z hz (monoVec 0 c), sqP z hz g⟫_ℂ = ⟪c, poissonL z g⟫_ℂ := by
  rw [inner_sqP, ← poissonInt_inner_const hz]
  refine poissonInt_congr_ae ?_ z
  filter_upwards [monoVec_ae 0 c] with x hx
  rw [hx, zpow_zero, one_smul]

/-- The key identity of Section 6.1 in `L²(ω_z; ℓ²)`: for `k ∈ ℬ` and `h ∈ 𝒜` the scalar
product is the scalar product of the values at `z`. -/
theorem inner_sqP_of_mem (hz : ‖z‖ < 1) {k h : H0} (hk : k ∈ Bsub) (hh : h ∈ Asub) :
    ⟪sqP z hz k, sqP z hz h⟫_ℂ = ⟪poissonL z k, poissonL z h⟫_ℂ := by
  rw [inner_sqP, poissonInt_inner_eq hz hk hh]

theorem norm_sqP_const (hz : ‖z‖ < 1) (c : L2) : ‖sqP z hz (monoVec 0 c)‖ = ‖c‖ := by
  have h := inner_sqP_const hz c (monoVec 0 c)
  rw [poissonL_const hz, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h)

/-- The centred function has squared norm `Var_z(W)` in `L²(ω_z; ℓ²)`. -/
theorem norm_sqP_sub_const_sq (hz : ‖z‖ < 1) (W : H0) :
    ‖sqP z hz (W - monoVec 0 (poissonL z W))‖ ^ 2 = varP z W := by
  rw [map_sub, @norm_sub_sq ℂ, norm_sqP_sq, norm_sqP_const hz, ← inner_conj_symm,
    inner_sqP_const, RCLike.conj_re, inner_self_eq_norm_sq (𝕜 := ℂ), varP]
  ring

/-! ### Variances -/

theorem varP_nonneg (hz : ‖z‖ < 1) (W : H0) : 0 ≤ varP z W :=
  sub_nonneg.2 (norm_poissonL_sq_le hz W)

theorem gV_nonneg (hz : ‖z‖ < 1) (V₀ : H0) : 0 ≤ gV V₀ z :=
  poissonInt_nonneg hz (Filter.Eventually.of_forall fun _ => sq_nonneg _)

/-- The orthogonal decomposition `V = (V⁺ - P[V⁺](z)) + P[V](z) + (V⁻ - P[V⁻](z))` in
`L²(ω_z; ℓ²)`, in terms of the squared norms. -/
theorem poissonInt_norm_sq_eq (hz : ‖z‖ < 1) (V : H0) :
    poissonInt (fun x => ‖V x‖ ^ 2) z =
      varP z (posPart V) + varP z (negPart V) + ‖poissonL z V‖ ^ 2 := by
  have h1 : ‖sqP z hz V‖ ^ 2 = ‖sqP z hz (negPart V)‖ ^ 2 +
      2 * RCLike.re ⟪sqP z hz (negPart V), sqP z hz (posPart V)⟫_ℂ +
      ‖sqP z hz (posPart V)‖ ^ 2 := by
    rw [← @norm_add_sq ℂ, ← map_add, add_comm (negPart V), posPart_add_negPart]
  have h2 : ‖poissonL z V‖ ^ 2 = ‖poissonL z (negPart V)‖ ^ 2 +
      2 * RCLike.re ⟪poissonL z (negPart V), poissonL z (posPart V)⟫_ℂ +
      ‖poissonL z (posPart V)‖ ^ 2 := by
    rw [← @norm_add_sq ℂ, ← map_add, add_comm (negPart V), posPart_add_negPart]
  rw [inner_sqP_of_mem hz (negPart_mem V) (Aplus_le_Asub (posPart_mem V)), norm_sqP_sq,
    norm_sqP_sq, norm_sqP_sq] at h1
  rw [varP, varP]
  linarith

/-- Formula (6.2): `𝗍_j - 𝖿_j = ‖P[V_j]‖²`. -/
theorem tV_sub_fV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hz : ‖z‖ < 1) :
    tV α V₀ j z - fV α V₀ j z = ‖poissonL z (famV α V₀ j)‖ ^ 2 := by
  have h := poissonInt_norm_sq_eq hz (famV α V₀ j)
  rw [poissonInt_norm_sq_famV] at h
  rw [tV, fV]
  linarith

theorem fV_nonneg (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hz : ‖z‖ < 1) : 0 ≤ fV α V₀ j z :=
  varP_nonneg hz _

theorem fV_le_tV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hz : ‖z‖ < 1) : fV α V₀ j z ≤ tV α V₀ j z := by
  have h := tV_sub_fV α V₀ j hz
  nlinarith [sq_nonneg ‖poissonL z (famV α V₀ j)‖]

theorem tV_le_gV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hz : ‖z‖ < 1) : tV α V₀ j z ≤ gV V₀ z :=
  sub_le_self _ (varP_nonneg hz _)

/-! ### Continuity -/

theorem continuousOn_gV (V₀ : H0) : ContinuousOn (gV V₀) (ball 0 1) :=
  continuousOn_poissonInt _

theorem continuousOn_varP (W : H0) : ContinuousOn (fun z => varP z W) (ball 0 1) := by
  have h : ContinuousOn
      (fun z => poissonInt (fun x => ‖W x‖ ^ 2) z - ‖poissonInt (⇑W) z‖ ^ 2) (ball 0 1) :=
    (continuousOn_poissonInt _).sub ((continuousOn_poissonInt _).norm.pow 2)
  refine h.congr fun z hz => ?_
  rw [varP, poissonL_apply (mem_ball_zero_iff.mp hz)]

theorem continuousOn_fV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) : ContinuousOn (fV α V₀ j) (ball 0 1) :=
  continuousOn_varP _

theorem continuousOn_tV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) : ContinuousOn (tV α V₀ j) (ball 0 1) :=
  (continuousOn_gV V₀).sub (continuousOn_varP _)

end StrongCarleson
