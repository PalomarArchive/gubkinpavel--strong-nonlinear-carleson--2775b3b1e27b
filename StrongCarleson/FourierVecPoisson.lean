module

public import StrongCarleson.FourierVecUnique

/-!
# The Poisson integral on `L²(𝕋; ℓ²)`

Preparation for Lemma 6.2 of the manuscript (Section 6.1, "Projections at a fixed point").

* `mulP z hz` is the multiplication by the Poisson kernel `P_z`, `‖z‖ < 1`;
* `poissonL z : H0 →L[ℂ] L2` is the Poisson integral `h ↦ P[h](z)` (`poissonL_apply`);
* `poissonL_monoVec_of_nonneg`, `poissonL_monoVec_of_nonpos`: `P[ζ^n c](z) = z^n c` for
  `n ≥ 0` and `conj z ^ (-n) c` for `n ≤ 0`;
* `poissonInt_inner_eq`: the key identity `P[⟨h, k⟩](z) = ⟨P[h](z), P[k](z)⟩` for `h ∈ 𝒜`,
  `k ∈ ℬ`, in Mathlib's convention `P[⟪k, h⟫](z) = ⟪P[k](z), P[h](z)⟫`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate Metric
open scoped InnerProductSpace

namespace StrongCarleson

variable {z : ℂ}

/-! ### Scalar Poisson integrals of monomials -/

theorem measurable_poissonKernel_circ' (z : ℂ) :
    Measurable fun x : UnitAddCircle => poissonKernel 0 z (circ x) := by
  simp only [poissonKernel_circ]
  exact measurable_const.div ((continuous_circ.sub continuous_const).norm.pow 2).measurable

/-- `P[ζ^n](z) = z^n` for `n ≥ 0`. -/
theorem poissonInt_circ_pow (hz : ‖z‖ < 1) (n : ℕ) :
    poissonInt (fun x => (circ x) ^ n) z = z ^ n :=
  poissonInt_harmonic (f := fun w : ℂ => w ^ n)
    (fun _ _ => ((analyticAt_id (𝕜 := ℂ)).pow n).harmonicAt) hz

theorem integrable_circ_pow (n : ℕ) : Integrable (fun x : UnitAddCircle => (circ x) ^ n) mT :=
  integrable_of_continuous (continuous_circ.pow n)

/-- `P[ζ^(-n)](z) = conj z ^ n` for `n ≥ 0`. -/
theorem poissonInt_circ_zpow_neg (hz : ‖z‖ < 1) (n : ℕ) :
    poissonInt (fun x => (circ x) ^ (-(n : ℤ))) z = conj z ^ n := by
  have h1 := poissonInt_comp_clm hz (Complex.conjCLE : ℂ →L[ℝ] ℂ) (integrable_circ_pow n)
  rw [poissonInt_circ_pow hz] at h1
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_pow] at h1
  rw [← h1]
  congr 1
  funext x
  rw [← conj_circ_zpow, zpow_natCast, map_pow]

/-- Poisson integrals with real and complex kernel weights coincide. -/
theorem integral_ofReal_poissonKernel_mul (g : UnitAddCircle → ℂ) (z : ℂ) :
    ∫ x, (poissonKernel 0 z (circ x) : ℂ) * g x ∂mT = poissonInt g z := by
  simp only [poissonInt, Complex.real_smul]

theorem poissonInt_smul_const (hz : ‖z‖ < 1) {g : UnitAddCircle → ℂ} (hg : Integrable g mT)
    (c : L2) : poissonInt (fun x => g x • c) z = poissonInt g z • c :=
  poissonInt_comp_clm hz ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ) hg

/-! ### The Poisson integral as an operator -/

/-- Multiplication by the Poisson kernel `P_z` on `L²(𝕋; ℓ²)`. -/
def mulP (z : ℂ) (hz : ‖z‖ < 1) : H0 →L[ℂ] H0 :=
  mulL (fun x => poissonKernel 0 z (circ x)) (measurable_poissonKernel_circ' z)
    ((1 + ‖z‖) / (1 - ‖z‖)) (abs_poissonKernel_circ_le hz)

theorem mulP_ae (hz : ‖z‖ < 1) (h : H0) :
    mulP z hz h =ᵐ[mT] fun x => (poissonKernel 0 z (circ x) : ℂ) • h x :=
  mulL_ae _ _ h

/-- The Poisson integral `h ↦ P[h](z)` on `L²(𝕋; ℓ²)`; it is `0` for `‖z‖ ≥ 1`. -/
def poissonL (z : ℂ) : H0 →L[ℂ] L2 :=
  if hz : ‖z‖ < 1 then (vecCoeff 0).comp (mulP z hz) else 0

theorem poissonL_apply (hz : ‖z‖ < 1) (h : H0) : poissonL z h = poissonInt (⇑h) z := by
  rw [poissonL, dite_eq_left hz, ContinuousLinearMap.comp_apply, vecCoeff_eq_integral, poissonInt]
  refine integral_congr_ae ?_
  filter_upwards [mulP_ae hz h] with x hx
  rw [hx, neg_zero, zpow_zero, one_smul, L2_real_smul]

/-- `P[⟪c, h⟫](z) = ⟪c, P[h](z)⟫` for every `h` and every constant vector `c`. -/
theorem poissonInt_inner_const (hz : ‖z‖ < 1) (c : L2) (h : H0) :
    poissonInt (fun x => ⟪c, h x⟫_ℂ) z = ⟪c, poissonL z h⟫_ℂ := by
  rw [poissonL_apply hz]
  exact poissonInt_comp_clm hz ((innerSL ℂ c).restrictScalars ℝ) (H0_integrable h)

/-- The same with the complex kernel weight under the integral. -/
theorem integral_poissonKernel_smul_inner_const (hz : ‖z‖ < 1) (c : L2) (h : H0) :
    ∫ x, (poissonKernel 0 z (circ x) : ℂ) • ⟪c, h x⟫_ℂ ∂mT = ⟪c, poissonL z h⟫_ℂ := by
  rw [← poissonInt_inner_const hz]
  exact integral_ofReal_poissonKernel_mul _ z

/-- Coordinates of the Poisson integral. -/
theorem poissonL_coord (hz : ‖z‖ < 1) (h : H0) (l : ℕ) :
    (poissonL z h) l = poissonInt (fun x => (h x) l) z := by
  have h1 := poissonInt_comp_clm hz ((coordL l).restrictScalars ℝ) (H0_integrable h)
  simp only [ContinuousLinearMap.coe_restrictScalars', coordL_apply] at h1
  rw [poissonL_apply hz, h1]

/-- Jensen: `‖P[h](z)‖² ≤ P[‖h‖²](z)`. -/
theorem norm_poissonL_sq_le (hz : ‖z‖ < 1) (h : H0) :
    ‖poissonL z h‖ ^ 2 ≤ poissonInt (fun x => ‖h x‖ ^ 2) z := by
  rw [poissonL_apply hz]
  exact norm_poissonInt_sq_le hz (Lp.memLp h)

/-- `P[‖h‖²](z) ≤ (1 + |z|) / (1 - |z|) ‖h‖²`. -/
theorem poissonInt_norm_sq_le (hz : ‖z‖ < 1) (h : H0) :
    poissonInt (fun x => ‖h x‖ ^ 2) z ≤ (1 + ‖z‖) / (1 - ‖z‖) * ‖h‖ ^ 2 := by
  rw [H0_norm_sq, ← integral_const_mul, poissonInt]
  refine integral_mono (integrable_poissonKernel_smul hz (H0_integrable_norm_sq h))
    ((H0_integrable_norm_sq h).const_mul _) fun x => ?_
  exact mul_le_mul_of_nonneg_right (poissonKernel_circ_le hz x) (sq_nonneg _)

theorem norm_poissonL_sq_le_mul (hz : ‖z‖ < 1) (h : H0) :
    ‖poissonL z h‖ ^ 2 ≤ (1 + ‖z‖) / (1 - ‖z‖) * ‖h‖ ^ 2 :=
  (norm_poissonL_sq_le hz h).trans (poissonInt_norm_sq_le hz h)

/-! ### Monomials -/

theorem poissonL_monoVec_natCast (hz : ‖z‖ < 1) (n : ℕ) (c : L2) :
    poissonL z (monoVec n c) = z ^ n • c := by
  rw [poissonL_apply hz, poissonInt_congr_ae (monoVec_ae n c)]
  simp only [zpow_natCast]
  rw [poissonInt_smul_const hz (integrable_circ_pow n), poissonInt_circ_pow hz]

theorem poissonL_monoVec_neg_natCast (hz : ‖z‖ < 1) (n : ℕ) (c : L2) :
    poissonL z (monoVec (-(n : ℤ)) c) = conj z ^ n • c := by
  rw [poissonL_apply hz, poissonInt_congr_ae (monoVec_ae (-(n : ℤ)) c),
    poissonInt_smul_const hz (integrable_of_continuous (continuous_circ_zpow _)),
    poissonInt_circ_zpow_neg hz]

/-- `P[ζ^n c](z) = z^n c` for `n ≥ 0`. -/
theorem poissonL_monoVec_of_nonneg (hz : ‖z‖ < 1) {n : ℤ} (hn : 0 ≤ n) (c : L2) :
    poissonL z (monoVec n c) = z ^ n • c := by
  lift n to ℕ using hn
  rw [poissonL_monoVec_natCast hz, zpow_natCast]

/-- `P[ζ^n c](z) = conj z ^ (-n) c` for `n ≤ 0`. -/
theorem poissonL_monoVec_of_nonpos (hz : ‖z‖ < 1) {n : ℤ} (hn : n ≤ 0) (c : L2) :
    poissonL z (monoVec n c) = conj z ^ (-n) • c := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [poissonL_monoVec_neg_natCast hz, neg_neg, zpow_natCast]

/-! ### The key identity -/

/-- The operator `P_z · − P[·](z)^* P[·](z)`; the key identity says that the corresponding
sesquilinear form vanishes on `ℬ × 𝒜`. -/
def poissonDefect (z : ℂ) (hz : ‖z‖ < 1) : H0 →L[ℂ] H0 :=
  mulP z hz - (ContinuousLinearMap.adjoint (poissonL z)).comp (poissonL z)

theorem inner_poissonDefect (hz : ‖z‖ < 1) (f g : H0) :
    ⟪poissonDefect z hz f, g⟫_ℂ = ⟪mulP z hz f, g⟫_ℂ - ⟪poissonL z f, poissonL z g⟫_ℂ := by
  rw [poissonDefect, sub_apply, inner_sub_left,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

theorem inner_poissonDefect_symm (hz : ‖z‖ < 1) (f g : H0) :
    ⟪poissonDefect z hz f, g⟫_ℂ = conj ⟪poissonDefect z hz g, f⟫_ℂ := by
  rw [inner_poissonDefect, inner_poissonDefect, map_sub, inner_conj_symm, inner_conj_symm, mulP,
    inner_mulL_comm]

/-- `⟪P_z k, h⟫ = P[⟪k, h⟫](z)`. -/
theorem inner_mulP (hz : ‖z‖ < 1) (k h : H0) :
    ⟪mulP z hz k, h⟫_ℂ = poissonInt (fun x => ⟪k x, h x⟫_ℂ) z := by
  rw [mulP, inner_mulL_left, integral_ofReal_poissonKernel_mul]

/-- The key identity on monomials. -/
theorem inner_poissonDefect_monoVec (hz : ‖z‖ < 1) (m n : ℕ) (d c : L2) :
    ⟪poissonDefect z hz (monoVec (-(m : ℤ)) d), monoVec n c⟫_ℂ = 0 := by
  have h1 : poissonInt (fun x => ⟪monoVec (-(m : ℤ)) d x, monoVec n c x⟫_ℂ) z =
      poissonInt (fun x => ⟪d, c⟫_ℂ • (circ x) ^ (m + n)) z := by
    refine poissonInt_congr_ae ?_ z
    filter_upwards [monoVec_ae (-(m : ℤ)) d, monoVec_ae n c] with x h2 h3
    rw [h2, h3, inner_smul_left, inner_smul_right, conj_circ_zpow, neg_neg, zpow_natCast,
      zpow_natCast, smul_eq_mul, pow_add]
    ring
  rw [inner_poissonDefect, inner_mulP, h1, poissonInt_smul, poissonInt_circ_pow hz,
    poissonL_monoVec_neg_natCast hz, poissonL_monoVec_natCast hz, inner_smul_left,
    inner_smul_right, map_pow, Complex.conj_conj, smul_eq_mul, pow_add]
  ring

/-- The key identity for `k ∈ ℬ` and a monomial of nonnegative frequency. -/
theorem inner_poissonDefect_monoVec_left (hz : ‖z‖ < 1) (n : ℕ) (c : L2) {k : H0}
    (hk : k ∈ Bsub) : ⟪poissonDefect z hz (monoVec n c), k⟫_ℂ = 0 := by
  refine inner_eq_zero_of_mem_specSub hk fun m hm => ?_
  obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = -(m' : ℤ) := ⟨(-m).toNat, by
    have := Set.mem_Iic.1 hm
    omega⟩
  refine ext_inner_left ℂ fun d => ?_
  rw [← inner_monoVec_left, inner_zero_right, ← inner_conj_symm, ← inner_poissonDefect_symm,
    inner_poissonDefect_monoVec]

/-- The key identity in operator form: the defect form vanishes on `ℬ × 𝒜`. -/
theorem inner_poissonDefect_eq_zero (hz : ‖z‖ < 1) {k h : H0} (hk : k ∈ Bsub) (hh : h ∈ Asub) :
    ⟪poissonDefect z hz k, h⟫_ℂ = 0 := by
  refine inner_eq_zero_of_mem_specSub hh fun n hn => ?_
  lift n to ℕ using Set.mem_Ici.1 hn
  refine ext_inner_left ℂ fun c => ?_
  rw [← inner_monoVec_left, inner_zero_right, ← inner_conj_symm, ← inner_poissonDefect_symm,
    inner_poissonDefect_monoVec_left hz n c hk]

/-- **Key identity** of Section 6.1: for `h ∈ 𝒜` and `k ∈ ℬ`,
`P[⟪k, h⟫](z) = ⟪P[k](z), P[h](z)⟫`. -/
theorem poissonInt_inner_eq (hz : ‖z‖ < 1) {k h : H0} (hk : k ∈ Bsub) (hh : h ∈ Asub) :
    poissonInt (fun x => ⟪k x, h x⟫_ℂ) z = ⟪poissonL z k, poissonL z h⟫_ℂ := by
  have h1 := inner_poissonDefect_eq_zero hz hk hh
  rw [inner_poissonDefect, inner_mulP, sub_eq_zero] at h1
  exact h1

/-- The key identity with the complex kernel weight under the integral. -/
theorem integral_poissonKernel_smul_inner (hz : ‖z‖ < 1) {k h : H0} (hk : k ∈ Bsub)
    (hh : h ∈ Asub) :
    ∫ x, (poissonKernel 0 z (circ x) : ℂ) • ⟪k x, h x⟫_ℂ ∂mT =
      ⟪poissonL z k, poissonL z h⟫_ℂ := by
  rw [← poissonInt_inner_eq hz hk hh]
  exact integral_ofReal_poissonKernel_mul _ z

end StrongCarleson
