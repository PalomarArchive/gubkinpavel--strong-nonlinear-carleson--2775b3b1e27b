module

public import StrongCarleson.Lattice
public import StrongCarleson.LineNormalized

/-!
# Theorems 1.1 and 1.2: the supremum over all truncation intervals

The statements of `Challenge.lean` bound the supremum of `log |a_{[s,t)}|` over all `s < t`.
They follow from the estimates for the evolutions normalized at `0` (`latticeMaximalEstimate'`,
`lineMaximalEstimate'`) by Lemma 11.6 and the composition rule.

* `log_norm_mul_apply_le`: Lemma 11.6. If `A` and `B` preserve `J = diag(1, −1)` and
  `μ = max(|A₀₀|, |B₀₀|)`, then `|(AB)₀₀| ≤ 2μ² − 1 ≤ μ⁴`, so
  `log |(AB)₀₀| ≤ 4 max(log |A₀₀|, log |B₀₀|)`. Inverses preserve `J` and have the conjugate upper
  left entry, which covers `A⁻¹B` and `AB⁻¹`.
* Lattice: `G_{[s,u)} = G_{[t,u)} G_{[s,t)}` (`oscProd_comp`), the products preserve `J` on the
  circle (`oscProd_signJ`), and `log |a_{[s,t)}| ≤ 4 max(log |a_t|, log |a_s|)` for the evolution
  normalized at `0` (`log_oscProd_le`). Hence `latticeIntervalEstimate'` with the constant `4C`.
* Line: the solution normalized at `r`, multiplied on the right by the inverse of its value at
  `s`, is the solution normalized at `s` (`isScattering_rebase`). So the evolutions preserve `J`
  (`lineEvolution_signJ`), `G_{[s,t)} = G(t) G(s)⁻¹` for the evolution normalized at `0`, and
  `lineIntervalEstimate'` holds with `4` times the constant of `lineMaximalEstimate'`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace StrongCarleson

namespace TwoParam

open Sec13 TwoSided

/-! ### Matrices preserving `J` -/

theorem signJ_mul_signJ : signJ * signJ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [signJ, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem signJ_mul_signJ_mul (X : Matrix (Fin 2) (Fin 2) ℂ) :
    signJ * (signJ * X) = X := by
  rw [← Matrix.mul_assoc, signJ_mul_signJ, Matrix.one_mul]

theorem signJ_conjTranspose : signJᴴ = signJ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [signJ]

section J

variable {A B : Matrix (Fin 2) (Fin 2) ℂ}

theorem left_inv_of_signJ (hA : Aᴴ * signJ * A = signJ) : signJ * Aᴴ * signJ * A = 1 := by
  calc signJ * Aᴴ * signJ * A = signJ * (Aᴴ * signJ * A) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hA, signJ_mul_signJ]

theorem inv_eq_of_signJ (hA : Aᴴ * signJ * A = signJ) : A⁻¹ = signJ * Aᴴ * signJ :=
  Matrix.inv_eq_left_inv (left_inv_of_signJ hA)

theorem mul_inv_of_signJ (hA : Aᴴ * signJ * A = signJ) : A * A⁻¹ = 1 := by
  exact Matrix.mul_nonsing_inv A (Matrix.isUnit_det_of_left_inverse (left_inv_of_signJ hA))

theorem inv_mul_of_signJ (hA : Aᴴ * signJ * A = signJ) : A⁻¹ * A = 1 := by
  rw [inv_eq_of_signJ hA]
  exact left_inv_of_signJ hA

/-- The rows satisfy the same relation: `A J Aᴴ = J`. -/
theorem signJ_rows (hA : Aᴴ * signJ * A = signJ) : A * signJ * Aᴴ = signJ := by
  have h := mul_inv_of_signJ hA
  rw [inv_eq_of_signJ hA] at h
  calc A * signJ * Aᴴ = A * (signJ * Aᴴ * signJ) * signJ := by
        simp only [Matrix.mul_assoc, signJ_mul_signJ, Matrix.mul_one]
    _ = signJ := by rw [h, Matrix.one_mul]

theorem signJ_inv (hA : Aᴴ * signJ * A = signJ) : (A⁻¹)ᴴ * signJ * A⁻¹ = signJ := by
  rw [inv_eq_of_signJ hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    signJ_conjTranspose, Matrix.conjTranspose_conjTranspose]
  calc signJ * (A * signJ) * signJ * (signJ * Aᴴ * signJ)
      = signJ * (A * signJ * Aᴴ) * signJ := by simp only [Matrix.mul_assoc, signJ_mul_signJ_mul]
    _ = signJ := by rw [signJ_rows hA, Matrix.mul_assoc, signJ_mul_signJ, Matrix.mul_one]

theorem inv_apply_of_signJ (hA : Aᴴ * signJ * A = signJ) : A⁻¹ 0 0 = conj (A 0 0) := by
  rw [inv_eq_of_signJ hA]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [signJ, Matrix.conjTranspose_apply]

theorem norm_inv_apply_of_signJ (hA : Aᴴ * signJ * A = signJ) : ‖A⁻¹ 0 0‖ = ‖A 0 0‖ := by
  rw [inv_apply_of_signJ hA, RCLike.norm_conj]

/-- `|B₀₀|² − |B₁₀|² = 1`. -/
theorem col_rel (hB : Bᴴ * signJ * B = signJ) : ‖B 0 0‖ ^ 2 - ‖B 1 0‖ ^ 2 = 1 := by
  have e := congrFun (congrFun hB 0) 0
  simp [signJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at e
  rw [Complex.conj_mul', Complex.conj_mul'] at e
  exact_mod_cast e

/-- `|A₀₀|² − |A₀₁|² = 1`. -/
theorem row_rel (hA : Aᴴ * signJ * A = signJ) : ‖A 0 0‖ ^ 2 - ‖A 0 1‖ ^ 2 = 1 := by
  have e := congrFun (congrFun (signJ_rows hA) 0) 0
  simp [signJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at e
  rw [Complex.mul_conj', Complex.mul_conj'] at e
  exact_mod_cast e

/-- **Lemma 11.6.** If `A` and `B` preserve `J`, then
`log |(AB)₀₀| ≤ 4 max(log |A₀₀|, log |B₀₀|)`, from `|(AB)₀₀| ≤ 2μ² − 1 ≤ μ⁴`. -/
theorem log_norm_mul_apply_le (hA : Aᴴ * signJ * A = signJ) (hB : Bᴴ * signJ * B = signJ) :
    Real.log ‖(A * B) 0 0‖ ≤ 4 * max (Real.log ‖A 0 0‖) (Real.log ‖B 0 0‖) := by
  have hx := one_le_norm_entry_of_signJ hA
  have hy := one_le_norm_entry_of_signJ hB
  have hr := row_rel hA
  have hc := col_rel hB
  have hxm : ‖A 0 0‖ ≤ max ‖A 0 0‖ ‖B 0 0‖ := le_max_left _ _
  have hym : ‖B 0 0‖ ≤ max ‖A 0 0‖ ‖B 0 0‖ := le_max_right _ _
  have hm1 : 1 ≤ max ‖A 0 0‖ ‖B 0 0‖ := hx.trans hxm
  have he : (A * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : ‖A 0 1‖ ^ 2 ≤ max ‖A 0 0‖ ‖B 0 0‖ ^ 2 - 1 := by nlinarith
  have h2 : ‖B 1 0‖ ^ 2 ≤ max ‖A 0 0‖ ‖B 0 0‖ ^ 2 - 1 := by nlinarith
  have hK : 0 ≤ max ‖A 0 0‖ ‖B 0 0‖ ^ 2 - 1 := by nlinarith
  have hP : ‖A 0 1‖ * ‖B 1 0‖ ≤ max ‖A 0 0‖ ‖B 0 0‖ ^ 2 - 1 := by
    have hsq : (‖A 0 1‖ * ‖B 1 0‖) ^ 2 ≤ (max ‖A 0 0‖ ‖B 0 0‖ ^ 2 - 1) ^ 2 := by
      rw [mul_pow, sq (max ‖A 0 0‖ ‖B 0 0‖ ^ 2 - 1)]
      exact mul_le_mul h1 h2 (sq_nonneg _) hK
    nlinarith [mul_nonneg (norm_nonneg (A 0 1)) (norm_nonneg (B 1 0))]
  have hxy : ‖A 0 0‖ * ‖B 0 0‖ ≤ max ‖A 0 0‖ ‖B 0 0‖ ^ 2 := by
    rw [sq]; exact mul_le_mul hxm hym (by linarith) (by linarith)
  have hn : ‖(A * B) 0 0‖ ≤ max ‖A 0 0‖ ‖B 0 0‖ ^ 4 := by
    rw [he]
    calc ‖A 0 0 * B 0 0 + A 0 1 * B 1 0‖ ≤ ‖A 0 0‖ * ‖B 0 0‖ + ‖A 0 1‖ * ‖B 1 0‖ := by
          simpa only [norm_mul] using norm_add_le (A 0 0 * B 0 0) (A 0 1 * B 1 0)
      _ ≤ max ‖A 0 0‖ ‖B 0 0‖ ^ 4 := by
          nlinarith [sq_nonneg (max ‖A 0 0‖ ‖B 0 0‖ ^ 2 - 1)]
  have hlogm : Real.log (max ‖A 0 0‖ ‖B 0 0‖) ≤
      max (Real.log ‖A 0 0‖) (Real.log ‖B 0 0‖) := by
    rcases max_choice ‖A 0 0‖ ‖B 0 0‖ with h | h <;> rw [h]
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hlog0 : 0 ≤ Real.log (max ‖A 0 0‖ ‖B 0 0‖) := Real.log_nonneg hm1
  rcases (norm_nonneg ((A * B) 0 0)).eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    linarith
  · calc Real.log ‖(A * B) 0 0‖ ≤ Real.log (max ‖A 0 0‖ ‖B 0 0‖ ^ 4) :=
          Real.log_le_log hpos hn
      _ = 4 * Real.log (max ‖A 0 0‖ ‖B 0 0‖) := by rw [Real.log_pow]; norm_num
      _ ≤ 4 * max (Real.log ‖A 0 0‖) (Real.log ‖B 0 0‖) := by linarith

end J

/-! ### The lattice -/

theorem dg_signJ {q : ℂ} (hq : ‖q‖ = 1) : (dg q)ᴴ * signJ * dg q = signJ := by
  have hc : conj q * q = 1 := by
    rw [Complex.conj_mul', hq]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dg, signJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hc]

/-- On the circle each factor of (1.4) preserves `J`. -/
theorem oscFactor_signJ {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (k : ℤ) :
    (oscFactor α k ζ)ᴴ * signJ * oscFactor α k ζ = signJ := by
  have h := oscFactor_eq_conj α k 0 hζ
  simp only [Nat.cast_zero, add_zero] at h
  have hq : ‖-(ζ ^ (k + 1))‖ = 1 := by rw [norm_neg, norm_zpow, hζ, one_zpow]
  have hβ : ‖(fun j : ℕ => α (k + j)) 0‖ < 1 := by simpa using hα k
  have hN := nlftFactor_signJ (α := fun j : ℕ => α (k + j)) (j := 0) hβ hζ
  have hq' : ‖(-(ζ ^ (k + 1)))⁻¹‖ = 1 := by rw [norm_inv, hq, inv_one]
  rw [h]
  exact signJ_mul (signJ_mul (dg_signJ hq) hN) (dg_signJ hq')

/-- On the circle the products (1.4) preserve `J`. -/
theorem oscProd_signJ_nat {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (s : ℤ)
    (n : ℕ) : (oscProd α s (s + n) ζ)ᴴ * signJ * oscProd α s (s + n) ζ = signJ := by
  induction n with
  | zero => simp [oscProd_self]
  | succ n ih =>
    rw [oscProd_succ]
    exact signJ_mul (oscFactor_signJ hα hζ _) ih

theorem oscProd_signJ {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {s t : ℤ}
    (hst : s ≤ t) : (oscProd α s t ζ)ᴴ * signJ * oscProd α s t ζ = signJ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  exact oscProd_signJ_nat hα hζ s n

theorem oscProd_comp_nat (α : ℤ → ℂ) (s : ℤ) (m n : ℕ) (z : ℂ) :
    oscProd α s (s + m + n) z = oscProd α (s + m) (s + m + n) z * oscProd α s (s + m) z := by
  induction n with
  | zero => simp [oscProd_self]
  | succ n ih =>
    have h1 := oscProd_succ α s (m + n) z
    have h2 := oscProd_succ α (s + m) n z
    push_cast at h1 h2 ⊢
    rw [h2, show s + (m : ℤ) + ((n : ℤ) + 1) = s + ((m : ℤ) + n + 1) by ring, h1,
      show s + ((m : ℤ) + n) = s + m + n by ring, ih, Matrix.mul_assoc]

/-- The composition rule `G_{[s,u)} = G_{[t,u)} G_{[s,t)}` for `s ≤ t ≤ u`. -/
theorem oscProd_comp (α : ℤ → ℂ) {s t u : ℤ} (hst : s ≤ t) (htu : t ≤ u) (z : ℂ) :
    oscProd α s u z = oscProd α t u z * oscProd α s t z := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, t = s + m := ⟨(t - s).toNat, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, u = s + m + n := ⟨(u - (s + m)).toNat, by omega⟩
  exact oscProd_comp_nat α s m n z

/-- `log |a_{[s,t)}| ≤ 4 max(log |a_t|, log |a_s|)` on the circle, for the evolution `G_n`
normalized at `0` (proof of Theorem 1.2 in Section 11.6). -/
theorem log_oscProd_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {s t : ℤ}
    (hst : s < t) :
    Real.log ‖oscProd α s t ζ 0 0‖ ≤
      4 * max (Real.log ‖latticeEvolution α t ζ 0 0‖) (Real.log ‖latticeEvolution α s ζ 0 0‖) := by
  have hJ : ∀ {a b : ℤ}, a ≤ b → (oscProd α a b ζ)ᴴ * signJ * oscProd α a b ζ = signJ :=
    fun h => oscProd_signJ hα hζ h
  by_cases hs : 0 ≤ s
  · have ht : 0 ≤ t := hs.trans hst.le
    have hc := oscProd_comp α hs hst.le ζ
    have he : oscProd α s t ζ = oscProd α 0 t ζ * (oscProd α 0 s ζ)⁻¹ := by
      rw [hc, Matrix.mul_assoc, mul_inv_of_signJ (hJ hs), Matrix.mul_one]
    simp only [latticeEvolution, hs, ht, ↓reduceIte]
    rw [he]
    have := log_norm_mul_apply_le (hJ ht) (signJ_inv (hJ hs))
    rwa [norm_inv_apply_of_signJ (hJ hs)] at this
  by_cases ht : 0 ≤ t
  · have hs' : s ≤ 0 := by omega
    have hc := oscProd_comp α hs' ht ζ
    simp only [latticeEvolution, hs, ht, ↓reduceIte]
    rw [hc, norm_inv_apply_of_signJ (hJ hs')]
    exact log_norm_mul_apply_le (hJ ht) (hJ hs')
  · have hs' : s ≤ 0 := by omega
    have ht' : t ≤ 0 := by omega
    have hc := oscProd_comp α hst.le ht' ζ
    have he : oscProd α s t ζ = (oscProd α t 0 ζ)⁻¹ * oscProd α s 0 ζ := by
      rw [hc, ← Matrix.mul_assoc, inv_mul_of_signJ (hJ ht'), Matrix.one_mul]
    simp only [latticeEvolution, hs, ht, ↓reduceIte]
    rw [he, norm_inv_apply_of_signJ (hJ hs')]
    exact log_norm_mul_apply_le (signJ_inv (hJ ht')) (hJ hs')

theorem ofReal_four_mul_max_le {u v : ℝ} {S : ℝ≥0∞} (hu : ENNReal.ofReal u ≤ S)
    (hv : ENNReal.ofReal v ≤ S) : ENNReal.ofReal (4 * max u v) ≤ 4 * S := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_max, ENNReal.ofReal_ofNat]
  gcongr
  exact max_le hu hv

theorem latticeInterval_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) (x : UnitAddCircle) :
    ⨆ s : ℤ, ⨆ t : ℤ, ⨆ (_ : s < t),
        ENNReal.ofReal (Real.log ‖oscProd α s t (circ x) 0 0‖) ≤
      4 * ⨆ n : ℤ, ENNReal.ofReal (Real.log ‖latticeEvolution α n (circ x) 0 0‖) := by
  refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ?_
  refine (ENNReal.ofReal_le_ofReal (log_oscProd_le hα (norm_circ x) hst)).trans ?_
  exact ofReal_four_mul_max_le
    (le_iSup (fun n : ℤ => ENNReal.ofReal (Real.log ‖latticeEvolution α n (circ x) 0 0‖)) t)
    (le_iSup (fun n : ℤ => ENNReal.ofReal (Real.log ‖latticeEvolution α n (circ x) 0 0‖)) s)

/-! ### The line -/

theorem intervalIntegral_mul_const {E : Type*} [NormedRing E] [NormedSpace ℝ E]
    [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (c : E) :
    ∫ x in a..b, f x * c = (∫ x in a..b, f x) * c := by
  simp only [intervalIntegral, integral_mul_const_of_integrable hf.1,
    integral_mul_const_of_integrable hf.2, sub_mul]

/-- The solution normalized at `r`, multiplied on the right by a right inverse of its value at
`s`, is the solution normalized at `s`. -/
theorem isScattering_rebase {F : ℝ → ℂ} {ξ r s : ℝ}
    (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b) {Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hY : IsScattering F ξ r univ Y) {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Y s * M = 1) :
    IsScattering F ξ s univ (fun u => Y u * M) := by
  have hint : ∀ a b, IntervalIntegrable (fun v => scatGen F ξ v * Y v) volume a b := fun a b =>
    (intervalIntegrable_scatGen (hF a b) ξ).mul_continuousOn (hY.1.mono (subset_univ _))
  refine ⟨hY.1.mul continuousOn_const, fun u _ => ?_⟩
  have e1 : ∫ v in r..u, scatGen F ξ v * Y v = Y u - 1 := by
    rw [eq_sub_iff_add_eq, add_comm, ← hY.2 u (mem_univ u)]
  have e2 : ∫ v in r..s, scatGen F ξ v * Y v = Y s - 1 := by
    rw [eq_sub_iff_add_eq, add_comm, ← hY.2 s (mem_univ s)]
  have hmul : ∫ v in s..u, scatGen F ξ v * (Y v * M) =
      (∫ v in s..u, scatGen F ξ v * Y v) * M := by
    simp only [← Matrix.mul_assoc]
    exact intervalIntegral_mul_const (hint s u) M
  rw [hmul, ← intervalIntegral.integral_interval_sub_left (hint r u) (hint r s), e1, e2,
    sub_sub_sub_cancel_right, Matrix.sub_mul, hM]
  abel

theorem isScattering_lineEvolution {F : ℝ → ℂ} (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b)
    (r ξ : ℝ) : IsScattering F ξ r univ (fun t => lineEvolution F r t ξ) := by
  obtain ⟨Y, hY, hYe, -⟩ := lineEvolution_wellPosed' F r ξ hF
  exact hY.congr ordConnected_univ (mem_univ r) fun t _ => (hYe t).symm

theorem lineEvolution_eq {F : ℝ → ℂ} (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b)
    {r ξ : ℝ} {Z : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hZ : IsScattering F ξ r univ Z) (t : ℝ) :
    lineEvolution F r t ξ = Z t := by
  obtain ⟨Y, -, hYe, hu⟩ := lineEvolution_wellPosed' F r ξ hF
  rw [← hYe t, hu Z hZ t]

theorem lineEvolution_self {F : ℝ → ℂ} (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b)
    (r ξ : ℝ) : lineEvolution F r r ξ = 1 := by
  have h := (isScattering_lineEvolution hF r ξ).2 r (mem_univ r)
  simpa only [intervalIntegral.integral_same, add_zero] using h

theorem lineEvolution_signJ_of_le {F : ℝ → ℂ} (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b)
    {r t ξ : ℝ} (hrt : r ≤ t) :
    (lineEvolution F r t ξ)ᴴ * signJ * lineEvolution F r t ξ = signJ :=
  signJ_of_isEvolution hrt (hF r t)
    ((isScattering_lineEvolution hF r ξ).isEvolution (subset_univ _)) ⟨hrt, le_rfl⟩

/-- `G(t,ξ) = G(s,ξ)⁻¹`-type rebasing: the evolution normalized at `s` is `u ↦ Y(u) Y(s)⁻¹`
for the evolution `Y` normalized at `r`, when `Y(s)` preserves `J`. -/
theorem lineEvolution_rebase {F : ℝ → ℂ} (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b)
    {r s ξ : ℝ}
    (hJ : (lineEvolution F r s ξ)ᴴ * signJ * lineEvolution F r s ξ = signJ) (t : ℝ) :
    lineEvolution F s t ξ = lineEvolution F r t ξ * (lineEvolution F r s ξ)⁻¹ :=
  lineEvolution_eq hF (isScattering_rebase hF (isScattering_lineEvolution hF r ξ)
    (mul_inv_of_signJ hJ)) t

/-- The evolutions take values in `SU(1,1)`. -/
theorem lineEvolution_signJ {F : ℝ → ℂ} (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b)
    (r t ξ : ℝ) : (lineEvolution F r t ξ)ᴴ * signJ * lineEvolution F r t ξ = signJ := by
  rcases le_total r t with hrt | htr
  · exact lineEvolution_signJ_of_le hF hrt
  · have hJ := lineEvolution_signJ_of_le (ξ := ξ) hF htr
    rw [lineEvolution_rebase hF hJ t, lineEvolution_self hF, Matrix.one_mul]
    exact signJ_inv hJ

/-- `log |a_{[s,t)}(ξ)| ≤ 4 max(log |a(t,ξ)|, log |a(s,ξ)|)` for the evolution normalized at `0`
(proof of Theorem 1.1 in Section 12). -/
theorem log_lineEvolution_le {F : ℝ → ℂ} (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b)
    (s t ξ : ℝ) :
    Real.log ‖lineEvolution F s t ξ 0 0‖ ≤
      4 * max (Real.log ‖lineEvolution F 0 t ξ 0 0‖) (Real.log ‖lineEvolution F 0 s ξ 0 0‖) := by
  have hs := lineEvolution_signJ hF 0 s ξ
  rw [lineEvolution_rebase hF hs t]
  have := log_norm_mul_apply_le (lineEvolution_signJ hF 0 t ξ) (signJ_inv hs)
  rwa [norm_inv_apply_of_signJ hs] at this

theorem lineInterval_le {F : ℝ → ℂ} (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b) (ξ : ℝ) :
    ⨆ s : ℝ, ⨆ t : ℝ, ⨆ (_ : s < t), ENNReal.ofReal (Real.log ‖lineEvolution F s t ξ 0 0‖) ≤
      4 * ⨆ t : ℝ, ENNReal.ofReal (Real.log ‖lineEvolution F 0 t ξ 0 0‖) := by
  refine iSup_le fun s => iSup_le fun t => iSup_le fun _ => ?_
  refine (ENNReal.ofReal_le_ofReal (log_lineEvolution_le hF s t ξ)).trans ?_
  exact ofReal_four_mul_max_le
    (le_iSup (fun u : ℝ => ENNReal.ofReal (Real.log ‖lineEvolution F 0 u ξ 0 0‖)) t)
    (le_iSup (fun u : ℝ => ENNReal.ofReal (Real.log ‖lineEvolution F 0 u ξ 0 0‖)) s)

end TwoParam

open TwoParam Sec13

/-- **Theorem 1.2, estimate (1.6)**: the supremum over all truncation intervals `[s,t)`, with
`4` times the constant of `latticeMaximalEstimate'`. -/
theorem latticeIntervalEstimate' :
    ∃ C : ℝ, 0 < C ∧
      ∀ α : ℤ → ℂ, (∀ k, ‖α k‖ < 1) →
        ∫⁻ x, ⨆ s : ℤ, ⨆ t : ℤ, ⨆ (_ : s < t),
            ENNReal.ofReal (Real.log ‖oscProd α s t (circ x) 0 0‖)
            ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          ENNReal.ofReal C * ∑' k : ℤ, ENNReal.ofReal (-2 * Real.log (rho (α k))) := by
  obtain ⟨C, hC, -, h⟩ := latticeMaximalEstimate'
  refine ⟨4 * C, by positivity, fun α hα => ?_⟩
  calc _ ≤ ∫⁻ x, 4 * ⨆ n : ℤ, ENNReal.ofReal (Real.log ‖latticeEvolution α n (circ x) 0 0‖)
          ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) :=
        lintegral_mono fun x => latticeInterval_le hα x
    _ = 4 * ∫⁻ x, ⨆ n : ℤ, ENNReal.ofReal (Real.log ‖latticeEvolution α n (circ x) 0 0‖)
          ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) :=
        lintegral_const_mul' _ _ (by norm_num)
    _ ≤ 4 * (ENNReal.ofReal C * ∑' k : ℤ, ENNReal.ofReal (-2 * Real.log (rho (α k)))) := by
        gcongr
        exact h α hα
    _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]

/-- **Theorem 1.1, estimate (1.2)**: the supremum over all truncation intervals `[s,t)`, where
`G_{[s,t)}(ξ)` is the value at `t` of the evolution normalized at `s`, with `4` times the
constant of `lineMaximalEstimate'`. -/
theorem lineIntervalEstimate' :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume →
      ∫⁻ ξ : ℝ, ⨆ s : ℝ, ⨆ t : ℝ, ⨆ (_ : s < t),
          ENNReal.ofReal (Real.log ‖lineEvolution F s t ξ 0 0‖) ≤
        ENNReal.ofReal (C * ∫ t, ‖F t‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := lineMaximalEstimate'
  refine ⟨4 * C, by positivity, fun F hF => ?_⟩
  have hFi : ∀ a b : ℝ, IntervalIntegrable F volume a b := intervalIntegrable_of_memLp_two hF
  calc _ ≤ ∫⁻ ξ : ℝ, 4 * ⨆ t : ℝ, ENNReal.ofReal (Real.log ‖lineEvolution F 0 t ξ 0 0‖) :=
        lintegral_mono fun ξ => lineInterval_le hFi ξ
    _ = 4 * ∫⁻ ξ : ℝ, ⨆ t : ℝ, ENNReal.ofReal (Real.log ‖lineEvolution F 0 t ξ 0 0‖) :=
        lintegral_const_mul' _ _ (by norm_num)
    _ ≤ 4 * ENNReal.ofReal (C * ∫ t, ‖F t‖ ^ 2) := by
        gcongr
        exact h F hF 0
    _ = ENNReal.ofReal (4 * C * ∫ t, ‖F t‖ ^ 2) := by
        rw [mul_assoc, ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_ofNat]

end StrongCarleson
