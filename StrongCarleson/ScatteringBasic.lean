module

public import StrongCarleson.MeshConvergence

/-!
# Symmetries of the equation of Section 13

The equation `∂ₓY = 𝒲(x,k) Y`, `Y(x₀) = I` in the integral form `IsScattering`.

* On `[x₀, b] ⊆ S` a solution is an evolution in the sense of `WeakCarleson.IsEvolution`.
* Reflection (proof of estimate (1.3) of Theorem 1.1): `s ↦ Y(−s)` solves the equation with the
  potential `s ↦ −F(−s)`, the spectral parameter `−k` and the initial point `−x₀`.
* Translation (Step 0 of the proof of estimate (1.2) of Theorem 1.1): `s ↦ D⁻¹ Y(x₀ + s) D` with the
  diagonal unitary matrix `D = diag(e^{ikx₀}, e^{−ikx₀})` solves the equation with the potential `s
  ↦ F(x₀ + s)`, the same `k` and the initial point `0`. The entry `(0,0)` is not changed by the
  conjugation.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator Interval
open MeasureTheory Set Filter Topology

namespace StrongCarleson

namespace Sec13

open WeakCarleson (IsEvolution)

theorem _root_.StrongCarleson.IsScattering.mono {F : ℝ → ℂ} {k x₀ : ℝ} {S T : Set ℝ}
    {Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (h : IsScattering F k x₀ S Y) (hTS : T ⊆ S) :
    IsScattering F k x₀ T Y :=
  ⟨h.1.mono hTS, fun x hx => h.2 x (hTS hx)⟩

/-- A solution on `S ⊇ [x₀, b]` is an evolution on `[x₀, b]`. -/
theorem _root_.StrongCarleson.IsScattering.isEvolution {F : ℝ → ℂ} {k x₀ : ℝ} {S : Set ℝ}
    {Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (h : IsScattering F k x₀ S Y) {b : ℝ}
    (hb : Icc x₀ b ⊆ S) : IsEvolution (scatGen F k) x₀ b Y :=
  ⟨h.1.mono hb, fun u hu => h.2 u (hb hu)⟩

theorem isScattering_Icc_iff {F : ℝ → ℂ} {k x₀ b : ℝ} {Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ} :
    IsScattering F k x₀ (Icc x₀ b) Y ↔ IsEvolution (scatGen F k) x₀ b Y := Iff.rfl

/-! ### Reflection -/

theorem scatGen_reflect (F : ℝ → ℂ) (k s : ℝ) :
    scatGen (fun s => -F (-s)) (-k) s = -scatGen F k (-s) := by
  unfold scatGen
  rw [← potMatrix_neg]
  have : 2 * Complex.I * ((-k : ℝ) : ℂ) * (s : ℂ) = 2 * Complex.I * (k : ℂ) * ((-s : ℝ) : ℂ) := by
    push_cast; ring
  rw [this]
  ring_nf

/-- **Reflection.** `s ↦ Y(−s)` solves the equation with the potential `s ↦ −F(−s)` and the
spectral parameter `−k`. -/
theorem _root_.StrongCarleson.IsScattering.reflect {F : ℝ → ℂ} {k x₀ : ℝ} {S : Set ℝ}
    {Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (h : IsScattering F k x₀ S Y) :
    IsScattering (fun s => -F (-s)) (-k) (-x₀) (Neg.neg ⁻¹' S) (fun s => Y (-s)) := by
  refine ⟨h.1.comp continuous_neg.continuousOn (fun s hs => hs), fun s hs => ?_⟩
  beta_reduce
  rw [h.2 (-s) hs]
  congr 1
  calc ∫ t in x₀..-s, scatGen F k t * Y t
      = -∫ t in -s..x₀, scatGen F k t * Y t := intervalIntegral.integral_symm _ _
    _ = -∫ r in -x₀..s, (fun t => scatGen F k t * Y t) (-r) := by
        rw [intervalIntegral.integral_comp_neg (fun t => scatGen F k t * Y t), neg_neg]
    _ = ∫ r in -x₀..s, -(scatGen F k (-r) * Y (-r)) := by
        rw [intervalIntegral.integral_neg]
    _ = ∫ r in -x₀..s, scatGen (fun s => -F (-s)) (-k) r * Y (-r) := by
        refine intervalIntegral.integral_congr fun r _ => ?_
        simp only [scatGen_reflect, neg_mul]

/-! ### Translation -/

/-- Translation of an evolution. -/
theorem isEvolution_shift {E : Type*} [NormedRing E] [NormedSpace ℝ E] {A : ℝ → E} {p q : ℝ}
    {G : ℝ → E} (h : IsEvolution (fun s => A (p + s)) 0 (q - p) G) :
    IsEvolution A p q (fun u => G (u - p)) := by
  refine ⟨h.1.comp (continuous_id.sub continuous_const).continuousOn
    (fun u hu => ⟨by simpa using hu.1, by simpa using hu.2⟩), fun u hu => ?_⟩
  beta_reduce
  rw [h.2 (u - p) ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  congr 1
  have := intervalIntegral.integral_comp_add_left (a := 0) (b := u - p)
    (fun v => A v * G (v - p)) p
  simpa only [add_zero, add_sub_cancel, add_sub_cancel_left] using this

theorem intervalIntegral_const_mul {E : Type*} [NormedRing E] [NormedSpace ℝ E]
    [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (c : E) :
    ∫ x in a..b, c * f x = c * ∫ x in a..b, f x := by
  simp only [intervalIntegral, integral_const_mul_of_integrable hf.1,
    integral_const_mul_of_integrable hf.2, mul_sub]

/-- The diagonal matrix `diag(p, p⁻¹)`. -/
def diagU (p : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![p, 0; 0, p⁻¹]

theorem diagU_inv_mul {p : ℂ} (hp : p ≠ 0) : diagU p⁻¹ * diagU p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagU, hp]

theorem diagU_mul_inv {p : ℂ} (hp : p ≠ 0) : diagU p * diagU p⁻¹ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagU, hp]

/-- Conjugation by `diag(p, p⁻¹)` does not change the entry `(0,0)`. -/
theorem diagU_conj_apply {p : ℂ} (hp : p ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (diagU p⁻¹ * M * diagU p) 0 0 = M 0 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [diagU]
  field_simp

theorem diagU_conj_potMatrix {p : ℂ} (hp : ‖p‖ = 1) (c : ℂ) :
    diagU p⁻¹ * potMatrix (c * p ^ 2) * diagU p = potMatrix c := by
  have hp0 : p ≠ 0 := by intro h; rw [h, norm_zero] at hp; exact zero_ne_one hp
  have hconj : conj p = p⁻¹ := (Complex.inv_eq_conj hp).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagU, potMatrix, Matrix.mul_apply, Fin.sum_univ_two, hconj] <;> field_simp

/-- The phase `e^{ikx₀}` of the translation by `x₀`. -/
def shiftPhase (k x₀ : ℝ) : ℂ := Complex.exp (((k * x₀ : ℝ) : ℂ) * Complex.I)

theorem norm_shiftPhase (k x₀ : ℝ) : ‖shiftPhase k x₀‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem shiftPhase_ne_zero (k x₀ : ℝ) : shiftPhase k x₀ ≠ 0 := Complex.exp_ne_zero _

theorem scatGen_shift (F : ℝ → ℂ) (k x₀ r : ℝ) :
    diagU (shiftPhase k x₀)⁻¹ * scatGen F k (x₀ + r) * diagU (shiftPhase k x₀) =
      scatGen (fun s => F (x₀ + s)) k r := by
  have e : F (x₀ + r) * Complex.exp (2 * Complex.I * k * ((x₀ + r : ℝ) : ℂ)) =
      (F (x₀ + r) * Complex.exp (2 * Complex.I * k * r)) * shiftPhase k x₀ ^ 2 := by
    have e' : Complex.exp (2 * Complex.I * k * ((x₀ + r : ℝ) : ℂ)) =
        Complex.exp (2 * Complex.I * k * r) * shiftPhase k x₀ ^ 2 := by
      unfold shiftPhase
      rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e']; ring
  unfold scatGen
  rw [e, diagU_conj_potMatrix (norm_shiftPhase k x₀)]

/-- **Translation.** `s ↦ D⁻¹ Y(x₀ + s) D` with `D = diag(e^{ikx₀}, e^{−ikx₀})` solves the
equation with the potential `s ↦ F(x₀ + s)` and the initial point `0`. -/
theorem _root_.StrongCarleson.IsScattering.shift {F : ℝ → ℂ} {k x₀ : ℝ} {S : Set ℝ}
    {Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (h : IsScattering F k x₀ S Y) (hS : S.OrdConnected)
    (h₀ : x₀ ∈ S) (hF : ∀ x ∈ S, IntervalIntegrable F volume x₀ x) :
    IsScattering (fun s => F (x₀ + s)) k 0 ((fun s => x₀ + s) ⁻¹' S)
      (fun s => diagU (shiftPhase k x₀)⁻¹ * Y (x₀ + s) * diagU (shiftPhase k x₀)) := by
  set P := diagU (shiftPhase k x₀)
  set Q := diagU (shiftPhase k x₀)⁻¹
  have hPQ : P * Q = 1 := diagU_mul_inv (shiftPhase_ne_zero k x₀)
  have hQP : Q * P = 1 := diagU_inv_mul (shiftPhase_ne_zero k x₀)
  refine ⟨(continuousOn_const.mul (h.1.comp (continuous_const.add continuous_id).continuousOn
    (fun s hs => hs))).mul continuousOn_const, fun s hs => ?_⟩
  have hsS : x₀ + s ∈ S := hs
  beta_reduce
  have hint : IntervalIntegrable (fun t => scatGen F k t * Y t) volume x₀ (x₀ + s) :=
    (intervalIntegrable_scatGen (hF _ hsS) k).mul_continuousOn (h.1.mono (hS.uIcc_subset h₀ hsS))
  have hpt : ∀ r, Q * (scatGen F k (x₀ + r) * Y (x₀ + r)) * P =
      scatGen (fun s => F (x₀ + s)) k r * (Q * Y (x₀ + r) * P) := by
    intro r
    rw [← scatGen_shift]
    calc Q * (scatGen F k (x₀ + r) * Y (x₀ + r)) * P
        = Q * scatGen F k (x₀ + r) * 1 * Y (x₀ + r) * P := by
          simp only [mul_one, mul_assoc]
      _ = Q * scatGen F k (x₀ + r) * P * (Q * Y (x₀ + r) * P) := by
          rw [← hPQ]; simp only [mul_assoc]
  have hcomp := intervalIntegral.integral_comp_add_left (a := 0) (b := s)
    (fun t => Q * (scatGen F k t * Y t) * P) x₀
  rw [add_zero] at hcomp
  simp only [hpt] at hcomp
  rw [hcomp, WeakCarleson.intervalIntegral_mul_const (hint.continuousOn_mul continuousOn_const),
    intervalIntegral_const_mul hint, h.2 _ hsS, mul_add, add_mul, mul_one, hQP]

end Sec13

end StrongCarleson
