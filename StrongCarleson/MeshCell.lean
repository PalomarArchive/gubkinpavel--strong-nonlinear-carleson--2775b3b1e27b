module

public import StrongCarleson.Interfaces
public import WeakCarleson.EvolutionGlue

/-!
# Cell matrices: evolutions with a constant generator

Section 12, Step 2 of the proof of estimate (1.2) of Theorem 1.1. For `X(w) = potMatrix w = [[0, w],
[w̄, 0]]` we have `X(w)² = |w|² I`, so
`cellMatrix w s = cosh(|w| s) I + (sinh(|w| s) / |w|) X(w) = exp(s X(w))`
solves `G' = X(w) G`, `G(0) = I`, and `‖cellMatrix w s‖ ≤ e^{|w| s}` for `s ≥ 0`.

All auxiliary declarations of Section 12 live in the namespace `StrongCarleson.Sec13`, named
after the former number of that section.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open MeasureTheory Set

namespace StrongCarleson

namespace Sec13

open WeakCarleson (IsEvolution)

/-- A bound for the operator norm of a `2 × 2` matrix through its action on vectors. -/
theorem l2_opNorm_le_of_sq {A : Matrix (Fin 2) (Fin 2) ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v : Fin 2 → ℂ, ‖(A *ᵥ v) 0‖ ^ 2 + ‖(A *ᵥ v) 1‖ ^ 2 ≤
      B ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) : ‖A‖ ≤ B := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hB,
    ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_two]
  exact h x.ofLp

theorem potMatrix_mul_self (c : ℂ) :
    potMatrix c * potMatrix c = (((‖c‖ ^ 2 : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : c * conj c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj']; push_cast; ring
  have h' : conj c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [potMatrix, Matrix.mul_apply, Fin.sum_univ_two, h, h']

theorem potMatrix_sub (c d : ℂ) : potMatrix c - potMatrix d = potMatrix (c - d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [potMatrix]

theorem potMatrix_neg (c : ℂ) : potMatrix (-c) = -potMatrix c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [potMatrix]

theorem potMatrix_zero : potMatrix 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [potMatrix]

theorem norm_potMatrix_le (c : ℂ) : ‖potMatrix c‖ ≤ ‖c‖ := by
  apply l2_opNorm_le_of_sq (norm_nonneg _)
  intro v
  simp only [potMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [mul_pow]
  ring_nf
  rfl

theorem continuous_potMatrix : Continuous potMatrix := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [potMatrix] <;> fun_prop

/-- `sinh(r s) / r`, with the value `s` at `r = 0`. -/
def sinhDiv (r s : ℝ) : ℝ := if r = 0 then s else Real.sinh (r * s) / r

theorem hasDerivAt_sinhDiv (r s : ℝ) :
    HasDerivAt (sinhDiv r) (Real.cosh (r * s)) s := by
  by_cases hr : r = 0
  · have e : sinhDiv r = id := by funext s; simp [sinhDiv, hr]
    rw [e, hr, zero_mul, Real.cosh_zero]
    exact hasDerivAt_id s
  · have e : sinhDiv r = fun s => Real.sinh (r * s) / r := by funext s; simp [sinhDiv, hr]
    rw [e]
    have h := ((hasDerivAt_id' s).const_mul r).sinh.div_const r
    convert h using 1
    field_simp

theorem sinhDiv_mul_sq (r s : ℝ) : sinhDiv r s * r ^ 2 = r * Real.sinh (r * s) := by
  by_cases hr : r = 0
  · simp [sinhDiv, hr]
  · simp only [sinhDiv, hr, ↓reduceIte]
    field_simp

theorem sinhDiv_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ sinhDiv r s := by
  unfold sinhDiv
  split
  · exact hs
  · exact div_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg hr hs)) hr

theorem sinhDiv_mul_self {r s : ℝ} : sinhDiv r s * r = Real.sinh (r * s) := by
  by_cases h : r = 0
  · simp [sinhDiv, h]
  · simp only [sinhDiv, h, ↓reduceIte]
    field_simp

/-- The evolution matrix `exp(s X(w))` of the constant generator `X(w)` after time `s`. -/
def cellMatrix (w : ℂ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cosh (‖w‖ * s) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((sinhDiv ‖w‖ s : ℝ) : ℂ) • potMatrix w

theorem cellMatrix_zero (w : ℂ) : cellMatrix w 0 = 1 := by
  simp [cellMatrix, sinhDiv]

theorem cellMatrix_apply (w : ℂ) (s : ℝ) :
    cellMatrix w s = !![((Real.cosh (‖w‖ * s) : ℝ) : ℂ), ((sinhDiv ‖w‖ s : ℝ) : ℂ) * w;
      ((sinhDiv ‖w‖ s : ℝ) : ℂ) * conj w, ((Real.cosh (‖w‖ * s) : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cellMatrix, potMatrix]

theorem hasDerivAt_cellMatrix (w : ℂ) (s : ℝ) :
    HasDerivAt (cellMatrix w) (potMatrix w * cellMatrix w s) s := by
  set r := ‖w‖
  have h1 : HasDerivAt (fun s => ((Real.cosh (r * s) : ℝ) : ℂ))
      (((r * Real.sinh (r * s) : ℝ)) : ℂ) s := by
    have := (((hasDerivAt_id' s).const_mul r).cosh).ofReal_comp
    convert this using 1
    push_cast
    ring
  have h2 : HasDerivAt (fun s => ((sinhDiv r s : ℝ) : ℂ)) ((Real.cosh (r * s) : ℝ) : ℂ) s :=
    (hasDerivAt_sinhDiv r s).ofReal_comp
  have h := (h1.smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).add (h2.smul_const (potMatrix w))
  have e : potMatrix w * cellMatrix w s = ((r * Real.sinh (r * s) : ℝ) : ℂ) • 1 +
      ((Real.cosh (r * s) : ℝ) : ℂ) • potMatrix w := by
    simp only [cellMatrix, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, potMatrix_mul_self,
      smul_smul]
    rw [add_comm]
    congr 2
    rw [← Complex.ofReal_mul, sinhDiv_mul_sq]
  rw [e]
  exact h

theorem norm_cellMatrix_le (w : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ‖cellMatrix w s‖ ≤ Real.exp (‖w‖ * s) := by
  calc ‖cellMatrix w s‖
      ≤ ‖((Real.cosh (‖w‖ * s) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ +
        ‖((sinhDiv ‖w‖ s : ℝ) : ℂ) • potMatrix w‖ := norm_add_le _ _
    _ ≤ Real.cosh (‖w‖ * s) * 1 + sinhDiv ‖w‖ s * ‖w‖ := by
        rw [norm_smul, norm_smul, norm_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.cosh_pos _).le,
          Real.norm_of_nonneg (sinhDiv_nonneg (norm_nonneg _) hs)]
        have := mul_le_mul_of_nonneg_left (norm_potMatrix_le w)
          (sinhDiv_nonneg (norm_nonneg w) hs)
        linarith
    _ = Real.exp (‖w‖ * s) := by
        rw [mul_one, sinhDiv_mul_self, Real.cosh_add_sinh]

theorem continuous_cellMatrix (w : ℂ) : Continuous (cellMatrix w) := by
  rw [continuous_iff_continuousAt]
  intro s
  exact (hasDerivAt_cellMatrix w s).continuousAt

/-- The cell matrix is the evolution of the constant generator `X(w)`. -/
theorem isEvolution_cellMatrix (w : ℂ) (a b : ℝ) :
    IsEvolution (fun _ => potMatrix w) a b (fun u => cellMatrix w (u - a)) := by
  refine ⟨((continuous_cellMatrix w).comp (continuous_id.sub continuous_const)).continuousOn,
    fun u hu => ?_⟩
  have hderiv : ∀ x ∈ uIcc a u, HasDerivAt (fun u => cellMatrix w (u - a))
      (potMatrix w * cellMatrix w (x - a)) x := by
    intro x _
    have := (hasDerivAt_cellMatrix w (x - a)).scomp x ((hasDerivAt_id' x).sub_const a)
    rw [one_smul] at this
    convert this using 1
    rfl
  have hcont : Continuous fun x => potMatrix w * cellMatrix w (x - a) :=
    continuous_const.mul ((continuous_cellMatrix w).comp (continuous_id.sub continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable _ _), sub_self, cellMatrix_zero]
  abel

end Sec13

end StrongCarleson
