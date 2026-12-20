module

public import StrongCarleson.MeshAlpha

/-!
# The mesh equation is a product

Section 12, Step 2 of the proof of estimate (12.1). On the mesh `τℕ` replace the
potential on the cell `[jτ,(j+1)τ)` by its average `c_j/τ` and freeze the phase at `ζ^j`, `ζ =
e^{2ikτ}`. The resulting piecewise constant generator `meshGen` has an evolution `Y_τ` on `[0, mτ]`
which is a product of cell matrices; at the grid point `nτ` it equals `G_n(ζ)ᴴ`, where `G_n` is the
one-sided product of the parameters `meshSeq f τ`. The manuscript freezes the phase at the
right endpoint of the cell, which gives the oscillating product (1.4) directly; freezing it at
the left endpoint gives the same estimate for the one-sided products used here.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open MeasureTheory Set

namespace StrongCarleson

namespace Sec13

open WeakCarleson (IsEvolution)

/-- The integral `c_j` of `f` over the cell `[jτ,(j+1)τ]`. -/
def cellInt (f : ℝ → ℂ) (τ : ℝ) (j : ℕ) : ℂ := ∫ v in (j : ℝ) * τ..((j : ℝ) + 1) * τ, f v

/-- The parameters `α_j = (c_j/|c_j|) tanh |c_j|` of the mesh. -/
def meshSeq (f : ℝ → ℂ) (τ : ℝ) (j : ℕ) : ℂ := meshAlpha (cellInt f τ j)

/-- The mesh generator `𝒲_τ`: on the cell `j` it is `X((c_j/τ) ζ^j)`. -/
def meshGen (f : ℝ → ℂ) (τ : ℝ) (ζ : ℂ) (v : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  potMatrix ((cellInt f τ ⌊v / τ⌋₊ / (τ : ℂ)) * ζ ^ ⌊v / τ⌋₊)

theorem meshSeq_in_disk (f : ℝ → ℂ) (τ : ℝ) (j : ℕ) : ‖meshSeq f τ j‖ < 1 :=
  meshAlpha_in_disk _

theorem natFloor_div_eq {τ : ℝ} (hτ : 0 < τ) {j : ℕ} {v : ℝ} (h1 : (j : ℝ) * τ ≤ v)
    (h2 : v < ((j : ℝ) + 1) * τ) : ⌊v / τ⌋₊ = j := by
  have hv : 0 ≤ v := le_trans (by positivity) h1
  rw [Nat.floor_eq_iff (div_nonneg hv hτ.le)]
  constructor
  · rwa [le_div_iff₀ hτ]
  · rwa [div_lt_iff₀ hτ]

/-- Evolutions only see the generator on `[p,q)`. -/
theorem isEvolution_congr_Ico {E : Type*} [NormedRing E] [NormedSpace ℝ E] {A B G : ℝ → E}
    {p q : ℝ} (hAB : ∀ v ∈ Ico p q, A v = B v) (hG : IsEvolution A p q G) :
    IsEvolution B p q G := by
  refine ⟨hG.1, fun u hu => ?_⟩
  rw [hG.2 u hu]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(countable_singleton q).ae_notMem volume] with v hv hvI
  rw [uIoc_of_le hu.1] at hvI
  have hvq : v < q := lt_of_le_of_ne (hvI.2.trans hu.2) hv
  rw [hAB v ⟨hvI.1.le, hvq⟩]

theorem norm_cellInt_le (f : ℝ → ℂ) {τ : ℝ} (hτ : 0 < τ) (j : ℕ) :
    ‖cellInt f τ j‖ ≤ ∫ v in (j : ℝ) * τ..((j : ℝ) + 1) * τ, ‖f v‖ :=
  intervalIntegral.norm_integral_le_integral_norm (by nlinarith)

/-- The generator on one cell. -/
theorem meshGen_eq_of_mem {f : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (ζ : ℂ) {j : ℕ} {v : ℝ}
    (hv : v ∈ Ico ((j : ℝ) * τ) (((j : ℝ) + 1) * τ)) :
    meshGen f τ ζ v = potMatrix ((cellInt f τ j / (τ : ℂ)) * ζ ^ j) := by
  simp only [meshGen, natFloor_div_eq hτ hv.1 hv.2]

theorem intervalIntegrable_meshGen_cell (f : ℝ → ℂ) {τ : ℝ} (hτ : 0 < τ) (ζ : ℂ) (j : ℕ) :
    IntervalIntegrable (meshGen f τ ζ) volume ((j : ℝ) * τ) (((j : ℝ) + 1) * τ) := by
  have hle : (j : ℝ) * τ ≤ ((j : ℝ) + 1) * τ := by nlinarith
  refine (intervalIntegrable_const
    (c := potMatrix ((cellInt f τ j / (τ : ℂ)) * ζ ^ j))).congr_ae ?_
  rw [uIoc_of_le hle]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    (countable_singleton (((j : ℝ) + 1) * τ)).ae_notMem _] with v hv hv'
  exact (meshGen_eq_of_mem hτ ζ ⟨hv.1.le, lt_of_le_of_ne hv.2 hv'⟩).symm

/-- A matrix `[[a, b w], [b w̄, a]]` with real `a, b` and `a² − b²|w|² = 1` preserves
`J = diag(1, −1)`. -/
theorem signJ_of_real_entries (w : ℂ) (a b : ℝ) (hab : a ^ 2 - b ^ 2 * ‖w‖ ^ 2 = 1) :
    (!![(a : ℂ), (b : ℂ) * w; (b : ℂ) * conj w, (a : ℂ)])ᴴ * signJ *
      !![(a : ℂ), (b : ℂ) * w; (b : ℂ) * conj w, (a : ℂ)] = signJ := by
  have hww : conj w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul']; push_cast; ring
  have hc : ((a ^ 2 - b ^ 2 * ‖w‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hab
  push_cast at hc hww
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [signJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  all_goals first
    | linear_combination hc - (b : ℂ) ^ 2 * hww
    | linear_combination -hc + (b : ℂ) ^ 2 * hww
    | ring

/-- The cell matrix preserves `J = diag(1, −1)`, since `cosh² − sinh² = 1`. -/
theorem cellMatrix_signJ (w : ℂ) (s : ℝ) :
    (cellMatrix w s)ᴴ * signJ * cellMatrix w s = signJ := by
  rw [cellMatrix_apply]
  refine signJ_of_real_entries w _ _ ?_
  have hsh : sinhDiv ‖w‖ s * ‖w‖ = Real.sinh (‖w‖ * s) := sinhDiv_mul_self
  calc Real.cosh (‖w‖ * s) ^ 2 - sinhDiv ‖w‖ s ^ 2 * ‖w‖ ^ 2
      = Real.cosh (‖w‖ * s) ^ 2 - (sinhDiv ‖w‖ s * ‖w‖) ^ 2 := by ring
    _ = 1 := by rw [hsh, Real.cosh_sq_sub_sinh_sq]

/-- A product of matrices preserving `J` preserves `J`. -/
theorem signJ_mul {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : Aᴴ * signJ * A = signJ)
    (hB : Bᴴ * signJ * B = signJ) : (A * B)ᴴ * signJ * (A * B) = signJ := by
  rw [Matrix.conjTranspose_mul]
  calc Bᴴ * Aᴴ * signJ * (A * B) = Bᴴ * (Aᴴ * signJ * A) * B := by simp only [Matrix.mul_assoc]
    _ = signJ := by rw [hA, hB]

/-- **The mesh evolution.** It exists on `[0, mτ]`, its values at the grid points are the
adjoints of the one-sided products, it is bounded by `exp (∑ |c_j|)`, and it preserves `J`. -/
theorem exists_meshEvolution (f : ℝ → ℂ) {τ : ℝ} (hτ : 0 < τ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (m : ℕ) :
    ∃ H : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      IsEvolution (meshGen f τ ζ) 0 ((m : ℝ) * τ) H ∧
      IntervalIntegrable (meshGen f τ ζ) volume 0 ((m : ℝ) * τ) ∧
      (∀ n ≤ m, H ((n : ℝ) * τ) = (nlft (meshSeq f τ) n ζ)ᴴ) ∧
      (∀ u ∈ Icc 0 ((m : ℝ) * τ),
        ‖H u‖ ≤ Real.exp (∑ i ∈ Finset.range m, ‖cellInt f τ i‖)) ∧
      ∀ u ∈ Icc 0 ((m : ℝ) * τ), (H u)ᴴ * signJ * H u = signJ := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨continuousOn_const, fun u hu => ?_⟩
      simp only [Nat.cast_zero, zero_mul] at hu
      have : u = 0 := le_antisymm hu.2 hu.1
      simp [this]
    · simp
    · intro n hn
      have : n = 0 := by omega
      simp [this, nlft_zero']
    · intro u _; simp
    · intro u _; simp
  | succ m ih =>
    obtain ⟨H, hH, hint, hval, hbound, hJ⟩ := ih
    set w : ℂ := (cellInt f τ m / (τ : ℂ)) * ζ ^ m with hw
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hmle : (m : ℝ) * τ ≤ ((m : ℝ) + 1) * τ := by nlinarith
    have h0m : (0 : ℝ) ≤ (m : ℝ) * τ := by positivity
    have hC : IsEvolution (meshGen f τ ζ) ((m : ℝ) * τ) (((m : ℝ) + 1) * τ)
        (fun u => cellMatrix w (u - (m : ℝ) * τ)) :=
      isEvolution_congr_Ico (fun v hv => (meshGen_eq_of_mem hτ ζ hv).symm)
        (isEvolution_cellMatrix w _ _)
    have hintAll := hint.trans (intervalIntegrable_meshGen_cell f hτ ζ m)
    have hzm : ‖ζ ^ m‖ = 1 := by rw [norm_pow, hζ, one_pow]
    have hwτ : ‖w‖ * τ = ‖cellInt f τ m‖ := by
      rw [hw, norm_mul, hzm, mul_one, norm_div, Complex.norm_real, Real.norm_of_nonneg hτ.le]
      field_simp
    refine ⟨fun u => if u ≤ (m : ℝ) * τ then H u else cellMatrix w (u - (m : ℝ) * τ) *
      H ((m : ℝ) * τ), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm1]
      exact hH.glue h0m hmle hintAll hC
    · rw [hm1]; exact hintAll
    · intro n hn
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hn) with hlt | heq
      · have hnm : (n : ℝ) * τ ≤ (m : ℝ) * τ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.1 hlt) hτ.le
        simp only [hnm, ↓reduceIte]
        exact hval n (Nat.lt_succ_iff.1 hlt)
      · subst heq
        rw [hm1]
        have hnot : ¬ ((m : ℝ) + 1) * τ ≤ (m : ℝ) * τ := by nlinarith
        simp only [hnot, ↓reduceIte]
        rw [show ((m : ℝ) + 1) * τ - (m : ℝ) * τ = τ by ring, hval m le_rfl,
          cellMatrix_eq_nlftFactor hζ hτ (α := meshSeq f τ) rfl,
          conjTranspose_nlft_succ _ _ hζ]
    · intro u hu
      rw [hm1] at hu
      have hsum : ∑ i ∈ Finset.range m, ‖cellInt f τ i‖ ≤
          ∑ i ∈ Finset.range (m + 1), ‖cellInt f τ i‖ := by
        rw [Finset.sum_range_succ]; linarith [norm_nonneg (cellInt f τ m)]
      by_cases hum : u ≤ (m : ℝ) * τ
      · simp only [hum, ↓reduceIte]
        exact (hbound u ⟨hu.1, hum⟩).trans (Real.exp_le_exp.2 hsum)
      · simp only [hum, ↓reduceIte]
        replace hum := (not_le.1 hum).le
        have hs : 0 ≤ u - (m : ℝ) * τ := by linarith
        refine (norm_mul_le _ _).trans ?_
        have h1 : ‖cellMatrix w (u - (m : ℝ) * τ)‖ ≤ Real.exp ‖cellInt f τ m‖ := by
          refine (norm_cellMatrix_le w hs).trans (Real.exp_le_exp.2 ?_)
          rw [← hwτ]
          exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) (norm_nonneg _)
        have h2 := hbound ((m : ℝ) * τ) ⟨h0m, le_rfl⟩
        calc ‖cellMatrix w (u - (m : ℝ) * τ)‖ * ‖H ((m : ℝ) * τ)‖
            ≤ Real.exp ‖cellInt f τ m‖ *
                Real.exp (∑ i ∈ Finset.range m, ‖cellInt f τ i‖) :=
              mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (∑ i ∈ Finset.range (m + 1), ‖cellInt f τ i‖) := by
              rw [← Real.exp_add, Finset.sum_range_succ, add_comm]
    · intro u hu
      rw [hm1] at hu
      by_cases hum : u ≤ (m : ℝ) * τ
      · simp only [hum, ↓reduceIte]
        exact hJ u ⟨hu.1, hum⟩
      · simp only [hum, ↓reduceIte]
        exact signJ_mul (cellMatrix_signJ _ _) (hJ _ ⟨h0m, le_rfl⟩)

end Sec13

end StrongCarleson
