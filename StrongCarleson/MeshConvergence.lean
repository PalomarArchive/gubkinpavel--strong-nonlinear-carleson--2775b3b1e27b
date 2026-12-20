module

public import StrongCarleson.MeshAverages

/-!
# The mesh generators converge in `L¹`, and the mesh solutions converge uniformly

Section 13, Step 3 of the proof of estimate (1.2) of Theorem 1.1. With `ζ = e^{2ikτ}` the mesh
generator on the cell `j` is `X((c_j/τ) e^{2ik·jτ})`, while the generator of Section 13 is `X(f(v)
e^{2ikv})`. Their difference is at most `|avg f − f| + 2|k|τ |f|`, which tends to zero in `L¹(0,𝖱)`.
By the stability of evolutions (Grönwall), the mesh solutions on the meshes `τ_N = 𝖱/(N+1)` converge
uniformly on `[0,𝖱]` to a solution of the equation of Section 13 (`exists_mesh_limit`).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator Interval
open MeasureTheory Set Filter Topology

namespace StrongCarleson

namespace Sec13

open WeakCarleson (IsEvolution)

/-- The grid phase `ζ = e^{2ikτ}`. -/
def gridPhase (k τ : ℝ) : ℂ := Complex.exp (2 * Complex.I * k * τ)

theorem exp_two_I_mul (k v : ℝ) :
    Complex.exp (2 * Complex.I * k * v) = Complex.exp (((2 * k * v : ℝ) : ℂ) * Complex.I) := by
  congr 1; push_cast; ring

theorem norm_exp_two_I_mul (k v : ℝ) : ‖Complex.exp (2 * Complex.I * k * v)‖ = 1 := by
  rw [exp_two_I_mul, Complex.norm_exp_ofReal_mul_I]

theorem norm_gridPhase (k τ : ℝ) : ‖gridPhase k τ‖ = 1 := norm_exp_two_I_mul k τ

theorem gridPhase_pow (k τ : ℝ) (j : ℕ) :
    gridPhase k τ ^ j = Complex.exp (2 * Complex.I * k * (((j : ℝ) * τ : ℝ) : ℂ)) := by
  rw [gridPhase, ← Complex.exp_natCast_mul]
  congr 1; push_cast; ring

theorem norm_exp_sub_exp_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)

theorem norm_scatGen_le (f : ℝ → ℂ) (k v : ℝ) : ‖scatGen f k v‖ ≤ ‖f v‖ := by
  refine (norm_potMatrix_le _).trans ?_
  rw [norm_mul, norm_exp_two_I_mul, mul_one]

theorem intervalIntegrable_scatGen {f : ℝ → ℂ} {p q : ℝ} (hf : IntervalIntegrable f volume p q)
    (k : ℝ) : IntervalIntegrable (scatGen f k) volume p q := by
  refine hf.norm.mono_fun ?_ (Eventually.of_forall fun v => ?_)
  · have hm : AEStronglyMeasurable (fun v => f v * Complex.exp (2 * Complex.I * k * v))
        (volume.restrict (Ι p q)) :=
      hf.def'.aestronglyMeasurable.mul (by fun_prop : Continuous fun v : ℝ =>
        Complex.exp (2 * Complex.I * k * v)).aestronglyMeasurable
    exact continuous_potMatrix.comp_aestronglyMeasurable hm
  · simp only [norm_norm]
    exact norm_scatGen_le f k v

theorem meshGen_eq (f : ℝ → ℂ) (τ : ℝ) (ζ : ℂ) (v : ℝ) :
    meshGen f τ ζ v = potMatrix (cellAvg f τ v * ζ ^ ⌊v / τ⌋₊) := rfl

/-- The pointwise comparison of the mesh generator and the generator of Section 13. -/
theorem norm_meshGen_sub_scatGen_le (f : ℝ → ℂ) {τ : ℝ} (hτ : 0 < τ) (k : ℝ) {v : ℝ}
    (hv : 0 ≤ v) :
    ‖meshGen f τ (gridPhase k τ) v - scatGen f k v‖ ≤
      ‖cellAvg f τ v - f v‖ + 2 * |k| * τ * ‖f v‖ := by
  rw [meshGen_eq, scatGen, potMatrix_sub]
  refine (norm_potMatrix_le _).trans ?_
  set j := ⌊v / τ⌋₊
  set Z := gridPhase k τ ^ j
  set Ev := Complex.exp (2 * Complex.I * k * v)
  have hZ : ‖Z‖ = 1 := by simp only [Z]; rw [norm_pow, norm_gridPhase, one_pow]
  have hid : cellAvg f τ v * Z - f v * Ev = (cellAvg f τ v - f v) * Z + f v * (Z - Ev) := by ring
  have hZE : ‖Z - Ev‖ ≤ 2 * |k| * τ := by
    have h1 : (j : ℝ) ≤ v / τ := Nat.floor_le (div_nonneg hv hτ.le)
    have h2 : v / τ < j + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hτ] at h1
    rw [div_lt_iff₀ hτ] at h2
    simp only [Z, Ev]
    rw [gridPhase_pow, exp_two_I_mul, exp_two_I_mul]
    refine (norm_exp_sub_exp_le _ _).trans ?_
    have hpos : 0 ≤ v - (j : ℝ) * τ := by linarith
    have hle : v - (j : ℝ) * τ ≤ τ := by nlinarith
    rw [show 2 * k * ((j : ℝ) * τ) - 2 * k * v = -(2 * k * (v - (j : ℝ) * τ)) by ring,
      abs_neg, abs_mul, abs_mul, abs_two, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hZ, mul_one]
  have := mul_le_mul_of_nonneg_left hZE (norm_nonneg (f v))
  linarith

theorem intervalIntegrable_cellAvg (f : ℝ → ℂ) {τ : ℝ} (hτ : 0 < τ) (m : ℕ) :
    IntervalIntegrable (cellAvg f τ) volume 0 ((m : ℝ) * τ) := by
  refine intervalIntegrable_of_cells m fun i _ => ?_
  have hle : (i : ℝ) * τ ≤ ((i : ℝ) + 1) * τ := by nlinarith
  refine (intervalIntegrable_const (c := cellInt f τ i / (τ : ℂ))).congr_ae ?_
  rw [uIoc_of_le hle]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    (countable_singleton (((i : ℝ) + 1) * τ)).ae_notMem _] with v hv hv'
  exact (cellAvg_eq hτ ⟨hv.1.le, lt_of_le_of_ne hv.2 hv'⟩).symm

theorem intervalIntegrable_meshGen (f : ℝ → ℂ) {τ : ℝ} (hτ : 0 < τ) (ζ : ℂ) (m : ℕ) :
    IntervalIntegrable (meshGen f τ ζ) volume 0 ((m : ℝ) * τ) :=
  intervalIntegrable_of_cells m fun i _ => intervalIntegrable_meshGen_cell f hτ ζ i

/-- **The mesh generators converge to the generator of Section 13 in `L¹(0,𝖱)`.** -/
theorem tendsto_integral_meshGen_sub {f : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : IntervalIntegrable f volume 0 R) (k : ℝ) {τ : ℕ → ℝ} (hτ : ∀ n, 0 < τ n)
    (hτ0 : Tendsto τ atTop (𝓝 0)) (hgrid : ∀ n, ∃ m : ℕ, R = (m : ℝ) * τ n) :
    Tendsto (fun n => ∫ v in (0 : ℝ)..R, ‖meshGen f (τ n) (gridPhase k (τ n)) v - scatGen f k v‖)
      atTop (𝓝 0) := by
  have hcell := tendsto_integral_cellAvg_sub hR hf hτ hτ0 hgrid
  set C := ∫ v in (0 : ℝ)..R, ‖f v‖
  have hb : Tendsto (fun n => (∫ v in (0 : ℝ)..R, ‖cellAvg f (τ n) v - f v‖) +
      2 * |k| * τ n * C) atTop (𝓝 0) := by
    simpa using hcell.add ((tendsto_const_nhds.mul hτ0).mul_const C)
  refine squeeze_zero (fun n =>
    intervalIntegral.integral_nonneg hR fun _ _ => norm_nonneg _) (fun n => ?_) hb
  obtain ⟨m, hq⟩ := hgrid n
  have hmesh := intervalIntegrable_meshGen f (hτ n) (gridPhase k (τ n)) m
  rw [← hq] at hmesh
  have hcavg := intervalIntegrable_cellAvg f (hτ n) m
  rw [← hq] at hcavg
  have i1 : IntervalIntegrable (fun v => ‖meshGen f (τ n) (gridPhase k (τ n)) v -
      scatGen f k v‖) volume 0 R := (hmesh.sub (intervalIntegrable_scatGen hf k)).norm
  have i2 : IntervalIntegrable (fun v => ‖cellAvg f (τ n) v - f v‖ + 2 * |k| * τ n * ‖f v‖)
      volume 0 R := (hcavg.sub hf).norm.add (hf.norm.const_mul _)
  refine (intervalIntegral.integral_mono_on hR i1 i2 fun v hv =>
    norm_meshGen_sub_scatGen_le f (hτ n) k hv.1).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add (hcavg.sub hf).norm (hf.norm.const_mul _),
    intervalIntegral.integral_const_mul]

/-- The sum of the cell integrals is bounded by the integral of `|f|`. -/
theorem sum_norm_cellInt_le {f : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (m : ℕ)
    (hf : IntervalIntegrable f volume 0 ((m : ℝ) * τ)) :
    ∑ i ∈ Finset.range m, ‖cellInt f τ i‖ ≤ ∫ v in (0 : ℝ)..(m : ℝ) * τ, ‖f v‖ := by
  rw [integral_eq_sum_cells (Φ := fun v => ‖f v‖) m fun i hi =>
    (intervalIntegrable_cell hτ hi hf).norm]
  exact Finset.sum_le_sum fun i _ => norm_cellInt_le f hτ i

/-- The mesh size `τ_N = 𝖱/(N+1)` of the mesh with `N + 1` cells on `[0,𝖱]`. -/
def meshStep (R : ℝ) (N : ℕ) : ℝ := R / ((N + 1 : ℕ) : ℝ)

theorem meshStep_pos {R : ℝ} (hR : 0 < R) (N : ℕ) : 0 < meshStep R N := by
  unfold meshStep; positivity

theorem tendsto_meshStep (R : ℝ) : Tendsto (meshStep R) atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat R).comp (tendsto_add_atTop_nat 1)

theorem meshStep_mul (R : ℝ) (N : ℕ) : ((N + 1 : ℕ) : ℝ) * meshStep R N = R := by
  unfold meshStep
  have : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- **The mesh limit.** For a potential integrable on `[0,𝖱]` the mesh solutions `H N` on the
meshes `τ_N = 𝖱/(N+1)` converge uniformly on `[0,𝖱]` to a solution `G` of the equation of
Section 13. At the grid points `H N` is the adjoint of the product (1.5). The mesh solutions
preserve `J = diag(1, −1)`, hence so does `G` (Step 3: `G` takes values in `SU(1,1)`). -/
theorem exists_mesh_limit {f : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : IntervalIntegrable f volume 0 R) (k : ℝ) :
    ∃ (G : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (H : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      IsEvolution (scatGen f k) 0 R G ∧ TendstoUniformlyOn H G atTop (Icc 0 R) ∧
      (∀ N : ℕ, ∀ n : ℕ, n ≤ N + 1 → H N ((n : ℝ) * meshStep R N) =
        (nlft (meshSeq f (meshStep R N)) n (gridPhase k (meshStep R N)))ᴴ) ∧
      ∀ u ∈ Icc 0 R, (G u)ᴴ * signJ * G u = signJ := by
  have hτ : ∀ N, 0 < meshStep R N := meshStep_pos hR
  have hex := fun N => exists_meshEvolution f (hτ N) (norm_gridPhase k (meshStep R N)) (N + 1)
  choose H hH hB hval hbound hJ using hex
  simp only [meshStep_mul] at hH hB hbound hJ
  set M := Real.exp (∫ v in (0 : ℝ)..R, ‖f v‖)
  have hM : ∀ N, ∀ u ∈ Icc 0 R, ‖H N u‖ ≤ M := by
    intro N u hu
    refine (hbound N u hu).trans (Real.exp_le_exp.2 ?_)
    have := sum_norm_cellInt_le (hτ N) (N + 1) (by rw [meshStep_mul]; exact hf)
    rwa [meshStep_mul] at this
  have hconv := tendsto_integral_meshGen_sub hR.le hf k hτ (tendsto_meshStep R)
    fun N => ⟨N + 1, (meshStep_mul R N).symm⟩
  obtain ⟨G, hG, hunif⟩ := WeakCarleson.exists_isEvolution_of_tendsto
    (intervalIntegrable_scatGen hf k) hB hH hM hconv hR.le
  refine ⟨G, H, hG, hunif, hval, fun u hu => ?_⟩
  have hcont : Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => Mᴴ * signJ * M :=
    (continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id
  have hlim := (hcont.tendsto (G u)).comp (hunif.tendsto_at hu)
  refine tendsto_nhds_unique hlim ?_
  exact tendsto_const_nhds.congr fun N => (hJ N u hu).symm

end Sec13

end StrongCarleson
