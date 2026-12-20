module

public import StrongCarleson.MeshHeight

/-!
# From the circle to the line: the mesh estimate (13.1)

Section 13, Step 2 of the proof of estimate (1.2) of Theorem 1.1. The grid phase `ζ = e^{2ikτ}` is
the point `kτ/π mod 1` of the circle. As `k` runs over one period, `ζ` runs once over the circle and
`dm = (τ/π) dk`. Together with estimate (1.8) and the bound for the entropy of the mesh parameters
this gives (13.1): the integral over one period of the grid maximum of the heights is at most `πC
∫_0^𝖱 |F|²` (`lintegral_gridMax_le`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix ComplexConjugate Matrix.Norms.L2Operator
open MeasureTheory Set Filter Topology

namespace StrongCarleson

namespace Sec13

/-- The circle point `kτ/π mod 1`. -/
def gridPoint (k τ : ℝ) : UnitAddCircle := ((k * τ / Real.pi : ℝ) : UnitAddCircle)

theorem circ_gridPoint (k τ : ℝ) : circ (gridPoint k τ) = gridPhase k τ := by
  rw [circ, gridPoint, AddCircle.toCircle_apply_mk, Circle.coe_exp, gridPhase]
  congr 1
  push_cast
  field_simp

theorem measurable_coe_circle : Measurable ((↑) : ℝ → UnitAddCircle) :=
  (AddCircle.continuous_mk' (1 : ℝ)).measurable

theorem measurable_gridPoint (τ : ℝ) : Measurable fun k => gridPoint k τ :=
  measurable_coe_circle.comp (by fun_prop)

theorem volume_unitAddCircle' : (volume : Measure UnitAddCircle) = mT := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]; simp

/-- One period of `k ↦ e^{2ikτ}`: the interval `(−π/(2τ), π/(2τ)]`. -/
def periodSet (τ : ℝ) : Set ℝ := {k | τ / Real.pi * k ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)}

theorem measurableSet_periodSet (τ : ℝ) : MeasurableSet (periodSet τ) :=
  measurableSet_Ioc.preimage (measurable_const_mul _)

/-- Every `k` lies in the periods of all fine meshes. -/
theorem eventually_mem_periodSet {τ : ℕ → ℝ} (hτ0 : Tendsto τ atTop (𝓝 0)) (k : ℝ) :
    ∀ᶠ N in atTop, k ∈ periodSet (τ N) := by
  have h : Tendsto (fun N => τ N / Real.pi * k) atTop (𝓝 0) := by
    simpa using (hτ0.div_const Real.pi).mul_const k
  have hmem : Ioo (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [h.eventually hmem] with N hN
  exact ⟨hN.1, by have := hN.2; norm_num; linarith⟩

/-- **Change of variables** `dm = (τ/π) dk` over one period. -/
theorem lintegral_periodSet {τ : ℝ} (hτ : 0 < τ) {φ : UnitAddCircle → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ k, (periodSet τ).indicator (fun k => φ (gridPoint k τ)) k =
      ENNReal.ofReal (Real.pi / τ) * ∫⁻ x, φ x ∂mT := by
  set c := τ / Real.pi with hcdef
  have hc : 0 < c := div_pos hτ Real.pi_pos
  set W := Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)
  set G : ℝ → ℝ≥0∞ := W.indicator fun y => φ (y : UnitAddCircle)
  have hG : Measurable G := (hφ.comp measurable_coe_circle).indicator measurableSet_Ioc
  have e : ∀ k, (periodSet τ).indicator (fun k => φ (gridPoint k τ)) k = G (c * k) := by
    intro k
    have hgp : gridPoint k τ = ((c * k : ℝ) : UnitAddCircle) := by
      rw [gridPoint]; congr 1; rw [hcdef]; ring
    by_cases hk : k ∈ periodSet τ
    · rw [indicator_of_mem hk]
      simp only [G]
      rw [indicator_of_mem (show c * k ∈ W from hk), hgp]
    · rw [indicator_of_notMem hk]
      simp only [G]
      rw [indicator_of_notMem (show c * k ∉ W from hk)]
  simp_rw [e]
  rw [← lintegral_map hG (measurable_const_mul c), Real.map_volume_mul_left hc.ne',
    lintegral_smul_measure, lintegral_indicator measurableSet_Ioc,
    (UnitAddCircle.measurePreserving_mk (-1 / 2)).lintegral_comp hφ, volume_unitAddCircle',
    smul_eq_mul, abs_of_pos (inv_pos.2 hc), inv_div]

/-- The maximum over the grid of the heights of the mesh solution `Y_τ(nτ, k)`, `0 ≤ n ≤ N + 1`,
for the mesh `τ = 𝖱/(N+1)`. -/
def gridMax (F : ℝ → ℂ) (R : ℝ) (N : ℕ) (k : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (maxHeight (meshSeq F (meshStep R N)) (N + 1) (gridPoint k (meshStep R N)))

theorem measurable_gridMax (F : ℝ → ℂ) (R : ℝ) (N : ℕ) : Measurable (gridMax F R N) :=
  ((continuous_maxHeight (N + 1) fun j _ => meshSeq_in_disk F _ j).measurable.comp
    (measurable_gridPoint _)).ennreal_ofReal

/-- The height of the product at a grid point is at most the grid maximum. -/
theorem hgt_nlft_le_gridMax (F : ℝ → ℂ) (R : ℝ) (N : ℕ) (k : ℝ) {n : ℕ} (hn : n ≤ N + 1) :
    hgt (nlft (meshSeq F (meshStep R N)) n (gridPhase k (meshStep R N)) 0 0) ≤
      gridMax F R N k := by
  rw [← circ_gridPoint, ← ofReal_height]
  exact ENNReal.ofReal_le_ofReal (height_le_maxHeight _ hn _)

/-- **Estimate (13.1).** -/
theorem lintegral_gridMax_le {C : ℝ} (hC : 0 < C) (h : StrongEstimate C) {F : ℝ → ℂ} {R : ℝ}
    (hR : 0 < R) (hF : IntervalIntegrable F volume 0 R)
    (hF2 : IntervalIntegrable (fun x => ‖F x‖ ^ 2) volume 0 R) (N : ℕ) :
    ∫⁻ k, (periodSet (meshStep R N)).indicator (gridMax F R N) k ≤
      ENNReal.ofReal (Real.pi * C * ∫ x in (0 : ℝ)..R, ‖F x‖ ^ 2) := by
  set τ := meshStep R N
  have hτ : 0 < τ := meshStep_pos hR N
  set α := meshSeq F τ
  have hα : ∀ j < N + 1, ‖α j‖ < 1 := fun j _ => meshSeq_in_disk F τ j
  have hφ : Measurable fun x => ENNReal.ofReal (maxHeight α (N + 1) x) :=
    (continuous_maxHeight (N + 1) hα).measurable.ennreal_ofReal
  have hent : entropy α (N + 1) ≤ τ * ∫ x in (0 : ℝ)..R, ‖F x‖ ^ 2 := by
    have := entropy_meshSeq_le hτ (N + 1) (by rw [meshStep_mul]; exact hF)
      (by rw [meshStep_mul]; exact hF2)
    rwa [meshStep_mul] at this
  calc ∫⁻ k, (periodSet τ).indicator (gridMax F R N) k
      = ENNReal.ofReal (Real.pi / τ) * ∫⁻ x, ENNReal.ofReal (maxHeight α (N + 1) x) ∂mT :=
        lintegral_periodSet hτ hφ
    _ ≤ ENNReal.ofReal (Real.pi / τ) *
          ENNReal.ofReal (C * (τ * ∫ x in (0 : ℝ)..R, ‖F x‖ ^ 2)) := by
        gcongr
        exact (lintegral_maxHeight_le h (N + 1) hα).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hent hC.le))
    _ = ENNReal.ofReal (Real.pi * C * ∫ x in (0 : ℝ)..R, ‖F x‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

end Sec13

end StrongCarleson
