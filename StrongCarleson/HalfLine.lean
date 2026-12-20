module

public import StrongCarleson.MeshScaling
public import StrongCarleson.ScatteringWellPosed

/-!
# Estimate (12.1) on the half-line `[0,∞)`

Section 12, Steps 3–4 of the proof of estimate (12.1), with estimate (1.6) of
Theorem 1.2 for one-sided sequences as the hypothesis `StrongEstimate C`.

* Step 3 (`hgt_le_liminf_gridMax`): for fixed `k` the mesh solutions converge uniformly on
  `[0,𝖱]` to the solution `Y(·,k)`, so the height of `Y₁₁(x,k)` at any `x ∈ [0,𝖱]` is at most
  the lower limit of the grid maxima (extended by zero outside their periods). Fatou's lemma
  and (12.3) give the estimate on `[0,𝖱]` (`lintegral_iSup_Icc_le`).
* Step 4: `𝖱 → ∞` by monotone convergence. The functions `k ↦ sup_{x ≤ 𝖱} log |Y₁₁(x,k)|²` are
  lower semicontinuous, hence measurable, because `Y(x,k)` is continuous in `k`.

The result is `halfLine_of_strongEstimate`, with the constant `πC`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix ComplexConjugate Matrix.Norms.L2Operator
open MeasureTheory Set Filter Topology

namespace StrongCarleson

namespace Sec13

open WeakCarleson (IsEvolution)

/-- **Step 3, pointwise.** The height of the solution at `x ∈ [0,𝖱]` is at most the lower
limit of the grid maxima of the mesh solutions. -/
theorem hgt_le_liminf_gridMax {F : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : IntervalIntegrable F volume 0 R) (k : ℝ) {Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hY : IsEvolution (scatGen F k) 0 R Y) {x : ℝ} (hx : x ∈ Icc 0 R) :
    hgt (Y x 0 0) ≤
      liminf (fun N => (periodSet (meshStep R N)).indicator (gridMax F R N) k) atTop := by
  obtain ⟨G, H, hG, hunif, hval, -⟩ := exists_mesh_limit hR hF k
  have hGY : G x = Y x := hG.unique (intervalIntegrable_scatGen hF k) hY x hx
  have hτ := meshStep_pos hR
  set n : ℕ → ℕ := fun N => ⌊x / meshStep R N⌋₊ with hn_def
  set xN : ℕ → ℝ := fun N => (n N : ℝ) * meshStep R N with hxN_def
  have hle : ∀ N, xN N ≤ x := fun N => by
    have := Nat.floor_le (div_nonneg hx.1 (hτ N).le)
    rwa [le_div_iff₀ (hτ N)] at this
  have hge : ∀ N, x - meshStep R N ≤ xN N := fun N => by
    have := (Nat.lt_floor_add_one (x / meshStep R N)).le
    rw [div_le_iff₀ (hτ N)] at this
    simp only [hxN_def, hn_def]
    linarith
  have hn : ∀ N, n N ≤ N + 1 := fun N => by
    refine Nat.floor_le_of_le ?_
    rw [div_le_iff₀ (hτ N), meshStep_mul]
    exact hx.2
  have hxN : Tendsto xN atTop (𝓝[Icc 0 R] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N =>
      ⟨mul_nonneg (Nat.cast_nonneg _) (hτ N).le, (hle N).trans hx.2⟩⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hge hle
    simpa using (tendsto_const_nhds (x := x)).sub (tendsto_meshStep R)
  have hlim : Tendsto (fun N => H N (xN N)) atTop (𝓝 (G x)) :=
    hunif.tendsto_comp (hG.1 x hx) hxN
  have hlim2 : Tendsto (fun N => hgt (H N (xN N) 0 0)) atTop (𝓝 (hgt (Y x 0 0))) := by
    rw [← hGY]
    exact ((continuous_hgt.comp (continuous_id.matrix_elem 0 0)).tendsto (G x)).comp hlim
  rw [← hlim2.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_mem_periodSet (tendsto_meshStep R) k] with N hN
  rw [indicator_of_mem hN, hval N (n N) (hn N), Matrix.conjTranspose_apply, ← starRingEnd_apply,
    hgt_conj]
  exact hgt_nlft_le_gridMax F R N k (hn N)

/-- **Step 3.** The estimate on `[0,𝖱]`. -/
theorem lintegral_iSup_Icc_le {C : ℝ} (hC : 0 < C) (h : StrongEstimate C) {F : ℝ → ℂ} {R : ℝ}
    (hR : 0 < R) (hF : IntervalIntegrable F volume 0 R)
    (hF2 : IntervalIntegrable (fun x => ‖F x‖ ^ 2) volume 0 R)
    {Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hY : ∀ k, IsEvolution (scatGen F k) 0 R (Y k)) :
    ∫⁻ k, ⨆ x ∈ Icc (0 : ℝ) R, hgt (Y k x 0 0) ≤
      ENNReal.ofReal (Real.pi * C * ∫ x in (0 : ℝ)..R, ‖F x‖ ^ 2) := by
  calc ∫⁻ k, ⨆ x ∈ Icc (0 : ℝ) R, hgt (Y k x 0 0)
      ≤ ∫⁻ k, liminf (fun N => (periodSet (meshStep R N)).indicator (gridMax F R N) k) atTop :=
        lintegral_mono fun k => iSup₂_le fun x hx => hgt_le_liminf_gridMax hR hF k (hY k) hx
    _ ≤ liminf (fun N => ∫⁻ k, (periodSet (meshStep R N)).indicator (gridMax F R N) k) atTop :=
        lintegral_liminf_le fun N =>
          (measurable_gridMax F R N).indicator (measurableSet_periodSet _)
    _ ≤ ENNReal.ofReal (Real.pi * C * ∫ x in (0 : ℝ)..R, ‖F x‖ ^ 2) := by
        refine (liminf_le_liminf (Eventually.of_forall fun N =>
          lintegral_gridMax_le hC h hR hF hF2 N)).trans ?_
        rw [liminf_const]

/-- The supremum of the heights over `[0,𝖱]` is a measurable function of `k`. -/
theorem measurable_iSup_Icc {F : ℝ → ℂ} {R : ℝ} (hF : IntervalIntegrable F volume 0 R)
    {Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hY : ∀ k, IsEvolution (scatGen F k) 0 R (Y k)) :
    Measurable fun k => ⨆ x ∈ Icc (0 : ℝ) R, hgt (Y k x 0 0) :=
  (lowerSemicontinuous_biSup fun _ hx => (continuous_hgt.comp
    ((continuous_param hF hY hx).matrix_elem 0 0)).lowerSemicontinuous).measurable

/-- A function in `L²(0,∞)` is integrable on `[0,𝖱]`. -/
theorem intervalIntegrable_of_memLp_Ioi {F : ℝ → ℂ} (hF : MemLp F 2 (volume.restrict (Ioi 0)))
    {R : ℝ} (hR : 0 ≤ R) : IntervalIntegrable F volume 0 R := by
  have h1 : MemLp F 2 (volume.restrict (Ioc 0 R)) :=
    hF.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  have h2 : Integrable F (volume.restrict (Ioc 0 R)) :=
    memLp_one_iff_integrable.1 (h1.mono_exponent (by norm_num))
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2 h2

end Sec13

open Sec13 in
/-- **Estimate (12.1)**, for `s = 0`, with the constant `πC`, where `C` is a constant in
estimate (1.6) of Theorem 1.2 for one-sided sequences: for `F ∈ L²(0,∞)` and the solutions `Y(·,k)` of
`∂ₓY = 𝒲(x,k)Y`, `Y(0,k) = I` on `[0,∞)`, `∫_ℝ sup_{x≥0} log|Y₁₁(x,k)|² dk ≤ πC ∫_0^∞ |F|²`. -/
theorem halfLine_of_strongEstimate {C : ℝ} (hC : 0 < C) (h : StrongEstimate C) :
    ∀ F : ℝ → ℂ, MemLp F 2 (volume.restrict (Set.Ioi 0)) →
      ∀ Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ, (∀ k, IsScattering F k 0 (Set.Ici 0) (Y k)) →
        ∫⁻ k : ℝ, ⨆ x : ℝ, ⨆ _ : 0 ≤ x, ENNReal.ofReal (Real.log (‖Y k x 0 0‖ ^ 2)) ≤
          ENNReal.ofReal (Real.pi * C * ∫ x in Set.Ioi 0, ‖F x‖ ^ 2) := by
  intro F hF Y hY
  have hsq : IntegrableOn (fun x => ‖F x‖ ^ 2) (Ioi 0) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hF2loc : ∀ R : ℝ, 0 ≤ R → IntervalIntegrable (fun x => ‖F x‖ ^ 2) volume 0 R :=
    fun R hR => (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2
      (hsq.mono_set Ioc_subset_Ioi_self)
  have hev : ∀ (R : ℝ) (k : ℝ), WeakCarleson.IsEvolution (scatGen F k) 0 R (Y k) :=
    fun R k => (hY k).isEvolution Icc_subset_Ici_self
  set g : ℕ → ℝ → ℝ≥0∞ := fun n k => ⨆ x ∈ Icc (0 : ℝ) ((n : ℝ) + 1), hgt (Y k x 0 0) with hg
  have hgm : ∀ n, Measurable (g n) := fun n =>
    measurable_iSup_Icc (intervalIntegrable_of_memLp_Ioi hF (by positivity)) (hev _)
  have hmono : Monotone g := fun a b hab k => biSup_mono fun x hx =>
    ⟨hx.1, hx.2.trans (by have : (a : ℝ) ≤ b := by exact_mod_cast hab
                          linarith)⟩
  have hbound : ∀ n, ∫⁻ k, g n k ≤
      ENNReal.ofReal (Real.pi * C * ∫ x in Ioi 0, ‖F x‖ ^ 2) := by
    intro n
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine (lintegral_iSup_Icc_le hC h hR (intervalIntegrable_of_memLp_Ioi hF hR.le)
      (hF2loc _ hR.le) (hev _)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [intervalIntegral.integral_of_le hR.le]
    exact setIntegral_mono_set hsq (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall fun x hx => Ioc_subset_Ioi_self hx)
  calc ∫⁻ k : ℝ, ⨆ x : ℝ, ⨆ _ : 0 ≤ x, ENNReal.ofReal (Real.log (‖Y k x 0 0‖ ^ 2))
      ≤ ∫⁻ k, ⨆ n, g n k := by
        refine lintegral_mono fun k => iSup₂_le fun x hx => ?_
        refine le_trans ?_ (le_iSup (fun n => g n k) ⌈x⌉₊)
        exact le_biSup (fun x => hgt (Y k x 0 0))
          ⟨hx, (Nat.le_ceil x).trans (by linarith)⟩
    _ = ⨆ n, ∫⁻ k, g n k := lintegral_iSup hgm hmono
    _ ≤ ENNReal.ofReal (Real.pi * C * ∫ x in Ioi 0, ‖F x‖ ^ 2) := iSup_le hbound

end StrongCarleson
