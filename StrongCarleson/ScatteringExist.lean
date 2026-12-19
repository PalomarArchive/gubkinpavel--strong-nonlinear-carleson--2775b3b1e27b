module

public import StrongCarleson.ScatteringBasic

/-!
# Existence, a priori bounds and dependence on the spectral parameter

Section 13. For a potential integrable on `[p,q]` the equation `∂ₓY = 𝒲(x,k) Y`, `Y(p) = I`
has a solution on `[p,q]`: it is the limit of the mesh solutions (after a translation of `[p,q]`
to `[0, q − p]`). Solutions are bounded by a constant depending only on `|F|`, and for a fixed
`x` the solution depends continuously on the spectral parameter `k` (Grönwall).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator Interval
open MeasureTheory Set Filter Topology

namespace StrongCarleson

namespace Sec13

open WeakCarleson (IsEvolution)

/-- **Existence of the solution** on `[p,q]` for a potential integrable on `[p,q]`. -/
theorem exists_isEvolution_scatGen {F : ℝ → ℂ} {p q : ℝ} (hpq : p ≤ q)
    (hF : IntervalIntegrable F volume p q) (k : ℝ) :
    ∃ G, IsEvolution (scatGen F k) p q G := by
  rcases hpq.eq_or_lt with rfl | hlt
  · refine ⟨fun _ => 1, continuousOn_const, fun u hu => ?_⟩
    have : u = p := le_antisymm hu.2 hu.1
    simp [this]
  set f : ℝ → ℂ := fun s => F (p + s) * Complex.exp (2 * Complex.I * k * ((p + s : ℝ) : ℂ))
    with hf
  have hg : IntervalIntegrable (fun v : ℝ => F v * Complex.exp (2 * Complex.I * k * v))
      volume p q :=
    hF.mul_continuousOn (by fun_prop : Continuous fun v : ℝ =>
      Complex.exp (2 * Complex.I * k * v)).continuousOn
  have hfI : IntervalIntegrable f volume 0 (q - p) := by
    have := hg.comp_add_left p
    simpa [f] using this
  obtain ⟨G, -, hG, -, -, -⟩ := exists_mesh_limit (sub_pos.2 hlt) hfI 0
  have e : (fun s => scatGen F k (p + s)) = scatGen f 0 := by
    funext s; simp [scatGen, f]
  exact ⟨fun u => G (u - p), isEvolution_shift (by rw [e]; exact hG)⟩

/-- A priori bound for evolutions whose generators are dominated by a fixed weight. -/
theorem exists_bound_of_dominated {a : ℝ → ℝ} {p q : ℝ} (ha : IntervalIntegrable a volume p q)
    (ha0 : ∀ x, 0 ≤ a x) :
    ∃ K : ℝ, ∀ (B G : ℝ → Matrix (Fin 2) (Fin 2) ℂ), IntervalIntegrable B volume p q →
      IsEvolution B p q G → (∀ v, ‖B v‖ ≤ a v) → ∀ u ∈ Icc p q, ‖G u‖ ≤ K := by
  obtain ⟨K, -, hK⟩ := WeakCarleson.exists_gronwall_const ha ha0
  refine ⟨K * 1, fun B G hB hG hBa => hK (fun u => ‖G u‖) 1 hG.1.norm
    (fun _ _ => norm_nonneg _) fun u hu => ?_⟩
  have hpq : p ≤ q := hu.1.trans hu.2
  have hGc : ContinuousOn G (uIcc p u) := hG.1.mono (by
    rw [uIcc_of_le hu.1]; exact Icc_subset_Icc le_rfl hu.2)
  rw [hG.2 u hu]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  gcongr
  refine intervalIntegral.norm_integral_le_of_norm_le hu.1 (Eventually.of_forall fun v _ => ?_)
    ((WeakCarleson.intervalIntegrable_of_le hpq ha le_rfl hu.1 hu.2).mul_continuousOn hGc.norm)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hBa v) (norm_nonneg _))

theorem norm_scatGen_sub_le (F : ℝ → ℂ) (k k₀ t : ℝ) :
    ‖scatGen F k t - scatGen F k₀ t‖ ≤ ‖F t‖ * (2 * |k - k₀| * |t|) := by
  rw [scatGen, scatGen, potMatrix_sub, ← mul_sub]
  refine (norm_potMatrix_le _).trans ?_
  rw [norm_mul, exp_two_I_mul, exp_two_I_mul]
  refine mul_le_mul_of_nonneg_left ((norm_exp_sub_exp_le _ _).trans (le_of_eq ?_)) (norm_nonneg _)
  rw [show 2 * k * t - 2 * k₀ * t = 2 * (k - k₀) * t by ring, abs_mul, abs_mul, abs_two]

/-- **Continuity in the spectral parameter.** For a fixed `x ∈ [0,𝖱]` the solution `Y(x,k)`
is continuous in `k`. -/
theorem continuous_param {F : ℝ → ℂ} {R : ℝ} (hF : IntervalIntegrable F volume 0 R)
    {Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hY : ∀ k, IsEvolution (scatGen F k) 0 R (Y k))
    {x : ℝ} (hx : x ∈ Icc 0 R) : Continuous fun k => Y k x := by
  have hR : 0 ≤ R := hx.1.trans hx.2
  obtain ⟨K₂, hK₂⟩ := exists_bound_of_dominated hF.norm (fun v => norm_nonneg (F v))
  have hYb : ∀ k, ∀ u ∈ Icc 0 R, ‖Y k u‖ ≤ K₂ := fun k =>
    hK₂ _ _ (intervalIntegrable_scatGen hF k) (hY k) (norm_scatGen_le F k)
  rw [continuous_iff_continuousAt]
  intro k₀
  obtain ⟨K, hK0, hK⟩ := WeakCarleson.exists_stability_const (intervalIntegrable_scatGen hF k₀)
  set C := ∫ t in (0 : ℝ)..R, ‖F t‖
  have hK₂0 : 0 ≤ K₂ := (norm_nonneg _).trans (hYb k₀ 0 ⟨le_rfl, hR⟩)
  have hbound : ∀ k, ‖Y k x - Y k₀ x‖ ≤ K * (K₂ * (2 * |k - k₀| * R * C)) := by
    intro k
    have := hK _ _ _ _ K₂ K₂ (intervalIntegrable_scatGen hF k) (intervalIntegrable_scatGen hF k₀)
      (hY k) (hY k₀) (hYb k) (hYb k₀) x hx
    simp only [sub_self, norm_zero, intervalIntegral.integral_zero, mul_zero, add_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK₂0) hK0)
    calc ∫ t in (0 : ℝ)..R, ‖scatGen F k t - scatGen F k₀ t‖
        ≤ ∫ t in (0 : ℝ)..R, (2 * |k - k₀| * R) * ‖F t‖ := by
          refine intervalIntegral.integral_mono_on hR ((intervalIntegrable_scatGen hF k).sub
            (intervalIntegrable_scatGen hF k₀)).norm (hF.norm.const_mul _) fun t ht => ?_
          refine (norm_scatGen_sub_le F k k₀ t).trans ?_
          rw [abs_of_nonneg ht.1]
          have := mul_nonneg (mul_nonneg (norm_nonneg (F t)) (abs_nonneg (k - k₀)))
            (sub_nonneg.2 ht.2)
          linarith
      _ = 2 * |k - k₀| * R * C := intervalIntegral.integral_const_mul _ _
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) hbound ?_
  have hc : Continuous fun k : ℝ => K * (K₂ * (2 * |k - k₀| * R * C)) := by fun_prop
  simpa using hc.tendsto k₀

theorem intervalIntegrable_reflect {F : ℝ → ℂ} {a b : ℝ} (h : IntervalIntegrable F volume a b) :
    IntervalIntegrable (fun s => -F (-s)) volume (-a) (-b) :=
  ((IntervalIntegrable.iff_comp_neg (by finiteness)).1 h).neg

end Sec13

end StrongCarleson
