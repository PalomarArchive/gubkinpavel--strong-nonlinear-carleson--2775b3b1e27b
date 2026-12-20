module

public import StrongCarleson.Line

/-!
# The transfer `G_{[s,t)}` on the line

Section 12 in terms of the transfer `G_{[s,t)}(k) = lineTransfer F s t k` and its upper left
entry `a_{[s,t)}(k)`.

* `lineTransfer_eq`, `lineTransfer_wellPosed'`: `lineTransfer F s t k` is the value at `t` of
  the unique solution on `[s,t]` started at `I` in `s`.
* `lineTransfer_congr`: the transfer depends only on the values of `F` on `(s,t]` up to a null
  set.
* `signJ_of_isEvolution`: every solution preserves `J = diag(1, −1)`, that is, takes values in
  `SU(1,1)` (Step 3 of the proof of estimate (1.2) of Theorem 1.1), by the mesh limit.
* `norm_lineTransfer_reflect`: `|a_{[s,t)}(k)| = |a♮_{[−t,−s)}(−k)|` for the reflected potential
  `F♮(x) = −F(−x)`, since `G_{[s,t)}(k) = G♮_{[−t,−s)}(−k)⁻¹` and `G ∈ SU(1,1)`.
* `lineStrong_of_strongEstimate`: Theorem 1.1, estimate (1.2), `∫ sup_{t>s} log|a_{[s,t)}|² ≤ πC
  ∫_s^∞ |F|²`.
* `lineStrongLeft_of_strongEstimate`: Theorem 1.1, estimate (1.3), `∫ sup_{s<t} log|a_{[s,t)}|² ≤
  πC ∫_{−∞}^t |F|²`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix ComplexConjugate Matrix.Norms.L2Operator
open MeasureTheory Set Filter Topology

namespace StrongCarleson

namespace Sec13

open WeakCarleson (IsEvolution)

/-! ### The transfer is well defined -/

theorem intervalIntegrable_of_mem_Icc {F : ℝ → ℂ} {s t x : ℝ} (hF : IntervalIntegrable F volume s t)
    (hx : x ∈ Icc s t) : IntervalIntegrable F volume s x :=
  WeakCarleson.intervalIntegrable_of_le (hx.1.trans hx.2) hF le_rfl hx.1 hx.2

/-- The transfer is the value at `t` of any solution on `[s,t]`. -/
theorem lineTransfer_eq {F : ℝ → ℂ} {s t k : ℝ} (hst : s ≤ t)
    (hF : IntervalIntegrable F volume s t) {Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hY : IsScattering F k s (Icc s t) Y) : lineTransfer F s t k = Y t := by
  have h : ∃ Y, IsScattering F k s (Icc s t) Y := ⟨Y, hY⟩
  unfold lineTransfer
  rw [dite_eq_left h]
  exact IsScattering.unique ordConnected_Icc ⟨le_rfl, hst⟩
    (fun x hx => intervalIntegrable_of_mem_Icc hF hx) hY (Classical.choose_spec h) t
    ⟨hst, le_rfl⟩

/-- The solution on `[s,t]` exists. -/
theorem isScattering_fwdSol_Icc {F : ℝ → ℂ} {s t k : ℝ} (hst : s ≤ t)
    (hF : IntervalIntegrable F volume s t) : IsScattering F k s (Icc s t) (fwdSol F k s) :=
  isScattering_Icc_iff.2 (isEvolution_fwdSol hst hF)

/-- Well-posedness of `lineTransfer`; the statement of `lineTransfer_wellPosed` in
`Challenge.lean`. -/
theorem _root_.StrongCarleson.lineTransfer_wellPosed' (F : ℝ → ℂ) (s t k : ℝ) (hst : s ≤ t)
    (hF : IntervalIntegrable F volume s t) :
    ∃ Y, IsScattering F k s (Icc s t) Y ∧ Y t = lineTransfer F s t k ∧
      ∀ Z, IsScattering F k s (Icc s t) Z → ∀ x ∈ Icc s t, Z x = Y x := by
  have hY := isScattering_fwdSol_Icc (k := k) hst hF
  exact ⟨fwdSol F k s, hY, (lineTransfer_eq hst hF hY).symm, fun Z hZ =>
    IsScattering.unique ordConnected_Icc ⟨le_rfl, hst⟩
      (fun x hx => intervalIntegrable_of_mem_Icc hF hx) hY hZ⟩

/-- Changing the potential on a null set or outside `(s,t]` does not change the transfer. -/
theorem lineTransfer_congr {F G : ℝ → ℂ} {s t k : ℝ} (hst : s ≤ t)
    (hF : IntervalIntegrable F volume s t) (hFG : ∀ᵐ x ∂volume, x ∈ Ioc s t → F x = G x) :
    lineTransfer F s t k = lineTransfer G s t k := by
  have hFGr : F =ᵐ[volume.restrict (Ioc s t)] G := (ae_restrict_iff' measurableSet_Ioc).2 hFG
  have hG : IntervalIntegrable G volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hF).congr_fun_ae hFGr)
  have hY := isScattering_fwdSol_Icc (k := k) hst hF
  have hYG : IsScattering G k s (Icc s t) (fwdSol F k s) := by
    refine ⟨hY.1, fun x hx => ?_⟩
    rw [hY.2 x hx]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hFG] with u hu hux
    rw [uIoc_of_le hx.1] at hux
    simp only [scatGen, hu ⟨hux.1, hux.2.trans hx.2⟩]
  rw [lineTransfer_eq hst hF hY, lineTransfer_eq hst hG hYG]

/-! ### Solutions take values in `SU(1,1)` -/

theorem signJ_mul_self : signJ * signJ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signJ, Matrix.mul_apply, Fin.sum_univ_two]

/-- A diagonal unitary matrix `diag(p, p⁻¹)` commutes with `J` and preserves it. -/
theorem diagU_signJ {p : ℂ} (hp : ‖p‖ = 1) : (diagU p)ᴴ * signJ * diagU p = signJ := by
  have hp0 : p ≠ 0 := by intro h; rw [h, norm_zero] at hp; exact zero_ne_one hp
  have hconj : conj p = p⁻¹ := (Complex.inv_eq_conj hp).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagU, signJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      hconj, hp0]

/-- **Step 3: solutions take values in `SU(1,1)`.** Every solution on `[p,q]` started at `I`
preserves `J = diag(1, −1)`: translate the initial point to `0` and use the mesh limit. -/
theorem signJ_of_isEvolution {F : ℝ → ℂ} {k p q : ℝ} (hpq : p ≤ q)
    (hF : IntervalIntegrable F volume p q) {Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hY : IsEvolution (scatGen F k) p q Y) {u : ℝ} (hu : u ∈ Icc p q) :
    (Y u)ᴴ * signJ * Y u = signJ := by
  rcases eq_or_lt_of_le hpq with hpq' | hlt
  · subst hpq'
    have : u = p := le_antisymm hu.2 hu.1
    subst this
    rw [hY.self le_rfl]
    simp
  set R := q - p with hR
  have hR0 : 0 < R := sub_pos.2 hlt
  set F' : ℝ → ℂ := fun r => F (p + r) with hF'
  have hF'i : IntervalIntegrable F' volume 0 R := by
    have := hF.comp_add_left p
    simpa [hR] using this
  obtain ⟨G, -, hG, -, -, hJ⟩ := exists_mesh_limit hR0 hF'i k
  have hYs : IsScattering F k p (Icc p q) Y := isScattering_Icc_iff.2 hY
  have hW := hYs.shift ordConnected_Icc ⟨le_rfl, hpq⟩
    (fun x hx => intervalIntegrable_of_mem_Icc hF hx)
  have hpre : (fun s => p + s) ⁻¹' Icc p q = Icc 0 R := by
    ext s; simp only [mem_preimage, mem_Icc, hR]; constructor <;> intro h <;> constructor <;>
      linarith [h.1, h.2]
  rw [hpre] at hW
  have hGs : IsScattering F' k 0 (Icc 0 R) G := isScattering_Icc_iff.2 hG
  have huR : u - p ∈ Icc 0 R := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have heq := IsScattering.unique ordConnected_Icc ⟨le_rfl, hR0.le⟩
    (fun x hx => intervalIntegrable_of_mem_Icc hF'i hx) hGs hW (u - p) huR
  have hWJ := hJ (u - p) huR
  rw [← heq] at hWJ
  simp only [add_sub_cancel] at hWJ
  -- `Y u = B W A` with `A = diag(φ⁻¹, φ)`, `B = diag(φ, φ⁻¹)`
  set φ := shiftPhase k p
  have hφ := shiftPhase_ne_zero k p
  have hAB : diagU φ * diagU φ⁻¹ = 1 := diagU_mul_inv hφ
  have hBA : diagU φ⁻¹ * diagU φ = 1 := diagU_inv_mul hφ
  have hYu : Y u = diagU φ * (diagU φ⁻¹ * Y u * diagU φ) * diagU φ⁻¹ := by
    calc Y u = (diagU φ * diagU φ⁻¹) * Y u * (diagU φ * diagU φ⁻¹) := by rw [hAB]; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  have hnφ : ‖φ⁻¹‖ = 1 := by rw [norm_inv, norm_shiftPhase, inv_one]
  rw [hYu]
  exact signJ_mul (signJ_mul (diagU_signJ (norm_shiftPhase k p)) hWJ) (diagU_signJ hnφ)

/-- The transfer takes values in `SU(1,1)`. -/
theorem lineTransfer_signJ {F : ℝ → ℂ} {s t k : ℝ} (hst : s ≤ t)
    (hF : IntervalIntegrable F volume s t) :
    (lineTransfer F s t k)ᴴ * signJ * lineTransfer F s t k = signJ := by
  have hY := isScattering_fwdSol_Icc (k := k) hst hF
  rw [lineTransfer_eq hst hF hY]
  exact signJ_of_isEvolution hst hF (isScattering_Icc_iff.1 hY) ⟨hst, le_rfl⟩

/-! ### Reflection -/

/-- **Reflection.** For `F♮(x) = −F(−x)`, `G_{[s,t)}(k) = G♮_{[−t,−s)}(−k)⁻¹`, and the
upper left entries have the same modulus because `G♮ ∈ SU(1,1)`. -/
theorem norm_lineTransfer_reflect {F : ℝ → ℂ} {s t k : ℝ} (hst : s ≤ t)
    (hF : IntervalIntegrable F volume s t) :
    ‖lineTransfer F s t k 0 0‖ = ‖lineTransfer (fun x => -F (-x)) (-t) (-s) (-k) 0 0‖ := by
  set Fr : ℝ → ℂ := fun x => -F (-x) with hFr
  have hts : -t ≤ -s := neg_le_neg hst
  have hFri : IntervalIntegrable Fr volume (-t) (-s) := (intervalIntegrable_reflect hF).symm
  set U := fwdSol Fr (-k) (-t)
  have hU := isScattering_fwdSol_Icc (k := -k) hts hFri
  set M := U (-s) with hMdef
  have hM : lineTransfer Fr (-t) (-s) (-k) = M := lineTransfer_eq hts hFri hU
  have hJ : Mᴴ * signJ * M = signJ :=
    signJ_of_isEvolution hts hFri (isScattering_Icc_iff.1 hU) ⟨hts, le_rfl⟩
  set Mi := signJ * Mᴴ * signJ with hMi
  have hMiM : Mi * M = 1 := by
    calc Mi * M = signJ * (Mᴴ * signJ * M) := by simp only [hMi, Matrix.mul_assoc]
      _ = 1 := by rw [hJ, signJ_mul_self]
  have hMMi : M * Mi = 1 := mul_eq_one_comm.1 hMiM
  -- the reflected solution `V(x) = U(−x)` starts at `t`
  have hV := hU.reflect
  have e1 : (fun x => -Fr (-x)) = F := by funext x; simp [hFr]
  have e2 : Neg.neg ⁻¹' Icc (-t) (-s) = Icc s t := by
    ext x; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;>
      linarith [h.1, h.2]
  rw [e1, neg_neg, neg_neg, e2] at hV
  set V : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun x => U (-x) with hVdef
  have hint : IntervalIntegrable (fun x => scatGen F k x * V x) volume s t :=
    (intervalIntegrable_scatGen hF k).mul_continuousOn (by rw [uIcc_of_le hst]; exact hV.1)
  have hint' : ∀ a b, a ∈ Icc s t → b ∈ Icc s t →
      IntervalIntegrable (fun x => scatGen F k x * V x) volume a b := fun a b ha hb =>
    hint.mono_set (by
      rw [uIcc_of_le hst]
      exact uIcc_subset_Icc ha hb)
  have hs : s ∈ Icc s t := ⟨le_rfl, hst⟩
  have ht : t ∈ Icc s t := ⟨hst, le_rfl⟩
  -- `Z(x) = V(x) M⁻¹` is the solution started at `s`
  have hZ : IsScattering F k s (Icc s t) (fun x => V x * Mi) := by
    refine ⟨hV.1.mul continuousOn_const, fun x hx => ?_⟩
    have hVx := hV.2 x hx
    have hVs : M = 1 + ∫ u in t..s, scatGen F k u * V u := hV.2 s hs
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint' t s ht hs)
      (hint' s x hs hx)
    have hmul := WeakCarleson.intervalIntegral_mul_const (hint' s x hs hx) Mi
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        Mi + (∫ u in t..s, scatGen F k u * V u) * Mi := by
      rw [← hMMi, hVs, add_mul, one_mul]
    simp only [← Matrix.mul_assoc]
    rw [hmul, hVx, add_mul, one_mul, ← hadd, add_mul]
    conv_rhs => rw [h1]
    abel
  have hT : lineTransfer F s t k = V t * Mi := lineTransfer_eq hst hF hZ
  have hVt : V t = 1 := by
    simp only [hVdef]
    exact (isScattering_Icc_iff.1 hU).self hts
  have h00 : (signJ * Mᴴ * signJ) 0 0 = star (M 0 0) := by
    simp [signJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply]
  rw [hT, hVt, one_mul, hM, hMi, h00, norm_star]

end Sec13

/-! ### The estimates -/

open Sec13 in
/-- **Theorem 1.1, estimate (1.2)**, with the constant `πC`, where `C` is a constant in estimate
(1.8): for `s ∈ ℝ` and `F ∈ L²(s,∞)`, `∫_ℝ sup_{t>s} log|a_{[s,t)}(k)|² dk ≤ πC ∫_s^∞ |F|²`. -/
theorem lineStrong_of_strongEstimate {C : ℝ} (hC : 0 < C) (h : StrongEstimate C) :
    ∀ (F : ℝ → ℂ) (s : ℝ), MemLp F 2 (volume.restrict (Set.Ioi s)) →
      ∫⁻ k : ℝ, ⨆ t : ℝ, ⨆ _ : s < t,
          ENNReal.ofReal (Real.log (‖lineTransfer F s t k 0 0‖ ^ 2)) ≤
        ENNReal.ofReal (Real.pi * C * ∫ x in Set.Ioi s, ‖F x‖ ^ 2) := by
  intro F s hF
  set F₁ : ℝ → ℂ := (Ioi s).indicator F with hF₁
  have hF₁L : MemLp F₁ 2 volume := (memLp_indicator_iff_restrict (measurableSet_Ioi (a := s)).nullMeasurableSet).2 hF
  have hF₁0 : ∀ᵐ x ∂volume, x < s → F₁ x = 0 := Eventually.of_forall fun x hx =>
    indicator_of_notMem (by simp only [mem_Ioi, not_lt]; exact hx.le) _
  have hF₁i : ∀ a b, IntervalIntegrable F₁ volume a b := intervalIntegrable_of_memLp_two hF₁L
  set Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun k => fullSol F₁ k s
  have hY : ∀ k, IsScattering F₁ k s univ (Y k) := fun k =>
    isScattering_fullSol ordConnected_univ (mem_univ _) fun x _ => hF₁i _ _
  have hmain := leftSupported_of_strongEstimate hC h F₁ hF₁L s hF₁0 Y hY
  have hnorm : (fun x => ‖F₁ x‖ ^ 2) = (Ioi s).indicator fun x => ‖F x‖ ^ 2 := by
    funext x
    by_cases hx : x ∈ Ioi s <;> simp [hF₁, hx]
  rw [hnorm, integral_indicator measurableSet_Ioi] at hmain
  refine le_trans (lintegral_mono fun k => iSup₂_le fun t hst => ?_) hmain
  have hT : lineTransfer F s t k = Y k t := by
    rw [← lineTransfer_congr hst.le (hF₁i s t) (Eventually.of_forall fun x hx =>
      indicator_of_mem (Ioc_subset_Ioi_self hx) F)]
    exact lineTransfer_eq hst.le (hF₁i s t) ((hY k).mono (subset_univ _))
  rw [hT]
  exact le_iSup (fun x => ENNReal.ofReal (Real.log (‖Y k x 0 0‖ ^ 2))) t

open Sec13 in
/-- **Theorem 1.1, estimate (1.3)**: the left endpoint varies, with the constant `πC`: for `t ∈ ℝ`
and `F ∈ L²(−∞,t)`, `∫_ℝ sup_{s<t} log|a_{[s,t)}(k)|² dk ≤ πC ∫_{−∞}^t |F|²`. -/
theorem lineStrongLeft_of_strongEstimate {C : ℝ} (hC : 0 < C) (h : StrongEstimate C) :
    ∀ (F : ℝ → ℂ) (t : ℝ), MemLp F 2 (volume.restrict (Set.Iio t)) →
      ∫⁻ k : ℝ, ⨆ s : ℝ, ⨆ _ : s < t,
          ENNReal.ofReal (Real.log (‖lineTransfer F s t k 0 0‖ ^ 2)) ≤
        ENNReal.ofReal (Real.pi * C * ∫ x in Set.Iio t, ‖F x‖ ^ 2) := by
  intro F t hF
  set F₁ : ℝ → ℂ := (Iio t).indicator F with hF₁
  have hF₁L : MemLp F₁ 2 volume := (memLp_indicator_iff_restrict (measurableSet_Iio (a := t)).nullMeasurableSet).2 hF
  have hF₁i : ∀ a b, IntervalIntegrable F₁ volume a b := intervalIntegrable_of_memLp_two hF₁L
  set Fr : ℝ → ℂ := fun x => -F₁ (-x) with hFr
  have hFrL : MemLp Fr 2 volume :=
    (hF₁L.comp_measurePreserving (Measure.measurePreserving_neg volume)).neg
  have hR := lineStrong_of_strongEstimate hC h Fr (-t) (hFrL.restrict _)
  -- the right sides
  have hsq : Integrable (fun x => ‖Fr x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hFrL.aestronglyMeasurable).1 hFrL
  have hnorm : (fun x => ‖F₁ x‖ ^ 2) = (Iio t).indicator fun x => ‖F x‖ ^ 2 := by
    funext x
    by_cases hx : x ∈ Iio t <;> simp [hF₁, hx]
  have hint : ∫ x in Ioi (-t), ‖Fr x‖ ^ 2 ≤ ∫ x in Iio t, ‖F x‖ ^ 2 := by
    calc ∫ x in Ioi (-t), ‖Fr x‖ ^ 2 ≤ ∫ x, ‖Fr x‖ ^ 2 :=
          setIntegral_le_integral hsq (Eventually.of_forall fun x => sq_nonneg _)
      _ = ∫ x, ‖F₁ x‖ ^ 2 := by
          simp only [hFr, norm_neg]
          exact integral_neg_eq_self (fun x => ‖F₁ x‖ ^ 2) volume
      _ = ∫ x in Iio t, ‖F x‖ ^ 2 := by rw [hnorm, integral_indicator measurableSet_Iio]
  -- the left sides
  set g : ℝ → ℝ≥0∞ := fun k => ⨆ t' : ℝ, ⨆ _ : -t < t',
    ENNReal.ofReal (Real.log (‖lineTransfer Fr (-t) t' k 0 0‖ ^ 2)) with hg
  have hpt : ∀ k, (⨆ s : ℝ, ⨆ _ : s < t,
      ENNReal.ofReal (Real.log (‖lineTransfer F s t k 0 0‖ ^ 2))) ≤ g (-k) := by
    intro k
    refine iSup₂_le fun s hst => ?_
    have hc : lineTransfer F₁ s t k = lineTransfer F s t k := by
      refine lineTransfer_congr hst.le (hF₁i s t) ?_
      filter_upwards [(countable_singleton t).ae_notMem volume] with x hxt hx
      exact indicator_of_mem (show x ∈ Iio t from lt_of_le_of_ne hx.2 hxt) F
    rw [← hc, norm_lineTransfer_reflect hst.le (hF₁i s t)]
    exact le_iSup₂ (f := fun t' (_ : -t < t') =>
      ENNReal.ofReal (Real.log (‖lineTransfer Fr (-t) t' (-k) 0 0‖ ^ 2))) (-s) (neg_lt_neg hst)
  have hneg : ∫⁻ k, g (-k) = ∫⁻ k, g k :=
    (Measure.measurePreserving_neg volume).lintegral_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding g
  calc _ ≤ ∫⁻ k, g (-k) := lintegral_mono hpt
    _ = ∫⁻ k, g k := hneg
    _ ≤ ENNReal.ofReal (Real.pi * C * ∫ x in Ioi (-t), ‖Fr x‖ ^ 2) := hR
    _ ≤ ENNReal.ofReal (Real.pi * C * ∫ x in Iio t, ‖F x‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hint (by positivity))

end StrongCarleson
