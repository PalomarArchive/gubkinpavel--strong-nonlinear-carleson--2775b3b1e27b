module

public import StrongCarleson.SmallHeightsIter

/-!
# Summation over the thresholds `T = 4^{-n}` in Section 9.2

Two summation lemmas for the proof of Proposition 9.1 of the manuscript.

* For `σ = B = T ≤ 1` the band `Bd_{ℓ,T}` is `{T a ≤ g ≤ T b}` with `a`, `b` independent of
  `T` and `b/a = 64 Ξ_ℓ²`. Each value of `g` lies in at most `1 + log₄(64 Ξ_ℓ²)` of the bands
  with `T = 4^{-n}` (`card_le_of_band`), hence
  `∑_n ∫_{Bd_{ℓ,4^{-n}}} g^p ≤ (D + 1) E_p` when `64 Ξ_ℓ² ≤ 4^D` (`sum_setIntegral_band_le`),
  and `D = D₀ + 6ℓ` is admissible (`exists_bandDepth`).
* `sum_rpow_mul_measure_lt_le`: `∑_n T_n^p μ{f > T_n} ≤ (4/3) ∫ f^p`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace StrongCarleson

/-! ### Sets of bounded multiplicity -/

/-- If every point lies in at most `k` sets of a finite family, the integrals of a nonnegative
function over the sets add up to at most `k` times its integral. -/
theorem sum_setIntegral_le_of_card_le {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (E : ι → Set X) (hE : ∀ i ∈ s, MeasurableSet (E i)) {g : X → ℝ}
    (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x) {k : ℕ}
    (hk : ∀ x, ∀ t ⊆ s, (∀ i ∈ t, x ∈ E i) → t.card ≤ k) :
    ∑ i ∈ s, ∫ x in E i, g x ∂μ ≤ k * ∫ x, g x ∂μ := by
  classical
  have h1 : ∑ i ∈ s, ∫ x in E i, g x ∂μ = ∫ x, ∑ i ∈ s, (E i).indicator g x ∂μ := by
    rw [integral_finsetSum _ fun i hi => hg.indicator (hE i hi)]
    exact Finset.sum_congr rfl fun i hi => (integral_indicator (hE i hi)).symm
  rw [h1, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun i hi => hg.indicator (hE i hi))
    (hg.const_mul _) fun x => ?_
  have h2 : ∑ i ∈ s, (E i).indicator g x = ((s.filter fun i => x ∈ E i).card : ℝ) * g x := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : x ∈ E i <;> simp [h]
  have h3 : ((s.filter fun i => x ∈ E i).card : ℝ) ≤ k := by
    exact_mod_cast hk x _ (Finset.filter_subset _ _) fun i hi => (Finset.mem_filter.1 hi).2
  change ∑ i ∈ s, (E i).indicator g x ≤ (k : ℝ) * g x
  rw [h2]
  exact mul_le_mul_of_nonneg_right h3 (hg0 x)

/-- A number lies in at most `D + 1` of the intervals `[4^{-n} a, 4^{-n} b]` when
`b ≤ 4^D a`. -/
theorem card_le_of_band {a b h : ℝ} {D : ℕ} (ha : 0 < a) (hab : b ≤ 4 ^ D * a) (t : Finset ℕ)
    (ht : ∀ n ∈ t, (4 : ℝ)⁻¹ ^ n * a ≤ h ∧ h ≤ (4 : ℝ)⁻¹ ^ n * b) : t.card ≤ D + 1 := by
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simp
  have hsub : t ⊆ Finset.Icc (t.min' hne) (t.min' hne + D) := fun n hn => by
    refine Finset.mem_Icc.2 ⟨Finset.min'_le t n hn, ?_⟩
    have h1 := (ht _ (Finset.min'_mem t hne)).1
    have h2 := (ht n hn).2
    have h3 : (4 : ℝ)⁻¹ ^ n * b ≤ (4 : ℝ)⁻¹ ^ n * (4 ^ D * a) :=
      mul_le_mul_of_nonneg_left hab (by positivity)
    have h4 : (4 : ℝ)⁻¹ ^ t.min' hne * a ≤ (4 : ℝ)⁻¹ ^ n * 4 ^ D * a := by linarith
    have h5 : (4 : ℝ)⁻¹ ^ t.min' hne ≤ (4 : ℝ)⁻¹ ^ n * 4 ^ D := le_of_mul_le_mul_right h4 ha
    have h6 : (4 : ℝ) ^ n ≤ 4 ^ (t.min' hne + D) := by
      rw [inv_pow, inv_pow, inv_mul_eq_div, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)] at h5
      rw [pow_add]
      linarith
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).1 h6
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  rw [Nat.card_Icc]
  omega

/-! ### The bands for `σ = B = T ≤ 1` -/

variable {α : ℕ → ℂ} {N M0 ℓ : ℕ} {ϱ p T : ℝ}

/-- `64 Ξ_ℓ² ≤ 4^{D₀ + 6ℓ}` for the parameters with `B ≤ 1`. -/
theorem exists_bandDepth (ϱ : ℝ) (hM0 : 1 ≤ M0) :
    ∃ D₀ : ℕ, ∀ ℓ : ℕ,
      64 * (64 * Real.exp (4 * (ϱ + 2)) * AL M0 1 ℓ ^ (3 / 2 : ℝ)) ^ 2 ≤ 4 ^ (D₀ + 6 * ℓ) := by
  have ha := one_le_aConst hM0
  obtain ⟨D₀, hD₀⟩ := pow_unbounded_of_one_lt
    (64 ^ 4 * Real.exp (4 * (ϱ + 2)) ^ 2 * aConst M0 ^ 3) (by norm_num : (1 : ℝ) < 4)
  refine ⟨D₀, fun ℓ => ?_⟩
  have hA0 : 0 < AL M0 1 ℓ := AL_pos hM0
  have hl : (1 + (ℓ : ℝ)) ^ 2 ≤ 4 ^ ℓ := by
    have h1 : (1 + (ℓ : ℝ)) ≤ 2 ^ ℓ := by
      have h := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := ℓ))
      have h' : ((ℓ + 1 : ℕ) : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) := Nat.cast_le.2 h
      push_cast at h'
      linarith
    calc (1 + (ℓ : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ ℓ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 4 ^ ℓ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hA : AL M0 1 ℓ ≤ 4 * aConst M0 * 16 ^ ℓ := by
    refine (AL_le (M0 := M0) (ℓ := ℓ) zero_le_one).trans ?_
    have h16 : (16 : ℝ) ^ ℓ = 4 ^ ℓ * 4 ^ ℓ := by rw [← mul_pow]; norm_num
    rw [h16]
    have h4 : (0 : ℝ) < 4 ^ ℓ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hl (mul_pos (by linarith : (0 : ℝ) < aConst M0) h4).le]
  have hA3 : AL M0 1 ℓ ^ 3 ≤ 64 * aConst M0 ^ 3 * 4 ^ (6 * ℓ) := by
    calc AL M0 1 ℓ ^ 3 ≤ (4 * aConst M0 * 16 ^ ℓ) ^ 3 := pow_le_pow_left₀ hA0.le hA 3
      _ = 64 * aConst M0 ^ 3 * 4 ^ (6 * ℓ) := by
        have h : (16 : ℝ) ^ ℓ = 4 ^ (2 * ℓ) := by rw [pow_mul]; norm_num
        rw [h, mul_pow, mul_pow, ← pow_mul]
        ring_nf
  have hsq : (AL M0 1 ℓ ^ (3 / 2 : ℝ)) ^ 2 = AL M0 1 ℓ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
    norm_num
  have he : 0 < Real.exp (4 * (ϱ + 2)) ^ 2 := by positivity
  calc 64 * (64 * Real.exp (4 * (ϱ + 2)) * AL M0 1 ℓ ^ (3 / 2 : ℝ)) ^ 2
      = 64 ^ 3 * Real.exp (4 * (ϱ + 2)) ^ 2 * AL M0 1 ℓ ^ 3 := by rw [mul_pow, mul_pow, hsq]; ring
    _ ≤ 64 ^ 3 * Real.exp (4 * (ϱ + 2)) ^ 2 * (64 * aConst M0 ^ 3 * 4 ^ (6 * ℓ)) :=
        mul_le_mul_of_nonneg_left hA3 (by positivity)
    _ = 64 ^ 4 * Real.exp (4 * (ϱ + 2)) ^ 2 * aConst M0 ^ 3 * 4 ^ (6 * ℓ) := by ring
    _ ≤ 4 ^ D₀ * 4 ^ (6 * ℓ) := mul_le_mul_of_nonneg_right hD₀.le (by positivity)
    _ = 4 ^ (D₀ + 6 * ℓ) := (pow_add _ _ _).symm

/-- The band `Bd_{ℓ,T}` for `σ = B = T ≤ 1` in terms of `T`. -/
theorem mem_band_qL (hT : 0 < T) (hT1 : T ≤ 1) {x : UnitAddCircle}
    (hx : x ∈ band α N ϱ (qL M0 T T ℓ) T) :
    T * (64 * AL M0 1 ℓ)⁻¹ ≤ height α N x ∧
      height α N x ≤
        T * ((64 * Real.exp (4 * (ϱ + 2)) * AL M0 1 ℓ ^ (3 / 2 : ℝ)) ^ 2 / AL M0 1 ℓ) := by
  obtain ⟨h1, h2⟩ := hx
  have hX : Xi ϱ (qL M0 T T ℓ) T = 64 * Real.exp (4 * (ϱ + 2)) * AL M0 1 ℓ ^ (3 / 2 : ℝ) := by
    rw [← AL_of_le_one hT1]
    exact XiL_eq hT
  rw [hX] at h2
  rw [qL_eq, AL_of_le_one hT1] at h1 h2
  constructor
  · calc T * (64 * AL M0 1 ℓ)⁻¹ = T / AL M0 1 ℓ / 64 := by
          rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
      _ ≤ _ := h1
  · refine h2.trans (le_of_eq ?_)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring

/-- `∑_n ∫_{Bd_{ℓ,4^{-n}}} g^p dm ≤ (D + 1) E_p` when `64 Ξ_ℓ² ≤ 4^D`. -/
theorem sum_setIntegral_band_le (hα : ∀ j < N, ‖α j‖ < 1) (hp : 0 ≤ p) (hM0 : 1 ≤ M0) {D : ℕ}
    (hD : 64 * (64 * Real.exp (4 * (ϱ + 2)) * AL M0 1 ℓ ^ (3 / 2 : ℝ)) ^ 2 ≤ 4 ^ D) (M : ℕ) :
    ∑ n ∈ Finset.range M,
        ∫ x in band α N ϱ (qL M0 ((4 : ℝ)⁻¹ ^ n) ((4 : ℝ)⁻¹ ^ n) ℓ) ((4 : ℝ)⁻¹ ^ n),
          height α N x ^ p ∂mT ≤
      ((D + 1 : ℕ) : ℝ) * Ep p α N := by
  have hA0 : 0 < AL M0 1 ℓ := AL_pos hM0
  refine sum_setIntegral_le_of_card_le (Finset.range M)
    (fun n => band α N ϱ (qL M0 ((4 : ℝ)⁻¹ ^ n) ((4 : ℝ)⁻¹ ^ n) ℓ) ((4 : ℝ)⁻¹ ^ n))
    (fun n _ => measurableSet_band hα _ _ _) (integrable_height_rpow hα hp)
    (fun x => Real.rpow_nonneg (height_nonneg hα x) p) fun x t _ ht => ?_
  refine card_le_of_band (a := (64 * AL M0 1 ℓ)⁻¹)
    (b := (64 * Real.exp (4 * (ϱ + 2)) * AL M0 1 ℓ ^ (3 / 2 : ℝ)) ^ 2 / AL M0 1 ℓ)
    (h := height α N x) (by positivity) ?_ t fun n hn =>
      mem_band_qL (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (ht n hn)
  rw [div_le_iff₀ hA0]
  calc (64 * Real.exp (4 * (ϱ + 2)) * AL M0 1 ℓ ^ (3 / 2 : ℝ)) ^ 2
      = 64 * (64 * Real.exp (4 * (ϱ + 2)) * AL M0 1 ℓ ^ (3 / 2 : ℝ)) ^ 2 *
        ((64 * AL M0 1 ℓ)⁻¹ * AL M0 1 ℓ) := by
        field_simp
    _ ≤ 4 ^ D * ((64 * AL M0 1 ℓ)⁻¹ * AL M0 1 ℓ) :=
        mul_le_mul_of_nonneg_right hD (by positivity)
    _ = _ := by ring

/-! ### The dyadic layer sum -/

/-- `∑_n T_n^p 1_{T_n < y} ≤ (4/3) y^p` for `T_n = 4^{-n}`. -/
theorem sum_rpow_ite_le_of_nonneg {y : ℝ} (hp : 1 ≤ p) (hy : 0 ≤ y) (M : ℕ) :
    ∑ n ∈ Finset.range M, (if (4 : ℝ)⁻¹ ^ n < y then ((4 : ℝ)⁻¹ ^ n) ^ p else 0) ≤
      4 / 3 * y ^ p := by
  have hp0 : 0 ≤ p := by linarith
  set φ : ℕ → ℝ := fun n => (min y ((4 : ℝ)⁻¹ ^ n)) ^ p with hφ
  have hφ0 : ∀ n, 0 ≤ φ n := fun n => Real.rpow_nonneg (le_min hy (by positivity)) p
  have hstep : ∀ n, (if (4 : ℝ)⁻¹ ^ n < y then ((4 : ℝ)⁻¹ ^ n) ^ p else 0) ≤
      4 / 3 * (φ n - φ (n + 1)) := fun n => by
    have hT : (0 : ℝ) < (4 : ℝ)⁻¹ ^ n := by positivity
    have hT' : (4 : ℝ)⁻¹ ^ (n + 1) = 4⁻¹ * (4 : ℝ)⁻¹ ^ n := pow_succ' _ _
    split_ifs with h
    · have h1 : φ n = ((4 : ℝ)⁻¹ ^ n) ^ p := by rw [hφ]; simp only; rw [min_eq_right h.le]
      have h2 : φ (n + 1) = (4⁻¹ : ℝ) ^ p * ((4 : ℝ)⁻¹ ^ n) ^ p := by
        rw [hφ]
        simp only
        rw [min_eq_right (by rw [hT']; nlinarith), hT', Real.mul_rpow (by norm_num) hT.le]
      have h3 : (4⁻¹ : ℝ) ^ p ≤ 4⁻¹ := by
        have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 4⁻¹) (by norm_num) hp
        simpa using this
      have h4 : 0 ≤ ((4 : ℝ)⁻¹ ^ n) ^ p := Real.rpow_nonneg hT.le p
      rw [h1, h2]
      nlinarith
    · have h1 : φ (n + 1) ≤ φ n :=
        Real.rpow_le_rpow (le_min hy (by positivity))
          (min_le_min le_rfl (by rw [hT']; nlinarith)) hp0
      linarith
  calc ∑ n ∈ Finset.range M, (if (4 : ℝ)⁻¹ ^ n < y then ((4 : ℝ)⁻¹ ^ n) ^ p else 0)
      ≤ ∑ n ∈ Finset.range M, 4 / 3 * (φ n - φ (n + 1)) := Finset.sum_le_sum fun n _ => hstep n
    _ = 4 / 3 * (φ 0 - φ M) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ 4 / 3 * y ^ p := by
        have h0 : φ 0 ≤ y ^ p := Real.rpow_le_rpow (le_min hy (by positivity)) (min_le_left _ _) hp0
        linarith [hφ0 M]

/-- `∑_n T_n^p μ{f > T_n} ≤ (4/3) ∫ f^p` for `T_n = 4^{-n}`. -/
theorem sum_rpow_mul_measure_lt_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℝ≥0∞} (hf : Measurable f) {c : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c)
    (hI : ∫⁻ x, f x ^ p ∂μ ≤ ENNReal.ofReal c) (M : ℕ) :
    ∑ n ∈ Finset.range M,
        ((4 : ℝ)⁻¹ ^ n) ^ p * (μ {x | ENNReal.ofReal ((4 : ℝ)⁻¹ ^ n) < f x}).toReal ≤
      4 / 3 * c := by
  have hp0 : 0 < p := by linarith
  have hmeas : ∀ n : ℕ, MeasurableSet {x | ENNReal.ofReal ((4 : ℝ)⁻¹ ^ n) < f x} := fun n =>
    measurableSet_lt measurable_const hf
  have hpt : ∀ x, ∑ n ∈ Finset.range M, ({x | ENNReal.ofReal ((4 : ℝ)⁻¹ ^ n) < f x}).indicator
      (fun _ => ENNReal.ofReal (((4 : ℝ)⁻¹ ^ n) ^ p)) x ≤ ENNReal.ofReal (4 / 3) * f x ^ p := by
    intro x
    by_cases htop : f x = ⊤
    · rw [htop, ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top (by simp)]
      exact le_top
    · have hy : 0 ≤ (f x).toReal := ENNReal.toReal_nonneg
      have hfx : f x = ENNReal.ofReal (f x).toReal := (ENNReal.ofReal_toReal htop).symm
      have h1 := sum_rpow_ite_le_of_nonneg hp hy M
      have h2 : ∀ n ∈ Finset.range M, ({x | ENNReal.ofReal ((4 : ℝ)⁻¹ ^ n) < f x}).indicator
          (fun _ => ENNReal.ofReal (((4 : ℝ)⁻¹ ^ n) ^ p)) x =
          ENNReal.ofReal (if (4 : ℝ)⁻¹ ^ n < (f x).toReal then ((4 : ℝ)⁻¹ ^ n) ^ p else 0) := by
        intro n _
        have hiff : ENNReal.ofReal ((4 : ℝ)⁻¹ ^ n) < f x ↔ (4 : ℝ)⁻¹ ^ n < (f x).toReal := by
          rw [hfx, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity),
            ENNReal.toReal_ofReal hy]
        by_cases h : (4 : ℝ)⁻¹ ^ n < (f x).toReal
        · rw [Set.indicator_of_mem (by exact hiff.2 h), ite_eq_left h]
        · rw [Set.indicator_of_notMem (by exact fun h' => h (hiff.1 h')), ite_eq_right h]
          simp
      rw [Finset.sum_congr rfl h2, ← ENNReal.ofReal_sum_of_nonneg fun n _ => by
        split_ifs
        · exact Real.rpow_nonneg (by positivity) p
        · exact le_rfl]
      calc ENNReal.ofReal (∑ n ∈ Finset.range M,
            if (4 : ℝ)⁻¹ ^ n < (f x).toReal then ((4 : ℝ)⁻¹ ^ n) ^ p else 0)
          ≤ ENNReal.ofReal (4 / 3 * (f x).toReal ^ p) := ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal (4 / 3) * f x ^ p := by
          rw [ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_rpow_of_nonneg hy hp0.le, ← hfx]
  have hE : ∑ n ∈ Finset.range M, ENNReal.ofReal (((4 : ℝ)⁻¹ ^ n) ^ p) *
      μ {x | ENNReal.ofReal ((4 : ℝ)⁻¹ ^ n) < f x} ≤ ENNReal.ofReal (4 / 3 * c) := by
    calc ∑ n ∈ Finset.range M, ENNReal.ofReal (((4 : ℝ)⁻¹ ^ n) ^ p) *
          μ {x | ENNReal.ofReal ((4 : ℝ)⁻¹ ^ n) < f x}
        = ∫⁻ x, ∑ n ∈ Finset.range M, ({x | ENNReal.ofReal ((4 : ℝ)⁻¹ ^ n) < f x}).indicator
            (fun _ => ENNReal.ofReal (((4 : ℝ)⁻¹ ^ n) ^ p)) x ∂μ := by
          rw [lintegral_finsetSum _ fun n _ => measurable_const.indicator (hmeas n)]
          exact Finset.sum_congr rfl fun n _ => (lintegral_indicator_const (hmeas n) _).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (4 / 3) * f x ^ p ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (4 / 3) * ∫⁻ x, f x ^ p ∂μ :=
          lintegral_const_mul _ (hf.pow_const p)
      _ ≤ ENNReal.ofReal (4 / 3) * ENNReal.ofReal c := mul_le_mul_right hI _
      _ = ENNReal.ofReal (4 / 3 * c) := (ENNReal.ofReal_mul (by norm_num)).symm
  have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sum fun n _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)] at hR
  refine (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)).trans hR
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) p)]

end StrongCarleson
