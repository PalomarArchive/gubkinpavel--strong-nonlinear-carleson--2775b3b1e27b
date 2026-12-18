module

public import StrongCarleson.SchwarzPick

/-!
# Harnack's inequality in a Euclidean disk and on a hyperbolic ball

Fact (F4) of Section 2.1 and inequality (5.4) of Section 5.2 of the manuscript, for real
harmonic functions in the sense of `InnerProductSpace.HarmonicOnNhd`.

* `harmonicAt_comp_analyticAt`: the composition of a real harmonic function with an analytic
  map is harmonic;
* `harnack_closedBall`: Harnack's inequality (F4) in a disk `closedBall c R`;
* `hypCenter`, `hypRadius`, `hypBall_eq_closedBall`: the closed hyperbolic ball of radius `ρ`
  about `c` is the Euclidean disk with center `hypCenter c (tanh ρ)` and radius
  `hypRadius c (tanh ρ)`;
* `harnackConst`, `harnack_hypBall`: inequality (5.4), Harnack's inequality for a function that
  is harmonic and nonnegative on the hyperbolic ball of radius `ϱ + 2`.

The proof of (5.4) follows the manuscript: compose with the automorphism `mob c` and apply
(F4) in the disk of radius `tanh (ϱ + 2)` about zero.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Metric InnerProductSpace

namespace StrongCarleson

/-! ## Composition with an analytic map -/

/-- The composition of a real harmonic function with an analytic map is harmonic. -/
theorem harmonicAt_comp_analyticAt {h : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ} (hh : HarmonicAt h (f z))
    (hf : AnalyticAt ℂ f z) : HarmonicAt (h ∘ f) z := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hh.eventually
  obtain ⟨F, hF, hre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (f := h) hball
  have han : AnalyticAt ℂ (fun x => F (f x)) z := (hF (f z) (mem_ball_self hε)).comp hf
  refine (harmonicAt_congr_nhds ?_).1 han.harmonicAt_re
  filter_upwards [hf.continuousAt.preimage_mem_nhds (ball_mem_nhds (f z) hε)] with x hx
  exact hre hx

/-! ## Harnack's inequality in a Euclidean disk -/

/-- Harnack's inequality, (F4) of the manuscript, in the disk `closedBall c R`: if `h` is
harmonic in a neighbourhood of the closed disk and nonnegative on its boundary circle, then
`h z ≤ (R + |z - c|) / (R - |z - c|) · h c` for `|z - c| < R`. -/
theorem harnack_closedBall {h : ℂ → ℝ} {c z : ℂ} {R : ℝ}
    (hh : HarmonicOnNhd h (closedBall c R)) (hpos : ∀ ζ ∈ sphere c R, 0 ≤ h ζ)
    (hz : ‖z - c‖ < R) : h z ≤ (R + ‖z - c‖) / (R - ‖z - c‖) * h c := by
  have hR : 0 < R := (norm_nonneg _).trans_lt hz
  have hzb : z ∈ ball c R := mem_ball_iff_norm.2 hz
  have habs : |R| = R := abs_of_pos hR
  have hzs : z ∉ sphere c |R| := by
    rw [habs, mem_sphere_iff_norm]; exact hz.ne
  have hhc : ContinuousOn h (sphere c |R|) := by
    rw [habs]; exact hh.continuousOn.mono sphere_subset_closedBall
  have hmean : Real.circleAverage h c R = h c :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rwa [habs])
  rw [← hh.circleAverage_poissonKernel_smul hzb, ← hmean, ← smul_eq_mul,
    ← Real.circleAverage_smul]
  refine Real.circleAverage_mono
    ((continuousOn_poissonKernel_sphere hzs).smul hhc).circleIntegrable'
    (hhc.const_smul _).circleIntegrable' fun x hx => ?_
  rw [habs] at hx
  have hk : poissonKernel c z x ≤ (R + ‖z - c‖) / (R - ‖z - c‖) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
    exact re_herglotzRieszKernel_le hx hzb
  simpa using mul_le_mul_of_nonneg_right hk (hpos x hx)

/-! ## Hyperbolic balls are Euclidean disks -/

/-- The Euclidean center of the pseudo-hyperbolic disk `{ξ : pdist ξ c ≤ t}`. -/
def hypCenter (c : ℂ) (t : ℝ) : ℂ := ((1 - t ^ 2) / (1 - t ^ 2 * ‖c‖ ^ 2)) • c

/-- The Euclidean radius of the pseudo-hyperbolic disk `{ξ : pdist ξ c ≤ t}`. -/
def hypRadius (c : ℂ) (t : ℝ) : ℝ := t * (1 - ‖c‖ ^ 2) / (1 - t ^ 2 * ‖c‖ ^ 2)

theorem one_sub_sq_mul_norm_sq_pos {c : ℂ} {t : ℝ} (hc : ‖c‖ < 1) (ht0 : 0 ≤ t) (ht : t < 1) :
    0 < 1 - t ^ 2 * ‖c‖ ^ 2 := by
  have h1 : t * ‖c‖ < 1 := by nlinarith [norm_nonneg c]
  nlinarith [mul_nonneg ht0 (norm_nonneg c)]

/-- The equation of the circle of Apollonius: `|ξ - c|² - t²|1 - conj c · ξ|²` equals
`(1 - t²|c|²)(|ξ - a|² - r²)` with `a = hypCenter c t` and `r = hypRadius c t`. -/
theorem norm_sub_sq_sub_mul_eq {c : ℂ} {t : ℝ} (hD : 1 - t ^ 2 * ‖c‖ ^ 2 ≠ 0) (ξ : ℂ) :
    ‖ξ - c‖ ^ 2 - t ^ 2 * ‖1 - conj c * ξ‖ ^ 2 =
      (1 - t ^ 2 * ‖c‖ ^ 2) * (‖ξ - hypCenter c t‖ ^ 2 - hypRadius c t ^ 2) := by
  have hk : (1 - t ^ 2) / (1 - t ^ 2 * ‖c‖ ^ 2) * (1 - t ^ 2 * ‖c‖ ^ 2) = 1 - t ^ 2 :=
    div_mul_cancel₀ _ hD
  have hr : hypRadius c t * (1 - t ^ 2 * ‖c‖ ^ 2) = t * (1 - ‖c‖ ^ 2) :=
    div_mul_cancel₀ _ hD
  have hn : ‖c‖ ^ 2 = c.re * c.re + c.im * c.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  unfold hypCenter
  generalize (1 - t ^ 2) / (1 - t ^ 2 * ‖c‖ ^ 2) = k at hk
  generalize hypRadius c t = r at hr
  rw [hn] at hk hr hD ⊢
  have hkr : (1 - t ^ 2 * (c.re * c.re + c.im * c.im)) *
      (k ^ 2 * (c.re * c.re + c.im * c.im) - r ^ 2) = c.re * c.re + c.im * c.im - t ^ 2 := by
    apply mul_left_cancel₀ hD
    linear_combination (c.re * c.re + c.im * c.im) *
      (k * (1 - t ^ 2 * (c.re * c.re + c.im * c.im)) + (1 - t ^ 2)) * hk -
      (r * (1 - t ^ 2 * (c.re * c.re + c.im * c.im)) +
        t * (1 - (c.re * c.re + c.im * c.im))) * hr
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (2 * (c.re * ξ.re + c.im * ξ.im)) * hk - hkr

theorem hypRadius_nonneg {c : ℂ} {t : ℝ} (hc : ‖c‖ < 1) (ht0 : 0 ≤ t) (ht : t < 1) :
    0 ≤ hypRadius c t :=
  div_nonneg (mul_nonneg ht0 (one_sub_norm_sq_pos hc).le)
    (one_sub_sq_mul_norm_sq_pos hc ht0 ht).le

/-- The pseudo-hyperbolic disk of radius `t` about `c` is the Euclidean disk with center
`hypCenter c t` and radius `hypRadius c t`. -/
theorem pdist_le_iff_mem_closedBall {c ξ : ℂ} {t : ℝ} (hc : ‖c‖ < 1) (hξ : ‖ξ‖ < 1)
    (ht0 : 0 ≤ t) (ht : t < 1) :
    pdist ξ c ≤ t ↔ ξ ∈ closedBall (hypCenter c t) (hypRadius c t) := by
  have hD := one_sub_sq_mul_norm_sq_pos hc ht0 ht
  have hden := norm_one_sub_conj_mul_pos hc hξ
  have hr := hypRadius_nonneg hc ht0 ht
  have key := norm_sub_sq_sub_mul_eq hD.ne' ξ
  rw [pdist_comm, pdist, norm_div, div_le_iff₀ hden, mem_closedBall_iff_norm,
    ← pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg ht0 hden.le) two_ne_zero,
    ← pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero, mul_pow, ← sub_nonpos, key,
    ← sub_nonpos (a := ‖ξ - hypCenter c t‖ ^ 2)]
  constructor
  · intro h
    by_contra hcon
    exact absurd h (not_le.2 (mul_pos hD (not_le.1 hcon)))
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hD.le h

/-- The Euclidean disk with center `hypCenter c t` and radius `hypRadius c t` lies in the open
unit disk. -/
theorem closedBall_hyp_subset_ball {c : ℂ} {t : ℝ} (hc : ‖c‖ < 1) (ht0 : 0 ≤ t) (ht : t < 1) :
    closedBall (hypCenter c t) (hypRadius c t) ⊆ ball 0 1 := by
  intro ξ hξ
  have hD := one_sub_sq_mul_norm_sq_pos hc ht0 ht
  have hk : 0 ≤ (1 - t ^ 2) / (1 - t ^ 2 * ‖c‖ ^ 2) :=
    div_nonneg (by nlinarith) hD.le
  have ha : ‖hypCenter c t‖ = (1 - t ^ 2) / (1 - t ^ 2 * ‖c‖ ^ 2) * ‖c‖ := by
    rw [hypCenter, norm_smul, Real.norm_of_nonneg hk]
  have hsum : ‖hypCenter c t‖ + hypRadius c t < 1 := by
    rw [ha, hypRadius, div_mul_eq_mul_div, ← add_div, div_lt_one hD]
    have h1 : 0 < (1 - t * ‖c‖) * ((1 - ‖c‖) * (1 - t)) := by
      have : t * ‖c‖ < 1 := by nlinarith [norm_nonneg c]
      exact mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
    nlinarith
  have h2 : ‖ξ‖ ≤ ‖hypCenter c t‖ + hypRadius c t := by
    have h3 := mem_closedBall_iff_norm.1 hξ
    have h4 := norm_sub_norm_le ξ (hypCenter c t)
    linarith
  exact mem_ball_zero_iff.2 (h2.trans_lt hsum)

theorem tanh_nonneg_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ Real.tanh ρ := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 hρ) (Real.cosh_pos ρ).le

/-- In the open unit disk, `β(ξ,c) ≤ ρ` if and only if `pdist ξ c ≤ tanh ρ`. -/
theorem hdist_le_iff_pdist_le {c ξ : ℂ} {ρ : ℝ} (hc : ‖c‖ < 1) (hξ : ‖ξ‖ < 1) :
    hdist ξ c ≤ ρ ↔ pdist ξ c ≤ Real.tanh ρ := by
  rw [hdist, ← Real.artanh_le_artanh_iff (pdist_mem_Ioo hξ hc)
    ⟨Real.neg_one_lt_tanh ρ, Real.tanh_lt_one ρ⟩, Real.artanh_tanh]

/-- The closed hyperbolic ball of radius `ρ` about `c` is the Euclidean disk with center
`hypCenter c (tanh ρ)` and radius `hypRadius c (tanh ρ)`. -/
theorem hypBall_eq_closedBall {c : ℂ} {ρ : ℝ} (hc : ‖c‖ < 1) (hρ : 0 ≤ ρ) :
    {ξ : ℂ | ‖ξ‖ < 1 ∧ hdist ξ c ≤ ρ} =
      closedBall (hypCenter c (Real.tanh ρ)) (hypRadius c (Real.tanh ρ)) := by
  have ht0 := tanh_nonneg_of_nonneg hρ
  have ht := Real.tanh_lt_one ρ
  ext ξ
  constructor
  · rintro ⟨hξ, hd⟩
    exact (pdist_le_iff_mem_closedBall hc hξ ht0 ht).1 ((hdist_le_iff_pdist_le hc hξ).1 hd)
  · intro hξ
    have hξ1 : ‖ξ‖ < 1 := mem_ball_zero_iff.1 (closedBall_hyp_subset_ball hc ht0 ht hξ)
    exact ⟨hξ1, (hdist_le_iff_pdist_le hc hξ1).2
      ((pdist_le_iff_mem_closedBall hc hξ1 ht0 ht).2 hξ)⟩

/-! ## Harnack's inequality on a hyperbolic ball -/

/-- The constant `𝖧_ϱ = 2 cosh (ϱ + 2) cosh ϱ / sinh 2` of (5.4). -/
def harnackConst (ϱ : ℝ) : ℝ := 2 * Real.cosh (ϱ + 2) * Real.cosh ϱ / Real.sinh 2

theorem harnackConst_pos (ϱ : ℝ) : 0 < harnackConst ϱ :=
  div_pos (mul_pos (mul_pos two_pos (Real.cosh_pos _)) (Real.cosh_pos _))
    (Real.sinh_pos_iff.2 two_pos)

/-- `tanh (ϱ + 2) - tanh ϱ = sinh 2 / (cosh (ϱ + 2) cosh ϱ)`. -/
theorem tanh_add_two_sub_tanh (ϱ : ℝ) :
    Real.tanh (ϱ + 2) - Real.tanh ϱ = Real.sinh 2 / (Real.cosh (ϱ + 2) * Real.cosh ϱ) := by
  have h1 := Real.sinh_sub (ϱ + 2) ϱ
  rw [show ϱ + 2 - ϱ = 2 by ring] at h1
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, h1]
  have := (Real.cosh_pos (ϱ + 2)).ne'
  have := (Real.cosh_pos ϱ).ne'
  field_simp

/-- The Harnack factor of the disk of radius `tanh (ϱ + 2)` at distance `s ≤ tanh ϱ` from the
center is at most `𝖧_ϱ`. -/
theorem harnack_factor_le {ϱ s : ℝ} (hs : s ≤ Real.tanh ϱ) :
    (Real.tanh (ϱ + 2) + s) / (Real.tanh (ϱ + 2) - s) ≤ harnackConst ϱ := by
  have hsinh : 0 < Real.sinh 2 := Real.sinh_pos_iff.2 two_pos
  have hcc : 0 < Real.cosh (ϱ + 2) * Real.cosh ϱ := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hdiff := tanh_add_two_sub_tanh ϱ
  have hgap : 0 < Real.tanh (ϱ + 2) - Real.tanh ϱ := by rw [hdiff]; positivity
  have hT := Real.tanh_lt_one (ϱ + 2)
  have hτ := Real.tanh_lt_one ϱ
  have hc : harnackConst ϱ = 2 / (Real.tanh (ϱ + 2) - Real.tanh ϱ) := by
    rw [hdiff, harnackConst]; field_simp
  rw [hc, div_le_div_iff₀ (by linarith) hgap]
  nlinarith

/-- Harnack's inequality on a hyperbolic ball, (5.4) of the manuscript: if `h` is harmonic in a
neighbourhood of every point of the closed hyperbolic ball `{ξ : β(ξ,c) ≤ ϱ + 2}` and
nonnegative on it, then `h z ≤ 𝖧_ϱ · h c` whenever `β(z,c) ≤ ϱ`. -/
theorem harnack_hypBall {h : ℂ → ℝ} {c z : ℂ} {ϱ : ℝ} (hc : ‖c‖ < 1) (hϱ : 0 ≤ ϱ)
    (hh : HarmonicOnNhd h {ξ : ℂ | ‖ξ‖ < 1 ∧ hdist ξ c ≤ ϱ + 2})
    (hpos : ∀ ξ ∈ {ξ : ℂ | ‖ξ‖ < 1 ∧ hdist ξ c ≤ ϱ + 2}, 0 ≤ h ξ)
    (hz : ‖z‖ < 1) (hzc : hdist z c ≤ ϱ) : h z ≤ harnackConst ϱ * h c := by
  have hT1 := Real.tanh_lt_one (ϱ + 2)
  have hmem : ∀ w ∈ closedBall (0 : ℂ) (Real.tanh (ϱ + 2)),
      mob c w ∈ {ξ : ℂ | ‖ξ‖ < 1 ∧ hdist ξ c ≤ ϱ + 2} := by
    intro w hw
    have hw' : ‖w‖ ≤ Real.tanh (ϱ + 2) := mem_closedBall_zero_iff.1 hw
    have hw1 : ‖w‖ < 1 := hw'.trans_lt hT1
    refine ⟨norm_mob_lt_one hc hw1, ?_⟩
    have h1 : hdist (mob c w) (mob c 0) = hdist w 0 := hdist_mob hc hw1 (by simp)
    rw [mob_zero_right, hdist_comm w 0, hdist_zero_left] at h1
    rw [h1, ← Real.artanh_tanh (ϱ + 2)]
    exact Real.artanh_le_artanh (by linarith [norm_nonneg w]) hT1 hw'
  have hharm : HarmonicOnNhd (h ∘ mob c) (closedBall 0 (Real.tanh (ϱ + 2))) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.1 hw).trans_lt hT1
    exact harmonicAt_comp_analyticAt (hh _ (hmem w hw))
      ((differentiableOn_mob hc).analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw1)))
  have hs : ‖mob (-c) z‖ ≤ Real.tanh ϱ := by
    rw [← pdist_eq_norm_mob, pdist_comm]
    exact (hdist_le_iff_pdist_le hc hz).1 hzc
  have hgap : Real.tanh ϱ < Real.tanh (ϱ + 2) := by
    have := tanh_add_two_sub_tanh ϱ
    have hpos' : 0 < Real.sinh 2 / (Real.cosh (ϱ + 2) * Real.cosh ϱ) :=
      div_pos (Real.sinh_pos_iff.2 two_pos) (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))
    linarith
  have key := harnack_closedBall (z := mob (-c) z) hharm
    (fun ζ hζ => hpos _ (hmem ζ (sphere_subset_closedBall hζ)))
    (by rw [sub_zero]; exact hs.trans_lt hgap)
  simp only [Function.comp_apply, mob_mob_neg hc hz, mob_zero_right, sub_zero] at key
  have hc0 : 0 ≤ h c := hpos c ⟨hc, by rw [hdist_self]; linarith⟩
  exact key.trans (mul_le_mul_of_nonneg_right (harnack_factor_le hs) hc0)

/-- Harnack's inequality (5.4) for a function that is harmonic in the open unit disk and
nonnegative on the hyperbolic ball `{ξ : β(ξ,c) ≤ ϱ + 2}`. -/
theorem harnack_hypBall_of_harmonicOnNhd_ball {h : ℂ → ℝ} {c z : ℂ} {ϱ : ℝ} (hc : ‖c‖ < 1)
    (hϱ : 0 ≤ ϱ) (hh : HarmonicOnNhd h (ball 0 1))
    (hpos : ∀ ξ : ℂ, ‖ξ‖ < 1 → hdist ξ c ≤ ϱ + 2 → 0 ≤ h ξ)
    (hz : ‖z‖ < 1) (hzc : hdist z c ≤ ϱ) : h z ≤ harnackConst ϱ * h c :=
  harnack_hypBall hc hϱ (hh.mono fun _ hξ => mem_ball_zero_iff.2 hξ.1)
    (fun ξ hξ => hpos ξ hξ.1 hξ.2) hz hzc

end StrongCarleson
