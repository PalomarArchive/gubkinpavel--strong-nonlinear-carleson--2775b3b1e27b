module

public import StrongCarleson.HyperbolicDist

/-!
# The functions `𝔯` and `Ψ`

Formulas (2.6)–(2.8) of the manuscript (Section 2.2), with explicit constants.

* `hdist_eq_rr_dd`: `β(p,q) = 𝔯(d(p,q))`; `two_log_cosh_rr`, `rr_two_log_cosh`: `𝔯` is the
  inverse of `x ↦ 2 log cosh x` on `[0,∞)`;
* `rr_eq`: the closed form in (2.6); `hasDerivAt_rr`: the derivative in (2.6);
* `rr_le_Psi`, `Psi_div_four_le_rr`: `Ψ/4 ≤ 𝔯 ≤ Ψ`, an explicit form of `𝔯 ≍ Ψ`;
* `rr_sub_rr_quarter`: `𝔯(t) - 𝔯(t/4) ≥ (3/16) Ψ(t)`, obtained from (2.7);
* `Psi_mul_le`, `Psi_monotone`, `le_of_Psi_le`: elementary properties of `Ψ`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate

namespace StrongCarleson

/-! ### `Ψ` -/

@[simp]
theorem Psi_zero : Psi 0 = 0 := by simp [Psi]

theorem Psi_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Psi t :=
  add_nonneg (Real.sqrt_nonneg t) ht

/-- `Ψ` is increasing. -/
theorem Psi_monotone : Monotone Psi := fun _ _ h => add_le_add (Real.sqrt_le_sqrt h) h

theorem Psi_le_Psi {s t : ℝ} (h : s ≤ t) : Psi s ≤ Psi t := Psi_monotone h

/-- `Ψ` is strictly increasing: `Ψ(s) ≤ Ψ(t)` implies `s ≤ t`. -/
theorem le_of_Psi_le {s t : ℝ} (h : Psi s ≤ Psi t) : s ≤ t := by
  by_contra hcon
  rw [not_le] at hcon
  have := Real.sqrt_le_sqrt hcon.le
  rw [Psi, Psi] at h
  linarith

/-- `Ψ(λt) ≤ max(λ, √λ) Ψ(t)`. -/
theorem Psi_mul_le {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Psi (c * t) ≤ max c (Real.sqrt c) * Psi t := by
  rw [Psi, Psi, Real.sqrt_mul hc, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg t))
    (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)

/-! ### `𝔯` as the inverse of `x ↦ 2 log cosh x` -/

theorem one_le_exp_half {t : ℝ} (ht : 0 ≤ t) : 1 ≤ Real.exp (t / 2) :=
  Real.one_le_exp (by linarith)

@[simp]
theorem rr_zero : rr 0 = 0 := by simp [rr]

theorem rr_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ rr t := Real.arcosh_nonneg (one_le_exp_half ht)

/-- `𝔯` is increasing. -/
theorem rr_monotone : Monotone rr := fun _ _ h =>
  (Real.arcosh_le_arcosh (Real.exp_pos _) (Real.exp_pos _)).mpr
    (Real.exp_le_exp.mpr (by linarith))

theorem rr_le_rr {s t : ℝ} (h : s ≤ t) : rr s ≤ rr t := rr_monotone h

theorem cosh_rr {t : ℝ} (ht : 0 ≤ t) : Real.cosh (rr t) = Real.exp (t / 2) :=
  Real.cosh_arcosh (one_le_exp_half ht)

/-- `2 log cosh 𝔯(t) = t` for `t ≥ 0`. -/
theorem two_log_cosh_rr {t : ℝ} (ht : 0 ≤ t) : 2 * Real.log (Real.cosh (rr t)) = t := by
  rw [cosh_rr ht, Real.log_exp]
  ring

/-- `𝔯(2 log cosh x) = x` for `x ≥ 0`. -/
theorem rr_two_log_cosh {x : ℝ} (hx : 0 ≤ x) : rr (2 * Real.log (Real.cosh x)) = x := by
  rw [rr, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.exp_log (Real.cosh_pos x),
    Real.arcosh_cosh hx]

/-- `β(p,q) = 𝔯(d(p,q))`. -/
theorem hdist_eq_rr_dd {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) : hdist p q = rr (dd p q) := by
  rw [dd_eq_two_log_cosh hp hq, rr_two_log_cosh (hdist_nonneg p q)]

/-- `β(0,q) = 𝔯(d(q))`. -/
theorem hdist_zero_left_eq_rr {q : ℂ} (hq : ‖q‖ < 1) : hdist 0 q = rr (dH q) := by
  rw [hdist_eq_rr_dd (by simp) hq, dd_zero_left]

/-- `x ↦ 2 log cosh x` is increasing on `[0,∞)`. -/
theorem two_log_cosh_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    2 * Real.log (Real.cosh x) ≤ 2 * Real.log (Real.cosh y) := by
  have h : Real.cosh x ≤ Real.cosh y := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
    exact hxy
  have := Real.log_le_log (Real.cosh_pos x) h
  linarith

/-! ### The closed form (2.6) and upper bounds -/

/-- Formula (2.6): `𝔯(t) = t/2 + log (1 + √(1 - e^{-t}))`. -/
theorem rr_eq (t : ℝ) : rr t = t / 2 + Real.log (1 + Real.sqrt (1 - Real.exp (-t))) := by
  have e1 : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add]
    simp
  have h1 : Real.exp (t / 2) ^ 2 - 1 = Real.exp (t / 2) ^ 2 * (1 - Real.exp (-t)) := by
    rw [e1, mul_sub, e2, mul_one]
  have hs : Real.sqrt (Real.exp (t / 2) ^ 2 - 1) =
      Real.exp (t / 2) * Real.sqrt (1 - Real.exp (-t)) := by
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  have hpos : 0 < 1 + Real.sqrt (1 - Real.exp (-t)) := by positivity
  rw [rr, Real.arcosh, hs, ← mul_one_add, Real.log_mul (Real.exp_pos _).ne' hpos.ne',
    Real.log_exp]

theorem sqrt_one_sub_exp_neg_le_one (t : ℝ) : Real.sqrt (1 - Real.exp (-t)) ≤ 1 :=
  Real.sqrt_le_one.mpr (by linarith [Real.exp_pos (-t)])

/-- `𝔯(t) ≤ t/2 + log 2`. -/
theorem rr_le_half_add_log_two (t : ℝ) : rr t ≤ t / 2 + Real.log 2 := by
  have h := sqrt_one_sub_exp_neg_le_one t
  have h0 := Real.sqrt_nonneg (1 - Real.exp (-t))
  have := Real.log_le_log (by linarith) (by linarith : 1 + Real.sqrt (1 - Real.exp (-t)) ≤ 2)
  rw [rr_eq]
  linarith

/-- `𝔯(t) ≤ t/2 + √t`. -/
theorem rr_le_half_add_sqrt (t : ℝ) : rr t ≤ t / 2 + Real.sqrt t := by
  have h0 := Real.sqrt_nonneg (1 - Real.exp (-t))
  have h1 : Real.sqrt (1 - Real.exp (-t)) ≤ Real.sqrt t :=
    Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp (-t)])
  have h2 := Real.log_le_sub_one_of_pos
    (by linarith : 0 < 1 + Real.sqrt (1 - Real.exp (-t)))
  rw [rr_eq]
  linarith

/-- `𝔯(t) ≤ Ψ(t)` for `t ≥ 0`. -/
theorem rr_le_Psi {t : ℝ} (ht : 0 ≤ t) : rr t ≤ Psi t := by
  have := rr_le_half_add_sqrt t
  rw [Psi]
  linarith

/-! ### Lipschitz bound for `x ↦ 2 log cosh x` -/

theorem cosh_le_cosh_mul_exp (a b : ℝ) : Real.cosh a ≤ Real.cosh b * Real.exp |a - b| := by
  have h1 : Real.exp a ≤ Real.exp b * Real.exp |a - b| := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [le_abs_self (a - b)])
  have h2 : Real.exp (-a) ≤ Real.exp (-b) * Real.exp |a - b| := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (a - b)])
  rw [Real.cosh_eq, Real.cosh_eq]
  linarith

theorem two_log_cosh_sub_le (a b : ℝ) :
    2 * Real.log (Real.cosh a) - 2 * Real.log (Real.cosh b) ≤ 2 * |a - b| := by
  have h := Real.log_le_log (Real.cosh_pos a) (cosh_le_cosh_mul_exp a b)
  rw [Real.log_mul (Real.cosh_pos b).ne' (Real.exp_pos _).ne', Real.log_exp] at h
  linarith

/-- `x ↦ 2 log cosh x` is `2`-Lipschitz. -/
theorem abs_two_log_cosh_sub_le (a b : ℝ) :
    |2 * Real.log (Real.cosh a) - 2 * Real.log (Real.cosh b)| ≤ 2 * |a - b| := by
  rw [abs_le]
  constructor
  · have := two_log_cosh_sub_le b a
    rw [abs_sub_comm] at this
    linarith
  · exact two_log_cosh_sub_le a b

/-- `2 log cosh (𝔯(s) + r) ≤ s + 2r` for `s, r ≥ 0`. -/
theorem two_log_cosh_rr_add_le {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    2 * Real.log (Real.cosh (rr s + r)) ≤ s + 2 * r := by
  have h := two_log_cosh_sub_le (rr s + r) (rr s)
  rw [add_sub_cancel_left, abs_of_nonneg hr, two_log_cosh_rr hs] at h
  linarith

/-- If `d(u') ≤ s` and `β(u,u') ≤ r`, then `d(u) ≤ 2 log cosh (𝔯(s) + r)`. -/
theorem dH_le_of_hdist_le {u u' : ℂ} {s r : ℝ} (hu : ‖u‖ < 1) (hu' : ‖u'‖ < 1)
    (hs : dH u' ≤ s) (hr : hdist u u' ≤ r) :
    dH u ≤ 2 * Real.log (Real.cosh (rr s + r)) := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have h1 : dH u = 2 * Real.log (Real.cosh (hdist 0 u)) := by
    rw [← dd_zero_left, dd_eq_two_log_cosh h0 hu]
  have h3 : hdist 0 u ≤ rr s + r := by
    calc hdist 0 u ≤ hdist 0 u' + hdist u' u := hdist_triangle h0 hu hu'
      _ ≤ rr s + r := by
        rw [hdist_zero_left_eq_rr hu', hdist_comm u' u]
        exact add_le_add (rr_le_rr hs) hr
  rw [h1]
  exact two_log_cosh_le (hdist_nonneg _ _) h3

/-- If `d(u') ≤ s` and `β(u,u') ≤ r`, then `d(u) ≤ s + 2r`. -/
theorem dH_le_add_of_hdist_le {u u' : ℂ} {s r : ℝ} (hu : ‖u‖ < 1) (hu' : ‖u'‖ < 1)
    (hs : dH u' ≤ s) (hr : hdist u u' ≤ r) : dH u ≤ s + 2 * r :=
  (dH_le_of_hdist_le hu hu' hs hr).trans
    (two_log_cosh_rr_add_le ((dH_nonneg hu').trans hs) ((hdist_nonneg u u').trans hr))

/-! ### The derivative (2.6)–(2.7) and lower bounds -/

/-- Formula (2.6): `𝔯'(t) = e^{t/2} / (2 √(e^t - 1)) = 1 / (2 √(1 - e^{-t}))` for `t > 0`. -/
theorem hasDerivAt_rr {s : ℝ} (hs : 0 < s) :
    HasDerivAt rr (Real.exp (s / 2) / (2 * Real.sqrt (Real.exp (s / 2) ^ 2 - 1))) s := by
  have h1 : 1 < Real.exp (s / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (s / 2)) (Real.exp (s / 2) * (1 / 2)) s :=
    ((hasDerivAt_id' s).div_const 2).exp
  have h3 := (Real.hasDerivAt_arcosh (Set.mem_Ioi.mpr h1)).comp s h2
  have e : Real.exp (s / 2) / (2 * Real.sqrt (Real.exp (s / 2) ^ 2 - 1)) =
      (Real.sqrt (Real.exp (s / 2) ^ 2 - 1))⁻¹ * (Real.exp (s / 2) * (1 / 2)) := by
    rw [div_eq_mul_inv, mul_inv]
    ring
  rw [e]
  exact h3

/-- Inequality (2.7): `𝔯'(t) ≥ (1 + t^{-1/2}) / 4`. -/
theorem rr_deriv_lower {s : ℝ} (hs : 0 < s) :
    1 / 4 + 1 / (2 * Real.sqrt s) / 2 ≤
      Real.exp (s / 2) / (2 * Real.sqrt (Real.exp (s / 2) ^ 2 - 1)) := by
  have hE : 1 < Real.exp (s / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have e1 : Real.exp (s / 2) ^ 2 = Real.exp s := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add]
    simp
  have hR : 0 < Real.sqrt (Real.exp (s / 2) ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hRE : Real.sqrt (Real.exp (s / 2) ^ 2 - 1) ≤ Real.exp (s / 2) := by
    rw [Real.sqrt_le_left (by linarith)]
    linarith
  have hRr : Real.sqrt (Real.exp (s / 2) ^ 2 - 1) ≤ Real.sqrt s * Real.exp (s / 2) := by
    have h : Real.exp (s / 2) ^ 2 - 1 ≤ s * Real.exp (s / 2) ^ 2 := by
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-s)) (Real.exp_pos s).le]
    calc Real.sqrt (Real.exp (s / 2) ^ 2 - 1) ≤ Real.sqrt (s * Real.exp (s / 2) ^ 2) :=
          Real.sqrt_le_sqrt h
      _ = Real.sqrt s * Real.exp (s / 2) := by
          rw [Real.sqrt_mul hs.le, Real.sqrt_sq (by linarith)]
  generalize Real.sqrt (Real.exp (s / 2) ^ 2 - 1) = R at *
  generalize Real.exp (s / 2) = E at *
  generalize Real.sqrt s = r at *
  have a1 : 1 ≤ E / R := (one_le_div hR).mpr hRE
  have a2 : 1 / r ≤ E / R := by
    rw [div_le_div_iff₀ hr hR]
    linarith
  have a3 : E / (2 * R) = E / R / 2 := by
    rw [mul_comm, div_div]
  have a4 : 1 / (2 * r) / 2 = 1 / r / 4 := by
    rw [div_div, div_div]
    ring
  rw [a3, a4]
  linarith

/-- The function `𝔯(s) - (s/4 + √s/2)` is increasing on `[0,∞)`: integrated form of (2.7). -/
theorem rr_sub_monotoneOn :
    MonotoneOn (fun s : ℝ => rr s - (s / 4 + Real.sqrt s / 2)) (Set.Ici 0) := by
  have hd : ∀ s : ℝ, 0 < s → HasDerivAt (fun s : ℝ => rr s - (s / 4 + Real.sqrt s / 2))
      (Real.exp (s / 2) / (2 * Real.sqrt (Real.exp (s / 2) ^ 2 - 1)) -
        (1 / 4 + 1 / (2 * Real.sqrt s) / 2)) s := fun s hs =>
    (hasDerivAt_rr hs).sub
      (((hasDerivAt_id' s).div_const 4).add ((Real.hasDerivAt_sqrt hs.ne').div_const 2))
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · refine ContinuousOn.sub ?_ (by fun_prop)
    exact Real.continuousOn_arcosh.comp (by fun_prop) (fun s hs => one_le_exp_half hs)
  · rw [interior_Ici]
    exact fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro s hs
    rw [(hd s hs).deriv]
    exact sub_nonneg.mpr (rr_deriv_lower hs)

/-- `t/4 + √t/2 ≤ 𝔯(t)` for `t ≥ 0`. -/
theorem quarter_add_half_sqrt_le_rr {t : ℝ} (ht : 0 ≤ t) : t / 4 + Real.sqrt t / 2 ≤ rr t := by
  have h := rr_sub_monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [rr_zero, zero_div, Real.sqrt_zero, add_zero, sub_zero] at h
  linarith

/-- `Ψ(t)/4 ≤ 𝔯(t)` for `t ≥ 0`. -/
theorem Psi_div_four_le_rr {t : ℝ} (ht : 0 ≤ t) : Psi t / 4 ≤ rr t := by
  have := quarter_add_half_sqrt_le_rr ht
  have := Real.sqrt_nonneg t
  rw [Psi]
  linarith

/-- `𝔯(t) - 𝔯(t/4) ≥ 3t/16 + √t/4 ≥ (3/16) Ψ(t)` for `t ≥ 0`. -/
theorem rr_sub_rr_quarter {t : ℝ} (ht : 0 ≤ t) : 3 / 16 * Psi t ≤ rr t - rr (t / 4) := by
  have h := rr_sub_monotoneOn (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ t / 4))
    (Set.mem_Ici.mpr ht) (by linarith)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hq : Real.sqrt (t / 4) = Real.sqrt t / 2 := by
    rw [Real.sqrt_div' t (by norm_num), h4]
  simp only [hq] at h
  have := Real.sqrt_nonneg t
  rw [Psi]
  linarith

/-! ### The comparison (2.8) with explicit constants -/

/-- Explicit form of (2.8): if `β(p,q) ≥ c Ψ(t)` with `0 < c ≤ 1`, then `d(p,q) ≥ c² t`. -/
theorem dd_ge_of_hdist_ge {p q : ℂ} {c t : ℝ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (hc : 0 < c)
    (hc1 : c ≤ 1) (ht : 0 ≤ t) (h : c * Psi t ≤ hdist p q) : c ^ 2 * t ≤ dd p q := by
  apply le_of_Psi_le
  have h1 : Psi (c ^ 2 * t) ≤ max (c ^ 2) (Real.sqrt (c ^ 2)) * Psi t :=
    Psi_mul_le (sq_nonneg c) ht
  have h2 : max (c ^ 2) (Real.sqrt (c ^ 2)) = c := by
    rw [Real.sqrt_sq hc.le]
    exact max_eq_right (by nlinarith)
  have h3 : hdist p q ≤ Psi (dd p q) := by
    rw [hdist_eq_rr_dd hp hq]
    exact rr_le_Psi (dd_nonneg hp hq)
  rw [h2] at h1
  linarith

/-- Explicit form of (2.8): if `β(p,q) ≤ c Ψ(t)`, then `d(p,q) ≤ max(4c, 16c²) t`. -/
theorem dd_le_of_hdist_le {p q : ℂ} {c t : ℝ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (hc : 0 < c)
    (ht : 0 ≤ t) (h : hdist p q ≤ c * Psi t) : dd p q ≤ max (4 * c) (16 * c ^ 2) * t := by
  apply le_of_Psi_le
  have hM1 : 4 * c ≤ max (4 * c) (16 * c ^ 2) := le_max_left _ _
  have hM2 : 16 * c ^ 2 ≤ max (4 * c) (16 * c ^ 2) := le_max_right _ _
  generalize max (4 * c) (16 * c ^ 2) = M at *
  have hM0 : 0 ≤ M := by nlinarith
  have hsM : 4 * c ≤ Real.sqrt M := by
    rw [Real.le_sqrt (by linarith) hM0]
    linarith
  have h1 : Psi (dd p q) / 4 ≤ rr (dd p q) := Psi_div_four_le_rr (dd_nonneg hp hq)
  rw [← hdist_eq_rr_dd hp hq] at h1
  have h2 : 4 * c * Psi t ≤ Psi (M * t) := by
    rw [Psi, Psi, Real.sqrt_mul hM0, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hsM (Real.sqrt_nonneg t))
      (mul_le_mul_of_nonneg_right hM1 ht)
  linarith

end StrongCarleson
