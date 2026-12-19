module

public import StrongCarleson.DyadicArcs

/-!
# Dyadic arcs: Euclidean estimates

Section 5.1 of the manuscript. Chords of the unit circle are compared with arcs:
`‖circ s - circ t‖ = 2 |sin (π (s - t))|`, which is at most `2π |s - t|` and at least four times
the distance in `UnitAddCircle`. This gives the Euclidean sizes of a dyadic arc `J`, of its
observation arc `Γ_J` and of its center `z_J`, including estimate (5.6).
-/

@[expose] public section

noncomputable section

open WeakCarleson MeasureTheory

namespace StrongCarleson

/-! ### Chords -/

/-- The chord between two points of the circle. -/
theorem norm_circ_coe_sub_circ_coe (s t : ℝ) :
    ‖circ (s : UnitAddCircle) - circ (t : UnitAddCircle)‖ =
      2 * |Real.sin (Real.pi * (s - t))| := by
  have h : circ (s : UnitAddCircle) = circ (t : UnitAddCircle) *
      Complex.exp (Complex.I * ((2 * Real.pi * (s - t) : ℝ) : ℂ)) := by
    rw [circ_coe, circ_coe, circleMap, circleMap, zero_add, zero_add, Complex.ofReal_one, one_mul,
      one_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, ← mul_sub_one, norm_mul, norm_circ, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_two]
  congr 3
  ring

/-- A chord is not longer than its arc. -/
theorem norm_circ_coe_sub_circ_coe_le (s t : ℝ) :
    ‖circ (s : UnitAddCircle) - circ (t : UnitAddCircle)‖ ≤ 2 * Real.pi * |s - t| := by
  rw [norm_circ_coe_sub_circ_coe]
  have h := Real.abs_sin_le_abs (x := Real.pi * (s - t))
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  linarith

/-- Jordan's inequality on a period: if `c ≤ |δ| ≤ 1 - c`, then `|sin (π δ)| ≥ 2c`. -/
theorem two_mul_le_abs_sin {δ c : ℝ} (h1 : c ≤ |δ|) (h2 : |δ| ≤ 1 - c) :
    2 * c ≤ |Real.sin (Real.pi * δ)| := by
  rcases lt_or_ge c 0 with hc | hc
  · linarith [abs_nonneg (Real.sin (Real.pi * δ))]
  have hpi := Real.pi_pos
  have habs : |Real.sin (Real.pi * δ)| = |Real.sin (Real.pi * |δ|)| := by
    rcases abs_cases δ with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · rw [h, mul_neg, Real.sin_neg, abs_neg]
  rw [habs]
  refine le_trans ?_ (le_abs_self _)
  have h0 : 0 ≤ |δ| := abs_nonneg δ
  rcases le_total |δ| (1 / 2) with h | h
  · have hj := Real.mul_le_sin (x := Real.pi * |δ|) (by positivity) (by nlinarith)
    have he : 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| := by field_simp
    linarith
  · have hj := Real.mul_le_sin (x := Real.pi * (1 - |δ|))
      (mul_nonneg hpi.le (by linarith)) (by nlinarith)
    have he : 2 / Real.pi * (Real.pi * (1 - |δ|)) = 2 * (1 - |δ|) := by field_simp
    have hs : Real.sin (Real.pi * (1 - |δ|)) = Real.sin (Real.pi * |δ|) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    linarith

/-- A chord is at least four times the distance in `UnitAddCircle`. -/
theorem four_mul_norm_sub_le (x y : UnitAddCircle) : 4 * ‖x - y‖ ≤ ‖circ x - circ y‖ := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  change 4 * ‖(s : UnitAddCircle) - (t : UnitAddCircle)‖ ≤
    ‖circ (s : UnitAddCircle) - circ (t : UnitAddCircle)‖
  rw [norm_circ_coe_sub_circ_coe, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  have hsin : |Real.sin (Real.pi * (s - t))| =
      |Real.sin (Real.pi * (s - t - round (s - t)))| := by
    have h := Real.sin_add_int_mul_pi (Real.pi * (s - t - round (s - t))) (round (s - t))
    have he : Real.pi * (s - t - round (s - t)) + (round (s - t) : ℝ) * Real.pi =
        Real.pi * (s - t) := by ring
    rw [he] at h
    rw [h, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hsin]
  have h := two_mul_le_abs_sin (δ := s - t - round (s - t)) (c := |s - t - round (s - t)|) le_rfl
    (by have := abs_sub_round (s - t); linarith)
  linarith

/-- Every point of the circle is the class of its coordinate. -/
theorem coe_unitCoordinate (x : UnitAddCircle) : ((unitCoordinate x : ℝ) : UnitAddCircle) = x :=
  AddCircle.coe_equivIco

namespace Arc

variable {J K M : Arc} {x y : UnitAddCircle} {w z : ℂ}

/-! ### Coordinates of an arc -/

theorem div_eq_mul_len (J : Arc) (a : ℝ) : a / 2 ^ J.gen = a * J.len := div_eq_mul_inv _ _

theorem midParam_eq (J : Arc) :
    (((J.idx : ℕ) : ℝ) + 1 / 2) / 2 ^ J.gen = ((J.idx : ℕ) : ℝ) * J.len + J.len / 2 := by
  rw [div_eq_mul_len]; ring

theorem mem_set_iff_coord' : x ∈ J.set ↔ ((J.idx : ℕ) : ℝ) * J.len ≤ unitCoordinate x ∧
    unitCoordinate x < ((J.idx : ℕ) : ℝ) * J.len + J.len := by
  rw [mem_set_iff_coord, div_eq_mul_len, div_eq_mul_len, add_mul, one_mul]

theorem left_add_len_le_one (J : Arc) : ((J.idx : ℕ) : ℝ) * J.len + J.len ≤ 1 := by
  have hpos : (0 : ℝ) < 2 ^ J.gen := by positivity
  have h := J.idx_add_one_le
  have h2 : (((J.idx : ℕ) : ℝ) + 1) / 2 ^ J.gen ≤ 1 := (div_le_one hpos).2 h
  rw [div_eq_mul_len] at h2
  linarith

theorem left_nonneg (J : Arc) : 0 ≤ ((J.idx : ℕ) : ℝ) * J.len :=
  mul_nonneg (Nat.cast_nonneg _) J.len_pos.le

/-! ### Sizes of an arc, its center and its observation arc -/

@[simp] theorem norm_mid (J : Arc) : ‖J.mid‖ = 1 := norm_circ _

theorem norm_center (J : Arc) : ‖J.center‖ = 1 - J.len := by
  rw [center, norm_mul, norm_mid, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 J.len_le_one)]

theorem norm_center_lt_one (J : Arc) : ‖J.center‖ < 1 := by
  rw [norm_center]; linarith [J.len_pos]

theorem center_eq_zero_iff : J.center = 0 ↔ J.gen = 0 := by
  rw [← norm_eq_zero, norm_center, sub_eq_zero, eq_comm, len_eq_one_iff]

theorem mem_cone_iff : w ∈ J.cone ↔ ∃ x ∈ J.set, ((1 - J.len : ℝ) : ℂ) * circ x = w := Iff.rfl

/-- All points of `Γ_J` have depth `|J|`. -/
theorem norm_of_mem_cone (hw : w ∈ J.cone) : ‖w‖ = 1 - J.len := by
  obtain ⟨x, -, rfl⟩ := hw
  rw [norm_mul, norm_circ, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 J.len_le_one)]

theorem norm_lt_one_of_mem_cone (hw : w ∈ J.cone) : ‖w‖ < 1 := by
  rw [norm_of_mem_cone hw]; linarith [J.len_pos]

/-- `z_J ∈ Γ_J`. -/
theorem center_mem_cone (J : Arc) : J.center ∈ J.cone := ⟨J.midPt, J.midPt_mem_set, rfl⟩

/-- The distance from a point of the circle to the point of `Γ_J` below it is `|J|`. -/
theorem norm_cone_sub_circ (J : Arc) (x : UnitAddCircle) :
    ‖((1 - J.len : ℝ) : ℂ) * circ x - circ x‖ = J.len := by
  have h : ((1 - J.len : ℝ) : ℂ) * circ x - circ x = ((-J.len : ℝ) : ℂ) * circ x := by
    push_cast; ring
  rw [h, norm_mul, norm_circ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos J.len_pos]

theorem norm_center_sub_mid (J : Arc) : ‖J.center - J.mid‖ = J.len :=
  J.norm_cone_sub_circ J.midPt

/-- The chord from a point of `J` to the midpoint of `J` is at most `π|J|`. -/
theorem norm_circ_sub_mid_le (hx : x ∈ J.set) : ‖circ x - J.mid‖ ≤ Real.pi * J.len := by
  have hu := mem_set_iff_coord'.1 hx
  rw [← coe_unitCoordinate x, mid]
  refine (norm_circ_coe_sub_circ_coe_le _ _).trans ?_
  have h : |unitCoordinate x - (((J.idx : ℕ) : ℝ) + 1 / 2) / 2 ^ J.gen| ≤ J.len / 2 := by
    rw [midParam_eq, abs_le]
    constructor <;> linarith
  nlinarith [Real.pi_pos]

/-- The chord between two points of `J` is at most `2π|J|`. -/
theorem norm_circ_sub_circ_le (hx : x ∈ J.set) (hy : y ∈ J.set) :
    ‖circ x - circ y‖ ≤ 2 * Real.pi * J.len := by
  have hu := mem_set_iff_coord'.1 hx
  have hv := mem_set_iff_coord'.1 hy
  rw [← coe_unitCoordinate x, ← coe_unitCoordinate y]
  refine (norm_circ_coe_sub_circ_coe_le _ _).trans ?_
  have h : |unitCoordinate x - unitCoordinate y| ≤ J.len := by
    rw [abs_le]
    constructor <;> linarith
  nlinarith [Real.pi_pos]

/-- `|w - z_J| ≤ π|J|` for `w ∈ Γ_J`. -/
theorem norm_sub_center_le_of_mem_cone (hw : w ∈ J.cone) :
    ‖w - J.center‖ ≤ Real.pi * J.len := by
  obtain ⟨x, hx, rfl⟩ := hw
  rw [center, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 J.len_le_one)]
  calc (1 - J.len) * ‖circ x - J.mid‖ ≤ 1 * (Real.pi * J.len) :=
        mul_le_mul (by linarith [J.len_pos]) (norm_circ_sub_mid_le hx) (norm_nonneg _) zero_le_one
    _ = Real.pi * J.len := one_mul _

/-- `|z_J - x| ≤ (1 + π)|J|` for `x ∈ J`. -/
theorem norm_center_sub_circ_le (hx : x ∈ J.set) :
    ‖J.center - circ x‖ ≤ (1 + Real.pi) * J.len := by
  have h1 := J.norm_center_sub_mid
  have h2 := norm_circ_sub_mid_le hx
  rw [norm_sub_rev] at h2
  have h3 := norm_sub_le_norm_sub_add_norm_sub J.center J.mid (circ x)
  linarith

/-! ### Nested arcs -/

theorem anc_idx (J : Arc) (k : ℕ) :
    ((J.anc k).idx : ℕ) = (J.idx : ℕ) / 2 ^ (J.gen - (J.gen - k)) := rfl

theorem idx_of_le (h : J ≤ K) : (K.idx : ℕ) = (J.idx : ℕ) / 2 ^ (J.gen - K.gen) := by
  have h1 := congrArg (fun L : Arc => (L.idx : ℕ)) h.2
  simp only [anc_idx, Nat.sub_sub_self h.1] at h1
  exact h1.symm

/-- The midpoints of nested arcs: the chord is at most `π(|K| - |J|)`. -/
theorem norm_mid_sub_mid_le (h : J ≤ K) : ‖J.mid - K.mid‖ ≤ Real.pi * (K.len - J.len) := by
  have hl := J.len_pos
  have hD : (1 : ℝ) ≤ 2 ^ (J.gen - K.gen) := one_le_pow₀ one_le_two
  have hlen : K.len = 2 ^ (J.gen - K.gen) * J.len := by
    have := len_anc (J := J) (Nat.sub_le J.gen K.gen)
    rwa [h.2] at this
  have h1 : ((K.idx : ℕ) : ℝ) * 2 ^ (J.gen - K.gen) ≤ ((J.idx : ℕ) : ℝ) := by
    rw [idx_of_le h]
    exact_mod_cast Nat.div_mul_le_self _ _
  have h2 : ((J.idx : ℕ) : ℝ) + 1 ≤ 2 ^ (J.gen - K.gen) * (((K.idx : ℕ) : ℝ) + 1) := by
    rw [idx_of_le h]
    have := Nat.lt_mul_div_succ (J.idx : ℕ) (b := 2 ^ (J.gen - K.gen)) (by positivity)
    exact_mod_cast this
  rw [mid, mid]
  refine (norm_circ_coe_sub_circ_coe_le _ _).trans ?_
  have habs : |(((J.idx : ℕ) : ℝ) + 1 / 2) / 2 ^ J.gen - (((K.idx : ℕ) : ℝ) + 1 / 2) / 2 ^ K.gen| ≤
      (K.len - J.len) / 2 := by
    rw [midParam_eq, midParam_eq, hlen, abs_le]
    have e1 := mul_le_mul_of_nonneg_right h1 hl.le
    have e2 := mul_le_mul_of_nonneg_right h2 hl.le
    constructor <;> nlinarith
  nlinarith [Real.pi_pos]

/-- The centers of nested arcs: `|z_J - z_K| ≤ (1 + π)(|K| - |J|)`. -/
theorem norm_center_sub_center_le (h : J ≤ K) :
    ‖J.center - K.center‖ ≤ (1 + Real.pi) * (K.len - J.len) := by
  have hl := J.len_pos
  have hl1 := J.len_le_one
  have hLl := len_le_len_of_le h
  have he : J.center - K.center =
      ((1 - J.len : ℝ) : ℂ) * (J.mid - K.mid) + ((K.len - J.len : ℝ) : ℂ) * K.mid := by
    rw [center, center]; push_cast; ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mid, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hl1),
    abs_of_nonneg (sub_nonneg.2 hLl)]
  have h1 := norm_mid_sub_mid_le h
  have h2 : (1 - J.len) * ‖J.mid - K.mid‖ ≤ 1 * (Real.pi * (K.len - J.len)) :=
    mul_le_mul (by linarith) h1 (norm_nonneg _) zero_le_one
  linarith

/-- The midpoints of an arc and its parent: the chord is at most `π|J|`. -/
theorem norm_mid_sub_parent_mid_le (h : 1 ≤ J.gen) :
    ‖J.mid - J.parent.mid‖ ≤ Real.pi * J.len := by
  have h1 := norm_mid_sub_mid_le J.le_parent
  rw [parent_len h] at h1
  linarith

/-- `|z_J - z_{J⁻}| ≤ (1 + π)|J|`. -/
theorem norm_center_sub_parent_center_le (h : 1 ≤ J.gen) :
    ‖J.center - J.parent.center‖ ≤ (1 + Real.pi) * J.len := by
  have h1 := norm_center_sub_center_le J.le_parent
  rw [parent_len h] at h1
  linarith

/-- Estimate (5.6): `|z_J - w| ≤ A₀|M|` for `J ⊆ M` and `w ∈ Γ_M`, with `A₀ = 2 + 3π`. -/
theorem norm_center_sub_le_of_le (h : J ≤ M) (hw : w ∈ M.cone) :
    ‖J.center - w‖ ≤ (2 + 3 * Real.pi) * M.len := by
  have h1 := norm_center_sub_center_le h
  have h2 := norm_sub_center_le_of_mem_cone hw
  rw [norm_sub_rev] at h2
  have h3 := norm_sub_le_norm_sub_add_norm_sub J.center M.center w
  nlinarith [Real.pi_pos, J.len_pos, M.len_pos]

end Arc

end StrongCarleson
