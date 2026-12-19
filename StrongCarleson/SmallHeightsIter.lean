module

public import StrongCarleson.SmallHeightsParams
public import StrongCarleson.TreeCount
public import StrongCarleson.MainTheoremHeights

/-!
# Iteration of the recursion (9.6): the estimates (9.12) and (9.7)

The paragraph "Iteration" of the proof of Proposition 9.2 of the manuscript. From the recursion
`RecursionStep pstar ϱ C M0` we derive

* `Lcount_le`: `L_ℓ ≤ N + 1`;
* `rpow_mul_Lcount_zero_le`: the estimate (9.12) with the remainder after `n` iterations,
  `σ^p L₀ ≤ C 64^p e^{4(ϱ+2)} ∑_{ℓ<n} p_*^ℓ (σ/q_ℓ)^{p+3/2} ∫_{Bd_ℓ} g^p + σ^p p_*^n (N+1)`;
* `Lcount_zero_le`: the first bound in (9.7), `L₀ ≤ C σ^{-p} (1+B)^{2p+3} E_p`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace StrongCarleson

variable {α : ℕ → ℂ} {N : ℕ} {𝒯 : Finset Arc} {ϱ σ B p pstar C ς : ℝ} {M0 ℓ : ℕ} {J : Arc}

/-! ### The counts `L_ℓ` -/

theorem crossSet_subset_range (α : ℕ → ℂ) (N : ℕ) (𝒯 : Finset Arc) (ς : ℝ) (J : Arc) :
    crossSet α N 𝒯 ς J ⊆ Finset.range (N + 1) := by
  classical
  intro b hb
  unfold crossSet at hb
  split_ifs at hb
  · exact (Finset.mem_filter.1 hb).1
  · simp at hb

theorem crossSet_of_notMem (h : J ∉ 𝒯) : crossSet α N 𝒯 ς J = ∅ := by
  simp [crossSet, h]

theorem accL_of_notMem (h : J ∉ 𝒯) : accL α N 𝒯 ϱ M0 σ B ℓ J = ∅ :=
  Finset.subset_empty.1 (accAt_subset.trans (crossSet_of_notMem h).subset)

/-- `L_ℓ` as a sum over all arcs up to a generation bounding the tree. -/
theorem Lcount_eq_sum_arcsUpTo {n : ℕ} (h : ∀ J ∈ 𝒯, J.gen ≤ n) :
    Lcount α N 𝒯 ϱ M0 σ B ℓ =
      ∑ J ∈ arcsUpTo n, ((accL α N 𝒯 ϱ M0 σ B ℓ J).card : ℝ) * J.len := by
  unfold Lcount
  refine Finset.sum_subset (fun J hJ => mem_arcsUpTo.2 (h J hJ)) fun J _ hJ => ?_
  rw [accL_of_notMem hJ]
  simp

theorem Lcount_nonneg : 0 ≤ Lcount α N 𝒯 ϱ M0 σ B ℓ :=
  Finset.sum_nonneg fun J _ => mul_nonneg (Nat.cast_nonneg _) J.len_pos.le

/-- `L_ℓ ≤ N + 1`: a cut is accepted at most once on a branch. -/
theorem Lcount_le : Lcount α N 𝒯 ϱ M0 σ B ℓ ≤ N + 1 := by
  rw [Lcount_eq_sum_arcsUpTo (n := 𝒯.sup Arc.gen) fun J hJ => Finset.le_sup (f := Arc.gen) hJ]
  exact sum_card_accAt_mul_len_le (ThetaL_nonneg ϱ M0 σ B ℓ)
    (fun J => crossSet_subset_range α N 𝒯 (sigL σ ℓ) J) _

/-- The accepted pairs of generation at most `n` contribute at most `L_ℓ`. -/
theorem sum_arcsUpTo_le_Lcount (n : ℕ) :
    ∑ J ∈ arcsUpTo n, ((accL α N 𝒯 ϱ M0 σ B ℓ J).card : ℝ) * J.len ≤
      Lcount α N 𝒯 ϱ M0 σ B ℓ := by
  rw [Lcount_eq_sum_arcsUpTo (n := max n (𝒯.sup Arc.gen)) fun J hJ =>
    (Finset.le_sup (f := Arc.gen) hJ).trans (le_max_right _ _)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_)
    fun J _ _ => mul_nonneg (Nat.cast_nonneg _) J.len_pos.le
  exact mem_arcsUpTo.2 ((mem_arcsUpTo.1 hJ).trans (le_max_left _ _))

/-! ### The abstract iteration -/

/-- Iterating `L_ℓ ≤ t_ℓ + r L_{ℓ+1}`. -/
theorem le_sum_add_of_recursion {L t : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ ℓ, L ℓ ≤ t ℓ + r * L (ℓ + 1)) (n : ℕ) :
    L 0 ≤ ∑ ℓ ∈ Finset.range n, r ^ ℓ * t ℓ + r ^ n * L n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left (h n) (pow_nonneg hr n)
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-! ### The band integrals -/

theorem measurableSet_band (hα : ∀ j < N, ‖α j‖ < 1) (ϱ q T : ℝ) :
    MeasurableSet (band α N ϱ q T) := by
  have hc := (continuous_height hα).measurable
  exact (measurableSet_le measurable_const hc).inter (measurableSet_le hc measurable_const)

/-- On the band `g ≥ q/64`, hence `g ≤ (64/q)^{p-1} g^p`. -/
theorem setIntegral_band_height_le (hα : ∀ j < N, ‖α j‖ < 1) (hp : 1 ≤ p) {q : ℝ} (hq : 0 < q)
    (T : ℝ) :
    ∫ x in band α N ϱ q T, height α N x ∂mT ≤
      (64 / q) ^ (p - 1) * ∫ x in band α N ϱ q T, height α N x ^ p ∂mT := by
  rw [← integral_const_mul]
  have hi1 : Integrable (fun x => height α N x) mT :=
    (continuous_height hα).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine setIntegral_mono_on hi1.integrableOn
    ((integrable_height_rpow hα (by linarith)).const_mul _).integrableOn
    (measurableSet_band hα ϱ q T) fun x hx => ?_
  have h1 : q / 64 ≤ height α N x := hx.1
  have hpos : 0 < height α N x := lt_of_lt_of_le (by positivity) h1
  have h2 : 1 ≤ 64 / q * height α N x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    linarith
  have h3 : (1 : ℝ) ≤ (64 / q * height α N x) ^ (p - 1) :=
    Real.one_le_rpow h2 (by linarith)
  have h4 : height α N x ^ p = height α N x * height α N x ^ (p - 1) := by
    rw [Real.rpow_sub_one hpos.ne']
    field_simp
  rw [h4, Real.mul_rpow (by positivity) hpos.le] at *
  nlinarith [mul_le_mul_of_nonneg_left h3 hpos.le]

theorem setIntegral_band_rpow_nonneg (hα : ∀ j < N, ‖α j‖ < 1) (ϱ q T p : ℝ) :
    0 ≤ ∫ x in band α N ϱ q T, height α N x ^ p ∂mT :=
  setIntegral_nonneg (measurableSet_band hα ϱ q T) fun x _ =>
    Real.rpow_nonneg (height_nonneg hα x) p

theorem setIntegral_band_rpow_le_Ep (hα : ∀ j < N, ‖α j‖ < 1) (hp : 0 ≤ p) (ϱ q T : ℝ) :
    ∫ x in band α N ϱ q T, height α N x ^ p ∂mT ≤ Ep p α N :=
  setIntegral_le_integral (integrable_height_rpow hα hp)
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (height_nonneg hα x) p)

/-! ### The estimate (9.12) -/

/-- `σ^p (Ξ/q) (64/q)^{p-1} = 64^p e^{4(ϱ+2)} (σ/q)^{p+3/2}` with `q = σ/A`. -/
theorem rpow_mul_Xi_div_mul_eq {A E : ℝ} (hσ : 0 < σ) (hA : 0 < A) :
    σ ^ p * (64 * E * A ^ (3 / 2 : ℝ) / (σ / A)) * (64 / (σ / A)) ^ (p - 1) =
      64 ^ p * E * A ^ (p + 3 / 2 : ℝ) := by
  have h64 : 64 / (σ / A) = 64 * A / σ := by field_simp
  have hne : 64 * A / σ ≠ 0 := by positivity
  have hσp : 0 < σ ^ p := Real.rpow_pos_of_pos hσ p
  rw [h64, Real.rpow_sub_one hne, Real.div_rpow (by positivity) hσ.le,
    Real.mul_rpow (by norm_num) hA.le, Real.rpow_add hA]
  field_simp

/-- One term of (9.12). -/
theorem rpow_mul_step_le (hα : ∀ j < N, ‖α j‖ < 1) (hp : 1 ≤ p) (hC : 0 ≤ C) (hM0 : 1 ≤ M0)
    (hσ : 0 < σ) :
    σ ^ p * (C * (XiL ϱ M0 σ B ℓ / qL M0 σ B ℓ) *
        ∫ x in band α N ϱ (qL M0 σ B ℓ) σ, height α N x ∂mT) ≤
      C * 64 ^ p * Real.exp (4 * (ϱ + 2)) * (AL M0 B ℓ ^ (p + 3 / 2 : ℝ) *
        ∫ x in band α N ϱ (qL M0 σ B ℓ) σ, height α N x ^ p ∂mT) := by
  have hq : 0 < qL M0 σ B ℓ := qL_pos hM0 hσ
  have hA : 0 < AL M0 B ℓ := AL_pos hM0
  have h1 := setIntegral_band_height_le (ϱ := ϱ) hα hp hq σ
  have hX : 0 ≤ XiL ϱ M0 σ B ℓ / qL M0 σ B ℓ := by
    rw [XiL_eq hσ]
    positivity
  have h2 := rpow_mul_Xi_div_mul_eq (p := p) (E := Real.exp (4 * (ϱ + 2))) hσ hA
  rw [← qL_eq M0 σ B ℓ, ← XiL_eq hσ] at h2
  have hσp : 0 ≤ σ ^ p := Real.rpow_nonneg hσ.le p
  calc σ ^ p * (C * (XiL ϱ M0 σ B ℓ / qL M0 σ B ℓ) *
        ∫ x in band α N ϱ (qL M0 σ B ℓ) σ, height α N x ∂mT)
      ≤ σ ^ p * (C * (XiL ϱ M0 σ B ℓ / qL M0 σ B ℓ) * ((64 / qL M0 σ B ℓ) ^ (p - 1) *
        ∫ x in band α N ϱ (qL M0 σ B ℓ) σ, height α N x ^ p ∂mT)) := by
        gcongr
    _ = C * (σ ^ p * (XiL ϱ M0 σ B ℓ / qL M0 σ B ℓ) * (64 / qL M0 σ B ℓ) ^ (p - 1)) *
        ∫ x in band α N ϱ (qL M0 σ B ℓ) σ, height α N x ^ p ∂mT := by ring
    _ = _ := by rw [h2]; ring

/-- The estimate (9.12) with the remainder after `n` iterations of the recursion (9.6). -/
theorem rpow_mul_Lcount_zero_le (hp : 1 ≤ p) (hps0 : 0 ≤ pstar) (hC : 0 ≤ C) (hM0 : 1 ≤ M0)
    (hR : RecursionStep pstar ϱ C M0) (hα : ∀ j, ‖α j‖ < 1) (hσ : 0 < σ)
    (hB : B = max σ (σ ^ 2)) (h𝒯 : StoppedTree α N σ B 𝒯) (n : ℕ) :
    σ ^ p * Lcount α N 𝒯 ϱ M0 σ B 0 ≤
      C * 64 ^ p * Real.exp (4 * (ϱ + 2)) *
          ∑ ℓ ∈ Finset.range n, pstar ^ ℓ * AL M0 B ℓ ^ (p + 3 / 2 : ℝ) *
            ∫ x in band α N ϱ (qL M0 σ B ℓ) σ, height α N x ^ p ∂mT +
        σ ^ p * (pstar ^ n * (N + 1)) := by
  subst hB
  have hα' : ∀ j < N, ‖α j‖ < 1 := fun j _ => hα j
  have hσp : 0 ≤ σ ^ p := Real.rpow_nonneg hσ.le p
  have h1 := le_sum_add_of_recursion hps0 (fun ℓ => hR α N hα σ hσ 𝒯 h𝒯 ℓ) n
  have h2 := mul_le_mul_of_nonneg_left h1 hσp
  have h3 : σ ^ p * (pstar ^ n * Lcount α N 𝒯 ϱ M0 σ (max σ (σ ^ 2)) n) ≤
      σ ^ p * (pstar ^ n * (N + 1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Lcount_le (pow_nonneg hps0 n)) hσp
  refine h2.trans ?_
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun ℓ _ => ?_) h3
  have h4 := mul_le_mul_of_nonneg_left
    (rpow_mul_step_le (ϱ := ϱ) (B := max σ (σ ^ 2)) (ℓ := ℓ) hα' hp hC hM0 hσ) (pow_nonneg hps0 ℓ)
  calc σ ^ p * (pstar ^ ℓ * (C * (XiL ϱ M0 σ (max σ (σ ^ 2)) ℓ / qL M0 σ (max σ (σ ^ 2)) ℓ) *
        ∫ x in band α N ϱ (qL M0 σ (max σ (σ ^ 2)) ℓ) σ, height α N x ∂mT))
      = pstar ^ ℓ * (σ ^ p * (C * (XiL ϱ M0 σ (max σ (σ ^ 2)) ℓ / qL M0 σ (max σ (σ ^ 2)) ℓ) *
        ∫ x in band α N ϱ (qL M0 σ (max σ (σ ^ 2)) ℓ) σ, height α N x ∂mT)) := by ring
    _ ≤ _ := h4
    _ = _ := by ring

/-! ### The first bound in (9.7) -/

/-- The constant of the first bound in (9.7). -/
def lcConst (p ϱ C : ℝ) (M0 : ℕ) : ℝ :=
  C * 64 ^ p * Real.exp (4 * (ϱ + 2)) * (aConst M0 ^ (p + 3 / 2 : ℝ) * geomWeight (2 * p + 3))

theorem lcConst_nonneg (hC : 0 ≤ C) (hM0 : 1 ≤ M0) : 0 ≤ lcConst p ϱ C M0 := by
  have ha : 0 ≤ aConst M0 := by linarith [one_le_aConst hM0]
  have hg := geomWeight_nonneg (2 * p + 3)
  unfold lcConst
  positivity

theorem pstar_le_half (hp : 1 ≤ p) (hps0 : 0 ≤ pstar)
    (hps : pstar * 4 ^ (p + 3 / 2 : ℝ) ≤ 1 / 2) : pstar ≤ 1 / 2 := by
  have h4 : (1 : ℝ) ≤ 4 ^ (p + 3 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by linarith)
  nlinarith

/-- The first bound in (9.7): `L₀ ≤ C σ^{-p} (1 + B)^{2p+3} E_p`. -/
theorem Lcount_zero_le (hp : 1 ≤ p) (hps0 : 0 ≤ pstar) (hps : pstar * 4 ^ (p + 3 / 2 : ℝ) ≤ 1 / 2)
    (hC : 0 ≤ C) (hM0 : 1 ≤ M0) (hR : RecursionStep pstar ϱ C M0) (hα : ∀ j, ‖α j‖ < 1)
    (hσ : 0 < σ) (hB : B = max σ (σ ^ 2)) (h𝒯 : StoppedTree α N σ B 𝒯) :
    Lcount α N 𝒯 ϱ M0 σ B 0 ≤
      lcConst p ϱ C M0 * σ ^ (-p) * (1 + B) ^ (2 * p + 3) * Ep p α N := by
  have hα' : ∀ j < N, ‖α j‖ < 1 := fun j _ => hα j
  have hB0 : 0 ≤ B := by rw [hB]; exact (hσ.le).trans (le_max_left _ _)
  have hE : 0 ≤ Ep p α N := Ep_nonneg hα' p
  have hσp : 0 < σ ^ p := Real.rpow_pos_of_pos hσ p
  have hK : 0 ≤ C * 64 ^ p * Real.exp (4 * (ϱ + 2)) := by positivity
  have ha : 0 ≤ aConst M0 := by linarith [one_le_aConst hM0]
  set D : ℝ := aConst M0 ^ (p + 3 / 2 : ℝ) * (1 + B) ^ (2 * p + 3) with hD
  have hD0 : 0 ≤ D := by positivity
  have hmain : ∀ n : ℕ, σ ^ p * Lcount α N 𝒯 ϱ M0 σ B 0 ≤
      C * 64 ^ p * Real.exp (4 * (ϱ + 2)) * (D * geomWeight (2 * p + 3) * Ep p α N) +
        σ ^ p * (pstar ^ n * (N + 1)) := fun n => by
    refine (rpow_mul_Lcount_zero_le hp hps0 hC hM0 hR hα hσ hB h𝒯 n).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hK) le_rfl
    calc ∑ ℓ ∈ Finset.range n, pstar ^ ℓ * AL M0 B ℓ ^ (p + 3 / 2 : ℝ) *
          ∫ x in band α N ϱ (qL M0 σ B ℓ) σ, height α N x ^ p ∂mT
        ≤ ∑ ℓ ∈ Finset.range n, D * ((1 / 2 : ℝ) ^ ℓ * (1 + (ℓ : ℝ)) ^ (2 * p + 3)) *
          Ep p α N := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          exact mul_le_mul (pstar_pow_mul_AL_rpow_le hp hps0 hps hM0 hB0)
            (setIntegral_band_rpow_le_Ep hα' (by linarith) _ _ _)
            (setIntegral_band_rpow_nonneg hα' _ _ _ _) (by positivity)
      _ = D * (∑ ℓ ∈ Finset.range n, (1 / 2 : ℝ) ^ ℓ * (1 + (ℓ : ℝ)) ^ (2 * p + 3)) *
          Ep p α N := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ D * geomWeight (2 * p + 3) * Ep p α N := by
          gcongr
          exact sum_geomWeight_le _ n
  have hlim : Filter.Tendsto (fun n : ℕ =>
      C * 64 ^ p * Real.exp (4 * (ϱ + 2)) * (D * geomWeight (2 * p + 3) * Ep p α N) +
        σ ^ p * (pstar ^ n * (N + 1))) Filter.atTop
      (nhds (C * 64 ^ p * Real.exp (4 * (ϱ + 2)) * (D * geomWeight (2 * p + 3) * Ep p α N) +
        σ ^ p * (0 * (N + 1)))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hps0
      (lt_of_le_of_lt (pstar_le_half hp hps0 hps) (by norm_num))).mul_const _).const_mul
        _).const_add _
  have h5 := ge_of_tendsto' hlim hmain
  have h6 : Lcount α N 𝒯 ϱ M0 σ B 0 = σ ^ (-p) * (σ ^ p * Lcount α N 𝒯 ϱ M0 σ B 0) := by
    rw [← mul_assoc, ← Real.rpow_add hσ]
    simp
  rw [h6]
  refine (mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hσ.le _)).trans (le_of_eq ?_)
  unfold lcConst
  rw [hD]
  ring

end StrongCarleson
