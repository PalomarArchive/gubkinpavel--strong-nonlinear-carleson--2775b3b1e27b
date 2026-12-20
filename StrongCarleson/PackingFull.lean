module

public import StrongCarleson.PackingTriple
public import StrongCarleson.MismatchMean

/-!
# The full boundary data and Lemma 6.3

Section 6.1 of the manuscript, paragraph "The full boundary data", and Lemma 6.3.

* `Ufull α N` is the class of `𝖴_0|_𝕋` in `L²(𝕋; ℓ²)`; its family (6.1) is `V_j = 𝖴_j|_𝕋`
  (`famV_Ufull_ae`);
* the splitting recovers the two responses: `V_j⁺ = Υ(u_j)` and `V_j⁻ = -Υ(-conj s_j)`
  (`posPart_famV_Ufull_ae`, `negPart_famV_Ufull_ae`);
* the triple of Lemma 6.2 is `(F_j, R_j, g)` in the open disk (`gV_Ufull`, `fV_Ufull`,
  `tV_Ufull`);
* `Rfun_sub_Ffun_le_pow`, `Rfun_sub_Ffun_le_exp`: Lemma 6.3, formula (6.3);
* `packingTriple_full`: `(F_j, R_j, g)` is a packing triple.
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate Metric
open scoped InnerProductSpace

namespace StrongCarleson

/-! ### Classes of continuous functions -/

/-- The class of a function in `L²(𝕋; ℓ²)`; it is `0` if the function is not of class `L²`. -/
def toH0 (f : UnitAddCircle → L2) : H0 :=
  open Classical in if h : MemLp f 2 mT then h.toLp f else 0

theorem toH0_ae {f : UnitAddCircle → L2} (hf : Continuous f) : toH0 f =ᵐ[mT] f := by
  have h : MemLp f 2 mT := hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  rw [toH0, dite_eq_left h]
  exact h.coeFn_toLp

/-- The mean value theorem on the unit circle for a function analytic in a neighbourhood of
the closed disk. -/
theorem integral_analytic_circ {F : ℂ → ℂ} (hF : ∀ w ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ F w) :
    ∫ x, F (circ x) ∂mT = F 0 := by
  have h := poissonInt_harmonic (f := F) (fun w hw => (hF w hw).harmonicAt) (w := 0) (by simp)
  rwa [poissonInt_zero_center] at h

/-! ### Definitions -/

/-- The full boundary data: the class of `𝖴_0|_𝕋` in `L²(𝕋; ℓ²)`. -/
def Ufull (α : ℕ → ℂ) (N : ℕ) : H0 := toH0 fun x => Umis α N 0 (circ x)

/-- The class of `Υ(u_j)|_𝕋` in `L²(𝕋; ℓ²)`. -/
def UpsFwd (α : ℕ → ℂ) (j : ℕ) : H0 := toH0 fun x => Ups (fwd α j (circ x))

/-- The class of `-Υ(-conj s_j)|_𝕋` in `L²(𝕋; ℓ²)`. -/
def UpsBwd (α : ℕ → ℂ) (N j : ℕ) : H0 := toH0 fun x => -Ups (-conj (bwd α N j (circ x)))

variable {α : ℕ → ℂ} {z : ℂ}

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

theorem Ufull_ae (N : ℕ) : Ufull α N =ᵐ[mT] fun x => Umis α N 0 (circ x) :=
  toH0_ae ((continuousOn_Umis hα N 0).comp_continuous continuous_circ fun x => by simp)

theorem UpsFwd_ae (j : ℕ) : UpsFwd α j =ᵐ[mT] fun x => Ups (fwd α j (circ x)) :=
  toH0_ae ((continuousOn_Ups_fwd hα j).comp_continuous continuous_circ fun x => by simp)

theorem UpsBwd_ae (N j : ℕ) :
    UpsBwd α N j =ᵐ[mT] fun x => -Ups (-conj (bwd α N j (circ x))) :=
  toH0_ae ((continuousOn_Ups_neg_conj_bwd hα N j).comp_continuous continuous_circ
    fun x => by simp).neg

/-- By (4.12) the family (6.1) of the full boundary data is `V_j = 𝖴_j|_𝕋`. -/
theorem famV_Ufull_ae {N j : ℕ} (hj : j ≤ N) :
    famV α (Ufull α N) j =ᵐ[mT] fun x => Umis α N j (circ x) := by
  induction j with
  | zero => exact Ufull_ae hα N
  | succ j ih =>
    filter_upwards [evoStep_ae (conj (α j)) (famV α (Ufull α N) j), ih (by omega)] with x h1 h2
    rw [famV_succ, h1, h2, Umis_succ_circle hα (by omega) (norm_circ x)]

/-! ### The two Fourier parts -/

/-- The coordinates of `Υ(u_j)` are analytic and vanish at the origin, so `Υ(u_j)|_𝕋` has
only strictly positive frequencies. -/
theorem UpsFwd_mem_Aplus (j : ℕ) : UpsFwd α j ∈ Aplus := by
  intro n hn
  obtain ⟨m, hm⟩ : ∃ m : ℕ, -n = m := Int.eq_ofNat_of_zero_le (by simpa using hn)
  refine lp.ext (funext fun l => ?_)
  rw [vecCoeff_coord, hm]
  have h1 : ∫ x, (circ x) ^ (m : ℤ) * (UpsFwd α j x) l ∂mT =
      ∫ x, (circ x) ^ m * (Ups (fwd α j (circ x))) l ∂mT := by
    refine integral_congr_ae ?_
    filter_upwards [UpsFwd_ae hα j] with x hx
    rw [hx, zpow_natCast]
  have h2 := integral_analytic_circ (F := fun w : ℂ => w ^ m * (Ups (fwd α j w)) l) fun w hw => by
    have hw' := mem_closedBall_zero_iff.mp hw
    exact (analyticAt_id.pow m).mul ((analyticOnNhd_Ups_coord l (fwd α j w)
      (by simpa using norm_fwd_lt_one hα j hw')).comp (analyticAt_fwd hα j hw'))
  rw [h1, h2]
  simp [Ups_zero]

/-- The coordinates of `Υ(-conj s_j)` are anti-analytic, so `Υ(-conj s_j)|_𝕋` has only
nonpositive frequencies. -/
theorem UpsBwd_mem_Bsub (N j : ℕ) : UpsBwd α N j ∈ Bsub := by
  intro n hn
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 1 :=
    ⟨(n - 1).toNat, by have : 0 < n := by simpa using hn
                       omega⟩
  refine lp.ext (funext fun l => ?_)
  rw [vecCoeff_coord]
  have h1 : ∫ x, (circ x) ^ (-n) * (UpsBwd α N j x) l ∂mT =
      ∫ x, conj (-((circ x) ^ (m + 1) * (Ups (-(bwd α N j (circ x)))) l)) ∂mT := by
    refine integral_congr_ae ?_
    filter_upwards [UpsBwd_ae hα N j] with x hx
    have h2 : (circ x) ^ (-n) = conj ((circ x) ^ (m + 1)) := by
      rw [← zpow_natCast, conj_circ_zpow, hm]
      norm_cast
    rw [hx, h2]
    change _ * -((Ups (-conj (bwd α N j (circ x)))) l) = _
    rw [Ups_neg_conj_apply]
    simp
  have h2 := integral_analytic_circ
    (F := fun w : ℂ => -(w ^ (m + 1) * (Ups (-(bwd α N j w))) l)) fun w hw => by
    have hw' := mem_closedBall_zero_iff.mp hw
    exact ((analyticAt_id.pow (m + 1)).mul
      (AnalyticAt.comp (g := fun v => (Ups v) l) (f := fun w => -(bwd α N j w))
        (analyticOnNhd_Ups_coord l (-(bwd α N j w)) (by simpa using norm_bwd_lt_one hα N j hw'))
        (analyticAt_bwd hα N j hw').neg)).neg
  rw [h1, integral_conj, h2]
  simp

theorem famV_Ufull_eq_add {N j : ℕ} (hj : j ≤ N) :
    famV α (Ufull α N) j = UpsFwd α j + UpsBwd α N j := by
  apply Lp.ext
  filter_upwards [famV_Ufull_ae hα hj, Lp.coeFn_add (UpsFwd α j) (UpsBwd α N j), UpsFwd_ae hα j,
    UpsBwd_ae hα N j] with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, Umis, sub_eq_add_neg]

/-- The splitting recovers the forward response: `V_j⁺ = Υ(u_j)`. -/
theorem posPart_famV_Ufull {N j : ℕ} (hj : j ≤ N) :
    posPart (famV α (Ufull α N) j) = UpsFwd α j :=
  posPart_eq_of_add (UpsFwd_mem_Aplus hα j) (UpsBwd_mem_Bsub hα N j) (famV_Ufull_eq_add hα hj)

/-- The splitting recovers the backward response: `V_j⁻ = -Υ(-conj s_j)`. -/
theorem negPart_famV_Ufull {N j : ℕ} (hj : j ≤ N) :
    negPart (famV α (Ufull α N) j) = UpsBwd α N j :=
  negPart_eq_of_add (UpsFwd_mem_Aplus hα j) (UpsBwd_mem_Bsub hα N j) (famV_Ufull_eq_add hα hj)

theorem posPart_famV_Ufull_ae {N j : ℕ} (hj : j ≤ N) :
    posPart (famV α (Ufull α N) j) =ᵐ[mT] fun x => Ups (fwd α j (circ x)) := by
  rw [posPart_famV_Ufull hα hj]
  exact UpsFwd_ae hα j

theorem negPart_famV_Ufull_ae {N j : ℕ} (hj : j ≤ N) :
    negPart (famV α (Ufull α N) j) =ᵐ[mT] fun x => -Ups (-conj (bwd α N j (circ x))) := by
  rw [negPart_famV_Ufull hα hj]
  exact UpsBwd_ae hα N j

/-! ### The triple of the full data -/

/-- For the full data `𝗀 = P[g] = g`. -/
theorem gV_Ufull (N : ℕ) (hz : ‖z‖ < 1) : gV (Ufull α N) z = gfun α N z := by
  rw [← poissonInt_gfun hα N hz, gV]
  refine poissonInt_congr_ae ?_ z
  filter_upwards [Ufull_ae hα N] with x hx
  rw [hx, norm_Umis_sq_circle hα (Nat.zero_le N) (norm_circ x)]

theorem varP_UpsFwd (j : ℕ) (hz : ‖z‖ < 1) : varP z (UpsFwd α j) = Ffun α j z := by
  have h1 : poissonInt (fun x => ‖UpsFwd α j x‖ ^ 2) z = hfwd α j z := by
    have h := poissonInt_gfun hα j hz
    rw [← show gfun α j z = hfwd α j z from rfl, ← h]
    refine poissonInt_congr_ae ?_ z
    filter_upwards [UpsFwd_ae hα j] with x hx
    have h2 := Ffun_circle hα j (norm_circ x)
    rw [Ffun] at h2
    rw [hx, norm_Ups_fwd_sq hα j (norm_circ x).le]
    change _ = hfwd α j (circ x)
    linarith
  rw [varP, h1, poissonL_apply hz, poissonInt_congr_ae (UpsFwd_ae hα j), poissonInt_Ups_fwd hα j hz,
    Ffun_eq_sub_norm_sq hα j hz.le]

theorem varP_UpsBwd (N j : ℕ) (hz : ‖z‖ < 1) :
    gfun α N z - varP z (UpsBwd α N j) = Rfun α N j z := by
  have h1 : poissonInt (fun x => ‖UpsBwd α N j x‖ ^ 2) z = hbwd α N j z := by
    rw [← poissonInt_harmonic (harmonicOnNhd_hbwd hα N j) hz]
    refine poissonInt_congr_ae ?_ z
    filter_upwards [UpsBwd_ae hα N j] with x hx
    have h2 := Rfun_circle hα N j (norm_circ x)
    rw [Rfun] at h2
    rw [hx, norm_neg, norm_Ups_neg_conj_bwd_sq hα N j (norm_circ x).le]
    linarith
  rw [varP, h1, poissonL_apply hz, poissonInt_congr_ae (UpsBwd_ae hα N j), poissonInt_neg,
    poissonInt_Ups_neg_conj_bwd hα N j hz, norm_neg, Rfun_eq_add_norm_sq hα N j hz.le]
  ring

/-- For the full data `𝖿_j = F_j`. -/
theorem fV_Ufull {N j : ℕ} (hj : j ≤ N) (hz : ‖z‖ < 1) :
    fV α (Ufull α N) j z = Ffun α j z := by
  rw [fV, posPart_famV_Ufull hα hj, varP_UpsFwd hα j hz]

/-- For the full data `𝗍_j = R_j`. -/
theorem tV_Ufull {N j : ℕ} (hj : j ≤ N) (hz : ‖z‖ < 1) :
    tV α (Ufull α N) j z = Rfun α N j z := by
  rw [tV, negPart_famV_Ufull hα hj, gV_Ufull hα N hz, varP_UpsBwd hα N j hz]

/-! ### Lemma 6.3 -/

/-- **Lemma 6.3** (debt of a long interval), the first inequality in (6.3):
`R_a(z) - F_b(z) ≤ |z|^{b-a} g(z)`. -/
theorem Rfun_sub_Ffun_le_pow {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) (hz : ‖z‖ < 1) :
    Rfun α N a z - Ffun α b z ≤ ‖z‖ ^ (b - a) * gfun α N z := by
  rw [← tV_Ufull hα (hab.trans hb) hz, ← fV_Ufull hα hb hz, ← gV_Ufull hα N hz]
  exact tV_sub_fV_le_pow α _ hab hz

/-- **Lemma 6.3**, formula (6.3): `R_a(z) - F_b(z) ≤ e^{-(b-a)(1-|z|)} g(z)`. -/
theorem Rfun_sub_Ffun_le_exp {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) (hz : ‖z‖ < 1) :
    Rfun α N a z - Ffun α b z ≤ Real.exp (-((b - a : ℕ) : ℝ) * (1 - ‖z‖)) * gfun α N z :=
  (Rfun_sub_Ffun_le_pow hα hab hb hz).trans
    (mul_le_mul_of_nonneg_right (norm_pow_le_exp z (b - a)) (gfun_nonneg hα N hz.le))

/-- `(F_j, R_j, g)` is a packing triple: Lemma 6.2 for the full boundary data. Properties (a)
and (b) are Lemma 4.1 and the monotonicity of `F_j`, `R_j`; property (c) is Lemma 6.3. -/
theorem packingTriple_full (N : ℕ) : PackingTriple N (Ffun α) (Rfun α N) (gfun α N) where
  cont_g := (continuousOn_gfun hα N).mono ball_subset_closedBall
  cont_f i _ := (continuousOn_Ffun hα i).mono ball_subset_closedBall
  cont_t i _ := (continuousOn_Rfun hα N i).mono ball_subset_closedBall
  g_mean _ _ hr hw := circleAverage_poissonKernel_smul_gfun hα N hr.le hw
  f_super i _ := superMean_Ffun hα i
  t_sub i _ := subMean_Rfun hα N i
  f_mono _ _ hij _ _ hz := Ffun_mono hα hij hz.le
  t_mono _ _ hij hj _ hz := Rfun_mono hα hij hj hz.le
  f_nonneg i _ _ hz := Ffun_nonneg hα i hz.le
  f_le_t _ hi _ hz := Ffun_le_Rfun hα hi hz.le
  t_le_g _ hi _ hz := Rfun_le_gfun hα hi hz.le
  decouple _ _ hab hb _ hz := Rfun_sub_Ffun_le_exp hα hab hb hz

end

end StrongCarleson
