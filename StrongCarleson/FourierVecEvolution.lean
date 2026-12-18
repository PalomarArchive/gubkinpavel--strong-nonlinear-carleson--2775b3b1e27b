module

public import StrongCarleson.FourierVecPoisson

/-!
# The evolution step on `L²(𝕋; ℓ²)`

Section 6.1 of the manuscript, formula (6.1) and the paragraph "Evolution between cuts" of the
proof of Lemma 6.2. The step of the evolution is the pointwise operator
`(evoStep a h)(x) = 𝖲(circ x) 𝖳_a (h x)`; in (6.1) it is used with `a = conj (α j)`.

* `evoStep a : H0 →ₗᵢ[ℂ] H0` is a linear isometry (`evoStep_ae`);
* `evoStep_mulL`, `evoStep_smul_ae`: it commutes with multiplication by scalar functions;
* `vecCoeff_evoStep_coord`: its action on Fourier coefficients;
* `evoStep_mem_Aplus`: it maps `𝒜` into the functions with strictly positive frequencies;
* `poissonL_evoStep`: `P[evoStep a h](z) = 𝖲(z) 𝖳_a P[h](z)` for `h ∈ 𝒜`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate
open scoped InnerProductSpace

namespace StrongCarleson

/-! ### Measurability of `x ↦ 𝖲(circ x) (g x)` -/

theorem aestronglyMeasurable_Sdiag_circ {g : UnitAddCircle → L2}
    (hg : AEStronglyMeasurable g mT) :
    AEStronglyMeasurable (fun x => Sdiag (circ x) (g x)) mT := by
  have hterm : ∀ l : ℕ, AEStronglyMeasurable
      (fun x => ((circ x) ^ (l + 1) * coordL l (g x)) • (lp.single 2 l (1 : ℂ) : L2)) mT :=
    fun l => (((continuous_circ.pow (l + 1)).aestronglyMeasurable.mul
      ((coordL l).continuous.comp_aestronglyMeasurable hg)).smul_const _)
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (f := fun (N : ℕ) x => ∑ l ∈ Finset.range N,
      ((circ x) ^ (l + 1) * coordL l (g x)) • (lp.single 2 l (1 : ℂ) : L2))
    (fun N => (Finset.range N).aestronglyMeasurable_fun_sum fun l _ => hterm l)
    (Filter.Eventually.of_forall fun x => ?_)
  have h := (lp.hasSum_single (p := 2) (by simp) (Sdiag (circ x) (g x))).tendsto_sum_nat
  refine h.congr fun N => Finset.sum_congr rfl fun l _ => ?_
  rw [Sdiag_apply (norm_circ x).le, coordL_apply, ← lp.single_smul, smul_eq_mul, mul_one]

/-! ### The evolution step -/

/-- The operator `𝖲(circ x) 𝖳_a` on `ℓ²`. -/
def evoFam (a : ℂ) (x : UnitAddCircle) : L2 →L[ℂ] L2 :=
  (Sdiag (circ x)).comp (Tmob a).toContinuousLinearMap

theorem evoFam_apply (a : ℂ) (x : UnitAddCircle) (c : L2) :
    evoFam a x c = Sdiag (circ x) (Tmob a c) := rfl

theorem norm_evoFam (a : ℂ) (x : UnitAddCircle) (c : L2) : ‖evoFam a x c‖ = ‖c‖ := by
  rw [evoFam_apply, norm_Sdiag_of_norm_eq_one (norm_circ x), norm_Tmob]

theorem norm_evoFam_le (a : ℂ) (x : UnitAddCircle) (c : L2) : ‖evoFam a x c‖ ≤ 1 * ‖c‖ := by
  rw [norm_evoFam, one_mul]

theorem aestronglyMeasurable_evoFam (a : ℂ) (g : UnitAddCircle → L2)
    (hg : AEStronglyMeasurable g mT) : AEStronglyMeasurable (fun x => evoFam a x (g x)) mT :=
  aestronglyMeasurable_Sdiag_circ ((Tmob a).continuous.comp_aestronglyMeasurable hg)

/-- The step of the evolution (6.1): `(evoStep a h)(x) = 𝖲(circ x) 𝖳_a (h x)`, a linear
isometry of `L²(𝕋; ℓ²)`. -/
def evoStep (a : ℂ) : H0 →ₗᵢ[ℂ] H0 where
  toLinearMap := (ptOp (evoFam a) 1 (norm_evoFam_le a) (aestronglyMeasurable_evoFam a)).toLinearMap
  norm_map' := norm_ptOp_of_isometry (norm_evoFam_le a) (aestronglyMeasurable_evoFam a)
    (norm_evoFam a)

theorem evoStep_ae (a : ℂ) (h : H0) :
    evoStep a h =ᵐ[mT] fun x => Sdiag (circ x) (Tmob a (h x)) :=
  ptOp_ae (norm_evoFam_le a) (aestronglyMeasurable_evoFam a) h

/-- The evolution step preserves the pointwise norm. -/
theorem norm_evoStep_ae (a : ℂ) (h : H0) : ∀ᵐ x ∂mT, ‖evoStep a h x‖ = ‖h x‖ := by
  filter_upwards [evoStep_ae a h] with x hx
  rw [hx, ← evoFam_apply, norm_evoFam]

/-- The evolution step commutes with multiplication by a bounded measurable real function. -/
theorem evoStep_mulL (a : ℂ) {φ : UnitAddCircle → ℝ} {C : ℝ} (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) (h : H0) :
    evoStep a (mulL φ hφ C hC h) = mulL φ hφ C hC (evoStep a h) :=
  ptOp_mulL (norm_evoFam_le a) (aestronglyMeasurable_evoFam a) hφ hC h

/-- The evolution step commutes with multiplication by a scalar function. -/
theorem evoStep_smul_ae (a : ℂ) {ψ : UnitAddCircle → ℂ} {h h' : H0}
    (hh : h' =ᵐ[mT] fun x => ψ x • h x) :
    evoStep a h' =ᵐ[mT] fun x => ψ x • evoStep a h x := by
  filter_upwards [evoStep_ae a h', evoStep_ae a h, hh] with x h1 h2 h3
  rw [h1, h2, h3, map_smul, map_smul]

/-! ### Action on Fourier coefficients -/

/-- The coordinate `m` of the `n`-th Fourier coefficient of `evoStep a h` is the coordinate `m`
of `𝖳_a` applied to the Fourier coefficient of `h` with index `n - m - 1`. -/
theorem vecCoeff_evoStep_coord (a : ℂ) (n : ℤ) (h : H0) (m : ℕ) :
    (vecCoeff n (evoStep a h)) m = (Tmob a (vecCoeff (n - m - 1) h)) m := by
  have h1 := vecCoeff_ptwise (n - m - 1) (Tmob a).toContinuousLinearMap h
  rw [LinearIsometry.coe_toContinuousLinearMap] at h1
  rw [← h1, vecCoeff_coord, vecCoeff_coord]
  refine integral_congr_ae ?_
  filter_upwards [evoStep_ae a h, ptwise_ae (Tmob a).toContinuousLinearMap h] with x h2 h3
  rw [h2, h3, Sdiag_apply (norm_circ x).le, LinearIsometry.coe_toContinuousLinearMap,
    ← mul_assoc, ← zpow_natCast, ← zpow_add₀ (circ_ne_zero x)]
  congr 2
  push_cast
  ring

/-- The evolution step maps `𝒜` into the functions with strictly positive frequencies. -/
theorem evoStep_mem_Aplus (a : ℂ) {h : H0} (hh : h ∈ Asub) : evoStep a h ∈ Aplus := by
  intro n hn
  have hn' : n ≤ 0 := not_lt.1 hn
  refine lp.ext (funext fun m => ?_)
  have h1 : vecCoeff (n - m - 1) h = 0 := hh _ (by
    rw [Set.mem_Ici]
    omega)
  rw [vecCoeff_evoStep_coord, h1, map_zero]

/-- The evolution step preserves `𝒜`. -/
theorem evoStep_mem_Asub (a : ℂ) {h : H0} (hh : h ∈ Asub) : evoStep a h ∈ Asub :=
  Aplus_le_Asub (evoStep_mem_Aplus a hh)

/-! ### Action on values in the disk -/

variable {z : ℂ}

/-- The Poisson integral of the evolution step of a monomial of nonnegative frequency. -/
theorem poissonL_evoStep_monoVec (hz : ‖z‖ < 1) (a : ℂ) (n : ℕ) (c : L2) :
    poissonL z (evoStep a (monoVec n c)) = Sdiag z (Tmob a (poissonL z (monoVec n c))) := by
  refine lp.ext (funext fun m => ?_)
  have h1 : poissonInt (fun x => (evoStep a (monoVec n c) x) m) z =
      poissonInt (fun x => (Tmob a c) m • (circ x) ^ (m + 1 + n)) z := by
    refine poissonInt_congr_ae ?_ z
    filter_upwards [evoStep_ae a (monoVec n c), monoVec_ae n c] with x h2 h3
    rw [h2, h3, Sdiag_apply (norm_circ x).le, map_smul, lp.coeFn_smul, Pi.smul_apply,
      zpow_natCast, smul_eq_mul, smul_eq_mul, pow_add]
    ring
  rw [poissonL_coord hz, h1, poissonInt_smul, poissonInt_circ_pow hz,
    poissonL_monoVec_natCast hz, Sdiag_apply hz.le, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, pow_add]
  ring

/-- **Evolution of values**: for `h ∈ 𝒜` the evolution step acts on the value at `z` by
`𝖲(z) 𝖳_a` (proof of Lemma 6.2, "Evolution between cuts"). -/
theorem poissonL_evoStep (hz : ‖z‖ < 1) (a : ℂ) {h : H0} (hh : h ∈ Asub) :
    poissonL z (evoStep a h) = Sdiag z (Tmob a (poissonL z h)) := by
  have h1 := clm_eq_of_mem_specSub
    (F := (poissonL z).comp (evoStep a).toContinuousLinearMap)
    (G := (Sdiag z).comp ((Tmob a).toContinuousLinearMap.comp (poissonL z)))
    (S := Set.Ici 0) (fun n hn c => by
      lift n to ℕ using Set.mem_Ici.1 hn
      exact poissonL_evoStep_monoVec hz a n c) hh
  exact h1

/-- For `h ∈ 𝒜` the value at `z` contracts: `‖P[evoStep a h](z)‖ ≤ |z| ‖P[h](z)‖`. -/
theorem norm_poissonL_evoStep_le (hz : ‖z‖ < 1) (a : ℂ) {h : H0} (hh : h ∈ Asub) :
    ‖poissonL z (evoStep a h)‖ ≤ ‖z‖ * ‖poissonL z h‖ := by
  rw [poissonL_evoStep hz a hh]
  exact (norm_Sdiag_le hz.le _).trans_eq (by rw [norm_Tmob])

end StrongCarleson
