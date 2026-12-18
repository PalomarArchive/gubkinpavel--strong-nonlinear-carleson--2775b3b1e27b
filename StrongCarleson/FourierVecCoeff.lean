module

public import StrongCarleson.FourierVecDefs

/-!
# Vector monomials, Fourier coefficients and spectral subspaces of `L²(𝕋; ℓ²)`

Preparation for Lemma 6.2 of the manuscript (Section 6.1): the Fourier expansion of the
coordinates of a function of class `L²(𝕋; ℓ²)`.

* `monoVec n c` is the monomial `ζ ↦ ζ^n c`, `monoL n` is the isometry `c ↦ monoVec n c`;
* `vecCoeff n h = ∫ ζ^(-n) h dm` is the `n`-th Fourier coefficient, a vector of `ℓ²`
  (`vecCoeff_eq_integral`); it is the adjoint of `monoL n` (`inner_monoVec_left`);
* `specSub S` is the closed subspace of functions with spectrum in `S ⊆ ℤ`;
  `Asub`, `Aplus`, `Bsub` are the subspaces `𝒜` (frequencies `≥ 0`), frequencies `> 0`, and
  `ℬ` (frequencies `≤ 0`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate
open scoped InnerProductSpace

namespace StrongCarleson

/-! ### Powers of `circ` -/

theorem circ_ne_zero (x : UnitAddCircle) : circ x ≠ 0 := by
  intro h
  have h1 := norm_circ x
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem norm_circ_zpow (x : UnitAddCircle) (n : ℤ) : ‖(circ x) ^ n‖ = 1 := by
  rw [norm_zpow, norm_circ, one_zpow]

theorem conj_circ_zpow (x : UnitAddCircle) (n : ℤ) : conj ((circ x) ^ n) = (circ x) ^ (-n) := by
  rw [map_zpow₀, ← Complex.inv_eq_conj (norm_circ x), inv_zpow, zpow_neg]

theorem continuous_circ_zpow (n : ℤ) : Continuous fun x : UnitAddCircle => (circ x) ^ n :=
  continuous_circ.zpow₀ n fun x => Or.inl (circ_ne_zero x)

theorem circ_zpow_eq_fourier (n : ℤ) (x : UnitAddCircle) : (circ x) ^ n = fourier n x := by
  rw [fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]

/-- `∫ ζ^k dm = 1` for `k = 0` and `0` otherwise. -/
theorem integral_circ_zpow (k : ℤ) : ∫ x, (circ x) ^ k ∂mT = if k = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) k) 0
  rw [fourierCoeff] at h
  simp only [neg_zero, fourier_zero, one_smul, Pi.single_apply] at h
  simp only [circ_zpow_eq_fourier]
  rw [h]
  simp only [eq_comm]

theorem aestronglyMeasurable_circ_zpow_smul (n : ℤ) {g : UnitAddCircle → L2}
    (hg : AEStronglyMeasurable g mT) : AEStronglyMeasurable (fun x => (circ x) ^ n • g x) mT :=
  (continuous_circ_zpow n).aestronglyMeasurable.smul hg

theorem integrable_circ_zpow_smul (n : ℤ) (h : H0) :
    Integrable (fun x => (circ x) ^ n • h x) mT :=
  (H0_integrable h).mono (aestronglyMeasurable_circ_zpow_smul n (Lp.aestronglyMeasurable h))
    (Filter.Eventually.of_forall fun x => by rw [norm_smul, norm_circ_zpow, one_mul])

/-! ### Monomials -/

theorem memLp_monoVec (n : ℤ) (c : L2) :
    MemLp (fun x : UnitAddCircle => (circ x) ^ n • c) 2 mT :=
  MemLp.of_bound (aestronglyMeasurable_circ_zpow_smul n aestronglyMeasurable_const) ‖c‖
    (Filter.Eventually.of_forall fun x => by rw [norm_smul, norm_circ_zpow, one_mul])

/-- The vector monomial `ζ ↦ ζ^n c` as an element of `L²(𝕋; ℓ²)`. -/
def monoVec (n : ℤ) (c : L2) : H0 := (memLp_monoVec n c).toLp _

theorem monoVec_ae (n : ℤ) (c : L2) : monoVec n c =ᵐ[mT] fun x => (circ x) ^ n • c :=
  (memLp_monoVec n c).coeFn_toLp

theorem monoVec_add (n : ℤ) (c d : L2) : monoVec n (c + d) = monoVec n c + monoVec n d := by
  apply Lp.ext
  filter_upwards [monoVec_ae n (c + d), monoVec_ae n c, monoVec_ae n d,
    Lp.coeFn_add (monoVec n c) (monoVec n d)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3, smul_add]

theorem monoVec_smul (n : ℤ) (t : ℂ) (c : L2) : monoVec n (t • c) = t • monoVec n c := by
  apply Lp.ext
  filter_upwards [monoVec_ae n (t • c), monoVec_ae n c,
    Lp.coeFn_smul t (monoVec n c)] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_comm]

/-- `‖ζ^n c‖ = ‖c‖` in `L²(𝕋; ℓ²)`. -/
theorem norm_monoVec (n : ℤ) (c : L2) : ‖monoVec n c‖ = ‖c‖ := by
  have h1 : ‖monoVec n c‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [H0_norm_sq]
    have h2 : ∫ x, ‖monoVec n c x‖ ^ 2 ∂mT = ∫ _x, ‖c‖ ^ 2 ∂mT := by
      refine integral_congr_ae ?_
      filter_upwards [monoVec_ae n c] with x hx
      rw [hx, norm_smul, norm_circ_zpow, one_mul]
    rw [h2]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- The isometry `c ↦ ζ^n c` from `ℓ²` to `L²(𝕋; ℓ²)`. -/
def monoL (n : ℤ) : L2 →ₗᵢ[ℂ] H0 where
  toFun c := monoVec n c
  map_add' c d := monoVec_add n c d
  map_smul' t c := monoVec_smul n t c
  norm_map' c := norm_monoVec n c

@[simp]
theorem monoL_apply (n : ℤ) (c : L2) : monoL n c = monoVec n c := rfl

@[simp]
theorem monoVec_zero (n : ℤ) : monoVec n 0 = 0 := map_zero (monoL n)

/-! ### Fourier coefficients -/

/-- The `n`-th Fourier coefficient `∫ ζ^(-n) h dm ∈ ℓ²` of `h ∈ L²(𝕋; ℓ²)`, defined as the
adjoint of `c ↦ ζ^n c`; see `vecCoeff_eq_integral`. -/
def vecCoeff (n : ℤ) : H0 →L[ℂ] L2 :=
  ContinuousLinearMap.adjoint (monoL n).toContinuousLinearMap

/-- `⟪ζ^n c, h⟫ = ⟪c, ĥ(n)⟫`. -/
theorem inner_monoVec_left (n : ℤ) (c : L2) (h : H0) :
    ⟪monoVec n c, h⟫_ℂ = ⟪c, vecCoeff n h⟫_ℂ :=
  (ContinuousLinearMap.adjoint_inner_right (monoL n).toContinuousLinearMap c h).symm

/-- `⟪h, ζ^n c⟫ = ⟪ĥ(n), c⟫`. -/
theorem inner_monoVec_right (n : ℤ) (c : L2) (h : H0) :
    ⟪h, monoVec n c⟫_ℂ = ⟪vecCoeff n h, c⟫_ℂ :=
  (ContinuousLinearMap.adjoint_inner_left (monoL n).toContinuousLinearMap c h).symm

theorem norm_vecCoeff_le (n : ℤ) (h : H0) : ‖vecCoeff n h‖ ≤ ‖h‖ := by
  have h1 : ‖vecCoeff n‖ ≤ 1 := by
    rw [vecCoeff, LinearIsometryEquiv.norm_map]
    exact (monoL n).norm_toContinuousLinearMap_le
  calc ‖vecCoeff n h‖ ≤ ‖vecCoeff n‖ * ‖h‖ := (vecCoeff n).le_opNorm h
    _ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
    _ = ‖h‖ := one_mul _

/-- The Fourier coefficient as a Bochner integral. -/
theorem vecCoeff_eq_integral (n : ℤ) (h : H0) :
    vecCoeff n h = ∫ x, (circ x) ^ (-n) • h x ∂mT := by
  refine ext_inner_left ℂ fun c => ?_
  rw [← inner_monoVec_left, H0_inner, ← integral_inner (integrable_circ_zpow_smul (-n) h)]
  refine integral_congr_ae ?_
  filter_upwards [monoVec_ae n c] with x hx
  rw [hx, inner_smul_left, inner_smul_right, conj_circ_zpow]

/-- The coordinates of the Fourier coefficient are the scalar Fourier coefficients of the
coordinate functions. -/
theorem vecCoeff_coord (n : ℤ) (h : H0) (l : ℕ) :
    (vecCoeff n h) l = ∫ x, (circ x) ^ (-n) * (h x) l ∂mT := by
  have h1 := (coordL l).integral_comp_comm (integrable_circ_zpow_smul (-n) h)
  simp only [map_smul, coordL_apply, smul_eq_mul] at h1
  rw [vecCoeff_eq_integral, h1]

/-- Fourier coefficients of a monomial. -/
theorem vecCoeff_monoVec (m n : ℤ) (c : L2) :
    vecCoeff m (monoVec n c) = if m = n then c else 0 := by
  have h1 : ∫ x, (circ x) ^ (-m) • (monoVec n c) x ∂mT = ∫ x, (circ x) ^ (n - m) • c ∂mT := by
    refine integral_congr_ae ?_
    filter_upwards [monoVec_ae n c] with x hx
    rw [hx, smul_smul, ← zpow_add₀ (circ_ne_zero x), neg_add_eq_sub]
  rw [vecCoeff_eq_integral, h1, integral_smul_const, integral_circ_zpow]
  by_cases hmn : m = n
  · simp [hmn]
  · have h2 : n - m ≠ 0 := fun h => hmn (sub_eq_zero.1 h).symm
    simp [hmn, h2]

/-- Fourier coefficients commute with operators acting pointwise. -/
theorem vecCoeff_ptwise (n : ℤ) (T : L2 →L[ℂ] L2) (h : H0) :
    vecCoeff n (ptwise T h) = T (vecCoeff n h) := by
  rw [vecCoeff_eq_integral, vecCoeff_eq_integral,
    ← T.integral_comp_comm (integrable_circ_zpow_smul (-n) h)]
  refine integral_congr_ae ?_
  filter_upwards [ptwise_ae T h] with x hx
  rw [hx, map_smul]

/-! ### Spectral subspaces -/

/-- The subspace of functions in `L²(𝕋; ℓ²)` whose Fourier coefficients vanish outside `S`. -/
def specSub (S : Set ℤ) : Submodule ℂ H0 where
  carrier := {h | ∀ n, n ∉ S → vecCoeff n h = 0}
  add_mem' ha hb n hn := by rw [map_add, ha n hn, hb n hn, add_zero]
  zero_mem' n _ := map_zero _
  smul_mem' t h hh n hn := by rw [map_smul, hh n hn, smul_zero]

theorem mem_specSub {S : Set ℤ} {h : H0} : h ∈ specSub S ↔ ∀ n, n ∉ S → vecCoeff n h = 0 :=
  Iff.rfl

theorem isClosed_specSub (S : Set ℤ) : IsClosed (specSub S : Set H0) := by
  have h1 : (specSub S : Set H0) = ⋂ n, ⋂ (_ : n ∉ S), {h | vecCoeff n h = 0} := by
    ext h
    simp [mem_specSub]
  rw [h1]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_eq (vecCoeff n).continuous continuous_const

instance instCompleteSpaceSpecSub (S : Set ℤ) : CompleteSpace (specSub S) :=
  (isClosed_specSub S).completeSpace_coe

theorem specSub_mono {S S' : Set ℤ} (h : S ⊆ S') : specSub S ≤ specSub S' :=
  fun _ hf n hn => hf n fun hn' => hn (h hn')

theorem monoVec_mem_specSub {S : Set ℤ} {n : ℤ} (hn : n ∈ S) (c : L2) :
    monoVec n c ∈ specSub S := by
  intro m hm
  rw [vecCoeff_monoVec, ite_eq_right]
  rintro rfl
  exact hm hn

theorem monoVec_mem_specSub_iff {S : Set ℤ} {n : ℤ} {c : L2} :
    monoVec n c ∈ specSub S ↔ n ∈ S ∨ c = 0 := by
  constructor
  · intro h
    by_contra hc
    rw [not_or] at hc
    have h1 := h n hc.1
    rw [vecCoeff_monoVec, ite_eq_left rfl] at h1
    exact hc.2 h1
  · rintro (h | rfl)
    · exact monoVec_mem_specSub h c
    · rw [monoVec_zero]
      exact zero_mem _

/-- The subspace `𝒜` of Section 6.1: frequencies `≥ 0`. -/
abbrev Asub : Submodule ℂ H0 := specSub (Set.Ici 0)

/-- The subspace of functions with frequencies `> 0`. -/
abbrev Aplus : Submodule ℂ H0 := specSub (Set.Ioi 0)

/-- The subspace `ℬ` of Section 6.1: frequencies `≤ 0`. -/
abbrev Bsub : Submodule ℂ H0 := specSub (Set.Iic 0)

theorem Aplus_le_Asub : Aplus ≤ Asub := specSub_mono Set.Ioi_subset_Ici_self

end StrongCarleson
