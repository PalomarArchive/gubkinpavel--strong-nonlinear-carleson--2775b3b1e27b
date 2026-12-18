module

public import StrongCarleson.FourierVecCoeff

/-!
# Uniqueness of vector Fourier coefficients, density of monomials, Fourier parts

Preparation for Lemma 6.2 of the manuscript (Section 6.1).

* `eq_zero_of_vecCoeff_eq_zero`: a function of class `L²(𝕋; ℓ²)` all of whose Fourier
  coefficients vanish is zero (coordinatewise, from the completeness of `fourierBasis`);
* `span_monoVec_closure`: the monomials `ζ^n c`, `n ∈ S`, span a dense subspace of `specSub S`;
* `specSub_orthogonal`: `(specSub S)ᗮ = specSub Sᶜ`; in particular `Aplusᗮ = Bsub`;
* `clm_eq_of_mem_specSub`: continuous linear maps which agree on monomials agree on `specSub S`;
* `posPart V`, `negPart V` are the Fourier parts `V⁺` (frequencies `> 0`) and `V⁻`
  (frequencies `≤ 0`) of Section 6.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate
open scoped InnerProductSpace

namespace StrongCarleson

/-! ### Uniqueness -/

/-- The coordinate function `x ↦ (h x) l` as an element of `L²(𝕋)`. -/
def coordFn (l : ℕ) (h : H0) : Lp ℂ 2 mT := (coordL l).compLp h

theorem coordFn_ae (l : ℕ) (h : H0) : coordFn l h =ᵐ[mT] fun x => (h x) l := by
  filter_upwards [(coordL l).coeFn_compLp h] with x hx
  rw [coordFn, hx, coordL_apply]

/-- The scalar Fourier coefficients of a coordinate function are the coordinates of the vector
Fourier coefficients. -/
theorem fourierCoeff_coordFn (l : ℕ) (h : H0) (n : ℤ) :
    fourierCoeff (coordFn l h) n = (vecCoeff n h) l := by
  rw [vecCoeff_coord, fourierCoeff]
  refine integral_congr_ae ?_
  filter_upwards [coordFn_ae l h] with x hx
  rw [hx, smul_eq_mul, circ_zpow_eq_fourier]

/-- Uniqueness: a function of class `L²(𝕋; ℓ²)` with vanishing Fourier coefficients is zero. -/
theorem eq_zero_of_vecCoeff_eq_zero {h : H0} (hh : ∀ n, vecCoeff n h = 0) : h = 0 := by
  have h1 : ∀ l, coordFn l h = 0 := fun l => by
    apply fourierBasis.repr.injective
    rw [map_zero]
    refine lp.ext (funext fun n => ?_)
    rw [fourierBasis_repr, fourierCoeff_coordFn, hh]
    rfl
  have h2 : ∀ᵐ x ∂mT, ∀ l, (h x) l = 0 := by
    rw [ae_all_iff]
    intro l
    have h3 := coordFn_ae l h
    rw [h1 l] at h3
    filter_upwards [h3, Lp.coeFn_zero ℂ 2 mT] with x hx h0
    rw [← hx, h0]
    rfl
  apply Lp.ext
  filter_upwards [h2, Lp.coeFn_zero L2 2 mT] with x hx h0
  rw [h0]
  ext l
  simpa using hx l

/-- Two functions with the same Fourier coefficients coincide. -/
theorem eq_of_vecCoeff_eq {h k : H0} (hh : ∀ n, vecCoeff n h = vecCoeff n k) : h = k :=
  sub_eq_zero.1 (eq_zero_of_vecCoeff_eq_zero fun n => by rw [map_sub, hh n, sub_self])

/-! ### Density of monomials -/

/-- The monomials `ζ^n c` with `n ∈ S`. -/
def monoSet (S : Set ℤ) : Set H0 := {f | ∃ n ∈ S, ∃ c : L2, f = monoVec n c}

theorem monoVec_mem_monoSet {S : Set ℤ} {n : ℤ} (hn : n ∈ S) (c : L2) : monoVec n c ∈ monoSet S :=
  ⟨n, hn, c, rfl⟩

theorem span_monoSet_le (S : Set ℤ) : Submodule.span ℂ (monoSet S) ≤ specSub S := by
  refine Submodule.span_le.2 ?_
  rintro f ⟨n, hn, c, rfl⟩
  exact monoVec_mem_specSub hn c

/-- Density of monomials: the closed linear span of `{ζ^n c : n ∈ S, c ∈ ℓ²}` is the subspace
of functions with spectrum in `S`. -/
theorem span_monoVec_closure (S : Set ℤ) :
    (Submodule.span ℂ (monoSet S)).topologicalClosure = specSub S := by
  set K := (Submodule.span ℂ (monoSet S)).topologicalClosure with hK
  have hle : K ≤ specSub S :=
    Submodule.topologicalClosure_minimal _ (span_monoSet_le S) (isClosed_specSub S)
  refine le_antisymm hle fun h hh => ?_
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hp : K.starProjection h ∈ K := Submodule.starProjection_apply_mem K h
  have ho : h - K.starProjection h ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal h
  have hs : h - K.starProjection h ∈ specSub S := sub_mem hh (hle hp)
  have h0 : h - K.starProjection h = 0 := by
    refine eq_zero_of_vecCoeff_eq_zero fun n => ?_
    by_cases hn : n ∈ S
    · refine ext_inner_left ℂ fun c => ?_
      rw [← inner_monoVec_left, inner_zero_right]
      refine Submodule.inner_right_of_mem_orthogonal ?_ ho
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (monoVec_mem_monoSet hn c))
    · exact hs n hn
  rw [sub_eq_zero.1 h0]
  exact hp

/-- A vector whose Fourier coefficients vanish on `S` is orthogonal to `specSub S`. -/
theorem inner_eq_zero_of_mem_specSub {S : Set ℤ} {h k : H0} (hh : h ∈ specSub S)
    (hk : ∀ n ∈ S, vecCoeff n k = 0) : ⟪k, h⟫_ℂ = 0 := by
  have h1 : specSub S ≤ (ℂ ∙ k)ᗮ := by
    rw [← span_monoVec_closure]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (Submodule.isClosed_orthogonal _)
    rintro f ⟨n, hn, c, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_monoVec_left,
      hk n hn, inner_zero_right]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h1 hh)

/-- The orthogonal complement of a spectral subspace is the complementary spectral subspace. -/
theorem specSub_orthogonal (S : Set ℤ) : (specSub S)ᗮ = specSub Sᶜ := by
  ext k
  rw [mem_specSub]
  constructor
  · intro hk n hn
    have hn' : n ∈ S := Set.notMem_compl_iff.1 hn
    refine ext_inner_left ℂ fun c => ?_
    rw [← inner_monoVec_left, inner_zero_right]
    exact Submodule.inner_right_of_mem_orthogonal (monoVec_mem_specSub hn' c) hk
  · intro hk
    rw [Submodule.mem_orthogonal']
    intro h hh
    exact inner_eq_zero_of_mem_specSub hh fun n hn => hk n (Set.notMem_compl_iff.2 hn)

theorem Aplus_orthogonal : Aplusᗮ = Bsub := by
  rw [specSub_orthogonal, Set.compl_Ioi]

theorem Bsub_orthogonal : Bsubᗮ = Aplus := by
  rw [specSub_orthogonal, Set.compl_Iic]

/-- Functions with disjoint spectra are orthogonal. -/
theorem inner_eq_zero_of_specSub_disjoint {S S' : Set ℤ} (hS : Disjoint S S') {h k : H0}
    (hh : h ∈ specSub S) (hk : k ∈ specSub S') : ⟪k, h⟫_ℂ = 0 :=
  inner_eq_zero_of_mem_specSub hh fun n hn => hk n (Set.disjoint_left.1 hS hn)

/-- Continuous linear maps which agree on the monomials `ζ^n c`, `n ∈ S`, agree on
`specSub S`. -/
theorem clm_eq_of_mem_specSub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {S : Set ℤ}
    {F G : H0 →L[ℂ] X} (hFG : ∀ n ∈ S, ∀ c, F (monoVec n c) = G (monoVec n c)) {h : H0}
    (hh : h ∈ specSub S) : F h = G h := by
  have h1 : specSub S ≤ LinearMap.eqLocus F.toLinearMap G.toLinearMap := by
    rw [← span_monoVec_closure]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (isClosed_eq F.continuous G.continuous)
    rintro f ⟨n, hn, c, rfl⟩
    exact hFG n hn c
  exact h1 hh

/-! ### Fourier parts -/

/-- `V⁺`: the sum of the modes of strictly positive frequency (Section 6.1). -/
def posPart (V : H0) : H0 := Aplus.starProjection V

/-- `V⁻`: the sum of the modes of nonpositive frequency (Section 6.1). -/
def negPart (V : H0) : H0 := V - posPart V

theorem posPart_mem (V : H0) : posPart V ∈ Aplus := Submodule.starProjection_apply_mem Aplus V

theorem negPart_mem (V : H0) : negPart V ∈ Bsub := by
  rw [← Aplus_orthogonal]
  exact Submodule.sub_starProjection_mem_orthogonal V

theorem posPart_add_negPart (V : H0) : posPart V + negPart V = V := by
  rw [negPart, add_sub_cancel]

/-- `⟪V⁺, V⁻⟫ = 0`. -/
theorem inner_posPart_negPart (V : H0) : ⟪posPart V, negPart V⟫_ℂ = 0 := by
  have h := negPart_mem V
  rw [← Aplus_orthogonal] at h
  exact Submodule.inner_right_of_mem_orthogonal (posPart_mem V) h

/-- Parseval for the two Fourier parts: `‖V‖² = ‖V⁺‖² + ‖V⁻‖²`. -/
theorem norm_sq_eq_posPart_add_negPart (V : H0) :
    ‖V‖ ^ 2 = ‖posPart V‖ ^ 2 + ‖negPart V‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (inner_posPart_negPart V)
  rw [posPart_add_negPart] at h
  rw [sq, sq, sq, h]

/-- The decomposition into the two Fourier parts is unique. -/
theorem posPart_eq_of_add {V p q : H0} (hp : p ∈ Aplus) (hq : q ∈ Bsub) (hV : V = p + q) :
    posPart V = p := by
  rw [← Aplus_orthogonal] at hq
  exact Submodule.eq_starProjection_of_mem_orthogonal' hp hq hV

theorem negPart_eq_of_add {V p q : H0} (hp : p ∈ Aplus) (hq : q ∈ Bsub) (hV : V = p + q) :
    negPart V = q := by
  rw [negPart, posPart_eq_of_add hp hq hV, hV, add_sub_cancel_left]

theorem posPart_of_mem {V : H0} (hV : V ∈ Aplus) : posPart V = V :=
  posPart_eq_of_add hV (zero_mem _) (add_zero V).symm

theorem posPart_of_mem_Bsub {V : H0} (hV : V ∈ Bsub) : posPart V = 0 :=
  posPart_eq_of_add (zero_mem _) hV (zero_add V).symm

theorem negPart_of_mem_Bsub {V : H0} (hV : V ∈ Bsub) : negPart V = V :=
  negPart_eq_of_add (zero_mem _) hV (zero_add V).symm

theorem negPart_of_mem {V : H0} (hV : V ∈ Aplus) : negPart V = 0 :=
  negPart_eq_of_add hV (zero_mem _) (add_zero V).symm

theorem posPart_add (V W : H0) : posPart (V + W) = posPart V + posPart W :=
  map_add Aplus.starProjection V W

theorem posPart_smul (t : ℂ) (V : H0) : posPart (t • V) = t • posPart V :=
  map_smul Aplus.starProjection t V

theorem negPart_add (V W : H0) : negPart (V + W) = negPart V + negPart W := by
  rw [negPart, negPart, negPart, posPart_add]
  abel

theorem negPart_smul (t : ℂ) (V : H0) : negPart (t • V) = t • negPart V := by
  rw [negPart, negPart, posPart_smul, smul_sub]

theorem continuous_posPart : Continuous posPart := Aplus.starProjection.continuous

theorem continuous_negPart : Continuous negPart := continuous_id.sub continuous_posPart

theorem norm_posPart_le (V : H0) : ‖posPart V‖ ≤ ‖V‖ :=
  le_of_sq_le_sq (by nlinarith [norm_sq_eq_posPart_add_negPart V, sq_nonneg ‖negPart V‖])
    (norm_nonneg V)

theorem norm_negPart_le (V : H0) : ‖negPart V‖ ≤ ‖V‖ :=
  le_of_sq_le_sq (by nlinarith [norm_sq_eq_posPart_add_negPart V, sq_nonneg ‖posPart V‖])
    (norm_nonneg V)

/-- Fourier coefficients of `V⁺`. -/
theorem vecCoeff_posPart (n : ℤ) (V : H0) :
    vecCoeff n (posPart V) = if 0 < n then vecCoeff n V else 0 := by
  split_ifs with hn
  · have h1 : vecCoeff n (negPart V) = 0 := negPart_mem V n (by simpa using hn)
    rw [negPart, map_sub, sub_eq_zero] at h1
    exact h1.symm
  · exact posPart_mem V n (by simpa using hn)

/-- Fourier coefficients of `V⁻`. -/
theorem vecCoeff_negPart (n : ℤ) (V : H0) :
    vecCoeff n (negPart V) = if 0 < n then 0 else vecCoeff n V := by
  rw [negPart, map_sub, vecCoeff_posPart]
  split_ifs <;> simp

end StrongCarleson
