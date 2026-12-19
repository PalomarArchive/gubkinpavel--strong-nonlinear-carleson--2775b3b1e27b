module

public import StrongCarleson.PackingFamily
public import StrongCarleson.HilbertSplit

/-!
# Projections at a fixed point, monotonicity and decoupling

Lemma 6.2 of the manuscript, paragraphs "Projections at a fixed point", "Evolution between
cuts" and "Decoupling". The space `L²(ω_z; ℓ²)` is realised inside `L²(𝕋; ℓ²)` by the
multiplication `sqP z hz` by `√P_z`.

* `Az z hz = √P_z · 𝒜` and `A0z z hz = √P_z · {h ∈ 𝒜 | P[h](z) = 0}` are the subspaces `𝒜`
  and `𝒜₀` of `L²(ω_z; ℓ²)`;
* `starProjection_A0z_sqP`, `starProjection_Az_sqP`: the projections of `V` onto them are
  `V⁺ - P[V⁺](z)` and `V⁺ + P[V⁻](z)`;
* `fV_eq_norm_sq`, `tV_eq_norm_sq`, `gV_eq_norm_sq`: `𝖿_j = ‖Π_{𝒜₀} V_j‖²_z`,
  `𝗍_j = ‖Π_𝒜 V_j‖²_z`, `𝗀 = ‖V_j‖²_z`;
* `splitStep_evoStep`: a step of (6.1) satisfies the hypotheses of the abstract part
  (`SplitStep`) with `r = ‖z‖`;
* `fV_mono`, `tV_mono`: monotonicity in the cut, property (b);
* `tV_sub_fV_le_pow`, `tV_sub_fV_le_exp`: decoupling, property (c).
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate Metric
open scoped InnerProductSpace

namespace StrongCarleson

variable {z : ℂ}

/-! ### The subspaces `𝒜` and `𝒜₀` of `L²(ω_z; ℓ²)` -/

/-- The subspace `𝒜` of `L²(ω_z; ℓ²)`, realised as `√P_z · 𝒜` inside `L²(𝕋; ℓ²)`. -/
def Az (z : ℂ) (hz : ‖z‖ < 1) : Submodule ℂ H0 := Asub.comap (isqP z hz).toLinearMap

/-- The subspace `𝒜₀` of the members of `𝒜` with mean zero under `ω_z`, realised as
`√P_z · {h ∈ 𝒜 | P[h](z) = 0}` inside `L²(𝕋; ℓ²)`. -/
def A0z (z : ℂ) (hz : ‖z‖ < 1) : Submodule ℂ H0 :=
  (Asub ⊓ LinearMap.ker (poissonL z).toLinearMap).comap (isqP z hz).toLinearMap

theorem mem_Az (hz : ‖z‖ < 1) {u : H0} : u ∈ Az z hz ↔ isqP z hz u ∈ Asub := Iff.rfl

theorem mem_A0z (hz : ‖z‖ < 1) {u : H0} :
    u ∈ A0z z hz ↔ isqP z hz u ∈ Asub ∧ poissonL z (isqP z hz u) = 0 := Iff.rfl

theorem sqP_mem_Az (hz : ‖z‖ < 1) {h : H0} : sqP z hz h ∈ Az z hz ↔ h ∈ Asub := by
  rw [mem_Az, isqP_sqP]

theorem sqP_mem_A0z (hz : ‖z‖ < 1) {h : H0} :
    sqP z hz h ∈ A0z z hz ↔ h ∈ Asub ∧ poissonL z h = 0 := by
  rw [mem_A0z, isqP_sqP]

theorem A0z_le_Az (hz : ‖z‖ < 1) : A0z z hz ≤ Az z hz := fun _ hu => ((mem_A0z hz).1 hu).1

theorem isClosed_Az (hz : ‖z‖ < 1) : IsClosed (Az z hz : Set H0) :=
  (isClosed_specSub _).preimage (isqP z hz).continuous

theorem isClosed_A0z (hz : ‖z‖ < 1) : IsClosed (A0z z hz : Set H0) := by
  have h : (A0z z hz : Set H0) =
      (isqP z hz) ⁻¹' (Asub : Set H0) ∩ {u | poissonL z (isqP z hz u) = 0} := by
    ext u
    exact mem_A0z hz
  rw [h]
  exact ((isClosed_specSub _).preimage (isqP z hz).continuous).inter
    (isClosed_eq ((poissonL z).continuous.comp (isqP z hz).continuous) continuous_const)

instance instCompleteSpaceAz (z : ℂ) (hz : ‖z‖ < 1) : CompleteSpace (Az z hz) :=
  (isClosed_Az hz).completeSpace_coe

instance instCompleteSpaceA0z (z : ℂ) (hz : ‖z‖ < 1) : CompleteSpace (A0z z hz) :=
  (isClosed_A0z hz).completeSpace_coe

/-! ### The projections -/

theorem monoVec_zero_mem_Asub (c : L2) : monoVec 0 c ∈ Asub :=
  monoVec_mem_specSub (by simp) c

/-- The projection onto `𝒜₀` of an element of `𝒜` is its centring. -/
theorem starProjection_A0z_sqP_of_mem (hz : ‖z‖ < 1) {k : H0} (hk : k ∈ Asub) :
    (A0z z hz).starProjection (sqP z hz k) = sqP z hz (k - monoVec 0 (poissonL z k)) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · rw [sqP_mem_A0z]
    exact ⟨Asub.sub_mem hk (monoVec_zero_mem_Asub _),
      by rw [map_sub, poissonL_const hz, sub_self]⟩
  · obtain ⟨-, hw2⟩ := (mem_A0z hz).1 hw
    rw [← map_sub, sub_sub_cancel, ← sqP_isqP hz w, inner_sqP_const, hw2, inner_zero_right]

/-- `Π_{𝒜₀} V = V⁺ - P[V⁺](z)` in `L²(ω_z; ℓ²)`. -/
theorem starProjection_A0z_sqP (hz : ‖z‖ < 1) (V : H0) :
    (A0z z hz).starProjection (sqP z hz V) =
      sqP z hz (posPart V - monoVec 0 (poissonL z (posPart V))) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · rw [sqP_mem_A0z]
    exact ⟨Asub.sub_mem (Aplus_le_Asub (posPart_mem V)) (monoVec_zero_mem_Asub _),
      by rw [map_sub, poissonL_const hz, sub_self]⟩
  · obtain ⟨hw1, hw2⟩ := (mem_A0z hz).1 hw
    have h1 : V - (posPart V - monoVec 0 (poissonL z (posPart V))) =
        negPart V + monoVec 0 (poissonL z (posPart V)) := by
      rw [negPart]
      abel
    rw [← map_sub, h1, map_add, inner_add_left, ← sqP_isqP hz w, inner_sqP_const,
      inner_sqP_of_mem hz (negPart_mem V) hw1, hw2, inner_zero_right, inner_zero_right,
      add_zero]

/-- `Π_𝒜 V = V⁺ + P[V⁻](z)` in `L²(ω_z; ℓ²)`. -/
theorem starProjection_Az_sqP (hz : ‖z‖ < 1) (V : H0) :
    (Az z hz).starProjection (sqP z hz V) =
      sqP z hz (posPart V + monoVec 0 (poissonL z (negPart V))) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · rw [sqP_mem_Az]
    exact Asub.add_mem (Aplus_le_Asub (posPart_mem V)) (monoVec_zero_mem_Asub _)
  · have hw1 := (mem_Az hz).1 hw
    have h1 : V - (posPart V + monoVec 0 (poissonL z (negPart V))) =
        negPart V - monoVec 0 (poissonL z (negPart V)) := by
      rw [negPart]
      abel
    rw [← map_sub, h1, map_sub, inner_sub_left, ← sqP_isqP hz w, inner_sqP_const,
      inner_sqP_of_mem hz (negPart_mem V) hw1, sub_self]

/-- `‖Π_{𝒜₀} V‖²_z = Var_z(V⁺)`. -/
theorem norm_starProjection_A0z_sq (hz : ‖z‖ < 1) (V : H0) :
    ‖(A0z z hz).starProjection (sqP z hz V)‖ ^ 2 = varP z (posPart V) := by
  rw [starProjection_A0z_sqP, norm_sqP_sub_const_sq]

/-- `‖Π_𝒜 V‖²_z = P[‖V‖²](z) - Var_z(V⁻)`. -/
theorem norm_starProjection_Az_sq (hz : ‖z‖ < 1) (V : H0) :
    ‖(Az z hz).starProjection (sqP z hz V)‖ ^ 2 =
      poissonInt (fun x => ‖V x‖ ^ 2) z - varP z (negPart V) := by
  have h := norm_sub_starProjection_sq (Az z hz) (sqP z hz V)
  have h1 : sqP z hz V - (Az z hz).starProjection (sqP z hz V) =
      sqP z hz (negPart V - monoVec 0 (poissonL z (negPart V))) := by
    rw [starProjection_Az_sqP, ← map_sub]
    congr 1
    rw [negPart]
    abel
  rw [h1, norm_sqP_sub_const_sq, norm_sqP_sq] at h
  linarith

/-! ### The evolution step -/

/-- A step of (6.1) satisfies the hypotheses of the abstract part of Lemma 6.2 in
`L²(ω_z; ℓ²)` with `r = ‖z‖`: it preserves `𝒜` and `𝒜₀`, and on `𝒜` it contracts the
component orthogonal to `𝒜₀` (the value at `z`) by the factor `‖z‖`. -/
theorem splitStep_evoStep (hz : ‖z‖ < 1) (a : ℂ) :
    SplitStep (A0z z hz) (Az z hz) (evoStep a) ‖z‖ where
  nonneg := norm_nonneg z
  map_mem h hh := by
    rw [mem_Az] at hh ⊢
    rw [← evoStep_isqP]
    exact evoStep_mem_Asub a hh
  map_mem₀ h hh := by
    rw [mem_A0z] at hh ⊢
    rw [← evoStep_isqP]
    exact ⟨evoStep_mem_Asub a hh.1, by rw [poissonL_evoStep hz a hh.1, hh.2, map_zero, map_zero]⟩
  contract h hh := by
    obtain ⟨k, rfl⟩ : ∃ k, h = sqP z hz k := ⟨_, (sqP_isqP hz h).symm⟩
    rw [sqP_mem_Az] at hh
    rw [evoStep_sqP, starProjection_A0z_sqP_of_mem hz (evoStep_mem_Asub a hh),
      starProjection_A0z_sqP_of_mem hz hh, ← map_sub, ← map_sub, sub_sub_cancel, sub_sub_cancel,
      norm_sqP_const, norm_sqP_const]
    exact norm_poissonL_evoStep_le hz a hh

theorem sqP_famV_succ (hz : ‖z‖ < 1) (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) :
    sqP z hz (famV α V₀ (j + 1)) = evoStep (conj (α j)) (sqP z hz (famV α V₀ j)) := by
  rw [famV_succ, evoStep_sqP]

/-! ### The three functions as squared norms of projections -/

/-- `𝖿_j = ‖Π_{𝒜₀} V_j‖²_z`. -/
theorem fV_eq_norm_sq (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hz : ‖z‖ < 1) :
    fV α V₀ j z = ‖(A0z z hz).starProjection (sqP z hz (famV α V₀ j))‖ ^ 2 :=
  (norm_starProjection_A0z_sq hz _).symm

/-- `𝗍_j = ‖Π_𝒜 V_j‖²_z`. -/
theorem tV_eq_norm_sq (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hz : ‖z‖ < 1) :
    tV α V₀ j z = ‖(Az z hz).starProjection (sqP z hz (famV α V₀ j))‖ ^ 2 := by
  rw [norm_starProjection_Az_sq, poissonInt_norm_sq_famV, tV]

/-- `𝗀 = ‖V_j‖²_z`. -/
theorem gV_eq_norm_sq (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hz : ‖z‖ < 1) :
    gV V₀ z = ‖sqP z hz (famV α V₀ j)‖ ^ 2 := by
  rw [norm_sqP_sq, poissonInt_norm_sq_famV]

/-! ### Monotonicity and decoupling -/

/-- Lemma 6.2 (b): `𝖿_j` is nondecreasing in the cut. -/
theorem fV_mono (α : ℕ → ℂ) (V₀ : H0) {i j : ℕ} (h : i ≤ j) (hz : ‖z‖ < 1) :
    fV α V₀ i z ≤ fV α V₀ j z := by
  rw [fV_eq_norm_sq α V₀ i hz, fV_eq_norm_sq α V₀ j hz]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (SplitStep.seq_norm_starProjection₀_le (A := Az z hz)
      (Mfam := fun j => evoStep (conj (α j))) (r := ‖z‖)
      (V := fun j => sqP z hz (famV α V₀ j)) h (fun _ _ _ => splitStep_evoStep hz _)
      fun j _ _ => sqP_famV_succ hz α V₀ j) 2

/-- Lemma 6.2 (b): `𝗍_j` is nondecreasing in the cut. -/
theorem tV_mono (α : ℕ → ℂ) (V₀ : H0) {i j : ℕ} (h : i ≤ j) (hz : ‖z‖ < 1) :
    tV α V₀ i z ≤ tV α V₀ j z := by
  rw [tV_eq_norm_sq α V₀ i hz, tV_eq_norm_sq α V₀ j hz]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (SplitStep.seq_norm_starProjection_le (A₀ := A0z z hz)
      (Mfam := fun j => evoStep (conj (α j))) (r := ‖z‖)
      (V := fun j => sqP z hz (famV α V₀ j)) h (fun _ _ _ => splitStep_evoStep hz _)
      fun j _ _ => sqP_famV_succ hz α V₀ j) 2

/-- Lemma 6.2 (c) with the factor `‖z‖ ^ (b - a)`: `𝗍_a - 𝖿_b ≤ |z|^{b-a} 𝗀`. -/
theorem tV_sub_fV_le_pow (α : ℕ → ℂ) (V₀ : H0) {a b : ℕ} (h : a ≤ b) (hz : ‖z‖ < 1) :
    tV α V₀ a z - fV α V₀ b z ≤ ‖z‖ ^ (b - a) * gV V₀ z := by
  rw [tV_eq_norm_sq α V₀ a hz, fV_eq_norm_sq α V₀ b hz, gV_eq_norm_sq α V₀ a hz]
  exact SplitStep.seq_decouple (Mfam := fun j => evoStep (conj (α j)))
    (V := fun j => sqP z hz (famV α V₀ j)) h (fun _ _ _ => splitStep_evoStep hz _)
    fun j _ _ => sqP_famV_succ hz α V₀ j

/-- `|z|^n ≤ e^{-n(1-|z|)}`. -/
theorem norm_pow_le_exp (z : ℂ) (n : ℕ) : ‖z‖ ^ n ≤ Real.exp (-(n : ℝ) * (1 - ‖z‖)) := by
  have h1 : ‖z‖ ≤ Real.exp (‖z‖ - 1) := by linarith [Real.add_one_le_exp (‖z‖ - 1)]
  have h2 : -(n : ℝ) * (1 - ‖z‖) = n * (‖z‖ - 1) := by ring
  rw [h2, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (norm_nonneg z) h1 n

/-- Lemma 6.2 (c): `𝗍_a - 𝖿_b ≤ e^{-(b-a)(1-|z|)} 𝗀`. -/
theorem tV_sub_fV_le_exp (α : ℕ → ℂ) (V₀ : H0) {a b : ℕ} (h : a ≤ b) (hz : ‖z‖ < 1) :
    tV α V₀ a z - fV α V₀ b z ≤ Real.exp (-((b - a : ℕ) : ℝ) * (1 - ‖z‖)) * gV V₀ z :=
  (tV_sub_fV_le_pow α V₀ h hz).trans
    (mul_le_mul_of_nonneg_right (norm_pow_le_exp z (b - a)) (gV_nonneg hz V₀))

end StrongCarleson
