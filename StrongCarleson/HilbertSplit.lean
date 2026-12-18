module

public import Mathlib

/-!
# Abstract Hilbert space part of Lemma 6.2

This file contains the Hilbert space argument in the proof of Lemma 6.2 of the manuscript
(paragraphs "Evolution between cuts" and "Decoupling"), with no reference to the objects of
the project.

`A₀` and `A` are subspaces of a complex inner product space `H` which have orthogonal
projections (for instance closed subspaces of a Hilbert space), and `M` is a linear isometry
of `H`. The hypotheses on `M` are collected in the structure `SplitStep A₀ A M r`:
`M` maps `A` into `A` and `A₀` into `A₀`, and
`‖(1 - Π_{A₀}) (M h)‖ ≤ r * ‖(1 - Π_{A₀}) h‖` for `h ∈ A`.

Main results:

* `norm_starProjection_le_of_le`, `Submodule.norm_starProjection_apply_le` (Mathlib):
  `‖Π_{A₀} x‖ ≤ ‖Π_A x‖ ≤ ‖x‖` when `A₀ ≤ A`;
* `SplitStep.norm_starProjection₀_le`, `SplitStep.norm_starProjection_le`: monotonicity
  `‖Π_{A₀} x‖ ≤ ‖Π_{A₀} (M x)‖`, `‖Π_A x‖ ≤ ‖Π_A (M x)‖`;
* `SplitStep.decouple`: `‖Π_A x‖ ^ 2 - ‖Π_{A₀} (M x)‖ ^ 2 ≤ r * ‖x‖ ^ 2`;
* `SplitStep.comp`, `SplitStep.id`, `SplitStep.compFam`: stability under composition.

* `norm_seq_eq`, `SplitStep.seq_norm_starProjection₀_le`, `SplitStep.seq_norm_starProjection_le`,
  `SplitStep.seq_decouple`: the same statements for a sequence `V (j + 1) = Mfam j (V j)`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace StrongCarleson

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Preliminaries on orthogonal projections -/

/-- For `u ∈ L`, the inner product with `Π_L y` equals the inner product with `y`. -/
theorem inner_starProjection_of_mem_left (L : Submodule ℂ H) [L.HasOrthogonalProjection]
    {u : H} (hu : u ∈ L) (y : H) : ⟪u, L.starProjection y⟫_ℂ = ⟪u, y⟫_ℂ := by
  rw [← L.inner_starProjection_left_eq_right, L.starProjection_eq_self_iff.mpr hu]

/-- `re ⟪Π_L x, x⟫ = ‖Π_L x‖ ^ 2`. -/
theorem re_inner_starProjection_self (L : Submodule ℂ H) [L.HasOrthogonalProjection] (x : H) :
    RCLike.re ⟪L.starProjection x, x⟫_ℂ = ‖L.starProjection x‖ ^ 2 := by
  rw [← inner_starProjection_of_mem_left L (L.starProjection_apply_mem x) x,
    inner_self_eq_norm_sq]

/-- `‖x - Π_L x‖ ≤ ‖x‖`. -/
theorem norm_sub_starProjection_le (L : Submodule ℂ H) [L.HasOrthogonalProjection] (x : H) :
    ‖x - L.starProjection x‖ ≤ ‖x‖ := by
  rw [← L.starProjection_orthogonal_val]
  exact Lᗮ.norm_starProjection_apply_le x

/-- Pythagoras: `‖x - Π_L x‖ ^ 2 = ‖x‖ ^ 2 - ‖Π_L x‖ ^ 2`. -/
theorem norm_sub_starProjection_sq (L : Submodule ℂ H) [L.HasOrthogonalProjection] (x : H) :
    ‖x - L.starProjection x‖ ^ 2 = ‖x‖ ^ 2 - ‖L.starProjection x‖ ^ 2 := by
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection x L
  rw [L.starProjection_orthogonal_val] at h
  linarith

/-- Projecting onto a smaller subspace decreases the norm: `‖Π_{A₀} x‖ ≤ ‖Π_A x‖` when
`A₀ ≤ A`. Together with `Submodule.norm_starProjection_apply_le` this gives
`‖Π_{A₀} x‖ ≤ ‖Π_A x‖ ≤ ‖x‖` (the pointwise bounds `𝖿 ≤ 𝗍 ≤ 𝗀` in Lemma 6.2 (b)). -/
theorem norm_starProjection_le_of_le {A₀ A : Submodule ℂ H} [A₀.HasOrthogonalProjection]
    [A.HasOrthogonalProjection] (h : A₀ ≤ A) (x : H) :
    ‖A₀.starProjection x‖ ≤ ‖A.starProjection x‖ := by
  have h1 : A₀.starProjection (A.starProjection x) = A₀.starProjection x :=
    congrArg (fun T : H →L[ℂ] H => T x) (Submodule.starProjection_comp_starProjection_of_le h)
  rw [← h1]
  exact A₀.norm_starProjection_apply_le _

/-- If a linear isometry `M` maps `L` into itself, then `‖Π_L x‖ ≤ ‖Π_L (M x)‖`.
(Manuscript, proof of Lemma 6.2: `‖Π_L V_a‖ = ‖Π_{M L} V_b‖` and `M L ⊆ L`.) -/
theorem norm_starProjection_le_map (L : Submodule ℂ H) [L.HasOrthogonalProjection]
    (M : H →ₗᵢ[ℂ] H) (hM : ∀ h ∈ L, M h ∈ L) (x : H) :
    ‖L.starProjection x‖ ≤ ‖L.starProjection (M x)‖ := by
  set p := L.starProjection x with hp
  have hpL : p ∈ L := L.starProjection_apply_mem x
  have h1 : ‖p‖ ^ 2 = RCLike.re ⟪M p, L.starProjection (M x)⟫_ℂ := by
    rw [inner_starProjection_of_mem_left L (hM p hpL), M.inner_map_map,
      re_inner_starProjection_self]
  have h2 : ‖p‖ ^ 2 ≤ ‖p‖ * ‖L.starProjection (M x)‖ := by
    rw [h1]
    exact (re_inner_le_norm _ _).trans_eq (by rw [M.norm_map])
  rcases (norm_nonneg p).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by simpa [sq] using h2) h0

/-! ### The structure `SplitStep` -/

/-- Hypotheses of the abstract part of Lemma 6.2 on a linear isometry `M`: it preserves `A`
and `A₀`, and contracts the component orthogonal to `A₀` of vectors of `A` by the factor `r`.
In the manuscript `r = |z|` for one step of (6.1), and `(1 - Π_{A₀}) h` is the constant
`P[h](z)` for `h ∈ 𝒜`. -/
structure SplitStep (A₀ A : Submodule ℂ H) [A₀.HasOrthogonalProjection]
    (M : H →ₗᵢ[ℂ] H) (r : ℝ) : Prop where
  /-- The factor is nonnegative. -/
  nonneg : 0 ≤ r
  /-- `M A ⊆ A`. -/
  map_mem : ∀ h ∈ A, M h ∈ A
  /-- `M A₀ ⊆ A₀`. -/
  map_mem₀ : ∀ h ∈ A₀, M h ∈ A₀
  /-- `‖(1 - Π_{A₀}) (M h)‖ ≤ r ‖(1 - Π_{A₀}) h‖` for `h ∈ A`. -/
  contract : ∀ h ∈ A, ‖M h - A₀.starProjection (M h)‖ ≤ r * ‖h - A₀.starProjection h‖

namespace SplitStep

variable {A₀ A : Submodule ℂ H} [A₀.HasOrthogonalProjection] {M M' : H →ₗᵢ[ℂ] H} {r r' : ℝ}

/-- Monotonicity of `‖Π_{A₀} ·‖` along `M` (Lemma 6.2 (b), `𝖿_a ≤ 𝖿_b`). -/
theorem norm_starProjection₀_le (hs : SplitStep A₀ A M r) (x : H) :
    ‖A₀.starProjection x‖ ≤ ‖A₀.starProjection (M x)‖ :=
  norm_starProjection_le_map A₀ M hs.map_mem₀ x

/-- Monotonicity of `‖Π_A ·‖` along `M` (Lemma 6.2 (b), `𝗍_a ≤ 𝗍_b`). -/
theorem norm_starProjection_le [A.HasOrthogonalProjection] (hs : SplitStep A₀ A M r) (x : H) :
    ‖A.starProjection x‖ ≤ ‖A.starProjection (M x)‖ :=
  norm_starProjection_le_map A M hs.map_mem x

/-- The identity is a step with factor `1`. -/
protected theorem id : SplitStep A₀ A LinearIsometry.id 1 where
  nonneg := zero_le_one
  map_mem := fun _ h => h
  map_mem₀ := fun _ h => h
  contract := fun h _ => by simp

/-- Composition of steps: the factors multiply. -/
theorem comp (hs : SplitStep A₀ A M r) (hs' : SplitStep A₀ A M' r') :
    SplitStep A₀ A (M'.comp M) (r' * r) where
  nonneg := mul_nonneg hs'.nonneg hs.nonneg
  map_mem := fun h hh => hs'.map_mem _ (hs.map_mem h hh)
  map_mem₀ := fun h hh => hs'.map_mem₀ _ (hs.map_mem₀ h hh)
  contract := fun h hh => by
    rw [LinearIsometry.coe_comp, Function.comp_apply, mul_assoc]
    exact (hs'.contract _ (hs.map_mem h hh)).trans
      (mul_le_mul_of_nonneg_left (hs.contract h hh) hs'.nonneg)

end SplitStep

/-! ### Decoupling -/

/-- The real-variable step of the decoupling argument: if `S = a² + b² ≤ t n`,
`t² = a² + 2c + b²` and `c ≤ r a b`, then `S ≤ (1 + r) n²`. -/
theorem decouple_real_aux {a b c t n r : ℝ} (ht : 0 ≤ t)
    (hn : 0 ≤ n) (hr : 0 ≤ r) (hc : c ≤ r * a * b) (ht2 : t ^ 2 = a ^ 2 + 2 * c + b ^ 2)
    (hS : a ^ 2 + b ^ 2 ≤ t * n) : a ^ 2 + b ^ 2 ≤ (1 + r) * n ^ 2 := by
  set S := a ^ 2 + b ^ 2 with hSdef
  have hS0 : 0 ≤ S := by positivity
  have hab : 2 * (a * b) ≤ S := by nlinarith [sq_nonneg (a - b)]
  have h1 : t ^ 2 ≤ (1 + r) * S := by nlinarith [mul_le_mul_of_nonneg_left hab hr]
  have h2 : S ^ 2 ≤ t ^ 2 * n ^ 2 := by
    have := mul_le_mul hS hS hS0 (mul_nonneg ht hn)
    nlinarith
  have h3 : S ^ 2 ≤ (1 + r) * n ^ 2 * S := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg n)]
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right (by simpa [sq] using h3) h0

/-- **Decoupling** (abstract form of Lemma 6.2 (c)): for a step `M` with factor `r`,
`‖Π_A x‖ ^ 2 - ‖Π_{A₀} (M x)‖ ^ 2 ≤ r * ‖x‖ ^ 2`. In the manuscript `x = V_a`, `M x = V_b`,
the left side is `𝗍_a - 𝖿_b` and `‖x‖ ^ 2 = 𝗀`. The proof follows the paragraph "Decoupling":
with `u = M (Π_A x) = P₁ (M x)` and `w = (1 - Π_{A₀}) (M x) = P₂ (M x)` one has
`S = ‖u‖² + ‖w‖² = re ⟪u + w, M x⟫` and `‖u + w‖² ≤ (1 + r) S`. -/
theorem SplitStep.decouple {A₀ A : Submodule ℂ H} [A₀.HasOrthogonalProjection]
    [A.HasOrthogonalProjection] {M : H →ₗᵢ[ℂ] H} {r : ℝ} (hs : SplitStep A₀ A M r) (x : H) :
    ‖A.starProjection x‖ ^ 2 - ‖A₀.starProjection (M x)‖ ^ 2 ≤ r * ‖x‖ ^ 2 := by
  set h := A.starProjection x with hh
  set y := M x with hy
  set w := y - A₀.starProjection y with hw
  have hhA : h ∈ A := A.starProjection_apply_mem x
  -- `re ⟪M h, y⟫ = ‖h‖²`
  have h1 : RCLike.re ⟪M h, y⟫_ℂ = ‖h‖ ^ 2 := by
    rw [hy, M.inner_map_map, re_inner_starProjection_self]
  -- `re ⟪w, y⟫ = ‖w‖²`
  have hwP : ∀ v : H, ⟪w, A₀.starProjection v⟫_ℂ = 0 := fun v =>
    A₀.starProjection_inner_eq_zero y _ (A₀.starProjection_apply_mem v)
  have h2 : RCLike.re ⟪w, y⟫_ℂ = ‖w‖ ^ 2 := by
    have : y = w + A₀.starProjection y := by rw [hw]; abel
    rw [this, inner_add_right, hwP, add_zero, inner_self_eq_norm_sq]
  -- `re ⟪M h, w⟫ ≤ r ‖h‖ ‖w‖`
  have h3 : RCLike.re ⟪M h, w⟫_ℂ ≤ r * ‖h‖ * ‖w‖ := by
    have e : ⟪M h, w⟫_ℂ = ⟪M h - A₀.starProjection (M h), w⟫_ℂ := by
      rw [inner_sub_left, inner_eq_zero_symm.mp (hwP (M h)), sub_zero]
    rw [e]
    refine (re_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
    exact (hs.contract h hhA).trans
      (mul_le_mul_of_nonneg_left (norm_sub_starProjection_le A₀ h) hs.nonneg)
  -- `S ≤ ‖u + w‖ ‖y‖`
  have h4 : ‖h‖ ^ 2 + ‖w‖ ^ 2 ≤ ‖M h + w‖ * ‖y‖ := by
    rw [← h1, ← h2, ← map_add, ← inner_add_left]
    exact re_inner_le_norm _ _
  have h5 : ‖M h + w‖ ^ 2 = ‖h‖ ^ 2 + 2 * RCLike.re ⟪M h, w⟫_ℂ + ‖w‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), M.norm_map]
  have h6 := decouple_real_aux (norm_nonneg _) (norm_nonneg y) hs.nonneg h3 h5 h4
  have h7 : ‖w‖ ^ 2 = ‖y‖ ^ 2 - ‖A₀.starProjection y‖ ^ 2 := norm_sub_starProjection_sq A₀ y
  have h8 : ‖y‖ = ‖x‖ := M.norm_map x
  rw [h8] at h6 h7
  linarith

/-! ### Finite compositions -/

/-- `compFam Mfam a n = Mfam (a + n - 1) ∘ ⋯ ∘ Mfam a` (the identity for `n = 0`): the ordered
composition of the multipliers in (6.1) between the cuts `a` and `a + n`. -/
def compFam (Mfam : ℕ → H →ₗᵢ[ℂ] H) (a : ℕ) : ℕ → H →ₗᵢ[ℂ] H
  | 0 => LinearIsometry.id
  | n + 1 => (Mfam (a + n)).comp (compFam Mfam a n)

@[simp]
theorem compFam_zero (Mfam : ℕ → H →ₗᵢ[ℂ] H) (a : ℕ) :
    compFam Mfam a 0 = LinearIsometry.id := rfl

theorem compFam_succ (Mfam : ℕ → H →ₗᵢ[ℂ] H) (a n : ℕ) :
    compFam Mfam a (n + 1) = (Mfam (a + n)).comp (compFam Mfam a n) := rfl

/-- If `V (j + 1) = Mfam j (V j)` for `a ≤ j < a + n`, then `V (a + n) = compFam Mfam a n (V a)`. -/
theorem compFam_apply_seq {Mfam : ℕ → H →ₗᵢ[ℂ] H} {V : ℕ → H} {a : ℕ} :
    ∀ n : ℕ, (∀ j, a ≤ j → j < a + n → V (j + 1) = Mfam j (V j)) →
      V (a + n) = compFam Mfam a n (V a)
  | 0, _ => by simp
  | n + 1, hV => by
    rw [compFam_succ, LinearIsometry.coe_comp, Function.comp_apply,
      ← compFam_apply_seq n (fun j h1 h2 => hV j h1 (by omega)), ← add_assoc]
    exact hV (a + n) (by omega) (by omega)

/-- A composition of `n` steps with the same factor `r` is a step with factor `r ^ n`. -/
theorem SplitStep.compFam {A₀ A : Submodule ℂ H} [A₀.HasOrthogonalProjection]
    {Mfam : ℕ → H →ₗᵢ[ℂ] H} {r : ℝ} {a : ℕ} :
    ∀ n : ℕ, (∀ j, a ≤ j → j < a + n → SplitStep A₀ A (Mfam j) r) →
      SplitStep A₀ A (StrongCarleson.compFam Mfam a n) (r ^ n)
  | 0, _ => by simpa using SplitStep.id
  | n + 1, hs => by
    rw [compFam_succ, pow_succ']
    exact (SplitStep.compFam n (fun j h1 h2 => hs j h1 (by omega))).comp
      (hs (a + n) (by omega) (by omega))

/-- For a sequence `V (j + 1) = Mfam j (V j)`, `a ≤ j < b`, whose steps all have factor `r`,
`V b` is the image of `V a` under a single step with factor `r ^ (b - a)`. -/
theorem SplitStep.exists_seq {A₀ A : Submodule ℂ H} [A₀.HasOrthogonalProjection]
    {Mfam : ℕ → H →ₗᵢ[ℂ] H} {r : ℝ} {V : ℕ → H} {a b : ℕ} (hab : a ≤ b)
    (hs : ∀ j, a ≤ j → j < b → SplitStep A₀ A (Mfam j) r)
    (hV : ∀ j, a ≤ j → j < b → V (j + 1) = Mfam j (V j)) :
    ∃ M : H →ₗᵢ[ℂ] H, SplitStep A₀ A M (r ^ (b - a)) ∧ V b = M (V a) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  exact ⟨StrongCarleson.compFam Mfam a n, SplitStep.compFam n hs, compFam_apply_seq n hV⟩

section Seq

variable {A₀ A : Submodule ℂ H} [A₀.HasOrthogonalProjection]
  {Mfam : ℕ → H →ₗᵢ[ℂ] H} {r : ℝ} {V : ℕ → H} {a b : ℕ}

/-- Along the evolution (6.1) the norm is constant: `‖V b‖ = ‖V a‖` (`𝗀` does not depend on
the cut). Only the recursion is used. -/
theorem norm_seq_eq (hab : a ≤ b) (hV : ∀ j, a ≤ j → j < b → V (j + 1) = Mfam j (V j)) :
    ‖V b‖ = ‖V a‖ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [compFam_apply_seq n hV, LinearIsometry.norm_map]

/-- Lemma 6.2 (b), abstract form: `‖Π_{A₀} (V a)‖ ≤ ‖Π_{A₀} (V b)‖` for `a ≤ b`. -/
theorem SplitStep.seq_norm_starProjection₀_le (hab : a ≤ b)
    (hs : ∀ j, a ≤ j → j < b → SplitStep A₀ A (Mfam j) r)
    (hV : ∀ j, a ≤ j → j < b → V (j + 1) = Mfam j (V j)) :
    ‖A₀.starProjection (V a)‖ ≤ ‖A₀.starProjection (V b)‖ := by
  obtain ⟨M, hM, hb⟩ := SplitStep.exists_seq hab hs hV
  rw [hb]
  exact hM.norm_starProjection₀_le _

/-- Lemma 6.2 (b), abstract form: `‖Π_A (V a)‖ ≤ ‖Π_A (V b)‖` for `a ≤ b`. -/
theorem SplitStep.seq_norm_starProjection_le [A.HasOrthogonalProjection] (hab : a ≤ b)
    (hs : ∀ j, a ≤ j → j < b → SplitStep A₀ A (Mfam j) r)
    (hV : ∀ j, a ≤ j → j < b → V (j + 1) = Mfam j (V j)) :
    ‖A.starProjection (V a)‖ ≤ ‖A.starProjection (V b)‖ := by
  obtain ⟨M, hM, hb⟩ := SplitStep.exists_seq hab hs hV
  rw [hb]
  exact hM.norm_starProjection_le _

/-- Lemma 6.2 (c), abstract form: for `a ≤ b`,
`‖Π_A (V a)‖ ^ 2 - ‖Π_{A₀} (V b)‖ ^ 2 ≤ r ^ (b - a) * ‖V a‖ ^ 2`. -/
theorem SplitStep.seq_decouple [A.HasOrthogonalProjection] (hab : a ≤ b)
    (hs : ∀ j, a ≤ j → j < b → SplitStep A₀ A (Mfam j) r)
    (hV : ∀ j, a ≤ j → j < b → V (j + 1) = Mfam j (V j)) :
    ‖A.starProjection (V a)‖ ^ 2 - ‖A₀.starProjection (V b)‖ ^ 2 ≤ r ^ (b - a) * ‖V a‖ ^ 2 := by
  obtain ⟨M, hM, hb⟩ := SplitStep.exists_seq hab hs hV
  rw [hb]
  exact hM.decouple _

end Seq

end StrongCarleson
