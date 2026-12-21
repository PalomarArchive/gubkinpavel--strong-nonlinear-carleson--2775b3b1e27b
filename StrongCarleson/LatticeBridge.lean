module

public import StrongCarleson.MeshHeight

/-!
# The oscillating product (1.4) and the one-sided products of the proof

The proof of the estimate (11.11) for one-sided sequences is formalized for the one-sided products
`nlft` (`StrongCarleson.OneSidedDefs`). This file relates them to the oscillating products `oscProd`
of (1.4) on the circle.

* Shift (Section 3.1): conjugation by `diag(−ζ^s, 1)` turns the factor `A_i(ζ)` of the
  sequence `β_i = α_{s+i}` into the factor with index `s + i` of (1.4). Since the factors are
  Hermitian on the circle, `G_{[s,s+n)}(ζ) = D (nlft β n ζ)ᴴ D⁻¹` (`oscProd_eq_conj`), so
  `a_{[s,s+n)}(ζ)` is the conjugate of the upper left entry of `nlft β n ζ`.
* Reflection (Lemma 11.5): with `γ_l = α_{−1−l}`, conjugation by `E = diag(−ζ̄, 1)` turns
  `A_l(ζ̄)` for `γ` into the factor with index `−1−l` of (1.4), so
  `G_{[−i,0)}(ζ) = E (nlft γ i ζ̄) E⁻¹` (`oscProd_neg_eq`).
* The upper left entry of the inverse of a diagonal conjugate of a matrix preserving
  `J = diag(1,−1)` is the conjugate of its upper left entry.

On the circle the heights of the one-sided products are therefore `2 log |a_n|`
(`log_latticeEvolution_nat`, `log_latticeEvolution_neg`), and the energies agree
(`energy_eq_entropy`, `energy_neg_eq_entropy`).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate
open MeasureTheory

namespace StrongCarleson

/-- The discrete evolution `G_n` normalized by `G_0 = Id`: `G_n = G_{[0,n)}` for `n ≥ 0` and
`G_n = G_{[n,0)}⁻¹` for `n < 0`. Its upper left entry is `a_n`. -/
def latticeEvolution (α : ℤ → ℂ) (n : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if 0 ≤ n then oscProd α 0 n z else (oscProd α n 0 z)⁻¹

/-- The energy `𝓔_{[s,t)} = −2 ∑_{s ≤ k < t} log ρ_k` of the block `[s,t)`. -/
def energy (α : ℤ → ℂ) (s t : ℤ) : ℝ :=
  -2 * ∑ k ∈ Finset.Ico s t, Real.log (rho (α k))

namespace TwoSided

open Sec13

/-- The diagonal matrix `diag(p, 1)`. -/
def dg (p : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![p, 0; 0, 1]

theorem dg_mul_dg_inv {p : ℂ} (hp : p ≠ 0) : dg p * dg p⁻¹ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dg, hp]

theorem dg_inv_mul_dg {p : ℂ} (hp : p ≠ 0) : dg p⁻¹ * dg p = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dg, hp]

theorem dg_neg_one_mul_self : dg (-1) * dg (-1) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dg]

/-- Conjugation by `diag(p, 1)` does not change the upper left entry. -/
theorem dg_conj_apply {p : ℂ} (hp : p ≠ 0) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (dg p * A * dg p⁻¹) 0 0 = A 0 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [dg]
  field_simp

theorem dg_neg_one_conj_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (dg (-1) * A * dg (-1)) 0 0 = A 0 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [dg]

/-- The sequence `j ↦ α_j`, `j ≥ 0`. -/
def seqR (α : ℤ → ℂ) (j : ℕ) : ℂ := α j

/-- The reflected sequence `l ↦ α_{−1−l}`, `l ≥ 0`, of Lemma 11.5. -/
def seqL (α : ℤ → ℂ) (l : ℕ) : ℂ := α (-((l : ℤ) + 1))

/-! ### Recursions for the oscillating product -/

theorem oscProd_self (α : ℤ → ℂ) (s : ℤ) (z : ℂ) : oscProd α s s z = 1 := by
  simp [oscProd]

/-- Adding a factor on the right end: `G_{[s,s+n+1)} = M_{s+n} G_{[s,s+n)}`. -/
theorem oscProd_succ (α : ℤ → ℂ) (s : ℤ) (n : ℕ) (z : ℂ) :
    oscProd α s (s + (n + 1 : ℕ)) z = oscFactor α (s + n) z * oscProd α s (s + n) z := by
  have h1 : (s + ((n + 1 : ℕ) : ℤ) - s).toNat = n + 1 := by omega
  have h2 : (s + (n : ℤ) - s).toNat = n := by omega
  simp only [oscProd, h1, h2, List.range_succ, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons, List.prod_cons]

/-- Adding a factor on the left end: `G_{[−i−1,0)} = G_{[−i,0)} M_{−i−1}`. -/
theorem oscProd_neg_succ (α : ℤ → ℂ) (i : ℕ) (z : ℂ) :
    oscProd α (-((i + 1 : ℕ) : ℤ)) 0 z =
      oscProd α (-(i : ℤ)) 0 z * oscFactor α (-((i : ℤ) + 1)) z := by
  have h1 : (0 - -((i + 1 : ℕ) : ℤ)).toNat = i + 1 := by omega
  have h2 : (0 - -(i : ℤ)).toNat = i := by omega
  rw [oscProd, oscProd, h1, h2, List.range_succ_eq_map, List.reverse_cons, List.map_append,
    List.prod_append, List.map_reverse, List.map_reverse, List.map_map]
  congr 1
  · congr 2
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply]
    congr 1
    push_cast
    ring
  · simp

/-! ### Shift: the factors with nonnegative offsets -/

theorem oscFactor_eq_conj (α : ℤ → ℂ) (s : ℤ) (i : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    oscFactor α (s + i) ζ =
      dg (-(ζ ^ s)) * nlftFactor (fun j : ℕ => α (s + j)) i ζ * dg (-(ζ ^ s))⁻¹ := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have hw : ζ ^ s ≠ 0 := zpow_ne_zero _ hζ0
  have h1 : ζ ^ (s + (i : ℤ)) = ζ ^ s * ζ ^ i := by
    rw [zpow_add₀ hζ0, zpow_natCast]
  have h2 : ζ ^ (-(s + (i : ℤ))) = (ζ ^ s * ζ ^ i)⁻¹ := by rw [zpow_neg, h1]
  have hi : ζ ^ i ≠ 0 := pow_ne_zero _ hζ0
  have e : oscFactor α (s + i) ζ = ((rho (α (s + i)) : ℂ)⁻¹) •
      !![1, -(α (s + i) * (ζ ^ s * ζ ^ i));
        -(starRingEnd ℂ (α (s + i)) * (ζ ^ s * ζ ^ i)⁻¹), 1] := by
    rw [oscFactor, h1, h2]
  rw [e]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [nlftFactor, dg] <;> field_simp

/-- **Shift.** On the circle, `G_{[s,s+n)}(ζ) = D (nlft β n ζ)ᴴ D⁻¹` with `β_j = α_{s+j}` and
`D = diag(−ζ^s, 1)`. -/
theorem oscProd_eq_conj (α : ℤ → ℂ) (s : ℤ) (n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    oscProd α s (s + n) ζ =
      dg (-(ζ ^ s)) * (nlft (fun j : ℕ => α (s + j)) n ζ)ᴴ * dg (-(ζ ^ s))⁻¹ := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have hp : -(ζ ^ s) ≠ 0 := neg_ne_zero.2 (zpow_ne_zero _ hζ0)
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, oscProd_self, nlft_zero', Matrix.conjTranspose_one,
      mul_one, dg_mul_dg_inv hp]
  | succ n ih =>
    rw [oscProd_succ, ih, oscFactor_eq_conj α s n hζ, conjTranspose_nlft_succ _ n hζ]
    calc dg (-(ζ ^ s)) * nlftFactor (fun j : ℕ => α (s + j)) n ζ * dg (-(ζ ^ s))⁻¹ *
          (dg (-(ζ ^ s)) * (nlft (fun j : ℕ => α (s + j)) n ζ)ᴴ * dg (-(ζ ^ s))⁻¹)
        = dg (-(ζ ^ s)) * nlftFactor (fun j : ℕ => α (s + j)) n ζ *
            (dg (-(ζ ^ s))⁻¹ * dg (-(ζ ^ s))) *
            (nlft (fun j : ℕ => α (s + j)) n ζ)ᴴ * dg (-(ζ ^ s))⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [dg_inv_mul_dg hp, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- On the circle `|a_{[s,s+n)}(ζ)|` is the modulus of the upper left entry of `nlft β n ζ`. -/
theorem norm_oscProd_apply (α : ℤ → ℂ) (s : ℤ) (n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖oscProd α s (s + n) ζ 0 0‖ = ‖nlft (fun j : ℕ => α (s + j)) n ζ 0 0‖ := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have hp : -(ζ ^ s) ≠ 0 := neg_ne_zero.2 (zpow_ne_zero _ hζ0)
  rw [oscProd_eq_conj α s n hζ, dg_conj_apply hp, Matrix.conjTranspose_apply, norm_star]

/-! ### Reflection: Lemma 11.5 -/

theorem oscFactor_neg_eq (α : ℤ → ℂ) (l : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    oscFactor α (-((l : ℤ) + 1)) ζ =
      dg (-ζ⁻¹) * nlftFactor (seqL α) l (conj ζ) * dg (-ζ⁻¹)⁻¹ := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have hc : conj ζ = ζ⁻¹ := (Complex.inv_eq_conj hζ).symm
  have h1 : ζ ^ (-((l : ℤ) + 1)) = (ζ ^ l * ζ)⁻¹ := by
    rw [zpow_neg, ← pow_succ]; norm_cast
  have h2 : ζ ^ (-(-((l : ℤ) + 1))) = ζ ^ l * ζ := by
    rw [neg_neg, ← pow_succ]; norm_cast
  have e : oscFactor α (-((l : ℤ) + 1)) ζ = ((rho (α (-((l : ℤ) + 1))) : ℂ)⁻¹) •
      !![1, -(α (-((l : ℤ) + 1)) * (ζ ^ l * ζ)⁻¹);
        -(starRingEnd ℂ (α (-((l : ℤ) + 1))) * (ζ ^ l * ζ)), 1] := by
    rw [oscFactor, h1, h2]
  rw [e]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [nlftFactor, seqL, dg, Matrix.mul_apply, Fin.sum_univ_two, hc, inv_pow] <;> field_simp

/-- **Lemma 11.5.** On the circle, `G_{[−i,0)}(ζ) = E (nlft γ i ζ̄) E⁻¹` with `γ_l = α_{−1−l}`
and `E = diag(−ζ̄, 1)`. -/
theorem oscProd_neg_eq (α : ℤ → ℂ) (i : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    oscProd α (-(i : ℤ)) 0 ζ = dg (-ζ⁻¹) * nlft (seqL α) i (conj ζ) * dg (-ζ⁻¹)⁻¹ := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have hp : -ζ⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hζ0)
  induction i with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, oscProd_self, nlft_zero', Matrix.mul_one,
      dg_mul_dg_inv hp]
  | succ i ih =>
    rw [oscProd_neg_succ, ih, oscFactor_neg_eq α i hζ, nlft_succ']
    calc dg (-ζ⁻¹) * nlft (seqL α) i (conj ζ) * dg (-ζ⁻¹)⁻¹ *
          (dg (-ζ⁻¹) * nlftFactor (seqL α) i (conj ζ) * dg (-ζ⁻¹)⁻¹)
        = dg (-ζ⁻¹) * nlft (seqL α) i (conj ζ) * (dg (-ζ⁻¹)⁻¹ * dg (-ζ⁻¹)) *
            nlftFactor (seqL α) i (conj ζ) * dg (-ζ⁻¹)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [dg_inv_mul_dg hp, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- The upper left entry of the inverse of `D A D⁻¹`, for `A` preserving `J` and
`D = diag(p, 1)`, is `conj A₀₀`. -/
theorem inv_conj_apply {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : Aᴴ * signJ * A = signJ) {p : ℂ}
    (hp : p ≠ 0) : (dg p * A * dg p⁻¹)⁻¹ 0 0 = conj (A 0 0) := by
  have hJ : signJ * signJ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [signJ]
  have hinv : (dg p * A * dg p⁻¹)⁻¹ = dg p * signJ * Aᴴ * signJ * dg p⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    calc dg p * signJ * Aᴴ * signJ * dg p⁻¹ * (dg p * A * dg p⁻¹)
        = dg p * signJ * (Aᴴ * signJ * A) * dg p⁻¹ := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (dg p⁻¹) (dg p),
            dg_inv_mul_dg hp, Matrix.one_mul]
      _ = 1 := by
          rw [hA, Matrix.mul_assoc (dg p) signJ signJ, hJ, Matrix.mul_one, dg_mul_dg_inv hp]
  rw [hinv]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [dg, signJ]
  field_simp

/-! ### Heights on the circle -/

theorem circ_neg (x : UnitAddCircle) : circ (-x) = conj (circ x) := by
  rw [circ, circ, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

theorem norm_circ (x : UnitAddCircle) : ‖circ x‖ = 1 := by simp [circ]

theorem log_norm_eq_half (y : ℂ) : Real.log ‖y‖ = Real.log (‖y‖ ^ 2) / 2 := by
  rw [Real.log_pow]; push_cast; ring

/-- On the circle `log |a_{[s,s+n)}(e(x))| = H_n(x)/2` for the sequence `β_j = α_{s+j}`. -/
theorem log_oscProd (α : ℤ → ℂ) (s : ℤ) (n : ℕ) (x : UnitAddCircle) :
    Real.log ‖oscProd α s (s + n) (circ x) 0 0‖ = height (fun j : ℕ => α (s + j)) n x / 2 := by
  rw [norm_oscProd_apply α s n (norm_circ x), log_norm_eq_half]
  rfl

/-- `log |a_n(e(x))| = H_n(x)/2` for `n ≥ 0`, with the one-sided sequence `j ↦ α_j`. -/
theorem log_latticeEvolution_nat (α : ℤ → ℂ) (n : ℕ) (x : UnitAddCircle) :
    Real.log ‖latticeEvolution α n (circ x) 0 0‖ = height (seqR α) n x / 2 := by
  have h := log_oscProd α 0 n x
  simp only [zero_add] at h
  simp only [latticeEvolution, Nat.cast_nonneg, ↓reduceIte]
  rw [h]
  rfl

/-- `log |a_{−i}(e(x))| = H_i(−x)/2` for the reflected sequence `l ↦ α_{−1−l}`. -/
theorem log_latticeEvolution_neg (α : ℤ → ℂ) (hα : ∀ k, ‖α k‖ < 1) (i : ℕ)
    (x : UnitAddCircle) :
    Real.log ‖latticeEvolution α (-(i : ℤ)) (circ x) 0 0‖ = height (seqL α) i (-x) / 2 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [latticeEvolution, oscProd_self, height, nlft_zero']
  have hneg : ¬ (0 ≤ -(i : ℤ)) := by omega
  have hA := nlft_signJ (α := seqL α) i (fun l _ => hα _) (ζ := conj (circ x))
    (by rw [RCLike.norm_conj, norm_circ])
  simp only [latticeEvolution, hneg, ↓reduceIte]
  have hp : -(circ x)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero (by simp [circ]))
  rw [oscProd_neg_eq α i (norm_circ x), inv_conj_apply hA hp,
    RCLike.norm_conj, log_norm_eq_half, height, circ_neg]

/-! ### Energies -/

theorem sum_Ico_add_nat {M : Type*} [AddCommMonoid M] (f : ℤ → M) (s : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.Ico s (s + n), f k = ∑ i ∈ Finset.range n, f (s + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.cast_succ, ← add_assoc,
      ← Finset.insert_Ico_right_eq_Ico_add_one (by omega : s ≤ s + n),
      Finset.sum_insert (by simp), add_comm]

theorem neg_two_mul_log_rho {a : ℂ} (ha : ‖a‖ < 1) :
    -2 * Real.log (rho a) = -Real.log (1 - ‖a‖ ^ 2) := by
  have h : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [rho, Real.log_sqrt h]; ring

/-- The energy of `[s, s+n)` is the energy of the one-sided sequence `β_j = α_{s+j}`. -/
theorem energy_eq_entropy (α : ℤ → ℂ) (s : ℤ) (n : ℕ)
    (hα : ∀ i < n, ‖α (s + i)‖ < 1) :
    energy α s (s + n) = entropy (fun j : ℕ => α (s + j)) n := by
  rw [energy, sum_Ico_add_nat, Finset.mul_sum, entropy]
  exact Finset.sum_congr rfl fun i hi =>
    neg_two_mul_log_rho (hα i (Finset.mem_range.1 hi))

/-- The energy of `[−M, 0)` is the energy of the reflected sequence `γ_l = α_{−1−l}`. -/
theorem energy_neg_eq_entropy (α : ℤ → ℂ) (M : ℕ) (hα : ∀ k, ‖α k‖ < 1) :
    energy α (-(M : ℤ)) 0 = entropy (seqL α) M := by
  have h := energy_eq_entropy α (-(M : ℤ)) M fun i _ => hα _
  rw [show -(M : ℤ) + M = 0 by ring] at h
  rw [h, entropy, entropy, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  simp only [seqL]
  rw [show -(M : ℤ) + ((M - 1 - i : ℕ) : ℤ) = -((i : ℤ) + 1) by omega]

end TwoSided

end StrongCarleson
