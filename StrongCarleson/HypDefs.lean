module

public import Mathlib

/-!
# Hyperbolic quantities in the unit disk: definitions

Section 2.2 of the manuscript. Points of the disk are complex numbers `p` with `‖p‖ < 1`.

* `dH q = -log (1 - ‖q‖²)` is `d(q)`;
* `dd p q` is `d(p,q) = 2 log cosh β(p,q)`, defined by formula (2.1);
* `pdist p q` is the pseudo-hyperbolic distance and `hdist p q = artanh (pdist p q)` is `β(p,q)`;
* `mob a` is the disk automorphism `φ_a(v) = (v + a) / (1 + conj a * v)`;
* `rr` is `𝔯`, the inverse of `x ↦ 2 log cosh x`, and `Psi t = √t + t`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate

namespace StrongCarleson

/-- `d(q) = -log (1 - |q|²)`. -/
def dH (q : ℂ) : ℝ := -Real.log (1 - ‖q‖ ^ 2)

/-- `d(p,q) = d(p) + d(q) + 2 log |1 - conj p * q|`, formula (2.1). -/
def dd (p q : ℂ) : ℝ := dH p + dH q + 2 * Real.log ‖1 - conj p * q‖

/-- The pseudo-hyperbolic distance `|(q - p) / (1 - conj p * q)|`. -/
def pdist (p q : ℂ) : ℝ := ‖(q - p) / (1 - conj p * q)‖

/-- The hyperbolic distance `β(p,q) = artanh |(q - p) / (1 - conj p * q)|`. -/
def hdist (p q : ℂ) : ℝ := Real.artanh (pdist p q)

/-- The disk automorphism `φ_a(v) = (v + a) / (1 + conj a * v)`. -/
def mob (a v : ℂ) : ℂ := (v + a) / (1 + conj a * v)

/-- `𝔯(t) = arcosh (e^{t/2})`, the inverse of `x ↦ 2 log cosh x` on `[0,∞)`. -/
def rr (t : ℝ) : ℝ := Real.arcosh (Real.exp (t / 2))

/-- The comparison function `Ψ(t) = √t + t`. -/
def Psi (t : ℝ) : ℝ := Real.sqrt t + t

/-- Identity (2.4). -/
theorem norm_one_sub_conj_mul_sq (p q : ℂ) :
    ‖1 - conj p * q‖ ^ 2 - ‖p - q‖ ^ 2 = (1 - ‖p‖ ^ 2) * (1 - ‖q‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

theorem one_sub_conj_mul_ne_zero {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    1 - conj p * q ≠ 0 := by
  intro h
  have h1 : ‖conj p * q‖ = 1 := by
    rw [← sub_eq_zero.mp h]; simp
  rw [norm_mul, RCLike.norm_conj] at h1
  nlinarith [norm_nonneg p, norm_nonneg q]

theorem one_add_conj_mul_ne_zero {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ ≤ 1) :
    1 + conj a * v ≠ 0 := by
  intro h
  have h1 : ‖conj a * v‖ = 1 := by
    rw [show conj a * v = -1 by linear_combination h]; simp
  rw [norm_mul, RCLike.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg v]

/-- Identity (2.5): `1 - |φ_a(v)|² = (1 - |a|²)(1 - |v|²) / |1 + conj a * v|²`. -/
theorem one_sub_norm_mob_sq {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ ≤ 1) :
    1 - ‖mob a v‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖v‖ ^ 2) / ‖1 + conj a * v‖ ^ 2 := by
  have hne : ‖1 + conj a * v‖ ^ 2 ≠ 0 := by
    have := one_add_conj_mul_ne_zero ha hv
    positivity
  have key := norm_one_sub_conj_mul_sq (-a) v
  simp only [map_neg, neg_mul, sub_neg_eq_add, norm_neg] at key
  rw [mob, norm_div, div_pow, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne, one_mul, ← key]
  rw [show -a - v = -(v + a) by ring, norm_neg]

/-- `φ_a` maps the open disk into itself. -/
theorem norm_mob_lt_one {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) : ‖mob a v‖ < 1 := by
  have hne := one_add_conj_mul_ne_zero ha hv.le
  have h := one_sub_norm_mob_sq ha hv.le
  have hpos : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖v‖ ^ 2) / ‖1 + conj a * v‖ ^ 2 := by
    have h1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have h2 : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    positivity
  nlinarith [norm_nonneg (mob a v)]

end StrongCarleson
