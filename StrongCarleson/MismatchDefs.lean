module

public import StrongCarleson.Entropy
public import StrongCarleson.EmbeddingMob
public import StrongCarleson.EmbeddingDiag

/-!
# The mismatch vector: definition, norm, and evolution on the circle

Section 4.2 of the manuscript, formulas (4.10)–(4.12) and Lemma 4.4 (ii), (iii).

* `Umis α N j z = Υ(u_j(z)) - Υ(-conj s_j(z))` is the mismatch vector `𝖴_j(z)`;
* `norm_Umis_sq`: `‖𝖴_j(z)‖² = 𝒟_j(z)` in the closed disk, formula (4.10);
* `abs_sqrt_dH_fwd_sub_sqrt_dH_bwd_le`, `Dmis_le_two_mul`: the inequalities (4.11);
* `exists_norm_fwd_bwd_le`: the responses stay in a disk of radius `ρ < 1`;
* `norm_Umis_sq_circle`: on the circle `‖𝖴_j‖² = g`, Lemma 4.4 (ii);
* `Umis_succ_circle`: on the circle `𝖴_{j+1} = 𝖲(ζ) 𝖳_{conj α_j} 𝖴_j`, formula (4.12).
-/

@[expose] public section

noncomputable section

open ComplexConjugate Metric

namespace StrongCarleson

/-- The mismatch vector `𝖴_j(z) = Υ(u_j(z)) - Υ(-conj s_j(z))` of (4.10). -/
def Umis (α : ℕ → ℂ) (N j : ℕ) (z : ℂ) : L2 := Ups (fwd α j z) - Ups (-conj (bwd α N j z))

variable {α : ℕ → ℂ}

/-- The reflected suffix recursion: `-conj s_j = φ_{-conj α_j}(-conj (z s_{j+1}))`. -/
theorem neg_conj_bwd_eq {N j : ℕ} (h : j < N) (z : ℂ) :
    -conj (bwd α N j z) = mob (-conj (α j)) (-conj (z * bwd α N (j + 1) z)) := by
  rw [bwd_eq h, conj_mob, mob]
  simp only [map_neg, Complex.conj_conj, neg_mul_neg]
  rw [← neg_div]
  congr 1
  ring

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

theorem norm_neg_conj_bwd_lt_one (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖-conj (bwd α N j z)‖ < 1 := by
  simpa using norm_bwd_lt_one hα N j hz

/-- `‖Υ(u_j)‖² = d(u_j)` in the closed disk. -/
theorem norm_Ups_fwd_sq (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Ups (fwd α j z)‖ ^ 2 = dH (fwd α j z) :=
  norm_Ups_sq (norm_fwd_lt_one hα j hz)

/-- `‖Υ(-conj s_j)‖² = d(s_j)` in the closed disk. -/
theorem norm_Ups_neg_conj_bwd_sq (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Ups (-conj (bwd α N j z))‖ ^ 2 = dH (bwd α N j z) := by
  rw [norm_Ups_sq (norm_neg_conj_bwd_lt_one hα N j hz), dH_neg_conj]

theorem norm_Ups_fwd (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Ups (fwd α j z)‖ = Real.sqrt (dH (fwd α j z)) := by
  rw [← norm_Ups_fwd_sq hα j hz, Real.sqrt_sq (norm_nonneg _)]

theorem norm_Ups_neg_conj_bwd (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Ups (-conj (bwd α N j z))‖ = Real.sqrt (dH (bwd α N j z)) := by
  rw [← norm_Ups_neg_conj_bwd_sq hα N j hz, Real.sqrt_sq (norm_nonneg _)]

/-- Formula (4.10): the mismatch is the squared norm of the mismatch vector. -/
theorem norm_Umis_sq {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Umis α N j z‖ ^ 2 = Dmis α N j z := by
  rw [Umis, norm_Ups_sub_sq (norm_fwd_lt_one hα j hz) (norm_neg_conj_bwd_lt_one hα N j hz),
    Dmis_eq_dd hα hj hz]

theorem norm_Umis {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Umis α N j z‖ = Real.sqrt (Dmis α N j z) := by
  rw [← norm_Umis_sq hα hj hz, Real.sqrt_sq (norm_nonneg _)]

/-- The first inequality in (4.11): `|√d(u_j) - √d(s_j)| ≤ √𝒟_j`. -/
theorem abs_sqrt_dH_fwd_sub_sqrt_dH_bwd_le {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |Real.sqrt (dH (fwd α j z)) - Real.sqrt (dH (bwd α N j z))| ≤ Real.sqrt (Dmis α N j z) := by
  rw [← norm_Ups_fwd hα j hz, ← norm_Ups_neg_conj_bwd hα N j hz, ← norm_Umis hα hj hz]
  exact abs_norm_sub_norm_le _ _

/-- The second inequality in (4.11): `𝒟_j ≤ 2 (d(u_j) + d(s_j))`. -/
theorem Dmis_le_two_mul {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Dmis α N j z ≤ 2 * (dH (fwd α j z) + dH (bwd α N j z)) := by
  have h1 := norm_Umis_sq hα hj hz
  have h2 := norm_Ups_fwd_sq hα j hz
  have h3 := norm_Ups_neg_conj_bwd_sq hα N j hz
  have h4 : ‖Umis α N j z‖ ^ 2 ≤
      (‖Ups (fwd α j z)‖ + ‖Ups (-conj (bwd α N j z))‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
  nlinarith [sq_nonneg (‖Ups (fwd α j z)‖ - ‖Ups (-conj (bwd α N j z))‖)]

/-- Consequence of (4.11), used as (9.3): `d(s_j) ≤ (√d(u_j) + √𝒟_j)²`. -/
theorem dH_bwd_le_sq {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    dH (bwd α N j z) ≤ (Real.sqrt (dH (fwd α j z)) + Real.sqrt (Dmis α N j z)) ^ 2 := by
  rw [← norm_Ups_fwd hα j hz, ← norm_Umis hα hj hz, ← norm_Ups_neg_conj_bwd_sq hα N j hz]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_add_norm_sub _ _) 2

/-- Consequence of (4.11): `d(u_j) ≤ (√d(s_j) + √𝒟_j)²`. -/
theorem dH_fwd_le_sq {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    dH (fwd α j z) ≤ (Real.sqrt (dH (bwd α N j z)) + Real.sqrt (Dmis α N j z)) ^ 2 := by
  rw [← norm_Ups_neg_conj_bwd hα N j hz, ← norm_Umis hα hj hz, ← norm_Ups_fwd_sq hα j hz]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_add_norm_sub' _ _) 2

theorem continuousOn_fwd (j : ℕ) : ContinuousOn (fwd α j) (closedBall 0 1) := fun _ hz =>
  (analyticAt_fwd hα j (mem_closedBall_zero_iff.mp hz)).continuousAt.continuousWithinAt

theorem continuousOn_bwd (N j : ℕ) : ContinuousOn (bwd α N j) (closedBall 0 1) := fun _ hz =>
  (analyticAt_bwd hα N j (mem_closedBall_zero_iff.mp hz)).continuousAt.continuousWithinAt

/-- The responses `u_j`, `s_j` stay in a closed disk of radius `ρ < 1` on the closed unit
disk (the number `𝗋` in the proof of Lemma 4.4). -/
theorem exists_norm_fwd_bwd_le (N j : ℕ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ‖fwd α j z‖ ≤ ρ ∧ ‖bwd α N j z‖ ≤ ρ := by
  have hc : ContinuousOn (fun z => max ‖fwd α j z‖ ‖bwd α N j z‖) (closedBall (0 : ℂ) 1) :=
    ContinuousOn.sup (continuousOn_fwd hα j).norm (continuousOn_bwd hα N j).norm
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, by simp⟩ hc
  have hz₀' : ‖z₀‖ ≤ 1 := mem_closedBall_zero_iff.mp hz₀
  refine ⟨max ‖fwd α j z₀‖ ‖bwd α N j z₀‖, le_max_of_le_left (norm_nonneg _),
    max_lt (norm_fwd_lt_one hα j hz₀') (norm_bwd_lt_one hα N j hz₀'), fun z hz => ?_⟩
  have h := isMaxOn_iff.mp hmax z (mem_closedBall_zero_iff.mpr hz)
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- Lemma 4.4 (ii): on the circle `‖𝖴_j‖² = 𝒟_j = g` for every cut `j ≤ N`. -/
theorem norm_Umis_sq_circle {N j : ℕ} (hj : j ≤ N) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖Umis α N j ζ‖ ^ 2 = gfun α N ζ := by
  rw [norm_Umis_sq hα hj hζ.le, Dmis_circle hα N j hζ]

theorem norm_Umis_circle {N j : ℕ} (hj : j ≤ N) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖Umis α N j ζ‖ = Real.sqrt (gfun α N ζ) := by
  rw [← norm_Umis_sq_circle hα hj hζ, Real.sqrt_sq (norm_nonneg _)]

/-- The automorphism `φ_{conj α_j}` undoes the last step of the reflected suffix recursion. -/
theorem mob_conj_neg_conj_bwd {N j : ℕ} (h : j < N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    mob (conj (α j)) (-conj (bwd α N j z)) = -conj (z * bwd α N (j + 1) z) := by
  rw [neg_conj_bwd_eq h z]
  exact mob_mob_neg (by simpa using hα j) (by simpa using norm_mul_bwd_lt_one hα N (j + 1) hz)

/-- Lemma 4.4 (iii), formula (4.12): on the circle the mismatch vectors evolve by
`𝖴_{j+1}(ζ) = 𝖲(ζ) 𝖳_{conj α_j} 𝖴_j(ζ)`. -/
theorem Umis_succ_circle {N j : ℕ} (h : j < N) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Umis α N (j + 1) ζ = Sdiag ζ (Tmob (conj (α j)) (Umis α N j ζ)) := by
  have ha : ‖conj (α j)‖ < 1 := by simpa using hα j
  have hu := norm_fwd_lt_one hα j hζ.le
  have hs := norm_neg_conj_bwd_lt_one hα N j hζ.le
  have hζζ : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
    simp
  have hrefl : ζ * -conj (ζ * bwd α N (j + 1) ζ) = -conj (bwd α N (j + 1) ζ) := by
    rw [map_mul]
    linear_combination -conj (bwd α N (j + 1) ζ) * hζζ
  rw [Umis, Umis, Tmob_Ups_sub ha hu hs, map_sub, Sdiag_Ups hζ.le (norm_mob_lt_one ha hu),
    Sdiag_Ups hζ.le (norm_mob_lt_one ha hs), mob_conj_neg_conj_bwd hα h hζ.le, hrefl, fwd_succ,
    vfwd]

end

end StrongCarleson
