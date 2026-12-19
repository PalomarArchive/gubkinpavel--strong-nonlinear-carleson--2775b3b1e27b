module

public import StrongCarleson.PackingGain

/-!
# Lemma 6.2: the Fourier splitting gives a packing triple

For every family `V_j` satisfying (6.1) the functions

`𝗀 = P[‖V_j‖²]`, `𝖿_j = Var_z(V_j⁺)`, `𝗍_j = 𝗀 - Var_z(V_j⁻)`

form a packing triple (`packingTriple_fV`). Formula (6.2) is `tV_sub_fV`; the sharp form of
property (c), with the factor `‖z‖ ^ (b - a)`, is `tV_sub_fV_le_pow`; the quadratic form
assertion is used through `gainF_add_le` and `gainT_add_le`.
-/

@[expose] public section

noncomputable section

open Metric

namespace StrongCarleson

/-- **Lemma 6.2** (Fourier splitting): the triple `(𝖿_j, 𝗍_j, 𝗀)` of a family satisfying (6.1)
is a packing triple. -/
theorem packingTriple_fV (α : ℕ → ℂ) (V₀ : H0) (N : ℕ) :
    PackingTriple N (fV α V₀) (tV α V₀) (gV V₀) where
  cont_g := continuousOn_gV V₀
  cont_f i _ := continuousOn_fV α V₀ i
  cont_t i _ := continuousOn_tV α V₀ i
  g_mean _ _ hr hw := circleAverage_poissonKernel_smul_poissonInt _ hr hw
  f_super i _ := superMean_fV α V₀ i
  t_sub i _ := subMean_tV α V₀ i
  f_mono _ _ hij _ _ hz := fV_mono α V₀ hij hz
  t_mono _ _ hij _ _ hz := tV_mono α V₀ hij hz
  f_nonneg i _ _ hz := fV_nonneg α V₀ i hz
  f_le_t i _ _ hz := fV_le_tV α V₀ i hz
  t_le_g i _ _ hz := tV_le_gV α V₀ i hz
  decouple _ _ hab _ _ hz := tV_sub_fV_le_exp α V₀ hab hz

end StrongCarleson
