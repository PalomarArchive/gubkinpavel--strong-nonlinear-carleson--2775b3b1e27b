# The strong nonlinear Carleson inequality in Lean

Lean 4 / Mathlib formalization of the strong maximal estimate for the SU(1,1) nonlinear
Fourier transform, following `NLFT-Part-3.tex` ("The theory of NLFT: Part III, maximal
bounds and a.e. convergence", 14 December 2026).

**Status: all statements of `Challenge.lean` are proved in `Solution.lean`** (no `sorry`, axioms
`propext`, `Classical.choice`, `Quot.sound` only). The proofs are in the library
`StrongCarleson`; the final statements are assembled in `StrongCarleson/Final.lean`. The formal
statements have not yet been reviewed by a human (`blueprint/review-checklist.md`), and no
license has been chosen. See the table at the end of `PLAN.md`.

## Statements

| Manuscript | Lean (`Challenge.lean`) |
|---|---|
| identity (1.4) | `StrongCarleson.integral_height_eq_entropy` |
| Theorem 1.2, (1.5), finite and infinite | `StrongCarleson.strongMaximalEstimate` |
| Theorem 1.2, (1.6), `1 ≤ p < ∞` | `StrongCarleson.momentMaximalEstimate` |
| Section 13, the equation | `StrongCarleson.scattering_wellPosed` |
| Corollary 13.1 | `StrongCarleson.halfLineStrongMaximalEstimate` |
| Remark 13.2 | `StrongCarleson.leftSupportedStrongMaximalEstimate`, `StrongCarleson.lineStrongMaximalEstimate` |

The last two rows are the strong estimate of Conjecture 1.2 of Muscalu, Tao and Thiele
(arXiv:math/0205139) for data supported on a half-line and for data on the line with the
solution normalized at the origin.

## Layout

- `Challenge.lean`, `Solution.lean`, `StrongCarleson/Defs.lean`, `comparator.json` are generated
  from `scripts/Statements.lean.in` by `scripts/generate-statements.py`.
- `StrongCarleson/` is the proof library. `AveragedCuts/` holds modules copied unchanged from
  the project "weak nonlinear Carleson".
- `blueprint/` (in Russian) contains the expanded proofs with explicit constants.
- `scripts/check-project.sh` checks the format and builds; `scripts/verify-comparator.sh` runs
  Comparator.

Pinned: Lean `v4.37.0-rc1`, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
