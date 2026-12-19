# The strong nonlinear Carleson inequality

This is a Lean 4 formalization of the following theorem, the strong maximal estimate for the $`SU(1,1)`$ nonlinear Fourier transform on the nonnegative integers.

For $`\alpha_0,\dots,\alpha_{N-1}\in 𝔻`$ and $`\zeta\in 𝕋`$ let

```math
G_n(\zeta)=\prod_{j=0}^{n-1}{}^{\rightarrow}\,(1-|\alpha_j|^2)^{-1/2}\begin{pmatrix}1&\alpha_j\zeta^j\\ \bar\alpha_j\zeta^{-j}&1\end{pmatrix},
```

with the factors ordered by increasing index from left to right, and let $`a_n(\zeta)`$ be the upper left entry of $`G_n(\zeta)`$. Then there is an absolute constant $`C`$ such that, with $`m`$ the normalized Lebesgue measure on $`𝕋=ℝ/ℤ`$ and $`e(x)=e^{2\pi i x}`$,

```math
\int_{𝕋}\max_{0\le n\le N}\log|a_n(e(x))|^2\,dm(x)\le C\sum_{j\lt N}-\log(1-|\alpha_j|^2).
```

The same bound holds with $`\sup_{n\ge0}`$ for infinite sequences. For $`1\le p\lt\infty`$ the moments of the maximal function are controlled by those of the terminal height $`\log|a_N|^2`$:

```math
\int_{𝕋}\Bigl(\max_{0\le n\le N}\log|a_n(e(x))|^2\Bigr)^p\,dm(x)\le C_p\int_{𝕋}\bigl(\log|a_N(e(x))|^2\bigr)^p\,dm(x).
```

The formalization also covers the continuous version on the half-line. For $`c\in ℂ`$ put $`X(c)=\begin{pmatrix}0&c\\ \bar c&0\end{pmatrix}`$. For $`F\in L^2(0,\infty)`$ and $`k\in ℝ`$ let $`Y(x,k)`$ solve

```math
\partial_x Y(x,k)=X\bigl(F(x)e^{2ikx}\bigr)Y(x,k),\qquad Y(0,k)=\mathrm{Id}.
```

Then, with an absolute constant $`C`$,

```math
\int_{ℝ}\sup_{x\ge0}\log|Y_{11}(x,k)|^2\,dk\le C\int_0^\infty|F(x)|^2\,dx .
```

For data on the line whose support is bounded on the left, this gives the strong estimate of [Conjecture 1.2 of Muscalu, Tao and Thiele](https://arxiv.org/abs/math/0205139). The same bound holds for every $`F\in L^2(ℝ)`$ with the solution normalized at the origin. The supremum runs over the right endpoint $`x`$, and the initial point is fixed.

The source is the manuscript [The theory of NLFT: Part III, maximal bounds and a.e. convergence](strong%20Carleson/strong%20Carleson.tex) (research draft of 14 December 2026). The Lean statements are in [`Challenge.lean`](Challenge.lean), and the proofs are in [`Solution.lean`](Solution.lean) and the library [`StrongCarleson/`](StrongCarleson). The library [`WeakCarleson/`](WeakCarleson) holds ten modules copied unchanged from the companion project [weak nonlinear Carleson](https://github.com/gubkinpavel/weak-nonlinear-carleson): Poisson kernels, dyadic cells, the Poisson chain and the continuous evolution.

## Formalized statements

| Manuscript | Lean (`Challenge.lean`) |
|---|---|
| Identity (1.4) | `integral_height_eq_entropy` |
| Theorem 1.2, estimate (1.5), finite and infinite sequences | `strongMaximalEstimate` |
| Theorem 1.2, estimate (1.6), $`1\le p\lt\infty`$ | `momentMaximalEstimate` |
| Section 13, the equation | `scattering_wellPosed` |
| Corollary 13.1 | `halfLineStrongMaximalEstimate` |
| Remark 13.2 | `leftSupportedStrongMaximalEstimate`, `lineStrongMaximalEstimate` |

All names are in the namespace `StrongCarleson`. `Solution.lean` proves the same seven statements, and Comparator accepts the pair with the `con-ron`, `nanoda` and default Lean kernels. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. `Challenge.lean`, `Solution.lean`, `StrongCarleson/Defs.lean` and the theorem list of `comparator.json` are generated from `scripts/Statements.lean.in` by `scripts/generate-statements.py`. To change a statement, edit the template and rerun the script. `formalization.yaml` records the scope, the sources and the known divergences.

The statements use normalized Haar measure on the circle `UnitAddCircle`. The suprema in the infinite case of (1.5) and in Section 13 are integrated as functions with values in `ℝ≥0∞`. Corollaries 1.3 and 1.4, Theorem 1.5, Corollary 12.1 and Sections 4.2–4.4 of the manuscript are not formalized.

## Relation to the manuscript

### Theorem 1.2

`nlft α n ζ` is the ordered product (1.2), `height α n x = log |a_n(e(x))|²`, `maxHeight α N x` is its maximum over `0 ≤ n ≤ N`, and `entropy α N = ∑_{j<N} −log(1 − |α_j|²)`. Identity (1.4), `∫ H_n dm = E_{[0,n)}`, is stated separately because Theorem 1.2 uses `E_1 = E`. The finite case of (1.5) allows `N = 0`, where it is trivial. The infinite case is stated in `ℝ≥0∞` without the hypothesis of finite entropy, because it is trivial when the entropy is infinite. In (1.6) the exponent `p` is real and `C_p` depends only on `p`.

### Corollary 13.1 and Remark 13.2

The equation of Section 13 is stated in integral form. `IsScattering F k x₀ S Y` says that `Y` is continuous on the interval `S` and that `Y(x) = I + ∫_{x₀}^x 𝒲(t,k) Y(t) dt` there, with `𝒲(x,k) = X(F(x) e^{2ikx})` (`scatGen`). `scattering_wellPosed` shows that the solution exists and is unique when `F` is integrable on bounded subintervals. Corollary 13.1 and Remark 13.2 are stated for every such solution. The manuscript gives the constant `πC` with `C` of Theorem 1.2. In Challenge each continuous estimate has its own constant, and the bound with `πC` is proved in the library (`StrongCarleson/HalfLine.lean`, `StrongCarleson/Line.lean`). In the manuscript the first part of Remark 13.2 assumes that `F` has compact support. `leftSupportedStrongMaximalEstimate` assumes only that `F` vanishes almost everywhere to the left of the initial point `x₀`. `lineStrongMaximalEstimate` is the second part: `F ∈ L²(ℝ)`, `Y(0,k) = I`, and the supremum and the integral run over the whole line.

Conjecture 1.2 of Muscalu, Tao and Thiele (arXiv:math/0205139) states `‖sup_x (log |a(x,k)|)^{1/2}‖_{L²(dk)} ≤ C ‖F‖₂` for the solution normalized at `−∞`, where `a` is the upper left entry. Squared, this is `∫ sup_x log |a(x,k)| dk ≤ C² ‖F‖₂²`, and `log |Y₁₁|² = 2 log |a|`. The manuscript uses the spectral normalization of their equations (2)–(3). For `F` vanishing to the left of `x₀`, normalization at `−∞` amounts to starting the equation at `x₀`, so `leftSupportedStrongMaximalEstimate` is the conjecture for such data. Normalization at `−∞` for general `F ∈ L²(ℝ)` is not covered, as in the manuscript. A human check of this comparison is still pending (`blueprint/review-checklist.md`).

### Proof

The proof follows Sections 2–11 and 13 of the manuscript and treats all `1 ≤ p < ∞` at once. The expanded proofs with explicit constants are in `blueprint/` (in Russian), and the gaps and changes found along the way are in `blueprint/gaps.md`. The modules below are in `StrongCarleson/`.

- Section 2, hyperbolic geometry of the disk: `HypDefs`, `Hyperbolic`, `HyperbolicDist`, `HyperbolicRr`, `SchwarzPick`.
- Section 3, products and identity (1.4): `Product`, `ProductMatrix`, `ProductAnalytic`, `CircleBridge`.
- Section 4, entropy functions, the mismatch and the embedding `Υ` into `ℓ²` (Lemmas 4.1, 4.7, 4.8): `Entropy`, `EntropyHarmonic`, `Mismatch*`, `Embedding*`, `HilbertSplit`, `IsometryExtend`.
- Section 5, Poisson integrals, the Poisson chain, the Harnack inequality, the maximum principle and the maximal bounds (Lemmas 5.1–5.3): `PoissonCircle*`, `Chain*`, `Dyadic*`, `HarnackBall`, `MaxPrinciple`, `HLMaximal*`, `Maximal*`.
- Section 6, packing (Lemmas 6.2–6.4 and 6.6): `FourierVec*`, `Packing*`, `Selection*`, `PackingFailures*`.
- Sections 7 and 8, propagation and displacement (Lemmas 7.1, 7.2 and 8.1): `Propagation`, `Motion`, `Displacement*`.
- Sections 9 and 10, small heights (Propositions 9.1 and 9.2, Lemmas 10.1 and 10.2): `TreeGreedy`, `TreeCount`, `StoppedDefs`, `Recursion*`, `SmallHeights*`, `CoarseCount*`, `NarrowCount*`.
- Section 11, large heights (Proposition 11.1, Lemmas 11.2 and 11.3) and the assembly of Section 11.5: `Grouping*`, `Tail*`, `TailBound`, `Assembly`, `MainTheorem*`.
- Section 13, the continuous estimate: `Mesh*`, `Scattering*`, `HalfLine`, `Line`.

`Final.lean` combines them into the statements of Challenge. All implicit constants are explicit, and several differ from those of the manuscript, for example `K = 4` in Lemma 6.6 and `δ = 2^{−10}` in Lemma 10.2. Sub- and superharmonicity are replaced by Poisson mean inequalities, so no Laplacian is used. Lemma 5.2 is proved for Poisson integrals of continuous nonnegative functions, which covers both of its applications. Conditional probabilities given `X = x` are replaced by integral inequalities over measurable sets. The full list of changes is in `formalization.yaml`, `blueprint/gaps.md` and the decision log of `PLAN.md`.

## Build and verification

Run the following commands at the repository root with the pinned Lean toolchain installed.

```sh
lake exe cache get
scripts/check-project.sh --final
```

The check requires Python 3.11 or later and Ruby with YAML support. It checks dependency pins, source headers and sizes, the Comparator configuration, basic metadata structure, the absence of `sorry` outside Challenge, and the Lake build. The deliberate `sorry` in Challenge should produce a warning.

Then run `scripts/verify-comparator.sh` on Linux with bubblewrap. It compares `Solution.lean` with `Challenge.lean` using the two independent kernels bundled with the Lean toolchain and the default kernel, following [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate). `#print axioms` for every theorem of `Solution.lean` lists only `propext`, `Classical.choice` and `Quot.sound`.

The pinned versions are Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## License

The formalization is licensed under the Apache License 2.0 (see [`LICENSE`](LICENSE)). The maintainer is Pavel Gubkin. The licence of the manuscript in `strong Carleson/` is not settled.

## AI statement

The formalization was generated by AI agents in Claude Code from the manuscript, the plan and the project instructions supplied by the human author. Claude Fable 5.2 wrote the blueprint in `blueprint/`, the Lean library, `Challenge.lean`, `Solution.lean` and the metadata. Claude Opus 5.5 prepared the repository and this README. No human mathematical review of the statements in `Challenge.lean` is recorded yet. The checklist for it is `blueprint/review-checklist.md`.

## Human authors

Pavel Gubkin.
