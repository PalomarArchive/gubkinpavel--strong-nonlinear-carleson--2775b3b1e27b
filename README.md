# The strong nonlinear Carleson inequality

This is a Lean 4 formalization of the following theorem, the strong $`L^2`$ maximal estimate for the $`SU(1,1)`$ nonlinear Fourier transform on the real line.

For $`c\in ℂ`$ put $`X(c)=\begin{pmatrix}0&c\\ \bar c&0\end{pmatrix}`$. For $`s\le t`$, $`F`$ integrable on $`[s,t]`$ and $`\xi\in ℝ`$, let $`G_{[s,t)}(\xi)`$ be the value at $`t`$ of the solution of

```math
\partial_u G(u,\xi)=X\bigl(F(u)e^{2i\xi u}\bigr)G(u,\xi),\qquad G(s,\xi)=\mathrm{Id},
```

and let $`a_{[s,t)}(\xi)`$ be its upper left entry. Then there is an absolute constant $`C`$ such that for every $`s\in ℝ`$ and $`F\in L^2(s,\infty)`$

```math
\int_{ℝ}\sup_{t\gt s}\log|a_{[s,t)}(\xi)|^2\,d\xi\le C\int_s^\infty|F(u)|^2\,du .
```

The same bound holds with the right endpoint fixed: for every $`t\in ℝ`$ and $`F\in L^2(-\infty,t)`$

```math
\int_{ℝ}\sup_{s\lt t}\log|a_{[s,t)}(\xi)|^2\,d\xi\le C\int_{-\infty}^t|F(u)|^2\,du .
```

If $`F`$ vanishes on $`(-\infty,s)`$, then $`a_{[s,t)}(\xi)`$ is the entry $`a(t,\xi)`$ of the solution normalized by $`G(-\infty,\xi)=\mathrm{Id}`$, and the first estimate is [Conjecture 1.2 of Muscalu, Tao and Thiele](https://arxiv.org/abs/math/0205139) for data whose support is bounded on the left. In both estimates one endpoint of the interval is fixed.

The formalization also covers the discrete estimate on the nonnegative integers, from which the continuous one is derived. For $`\alpha_0,\dots,\alpha_{N-1}\in 𝔻`$ and $`\zeta\in 𝕋`$ let $`a_n(\zeta)`$ be the upper left entry of

```math
G_n(\zeta)=\prod_{j=0}^{n-1}{}^{\rightarrow}\,(1-|\alpha_j|^2)^{-1/2}\begin{pmatrix}1&\alpha_j\zeta^j\\ \bar\alpha_j\zeta^{-j}&1\end{pmatrix},
```

with the factors ordered by increasing index from left to right. Then, with $`m`$ the normalized Lebesgue measure on $`𝕋=ℝ/ℤ`$ and $`e(x)=e^{2\pi i x}`$,

```math
\int_{𝕋}\max_{0\le n\le N}\log|a_n(e(x))|^2\,dm(x)\le C\sum_{j\lt N}-\log(1-|\alpha_j|^2).
```

The same bound holds with $`\sup_{n\ge0}`$ for infinite sequences. For $`1\le p\lt\infty`$ the moments of the maximal function are controlled by those of the terminal height:

```math
\int_{𝕋}\Bigl(\max_{0\le n\le N}\log|a_n(e(x))|^2\Bigr)^p\,dm(x)\le C_p\int_{𝕋}\bigl(\log|a_N(e(x))|^2\bigr)^p\,dm(x).
```

The source is the manuscript [The theory of NLFT: Part III, maximal bounds and a.e. convergence](strong%20Carleson/strong%20Carleson.tex) (research draft of 14 December 2026, with Section 13 restated in terms of $`a_{[s,t)}`$ on 19 December 2026). The Lean statements are in [`Challenge.lean`](Challenge.lean), and the proofs are in [`Solution.lean`](Solution.lean) and the library [`StrongCarleson/`](StrongCarleson). The library [`WeakCarleson/`](WeakCarleson) holds ten modules copied unchanged from the companion project [weak nonlinear Carleson](https://github.com/gubkinpavel/weak-nonlinear-carleson): Poisson kernels, dyadic cells, the Poisson chain and the continuous evolution.

## Formalized statements

| Manuscript | Lean (`Challenge.lean`) |
|---|---|
| Corollary 13.1 | `lineStrongMaximalEstimate`, with `lineTransfer_wellPosed` for the definition of the transfer |
| Remark 13.2, right endpoint fixed | `lineStrongMaximalEstimate_leftEndpoint` |
| Theorem 1.2, estimate (1.5), finite and infinite sequences | `strongMaximalEstimate` |
| Theorem 1.2, estimate (1.6), $`1\le p\lt\infty`$ | `momentMaximalEstimate` |
| Identity (1.4) | `integral_height_eq_entropy` |

All names are in the namespace `StrongCarleson`. `Solution.lean` proves the same six statements, and Comparator accepts the pair with the `con-ron`, `nanoda` and default Lean kernels. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. `Challenge.lean`, `Solution.lean`, `StrongCarleson/Defs.lean` and the theorem list of `comparator.json` are generated from `scripts/Statements.lean.in` by `scripts/generate-statements.py`. To change a statement, edit the template and rerun the script. `formalization.yaml` records the scope, the sources and the known divergences.

The statements use normalized Haar measure on the circle `UnitAddCircle`. The suprema in the infinite case of (1.5) and in Section 13 are integrated as functions with values in `ℝ≥0∞`. Corollaries 1.3 and 1.4, Theorem 1.5, Corollary 12.1 and Sections 4.2–4.4 of the manuscript are not formalized.

## Relation to the manuscript

### Corollary 13.1 and Remark 13.2

`lineTransfer F s t ξ` is `G_{[s,t)}(ξ)`. It is the value at `t` of the continuous solution of `G(u) = 1 + ∫_s^u X(F(v) e^{2iξv}) G(v) dv` on `[s,t]` (`IsScattering`, with the generator `scatGen`). The manuscript and the Lean code write `k` for `ξ`. `lineTransfer_wellPosed` shows that for `F` integrable on `[s,t]` this solution exists and is unique. `lineStrongMaximalEstimate` bounds `∫_ℝ sup_{t>s} log |a_{[s,t)}(ξ)|² dξ` by `C ∫_s^∞ |F|²` for every `s` and every `F ∈ L²(s,∞)`. This is Corollary 13.1 of the manuscript, which is stated for every left endpoint `s` and proved by translation to `s = 0`. `lineStrongMaximalEstimate_leftEndpoint` is the estimate of Remark 13.2 with the right endpoint `t` fixed and the supremum over `s < t`. The manuscript gives the constant `πC` with `C` of Theorem 1.2. In Challenge each continuous estimate has its own constant, and the bound with `πC` is proved in the library (`StrongCarleson/LineTransfer.lean`).

Conjecture 1.2 of Muscalu, Tao and Thiele (arXiv:math/0205139) states `‖sup_x (log |a(x,k)|)^{1/2}‖_{L²(dk)} ≤ C ‖F‖₂` for the solution normalized at `−∞`, where `a` is the upper left entry. Squared, this is `∫ sup_x log |a(x,k)| dk ≤ C² ‖F‖₂²`; their `k` is our `ξ`. The manuscript uses the spectral normalization of their equations (2)–(3), and `log |a|² = 2 log |a|`. If `F` vanishes on `(−∞,s)`, then `G_{[r,t)} = G_{[s,t)}` for `r ≤ s`, so `a(t,ξ) = a_{[s,t)}(ξ)` for `t > s` and `a(t,ξ) = 1` for `t ≤ s`. For such `F`, `lineStrongMaximalEstimate` at this `s` is the conjecture. Normalization at `−∞` for general `F ∈ L²(ℝ)` is not covered, as in the manuscript. A human check of this comparison is still pending (`blueprint/review-checklist.md`).

The proof follows Section 13. Dyadic meshes turn the equation into the products of Theorem 1.2 (`Mesh*`), and Fatou's lemma and monotone convergence give the half-line estimate for solutions (`HalfLine`, `Line`). `LineTransfer` expresses it through `lineTransfer`. The mesh solutions preserve `J = diag(1, −1)`, hence so do their limits, and every transfer lies in `SU(1,1)` (`signJ_of_isEvolution`). For `F♮(u) = −F(−u)` the transfer satisfies `G_{[s,t)}(ξ) = G♮_{[−t,−s)}(−ξ)⁻¹`, so `|a_{[s,t)}(ξ)| = |a♮_{[−t,−s)}(−ξ)|` (`norm_lineTransfer_reflect`). This gives the estimate with the right endpoint fixed.

### Theorem 1.2

`nlft α n ζ` is the ordered product (1.2), `height α n x = log |a_n(e(x))|²`, `maxHeight α N x` is its maximum over `0 ≤ n ≤ N`, and `entropy α N = ∑_{j<N} −log(1 − |α_j|²)`. Identity (1.4), `∫ H_n dm = E_{[0,n)}`, is stated separately because Theorem 1.2 uses `E_1 = E`. The finite case of (1.5) allows `N = 0`, where it is trivial. The infinite case is stated in `ℝ≥0∞` without the hypothesis of finite entropy, because it is trivial when the entropy is infinite. In (1.6) the exponent `p` is real and `C_p` depends only on `p`.

### Proof of Theorem 1.2

The proof follows Sections 2–11 of the manuscript and treats all `1 ≤ p < ∞` at once. The expanded proofs with explicit constants are in `blueprint/` (in Russian), and the gaps and changes found along the way are in `blueprint/gaps.md`. The modules below are in `StrongCarleson/`.

- Section 2, hyperbolic geometry of the disk: `HypDefs`, `Hyperbolic`, `HyperbolicDist`, `HyperbolicRr`, `SchwarzPick`.
- Section 3, products and identity (1.4): `Product`, `ProductMatrix`, `ProductAnalytic`, `CircleBridge`.
- Section 4, entropy functions, the mismatch and the embedding `Υ` into `ℓ²` (Lemmas 4.1, 4.7, 4.8): `Entropy`, `EntropyHarmonic`, `Mismatch*`, `Embedding*`, `HilbertSplit`, `IsometryExtend`.
- Section 5, Poisson integrals, the Poisson chain, the Harnack inequality, the maximum principle and the maximal bounds (Lemmas 5.1–5.3): `PoissonCircle*`, `Chain*`, `Dyadic*`, `HarnackBall`, `MaxPrinciple`, `HLMaximal*`, `Maximal*`.
- Section 6, packing (Lemmas 6.2–6.4 and 6.6): `FourierVec*`, `Packing*`, `Selection*`, `PackingFailures*`.
- Sections 7 and 8, propagation and displacement (Lemmas 7.1, 7.2 and 8.1): `Propagation`, `Motion`, `Displacement*`.
- Sections 9 and 10, small heights (Propositions 9.1 and 9.2, Lemmas 10.1 and 10.2): `TreeGreedy`, `TreeCount`, `StoppedDefs`, `Recursion*`, `SmallHeights*`, `CoarseCount*`, `NarrowCount*`.
- Section 11, large heights (Proposition 11.1, Lemmas 11.2 and 11.3) and the assembly of Section 11.5: `Grouping*`, `Tail*`, `TailBound`, `Assembly`, `MainTheorem*`.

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

The manuscript was written by AI, and its results were obtained by Sergey Denisov through interaction with AI models.

The formalization was generated by AI agents in Claude Code from the manuscript, the plan and the project instructions supplied by the human author. Claude Fable 5.2 wrote the blueprint in `blueprint/`, the Lean library, `Challenge.lean`, `Solution.lean` and the metadata. Claude Opus 5.5 prepared the repository and this README, restated Section 13 of the manuscript in terms of `a_{[s,t)}` at the request of the human author, and formalized the new statements. No human mathematical review of the statements in `Challenge.lean` is recorded yet. The checklist for it is `blueprint/review-checklist.md`.

## Human authors

Pavel Gubkin and Sergey Denisov.
