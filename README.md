# The strong nonlinear Carleson conjecture

This is a Lean 4 formalization of the following theorem, the strong $`L^2`$ maximal estimate for the $`SU(1,1)`$ nonlinear Fourier transform on the real line.

For $`c\in ℂ`$ put $`X(c)=\begin{pmatrix}0&c\\ \bar c&0\end{pmatrix}`$. Let $`F\in L^2(ℝ)`$ and $`r\in ℝ`$, and let $`G(t,\xi)`$, $`t\in ℝ`$, be the evolution normalized at $`r`$:

```math
\partial_t G(t,\xi)=X\bigl(F(t)e^{2i\xi t}\bigr)G(t,\xi),\qquad G(r,\xi)=\mathrm{Id}.
```

Let $`a(t,\xi)`$ be its upper left entry. Then there is an absolute constant $`C`$ such that for every $`F\in L^2(ℝ)`$ and every $`r\in ℝ`$

```math
\int_{ℝ}\sup_{t\in ℝ}\log|a(t,\xi)|\,d\xi\le C\|F\|_{L^2(ℝ)}^2 .
```

This is Theorem 1.1 of the manuscript. For $`t\ge r`$ the matrix $`G(t,\xi)`$ is the transfer $`G_{[r,t)}(\xi)`$ over the interval $`[r,t)`$, and for $`t\le r`$ it is the inverse of $`G_{[t,r)}(\xi)`$, which has an upper left entry of the same modulus. So the estimate controls the supremum over all truncation intervals with one endpoint at $`r`$.

[Conjecture 1.2 of Muscalu, Tao and Thiele](https://arxiv.org/abs/math/0205139) is the same estimate, in the form $`\|\sup_t\sqrt{\log|a(t,\xi)|}\|_{L^2(d\xi)}\le C^{1/2}\|F\|_{L^2}`$, for the evolution normalized by $`G(-\infty,\xi)=\mathrm{Id}`$. If the support of $`F`$ is bounded on the left and $`r`$ lies to the left of it, the two normalizations coincide, and Theorem 1.1 proves the conjecture for such $`F`$. The constant does not depend on the support. Normalization at $`-\infty`$ for general $`F\in L^2(ℝ)`$ requires a separate construction of the evolution, which is not part of the manuscript or of the formalization. Neither covers the supremum over intervals in which both endpoints move.

The formalization also covers the discrete estimate on the integers, from which the continuous one is derived. Let $`\alpha=(\alpha_k)_{k\in ℤ}`$ with $`\alpha_k\in 𝔻`$, $`\rho_k=(1-|\alpha_k|^2)^{1/2}`$ and $`\mathcal E_I=-2\sum_{k\in I}\log\rho_k`$. For integers $`s\le t`$ and $`|z|=1`$ let

```math
G_{[s,t)}(z)=\prod_{k=s}^{t-1}{}^{\leftarrow}\rho_k^{-1}\begin{pmatrix}1&-\alpha_kz^{k+1}\\ -\bar\alpha_kz^{-k-1}&1\end{pmatrix},
```

with larger indices on the left. Let $`G_n=G_{[0,n)}`$ for $`n\ge0`$, $`G_n=G_{[n,0)}^{-1}`$ for $`n<0`$, and let $`a_n`$ be the upper left entry of $`G_n`$. With $`m`$ the normalized Lebesgue measure on $`𝕋=ℝ/ℤ`$ and $`e(x)=e^{2\pi i x}`$, Theorem 1.2 states that for all $`M,N\ge0`$ and $`\alpha`$ supported in $`[-M,N)`$

```math
\int_{𝕋}\max_{-M\le n\le N}\log|a_n(e(x))|\,dm(x)\le C\,\mathcal E ,
```

that the same holds with $`\sup_{n\in ℤ}`$ for every sequence of finite energy, and that for $`1\le p\lt\infty`$

```math
\int_{𝕋}\Bigl(\max_{-M\le n\le N}\log|a_n(e(x))|\Bigr)^p\,dm(x)\le C_p\int_{𝕋}\Bigl(\bigl(\log|a_N(e(x))|\bigr)^p+\bigl(\log|a_{-M}(e(x))|\bigr)^p\Bigr)\,dm(x).
```

The source is the manuscript [The strong nonlinear Carleson conjecture holds](strong%20Carleson/strong%20Carleson.tex) (research draft of 14 December 2026; on 19–20 December 2026 the parts of the draft that are not formalized were removed, Theorems 1.1 and 1.2 were restated for the evolution normalized at an interior point, and the manuscript was rewritten in the notation of the companion paper on the weak estimate). The Lean statements are in [`Challenge.lean`](Challenge.lean), and the proofs are in [`Solution.lean`](Solution.lean) and the library [`StrongCarleson/`](StrongCarleson). The library [`WeakCarleson/`](WeakCarleson) holds ten modules copied unchanged from the companion project [weak nonlinear Carleson](https://github.com/gubkinpavel/weak-nonlinear-carleson): Poisson kernels, dyadic cells, the Poisson chain and the continuous evolution.

## Formalized statements

| Manuscript | Lean (`Challenge.lean`) |
|---|---|
| Theorem 1.1, estimate (1.2) | `lineMaximalEstimate`, with `lineEvolution_wellPosed` for the definition of the evolution |
| Theorem 1.2, estimate (1.6), finite and infinite sequences | `latticeMaximalEstimate` |
| Theorem 1.2, estimate (1.7), $`1\le p\lt\infty`$ | `latticeMomentEstimate` |
| Identity (1.5) | `integral_log_oscProd` |

All names are in the namespace `StrongCarleson`. `Solution.lean` proves the same five statements, and Comparator accepts the pair with the `con-ron`, `nanoda` and default Lean kernels. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. `Challenge.lean`, `Solution.lean`, `StrongCarleson/Defs.lean` and the theorem list of `comparator.json` are generated from `scripts/Statements.lean.in` by `scripts/generate-statements.py`. To change a statement, edit the template and rerun the script. `formalization.yaml` records the scope, the sources and the known divergences.

The statements use normalized Haar measure on the circle `UnitAddCircle`. The suprema in Theorem 1.1 and in the infinite case of (1.6) are integrated as functions with values in `ℝ≥0∞`. In (1.6) for finite sequences the energy $`\mathcal E=\mathcal E_ℤ`$ is written as $`\mathcal E_{[-M,N)}`$, which is the same number since $`\alpha`$ vanishes outside $`[-M,N)`$. In Theorem 1.1 the constant is quantified separately instead of being $`\pi`$ times the constant of Theorem 1.2.

The core of the proof, Sections 3–11 of the manuscript, is formalized for the one-sided products with the heights $`\log|a_{[0,n)}|^2`$, in an equivalent convention for the factors; [`StrongCarleson/LatticeBridge.lean`](StrongCarleson/LatticeBridge.lean) relates it to the product above, including the reflection lemma for negative indices (Lemma 11.5). The mesh approximation of Section 12 is formalized with the phase frozen at the left endpoint of each cell; the manuscript freezes it at the right endpoint. Both give the same estimates.

The earlier draft also contained the weak-type bound, the $`L^2`$ Carleson–Hunt inequality, almost everywhere convergence of Schur approximants and orthogonal polynomials, and divergence for symmetric truncations. These consequences are not formalized and were removed from the manuscript.

## AI statement

The manuscript was written by AI, and its results were obtained through interaction with AI models.

The formalization was generated by AI agents in Claude Code from the manuscript, the plan and the project instructions supplied by the human author. Claude Fable 5.2 wrote the blueprint in `blueprint/`, the Lean library, `Challenge.lean`, `Solution.lean` and the metadata. Claude Opus 5.5 restated the theorems after the revision of the manuscript and wrote the modules `OneSidedDefs`, `LatticeBridge`, `Lattice` and `LineNormalized`.

## Human authors

Pavel Gubkin and Sergey Denisov.
