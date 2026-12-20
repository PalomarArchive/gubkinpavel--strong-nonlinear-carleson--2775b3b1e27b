# The strong nonlinear Carleson conjecture

This is a Lean 4 formalization of the following theorem, the strong $`L^2`$ maximal estimate for the $`SU(1,1)`$ nonlinear Fourier transform on the real line.

For $`c\in ℂ`$ put $`X(c)=\begin{pmatrix}0&c\\ \bar c&0\end{pmatrix}`$. For $`F\in L^2(ℝ)`$, a bounded interval $`[s,t)`$ and $`\xi\in ℝ`$, let $`G_{[s,t)}(\xi)`$ be the transfer over $`[s,t)`$, the value at $`t`$ of the solution of

```math
\partial_u G(u,\xi)=X\bigl(F(u)e^{2i\xi u}\bigr)G(u,\xi),\qquad G(s,\xi)=\mathrm{Id},
```

and let $`a_{[s,t)}(\xi)`$ be its upper left entry. Then there is an absolute constant $`C`$ such that for every $`F\in L^2(ℝ)`$

```math
\int_{ℝ}\sup_{s\lt t}\log|a_{[s,t)}(\xi)|\,d\xi\le C\|F\|_{L^2(ℝ)}^2 .
```

This is Theorem 1.1 of the manuscript. The supremum is over all bounded truncation intervals, as in the weak-type estimate of the companion project [weak nonlinear Carleson](https://github.com/gubkinpavel/weak-nonlinear-carleson).

[Conjecture 1.2 of Muscalu, Tao and Thiele](https://arxiv.org/abs/math/0205139) is the estimate $`\|\sup_t\sqrt{\log|a(t,\xi)|}\|_{L^2(d\xi)}\le C^{1/2}\|F\|_{L^2}`$ for the evolution $`G(t,\xi)`$ normalized by $`G(-\infty,\xi)=\mathrm{Id}`$, with upper left entry $`a(t,\xi)`$. If the support of $`F`$ is bounded on the left and $`s`$ lies to the left of it, then $`G(t,\xi)=G_{[s,t)}(\xi)`$ for $`t>s`$, so Theorem 1.1 proves the conjecture for such $`F`$. The constant does not depend on the support. Normalization at $`-\infty`$ for general $`F\in L^2(ℝ)`$ requires a separate construction of the evolution, which is not part of the manuscript or of the formalization.

The formalization also covers the discrete estimate on the integers, from which the continuous one is derived. Let $`\alpha=(\alpha_k)_{k\in ℤ}`$ with $`\alpha_k\in 𝔻`$, $`\rho_k=(1-|\alpha_k|^2)^{1/2}`$ and $`\mathcal E_I=-2\sum_{k\in I}\log\rho_k`$. For integers $`s\le t`$ and $`|z|=1`$ let

```math
G_{[s,t)}(z)=\prod_{k=s}^{t-1}{}^{\leftarrow}\rho_k^{-1}\begin{pmatrix}1&-\alpha_kz^{k+1}\\ -\bar\alpha_kz^{-k-1}&1\end{pmatrix},
```

with larger indices on the left, and let $`a_{[s,t)}`$ be its upper left entry. With $`m`$ the normalized Lebesgue measure on $`𝕋=ℝ/ℤ`$ and $`e(x)=e^{2\pi i x}`$, Theorem 1.2 states that for every such sequence with $`\mathcal E=\mathcal E_ℤ\lt\infty`$, whose support may be infinite in both directions,

```math
\int_{𝕋}\sup_{\substack{s,t\in ℤ\\ s\lt t}}\log|a_{[s,t)}(e(x))|\,dm(x)\le C\,\mathcal E .
```

The source is the manuscript [The strong nonlinear Carleson conjecture holds](strong%20Carleson/strong%20Carleson.tex) (research draft of 14 December 2026; on 19–20 December 2026 the parts of the draft that are not formalized were removed, Theorems 1.1 and 1.2 were restated for the evolution normalized at an interior point, the manuscript was rewritten in the notation of the companion paper on the weak estimate, the moment estimate was dropped from Theorem 1.2, and the proof was specialized to $`p=1`$, with the intermediate estimates stated for the energy $`\mathcal E`$, Theorem 1.2 was stated directly for sequences with infinite support, and both theorems were stated with the supremum over all truncation intervals). The Lean statements are in [`Challenge.lean`](Challenge.lean), and the proofs are in [`Solution.lean`](Solution.lean) and the library [`StrongCarleson/`](StrongCarleson). The library [`WeakCarleson/`](WeakCarleson) holds ten modules copied unchanged from the companion project [weak nonlinear Carleson](https://github.com/gubkinpavel/weak-nonlinear-carleson): Poisson kernels, dyadic cells, the Poisson chain and the continuous evolution.

## Formalized statements

| Manuscript | Lean (`Challenge.lean`) |
|---|---|
| Theorem 1.1, estimate (1.2) | `lineMaximalEstimate`, with `lineEvolution_wellPosed` for the definition of the transfers |
| Theorem 1.2, estimate (1.6) | `latticeMaximalEstimate` |

All names are in the namespace `StrongCarleson`. `Solution.lean` proves the same three statements, and Comparator accepts the pair with the `con-ron`, `nanoda` and default Lean kernels. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. `Challenge.lean`, `Solution.lean`, `StrongCarleson/Defs.lean` and the theorem list of `comparator.json` are generated from `scripts/Statements.lean.in` by `scripts/generate-statements.py`. To change a statement, edit the template and rerun the script. `formalization.yaml` records the scope, the sources and the known divergences.

The statements use normalized Haar measure on the circle `UnitAddCircle`. The suprema in Theorems 1.1 and 1.2 are integrated as functions with values in `ℝ≥0∞`. In Theorem 1.2 the energy is a sum in `ℝ≥0∞` too, so the hypothesis $`\mathcal E\lt\infty`$ is dropped: the estimate is trivial for infinite energy. In Theorem 1.1 the transfer $`G_{[s,t)}(\xi)`$ is `lineEvolution F s t ξ`, the value at $`t`$ of the solution on $`ℝ`$ with the value $`\mathrm{Id}`$ at $`s`$, and the constant is quantified separately instead of being $`\pi`$ times the constant of Theorem 1.2.

The core of the proof, Sections 3–11 of the manuscript, is formalized for the one-sided products with the heights $`\log|a_{[0,n)}|^2`$, in an equivalent convention for the factors; [`StrongCarleson/LatticeBridge.lean`](StrongCarleson/LatticeBridge.lean) relates it to the product above, including the reflection lemma for negative indices (Lemma 11.5). [`StrongCarleson/TwoParameter.lean`](StrongCarleson/TwoParameter.lean) passes from intervals with one endpoint at $`0`$ to all intervals by Lemma 11.6, $`|a(AB)|\le\max(|a(A)|,|a(B)|)^4`$ in $`SU(1,1)`$. The mesh approximation of Section 12 is formalized with the phase frozen at the left endpoint of each cell; the manuscript freezes it at the right endpoint. Both give the same estimates.

The earlier draft also contained the weak-type bound, the $`L^2`$ Carleson–Hunt inequality, almost everywhere convergence of Schur approximants and orthogonal polynomials, and divergence for symmetric truncations. These consequences are not formalized and were removed from the manuscript.

## AI statement

The results of the manuscript were obtained through interaction with AI models: Anthropic's Claude Opus and Claude Fable and OpenAI's GPT Sol and GPT Astra helped develop the proofs. The text of the manuscript was also written by AI. The arguments in the manuscript have not been verified by a human.

The formalization was generated by AI agents, Claude Code (Claude Fable 5.2 and Claude Opus 5.5), from the manuscript and the project instructions supplied by the human authors. The agents wrote the blueprint in `blueprint/`, the Lean library, `Challenge.lean`, `Solution.lean`, the metadata and this README.

## Human authors

Pavel Gubkin and Sergey Denisov.
