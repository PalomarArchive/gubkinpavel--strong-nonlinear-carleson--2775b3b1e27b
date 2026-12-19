# Задание: лемма 6.6 (упаковка неудач)

Рукопись: `strong Carleson/strong Carleson.tex`, раздел 6.4 (строки 1256–1309). Блупринт: `blueprint/s06.md`
(конец). Интерфейс `PackingFailures ϱ C` (и `Xi`, `band`, `dRho`, `BranchLists`, `Separated`) —
в `StrongCarleson/CountDefs.lean`, **не менять**. Зависимости (API в `blueprint/api/`):
`SelectionMartingale.md` (`selection_caseI`), `Packing.md` (`Ucut`, `famV`, `fV`, `tV`, `gV`,
`packingTriple_fV`, (6.2) для срезки, `gV (Ucut …) 0 = ∫_B height`), `Mismatch.md`
(`poissonInt_Umis`, `norm_Umis_sq`, `norm_Umis_sq_circle`), `PoissonCircle.md`
(`poissonInt_le_exp_mul` — Гарнак (5.2), `poissonMeasure`, `poissonMeasure_le_exp_smul`,
`norm_poissonInt_le`, `poissonInt_poissonInt_mul_circ`, степенные средние), `Chain.md`
(`chainMeasure_chainDir_chainEnd` — обращение (5.10), `chainPt_eq_mul_circ`,
`measurable_chainPt_chainFiltration`), `Dyadic.md` ((5.5): `Arc.exp_neg_mul_len_le`,
`Arc.norm_sub_center_le_of_hdist_le`; `sinh_hdist_le`), `TreeGreedy.md` (измеримость и интегралы
функций, постоянных на дугах). Файлы: `StrongCarleson/PackingFailures*.lean`.

## Итог

```lean
theorem packingFailures {ϱ : ℝ} (hϱ : rho0 ≤ ϱ) : ∃ C : ℝ, 0 < C ∧ PackingFailures ϱ C
```

## План (проверен; `K = 4`, `d = dRho ϱ ≥ 1`, `Ξ = Xi ϱ q T ≥ 64`)

`Bd = band α N ϱ q T` (измеримо), `V₀ = Ucut α N Bd`, тройка `(fV, tV, gV)`;
`𝒟♭_j z := tV j z − fV j z = ‖poissonInt (Bd.indicator (Umis α N j ∘ circ)) z‖²`;
`gV z ≤ Ξ² q` (на `Bd` `height ≤ Ξ² q`).

1. Свидетель. Если `¬Passes α N ϱ q j J`, есть `ξ` с `‖ξ‖ < 1`, `hdist ξ J.center ≤ ϱ + 2`,
   `q < Dmis α N j ξ`. Если ещё `Gfun α N J.center ≤ T`, то
   `‖poissonInt (Bd.indicator (Umis α N j ∘ circ)) ξ‖ ≥ √q/2` (6.9): `Umis ξ = P[Umis ∘ circ](ξ)`,
   `‖Umis ξ‖ > √q`; вклад `{height < q/64}` по норме `≤ P[1·√g](ξ) ≤ √q/8`; на
   `{height > Ξ² q}`: `√g ≤ g^{3/4}(Ξ² q)^{-1/4}`, вклад
   `≤ P[g^{3/4}](ξ)/(Ξ^{1/2} q^{1/4}) ≤ e^{2(ϱ+2)} Gfun(z_J)^{3/4}/(Ξ^{1/2} q^{1/4}) ≤ √q/8`
   (Гарнак `poissonInt_le_exp_mul`, определение `Xi`).
2. Наблюдение. `n = J.gen`, `nstar = n₁ + d`, цепь `chainMeasure (nstar + 1)`,
   `r = 1 − 2^{−(n+d)}`. Существует `c_ϱ > 0` (только от `ϱ`): для измеримого `A ⊆ J.set`
   `ENNReal.ofReal (c_ϱ/Ξ) * mT A ≤ chainMeasure (nstar+1)
     {θ | chainEnd (nstar+1) θ ∈ A ∧ q/16 ≤ 𝒟♭_j (chainPt (nstar+1) (n+d) θ)}`.
   Доказательство: (5.5) `1 − ‖ξ‖ ≥ e^{−2(ϱ+2)} J.len`; `1 − r = 2^{−d} J.len ≤ (1 − ‖ξ‖)/2`,
   значит `‖ξ/r‖ < 1`, `1 − ‖ξ/r‖ ≥ (1 − ‖ξ‖)/2`. `ψ(w) = ‖P[V_j](r w)‖`,
   `V_j = Bd.indicator (Umis α N j ∘ circ)`; `w ↦ P[V_j](r w)` — интеграл Пуассона своих
   граничных значений (полугруппа), поэтому `√q/2 ≤ ψ(ξ/r) ≤ ∫ ψ(circ y) dω_{ξ/r}(y)`;
   `ψ ≤ Ξ√q`; множество `𝖮 = {y | √q/4 ≤ ψ(circ y)}` имеет `ω_{ξ/r}(𝖮) ≥ 1/(4Ξ)`.
   Полюсы `ξ/r` и `r·circ x` (`x ∈ J.set`) на ограниченном гиперболическом расстоянии
   (`sinh_hdist_le`; глубины `≥ e^{−2(ϱ+2)} J.len/2` и `2^{−d} J.len`; евклидово расстояние
   `≤ C_ϱ J.len`), Гарнак для мер: `ω_{r x} ≥ 4c_ϱ ω_{ξ/r}`, значит `ω_{r x}(𝖮) ≥ c_ϱ/Ξ`.
   Обращение (5.10): `μ{Y_{n+d} ∈ 𝖮 ∧ X ∈ A} = ∫_A ω_{r x}(𝖮) dm(x)`, а `Y_{n+d} ∈ 𝖮` означает
   `𝒟♭_j(Z_{n+d}) ≥ q/16`.
3. Отбор. Кандидаты `cand i θ = {j ≤ N | q/16 ≤ tV j (Z_i) − fV j (Z_i)}`, `i ≤ nstar`
   (измеримы относительно `chainFiltration i`: непрерывность `tV`, `fV` в круге). Гипотеза (I)
   с `κ = q/32`: `e^{−k} gV ≤ e^{−k} Ξ² q ≤ q/32` при `k ≥ 4(1 + log Ξ)`. Списки
   `𝓛'(x) = {(j, J.gen) | (j, J) ∈ 𝓛 x}` (инъективно: `J = arcOf J.gen x`), `d = dRho ϱ`,
   `η = c_ϱ/Ξ`; гипотеза наблюдения — из шага 2, применённого к каждой дуге поколения `ν`
   (множество `{x ∈ J.set | (j, J) ∈ 𝓛 x}` измеримо: `𝓛` постоянна на дугах поколения `n₁`).
   `selection_caseI`: `η ∫ #𝓛 ≤ gV 0/κ = 32 q^{−1} ∫_{Bd} height`. Итог с `C = 32/c_ϱ`.

Сделай всё без `sorry`. Формулировку интерфейса менять нельзя. В конце запиши
`blueprint/api/PackingFailures.md` и дай отчёт по правилам `blueprint/AGENT-BRIEF.md`. Если
шаг не проходит — остановись и опиши проблему; гипотез не добавлять.
