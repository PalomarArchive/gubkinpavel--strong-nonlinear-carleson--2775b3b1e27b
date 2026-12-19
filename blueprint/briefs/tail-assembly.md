# Задание: раздел 11, подсчёт рождений и предложение 11.1

Рукопись: `strong Carleson/strong Carleson.tex`, разделы 11.2–11.4 (строки 1759–1835). Блупринт:
`blueprint/s11.md`. Интерфейсы `TailBound` (`MaximalDefs.lean`), `NarrowCount`, `ArcWeakType`,
`CappedTree`, `BranchLists`, `Separated`, `narrowK` (`CountDefs.lean`) — **не менять**.
Зависимости (API в `blueprint/api/`): `Grouping.md` (алгоритм `grpRep`, `grpPrev`, `grpPar`,
`grpBirth` и свойства (G0)–(G6); постановка — `blueprint/briefs/grouping.md`), `Tail.md`
(`rare_growth`, оценка (11.6), `grouping_step`, `capTree`, лемма о первой дуге и предельный
переход; постановка — `blueprint/briefs/tail-analytic.md`), `TreeGreedy.md`
(`lintegral_card_filter_arc`, `lintegral_card_filter_mem`), `Dyadic.md`, `Maximal.md` (если там
есть инвариантность `gfun`, `Gfun` относительно `truncCoeff`; иначе докажи сам),
`StrongCarleson/ProductAnalytic.lean` (`truncCoeff`, `maxHeight_truncCoeff`, …),
`MainTheorem.md` (`Ep`). Файлы: `StrongCarleson/TailBirths*.lean`, `StrongCarleson/TailBound.lean`.

## Итог

```lean
theorem tailBound_of {p δ C₀ C C₅ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC₀ : 0 < C₀)
    (hC : 0 < C) (hN : NarrowCount p δ C₀ C) (hC₅ : 0 < C₅) (h5 : ArcWeakType C₅) :
    ∃ σs K₁ C' : ℝ, 1 ≤ σs ∧ 0 < K₁ ∧ TailBound p δ σs K₁ C'
```

## План (проверен)

Константы: `C₉`, `C₇` из `grouping_step`; `C₈ = 4 C₅ e^{2ϱ₀}`; `C₁₁` такое, что при `σ ≥ 1`,
`θ = e^{-10 C₇ σ}`, `k = narrowK C₀ σ θ`: `(1+σ²)^{2p+3} + (k/θ)^{p+1} ≤ e^{C₁₁ σ}`;
`K₁ = C₁₁ + 10 C₉ + 3`; `σ_* > K₁`, `σ_* ≥ 1` и `2 C₈ e^{(1+δ-10)σ} ≤ 1/2` при `σ ≥ σ_*`.

Фиксируем `α` (`∀ j, ‖α j‖ < 1`; переход от `∀ j < N` — через `truncCoeff`), `σ ≥ σ_*`,
`𝖫 = 10σ`, `θ = e^{-C₇ 𝖫}`, `n₁`, `𝒯 = capTree α N δ σ n₁`, `ht Q b = dH (fwd α b Q.center)`,
алгоритм группировки с параметрами `N, ht, σ, 𝖫, θ`.

1. **Лемма 11.3.** `P i j W := ∀ Q ∈ 𝒯, Q ≤ W → ht Q i ≤ ht Q j + C₉ 𝖫`. Условия (G6):
   антимонотонность и рефлексивность очевидны; шаг — из `grouping_step` (если `W ∉ 𝒯`,
   `P i j W` верно пусто по замкнутости `𝒯`; непокрытый на входе `r` имеет
   `ht W r ≤ σ + 2ϱ₀` по (G1) и (11.6), в корне все высоты нулевые; для `r` с `P r j W`:
   `ht W r ≤ ht W j + C₉𝖫 ≤ (1 + C₉)𝖫 + 2ϱ₀`). Итог: `grpRep Q i = some j → P i j Q`.
2. **Рождения.** `𝔅 = {(j, I) | I ∈ 𝒯, j ∈ grpBirth I}` (конечно). Корневые (`grpPar I j = none`):
   списки `𝓛 x = {(b, Q) ∈ 𝔅_корн | x ∈ Q.set}` — `BranchLists N n₁`, `Separated θ` ((G4)),
   `σ ≤ ht Q b` ((G3)); `NarrowCount`:
   `∑_{корн} Q.len ≤ C σ^{-p} e^{C₁₁ σ} Ep p α N`.
   Дети: у каждого рождения-ребёнка `(b, Q) ∈ 𝔅` есть родитель `(j, I) ∈ 𝔅`, `Q ≤ I`,
   `𝖫 < ht Q j` ((G5), (G3)); на ветви у `(j, I)` не более двух детей ((G5), по одному с
   каждой стороны), поэтому
   `∑_{дети (j,I)} Q.len ≤ 2 mT (⋃ {Q ∈ 𝒯 | Q ≤ I ∧ 𝖫 ≤ ht Q j}) ≤ 2 C₈ e^{(1+δ)σ - 𝖫} I.len ≤ I.len/2`
   (`rare_growth` с `t = 𝖫`; `ht I j ≤ σ + 2ϱ₀` по (11.6), так как `j` не покрыт на входе в
   `I`). Значит `∑_{𝔅} = ∑_{корн} + ∑_{дети} ≤ ∑_{корн} + (1/2)∑_{𝔅}`, то есть
   `∑_{𝔅} I.len ≤ 2 ∑_{корн} Q.len` (11.9).
3. **Хвост (11.10).** Если `Q ∈ 𝒯`, `i ≤ N`, `K₁σ < ht Q i`, то `i` покрыт ((G1)),
   `grpRep Q i = some j`, рождение `(j, I) ∈ 𝔅`, `Q ≤ I`, и по п. 1
   `ht Q j > (K₁ - 10C₉)σ =: t`. Поэтому
   `mT (⋃ {Q ∈ 𝒯 | ∃ i ≤ N, K₁σ < ht Q i}) ≤ ∑_{𝔅} C₈ e^{(1+δ)σ - t} I.len
     ≤ 2 C₈ C e^{(2 - K₁ + 10C₉ + C₁₁)σ} σ^{-p} Ep ≤ C' e^{-σ} Ep/σ^p`.
4. **Предел по глубине** (лемма из `Tail.md`): `K₁σ < σ²` при `σ ≥ σ_* > K₁`; получаем
   `TailBound p δ σ_* K₁ C'`.

Сделай всё без `sorry`. Формулировки интерфейсов менять нельзя. В конце запиши
`blueprint/api/TailBound.md` и дай отчёт по правилам `blueprint/AGENT-BRIEF.md`. Если шаг не
проходит — остановись и опиши проблему; гипотез не добавлять.
