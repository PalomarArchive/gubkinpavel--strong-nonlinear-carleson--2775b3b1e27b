# API: раздел 11, подсчёт рождений и предложение 11.1 (`StrongCarleson.TailBirths*`, `StrongCarleson.TailBound`)

Лемма 11.3 (сборка), подсчёт представителей ((11.8), (11.9)), оценка (11.10) и предложение 11.1
(`TailBound`). Пространство имён `StrongCarleson`. Пять модулей:

| Модуль | Файл | Импорт | Содержание |
|---|---|---|---|
| `StrongCarleson.TailBirthsGrouping` | `StrongCarleson/TailBirthsGrouping.lean` (118 строк) | `Grouping`, `TailGroupingStep` | `fwdHt`, `tailTheta`, (11.6) для алгоритма, лемма 11.3 |
| `StrongCarleson.TailBirths` | `StrongCarleson/TailBirths.lean` (232) | `Grouping`, `TreeCount`, `CountDefs` | множества рождений, списки корневых рождений, дети, геометрическая прогрессия (без анализа) |
| `StrongCarleson.TailBirthsConst` | `StrongCarleson/TailBirthsConst.lean` (166) | `TailBirthsGrouping`, `CountDefs` | константы `C₁₁`, `K₁`, `σ_*` и числовые неравенства |
| `StrongCarleson.TailBirthsCount` | `StrongCarleson/TailBirthsCount.lean` (102) | `TailBirths`, `TailBirthsGrouping`, `TailRareGrowth`, `MainTheoremHeights` | (11.8), оценка детей, (11.9) |
| `StrongCarleson.TailBound` | `StrongCarleson/TailBound.lean` (167) | `TailBirthsCount`, `TailBirthsConst`, `TailTree`, `MaximalBounds` | (11.10), предложение 11.1 |

Для итога достаточно `public import StrongCarleson.TailBound`.

Соглашения.

- Параметры алгоритма: `ht = fwdHt α`, пороги `σ`, `𝖫 = 10 * σ`, `θ = tailTheta σ`
  (`= Real.exp (-groupC7 * (10 * σ))`, как в `grouping_step_explicit`).
- У теорем с пометкой **[hα]** первый явный аргумент — `(hα : ∀ j, ‖α j‖ < 1)` (переменная
  секции). `{α : ℕ → ℂ} {N : ℕ}` и вещественные параметры неявные.
- В `TailBirths.lean` действует `variable {N : ℕ} {ht : Arc → ℕ → ℝ} {σ L θ : ℝ} {𝒯 : Finset Arc}`
  (все неявные; `ht` — произвольная функция, `𝒯` — произвольное конечное множество дуг).
- Все теоремы зависят только от `propext`, `Classical.choice`, `Quot.sound`.

Константы (все явные):

- `C₉ = groupC9`, `C₇ = groupC7` (из `TailGroupingStep`), `C₈ = 4 * C₅ * Real.exp (2 * rho0)`;
- `C₁₁ = tailC11 p C₀ = 2(2p + 3) + (C₀(2 + 10C₇) + 1 + 10C₇)(p + 1) + 1`;
- `K₁ = tailK1 p C₀ = C₁₁ + 10C₉ + 3`;
- `σ_* = tailSigma p C₀ C₅ = max (K₁ + 1) (16 C₅ e^{2ϱ₀})`;
- константа в (11.2): `C' = 8 * C₅ * Real.exp (2 * rho0) * C` (`= 2 C₈ C`, `C` — константа леммы 10.2).

Отличия от брифа (итоговая формулировка `tailBound_of` совпадает с брифом дословно):

- условие на `σ_*` для детей взято в виде `16 C₅ e^{2ϱ₀} ≤ σ` (из него `2C₈e^{(1+δ)σ−10σ} ≤ 1/2`
  при `δ ≤ 1`, так как `σe^{−σ} ≤ 1`);
- сумма по детям сводится к сумме по родителям без выбора функции «родитель»: каждое некорневое
  рождение лежит в `grpChildrenOf … a` хотя бы для одного рождения `a` (единственность дуги рождения
  родителя на ветви не понадобилась);
- гипотеза `hp : 1 ≤ p` используется только для знаков показателей (`0 ≤ 2p + 3`, `0 ≤ p + 1`) и
  оценки `K₁ ≥ 3`.

## `TailBirthsGrouping`

```lean
def fwdHt (α : ℕ → ℂ) (Q : Arc) (b : ℕ) : ℝ := dH (fwd α b Q.center)
```
Прямая высота `d(u_b(z_Q))` — функция высот для алгоритма (`fwdHt α Q b` и
`dH (fwd α b Q.center)` равны по определению; переход — `change` / `unfold fwdHt`).

```lean
def tailTheta (σ : ℝ) : ℝ := Real.exp (-groupC7 * (10 * σ))
theorem tailTheta_pos (σ : ℝ) : 0 < tailTheta σ
theorem tailTheta_le_one {σ : ℝ} (hσ : 0 ≤ σ) : tailTheta σ ≤ 1
```
Параметр `θ = e^{−C₇𝖫}` из (11.1); `0 < θ ≤ 1`.

```lean
theorem fwdHt_le_of_grpPrev_eq_none (hσ : 0 ≤ σ) {Q : Arc} {r : ℕ} (hr : r ≤ N)
    (h : grpPrev N (fwdHt α) σ L θ Q r = none) : fwdHt α Q r ≤ σ + 2 * rho0
theorem fwdHt_le_of_mem_grpBirth (hσ : 0 ≤ σ) {I : Arc} {j : ℕ}
    (h : j ∈ grpBirth N (fwdHt α) σ L θ I) : fwdHt α I j ≤ σ + 2 * rho0
```
**[hα]** (11.6) для алгоритма: непокрытый на входе в `Q` разрез имеет высоту `≤ σ + 2ϱ₀` на `Q`
(в корне высоты нулевые); в частности, представитель на дуге рождения. `L`, `θ` произвольные.

```lean
theorem fwdHt_grouping_step (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hσ : 1 ≤ σ) {𝒯 : Finset Arc}
    (hT : CappedTree α N δ σ 𝒯) (W : Arc) (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N)
    (hij : |(i : ℝ) - j| ≤ tailTheta σ * 2 ^ W.gen)
    (hr : ∀ r, min i j ≤ r → r ≤ max i j →
      grpPrev N (fwdHt α) σ (10 * σ) (tailTheta σ) W r = none ∨
        ∀ Q ∈ 𝒯, Q ≤ W → fwdHt α Q r ≤ fwdHt α Q j + groupC9 * (10 * σ))
    (hjW : grpPrev N (fwdHt α) σ (10 * σ) (tailTheta σ) W j = none ∨ fwdHt α W j ≤ 10 * σ) :
    ∀ Q ∈ 𝒯, Q ≤ W → fwdHt α Q i ≤ fwdHt α Q j + groupC9 * (10 * σ)
```
**[hα]** Шаг индукции (G6) для леммы 11.3 (через `grouping_step_explicit`).

```lean
theorem fwdHt_le_of_grpRep (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hσ : 1 ≤ σ) {𝒯 : Finset Arc}
    (hT : CappedTree α N δ σ 𝒯) {W : Arc} {i j : ℕ}
    (h : grpRep N (fwdHt α) σ (10 * σ) (tailTheta σ) W i = some j) {Q : Arc} (hQ : Q ∈ 𝒯)
    (hQW : Q ≤ W) : fwdHt α Q i ≤ fwdHt α Q j + groupC9 * (10 * σ)
```
**[hα]** **Лемма 11.3**, оценка (11.7): если после обработки `W` разрез `i` приписан
представителю `j`, то `d(u_i(z_Q)) ≤ d(u_j(z_Q)) + C₉𝖫` для всех `Q ∈ 𝒯`, `Q ≤ W`.

## `TailBirths` (комбинаторика, произвольные `ht σ L θ 𝒯`)

```lean
def grpBirths (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (𝒯 : Finset Arc) : Finset (ℕ × Arc) :=
  𝒯.biUnion fun I => (grpBirth N ht σ L θ I).image fun j => (j, I)
theorem mem_grpBirths {p : ℕ × Arc} :
    p ∈ grpBirths N ht σ L θ 𝒯 ↔ p.2 ∈ 𝒯 ∧ p.1 ∈ grpBirth N ht σ L θ p.2
```
Множество рождений `𝔅 = {(j, I) | I ∈ 𝒯, j ∈ grpBirth I}`.

```lean
def grpRootBirths (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (𝒯 : Finset Arc) :
    Finset (ℕ × Arc) :=
  (grpBirths N ht σ L θ 𝒯).filter fun p => grpPar N ht σ L θ p.2 p.1 = none
theorem mem_grpRootBirths {p : ℕ × Arc} : p ∈ grpRootBirths N ht σ L θ 𝒯 ↔
    (p.2 ∈ 𝒯 ∧ p.1 ∈ grpBirth N ht σ L θ p.2) ∧ grpPar N ht σ L θ p.2 p.1 = none
```
Корневые рождения (правило (R1)).

```lean
def grpChildrenOf (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (𝒯 : Finset Arc) (a : ℕ × Arc) :
    Finset (ℕ × Arc) :=
  (grpBirths N ht σ L θ 𝒯).filter fun p => grpPar N ht σ L θ p.2 p.1 = some a.1 ∧ p.2 ≤ a.2
theorem mem_grpChildrenOf {a c : ℕ × Arc} : c ∈ grpChildrenOf N ht σ L θ 𝒯 a ↔
    (c.2 ∈ 𝒯 ∧ c.1 ∈ grpBirth N ht σ L θ c.2) ∧
      grpPar N ht σ L θ c.2 c.1 = some a.1 ∧ c.2 ≤ a.2
theorem grpChildrenOf_subset (a : ℕ × Arc) :
    grpChildrenOf N ht σ L θ 𝒯 a ⊆ grpBirths N ht σ L θ 𝒯
```
Дети рождения `a = (j, I)`: рождения `(b, Q)` с родителем `j` и `Q ≤ I` (разрешимость
классическая, `open Classical in`).

```lean
def grpRootList (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (𝒯 : Finset Arc) (x : UnitAddCircle) :
    Finset (ℕ × Arc) :=
  (grpRootBirths N ht σ L θ 𝒯).filter fun p => x ∈ p.2.set
theorem mem_grpRootList {x : UnitAddCircle} {p : ℕ × Arc} :
    p ∈ grpRootList N ht σ L θ 𝒯 x ↔ p ∈ grpRootBirths N ht σ L θ 𝒯 ∧ x ∈ p.2.set
```
Корневые рождения на дугах, содержащих `x` (разрешимость классическая).

```lean
theorem branchLists_grpRootList {n₁ : ℕ} (h𝒯 : ∀ J ∈ 𝒯, J.gen ≤ n₁) :
    BranchLists N n₁ (grpRootList N ht σ L θ 𝒯)
theorem separated_grpRootList : Separated θ (grpRootList N ht σ L θ 𝒯)
theorem lintegral_card_grpRootList :
    ∫⁻ x, ((grpRootList N ht σ L θ 𝒯 x).card : ℝ≥0∞) ∂mT =
      ∑ p ∈ grpRootBirths N ht σ L θ 𝒯, ENNReal.ofReal p.2.len
```
Списки корневых рождений — `BranchLists`, удовлетворяют (10.2) с `D = θ` (по (G4)); интеграл
счётчика равен сумме длин дуг корневых рождений.

```lean
theorem card_filter_grpChildrenOf_le (a : ℕ × Arc) (x : UnitAddCircle)
    [DecidablePred fun c : ℕ × Arc => x ∈ c.2.set] :
    ((grpChildrenOf N ht σ L θ 𝒯 a).filter fun c => x ∈ c.2.set).card ≤ 2
theorem sum_len_grpChildrenOf_le (a : ℕ × Arc) :
    ∑ c ∈ grpChildrenOf N ht σ L θ 𝒯 a, ENNReal.ofReal c.2.len ≤
      2 * mT (⋃ Q ∈ {Q : Arc | Q ∈ 𝒯 ∧ Q ≤ a.2 ∧ L ≤ ht Q a.1}, Q.set)
```
(G5) на ветви: у рождения не более двух детей на дугах через `x`; сумма длин детей `(j, I)` не
больше удвоенной меры объединения дуг `Q ∈ 𝒯`, `Q ≤ I`, `L ≤ ht Q j`.

```lean
theorem exists_mem_grpChildrenOf (hanc : ∀ J ∈ 𝒯, ∀ K : Arc, J ≤ K → K ∈ 𝒯) {c : ℕ × Arc}
    (hc : c ∈ grpBirths N ht σ L θ 𝒯) (hpar : grpPar N ht σ L θ c.2 c.1 ≠ none) :
    ∃ a ∈ grpBirths N ht σ L θ 𝒯, c ∈ grpChildrenOf N ht σ L θ 𝒯 a
```
Некорневое рождение — ребёнок некоторого рождения дерева (`𝒯` замкнуто относительно предков).

```lean
theorem sum_len_not_root_le (hanc : ∀ J ∈ 𝒯, ∀ K : Arc, J ≤ K → K ∈ 𝒯) :
    ∑ c ∈ (grpBirths N ht σ L θ 𝒯).filter (fun p => ¬grpPar N ht σ L θ p.2 p.1 = none),
        c.2.len ≤
      ∑ a ∈ grpBirths N ht σ L θ 𝒯, ∑ c ∈ grpChildrenOf N ht σ L θ 𝒯 a, c.2.len
theorem sum_len_grpBirths_le (hanc : ∀ J ∈ 𝒯, ∀ K : Arc, J ≤ K → K ∈ 𝒯)
    (hchild : ∀ a ∈ grpBirths N ht σ L θ 𝒯,
      ∑ c ∈ grpChildrenOf N ht σ L θ 𝒯 a, c.2.len ≤ a.2.len / 2) :
    ∑ a ∈ grpBirths N ht σ L θ 𝒯, a.2.len ≤
      2 * ∑ a ∈ grpRootBirths N ht σ L θ 𝒯, a.2.len
```
Геометрическая прогрессия (11.9): если дети каждого рождения `(j, I)` имеют суммарную длину
`≤ |I|/2`, то `∑_{𝔅} |I| ≤ 2 ∑_{корн} |Q|`.

## `TailBirthsConst`

```lean
def tailC11 (p C₀ : ℝ) : ℝ :=
  2 * (2 * p + 3) + (C₀ * (2 + 10 * groupC7) + 1 + 10 * groupC7) * (p + 1) + 1
def tailK1 (p C₀ : ℝ) : ℝ := tailC11 p C₀ + 10 * groupC9 + 3
def tailSigma (p C₀ C₅ : ℝ) : ℝ := max (tailK1 p C₀ + 1) (16 * C₅ * Real.exp (2 * rho0))
```
Константы `C_{11,p}`, `K₁`, `σ_*`.

```lean
theorem tailC11_nonneg {p C₀ : ℝ} (hp : 1 ≤ p) (hC₀ : 0 < C₀) : 0 ≤ tailC11 p C₀
theorem three_le_tailK1 {p C₀ : ℝ} (hp : 1 ≤ p) (hC₀ : 0 < C₀) : 3 ≤ tailK1 p C₀
theorem tailK1_lt_tailSigma (p C₀ C₅ : ℝ) : tailK1 p C₀ < tailSigma p C₀ C₅
theorem one_le_tailSigma {p C₀ : ℝ} (hp : 1 ≤ p) (hC₀ : 0 < C₀) (C₅ : ℝ) :
    1 ≤ tailSigma p C₀ C₅
```
`C₁₁ ≥ 0`, `K₁ ≥ 3`, `K₁ < σ_*`, `σ_* ≥ 1`.

```lean
theorem one_add_sq_le_exp {σ : ℝ} (hσ : 0 ≤ σ) : 1 + σ ^ 2 ≤ Real.exp (2 * σ)
theorem narrowK_tailTheta_le {C₀ σ : ℝ} (hC₀ : 0 < C₀) (hσ : 1 ≤ σ) :
    (narrowK C₀ σ (tailTheta σ) : ℝ) ≤ (C₀ * (2 + 10 * groupC7) + 1) * σ
theorem narrowK_div_tailTheta_le {C₀ σ : ℝ} (hC₀ : 0 < C₀) (hσ : 1 ≤ σ) :
    (narrowK C₀ σ (tailTheta σ) : ℝ) / tailTheta σ ≤
      Real.exp ((C₀ * (2 + 10 * groupC7) + 1 + 10 * groupC7) * σ)
```
Вспомогательные: `1 + σ² ≤ e^{2σ}`; `k ≲ σ`; `k/θ ≤ e^{Aσ}`.

```lean
theorem narrow_factor_le {p C₀ σ : ℝ} (hp : 1 ≤ p) (hC₀ : 0 < C₀) (hσ : 1 ≤ σ) :
    (1 + σ ^ 2) ^ (2 * p + 3) + (narrowK C₀ σ (tailTheta σ) / tailTheta σ) ^ (p + 1) ≤
      Real.exp (tailC11 p C₀ * σ)
```
Выбор `C₁₁` в (11.8): множитель леммы 10.2 при `θ = e^{−C₇𝖫}` не больше `e^{C₁₁σ}`.

```lean
theorem children_factor_le {δ σ C₅ : ℝ} (hδ1 : δ ≤ 1) (hC₅ : 0 < C₅) (hσ0 : 0 ≤ σ)
    (hσ : 16 * C₅ * Real.exp (2 * rho0) ≤ σ) :
    2 * (4 * C₅ * Real.exp (2 * rho0) * Real.exp ((1 + δ) * σ - 10 * σ)) ≤ 1 / 2
```
Выбор `σ_*` для детей: `2C₈e^{(1+δ)σ−10σ} ≤ 1/2`.

```lean
theorem tail_exponent_le {p C₀ δ σ : ℝ} (hδ1 : δ ≤ 1) (hσ0 : 0 ≤ σ) :
    Real.exp ((1 + δ) * σ - (tailK1 p C₀ * σ - groupC9 * (10 * σ))) *
      Real.exp (tailC11 p C₀ * σ) ≤ Real.exp (-σ)
```
Показатели в (11.10): `e^{(1+δ)σ−t}e^{C₁₁σ} ≤ e^{−σ}` при `t = (K₁ − 10C₉)σ`.

## `TailBirthsCount`

Действует `variable {α : ℕ → ℂ} {N : ℕ} {p δ σ C₀ C C₅ : ℝ} {𝒯 : Finset Arc}`.

```lean
theorem sum_len_grpRootBirths_le (hC : 0 ≤ C) (hN : NarrowCount p δ C₀ C) (hσ : 1 ≤ σ)
    (hT : CappedTree α N δ σ 𝒯) {n₁ : ℕ} (h𝒯 : ∀ J ∈ 𝒯, J.gen ≤ n₁) :
    ∑ a ∈ grpRootBirths N (fwdHt α) σ (10 * σ) (tailTheta σ) 𝒯, a.2.len ≤
      C * σ ^ (-p) * ((1 + σ ^ 2) ^ (2 * p + 3) +
        (narrowK C₀ σ (tailTheta σ) / tailTheta σ) ^ (p + 1)) * Ep p α N
```
**[hα]** (11.8) до выбора `C₁₁`: лемма 10.2 для списков корневых рождений.

```lean
theorem sum_len_grpChildrenOf_le_mul (hC₅ : 0 < C₅) (h5 : ArcWeakType C₅) (hδ : 0 < δ)
    (hσ : 0 < σ) (hT : CappedTree α N δ σ 𝒯) {L θ : ℝ} {a : ℕ × Arc}
    (ha : a ∈ grpBirths N (fwdHt α) σ L θ 𝒯) :
    ∑ c ∈ grpChildrenOf N (fwdHt α) σ L θ 𝒯 a, c.2.len ≤
      2 * (4 * C₅ * Real.exp (2 * rho0) * Real.exp ((1 + δ) * σ - L)) * a.2.len
```
**[hα]** Дети рождения `(j, I)`: суммарная длина `≤ 2C₈e^{(1+δ)σ−L}|I|` (лемма 11.2 с `t = L`;
`L`, `θ` произвольные).

```lean
theorem sum_len_grpBirths_le_of_narrowCount (hC : 0 ≤ C) (hN : NarrowCount p δ C₀ C)
    (hC₅ : 0 < C₅) (h5 : ArcWeakType C₅) (hδ : 0 < δ) (hσ : 1 ≤ σ)
    (hT : CappedTree α N δ σ 𝒯) {n₁ : ℕ} (h𝒯 : ∀ J ∈ 𝒯, J.gen ≤ n₁)
    (hsmall : 2 * (4 * C₅ * Real.exp (2 * rho0) * Real.exp ((1 + δ) * σ - 10 * σ)) ≤ 1 / 2) :
    ∑ a ∈ grpBirths N (fwdHt α) σ (10 * σ) (tailTheta σ) 𝒯, a.2.len ≤
      2 * (C * σ ^ (-p) * ((1 + σ ^ 2) ^ (2 * p + 3) +
        (narrowK C₀ σ (tailTheta σ) / tailTheta σ) ^ (p + 1)) * Ep p α N)
```
**[hα]** (11.9): суммарная длина всех рождений.

## `TailBound`

Действует `variable {α : ℕ → ℂ} {N : ℕ} {p δ σ C₀ C C₅ : ℝ} {𝒯 : Finset Arc}`.

```lean
theorem tail_set_subset (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hσ : 1 ≤ σ) (hT : CappedTree α N δ σ 𝒯)
    {K₁ : ℝ} (hK₁ : 1 ≤ K₁) :
    (⋃ Q ∈ {Q : Arc | Q ∈ 𝒯 ∧ ∃ i ≤ N, K₁ * σ < dH (fwd α i Q.center)}, Q.set) ⊆
      ⋃ a ∈ grpBirths N (fwdHt α) σ (10 * σ) (tailTheta σ) 𝒯,
        ⋃ Q ∈ {Q : Arc | Q ∈ 𝒯 ∧ Q ≤ a.2 ∧
          K₁ * σ - groupC9 * (10 * σ) ≤ dH (fwd α a.1 Q.center)}, Q.set
```
**[hα]** Покрытие из (11.10): дуга с высотой `> K₁σ` лежит в множестве леммы 11.2 для рождения
представителя этого разреза, `t = (K₁ − 10C₉)σ`.

```lean
theorem measure_tail_le_sum (hC₅ : 0 < C₅) (h5 : ArcWeakType C₅) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hσ : 1 ≤ σ) (hT : CappedTree α N δ σ 𝒯) {K₁ : ℝ} (hK₁ : 1 ≤ K₁) :
    mT (⋃ Q ∈ {Q : Arc | Q ∈ 𝒯 ∧ ∃ i ≤ N, K₁ * σ < dH (fwd α i Q.center)}, Q.set) ≤
      ENNReal.ofReal (4 * C₅ * Real.exp (2 * rho0) *
        Real.exp ((1 + δ) * σ - (K₁ * σ - groupC9 * (10 * σ))) *
          ∑ a ∈ grpBirths N (fwdHt α) σ (10 * σ) (tailTheta σ) 𝒯, a.2.len)
```
**[hα]** Первое неравенство (11.10) на произвольном дереве (10.1).

```lean
theorem measure_tail_capTree_le (hp : 1 ≤ p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC₀ : 0 < C₀)
    (hC : 0 < C) (hN : NarrowCount p δ C₀ C) (hC₅ : 0 < C₅) (h5 : ArcWeakType C₅)
    (hσ : tailSigma p C₀ C₅ ≤ σ) (n₁ : ℕ) :
    mT (⋃ Q ∈ {Q : Arc | Q ∈ capTree α N δ σ n₁ ∧
      ∃ i ≤ N, tailK1 p C₀ * σ < dH (fwd α i Q.center)}, Q.set) ≤
        ENNReal.ofReal (8 * C₅ * Real.exp (2 * rho0) * C * Real.exp (-σ) * Ep p α N / σ ^ p)
```
**[hα]** **(11.10)** на деревьях `capTree`, равномерно по глубине `n₁`.

```lean
theorem tailBound_of_norm_lt_one (hp : 1 ≤ p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC₀ : 0 < C₀)
    (hC : 0 < C) (hN : NarrowCount p δ C₀ C) (hC₅ : 0 < C₅) (h5 : ArcWeakType C₅)
    (hσ : tailSigma p C₀ C₅ ≤ σ) :
    (mT {x | tailK1 p C₀ * σ < maxHeight α N x}).toReal ≤
      (mT {x | ENNReal.ofReal (δ * σ) < dyadMax (Gfun α N) x}).toReal +
        (mT {x | ENNReal.ofReal (σ ^ 2) < dyadMax (gfun α N) x}).toReal +
          8 * C₅ * Real.exp (2 * rho0) * C * Real.exp (-σ) * Ep p α N / σ ^ p
```
**[hα]** Предложение 11.1 при `∀ j, ‖α j‖ < 1`, с явными константами.

```lean
theorem tailBound_of {p δ C₀ C C₅ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC₀ : 0 < C₀)
    (hC : 0 < C) (hN : NarrowCount p δ C₀ C) (hC₅ : 0 < C₅) (h5 : ArcWeakType C₅) :
    ∃ σs K₁ C' : ℝ, 1 ≤ σs ∧ 0 < K₁ ∧ TailBound p δ σs K₁ C'
```
**Предложение 11.1** в форме интерфейса `TailBound` (без гипотезы `hα` секции; переход от
`∀ j < N` — через `truncCoeff`). Свидетели: `tailSigma p C₀ C₅`, `tailK1 p C₀`,
`8 * C₅ * Real.exp (2 * rho0) * C`.
