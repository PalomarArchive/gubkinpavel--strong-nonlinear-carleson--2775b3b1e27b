# API: раздел 11, аналитическая часть (`StrongCarleson.Tail*`)

Функция `𝖯_j` ((11.3), (11.4)), лемма 11.2, оценка (11.6), шаг леммы 11.3 и деревья
предложения 11.1. Пространство имён `StrongCarleson`. Четыре модуля:

| Модуль | Файл | Импорт | Содержание |
|---|---|---|---|
| `StrongCarleson.TailPfun` | `StrongCarleson/TailPfun.lean` | `MismatchBounds` | `Pfun`, (11.3), (11.4), формула Пуассона |
| `StrongCarleson.TailRareGrowth` | `StrongCarleson/TailRareGrowth.lean` | `TailPfun`, `CountDefs`, `SchwarzPick`, `HyperbolicRr`, `DyadicHyperbolic` | Шварц–Пик для `u_j`, (11.6), лемма 11.2 |
| `StrongCarleson.TailGroupingStep` | `StrongCarleson/TailGroupingStep.lean` | `TailRareGrowth`, `Propagation`, `Motion`, `DyadicGeometry` | константы `C₉`, `C₁₀`, `C₇`; шаг леммы 11.3 |
| `StrongCarleson.TailTree` | `StrongCarleson/TailTree.lean` | `TailRareGrowth`, `MainTheoremHeights`, `DyadicGeometry` | `capTree`, первая дуга, предел по глубине |

`TailGroupingStep` и `TailTree` друг от друга не зависят.

Соглашения.

- `α : ℕ → ℂ` неявный. У теорем с пометкой **[hα]** первый явный аргумент —
  `(hα : ∀ j, ‖α j‖ < 1)` (переменная секции); вызов: `Pfun_le hα N j hz`. В `TailTree`
  неявными переменными секции являются также `{N : ℕ} {δ σ : ℝ} {n₁ : ℕ}`.
- Гипотеза на коэффициенты — `∀ j, ‖α j‖ < 1` (все `j`), а в `TailBound` стоит
  `∀ j < N, ‖α j‖ < 1`: переход — через `truncCoeff` (`ProductAnalytic.lean`:
  `norm_truncCoeff_lt_one`, `maxHeight_truncCoeff`, `height_truncCoeff`).
- `closedBall`, `ball` — `Metric.*`; `HarmonicOnNhd`, `HarmonicAt` — `InnerProductSpace.*`.
- Все теоремы зависят только от `propext`, `Classical.choice`, `Quot.sound`.

Отличия от задания (формулировки B, D, E сохранены):

- гармоничность, положительность, непрерывность, формула Пуассона и верхняя оценка
  `𝖯_j ≤ 4e^{d(u_j)}` доказаны при всех `j` (гипотеза `j ≤ N` не нужна; при `j ≥ N`
  `𝖯_j = 1`); `j ≤ N` стоит только в `exp_neg_Dmis`, `Pfun_eq_exp`, `exp_sub_le_Pfun`;
- в (11.6) гипотеза `0 ≤ σ` не нужна и опущена;
- в `rare_growth` гипотезы `hδ`, `hσ`, `hI` и в `exists_mem_capTree_of_lt_maxHeight` гипотеза
  `hK₁` сохранены в сигнатуре, но в доказательстве не используются;
- константы шага леммы 11.3 явные: `C₉ = 4 + ϱ₀`, `C₁₀ = 2(1 + C₉) + ϱ₀ + 1`,
  `C₇ = 2C₁₀ + 2`; в оценке `‖z_Q − z_W‖ ≤ A y` взято `A = 1 + π` (а не `A₀ = 2 + 3π`
  рукописи), так как сравниваются центры вложенных дуг.

## `TailPfun`

```lean
def Pfun (α : ℕ → ℂ) (N j : ℕ) (z : ℂ) : ℝ :=
  (1 - ‖fwd α j z * bwd α N j z‖ ^ 2) / ‖1 + fwd α j z * bwd α N j z‖ ^ 2
```
Функция `𝖯_j = (1 − |u_j s_j|²)/|1 + u_j s_j|²` из (11.3).

```lean
theorem re_one_sub_div_one_add (q : ℂ) :
    ((1 - q) / (1 + q)).re = (1 - ‖q‖ ^ 2) / ‖1 + q‖ ^ 2
```
`Re((1 − q)/(1 + q)) = (1 − |q|²)/|1 + q|²` при всех `q`.

```lean
theorem Pfun_eq_re (α : ℕ → ℂ) (N j : ℕ) (z : ℂ) :
    Pfun α N j z =
      ((1 - fwd α j z * bwd α N j z) / (1 + fwd α j z * bwd α N j z)).re
```
Первое равенство (11.3) (без гипотез).

```lean
theorem Pfun_of_le {N j : ℕ} (h : N ≤ j) (z : ℂ) : Pfun α N j z = 1
```
`𝖯_j = 1` при `j ≥ N`.

```lean
theorem exp_neg_dH {q : ℂ} (hq : ‖q‖ < 1) : Real.exp (-dH q) = 1 - ‖q‖ ^ 2
theorem exp_dH {q : ℂ} (hq : ‖q‖ < 1) : Real.exp (dH q) = (1 - ‖q‖ ^ 2)⁻¹
```
`e^{−d(q)} = 1 − |q|²`, `e^{d(q)} = 1/(1 − |q|²)`.

```lean
theorem norm_fwd_mul_bwd_lt_one (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖fwd α j z * bwd α N j z‖ < 1
```
**[hα]** `|u_j s_j| < 1` в замкнутом круге.

```lean
theorem Pfun_pos (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 < Pfun α N j z
```
**[hα]** `𝖯_j > 0` в замкнутом круге.

```lean
theorem harmonicAt_Pfun (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : HarmonicAt (Pfun α N j) z
theorem harmonicOnNhd_Pfun (N j : ℕ) : HarmonicOnNhd (Pfun α N j) (closedBall 0 1)
```
**[hα]** (11.3): `𝖯_j` гармонична в окрестности замкнутого круга.

```lean
theorem continuousOn_Pfun (N j : ℕ) : ContinuousOn (Pfun α N j) (closedBall 0 1)
theorem continuous_Pfun_circ (N j : ℕ) :
    Continuous fun x : UnitAddCircle => Pfun α N j (circ x)
theorem Pfun_circ_nonneg (N j : ℕ) (x : UnitAddCircle) : 0 ≤ Pfun α N j (circ x)
```
**[hα]** Непрерывность на замкнутом круге; граничная функция непрерывна и неотрицательна.

```lean
theorem poissonInt_Pfun (N j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    poissonInt (fun x => Pfun α N j (circ x)) z = Pfun α N j z
```
**[hα]** `𝖯_j` — интеграл Пуассона своих граничных значений.

```lean
theorem exp_neg_Dmis {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Real.exp (-Dmis α N j z) = (1 - ‖fwd α j z‖ ^ 2) * (1 - ‖bwd α N j z‖ ^ 2) /
      ‖1 + fwd α j z * bwd α N j z‖ ^ 2
```
**[hα]** `e^{−𝒟_j} = (1 − |u_j|²)(1 − |s_j|²)/|1 + u_j s_j|²`.

```lean
theorem Pfun_eq_exp {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Pfun α N j z = (Real.exp (dH (fwd α j z)) + Real.exp (dH (bwd α N j z)) - 1) *
      Real.exp (-Dmis α N j z)
```
**[hα]** Последнее равенство (11.3).

```lean
theorem exp_sub_le_Pfun {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Real.exp (dH (fwd α j z) - Dmis α N j z) ≤ Pfun α N j z
theorem Pfun_le (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Pfun α N j z ≤ 4 * Real.exp (dH (fwd α j z))
```
**[hα]** (11.4): нижняя и верхняя оценки.

## `TailRareGrowth`

```lean
theorem differentiableOn_fwd (j : ℕ) : DifferentiableOn ℂ (fwd α j) (ball 0 1)
theorem mapsTo_fwd (j : ℕ) : Set.MapsTo (fwd α j) (ball 0 1) (ball 0 1)
theorem hdist_fwd_le (j : ℕ) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    hdist (fwd α j z) (fwd α j w) ≤ hdist z w
```
**[hα]** `u_j` — аналитическое отображение круга в себя; Шварц–Пик: `β(u_j(z), u_j(w)) ≤ β(z, w)`.

```lean
theorem dH_fwd_center_le_of_parent (b : ℕ) {Q : Arc} (hQ : 1 ≤ Q.gen) {σ : ℝ}
    (h : dH (fwd α b Q.parent.center) < σ) : dH (fwd α b Q.center) ≤ σ + 2 * rho0
```
**[hα]** Оценка (11.6).

```lean
theorem dH_fwd_root_center (α : ℕ → ℂ) (b : ℕ) : dH (fwd α b Arc.root.center) = 0
```
В корне все прямые отклики равны нулю (без гипотез).

```lean
theorem CappedTree.Dmis_le {N : ℕ} {δ σ : ℝ} {𝒯 : Finset Arc} (hT : CappedTree α N δ σ 𝒯)
    {j : ℕ} (hj : j ≤ N) {Q : Arc} (hQ : Q ∈ 𝒯) : Dmis α N j Q.center ≤ δ * σ
```
**[hα]** На дереве (10.1) `𝒟_j(z_Q) ≤ 𝖦(z_Q) ≤ δσ`. Вызов: `hT.Dmis_le hα hj hQ`.

```lean
theorem rare_growth {N : ℕ} {C₅ : ℝ} (hC : 0 < C₅) (h5 : ArcWeakType C₅) {δ σ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) {𝒯 : Finset Arc} (hT : CappedTree α N δ σ 𝒯) {j : ℕ}
    (hj : j ≤ N) {I : Arc} (hI : I ∈ 𝒯) (hjI : dH (fwd α j I.center) ≤ σ + 2 * rho0) (t : ℝ) :
    mT (⋃ Q ∈ {Q : Arc | Q ∈ 𝒯 ∧ Q ≤ I ∧ t ≤ dH (fwd α j Q.center)}, Q.set) ≤
      ENNReal.ofReal (4 * C₅ * Real.exp (2 * rho0) * Real.exp ((1 + δ) * σ - t) * I.len)
```
**[hα]** Лемма 11.2 с `C₈ = 4C₅e^{2ϱ₀}`; `t` — любое вещественное.

## `TailGroupingStep`

```lean
def groupC9 : ℝ := 4 + rho0
def groupC10 : ℝ := 2 * (1 + groupC9) + rho0 + 1
def groupC7 : ℝ := 2 * groupC10 + 2
theorem groupC9_pos : 0 < groupC9
theorem groupC10_pos : 0 < groupC10
theorem groupC7_pos : 0 < groupC7
```
Константы `C₉`, `C₁₀`, `C₇` леммы 11.3 (в этом порядке) и их положительность.

```lean
theorem two_mul_error_le_groupC9 {δ σ : ℝ} (hδ1 : δ ≤ 1) (hσ : 1 ≤ σ) :
    2 * (2 * rr (10 * σ + 2 * rho0) + (1 + 4 * rr (δ * σ))) ≤ groupC9 * (10 * σ)
theorem fwd_height_le_groupC10 {σ : ℝ} (hσ : 1 ≤ σ) :
    (1 + groupC9) * (10 * σ) + 2 * rho0 ≤ groupC10 * (10 * σ)
theorem bwd_height_le_groupC10 {δ σ : ℝ} (hδ1 : δ ≤ 1) (hσ : 1 ≤ σ) :
    2 * ((1 + groupC9) * (10 * σ) + 2 * rho0) + 2 * (δ * σ) ≤ groupC10 * (10 * σ)
theorem two_mul_theta_le {σ : ℝ} (hσ : 1 ≤ σ) :
    2 * Real.exp (-groupC7 * (10 * σ)) ≤ Real.exp (-(groupC10 * (10 * σ))) / 2
theorem propagation_error_le_one {σ : ℝ} (hσ : 1 ≤ σ) {y d : ℝ} (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hdy : d * y ≤ Real.exp (-groupC7 * (10 * σ))) :
    2 * Real.sqrt 2 * (1 + Real.pi) * d * y * Real.sqrt (groupC10 * (10 * σ)) *
      Real.exp (groupC10 * (10 * σ)) ≤ 1
```
Числовые условия на константы: выбор `C₉`; выбор `C₁₀` для прямых и обратных высот;
`2θ ≤ e^{−H}/2`; `2√2·A·θ·√H·e^H ≤ 1` (`H = C₁₀𝖫`, `A = 1 + π`, `θ = e^{−C₇𝖫}`).

```lean
theorem Arc.one_sub_norm_center_sq_le (W : Arc) : 1 - ‖W.center‖ ^ 2 ≤ 2 * W.len
theorem Arc.norm_center_sub_center_le' {Q W : Arc} (h : Q ≤ W) :
    ‖Q.center - W.center‖ ≤ (1 + Real.pi) * (1 - ‖W.center‖)
theorem Arc.len_le_of_abs_sub_le {W : Arc} {i j : ℕ} (hne : i ≠ j) {θ : ℝ}
    (hij : |(i : ℝ) - j| ≤ θ * 2 ^ W.gen) : W.len ≤ θ ∧ |(i : ℝ) - j| * W.len ≤ θ
```
Геометрия пары `(Q, W)`: `1 − |z_W|² ≤ 2|W|`; `|z_Q − z_W| ≤ (1 + π)(1 − |z_W|)`; для разных
разрезов с `|i − j| ≤ θΛ_W`: `|W| ≤ θ` и `|i − j||W| ≤ θ`.

```lean
theorem le_add_of_rr_le {a s r : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (h : rr a ≤ rr s + r) : a ≤ s + 2 * r
```
Из `𝔯(a) ≤ 𝔯(s) + r` следует `a ≤ s + 2r`.

```lean
theorem dH_bwd_le_two_mul {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    dH (bwd α N j z) ≤ 2 * dH (fwd α j z) + 2 * Dmis α N j z
```
**[hα]** Следствие (4.16): `d(s_j) ≤ 2d(u_j) + 2𝒟_j`.

```lean
theorem dH_fwd_le_of_hdist_le {i j : ℕ} {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) {S E : ℝ}
    (hE : 0 ≤ E) (hi : dH (fwd α i w) ≤ S) (hj : dH (fwd α j w) ≤ S)
    (hx : hdist (fwd α i z) (fwd α i w) ≤ hdist (fwd α j z) (fwd α j w) + E) :
    dH (fwd α i z) ≤ dH (fwd α j z) + 2 * (2 * rr S + E)
```
**[hα]** Неравенство треугольника в двух разрезах: из `𝘅_i ≤ 𝘅_j + E` и высот `≤ S` в точке `w`
следует `d(u_i(z)) ≤ d(u_j(z)) + 2(2𝔯(S) + E)`.

```lean
theorem hdist_fwd_le_add_one {σ : ℝ} (hσ : 1 ≤ σ) {W Q : Arc} (hQW : Q ≤ W) {a b : ℕ}
    (hab : a ≤ b) (hlen : W.len ≤ Real.exp (-groupC7 * (10 * σ)))
    (hd : ((b : ℝ) - a) * W.len ≤ Real.exp (-groupC7 * (10 * σ)))
    (hu : ∀ r, a ≤ r → r < b → dH (fwd α (r + 1) W.center) ≤ groupC10 * (10 * σ)) :
    hdist (fwd α b Q.center) (fwd α b W.center) ≤
      hdist (fwd α a Q.center) (fwd α a W.center) + 1
theorem hdist_bwd_le_add_one {N : ℕ} {σ : ℝ} (hσ : 1 ≤ σ) {W Q : Arc} (hQW : Q ≤ W)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) (hlen : W.len ≤ Real.exp (-groupC7 * (10 * σ)))
    (hd : ((b : ℝ) - a) * W.len ≤ Real.exp (-groupC7 * (10 * σ)))
    (hs : ∀ r, a ≤ r → r < b → dH (bwd α N (r + 1) W.center) ≤ groupC10 * (10 * σ)) :
    hdist (bwd α N a Q.center) (bwd α N a W.center) ≤
      hdist (bwd α N b Q.center) (bwd α N b W.center) + 1
```
**[hα]** Лемма 7.1 с погрешностью не больше единицы при выбранном `C₇`: `𝘅_b ≤ 𝘅_a + 1`,
`𝘆_a ≤ 𝘆_b + 1`.

```lean
theorem hdist_fwd_le_add_error {N : ℕ} {δ σ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hσ : 1 ≤ σ)
    {𝒯 : Finset Arc} (hT : CappedTree α N δ σ 𝒯) {W : Arc} (hW : W ∈ 𝒯) {i j : ℕ}
    (hi : i ≤ N) (hj : j ≤ N) (hne : i ≠ j)
    (hij : |(i : ℝ) - j| ≤ Real.exp (-groupC7 * (10 * σ)) * 2 ^ W.gen)
    (hr : ∀ r, min i j ≤ r → r ≤ max i j →
      dH (fwd α r W.center) ≤ (1 + groupC9) * (10 * σ) + 2 * rho0)
    {Q : Arc} (hQ : Q ∈ 𝒯) (hQW : Q ≤ W) :
    hdist (fwd α i Q.center) (fwd α i W.center) ≤
      hdist (fwd α j Q.center) (fwd α j W.center) + (1 + 4 * rr (δ * σ))
```
**[hα]** Оценка распространения из доказательства леммы 11.3: `𝘅_i ≤ 𝘅_j + 1 + 4𝔯(δσ)`.

```lean
theorem grouping_step_explicit {N : ℕ} {δ σ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hσ : 1 ≤ σ)
    {𝒯 : Finset Arc} (hT : CappedTree α N δ σ 𝒯) {W : Arc} (hW : W ∈ 𝒯) {i j : ℕ}
    (hi : i ≤ N) (hj : j ≤ N)
    (hij : |(i : ℝ) - j| ≤ Real.exp (-groupC7 * (10 * σ)) * 2 ^ W.gen)
    (hiW : dH (fwd α i W.center) ≤ 10 * σ + 2 * rho0)
    (hjW : dH (fwd α j W.center) ≤ 10 * σ + 2 * rho0)
    (hr : ∀ r, min i j ≤ r → r ≤ max i j →
      dH (fwd α r W.center) ≤ (1 + groupC9) * (10 * σ) + 2 * rho0)
    {Q : Arc} (hQ : Q ∈ 𝒯) (hQW : Q ≤ W) :
    dH (fwd α i Q.center) ≤ dH (fwd α j Q.center) + groupC9 * (10 * σ)
```
**[hα]** Шаг леммы 11.3 с явными константами `C₉ = groupC9`, `C₇ = groupC7`.

```lean
theorem grouping_step : ∃ C₉ : ℝ, 0 < C₉ ∧ ∃ C₇ : ℝ, 0 < C₇ ∧
    ∀ (α : ℕ → ℂ) (N : ℕ), (∀ j, ‖α j‖ < 1) → ∀ δ σ : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ σ →
    ∀ 𝒯 : Finset Arc, CappedTree α N δ σ 𝒯 → ∀ W ∈ 𝒯, ∀ i j : ℕ, i ≤ N → j ≤ N →
      |(i : ℝ) - j| ≤ Real.exp (-C₇ * (10 * σ)) * 2 ^ W.gen →
      dH (fwd α i W.center) ≤ 10 * σ + 2 * rho0 →
      dH (fwd α j W.center) ≤ 10 * σ + 2 * rho0 →
      (∀ r, min i j ≤ r → r ≤ max i j →
        dH (fwd α r W.center) ≤ (1 + C₉) * (10 * σ) + 2 * rho0) →
      ∀ Q ∈ 𝒯, Q ≤ W → dH (fwd α i Q.center) ≤ dH (fwd α j Q.center) + C₉ * (10 * σ)
```
Шаг леммы 11.3 в форме задания (свидетели — `groupC9`, `groupC7`; если дальше нужны свойства
констант, удобнее `grouping_step_explicit`).

## `TailTree`

```lean
def capTree (α : ℕ → ℂ) (N : ℕ) (δ σ : ℝ) (n₁ : ℕ) : Finset Arc :=
  (arcsUpTo n₁).filter fun J =>
    (∀ K : Arc, J ≤ K → Gfun α N K.center ≤ δ * σ ∧ gfun α N K.center ≤ σ ^ 2) ∧
      ∀ M : Arc, J ≤ M → M ≠ J → ∀ i ≤ N, dH (fwd α i M.center) < σ ^ 2
```
Дуги поколения `≤ n₁`, у которых на самой дуге и всех предках выполнены ограничения (10.1), а
на строгих предках все прямые высоты меньше `σ²` (разрешимость — классическая).

```lean
theorem mem_capTree {J : Arc} : J ∈ capTree α N δ σ n₁ ↔ J.gen ≤ n₁ ∧
    (∀ K : Arc, J ≤ K → Gfun α N K.center ≤ δ * σ ∧ gfun α N K.center ≤ σ ^ 2) ∧
      ∀ M : Arc, J ≤ M → M ≠ J → ∀ i ≤ N, dH (fwd α i M.center) < σ ^ 2
theorem gen_le_of_mem_capTree {J : Arc} (hJ : J ∈ capTree α N δ σ n₁) : J.gen ≤ n₁
theorem capTree_mono {a b : ℕ} (h : a ≤ b) : capTree α N δ σ a ⊆ capTree α N δ σ b
theorem capTree_subset_succ (α : ℕ → ℂ) (N : ℕ) (δ σ : ℝ) (n₁ : ℕ) :
    capTree α N δ σ n₁ ⊆ capTree α N δ σ (n₁ + 1)
theorem cappedTree_capTree (α : ℕ → ℂ) (N : ℕ) (δ σ : ℝ) (n₁ : ℕ) :
    CappedTree α N δ σ (capTree α N δ σ n₁)
```
Принадлежность; поколение `≤ n₁`; монотонность по глубине; `capTree` — дерево (10.1)
(все пять утверждений без гипотез на `α`, `δ`, `σ`).

```lean
theorem tendsto_center_arcOf (x : UnitAddCircle) :
    Tendsto (fun m => (arcOf m x).center) atTop (𝓝 (circ x))
```
Центры дуг ветви точки `x` сходятся к `circ x`.

```lean
theorem continuousOn_dH_fwd (n : ℕ) :
    ContinuousOn (fun z => dH (fwd α n z)) (closedBall 0 1)
theorem tendsto_dH_fwd_center_arcOf (n : ℕ) (x : UnitAddCircle) :
    Tendsto (fun m => dH (fwd α n (arcOf m x).center)) atTop (𝓝 (dH (fwd α n (circ x))))
```
**[hα]** Прямые высоты непрерывны на замкнутом круге; вдоль ветви они сходятся к высоте в `x`.

```lean
theorem exists_mem_capTree_of_lt_maxHeight {K₁ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hK : K₁ * σ < σ ^ 2) (hK₁ : 0 ≤ K₁) {x : UnitAddCircle}
    (hG : dyadMax (Gfun α N) x ≤ ENNReal.ofReal (δ * σ))
    (hg : dyadMax (gfun α N) x ≤ ENNReal.ofReal (σ ^ 2)) (hx : K₁ * σ < maxHeight α N x) :
    ∃ n₁, ∃ Q ∈ capTree α N δ σ n₁, x ∈ Q.set ∧ ∃ i ≤ N, K₁ * σ < dH (fwd α i Q.center)
```
**[hα]** Первая дуга ветви, где какая-то прямая высота превышает `K₁σ`, лежит в `capTree`.

```lean
theorem measure_lt_maxHeight_le {K₁ B : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hK : K₁ * σ < σ ^ 2)
    (hK₁ : 0 ≤ K₁) (hB : 0 ≤ B)
    (h : ∀ n₁, mT (⋃ Q ∈ {Q : Arc | Q ∈ capTree α N δ σ n₁ ∧
      ∃ i ≤ N, K₁ * σ < dH (fwd α i Q.center)}, Q.set) ≤ ENNReal.ofReal B) :
    (mT {x | K₁ * σ < maxHeight α N x}).toReal ≤
      (mT {x | ENNReal.ofReal (δ * σ) < dyadMax (Gfun α N) x}).toReal +
        (mT {x | ENNReal.ofReal (σ ^ 2) < dyadMax (gfun α N) x}).toReal + B
```
**[hα]** Предел по глубине: равномерная по `n₁` оценка (11.10) на деревьях `capTree` даёт
неравенство (11.2) с `B` на месте последнего слагаемого.

## Чего здесь нет

Алгоритм (R1)–(R3), подсчёт рождений ((11.8), (11.9)), оценка (11.10) и само предложение 11.1
(`TailBound`) — комбинаторная часть раздела 11, в это задание не входила. Для неё отсюда
нужны: `rare_growth`, `dH_fwd_center_le_of_parent`, `dH_fwd_root_center`,
`grouping_step_explicit`, `cappedTree_capTree`, `measure_lt_maxHeight_le`.
