# API: принцип максимума и неравенство Гарнака (F3), (F4), (5.4)

Модули `StrongCarleson/MaxPrinciple.lean` (импорт `Mathlib`) и `StrongCarleson/HarnackBall.lean`
(импорт `StrongCarleson.SchwarzPick`). Пространство имён `StrongCarleson`. В сигнатурах
`HarmonicAt`, `HarmonicOnNhd` — `InnerProductSpace.HarmonicAt`, `InnerProductSpace.HarmonicOnNhd`
(`open InnerProductSpace`), `ball`, `closedBall`, `sphere` — из `Metric`, `conj` — `starRingEnd ℂ`.
Все функции — `ℂ → ℝ`. Все теоремы зависят только от `propext`, `Classical.choice`, `Quot.sound`.

## `StrongCarleson/MaxPrinciple.lean` — принцип максимума (F3)

```lean
theorem eq_of_le_of_circleAverage_eq {f : ℂ → ℝ} {c : ℂ} {R M : ℝ}
    (hf : ContinuousOn f (sphere c |R|)) (hle : ∀ z ∈ sphere c |R|, f z ≤ M)
    (havg : Real.circleAverage f c R = M) (θ : ℝ) : f (circleMap c R θ) = M
```
Непрерывная на окружности функция, ограниченная сверху своим средним по окружности, равна ему в каждой точке окружности.

```lean
theorem harmonic_le_of_frontier_le {Ω : Set ℂ} {h : ℂ → ℝ} {c : ℝ} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hh : HarmonicOnNhd h (closure Ω))
    (hfr : ∀ z ∈ frontier Ω, h z ≤ c) : ∀ z ∈ Ω, h z ≤ c
```
Принцип максимума (F3) с произвольной границей `c`: `h ≤ c` на `frontier Ω` влечёт `h ≤ c` в `Ω`.

```lean
theorem harmonic_nonpos_of_frontier_nonpos {Ω : Set ℂ} {h : ℂ → ℝ} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hh : HarmonicOnNhd h (closure Ω))
    (hfr : ∀ z ∈ frontier Ω, h z ≤ 0) : ∀ z ∈ Ω, h z ≤ 0
```
Принцип максимума (F3) в форме рукописи: неположительность на границе влечёт неположительность внутри.

## `StrongCarleson/HarnackBall.lean` — Гарнак в круге и на гиперболическом шаре

### Композиция с аналитическим отображением

```lean
theorem harmonicAt_comp_analyticAt {h : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ} (hh : HarmonicAt h (f z))
    (hf : AnalyticAt ℂ f z) : HarmonicAt (h ∘ f) z
```
Композиция вещественной гармонической функции с аналитическим отображением гармонична (в Mathlib такой леммы нет).

### Евклидов Гарнак (F4)

```lean
theorem harnack_closedBall {h : ℂ → ℝ} {c z : ℂ} {R : ℝ}
    (hh : HarmonicOnNhd h (closedBall c R)) (hpos : ∀ ζ ∈ sphere c R, 0 ≤ h ζ)
    (hz : ‖z - c‖ < R) : h z ≤ (R + ‖z - c‖) / (R - ‖z - c‖) * h c
```
Неравенство Гарнака (F4) в круге `closedBall c R` (верхняя оценка); неотрицательность нужна только на окружности, `0 < R` следует из `hz`.

### Гиперболический шар — евклидов круг

```lean
def hypCenter (c : ℂ) (t : ℝ) : ℂ := ((1 - t ^ 2) / (1 - t ^ 2 * ‖c‖ ^ 2)) • c
```
Евклидов центр псевдогиперболического круга `{ξ : pdist ξ c ≤ t}`.

```lean
def hypRadius (c : ℂ) (t : ℝ) : ℝ := t * (1 - ‖c‖ ^ 2) / (1 - t ^ 2 * ‖c‖ ^ 2)
```
Евклидов радиус псевдогиперболического круга `{ξ : pdist ξ c ≤ t}`.

```lean
theorem one_sub_sq_mul_norm_sq_pos {c : ℂ} {t : ℝ} (hc : ‖c‖ < 1) (ht0 : 0 ≤ t) (ht : t < 1) :
    0 < 1 - t ^ 2 * ‖c‖ ^ 2
```
Знаменатель `1 - t²‖c‖²` положителен.

```lean
theorem norm_sub_sq_sub_mul_eq {c : ℂ} {t : ℝ} (hD : 1 - t ^ 2 * ‖c‖ ^ 2 ≠ 0) (ξ : ℂ) :
    ‖ξ - c‖ ^ 2 - t ^ 2 * ‖1 - conj c * ξ‖ ^ 2 =
      (1 - t ^ 2 * ‖c‖ ^ 2) * (‖ξ - hypCenter c t‖ ^ 2 - hypRadius c t ^ 2)
```
Уравнение круга Аполлония (тождество для всех `ξ`).

```lean
theorem hypRadius_nonneg {c : ℂ} {t : ℝ} (hc : ‖c‖ < 1) (ht0 : 0 ≤ t) (ht : t < 1) :
    0 ≤ hypRadius c t
```
`hypRadius c t ≥ 0`.

```lean
theorem pdist_le_iff_mem_closedBall {c ξ : ℂ} {t : ℝ} (hc : ‖c‖ < 1) (hξ : ‖ξ‖ < 1)
    (ht0 : 0 ≤ t) (ht : t < 1) :
    pdist ξ c ≤ t ↔ ξ ∈ closedBall (hypCenter c t) (hypRadius c t)
```
Псевдогиперболический круг радиуса `t` с центром `c` — евклидов круг `closedBall (hypCenter c t) (hypRadius c t)`.

```lean
theorem closedBall_hyp_subset_ball {c : ℂ} {t : ℝ} (hc : ‖c‖ < 1) (ht0 : 0 ≤ t) (ht : t < 1) :
    closedBall (hypCenter c t) (hypRadius c t) ⊆ ball 0 1
```
Этот евклидов круг лежит в открытом единичном круге.

```lean
theorem tanh_nonneg_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ Real.tanh ρ
```
`tanh ρ ≥ 0` при `ρ ≥ 0`.

```lean
theorem hdist_le_iff_pdist_le {c ξ : ℂ} {ρ : ℝ} (hc : ‖c‖ < 1) (hξ : ‖ξ‖ < 1) :
    hdist ξ c ≤ ρ ↔ pdist ξ c ≤ Real.tanh ρ
```
В открытом круге `β(ξ,c) ≤ ρ ⇔ pdist ξ c ≤ tanh ρ` (без условия на знак `ρ`).

```lean
theorem hypBall_eq_closedBall {c : ℂ} {ρ : ℝ} (hc : ‖c‖ < 1) (hρ : 0 ≤ ρ) :
    {ξ : ℂ | ‖ξ‖ < 1 ∧ hdist ξ c ≤ ρ} =
      closedBall (hypCenter c (Real.tanh ρ)) (hypRadius c (Real.tanh ρ))
```
Замкнутый гиперболический шар радиуса `ρ` с центром `c` равен евклидову кругу с центром `hypCenter c (tanh ρ)` и радиусом `hypRadius c (tanh ρ)`.

### Гарнак на гиперболическом шаре (5.4)

```lean
def harnackConst (ϱ : ℝ) : ℝ := 2 * Real.cosh (ϱ + 2) * Real.cosh ϱ / Real.sinh 2
```
Константа `𝖧_ϱ = 2 cosh(ϱ+2) cosh ϱ / sinh 2` из (5.4).

```lean
theorem harnackConst_pos (ϱ : ℝ) : 0 < harnackConst ϱ
```
`𝖧_ϱ > 0`.

```lean
theorem tanh_add_two_sub_tanh (ϱ : ℝ) :
    Real.tanh (ϱ + 2) - Real.tanh ϱ = Real.sinh 2 / (Real.cosh (ϱ + 2) * Real.cosh ϱ)
```
`tanh(ϱ+2) − tanh ϱ = sinh 2 / (cosh(ϱ+2) cosh ϱ)`.

```lean
theorem harnack_factor_le {ϱ s : ℝ} (hs : s ≤ Real.tanh ϱ) :
    (Real.tanh (ϱ + 2) + s) / (Real.tanh (ϱ + 2) - s) ≤ harnackConst ϱ
```
Множитель Гарнака круга радиуса `tanh(ϱ+2)` на расстоянии `s ≤ tanh ϱ` от центра не превосходит `𝖧_ϱ`.

```lean
theorem harnack_hypBall {h : ℂ → ℝ} {c z : ℂ} {ϱ : ℝ} (hc : ‖c‖ < 1) (hϱ : 0 ≤ ϱ)
    (hh : HarmonicOnNhd h {ξ : ℂ | ‖ξ‖ < 1 ∧ hdist ξ c ≤ ϱ + 2})
    (hpos : ∀ ξ ∈ {ξ : ℂ | ‖ξ‖ < 1 ∧ hdist ξ c ≤ ϱ + 2}, 0 ≤ h ξ)
    (hz : ‖z‖ < 1) (hzc : hdist z c ≤ ϱ) : h z ≤ harnackConst ϱ * h c
```
Неравенство (5.4): `h` гармонична в окрестности каждой точки замкнутого гиперболического шара `{β(ξ,c) ≤ ϱ+2}` и неотрицательна на нём; тогда `h z ≤ 𝖧_ϱ · h c` при `β(z,c) ≤ ϱ`. Гипотезы только на шаре.

```lean
theorem harnack_hypBall_of_harmonicOnNhd_ball {h : ℂ → ℝ} {c z : ℂ} {ϱ : ℝ} (hc : ‖c‖ < 1)
    (hϱ : 0 ≤ ϱ) (hh : HarmonicOnNhd h (ball 0 1))
    (hpos : ∀ ξ : ℂ, ‖ξ‖ < 1 → hdist ξ c ≤ ϱ + 2 → 0 ≤ h ξ)
    (hz : ‖z‖ < 1) (hzc : hdist z c ≤ ϱ) : h z ≤ harnackConst ϱ * h c
```
Следствие (5.4) для функции, гармоничной в открытом единичном круге и неотрицательной на гиперболическом шаре `{β(ξ,c) ≤ ϱ+2}`.

## Замечания

- (5.4) доказано путём рукописи (путь 2 задания): композиция с автоморфизмом `mob c` и (F4) в
  круге `closedBall 0 (tanh (ϱ+2))`. Гармоничность композиции — `harmonicAt_comp_analyticAt`
  (локально `h = Re F`, `F` аналитична, по `HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`).
  Описание шара как евклидова круга (`hypBall_eq_closedBall`) в этом доказательстве не
  используется; оно дано как самостоятельный факт.
- Отличие от рукописи: там `h` непрерывна на замкнутом шаре и гармонична внутри; здесь `h`
  гармонична в окрестности каждой точки замкнутого шара (`HarmonicOnNhd`), как в задании и в
  `blueprint/s05.md`. Аналогично принцип максимума требует гармоничности в окрестности
  `closure Ω`, а не непрерывности на замыкании и гармоничности внутри.
- В рукописи `ϱ > 0`; здесь `0 ≤ ϱ`. Гипотеза `hϱ` в `harnack_hypBall` формально избыточна
  (следует из `hzc` и `hdist_nonneg`), оставлена по формулировке задания.
- Нижняя оценка Гарнака `(R − |z−c|)/(R + |z−c|) · h c ≤ h z` не формализована (не требовалась).
