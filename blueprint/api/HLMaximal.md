# API: максимальная функция Харди–Литлвуда на окружности

Модули `StrongCarleson.HLMaximal` (определение, базовые свойства, слабый тип) и
`StrongCarleson.HLMaximalLp` (ограниченность в `L^q`). Пункт (F8) рукописи, первые два
утверждения (слабый тип `(1,1)` и ограниченность в `L^q`, `q > 1`). Оценка интеграла Пуассона
через `HLmax` (F8c) сюда не входит.

Пространство имён `StrongCarleson`. Импорт: `StrongCarleson.HLMaximalLp` (тянет `HLMaximal` и
`Interfaces`). Мера `mT = AddCircle.haarAddCircle` на `UnitAddCircle`. Дуга — открытый шар
`Metric.ball y r` метрики окружности (длина окружности 1, поэтому `m(ball y r) = min 1 (2r)`).
В сигнатурах ниже `ball` означает `Metric.ball`, действует
`variable {φ ψ : UnitAddCircle → ℝ} {x y : UnitAddCircle} {r : ℝ} {c : ℝ≥0∞} {q : ℝ}`.

Измеримость `φ` нужна только в теоремах об `L^q`. Все остальные утверждения верны для
произвольной `φ : UnitAddCircle → ℝ`.

## `StrongCarleson/HLMaximal.lean`

Мера дуг.

```lean
theorem mT_eq_volume : mT = (volume : Measure UnitAddCircle)
theorem mT_ball (y : UnitAddCircle) (r : ℝ) :
    mT (ball y r) = ENNReal.ofReal (min 1 (2 * r))
theorem mT_ball_pos (y : UnitAddCircle) {r : ℝ} (hr : 0 < r) : 0 < mT (ball y r)
theorem mT_ball_ne_zero (y : UnitAddCircle) {r : ℝ} (hr : 0 < r) : mT (ball y r) ≠ 0
theorem mT_ball_ne_top (y : UnitAddCircle) (r : ℝ) : mT (ball y r) ≠ ∞
theorem mT_ball_mul_le (y : UnitAddCircle) {τ : ℝ} (hτ : 1 ≤ τ) (r : ℝ) :
    mT (ball y (τ * r)) ≤ ENNReal.ofReal τ * mT (ball y r)
theorem ball_eq_ball_min_one (y : UnitAddCircle) (r : ℝ) : ball y r = ball y (min r 1)
```

- `mT_eq_volume` — `mT` совпадает со стандартным объёмом `UnitAddCircle`.
- `mT_ball` — мера дуги (верно при любом вещественном `r`, при `r ≤ 0` обе части нули).
- `mT_ball_mul_le` — удвоение: растяжение радиуса в `τ ≥ 1` раз увеличивает меру не более чем в `τ` раз.
- `ball_eq_ball_min_one` — шар радиуса больше 1 есть вся окружность.

Определение и базовые свойства.

```lean
def HLmax (φ : UnitAddCircle → ℝ) (x : UnitAddCircle) : ℝ≥0∞ :=
  ⨆ (y : UnitAddCircle) (r : ℝ) (_ : 0 < r) (_ : x ∈ ball y r),
    (mT (ball y r))⁻¹ * ∫⁻ t in ball y r, ‖φ t‖ₑ ∂mT

theorem laverage_ball_le_HLmax (φ : UnitAddCircle → ℝ) (hr : 0 < r) (hx : x ∈ ball y r) :
    (mT (ball y r))⁻¹ * ∫⁻ t in ball y r, ‖φ t‖ₑ ∂mT ≤ HLmax φ x
theorem lt_HLmax_iff :
    c < HLmax φ x ↔ ∃ (y : UnitAddCircle) (r : ℝ), 0 < r ∧ x ∈ ball y r ∧
      c < (mT (ball y r))⁻¹ * ∫⁻ t in ball y r, ‖φ t‖ₑ ∂mT
theorem HLmax_le_iff :
    HLmax φ x ≤ c ↔ ∀ (y : UnitAddCircle) (r : ℝ), 0 < r → x ∈ ball y r →
      (mT (ball y r))⁻¹ * ∫⁻ t in ball y r, ‖φ t‖ₑ ∂mT ≤ c
theorem isOpen_lt_HLmax (φ : UnitAddCircle → ℝ) (c : ℝ≥0∞) : IsOpen {x | c < HLmax φ x}
theorem lowerSemicontinuous_HLmax (φ : UnitAddCircle → ℝ) : LowerSemicontinuous (HLmax φ)
theorem measurable_HLmax (φ : UnitAddCircle → ℝ) : Measurable (HLmax φ)
theorem HLmax_mono_ae (h : ∀ᵐ t ∂mT, ‖φ t‖ₑ ≤ ‖ψ t‖ₑ) (x : UnitAddCircle) :
    HLmax φ x ≤ HLmax ψ x
theorem HLmax_mono (h : ∀ t, ‖φ t‖ₑ ≤ ‖ψ t‖ₑ) (x : UnitAddCircle) : HLmax φ x ≤ HLmax ψ x
theorem HLmax_congr_ae (h : φ =ᵐ[mT] ψ) : HLmax φ = HLmax ψ
theorem HLmax_abs (φ : UnitAddCircle → ℝ) : HLmax (fun t => |φ t|) = HLmax φ
theorem HLmax_le_add (h : ∀ t, ‖φ t‖ₑ ≤ ‖ψ t‖ₑ + c) (x : UnitAddCircle) :
    HLmax φ x ≤ HLmax ψ x + c
```

- `HLmax` — нецентрированная максимальная функция: супремум средних `|φ|` по открытым шарам, содержащим точку.
- `laverage_ball_le_HLmax` — `HLmax` мажорирует среднее по любой дуге, содержащей точку.
- `lt_HLmax_iff`, `HLmax_le_iff` — развёртки определения.
- `isOpen_lt_HLmax`, `lowerSemicontinuous_HLmax`, `measurable_HLmax` — множества `{HLmax φ > c}` открыты; `HLmax φ` измерима при любой `φ`.
- `HLmax_mono_ae`, `HLmax_mono`, `HLmax_congr_ae`, `HLmax_abs` — монотонность по `|φ|`, зависимость только от класса п.в.
- `HLmax_le_add` — если `|φ| ≤ |ψ| + c`, то `HLmax φ ≤ HLmax ψ + c`.

Слабый тип `(1,1)`, константа 3.

```lean
theorem measure_lt_HLmax_le_aux (φ : UnitAddCircle → ℝ) (c : ℝ≥0∞) {τ : ℝ} (hτ : 3 < τ) :
    mT {x | c < HLmax φ x} ≤ ENNReal.ofReal τ * ((∫⁻ x, ‖φ x‖ₑ ∂mT) / c)
theorem measure_lt_HLmax_le (φ : UnitAddCircle → ℝ) (c : ℝ≥0∞) :
    mT {x | c < HLmax φ x} ≤ 3 * ((∫⁻ x, ‖φ x‖ₑ ∂mT) / c)
theorem measure_ofReal_lt_HLmax_le (φ : UnitAddCircle → ℝ) {t : ℝ} (ht : 0 < t) :
    mT {x | ENNReal.ofReal t < HLmax φ x} ≤ ENNReal.ofReal (3 / t) * ∫⁻ x, ‖φ x‖ₑ ∂mT
theorem ae_HLmax_lt_top (h : ∫⁻ x, ‖φ x‖ₑ ∂mT ≠ ∞) : ∀ᵐ x ∂mT, HLmax φ x < ∞
```

- `measure_lt_HLmax_le_aux` — шаг с покрытием Витали при `τ > 3` (вспомогательная).
- `measure_lt_HLmax_le` — (F8a): слабый тип с константой 3 при любом уровне `c : ℝ≥0∞` (включая `0` и `∞`).
- `measure_ofReal_lt_HLmax_le` — то же при вещественном уровне `t > 0`.
- `ae_HLmax_lt_top` — если `∫ |φ| < ∞`, то `HLmax φ < ∞` почти всюду.

## `StrongCarleson/HLMaximalLp.lean`

```lean
def HLconst (q : ℝ) : ℝ := 3 * 2 ^ q * q / (q - 1)
theorem HLconst_pos {q : ℝ} (hq : 1 < q) : 0 < HLconst q

theorem lintegral_HLmax_rpow_le_of_measurable (hφ : Measurable φ) (hq : 1 < q) :
    ∫⁻ x, HLmax φ x ^ q ∂mT ≤ ENNReal.ofReal (HLconst q) * ∫⁻ x, ‖φ x‖ₑ ^ q ∂mT
theorem lintegral_HLmax_rpow_le (hφ : AEMeasurable φ mT) (hq : 1 < q) :
    ∫⁻ x, HLmax φ x ^ q ∂mT ≤ ENNReal.ofReal (HLconst q) * ∫⁻ x, ‖φ x‖ₑ ^ q ∂mT
theorem lintegral_HLmax_rpow_le_ofReal (hφ : AEMeasurable φ mT) (hq : 1 < q) :
    ∫⁻ x, HLmax φ x ^ q ∂mT ≤
      ENNReal.ofReal (HLconst q) * ∫⁻ x, ENNReal.ofReal (|φ x| ^ q) ∂mT
theorem integral_HLmax_toReal_rpow_le (hφ : AEMeasurable φ mT) (hq : 1 < q)
    (hint : Integrable (fun x => |φ x| ^ q) mT) :
    Integrable (fun x => (HLmax φ x).toReal ^ q) mT ∧
      ∫ x, (HLmax φ x).toReal ^ q ∂mT ≤ HLconst q * ∫ x, |φ x| ^ q ∂mT
```

- `HLconst q` — константа `C_q = 3·2^q·q/(q−1)`.
- `lintegral_HLmax_rpow_le` — (F8b): `∫ (HLmax φ)^q ≤ C_q ∫ |φ|^q` в `ℝ≥0∞`, без требований интегрируемости; `_of_measurable` — тот же результат для измеримой `φ`.
- `lintegral_HLmax_rpow_le_ofReal` — то же, правая часть записана через `ENNReal.ofReal (|φ x| ^ q)`.
- `integral_HLmax_toReal_rpow_le` — версия для интегралов Бохнера: при интегрируемой `|φ|^q` функция `(HLmax φ).toReal ^ q` интегрируема и её интеграл не больше `C_q ∫ |φ|^q`.

Вспомогательные утверждения (используются в доказательстве, могут пригодиться отдельно).

```lean
theorem measure_ofReal_lt_HLmax_le_trunc (φ : UnitAddCircle → ℝ) {t : ℝ} (ht : 0 < t) :
    mT {x | ENNReal.ofReal t < HLmax φ x} ≤
      ENNReal.ofReal (6 / t) * ∫⁻ x, (if t / 2 < |φ x| then ‖φ x‖ₑ else 0) ∂mT
theorem lintegral_rpow_le_lintegral_meas_lt_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {M : α → ℝ≥0∞} (hM : Measurable M) (hq : 0 < q) :
    ∫⁻ x, M x ^ q ∂μ ≤ ENNReal.ofReal q *
      ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < M x} * ENNReal.ofReal (t ^ (q - 1))
theorem lintegral_Ioo_rpow {s : ℝ} (hs : -1 < s) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Ioo 0 a, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (a ^ (s + 1) / (s + 1))
def HLkernel (φ : UnitAddCircle → ℝ) (q : ℝ) (x : UnitAddCircle) (t : ℝ) : ℝ≥0∞ :=
  if t / 2 < |φ x| then ‖φ x‖ₑ * ENNReal.ofReal (t ^ (q - 2)) else 0
theorem measurable_HLkernel (hφ : Measurable φ) (q : ℝ) :
    Measurable fun p : ℝ × UnitAddCircle => HLkernel φ q p.2 p.1
theorem measure_mul_rpow_le_lintegral_HLkernel (φ : UnitAddCircle → ℝ) (q : ℝ) {t : ℝ}
    (ht : 0 < t) :
    mT {x | ENNReal.ofReal t < HLmax φ x} * ENNReal.ofReal (t ^ (q - 1)) ≤
      6 * ∫⁻ x, HLkernel φ q x t ∂mT
theorem lintegral_HLkernel (φ : UnitAddCircle → ℝ) (hq : 1 < q) (x : UnitAddCircle) :
    ∫⁻ t in Ioi (0 : ℝ), HLkernel φ q x t =
      ENNReal.ofReal (2 ^ (q - 1) / (q - 1)) * ‖φ x‖ₑ ^ q
```

- `measure_ofReal_lt_HLmax_le_trunc` — слабая оценка после срезки `φ` на уровне `t/2`.
- `lintegral_rpow_le_lintegral_meas_lt_mul` — неравенство слоёв для измеримой функции со значениями в `ℝ≥0∞` (значение `∞` допускается) на произвольном пространстве с мерой.
- `lintegral_Ioo_rpow` — `∫_0^a t^s dt = a^{s+1}/(s+1)` при `s > −1` в виде `lintegral`.
- `HLkernel` и три леммы о нём — ядро шага с теоремой Тонелли.

## Замечания для пользователей модуля

- Имена Mathlib в закреплённой версии: `Real.eNorm_eq_ofReal_abs`, `Real.eNorm_abs`,
  `eNorm_ne_top`, `Measurable.eNorm` (варианты с `enorm` помечены устаревшими); `zero_le` без
  явного аргумента; `tsum_le_tsum` вместо `ENNReal.tsum_le_tsum`.
- Библиотека `StrongCarleson` в `lakefile.toml` задана шаблоном `StrongCarleson.+`, поэтому оба
  модуля входят в неё без правки других файлов.
