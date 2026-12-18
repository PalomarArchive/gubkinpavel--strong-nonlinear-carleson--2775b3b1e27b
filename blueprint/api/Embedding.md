# API: `StrongCarleson.Embedding*`

Вложение `Υ : 𝔻 → ℓ²` и операторы `𝖳_a`, `𝖲(ζ)` (раздел 4.5 рукописи, лемма 4.7).
Пространство имён `StrongCarleson`. Четыре модуля:

| Модуль | Файл | Импорт | Содержание |
|---|---|---|---|
| `StrongCarleson.EmbeddingDefs` | `StrongCarleson/EmbeddingDefs.lean` | `HypDefs` | `L2`, `Ups`, координаты, хвосты |
| `StrongCarleson.EmbeddingKernel` | `StrongCarleson/EmbeddingKernel.lean` | `EmbeddingDefs` | (4.12), (4.13), непрерывность, тождество ядер |
| `StrongCarleson.EmbeddingMob` | `StrongCarleson/EmbeddingMob.lean` | `EmbeddingKernel`, `IsometryExtend` | тотальность, `Tmob`, (4.14) |
| `StrongCarleson.EmbeddingDiag` | `StrongCarleson/EmbeddingDiag.lean` | `EmbeddingDefs` | `Sdiag`, `SdiagIso` |

Соглашения. `L2 = lp (fun _ : ℕ => ℂ) 2`; координата `l : ℕ` отвечает индексу `l + 1`
рукописи. Скалярное произведение Mathlib сопряжённо-линейно по первому аргументу, поэтому
`⟨Υ(v), Υ(w)⟩` рукописи — это `⟪Ups w, Ups v⟫_ℂ`. `Ups v = 0` при `‖v‖ ≥ 1`. Модули
`Hyperbolic*` не импортируются; нужные тождества для `mob` доказаны здесь под именами со
штрихом (`mob_zero_right'`, `mob_neg_mob'`, `one_add_mul_conj_ne_zero'`,
`ofReal_one_sub_norm_sq'`), конфликтов имён с `Hyperbolic`, `HyperbolicDist`, `HyperbolicRr`
нет (проверено совместным импортом).

## `EmbeddingDefs`

```lean
abbrev L2 : Type := lp (fun _ : ℕ => ℂ) 2
```
Гильбертово пространство `ℓ²` над `ℂ`.

```lean
theorem L2_hasSum_norm_sq (c : L2) : HasSum (fun l => ‖c l‖ ^ 2) (‖c‖ ^ 2)
theorem L2_norm_sq_eq_tsum (c : L2) : ‖c‖ ^ 2 = ∑' l, ‖c l‖ ^ 2
theorem L2_summable_norm_sq (c : L2) : Summable fun l => ‖c l‖ ^ 2
```
`‖c‖² = Σ ‖c_l‖²` (натуральная степень `2`, без `rpow`).

```lean
theorem memℓp_two_of_le {f : ℕ → ℂ} {g : ℕ → ℝ} (hg : Summable g)
    (h : ∀ l, ‖f l‖ ^ 2 ≤ g l) : Memℓp (E := fun _ : ℕ => ℂ) f 2
```
Признак принадлежности `ℓ²` по суммируемой мажоранте квадратов.

```lean
def upsCoord (v : ℂ) (l : ℕ) : ℂ := v ^ (l + 1) / ((Real.sqrt ((l : ℝ) + 1) : ℝ) : ℂ)
theorem norm_upsCoord_sq (v : ℂ) (l : ℕ) :
    ‖upsCoord v l‖ ^ 2 = (‖v‖ ^ 2) ^ (l + 1) / ((l : ℝ) + 1)
theorem norm_upsCoord_sq_le (v : ℂ) (l : ℕ) : ‖upsCoord v l‖ ^ 2 ≤ (‖v‖ ^ 2) ^ (l + 1)
theorem memℓp_upsCoord {v : ℂ} (hv : ‖v‖ < 1) : Memℓp (E := fun _ : ℕ => ℂ) (upsCoord v) 2
```
Координаты `Υ(v)` как функция `ℕ → ℂ` (определена при всех `v`).

```lean
def Ups (v : ℂ) : L2 := if hv : ‖v‖ < 1 then ⟨upsCoord v, memℓp_upsCoord hv⟩ else 0
```
Вложение `Υ`; вне открытого круга равно `0`.

```lean
theorem Ups_coe {v : ℂ} (hv : ‖v‖ < 1) (l : ℕ) : (Ups v) l = upsCoord v l
theorem Ups_apply {v : ℂ} (hv : ‖v‖ < 1) (l : ℕ) :
    (Ups v) l = v ^ (l + 1) / ((Real.sqrt ((l : ℝ) + 1) : ℝ) : ℂ)
theorem Ups_of_one_le {v : ℂ} (hv : 1 ≤ ‖v‖) : Ups v = 0
@[simp] theorem Ups_zero : Ups 0 = 0
theorem norm_Ups_apply_sq_le {v : ℂ} (hv : ‖v‖ < 1) (l : ℕ) :
    ‖(Ups v) l‖ ^ 2 ≤ (‖v‖ ^ 2) ^ (l + 1)
```
Координаты `Υ(v)`; `Υ(0) = 0`; покоординатная оценка.

```lean
theorem tsum_norm_Ups_tail_le {ρ : ℝ} (hρ : ρ < 1) {v : ℂ} (hv : ‖v‖ ≤ ρ) (L : ℕ) :
    ∑' l, ‖(Ups v) (l + L)‖ ^ 2 ≤ ρ ^ (2 * (L + 1)) / (1 - ρ ^ 2)
theorem tendsto_Ups_tail_bound {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ < 1) :
    Filter.Tendsto (fun L : ℕ => ρ ^ (2 * (L + 1)) / (1 - ρ ^ 2)) Filter.atTop (nhds 0)
```
Оценка хвоста `Σ_{l ≥ L} ‖Υ(v)_l‖²`, равномерная по `‖v‖ ≤ ρ < 1`, и её стремление к нулю.

```lean
theorem analyticOnNhd_Ups_coord (l : ℕ) :
    AnalyticOnNhd ℂ (fun v => (Ups v) l) (Metric.ball 0 1)
```
Координаты `Υ` аналитичны в открытом круге.

## `EmbeddingKernel`

```lean
theorem conj_upsCoord_mul (v w : ℂ) (l : ℕ) :
    conj (upsCoord w l) * upsCoord v l = (v * conj w) ^ (l + 1) / ((l : ℂ) + 1)
```
Слагаемое ряда скалярного произведения.

```lean
theorem inner_Ups {v w : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) :
    ⟪Ups w, Ups v⟫_ℂ = -Complex.log (1 - v * conj w)
```
(4.12), главная ветвь логарифма.

```lean
theorem ofReal_one_sub_norm_sq' (a : ℂ) : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 1 - a * conj a
theorem norm_Ups_sq {v : ℂ} (hv : ‖v‖ < 1) : ‖Ups v‖ ^ 2 = dH v
theorem re_inner_Ups {v w : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) :
    (⟪Ups v, Ups w⟫_ℂ).re = -Real.log ‖1 - conj v * w‖
theorem norm_Ups_sub_sq {v w : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) :
    ‖Ups v - Ups w‖ ^ 2 = dd v w
theorem norm_Ups_sub {v w : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) :
    ‖Ups v - Ups w‖ = Real.sqrt (dd v w)
```
`‖Υ(v)‖² = d(v)`, `‖Υ(v) − Υ(w)‖² = d(v,w)` (вторая половина (4.12)).

```lean
theorem sqrt_dd_triangle {p q v : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (hv : ‖v‖ < 1) :
    Real.sqrt (dd p q) ≤ Real.sqrt (dd p v) + Real.sqrt (dd v q)
```
(4.13): неравенство треугольника для `√d`.

```lean
theorem tendsto_dd_self {v : ℂ} (hv : ‖v‖ < 1) :
    Filter.Tendsto (fun w => dd w v) (nhds v) (nhds 0)
theorem continuousOn_Ups : ContinuousOn Ups (Metric.ball 0 1)
theorem continuousOn_Ups_closedBall {ρ : ℝ} (hρ : ρ < 1) :
    ContinuousOn Ups (Metric.closedBall 0 ρ)
```
Непрерывность `Υ` в открытом круге и на замкнутых кругах радиуса `ρ < 1`
(через `‖Υ(w) − Υ(v)‖² = d(w,v) → 0`).

```lean
theorem re_one_sub_pos {x : ℂ} (hx : ‖x‖ < 1) : 0 < (1 - x).re
theorem re_one_add_pos {x : ℂ} (hx : ‖x‖ < 1) : 0 < (1 + x).re
theorem ne_zero_of_re_pos {x : ℂ} (hx : 0 < x.re) : x ≠ 0
theorem log_mul_mul_of_re_pos {x y z : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (hz : 0 < z.re)
    (hxyz : 0 < (x * y * z).re) :
    Complex.log (x * y * z) = Complex.log x + Complex.log y + Complex.log z
```
Логарифм произведения трёх чисел с положительной вещественной частью, если и произведение
имеет положительную вещественную часть: поправки `2πi` нет.

```lean
theorem conj_mob (a w : ℂ) : conj (mob a w) = (conj w + conj a) / (1 + a * conj w)
theorem one_add_mul_conj_ne_zero' {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 + a * conj w ≠ 0
theorem one_sub_mob_mul_conj_mob {a v w : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    (1 - mob a v * conj (mob a w)) * (1 + conj a * v) * (1 + a * conj w) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (1 - v * conj w)
theorem log_one_sub_mob_mul_conj_mob {a v w : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) :
    Complex.log (1 - mob a v * conj (mob a w)) =
      (Real.log (1 - ‖a‖ ^ 2) : ℂ) + Complex.log (1 - v * conj w)
        - Complex.log (1 + conj a * v) - Complex.log (1 + a * conj w)
theorem mob_zero_right' (a : ℂ) : mob a 0 = a
```
Алгебраическое тождество для `1 − φ_a(v)·conj φ_a(w)` и разложение его главного логарифма.

```lean
theorem inner_Ups_mob_sub {a v w : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) :
    ⟪Ups (mob a w) - Ups a, Ups (mob a v) - Ups a⟫_ℂ = ⟪Ups w, Ups v⟫_ℂ
```
Тождество ядер леммы 4.7 (ii).

## `EmbeddingMob`

```lean
theorem hasSum_inner_Ups_left (c : L2) {v : ℂ} (hv : ‖v‖ < 1) :
    HasSum (fun l : ℕ => (conj v) ^ (l + 1) * (c l / ((Real.sqrt ((l : ℝ) + 1) : ℝ) : ℂ)))
      ⟪Ups v, c⟫_ℂ
theorem eq_zero_of_forall_hasSum_pow_succ {b : ℕ → ℂ}
    (h : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun l : ℕ => z ^ (l + 1) * b l) 0) : b = 0
theorem eq_zero_of_forall_inner_Ups_eq_zero {c : L2}
    (h : ∀ v : ℂ, ‖v‖ < 1 → ⟪Ups v, c⟫_ℂ = 0) : c = 0
```
`⟪Υ(v), c⟫` как степенной ряд по `conj v`; единственность коэффициентов; вектор,
ортогональный всем `Υ(v)`, нулевой.

```lean
theorem span_Ups_topologicalClosure :
    (Submodule.span ℂ (Set.range Ups)).topologicalClosure = ⊤
theorem span_Ups_ball_topologicalClosure :
    (Submodule.span ℂ (Ups '' Metric.ball 0 1)).topologicalClosure = ⊤
```
Тотальность семейства `Υ(v)` (в двух записях).

```lean
def mobTarget (a v : ℂ) : L2 := if ‖v‖ < 1 then Ups (mob a v) - Ups a else 0
theorem inner_mobTarget {a : ℂ} (ha : ‖a‖ < 1) (v w : ℂ) :
    ⟪mobTarget a v, mobTarget a w⟫_ℂ = ⟪Ups v, Ups w⟫_ℂ
theorem exists_Tmob {a : ℂ} (ha : ‖a‖ < 1) :
    ∃ T : L2 →ₗᵢ[ℂ] L2, ∀ v, T (Ups v) = mobTarget a v
```
Вспомогательное семейство-образ (индекс — все `v : ℂ`) и существование изометрии.

```lean
def Tmob (a : ℂ) : L2 →ₗᵢ[ℂ] L2 :=
  if ha : ‖a‖ < 1 then Classical.choose (exists_Tmob ha) else LinearIsometry.id
```
Оператор `𝖳_a`; при `‖a‖ ≥ 1` — тождественный.

```lean
theorem Tmob_Ups {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) :
    Tmob a (Ups v) = Ups (mob a v) - Ups a
theorem Tmob_Ups_sub {a v w : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) :
    Tmob a (Ups v - Ups w) = Ups (mob a v) - Ups (mob a w)
theorem norm_Tmob (a : ℂ) (c : L2) : ‖Tmob a c‖ = ‖c‖
```
(4.14); вариант для разности (сдвиг `Υ(a)` сокращается); изометричность.

```lean
theorem Tmob_unique {a : ℂ} (ha : ‖a‖ < 1) {S : L2 →L[ℂ] L2}
    (hS : ∀ v : ℂ, ‖v‖ < 1 → S (Ups v) = Ups (mob a v) - Ups a) :
    S = (Tmob a).toContinuousLinearMap
```
Единственность: (4.14) определяет `𝖳_a`.

```lean
theorem mob_neg_mob' {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) : mob (-a) (mob a v) = v
theorem Tmob_neg_comp {a : ℂ} (ha : ‖a‖ < 1) :
    (Tmob (-a)).comp (Tmob a) = LinearIsometry.id
theorem Tmob_surjective {a : ℂ} (ha : ‖a‖ < 1) : Function.Surjective (Tmob a)
```
`𝖳_{−a} 𝖳_a = 1`, поэтому `𝖳_a` сюръективен (унитарен, как в рукописи).

## `EmbeddingDiag`

```lean
theorem norm_pow_succ_mul_sq_le {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (x : ℂ) (l : ℕ) :
    ‖ζ ^ (l + 1) * x‖ ^ 2 ≤ ‖ζ‖ ^ 2 * ‖x‖ ^ 2
theorem memℓp_sdiag {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (c : L2) :
    Memℓp (E := fun _ : ℕ => ℂ) (fun l => ζ ^ (l + 1) * c l) 2
def SdiagLin (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) : L2 →ₗ[ℂ] L2
theorem SdiagLin_apply (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) (c : L2) (l : ℕ) :
    (SdiagLin ζ hζ c) l = ζ ^ (l + 1) * c l
theorem norm_SdiagLin_le (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) (c : L2) : ‖SdiagLin ζ hζ c‖ ≤ ‖ζ‖ * ‖c‖
```
Вспомогательное: диагональный оператор как линейное отображение.

```lean
def Sdiag (ζ : ℂ) : L2 →L[ℂ] L2 :=
  if hζ : ‖ζ‖ ≤ 1 then (SdiagLin ζ hζ).mkContinuous ‖ζ‖ (norm_SdiagLin_le ζ hζ) else 0
```
Оператор `𝖲(ζ)`; при `‖ζ‖ > 1` равен `0`.

```lean
theorem Sdiag_apply {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (c : L2) (l : ℕ) :
    (Sdiag ζ c) l = ζ ^ (l + 1) * c l
theorem norm_Sdiag_le {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (c : L2) : ‖Sdiag ζ c‖ ≤ ‖ζ‖ * ‖c‖
theorem norm_Sdiag_le_norm (ζ : ℂ) (c : L2) : ‖Sdiag ζ c‖ ≤ ‖c‖
theorem norm_Sdiag_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) (c : L2) : ‖Sdiag ζ c‖ = ‖c‖
```
Координаты, оценка нормы, изометричность на окружности.

```lean
def SdiagIso (ζ : ℂ) (hζ : ‖ζ‖ = 1) : L2 →ₗᵢ[ℂ] L2
@[simp] theorem SdiagIso_apply (ζ : ℂ) (hζ : ‖ζ‖ = 1) (c : L2) : SdiagIso ζ hζ c = Sdiag ζ c
theorem SdiagIso_toContinuousLinearMap (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    (SdiagIso ζ hζ).toContinuousLinearMap = Sdiag ζ
```
`𝖲(ζ)` как линейная изометрия при `‖ζ‖ = 1`.

```lean
theorem Sdiag_Ups {ζ v : ℂ} (hζ : ‖ζ‖ ≤ 1) (hv : ‖v‖ < 1) : Sdiag ζ (Ups v) = Ups (ζ * v)
theorem Sdiag_one (c : L2) : Sdiag 1 c = c
theorem Sdiag_mul {ζ ξ : ℂ} (hζ : ‖ζ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1) (c : L2) :
    Sdiag ζ (Sdiag ξ c) = Sdiag (ζ * ξ) c
```
`𝖲(ζ) Υ(v) = Υ(ζ v)`; `𝖲(1) = 1`; мультипликативность.

## Замечания для следующих модулей

- `Sdiag_Ups` требует `‖v‖ < 1`: при `‖v‖ ≥ 1` левая часть равна `0`, а `Ups (ζ * v)` может
  быть ненулевым.
- Для леммы 4.8 (iii): `Tmob_Ups_sub` и `map_sub` вместе с `Sdiag_Ups` дают
  `Sdiag ζ (Tmob a (Ups v - Ups w)) = Ups (ζ * mob a v) - Ups (ζ * mob a w)`.
- Для леммы 4.8 (i): равномерная сходимость координатного ряда — `tsum_norm_Ups_tail_le`,
  аналитичность координат — `analyticOnNhd_Ups_coord` (или `Ups_apply`).
