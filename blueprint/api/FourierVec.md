# API: `StrongCarleson.FourierVec*`

Анализ Фурье в `L²(𝕋; ℓ²)`: первая половина конкретной части леммы 6.2 (раздел 6.1 рукописи).
Пять модулей, импортируются цепочкой

`FourierVecDefs → FourierVecCoeff → FourierVecUnique → FourierVecPoisson → FourierVecEvolution`

(первый импортирует `PoissonCircleJensen`, `EmbeddingMob`, `EmbeddingDiag`). Пространство имён
`StrongCarleson`. Сигнатуры скопированы из кода. Все объявления без `sorry`; аксиомы —
`propext`, `Classical.choice`, `Quot.sound`.

Соглашения.

- `H0 = Lp L2 2 mT`, `ζ = circ x`. Скалярное произведение Mathlib сопряжённо-линейно по первому
  аргументу: `⟨h, k⟩` рукописи — это `⟪k, h⟫_ℂ`.
- Степени `circ x`: `^ n` с `n : ℤ` — `zpow`, с `n : ℕ` — обычная степень (в леммах с
  `natCast` в названии моном записан как `monoVec (n : ℤ) c` с приведением `ℕ → ℤ`).
- `poissonL z = 0` при `‖z‖ ≥ 1`; все утверждения о нём имеют гипотезу `hz : ‖z‖ < 1`.
- `mulP z hz` принимает доказательство `hz : ‖z‖ < 1` аргументом.
- `Asub`, `Aplus`, `Bsub` — `abbrev`, поэтому инстанс `HasOrthogonalProjection` находится
  автоматически (через `instCompleteSpaceSpecSub`).
- Общий вид поточечного оператора — `ptOp G C hC hG`; `ptwise`, `mulL`, `evoStep` определены
  через него. Гипотеза измеримости `hG` квантифицирована по всем п.в. сильно измеримым `g`.

## `StrongCarleson/FourierVecDefs.lean` — пространство `H0`, поточечные операторы

```lean
abbrev H0 : Type := Lp L2 2 mT
```
Гильбертово пространство `L²(𝕋; ℓ²)` над `ℂ`.

```lean
def coordL (l : ℕ) : L2 →L[ℂ] ℂ := innerSL ℂ (lp.single 2 l (1 : ℂ) : L2)
@[simp] theorem coordL_apply (l : ℕ) (c : L2) : coordL l c = c l
```
Координатный функционал `c ↦ c l`.

```lean
theorem L2_real_smul (r : ℝ) (c : L2) : r • c = (r : ℂ) • c
```
Согласованность вещественного и комплексного умножения на `ℓ²`.

```lean
theorem H0_integrable (h : H0) : Integrable (⇑h) mT
theorem H0_integrable_norm_sq (h : H0) : Integrable (fun x => ‖h x‖ ^ 2) mT
theorem H0_norm_sq (h : H0) : ‖h‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 ∂mT
theorem H0_inner (f g : H0) : ⟪f, g⟫_ℂ = ∫ x, ⟪f x, g x⟫_ℂ ∂mT
theorem H0_integrable_inner (f g : H0) : Integrable (fun x => ⟪f x, g x⟫_ℂ) mT
```
Интегрируемость, норма и скалярное произведение в `H0`.

```lean
theorem memLp_ptOp (hC : ∀ x c, ‖G x c‖ ≤ C * ‖c‖)
    (hG : ∀ g : UnitAddCircle → L2, AEStronglyMeasurable g mT →
      AEStronglyMeasurable (fun x => G x (g x)) mT) (h : H0) :
    MemLp (fun x => G x (h x)) 2 mT
def ptOpLin (G : UnitAddCircle → L2 →L[ℂ] L2) (C : ℝ) (hC : ∀ x c, ‖G x c‖ ≤ C * ‖c‖)
    (hG : ∀ g : UnitAddCircle → L2, AEStronglyMeasurable g mT →
      AEStronglyMeasurable (fun x => G x (g x)) mT) : H0 →ₗ[ℂ] H0
theorem ptOpLin_ae (hC : ∀ x c, ‖G x c‖ ≤ C * ‖c‖)
    (hG : ∀ g : UnitAddCircle → L2, AEStronglyMeasurable g mT →
      AEStronglyMeasurable (fun x => G x (g x)) mT) (h : H0) :
    ptOpLin G C hC hG h =ᵐ[mT] fun x => G x (h x)
def ptOp (G : UnitAddCircle → L2 →L[ℂ] L2) (C : ℝ) (hC : ∀ x c, ‖G x c‖ ≤ C * ‖c‖)
    (hG : ∀ g : UnitAddCircle → L2, AEStronglyMeasurable g mT →
      AEStronglyMeasurable (fun x => G x (g x)) mT) : H0 →L[ℂ] H0
theorem ptOp_ae (hC : ∀ x c, ‖G x c‖ ≤ C * ‖c‖)
    (hG : ∀ g : UnitAddCircle → L2, AEStronglyMeasurable g mT →
      AEStronglyMeasurable (fun x => G x (g x)) mT) (h : H0) :
    ptOp G C hC hG h =ᵐ[mT] fun x => G x (h x)
theorem norm_ptOp_le (hC : ∀ x c, ‖G x c‖ ≤ C * ‖c‖)
    (hG : ∀ g : UnitAddCircle → L2, AEStronglyMeasurable g mT →
      AEStronglyMeasurable (fun x => G x (g x)) mT) (h : H0) :
    ‖ptOp G C hC hG h‖ ≤ C * ‖h‖
theorem norm_ptOp_of_isometry (hC : ∀ x c, ‖G x c‖ ≤ C * ‖c‖)
    (hG : ∀ g : UnitAddCircle → L2, AEStronglyMeasurable g mT →
      AEStronglyMeasurable (fun x => G x (g x)) mT) (hiso : ∀ x c, ‖G x c‖ = ‖c‖) (h : H0) :
    ‖ptOp G C hC hG h‖ = ‖h‖
```
Поточечный оператор `(ptOp h)(x) = G x (h x)` для равномерно ограниченного семейства
`G : UnitAddCircle → L2 →L[ℂ] L2` (`{G} {C : ℝ}` неявные); оценка нормы; изометричность.

```lean
def ptwise (T : L2 →L[ℂ] L2) : H0 →L[ℂ] H0
theorem ptwise_ae (T : L2 →L[ℂ] L2) (h : H0) : ptwise T h =ᵐ[mT] fun x => T (h x)
theorem norm_ptwise_le (T : L2 →L[ℂ] L2) (h : H0) : ‖ptwise T h‖ ≤ ‖T‖ * ‖h‖
```
Поточечное действие одного оператора `T`.

```lean
def mulL (φ : UnitAddCircle → ℝ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, |φ x| ≤ C) :
    H0 →L[ℂ] H0
theorem mulL_ae (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (h : H0) :
    mulL φ hφ C hC h =ᵐ[mT] fun x => (φ x : ℂ) • h x
theorem norm_mulL_le (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (h : H0) :
    ‖mulL φ hφ C hC h‖ ≤ C * ‖h‖
theorem norm_mulL_sq (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (h : H0) :
    ‖mulL φ hφ C hC h‖ ^ 2 = ∫ x, φ x ^ 2 * ‖h x‖ ^ 2 ∂mT
theorem inner_mulL_left (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (k h : H0) :
    ⟪mulL φ hφ C hC k, h⟫_ℂ = ∫ x, (φ x : ℂ) * ⟪k x, h x⟫_ℂ ∂mT
theorem inner_mulL_right (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (k h : H0) :
    ⟪k, mulL φ hφ C hC h⟫_ℂ = ∫ x, (φ x : ℂ) * ⟪k x, h x⟫_ℂ ∂mT
theorem inner_mulL_comm (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (k h : H0) :
    ⟪mulL φ hφ C hC k, h⟫_ℂ = ⟪k, mulL φ hφ C hC h⟫_ℂ
theorem ptOp_mulL {G : UnitAddCircle → L2 →L[ℂ] L2} {C' : ℝ} (hC' : ∀ x c, ‖G x c‖ ≤ C' * ‖c‖)
    (hG : ∀ g : UnitAddCircle → L2, AEStronglyMeasurable g mT →
      AEStronglyMeasurable (fun x => G x (g x)) mT) (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C)
    (h : H0) :
    ptOp G C' hC' hG (mulL φ hφ C hC h) = mulL φ hφ C hC (ptOp G C' hC' hG h)
```
Умножение на ограниченную измеримую вещественную функцию (`{φ : UnitAddCircle → ℝ} {C : ℝ}`
неявные): значение п.в., норма, `‖φh‖² = ∫ φ²‖h‖²`, самосопряжённость, перестановочность с
поточечными операторами.

## `StrongCarleson/FourierVecCoeff.lean` — мономы, коэффициенты, спектральные подпространства (D1)

```lean
theorem circ_ne_zero (x : UnitAddCircle) : circ x ≠ 0
theorem norm_circ_zpow (x : UnitAddCircle) (n : ℤ) : ‖(circ x) ^ n‖ = 1
theorem conj_circ_zpow (x : UnitAddCircle) (n : ℤ) : conj ((circ x) ^ n) = (circ x) ^ (-n)
theorem continuous_circ_zpow (n : ℤ) : Continuous fun x : UnitAddCircle => (circ x) ^ n
theorem circ_zpow_eq_fourier (n : ℤ) (x : UnitAddCircle) : (circ x) ^ n = fourier n x
theorem integral_circ_zpow (k : ℤ) : ∫ x, (circ x) ^ k ∂mT = if k = 0 then 1 else 0
theorem aestronglyMeasurable_circ_zpow_smul (n : ℤ) {g : UnitAddCircle → L2}
    (hg : AEStronglyMeasurable g mT) : AEStronglyMeasurable (fun x => (circ x) ^ n • g x) mT
theorem integrable_circ_zpow_smul (n : ℤ) (h : H0) :
    Integrable (fun x => (circ x) ^ n • h x) mT
```
Целые степени `circ`: связь с `fourier` из Mathlib, интеграл, измеримость.

```lean
theorem memLp_monoVec (n : ℤ) (c : L2) :
    MemLp (fun x : UnitAddCircle => (circ x) ^ n • c) 2 mT
def monoVec (n : ℤ) (c : L2) : H0 := (memLp_monoVec n c).toLp _
theorem monoVec_ae (n : ℤ) (c : L2) : monoVec n c =ᵐ[mT] fun x => (circ x) ^ n • c
theorem monoVec_add (n : ℤ) (c d : L2) : monoVec n (c + d) = monoVec n c + monoVec n d
theorem monoVec_smul (n : ℤ) (t : ℂ) (c : L2) : monoVec n (t • c) = t • monoVec n c
theorem norm_monoVec (n : ℤ) (c : L2) : ‖monoVec n c‖ = ‖c‖
def monoL (n : ℤ) : L2 →ₗᵢ[ℂ] H0
@[simp] theorem monoL_apply (n : ℤ) (c : L2) : monoL n c = monoVec n c
@[simp] theorem monoVec_zero (n : ℤ) : monoVec n 0 = 0
```
Моном `ζ ↦ ζ^n c`; линейность по `c`; `monoL n` — та же функция как линейная изометрия.

```lean
def vecCoeff (n : ℤ) : H0 →L[ℂ] L2 :=
  ContinuousLinearMap.adjoint (monoL n).toContinuousLinearMap
theorem inner_monoVec_left (n : ℤ) (c : L2) (h : H0) :
    ⟪monoVec n c, h⟫_ℂ = ⟪c, vecCoeff n h⟫_ℂ
theorem inner_monoVec_right (n : ℤ) (c : L2) (h : H0) :
    ⟪h, monoVec n c⟫_ℂ = ⟪vecCoeff n h, c⟫_ℂ
theorem norm_vecCoeff_le (n : ℤ) (h : H0) : ‖vecCoeff n h‖ ≤ ‖h‖
theorem vecCoeff_eq_integral (n : ℤ) (h : H0) :
    vecCoeff n h = ∫ x, (circ x) ^ (-n) • h x ∂mT
theorem vecCoeff_coord (n : ℤ) (h : H0) (l : ℕ) :
    (vecCoeff n h) l = ∫ x, (circ x) ^ (-n) * (h x) l ∂mT
theorem vecCoeff_monoVec (m n : ℤ) (c : L2) :
    vecCoeff m (monoVec n c) = if m = n then c else 0
theorem vecCoeff_ptwise (n : ℤ) (T : L2 →L[ℂ] L2) (h : H0) :
    vecCoeff n (ptwise T h) = T (vecCoeff n h)
```
Векторный коэффициент Фурье (определён как сопряжённый к `monoL n`; интегральная формула —
`vecCoeff_eq_integral`), его координаты, значения на мономах, перестановочность с `ptwise`.

```lean
def specSub (S : Set ℤ) : Submodule ℂ H0   -- carrier := {h | ∀ n, n ∉ S → vecCoeff n h = 0}
theorem mem_specSub {S : Set ℤ} {h : H0} : h ∈ specSub S ↔ ∀ n, n ∉ S → vecCoeff n h = 0
theorem isClosed_specSub (S : Set ℤ) : IsClosed (specSub S : Set H0)
instance instCompleteSpaceSpecSub (S : Set ℤ) : CompleteSpace (specSub S)
theorem specSub_mono {S S' : Set ℤ} (h : S ⊆ S') : specSub S ≤ specSub S'
theorem monoVec_mem_specSub {S : Set ℤ} {n : ℤ} (hn : n ∈ S) (c : L2) :
    monoVec n c ∈ specSub S
theorem monoVec_mem_specSub_iff {S : Set ℤ} {n : ℤ} {c : L2} :
    monoVec n c ∈ specSub S ↔ n ∈ S ∨ c = 0
abbrev Asub : Submodule ℂ H0 := specSub (Set.Ici 0)
abbrev Aplus : Submodule ℂ H0 := specSub (Set.Ioi 0)
abbrev Bsub : Submodule ℂ H0 := specSub (Set.Iic 0)
theorem Aplus_le_Asub : Aplus ≤ Asub
```
Подпространство функций со спектром в `S`; `𝒜`, частоты `> 0`, `ℬ`. Замкнутость, полнота
(отсюда `HasOrthogonalProjection`), монотонность, принадлежность мономов.

## `StrongCarleson/FourierVecUnique.lean` — единственность, плотность, части Фурье (D2)

```lean
def coordFn (l : ℕ) (h : H0) : Lp ℂ 2 mT := (coordL l).compLp h
theorem coordFn_ae (l : ℕ) (h : H0) : coordFn l h =ᵐ[mT] fun x => (h x) l
theorem fourierCoeff_coordFn (l : ℕ) (h : H0) (n : ℤ) :
    fourierCoeff (coordFn l h) n = (vecCoeff n h) l
```
Координатная функция как элемент `L²(𝕋)`; её скалярные коэффициенты Фурье.

```lean
theorem eq_zero_of_vecCoeff_eq_zero {h : H0} (hh : ∀ n, vecCoeff n h = 0) : h = 0
theorem eq_of_vecCoeff_eq {h k : H0} (hh : ∀ n, vecCoeff n h = vecCoeff n k) : h = k
```
Единственность (из полноты `fourierBasis` покоординатно).

```lean
def monoSet (S : Set ℤ) : Set H0 := {f | ∃ n ∈ S, ∃ c : L2, f = monoVec n c}
theorem monoVec_mem_monoSet {S : Set ℤ} {n : ℤ} (hn : n ∈ S) (c : L2) : monoVec n c ∈ monoSet S
theorem span_monoSet_le (S : Set ℤ) : Submodule.span ℂ (monoSet S) ≤ specSub S
theorem span_monoVec_closure (S : Set ℤ) :
    (Submodule.span ℂ (monoSet S)).topologicalClosure = specSub S
```
Плотность мономов в `specSub S`.

```lean
theorem inner_eq_zero_of_mem_specSub {S : Set ℤ} {h k : H0} (hh : h ∈ specSub S)
    (hk : ∀ n ∈ S, vecCoeff n k = 0) : ⟪k, h⟫_ℂ = 0
theorem specSub_orthogonal (S : Set ℤ) : (specSub S)ᗮ = specSub Sᶜ
theorem Aplus_orthogonal : Aplusᗮ = Bsub
theorem Bsub_orthogonal : Bsubᗮ = Aplus
theorem inner_eq_zero_of_specSub_disjoint {S S' : Set ℤ} (hS : Disjoint S S') {h k : H0}
    (hh : h ∈ specSub S) (hk : k ∈ specSub S') : ⟪k, h⟫_ℂ = 0
```
Ортогональность: дополнение спектрального подпространства; функции с непересекающимися
спектрами ортогональны.

```lean
theorem clm_eq_of_mem_specSub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {S : Set ℤ}
    {F G : H0 →L[ℂ] X} (hFG : ∀ n ∈ S, ∀ c, F (monoVec n c) = G (monoVec n c)) {h : H0}
    (hh : h ∈ specSub S) : F h = G h
```
Принцип продолжения: непрерывные линейные отображения, совпадающие на мономах `ζ^n c`,
`n ∈ S`, совпадают на `specSub S`.

```lean
def posPart (V : H0) : H0 := Aplus.starProjection V
def negPart (V : H0) : H0 := V - posPart V
theorem posPart_mem (V : H0) : posPart V ∈ Aplus
theorem negPart_mem (V : H0) : negPart V ∈ Bsub
theorem posPart_add_negPart (V : H0) : posPart V + negPart V = V
theorem inner_posPart_negPart (V : H0) : ⟪posPart V, negPart V⟫_ℂ = 0
theorem norm_sq_eq_posPart_add_negPart (V : H0) :
    ‖V‖ ^ 2 = ‖posPart V‖ ^ 2 + ‖negPart V‖ ^ 2
theorem posPart_eq_of_add {V p q : H0} (hp : p ∈ Aplus) (hq : q ∈ Bsub) (hV : V = p + q) :
    posPart V = p
theorem negPart_eq_of_add {V p q : H0} (hp : p ∈ Aplus) (hq : q ∈ Bsub) (hV : V = p + q) :
    negPart V = q
theorem posPart_of_mem {V : H0} (hV : V ∈ Aplus) : posPart V = V
theorem posPart_of_mem_Bsub {V : H0} (hV : V ∈ Bsub) : posPart V = 0
theorem negPart_of_mem_Bsub {V : H0} (hV : V ∈ Bsub) : negPart V = V
theorem negPart_of_mem {V : H0} (hV : V ∈ Aplus) : negPart V = 0
theorem posPart_add (V W : H0) : posPart (V + W) = posPart V + posPart W
theorem posPart_smul (t : ℂ) (V : H0) : posPart (t • V) = t • posPart V
theorem negPart_add (V W : H0) : negPart (V + W) = negPart V + negPart W
theorem negPart_smul (t : ℂ) (V : H0) : negPart (t • V) = t • negPart V
theorem continuous_posPart : Continuous posPart
theorem continuous_negPart : Continuous negPart
theorem norm_posPart_le (V : H0) : ‖posPart V‖ ≤ ‖V‖
theorem norm_negPart_le (V : H0) : ‖negPart V‖ ≤ ‖V‖
theorem vecCoeff_posPart (n : ℤ) (V : H0) :
    vecCoeff n (posPart V) = if 0 < n then vecCoeff n V else 0
theorem vecCoeff_negPart (n : ℤ) (V : H0) :
    vecCoeff n (negPart V) = if 0 < n then 0 else vecCoeff n V
```
`V⁺` (частоты `> 0`) и `V⁻` (частоты `≤ 0`): принадлежность, сумма, Парсеваль, единственность
разложения, линейность, непрерывность, коэффициенты Фурье.

## `StrongCarleson/FourierVecPoisson.lean` — интеграл Пуассона на `H0` (D3)

Общая переменная: `{z : ℂ}`.

```lean
theorem measurable_poissonKernel_circ' (z : ℂ) :
    Measurable fun x : UnitAddCircle => poissonKernel 0 z (circ x)
theorem poissonInt_circ_pow (hz : ‖z‖ < 1) (n : ℕ) :
    poissonInt (fun x => (circ x) ^ n) z = z ^ n
theorem integrable_circ_pow (n : ℕ) : Integrable (fun x : UnitAddCircle => (circ x) ^ n) mT
theorem poissonInt_circ_zpow_neg (hz : ‖z‖ < 1) (n : ℕ) :
    poissonInt (fun x => (circ x) ^ (-(n : ℤ))) z = conj z ^ n
theorem integral_ofReal_poissonKernel_mul (g : UnitAddCircle → ℂ) (z : ℂ) :
    ∫ x, (poissonKernel 0 z (circ x) : ℂ) * g x ∂mT = poissonInt g z
theorem poissonInt_smul_const (hz : ‖z‖ < 1) {g : UnitAddCircle → ℂ} (hg : Integrable g mT)
    (c : L2) : poissonInt (fun x => g x • c) z = poissonInt g z • c
```
Скалярные интегралы Пуассона мономов; измеримость ядра по `x` (штрих в имени — из-за
`measurable_poissonKernel_circ` в `ChainReverse` с другой формулировкой); комплексный вес под
интегралом; вынесение постоянного вектора.

```lean
def mulP (z : ℂ) (hz : ‖z‖ < 1) : H0 →L[ℂ] H0
theorem mulP_ae (hz : ‖z‖ < 1) (h : H0) :
    mulP z hz h =ᵐ[mT] fun x => (poissonKernel 0 z (circ x) : ℂ) • h x
def poissonL (z : ℂ) : H0 →L[ℂ] L2 :=
  if hz : ‖z‖ < 1 then (vecCoeff 0).comp (mulP z hz) else 0
theorem poissonL_apply (hz : ‖z‖ < 1) (h : H0) : poissonL z h = poissonInt (⇑h) z
theorem poissonInt_inner_const (hz : ‖z‖ < 1) (c : L2) (h : H0) :
    poissonInt (fun x => ⟪c, h x⟫_ℂ) z = ⟪c, poissonL z h⟫_ℂ
theorem integral_poissonKernel_smul_inner_const (hz : ‖z‖ < 1) (c : L2) (h : H0) :
    ∫ x, (poissonKernel 0 z (circ x) : ℂ) • ⟪c, h x⟫_ℂ ∂mT = ⟪c, poissonL z h⟫_ℂ
theorem poissonL_coord (hz : ‖z‖ < 1) (h : H0) (l : ℕ) :
    (poissonL z h) l = poissonInt (fun x => (h x) l) z
theorem norm_poissonL_sq_le (hz : ‖z‖ < 1) (h : H0) :
    ‖poissonL z h‖ ^ 2 ≤ poissonInt (fun x => ‖h x‖ ^ 2) z
theorem poissonInt_norm_sq_le (hz : ‖z‖ < 1) (h : H0) :
    poissonInt (fun x => ‖h x‖ ^ 2) z ≤ (1 + ‖z‖) / (1 - ‖z‖) * ‖h‖ ^ 2
theorem norm_poissonL_sq_le_mul (hz : ‖z‖ < 1) (h : H0) :
    ‖poissonL z h‖ ^ 2 ≤ (1 + ‖z‖) / (1 - ‖z‖) * ‖h‖ ^ 2
```
Умножение на ядро `P_z`; интеграл Пуассона как непрерывный оператор `H0 → ℓ²`; перестановка
с функционалом `⟪c, ·⟫` (верно для всех `h`); координаты; Йенсен и оценка нормы.

```lean
theorem poissonL_monoVec_natCast (hz : ‖z‖ < 1) (n : ℕ) (c : L2) :
    poissonL z (monoVec n c) = z ^ n • c
theorem poissonL_monoVec_neg_natCast (hz : ‖z‖ < 1) (n : ℕ) (c : L2) :
    poissonL z (monoVec (-(n : ℤ)) c) = conj z ^ n • c
theorem poissonL_monoVec_of_nonneg (hz : ‖z‖ < 1) {n : ℤ} (hn : 0 ≤ n) (c : L2) :
    poissonL z (monoVec n c) = z ^ n • c
theorem poissonL_monoVec_of_nonpos (hz : ‖z‖ < 1) {n : ℤ} (hn : n ≤ 0) (c : L2) :
    poissonL z (monoVec n c) = conj z ^ (-n) • c
```
Интеграл Пуассона монома: `z^n c` при `n ≥ 0`, `conj z ^ (-n) c` при `n ≤ 0` (в двух последних
степень — `zpow`).

```lean
def poissonDefect (z : ℂ) (hz : ‖z‖ < 1) : H0 →L[ℂ] H0 :=
  mulP z hz - (ContinuousLinearMap.adjoint (poissonL z)).comp (poissonL z)
theorem inner_poissonDefect (hz : ‖z‖ < 1) (f g : H0) :
    ⟪poissonDefect z hz f, g⟫_ℂ = ⟪mulP z hz f, g⟫_ℂ - ⟪poissonL z f, poissonL z g⟫_ℂ
theorem inner_poissonDefect_symm (hz : ‖z‖ < 1) (f g : H0) :
    ⟪poissonDefect z hz f, g⟫_ℂ = conj ⟪poissonDefect z hz g, f⟫_ℂ
theorem inner_mulP (hz : ‖z‖ < 1) (k h : H0) :
    ⟪mulP z hz k, h⟫_ℂ = poissonInt (fun x => ⟪k x, h x⟫_ℂ) z
theorem inner_poissonDefect_monoVec (hz : ‖z‖ < 1) (m n : ℕ) (d c : L2) :
    ⟪poissonDefect z hz (monoVec (-(m : ℤ)) d), monoVec n c⟫_ℂ = 0
theorem inner_poissonDefect_monoVec_left (hz : ‖z‖ < 1) (n : ℕ) (c : L2) {k : H0}
    (hk : k ∈ Bsub) : ⟪poissonDefect z hz (monoVec n c), k⟫_ℂ = 0
theorem inner_poissonDefect_eq_zero (hz : ‖z‖ < 1) {k h : H0} (hk : k ∈ Bsub) (hh : h ∈ Asub) :
    ⟪poissonDefect z hz k, h⟫_ℂ = 0
```
Вспомогательное для ключевого тождества: оператор дефекта `P_z − P[·](z)^* P[·](z)`, его
эрмитова форма, обращение в нуль на мономах и на `ℬ × 𝒜`.

```lean
theorem poissonInt_inner_eq (hz : ‖z‖ < 1) {k h : H0} (hk : k ∈ Bsub) (hh : h ∈ Asub) :
    poissonInt (fun x => ⟪k x, h x⟫_ℂ) z = ⟪poissonL z k, poissonL z h⟫_ℂ
theorem integral_poissonKernel_smul_inner (hz : ‖z‖ < 1) {k h : H0} (hk : k ∈ Bsub)
    (hh : h ∈ Asub) :
    ∫ x, (poissonKernel 0 z (circ x) : ℂ) • ⟪k x, h x⟫_ℂ ∂mT =
      ⟪poissonL z k, poissonL z h⟫_ℂ
```
**Ключевое тождество** раздела 6.1: `P[⟨h, k⟩](z) = ⟨P[h](z), P[k](z)⟩` для `h ∈ 𝒜`, `k ∈ ℬ`
(две записи левой части).

## `StrongCarleson/FourierVecEvolution.lean` — шаг эволюции (D4)

```lean
theorem aestronglyMeasurable_Sdiag_circ {g : UnitAddCircle → L2}
    (hg : AEStronglyMeasurable g mT) :
    AEStronglyMeasurable (fun x => Sdiag (circ x) (g x)) mT
```
Измеримость `x ↦ 𝖲(circ x)(g x)` (предел частичных сумм по координатам).

```lean
def evoFam (a : ℂ) (x : UnitAddCircle) : L2 →L[ℂ] L2 :=
  (Sdiag (circ x)).comp (Tmob a).toContinuousLinearMap
theorem evoFam_apply (a : ℂ) (x : UnitAddCircle) (c : L2) :
    evoFam a x c = Sdiag (circ x) (Tmob a c)
theorem norm_evoFam (a : ℂ) (x : UnitAddCircle) (c : L2) : ‖evoFam a x c‖ = ‖c‖
theorem norm_evoFam_le (a : ℂ) (x : UnitAddCircle) (c : L2) : ‖evoFam a x c‖ ≤ 1 * ‖c‖
theorem aestronglyMeasurable_evoFam (a : ℂ) (g : UnitAddCircle → L2)
    (hg : AEStronglyMeasurable g mT) : AEStronglyMeasurable (fun x => evoFam a x (g x)) mT
```
Семейство `𝖲(circ x) 𝖳_a` на `ℓ²`.

```lean
def evoStep (a : ℂ) : H0 →ₗᵢ[ℂ] H0
theorem evoStep_ae (a : ℂ) (h : H0) :
    evoStep a h =ᵐ[mT] fun x => Sdiag (circ x) (Tmob a (h x))
theorem norm_evoStep_ae (a : ℂ) (h : H0) : ∀ᵐ x ∂mT, ‖evoStep a h x‖ = ‖h x‖
theorem evoStep_mulL (a : ℂ) {φ : UnitAddCircle → ℝ} {C : ℝ} (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) (h : H0) :
    evoStep a (mulL φ hφ C hC h) = mulL φ hφ C hC (evoStep a h)
theorem evoStep_smul_ae (a : ℂ) {ψ : UnitAddCircle → ℂ} {h h' : H0}
    (hh : h' =ᵐ[mT] fun x => ψ x • h x) :
    evoStep a h' =ᵐ[mT] fun x => ψ x • evoStep a h x
```
Шаг эволюции (6.1) как линейная изометрия `H0` (`toLinearMap` — это `ptOp (evoFam a) 1 …`);
сохранение поточечной нормы; перестановочность с умножением на скалярную функцию (в
`evoStep_smul_ae` функция `ψ` комплексная и произвольная).

```lean
theorem vecCoeff_evoStep_coord (a : ℂ) (n : ℤ) (h : H0) (m : ℕ) :
    (vecCoeff n (evoStep a h)) m = (Tmob a (vecCoeff (n - m - 1) h)) m
theorem evoStep_mem_Aplus (a : ℂ) {h : H0} (hh : h ∈ Asub) : evoStep a h ∈ Aplus
theorem evoStep_mem_Asub (a : ℂ) {h : H0} (hh : h ∈ Asub) : evoStep a h ∈ Asub
```
Действие на коэффициенты Фурье; `evoStep a` переводит `𝒜` в частоты `> 0`.

```lean
theorem poissonL_evoStep_monoVec (hz : ‖z‖ < 1) (a : ℂ) (n : ℕ) (c : L2) :
    poissonL z (evoStep a (monoVec n c)) = Sdiag z (Tmob a (poissonL z (monoVec n c)))
theorem poissonL_evoStep (hz : ‖z‖ < 1) (a : ℂ) {h : H0} (hh : h ∈ Asub) :
    poissonL z (evoStep a h) = Sdiag z (Tmob a (poissonL z h))
theorem norm_poissonL_evoStep_le (hz : ‖z‖ < 1) (a : ℂ) {h : H0} (hh : h ∈ Asub) :
    ‖poissonL z (evoStep a h)‖ ≤ ‖z‖ * ‖poissonL z h‖
```
**Эволюция значений**: при `h ∈ 𝒜` шаг действует на значение в точке `z` как `𝖲(z) 𝖳_a`;
следствие — сжатие `‖P[evoStep a h](z)‖ ≤ |z| ‖P[h](z)‖`.

## Замечания для следующих модулей

- Гипотезы `‖a‖ < 1` в этих модулях нет: при `‖a‖ ≥ 1` оператор `Tmob a` тождественный, и все
  утверждения о `evoStep a` остаются верными.
- Семейство (6.1): `V (j + 1) = evoStep (conj (α j)) (V j)`. Срезка индикатором `1_B` —
  `mulL (B.indicator 1) …`; перестановочность — `evoStep_mulL`.
- Для умножения на `√P_z` (реализация `L²(ω_z; ℓ²)` внутри `H0`, блупринт `s06.md`) подходит
  `mulL` с `φ x = Real.sqrt (poissonKernel 0 z (circ x))`; `‖mulL φ h‖² = P[‖h‖²](z)` следует из
  `norm_mulL_sq`.
- `Var_z(W) = poissonInt (‖W ·‖²) z − ‖poissonL z W‖²`; неотрицательность —
  `norm_poissonL_sq_le`.
- Условие абстрактной части леммы 6.2 с `r = ‖z‖` — `norm_poissonL_evoStep_le` вместе с
  `evoStep_mem_Asub`.
