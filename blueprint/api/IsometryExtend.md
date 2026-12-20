# API: `StrongCarleson.IsometryExtend`

Файл `StrongCarleson/IsometryExtend.lean`. Продолжение изометрии с тотального семейства
(абстрактный шаг доказательства леммы 4.3 (ii)). Импорт: только `Mathlib`. Пространство имён
`StrongCarleson`.

Общий контекст:

```lean
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {ι : Type*}
```

Полнота требуется только от `K` и только в теореме существования; `H` может быть неполным.

```lean
theorem inner_linearCombination_linearCombination (f : ι → H) (c d : ι →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ f c, Finsupp.linearCombination ℂ f d⟫_ℂ =
      c.sum fun i ci => d.sum fun j dj => conj ci * dj * ⟪f i, f j⟫_ℂ
```
Скалярное произведение двух конечных линейных комбинаций через ядро Грама.

```lean
theorem norm_linearCombination_eq_of_inner_eq {f : ι → H} {g : ι → K}
    (hfg : ∀ i j, ⟪g i, g j⟫_ℂ = ⟪f i, f j⟫_ℂ) (c : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ g c‖ = ‖Finsupp.linearCombination ℂ f c‖
```
Равные ядра Грама дают равные нормы линейных комбинаций.

```lean
theorem exists_linearIsometry_of_inner_eq [CompleteSpace K] {f : ι → H} {g : ι → K}
    (hfg : ∀ i j, ⟪g i, g j⟫_ℂ = ⟪f i, f j⟫_ℂ)
    (hf : (Submodule.span ℂ (Set.range f)).topologicalClosure = ⊤) :
    ∃ T : H →ₗᵢ[ℂ] K, ∀ i, T (f i) = g i
```
Главная теорема: линейная изометрия `T` с `T (f i) = g i`. Построение —
`LinearMap.extendOfIsometry` из Mathlib для `Finsupp.linearCombination ℂ g` вдоль
`Finsupp.linearCombination ℂ f`.

```lean
theorem continuousLinearMap_ext_of_dense_span {f : ι → H}
    (hf : (Submodule.span ℂ (Set.range f)).topologicalClosure = ⊤) {S T : H →L[ℂ] K}
    (h : ∀ i, S (f i) = T (f i)) : S = T
```
Единственность: непрерывные линейные отображения, совпадающие на `f i`, равны.

```lean
theorem linearIsometry_ext_of_dense_span {f : ι → H}
    (hf : (Submodule.span ℂ (Set.range f)).topologicalClosure = ⊤) {S T : H →ₗᵢ[ℂ] K}
    (h : ∀ i, S (f i) = T (f i)) : S = T
```
То же для линейных изометрий.

Соглашение Mathlib: `⟪x, y⟫_ℂ` сопряжённо-линейно по первому аргументу. Гипотеза `hfg`
записана в порядке `⟪g i, g j⟫ = ⟪f i, f j⟫`, как в задании.
