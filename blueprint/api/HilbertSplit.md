# API: `StrongCarleson.HilbertSplit`

Файл `StrongCarleson/HilbertSplit.lean`. Абстрактная гильбертова часть леммы 6.2 (абзацы
«Evolution between cuts» и «Decoupling»). Импорт: только `Mathlib`. Пространство имён
`StrongCarleson`.

Общий контекст: `{H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]`. Полнота `H` не
требуется; вместо замкнутости подпространств используются инстансы
`[A₀.HasOrthogonalProjection]`, `[A.HasOrthogonalProjection]`. Для замкнутого подпространства
полного `H` инстанс получается так:

```lean
haveI : CompleteSpace A := hA.completeSpace_coe   -- hA : IsClosed (A : Set H)
-- далее `A.HasOrthogonalProjection` находится автоматически (`inferInstance`)
```

Проекция `Π_L` — это `L.starProjection : H →L[ℂ] H` (`Submodule.starProjection`).

## Вспомогательные леммы о проекциях

```lean
theorem inner_starProjection_of_mem_left (L : Submodule ℂ H) [L.HasOrthogonalProjection]
    {u : H} (hu : u ∈ L) (y : H) : ⟪u, L.starProjection y⟫_ℂ = ⟪u, y⟫_ℂ
```
Для `u ∈ L` скалярное произведение с `Π_L y` равно скалярному произведению с `y`.

```lean
theorem re_inner_starProjection_self (L : Submodule ℂ H) [L.HasOrthogonalProjection] (x : H) :
    RCLike.re ⟪L.starProjection x, x⟫_ℂ = ‖L.starProjection x‖ ^ 2
```

```lean
theorem norm_sub_starProjection_le (L : Submodule ℂ H) [L.HasOrthogonalProjection] (x : H) :
    ‖x - L.starProjection x‖ ≤ ‖x‖
```

```lean
theorem norm_sub_starProjection_sq (L : Submodule ℂ H) [L.HasOrthogonalProjection] (x : H) :
    ‖x - L.starProjection x‖ ^ 2 = ‖x‖ ^ 2 - ‖L.starProjection x‖ ^ 2
```
Теорема Пифагора для `(1 − Π_L) x`.

```lean
theorem norm_starProjection_le_of_le {A₀ A : Submodule ℂ H} [A₀.HasOrthogonalProjection]
    [A.HasOrthogonalProjection] (h : A₀ ≤ A) (x : H) :
    ‖A₀.starProjection x‖ ≤ ‖A.starProjection x‖
```
Пункт 4 задания: `‖Π_{A₀} x‖ ≤ ‖Π_A x‖` при `A₀ ≤ A`. Вторая половина `‖Π_A x‖ ≤ ‖x‖` — это
лемма Mathlib `Submodule.norm_starProjection_apply_le (K) (v) : ‖K.starProjection v‖ ≤ ‖v‖`.

```lean
theorem norm_starProjection_le_map (L : Submodule ℂ H) [L.HasOrthogonalProjection]
    (M : H →ₗᵢ[ℂ] H) (hM : ∀ h ∈ L, M h ∈ L) (x : H) :
    ‖L.starProjection x‖ ≤ ‖L.starProjection (M x)‖
```
Если изометрия `M` переводит `L` в себя, то `‖Π_L x‖ ≤ ‖Π_L (M x)‖`.

## Структура `SplitStep`

```lean
structure SplitStep (A₀ A : Submodule ℂ H) [A₀.HasOrthogonalProjection]
    (M : H →ₗᵢ[ℂ] H) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  map_mem : ∀ h ∈ A, M h ∈ A
  map_mem₀ : ∀ h ∈ A₀, M h ∈ A₀
  contract : ∀ h ∈ A, ‖M h - A₀.starProjection (M h)‖ ≤ r * ‖h - A₀.starProjection h‖
```
Условия (h1)–(h3) задания плюс `0 ≤ r`. Включение `A₀ ≤ A` и оценка `r ≤ 1` в структуру не
входят и в теоремах ниже не используются.

Контекст: `{A₀ A : Submodule ℂ H} [A₀.HasOrthogonalProjection] {M M' : H →ₗᵢ[ℂ] H} {r r' : ℝ}`.

```lean
theorem SplitStep.norm_starProjection₀_le (hs : SplitStep A₀ A M r) (x : H) :
    ‖A₀.starProjection x‖ ≤ ‖A₀.starProjection (M x)‖
```
Монотонность `𝖿` (лемма 6.2 (b)).

```lean
theorem SplitStep.norm_starProjection_le [A.HasOrthogonalProjection] (hs : SplitStep A₀ A M r)
    (x : H) : ‖A.starProjection x‖ ≤ ‖A.starProjection (M x)‖
```
Монотонность `𝗍` (лемма 6.2 (b)).

```lean
protected theorem SplitStep.id : SplitStep A₀ A LinearIsometry.id 1
```

```lean
theorem SplitStep.comp (hs : SplitStep A₀ A M r) (hs' : SplitStep A₀ A M' r') :
    SplitStep A₀ A (M'.comp M) (r' * r)
```
Композиция шагов: множители перемножаются.

## Расщепление

```lean
theorem decouple_real_aux {a b c t n r : ℝ} (ht : 0 ≤ t)
    (hn : 0 ≤ n) (hr : 0 ≤ r) (hc : c ≤ r * a * b) (ht2 : t ^ 2 = a ^ 2 + 2 * c + b ^ 2)
    (hS : a ^ 2 + b ^ 2 ≤ t * n) : a ^ 2 + b ^ 2 ≤ (1 + r) * n ^ 2
```
Вещественный шаг рассуждения (`S ≤ (1 + r)‖y‖²`).

```lean
theorem SplitStep.decouple {A₀ A : Submodule ℂ H} [A₀.HasOrthogonalProjection]
    [A.HasOrthogonalProjection] {M : H →ₗᵢ[ℂ] H} {r : ℝ} (hs : SplitStep A₀ A M r) (x : H) :
    ‖A.starProjection x‖ ^ 2 - ‖A₀.starProjection (M x)‖ ^ 2 ≤ r * ‖x‖ ^ 2
```
Абстрактная форма леммы 6.2 (c): `𝗍_a − 𝖿_b ≤ r·𝗀`.

## Конечные композиции и последовательности

```lean
def compFam (Mfam : ℕ → H →ₗᵢ[ℂ] H) (a : ℕ) : ℕ → H →ₗᵢ[ℂ] H
  | 0 => LinearIsometry.id
  | n + 1 => (Mfam (a + n)).comp (compFam Mfam a n)
```
`compFam Mfam a n = Mfam (a+n−1) ∘ ⋯ ∘ Mfam a`.

```lean
@[simp] theorem compFam_zero (Mfam : ℕ → H →ₗᵢ[ℂ] H) (a : ℕ) :
    compFam Mfam a 0 = LinearIsometry.id
theorem compFam_succ (Mfam : ℕ → H →ₗᵢ[ℂ] H) (a n : ℕ) :
    compFam Mfam a (n + 1) = (Mfam (a + n)).comp (compFam Mfam a n)
```

```lean
theorem compFam_apply_seq {Mfam : ℕ → H →ₗᵢ[ℂ] H} {V : ℕ → H} {a : ℕ} :
    ∀ n : ℕ, (∀ j, a ≤ j → j < a + n → V (j + 1) = Mfam j (V j)) →
      V (a + n) = compFam Mfam a n (V a)
```

```lean
theorem SplitStep.compFam {A₀ A : Submodule ℂ H} [A₀.HasOrthogonalProjection]
    {Mfam : ℕ → H →ₗᵢ[ℂ] H} {r : ℝ} {a : ℕ} :
    ∀ n : ℕ, (∀ j, a ≤ j → j < a + n → SplitStep A₀ A (Mfam j) r) →
      SplitStep A₀ A (StrongCarleson.compFam Mfam a n) (r ^ n)
```
Композиция `n` шагов с множителем `r` — шаг с множителем `r ^ n` (условие `r ≤ 1` не нужно).

```lean
theorem SplitStep.exists_seq {A₀ A : Submodule ℂ H} [A₀.HasOrthogonalProjection]
    {Mfam : ℕ → H →ₗᵢ[ℂ] H} {r : ℝ} {V : ℕ → H} {a b : ℕ} (hab : a ≤ b)
    (hs : ∀ j, a ≤ j → j < b → SplitStep A₀ A (Mfam j) r)
    (hV : ∀ j, a ≤ j → j < b → V (j + 1) = Mfam j (V j)) :
    ∃ M : H →ₗᵢ[ℂ] H, SplitStep A₀ A M (r ^ (b - a)) ∧ V b = M (V a)
```

Итоговые неравенства. Контекст: `{A₀ A : Submodule ℂ H} [A₀.HasOrthogonalProjection]
{Mfam : ℕ → H →ₗᵢ[ℂ] H} {r : ℝ} {V : ℕ → H} {a b : ℕ}`. Гипотезы о шагах и о рекурсии нужны
только при `a ≤ j < b`.

```lean
theorem norm_seq_eq (hab : a ≤ b) (hV : ∀ j, a ≤ j → j < b → V (j + 1) = Mfam j (V j)) :
    ‖V b‖ = ‖V a‖
```

```lean
theorem SplitStep.seq_norm_starProjection₀_le (hab : a ≤ b)
    (hs : ∀ j, a ≤ j → j < b → SplitStep A₀ A (Mfam j) r)
    (hV : ∀ j, a ≤ j → j < b → V (j + 1) = Mfam j (V j)) :
    ‖A₀.starProjection (V a)‖ ≤ ‖A₀.starProjection (V b)‖
```

```lean
theorem SplitStep.seq_norm_starProjection_le [A.HasOrthogonalProjection] (hab : a ≤ b)
    (hs : ∀ j, a ≤ j → j < b → SplitStep A₀ A (Mfam j) r)
    (hV : ∀ j, a ≤ j → j < b → V (j + 1) = Mfam j (V j)) :
    ‖A.starProjection (V a)‖ ≤ ‖A.starProjection (V b)‖
```

```lean
theorem SplitStep.seq_decouple [A.HasOrthogonalProjection] (hab : a ≤ b)
    (hs : ∀ j, a ≤ j → j < b → SplitStep A₀ A (Mfam j) r)
    (hV : ∀ j, a ≤ j → j < b → V (j + 1) = Mfam j (V j)) :
    ‖A.starProjection (V a)‖ ^ 2 - ‖A₀.starProjection (V b)‖ ^ 2 ≤ r ^ (b - a) * ‖V a‖ ^ 2
```
Лемма 6.2 (c) в абстрактном виде.

## Замечание о доказательстве

Подпространство `M A` и проекция `Π_{M A}` в коде не вводятся. Вместо `P₁ y = Π_{M A}(M x)`
используется равный ему вектор `u = M (Π_A x)`: нужны только тождества `‖u‖ = ‖Π_A x‖` и
`re ⟪u, M x⟫ = ‖Π_A x‖²`, которые следуют из изометричности `M`. Монотонность доказана через
неравенство Коши — Буняковского: `‖Π_L x‖² = re ⟪M Π_L x, Π_L (M x)⟫`. Порядок шагов
рукописи сохранён, формулировки не изменены.
