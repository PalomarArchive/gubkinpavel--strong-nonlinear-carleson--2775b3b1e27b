# API: смещение на цепочке проходящих тестов (раздел 8, лемма 8.1)

Модули `StrongCarleson/DisplacementKernel.lean`, `DisplacementAnnuli.lean`, `DisplacementRegion.lean`,
`DisplacementChain.lean`, `Displacement.lean`. Пространство имён `StrongCarleson`.
Цепочка импортов: `DyadicSeparation, DyadicHyperbolic ← DisplacementKernel ← DisplacementAnnuli ←
DisplacementRegion ← DisplacementChain ← Displacement`; `Displacement` импортирует ещё `Motion`,
`MaxPrinciple`, `CountDefs`. В сигнатурах `HarmonicAt`, `HarmonicOnNhd` —
`InnerProductSpace.HarmonicAt`, `InnerProductSpace.HarmonicOnNhd`.
Все теоремы зависят только от `propext`, `Classical.choice`, `Quot.sound`.

Неявные переменные (`variable`): в `DisplacementRegion.lean` — `{𝒥 : Finset Arc} {η : ℝ} {z : ℂ}`;
в `DisplacementChain.lean` после определений констант — `{pstar : ℝ}`; в `Displacement.lean` —
`{pstar cstar σ q : ℝ}`, после `dispFn` ещё `{α : ℕ → ℂ} {N j : ℕ} {𝒥 : Finset Arc} {J₀ : Arc} {z : ℂ}`.
У теорем, помеченных **[hα]**, первый явный аргумент — `(hα : ∀ j, ‖α j‖ < 1)`.

Главное:

```lean
def dispRadius (pstar : ℝ) : ℝ := max rho0 (Real.arsinh (dispC pstar))
theorem rho0_le_dispRadius (pstar : ℝ) : rho0 ≤ dispRadius pstar
theorem displacement {pstar cstar : ℝ} (hp : 0 < pstar) (hp1 : pstar < 1) (hc : 0 < cstar) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ DisplacementBound pstar cstar (dispRadius pstar) ε₀
```

Свидетель `ε₀` в `displacement` — `dispEps pstar cstar`.

Константы (отличия от ориентира в задании — только в `C(η)`):
`η = dispEta p_* = p_*/(2(1+π)²)`, `C₁ = 1+π`, `A = dispA p_* = 8(1+π)/η`,
`C(η) = dispC p_* = A√(2/η) + (1+π)√A` (в задании пример `(2+π)(8C₁/η+2)√(2/η)`),
`ϱ = dispRadius p_* = max(ϱ₀, arsinh C(η))`, `c = dispCc c_* = min(c_*/2, 1)`,
`C = dispK c_* = 8(1+π)/c²`, `ε₀ = dispEps p_* c_* = min(1, (c_*/(4𝖧_ϱ))², p_*/(2(1+π)²C))`.

## `StrongCarleson/DisplacementKernel.lean` — сумма Пуассона `𝗵_𝒥`, гармоничность, (8.1), вторая часть (8.2)

```lean
def hker (𝒥 : Finset Arc) (z : ℂ) : ℝ := ∑ J ∈ 𝒥, J.len * (1 - ‖z‖ ^ 2) / ‖z - J.mid‖ ^ 2
```
Сумма Пуассона `𝗵_𝒥(z) = ∑_{J∈𝒥} |J|(1−|z|²)/|z−ζ_J|²`.

```lean
theorem re_add_div_sub {ζ : ℂ} (hζ : ‖ζ‖ = 1) (w : ℂ) :
    ((ζ + w) / (ζ - w)).re = (1 - ‖w‖ ^ 2) / ‖w - ζ‖ ^ 2
```
Ядро Пуассона как вещественная часть: `Re((ζ+w)/(ζ−w)) = (1−|w|²)/|w−ζ|²` при `|ζ| = 1` (верно и при `w = ζ`: обе части равны 0).

```lean
theorem hker_eq_sum_re (𝒥 : Finset Arc) (z : ℂ) :
    hker 𝒥 z = ∑ J ∈ 𝒥, J.len * ((J.mid + z) / (J.mid - z)).re
```
`𝗵_𝒥` — сумма `|J|·Re((ζ_J+z)/(ζ_J−z))` (для всех `z`).

```lean
theorem harmonicAt_hker {𝒥 : Finset Arc} {z : ℂ} (hz : ∀ J ∈ 𝒥, z ≠ J.mid) :
    HarmonicAt (hker 𝒥) z
```
`𝗵_𝒥` гармонична в каждой точке, не равной ни одной середине `ζ_J`.

```lean
theorem continuousAt_hker {𝒥 : Finset Arc} {z : ℂ} (hz : ∀ J ∈ 𝒥, z ≠ J.mid) :
    ContinuousAt (hker 𝒥) z
```
`𝗵_𝒥` непрерывна в каждой точке, не равной ни одной середине `ζ_J`.

```lean
theorem hker_eq_zero_of_norm_eq_one (𝒥 : Finset Arc) {z : ℂ} (hz : ‖z‖ = 1) : hker 𝒥 z = 0
```
`𝗵_𝒥 = 0` на единичной окружности.

```lean
theorem hker_nonneg (𝒥 : Finset Arc) {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ hker 𝒥 z
```
`𝗵_𝒥 ≥ 0` в замкнутом круге.

```lean
@[simp] theorem hker_empty (z : ℂ) : hker ∅ z = 0
```
`𝗵_∅ = 0` (simp).

```lean
theorem one_sub_norm_le_norm_sub_mid (J : Arc) (z : ℂ) : 1 - ‖z‖ ≤ ‖z - J.mid‖
```
`1 − |z| ≤ |z − ζ_J|`.

```lean
theorem sum_len_le_hker_center {𝒥 : Finset Arc} {J₀ : Arc} (h : ∀ J ∈ 𝒥, J ≤ J₀) :
    ∑ J ∈ 𝒥, J.len ≤ (1 + Real.pi) ^ 2 * J₀.len * hker 𝒥 J₀.center
```
Оценка (8.1): `∑|J| ≤ (1+π)²·|J₀|·𝗵_𝒥(z_{J₀})`, если все дуги `𝒥` лежат в `J₀`.

```lean
theorem hker_le_two_mul_div {𝒥 : Finset Arc} {z : ℂ} {y₀ : ℝ} (hz : ‖z‖ < 1)
    (hsum : ∑ J ∈ 𝒥, J.len ≤ y₀) : hker 𝒥 z ≤ 2 * y₀ / (1 - ‖z‖)
```
Оценка (8.2), вторая часть: `𝗵_𝒥(z) ≤ 2y₀/(1−|z|)`, если `∑|J| ≤ y₀`.

## `StrongCarleson/DisplacementAnnuli.lean` — первая часть (8.2): суммирование по кольцам

```lean
theorem sum_len_div_sq_annulus_le {𝒥 : Finset Arc} (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set)
    {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ J ∈ 𝒥, J.len ≤ ‖z - J.mid‖ ∧ ρ ≤ ‖z - J.mid‖ ∧ ‖z - J.mid‖ < 2 * ρ) :
    ∑ J ∈ 𝒥, J.len / ‖z - J.mid‖ ^ 2 ≤ 2 * (1 + Real.pi) / ρ
```
Одно кольцо: при `max(|J|,ρ) ≤ |z−ζ_J| < 2ρ` и попарной дизъюнктности `∑|J|/|z−ζ_J|² ≤ 2(1+π)/ρ`.

```lean
theorem sum_len_div_sq_le {z : ℂ} {r : ℝ} (hr : 0 < r) (M : ℕ) :
    ∀ 𝒥 : Finset Arc, (𝒥 : Set Arc).PairwiseDisjoint Arc.set →
      (∀ J ∈ 𝒥, J.len ≤ ‖z - J.mid‖ ∧ r ≤ ‖z - J.mid‖ ∧ ‖z - J.mid‖ < 2 ^ M * r) →
      ∑ J ∈ 𝒥, J.len / ‖z - J.mid‖ ^ 2 ≤ 4 * (1 + Real.pi) / r * (1 - (1 / 2) ^ M)
```
Конечное число колец (индукция по `M`): при `max(|J|,r) ≤ |z−ζ_J| < 2^M r` сумма `∑|J|/|z−ζ_J|²` не больше `(4(1+π)/r)(1−2^{−M})`.

```lean
theorem hker_le_of_dist {𝒥 : Finset Arc} (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) {z : ℂ}
    {r : ℝ} (hz : ‖z‖ < 1) (hr : 0 < r) (h : ∀ J ∈ 𝒥, J.len ≤ ‖z - J.mid‖ ∧ r ≤ ‖z - J.mid‖) :
    hker 𝒥 z ≤ 8 * (1 + Real.pi) * (1 - ‖z‖) / r
```
Оценка (8.2), первая часть: `𝗵_𝒥(z) ≤ 8(1+π)(1−|z|)/r`, если дуги попарно не пересекаются и `max(|J|,r) ≤ |z−ζ_J|` для всех `J ∈ 𝒥`.

## `StrongCarleson/DisplacementRegion.lean` — область `Ω`, её замыкание и граница, следствия (8.2)

```lean
def dispRegion (𝒥 : Finset Arc) (η : ℝ) : Set ℂ :=
  {z | ‖z‖ < 1 ∧ η < hker 𝒥 z ∧ ∀ J ∈ 𝒥, J.len < ‖z - J.mid‖}
```
Область `Ω` из доказательства леммы 8.1.

```lean
def dispRegionCl (𝒥 : Finset Arc) (η : ℝ) : Set ℂ :=
  {z | ‖z‖ < 1 ∧ η ≤ hker 𝒥 z ∧ ∀ J ∈ 𝒥, J.len ≤ ‖z - J.mid‖}
```
Множество `Ω'` с нестрогими неравенствами внутри открытого круга; содержит `closure Ω`.

```lean
theorem ne_mid_of_norm_lt_one (hz : ‖z‖ < 1) (J : Arc) : z ≠ J.mid
```
Точка открытого круга не равна середине `ζ_J`.

```lean
theorem ne_mid_of_len_le {J : Arc} (h : J.len ≤ ‖z - J.mid‖) : z ≠ J.mid
```
Точка на расстоянии `≥ |J|` от `ζ_J` не равна `ζ_J`.

```lean
theorem isOpen_dispRegion (𝒥 : Finset Arc) (η : ℝ) : IsOpen (dispRegion 𝒥 η)
```
`Ω` открыто.

```lean
theorem isBounded_dispRegion (𝒥 : Finset Arc) (η : ℝ) : Bornology.IsBounded (dispRegion 𝒥 η)
```
`Ω` ограничено.

```lean
theorem closure_dispRegion_subset (𝒥 : Finset Arc) (hη : 0 < η) :
    closure (dispRegion 𝒥 η) ⊆ dispRegionCl 𝒥 η
```
`closure Ω ⊆ Ω'`; в частности замыкание лежит в открытом круге.

```lean
theorem frontier_dispRegion_subset (𝒥 : Finset Arc) (hη : 0 < η)
    (hz : z ∈ frontier (dispRegion 𝒥 η)) :
    z ∈ dispRegionCl 𝒥 η ∧ (hker 𝒥 z = η ∨ ∃ J ∈ 𝒥, ‖z - J.mid‖ = J.len)
```
На границе `Ω` либо `𝗵_𝒥 = η`, либо `|z−ζ_J| = |J|` для некоторой `J ∈ 𝒥`.

```lean
theorem exists_nearest_mid (hη : 0 < η) (hz : z ∈ dispRegionCl 𝒥 η) :
    ∃ J ∈ 𝒥, ∀ J' ∈ 𝒥, ‖z - J.mid‖ ≤ ‖z - J'.mid‖
```
У точки `Ω'` есть ближайшая середина (в частности `𝒥 ≠ ∅`).

```lean
theorem dist_nearest_le (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) (hη : 0 < η)
    (hz : z ∈ dispRegionCl 𝒥 η) {J : Arc} (hJ : J ∈ 𝒥)
    (hmin : ∀ J' ∈ 𝒥, ‖z - J.mid‖ ≤ ‖z - J'.mid‖) :
    ‖z - J.mid‖ ≤ 8 * (1 + Real.pi) / η * (1 - ‖z‖)
```
(8.2): на `Ω'` расстояние до ближайшей середины `r ≤ 8(1+π)·y/η`, `y = 1−|z|`.

```lean
theorem depth_le {y₀ : ℝ} (hsum : ∑ J ∈ 𝒥, J.len ≤ y₀) (hη : 0 < η)
    (hz : z ∈ dispRegionCl 𝒥 η) : 1 - ‖z‖ ≤ 2 * y₀ / η
```
(8.2): на `Ω'` глубина `y = 1−|z| ≤ 2y₀/η`, если `∑|J| ≤ y₀`.

```lean
theorem nearest_of_dist_eq_len (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) {J : Arc}
    (hJ : J ∈ 𝒥) (hzJ : ‖z - J.mid‖ = J.len) : ∀ J' ∈ 𝒥, ‖z - J.mid‖ ≤ ‖z - J'.mid‖
```
Если `|z−ζ_J| = |J|` для дуги попарно дизъюнктного семейства, то `ζ_J` — ближайшая середина.

```lean
theorem hker_le_of_dist_eq_len (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set)
    (hz : z ∈ dispRegionCl 𝒥 η) {J : Arc} (hJ : J ∈ 𝒥) (hzJ : ‖z - J.mid‖ = J.len) :
    hker 𝒥 z ≤ 8 * (1 + Real.pi)
```
Если `z ∈ Ω'` и `|z−ζ_J| = |J|`, то `𝗵_𝒥(z) ≤ 8(1+π)`.

## `StrongCarleson/DisplacementChain.lean` — максимальные дуги, выбор дуги `K` на цепочке, константы `η`, `A`, `C(η)`, `ϱ`

```lean
def maxArcs (G : Finset Arc) : Finset Arc := G.filter fun J => Maximal (· ∈ G) J
```
Максимальные по включению дуги конечного семейства (под `open Classical`).

```lean
theorem mem_maxArcs {G : Finset Arc} {J : Arc} : J ∈ maxArcs G ↔ Maximal (· ∈ G) J
```
Принадлежность `maxArcs G`.

```lean
theorem maxArcs_subset (G : Finset Arc) : maxArcs G ⊆ G
```
`maxArcs G ⊆ G`.

```lean
theorem exists_le_mem_maxArcs {G : Finset Arc} {J : Arc} (hJ : J ∈ G) :
    ∃ K ∈ maxArcs G, J ≤ K
```
Каждая дуга семейства лежит в максимальной дуге семейства.

```lean
theorem pairwiseDisjoint_maxArcs (G : Finset Arc) :
    ((maxArcs G : Finset Arc) : Set Arc).PairwiseDisjoint Arc.set
```
Максимальные дуги попарно не пересекаются.

```lean
theorem sum_len_le_len {𝒥 : Finset Arc} (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set)
    {J₀ : Arc} (h : ∀ J ∈ 𝒥, J ≤ J₀) : ∑ J ∈ 𝒥, J.len ≤ J₀.len
```
Попарно дизъюнктные поддуги `J₀` имеют суммарную длину `≤ |J₀|`.

```lean
theorem exists_anc_len {J J₀ : Arc} (hJ : J ≤ J₀) {y : ℝ} (h1 : J.len ≤ y) (h2 : y ≤ J₀.len) :
    ∃ K : Arc, J ≤ K ∧ K ≤ J₀ ∧ y ≤ K.len ∧ K.len < 2 * y
```
Если `|J| ≤ y ≤ |J₀|`, `J ≤ J₀`, то на цепочке есть `K` с `y ≤ |K| < 2y`.

```lean
theorem exists_chain_arc {J J₀ : Arc} (hJ : J ≤ J₀) {y η A : ℝ} (hy : 0 < y) (hη : 0 < η)
    (hη2 : η ≤ 2) (hA : 2 ≤ A) (h1 : y ≤ 2 * J₀.len / η) (h2 : J.len ≤ A * y) :
    ∃ K : Arc, J ≤ K ∧ K ≤ J₀ ∧ η / 2 * y ≤ K.len ∧ K.len ≤ A * y
```
Выбор дуги `K` (три случая рукописи вместе): при `y ≤ 2|J₀|/η`, `|J| ≤ A y` на цепочке есть `K` с `(η/2)y ≤ |K| ≤ A y`.

```lean
theorem sinh_hdist_center_le {J K : Arc} (hJK : J ≤ K) {z : ℂ} (hz : ‖z‖ < 1) {η A : ℝ}
    (hη : 0 < η) (hA : 0 ≤ A) (hr : ‖z - J.mid‖ ≤ A * (1 - ‖z‖))
    (hK1 : η / 2 * (1 - ‖z‖) ≤ K.len) (hK2 : K.len ≤ A * (1 - ‖z‖)) :
    Real.sinh (hdist z K.center) ≤ A * Real.sqrt (2 / η) + (1 + Real.pi) * Real.sqrt A
```
Если `|z−ζ_J| ≤ A y`, `J ≤ K`, `(η/2)y ≤ |K| ≤ A y` (`y = 1−|z|`), то `sinh β(z,z_K) ≤ A√(2/η) + (1+π)√A`.

```lean
def dispEta (pstar : ℝ) : ℝ := pstar / (2 * (1 + Real.pi) ^ 2)
```
Уровень `η = p_*/(2(1+π)²)`.

```lean
def dispA (pstar : ℝ) : ℝ := 8 * (1 + Real.pi) / dispEta pstar
```
Константа `A = 8(1+π)/η` из (8.2).

```lean
def dispC (pstar : ℝ) : ℝ :=
  dispA pstar * Real.sqrt (2 / dispEta pstar) + (1 + Real.pi) * Real.sqrt (dispA pstar)
```
Константа `C(η) = A√(2/η) + (1+π)√A`, оценка `sinh β(z,z_K)`.

```lean
def dispRadius (pstar : ℝ) : ℝ := max rho0 (Real.arsinh (dispC pstar))
```
Радиус `ϱ = max(ϱ₀, arsinh C(η))` леммы 8.1; зависит только от `p_*`.

```lean
theorem rho0_le_dispRadius (pstar : ℝ) : rho0 ≤ dispRadius pstar
```
`ϱ₀ ≤ ϱ`.

```lean
theorem dispRadius_nonneg (pstar : ℝ) : 0 ≤ dispRadius pstar
```
`ϱ ≥ 0`.

```lean
theorem dispEta_pos (hp : 0 < pstar) : 0 < dispEta pstar
```
`η > 0`.

```lean
theorem dispEta_le_one (hp1 : pstar < 1) : dispEta pstar ≤ 1
```
`η ≤ 1`.

```lean
theorem sq_mul_dispEta (pstar : ℝ) : (1 + Real.pi) ^ 2 * dispEta pstar = pstar / 2
```
`(1+π)²η = p_*/2`.

```lean
theorem two_le_dispA (hp : 0 < pstar) (hp1 : pstar < 1) : 2 ≤ dispA pstar
```
`A ≥ 2`.

```lean
theorem hdist_le_dispRadius_of_sinh_le {z w : ℂ} (h : Real.sinh (hdist z w) ≤ dispC pstar) :
    hdist z w ≤ dispRadius pstar
```
Из `sinh β(z,w) ≤ C(η)` следует `β(z,w) ≤ ϱ`.

```lean
theorem exists_chain_arc_hdist_le (hp : 0 < pstar) (hp1 : pstar < 1) {𝒥 : Finset Arc}
    (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) {J₀ : Arc} (hle : ∀ J ∈ 𝒥, J ≤ J₀) {z : ℂ}
    (hz : z ∈ dispRegionCl 𝒥 (dispEta pstar)) :
    ∃ J ∈ 𝒥, ∃ K : Arc, J ≤ K ∧ K ≤ J₀ ∧ hdist z K.center ≤ dispRadius pstar
```
Выбор `K`: каждая точка `Ω'` лежит на гиперболическом расстоянии `≤ ϱ` от центра дуги `K` цепочки от `J₀` до некоторой `J ∈ 𝒥`.

```lean
theorem hdist_le_dispRadius_of_dist_eq_len (hp : 0 < pstar) (hp1 : pstar < 1) {𝒥 : Finset Arc}
    (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) {z : ℂ}
    (hz : z ∈ dispRegionCl 𝒥 (dispEta pstar)) {J : Arc} (hJ : J ∈ 𝒥)
    (hzJ : ‖z - J.mid‖ = J.len) : hdist z J.center ≤ dispRadius pstar
```
На части границы `|z−ζ_J| = |J|`: `β(z,z_J) ≤ ϱ`.

## `StrongCarleson/Displacement.lean` — гармоническое сравнение, константы `c`, `C`, `ε₀`, итоговая теорема

```lean
def dispCc (cstar : ℝ) : ℝ := min (cstar / 2) 1
```
Константа `c = min(c_*/2, 1)` для явной формы (2.8).

```lean
def dispK (cstar : ℝ) : ℝ := 8 * (1 + Real.pi) / dispCc cstar ^ 2
```
Константа `C = 8(1+π)/c²` гармонического сравнения.

```lean
def dispEps (pstar cstar : ℝ) : ℝ :=
  min 1 (min ((cstar / (4 * harnackConst (dispRadius pstar))) ^ 2)
    (pstar / (2 * (1 + Real.pi) ^ 2 * dispK cstar)))
```
Константа `ε₀ = min(1, (c_*/(4𝖧_ϱ))², p_*/(2(1+π)²C))` леммы 8.1.

```lean
theorem dispCc_pos (hc : 0 < cstar) : 0 < dispCc cstar
```
`c > 0`.

```lean
theorem dispCc_le_one (cstar : ℝ) : dispCc cstar ≤ 1
```
`c ≤ 1`.

```lean
theorem dispK_pos (hc : 0 < cstar) : 0 < dispK cstar
```
`C > 0`.

```lean
theorem dispEps_pos (hp : 0 < pstar) (hc : 0 < cstar) : 0 < dispEps pstar cstar
```
`ε₀ > 0`.

```lean
theorem dispEps_le_one (pstar cstar : ℝ) : dispEps pstar cstar ≤ 1
```
`ε₀ ≤ 1`.

```lean
theorem Psi_pos (hσ : 0 < σ) : 0 < Psi σ
```
`Ψ(σ) > 0` при `σ > 0`.

```lean
theorem two_harnackConst_mul_Psi_le (hp : 0 < pstar) (hc : 0 < cstar) (hσ : 0 < σ)
    (hqε : q ≤ dispEps pstar cstar * σ) :
    2 * harnackConst (dispRadius pstar) * Psi q ≤ cstar / 2 * Psi σ
```
Выбор `ε₀` поглощает движение леммы 7.2: `2𝖧_ϱΨ(q) ≤ (c_*/2)Ψ(σ)` при `q ≤ ε₀σ`.

```lean
def dispFn (α : ℕ → ℂ) (N j : ℕ) (q σ pstar cstar : ℝ) (𝒥 : Finset Arc) (J₀ : Arc) : ℂ → ℝ :=
  hker 𝒥 - (fun _ => dispEta pstar) - (dispK cstar / σ) • motionFn α N j q J₀
```
Функция `𝗵_𝒥 − η − (C/σ)𝖡` гармонического сравнения; `𝖡` — `motionFn` в корне `J₀`.

```lean
theorem dispFn_apply (α : ℕ → ℂ) (N j : ℕ) (q σ pstar cstar : ℝ) (𝒥 : Finset Arc) (J₀ : Arc)
    (z : ℂ) : dispFn α N j q σ pstar cstar 𝒥 J₀ z =
      hker 𝒥 z - dispEta pstar - dispK cstar / σ * motionFn α N j q J₀ z
```
Значение `dispFn` в точке (`rfl`).

```lean
theorem center_mem_dispRegion {η : ℝ} (hlt : ∀ J ∈ 𝒥, 2 * J.len ≤ J₀.len)
    (h : η < hker 𝒥 J₀.center) : J₀.center ∈ dispRegion 𝒥 η
```
`z_{J₀} ∈ Ω`, если `𝗵_𝒥(z_{J₀}) > η` и `2|J| ≤ |J₀|` для всех `J ∈ 𝒥`.

```lean
theorem Dmis_le_of_mem_dispRegionCl (hp : 0 < pstar) (hp1 : pstar < 1)
    (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) (hle : ∀ J ∈ 𝒥, J ≤ J₀)
    (hpass : ∀ J ∈ 𝒥, ∀ K : Arc, J ≤ K → K ≤ J₀ → Passes α N (dispRadius pstar) q j K)
    (hz : z ∈ dispRegionCl 𝒥 (dispEta pstar)) : Dmis α N j z ≤ q
```
`𝒟_j ≤ q` на `Ω'` (тест проходит на дуге `K` цепочки с `β(z,z_K) ≤ ϱ`).

```lean
theorem dd_le_motionFn_of_Dmis_le (hz : ‖z‖ ≤ 1) (h : Dmis α N j z ≤ q) :
    dd (fwd α j J₀.center) (fwd α j z) ≤ motionFn α N j q J₀ z
```
**[hα]** Где `𝒟_j ≤ q`, там `𝖡 ≥ d(𝔭,u_j)`.

```lean
theorem sq_mul_le_dd_of_dist_eq_len (hj : j ≤ N) (hp : 0 < pstar) (hp1 : pstar < 1)
    (hc : 0 < cstar) (hσ : 0 < σ) (hq : 0 < q) (hqε : q ≤ dispEps pstar cstar * σ)
    (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) (hz : z ∈ dispRegionCl 𝒥 (dispEta pstar))
    {J : Arc} (hJ : J ∈ 𝒥) (hzJ : ‖z - J.mid‖ = J.len)
    (hpass : Passes α N (dispRadius pstar) q j J)
    (hfar : cstar * Psi σ ≤ hdist (fwd α j J.center) (fwd α j J₀.center)) :
    dispCc cstar ^ 2 * σ ≤ dd (fwd α j J₀.center) (fwd α j z)
```
**[hα]** На части границы `|z−ζ_J| = |J|`: `d(𝔭,u_j(z)) ≥ c²σ` (лемма 7.2, условие (2), `dd_ge_of_hdist_ge`).

```lean
theorem harmonicOnNhd_dispFn (hj : j ≤ N) (hp : 0 < pstar) (q σ cstar : ℝ) (𝒥 : Finset Arc)
    (J₀ : Arc) : HarmonicOnNhd (dispFn α N j q σ pstar cstar 𝒥 J₀)
      (closure (dispRegion 𝒥 (dispEta pstar)))
```
**[hα]** `dispFn` гармонична в окрестности `closure Ω`.

```lean
theorem dispFn_frontier_le (hj : j ≤ N) (hp : 0 < pstar) (hp1 : pstar < 1) (hc : 0 < cstar)
    (hσ : 0 < σ) (hq : 0 < q) (hqε : q ≤ dispEps pstar cstar * σ)
    (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) (hle : ∀ J ∈ 𝒥, J ≤ J₀)
    (hpass : ∀ J ∈ 𝒥, ∀ K : Arc, J ≤ K → K ≤ J₀ → Passes α N (dispRadius pstar) q j K)
    (hfar : ∀ J ∈ 𝒥, cstar * Psi σ ≤ hdist (fwd α j J.center) (fwd α j J₀.center))
    (hz : z ∈ frontier (dispRegion 𝒥 (dispEta pstar))) :
    dispFn α N j q σ pstar cstar 𝒥 J₀ z ≤ 0
```
**[hα]** `𝗵_𝒥 ≤ η + (C/σ)𝖡` на границе `Ω`.

```lean
theorem hker_center_le (hj : j ≤ N) (hp : 0 < pstar) (hp1 : pstar < 1) (hc : 0 < cstar)
    (hσ : 0 < σ) (hq : 0 < q) (hqε : q ≤ dispEps pstar cstar * σ)
    (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) (hle : ∀ J ∈ 𝒥, J ≤ J₀)
    (hpass : ∀ J ∈ 𝒥, ∀ K : Arc, J ≤ K → K ≤ J₀ → Passes α N (dispRadius pstar) q j K)
    (hfar : ∀ J ∈ 𝒥, cstar * Psi σ ≤ hdist (fwd α j J.center) (fwd α j J₀.center)) :
    hker 𝒥 J₀.center ≤ dispEta pstar + dispK cstar * dispEps pstar cstar
```
**[hα]** Принцип максимума: `𝗵_𝒥(z_{J₀}) ≤ η + Cε₀`.

```lean
theorem sum_len_le_of_passing (hj : j ≤ N) (hp : 0 < pstar) (hp1 : pstar < 1) (hc : 0 < cstar)
    (hσ : 0 < σ) (hq : 0 < q) (hqε : q ≤ dispEps pstar cstar * σ)
    (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) (hle : ∀ J ∈ 𝒥, J ≤ J₀)
    (hpass : ∀ J ∈ 𝒥, ∀ K : Arc, J ≤ K → K ≤ J₀ → Passes α N (dispRadius pstar) q j K)
    (hfar : ∀ J ∈ 𝒥, cstar * Psi σ ≤ hdist (fwd α j J.center) (fwd α j J₀.center)) :
    ∑ J ∈ 𝒥, J.len ≤ pstar * J₀.len
```
**[hα]** Лемма 8.1 для попарно дизъюнктного семейства: `∑|J| ≤ p_*|J₀|`.

```lean
theorem displacement {pstar cstar : ℝ} (hp : 0 < pstar) (hp1 : pstar < 1) (hc : 0 < cstar) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ DisplacementBound pstar cstar (dispRadius pstar) ε₀
```
**Лемма 8.1.** Существует `ε₀ ∈ (0,1]` с `DisplacementBound p_* c_* (dispRadius p_*) ε₀`.

## Замечания

- Формулировки `DisplacementBound` (в `CountDefs.lean`) и `displacement` не менялись, дополнительных
  гипотез нет. Замкнутость `𝒯` относительно предков в `DisplacementBound` не требуется и не
  используется: условие (1) наложено на все дуги `K` с `J ≤ K ≤ J₀`, а `𝒥` — максимальные элементы
  самого множества «хороших» дуг `G ⊆ 𝒯`.
- Три случая выбора `K` (`y > y₀`, `y < |J|`, иначе) сведены к одному утверждению
  `exists_chain_arc`: `(η/2)y ≤ |K| ≤ A y`; отсюда единая оценка `sinh_hdist_center_le`. Поэтому
  `C(η)` отличается от примера в задании. Случай границы `|z−ζ_J| = |J|` — та же оценка с `K = J`.
- Функция `𝖡` — это `motionFn α N j q J₀` из `Motion.lean`; её гармоничность и `𝖡(z₀) ≤ q` взяты оттуда.
- `𝗵_𝒥` определена для всех `z` (в полюсах слагаемое равно `0` по соглашению `x/0 = 0`); тождество
  `hker_eq_sum_re` верно всюду, гармоничность и непрерывность — вне полюсов.
- Принцип максимума применяется в форме `harmonic_le_of_frontier_le` (гармоничность в окрестности
  `closure Ω`), как в `blueprint/api/Harnack.md`.
- `Psi_pos` объявлена в `Displacement.lean` (в `HyperbolicRr.lean` её нет).
