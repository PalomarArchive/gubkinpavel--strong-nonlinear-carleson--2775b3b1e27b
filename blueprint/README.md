# Блупринт

Развёрнутые доказательства разделов 2–12 рукописи `strong Carleson/strong Carleson.tex` (раздел 12, прежний раздел 13, описан в файле `s13.md`) при общем
`1 ≤ p < ∞`, с явными константами и с формулировками в том виде, в каком они записываются
в Lean. Файлы: `s02.md` … `s11.md`, `s13.md`, `constants.md` (порядок выбора констант),
`gaps.md` (пробелы и исправления), `review-checklist.md` (проверка формулировок человеком).

Соглашения, общие для всех файлов.

- Пространство имён `StrongCarleson`. Точки круга — `z : ℂ` с гипотезой `‖z‖ < 1` или
  `‖z‖ ≤ 1`. Окружность — `UnitAddCircle`, мера `m = AddCircle.haarAddCircle`, `circ x = e(x)`.
- Гармоничность: `InnerProductSpace.HarmonicOnNhd f (closedBall 0 1)` из Mathlib. Все
  скалярные гармонические функции рукописи — конечные суммы `c·log‖f‖` с `f` аналитической
  без нулей в окрестности замкнутого круга (`AnalyticAt.harmonicAt_log_norm`) или
  вещественные части аналитических функций (`AnalyticAt.harmonicAt_re`).
- Формула Пуассона: `HarmonicOnNhd.circleAverage_poissonKernel_smul`,
  `Real.circleAverage (poissonKernel 0 w • f) 0 r = f w` при `‖w‖ < r`.
- Неравенство о среднем (решение 3 плана): `SubMean V` означает
  `V w ≤ Real.circleAverage (poissonKernel 0 w • V) 0 r` при `‖w‖ < r < 1` (и при `r = 1`,
  где это нужно); `SuperMean V := SubMean (−V)`.
- Гармоническая мера и интеграл Пуассона граничной функции `φ : UnitAddCircle → E`:
  `poissonInt φ w = ∫ x, poissonKernel 0 w (circ x) • φ x ∂m`.
- Пометка **[проверено]** — шаг рукописи перепроверен с явными константами при написании
  блупринта; **[уточнение]** — рукопись сжата, здесь дан развёрнутый аргумент;
  **[изменение]** — формулировка или константа отличается от рукописи (без изменения
  теорем `Challenge.lean`).
