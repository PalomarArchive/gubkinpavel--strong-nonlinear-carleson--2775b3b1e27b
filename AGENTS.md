# Инструкции для агентов

Действующие правила проекта записаны в `CLAUDE.md`, рабочий план и таблица состояния — в
`PLAN.md`. Формат Palomar и общие требования те же, что в
`../weak nonlinear Carleson/AGENTS.md`.

Кратко:

- Формулировки правятся только в `scripts/Statements.lean.in`; затем
  `python3 scripts/generate-statements.py`.
- Сборка: `scripts/lb.sh [цель]` (последовательный `lake build` под блокировкой).
  Несколько сборок одновременно не запускать.
- В `StrongCarleson/`, `WeakCarleson/` и `Solution.lean` нет `sorry`, `admit`, новых аксиом и
  `native_decide`. Модули `WeakCarleson/` не изменять.
- Каждый файл Lean начинается с `module`; не длиннее примерно 400 строк, доказательство — не
  длиннее примерно 80 строк.
- Пробелы рукописи записываются в `blueprint/gaps.md`.
- Удалённый репозиторий приватный (`gubkinpavel/strong-nonlinear-carleson`); пушить только по
  запросу пользователя. Не делать его публичным и не отправлять в Palomar без явного запроса.
