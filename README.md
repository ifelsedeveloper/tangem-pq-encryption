# Tangem PQ — математика одного аккаунта

Самостоятельный исследовательский проект. Один 40-байтный `PK`, одна подпись
leanSPHINCS:160-v1 длиной 6 772 байта. Входом для карты служит дайджест
операции; полученная ECDSA-подпись не включается в выходной формат.

**Статус:** Lean воспроизводит эталонную подпись и доказывает равенство
сборки эталону в модели идеального WitnessPRF. Защищённого локального
ключа вычисления `ek` пока нет. Не использовать для реальных средств.

## Проверка

Lean 4 через `elan`, без внешних библиотек Lean:

```sh
cd lean
lake build
.lake/build/bin/vectors
lean -DwarningAsError=true TangemPQ.lean
```

Отдельно из корня проекта, для TypeScript-адаптера:

```sh
npm ci --ignore-scripts
npm run typecheck
npm test
```

## Где смотреть

- `lean/PQ/Card.lean` — привязка к аккаунту и проверка ECDSA/secp256k1.
- `lean/PQ/Sphincs.lean` — генерация ключа, выбор позиций, FORS, WOTS+C,
  гипердерево, кодирование и проверка без ключа карты.
- `lean/PQ/Witness.lean` — `setup`, `issue`, `eval`, `assemble`, `finish`
  и теорема `same_bytes`. `lean/Vectors.lean` — исполняемые тесты.
- `lean/README.md` — формулы, предположения, лимиты и источники.
- [Tangem-leanSPHINCS.pdf](lean/Tangem-leanSPHINCS.pdf) — алгоритм, результат
  доказательства и ограничения на одной странице. Пересборка на macOS:
  `cd lean && swift Brief.swift`.
- `src/pq/tangem.ts` — граница мобильного SDK, без подключения к Lean.
  Тесты используют программную карту, а не реальную NFC-сессию.
