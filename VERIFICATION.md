# 复现与核验 / Reproduction and verification

> **核验日期**：`2026-12-26`（UTC）  
> **核验范围**：本文件记录 [`Helton091/sa3-farkas-vdw-lean4`](https://github.com/Helton091/sa3-farkas-vdw-lean4) 的锁定工具链与依赖清单、可复制复现命令、6 个 Lean 4.36.0 模块的顺序冷编译耗时、文件 SHA-256、18 模式静态禁令扫描、本地内核级 Palomar Comparator 校验以及全部 32 条导出声明的 `#print axioms` 原始输出。

---

## 1. 锁定环境与 9 包依赖清单

| 项目 | 锁定值 / 位置 | 说明 |
| --- | --- | --- |
| **发布仓库** | `Helton091/sa3-farkas-vdw-lean4` | 根目录扁平化 Palomar 工程 |
| **Lean 工具链** | `leanprover/lean4:v4.36.0` ([`lean-toolchain`](lean-toolchain)) | 与 `PALOMAR-2026-12-15-000006` 精确一致 |
| **Mathlib 锁定提交** | `leanprover-community/mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`) | 完整 9 包锁定见 [`lake-manifest.json`](lake-manifest.json) |
| **许可证** | `Apache-2.0`（完整标准文本见 [`LICENSE`](LICENSE)） | 匹配 [`formalization.yaml`](formalization.yaml) 与 [`.zenodo.json`](.zenodo.json) |
| **Palomar 配置** | [`comparator.json`](comparator.json) + [`formalization.yaml`](formalization.yaml) | `definition_names: []`，5 条 `Green14.W_3_*_eq_*` 目标 |

`lake-manifest.json` 9 包精确锁定：
- `mathlib`: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- `batteries`: `b4b25a3886a16daacaf6615c2eea7170a6e8f458`
- `aesop`: `66ff77cf0c4c898799e4b94d14db55f7a02d0c5a`
- `Qq`: `ff055a2fcc835935e0ae607339b455a5f5896b4b`
- `proofwidgets`: `2f0f3520daeac2d9310ff25b7a877a0e5cdaa203`
- `importGraph`: `8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0`
- `LeanSearchClient`: `4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9`
- `plausible`: `054b228ce0ac61d767c6e71ba73a24728f191b72`
- `Cli`: `50810f72af7618bee62fe9800dc26e806c188703`

---

## 2. 可复制复现命令 / Reproducible commands

在独立检出目录中执行（复现时仅复用 `fc4f59e5` 对应的 Mathlib `.olean` 缓存，本仓库全部 6 个自有 `.lean` 模块均从源码逐一编译）：

```bash
lake exe cache get
lake build
lake env lean VerifyAxioms.lean
```

---

## 3. 顺序编译、静态安全守卫与 SHA-256 审计表

所有模块以单进程严格顺序（每次仅 1 个 `lake env lean` 进程）在默认 `maxHeartbeats` 下完成冷编译：

| 模块 | 行数 | 字节数 | 冷编译耗时 | 退出码 / 警告 | SHA-256 (纯 LF UTF-8) |
| --- | ---: | ---: | ---: | --- | --- |
| [`SA3FarkasEngine.lean`](SA3FarkasEngine.lean) | `1,807` | `82,882` | `19.83s` | `exit 0` · `0` 警告 | `f4f6c8a5e4f80391a6378e2befd9de8032bffa401c4fa6d8d163eb57ebd406a9` |
| [`SA3FarkasCert.lean`](SA3FarkasCert.lean) | `2,777` | `117,441` | `33.51s` | `exit 0` · `0` 警告 | `5a6150aac5aa4c43fbf57adac521b90f21b2a9dfc01de82f46ba1dda973dfe94` |
| [`SA3FarkasW37.lean`](SA3FarkasW37.lean) | `6,639` | `282,366` | `73.20s` | `exit 0` · `0` 警告 | `35c4256f4d8cfae2311c0e5b22a6bc9a7cdc727beed52b23124a2803eb2808fb` |
| [`Challenge.lean`](Challenge.lean) | `75` | `3,281` | `7.78s` | `exit 0` · 仅 5 条目标 `sorry` | `e183df7b94b69dd0158fcceea20c927f7b94bcc418fc1a3db6fde7b451c854ab` |
| [`Solution.lean`](Solution.lean) | `23` | `892` | `7.59s` | `exit 0` · `0` 警告 | `169f3341bc1f8a3025d24d8485ed59fee3f45a1ef89e790453d28960c86522df` |
| [`VerifyAxioms.lean`](VerifyAxioms.lean) | `55` | `1,913` | `7.36s` | `exit 0` · `32/32` 合格 | `7ac877c9ae48ef520f0b10eb2ba1d73649eb3f877b6202d20b23937a1cb75fc8` |
| **合计（顺序冷编译）** | `11,376` | `498,775` | **`149.27s`** | **全部 `exit 0`** | `6/6` 模块均以 `module` 开头且 $\le 10{,}000$ 行 |

- **18 模式静态禁令守卫**（`sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `implemented_by`, `@[extern]`, `partial def`, `opaque`, `csimp`, `sorryAx`, `ofReduceBool`, `trustCompiler`, `elab`, `macro`, `maxHeartbeats`, `set_option debug`）：除 `Challenge.lean` 刻意保留的 5 条目标 `sorry` 外，全部代码文件 **`0` 命中**。
- **本地内核级 Palomar Comparator 校验**（`20.36s`，`exit 0`）：`Green14.W_3_3_eq_9`、`Green14.W_3_4_eq_18`、`Green14.W_3_5_eq_22`、`Green14.W_3_6_eq_32`、`Green14.W_3_7_eq_46` 全部 **5/5 定理**及 **5/5 传递本地定义**在 `Challenge` 与 `Solution` 之间通过精确结构等价与传递公理闭包检查。
- **远端 Palomar 状态**：待 Entry #1 审阅出队后提交至 `PalomarRegistry/PalomarSubmission` 执行云端 `con-ron` + `nanoda` 双内核与自动审稿。

---

## 4. 原始 `#print axioms` 审计输出（`VerifyAxioms.lean`，32/32 声明）

```text
'SA3Farkas.sa3_farkas_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3Farkas.sa3_tree_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3Farkas.good_of_sa3_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3Farkas.good_of_sa3_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3Farkas.mem_guaranteeSet_of_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3Farkas.W_le_of_sa3_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3Farkas.W_le_of_sa3_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3Farkas.W_eq_of_upper_and_bitmask' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasCert.cert_W3_3_9_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasCert.good_W3_3_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasCert.W_3_3_le_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasCert.W_3_3_eq_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasCert.cert_W3_4_18_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasCert.good_W3_4_18' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasCert.W_3_4_le_18' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasCert.W_3_4_eq_18' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasCert.tree_W3_5_22_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasCert.good_W3_5_22' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasCert.W_3_5_le_22' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasCert.W_3_5_eq_22' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasCert.tree_W3_6_32_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasCert.good_W3_6_32' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasCert.W_3_6_le_32' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasCert.W_3_6_eq_32' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasW37.good_W3_7_46' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasW37.W_3_7_le_46' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3FarkasW37.W_3_7_eq_46' depends on axioms: [propext, Classical.choice, Quot.sound]
'Green14.W_3_3_eq_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Green14.W_3_4_eq_18' depends on axioms: [propext, Classical.choice, Quot.sound]
'Green14.W_3_5_eq_22' depends on axioms: [propext, Classical.choice, Quot.sound]
'Green14.W_3_6_eq_32' depends on axioms: [propext, Classical.choice, Quot.sound]
'Green14.W_3_7_eq_46' depends on axioms: [propext, Classical.choice, Quot.sound]
```
