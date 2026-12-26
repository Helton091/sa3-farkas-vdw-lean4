# Repository Maintenance Guide (`sa3-farkas-vdw-lean4`)

本仓库归档混合范德瓦尔登数 $W(3, 3)=9$、$W(3, 4)=18$、$W(3, 5)=22$、$W(3, 6)=32$ 与 $W(3, 7)=46$ 的纯内核三阶 Sherali–Adams（$\mathrm{SA}_3$）镜像 Farkas 证明引擎与证书，遵循 **[OurGoldbachProofs 数学成果仓库规范](https://github.com/OurGoldbachProofs/math-repository-standard)**。

## 1. 形式化与内核硬约束
- **声明不可篡改**：[`Challenge.lean`](Challenge.lean) 与 [`SA3FarkasEngine.lean`](SA3FarkasEngine.lean) 中的 `Set.IsAPOfLengthWith`、`Set.IsAPOfLength`、`Green14.mixedMonoAPGuaranteeSet`、`Green14.W` 必须与 `google-deepmind/formal-conjectures`（`14.lean`）保持逐字节一致。
- **Palomar 源码规范**：仓库内每一个 `.lean` 文件必须以 `module` 关键字开头（`/-!` 文档注释置于 `module` 之后）、使用纯 LF UTF-8 编码且不超过 10,000 行；`Challenge.lean` 仅导入标准 Mathlib 且保持 $\le 300$ 行。
- **零禁令构造**：除 `Challenge.lean` 刻意保留的 5 条目标定理 `sorry` 外，全部模块须零 `sorry`、零 `native_decide` / `bv_decide`、零自定义 `axiom`、零 `maxHeartbeats` 放宽，全部导出声明须通过 [`VerifyAxioms.lean`](VerifyAxioms.lean) 的 `#print axioms` 审计（严格落于 `[propext, Classical.choice, Quot.sound]`）。
- **工具链锁定**：保持 [`lean-toolchain`](lean-toolchain)（`leanprover/lean4:v4.36.0`）与 [`lake-manifest.json`](lake-manifest.json)（`mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）同步；严禁提交 `.lake/`、`_build/` 或任何 `.olean`/`.ilean`/`.trace` 产物。

## 2. 文档与发布红线
- **首页不放编译报告**：[`README.md`](README.md) 仅呈现数学问题、证明原理、对比指标与入口；构建命令、耗时、SHA-256 与 `#print axioms` 原始输出统一归档于 [`VERIFICATION.md`](VERIFICATION.md)；先例与优先权对照维护于 [`PRIORITY.md`](PRIORITY.md)。
- **人类署名硬约束**：[`formalization.yaml`](formalization.yaml) 的 `project.authors` / `project.responsible_maintainers` 与 [`.zenodo.json`](.zenodo.json) 的 `creators` 仅限人类维护者；AI 协作如实披露于 `automation.methods` 与致谢。
