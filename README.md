# 纯内核 $\mathrm{SA}_3$ 镜像 Farkas 证明引擎与混合范德瓦尔登数 $W(3,3)=9$ 至 $W(3,7)=46$ 形式化 / Pure-Kernel $\mathrm{SA}_3$ Mirror-Farkas Proofs of Mixed van der Waerden Numbers $W(3,3)=9$ through $W(3,7)=46$

本仓库收录面向二色混合范德瓦尔登数 $W(3, k) \coloneqq w(2; 3, k)$（OEIS [A007783](https://oeis.org/A007783)，Ben Green 公开问题 #14）的 **Lean 4.36.0 纯内核三阶 Sherali–Adams（$\mathrm{SA}_3$）镜像 Farkas Positivstellensatz 证明引擎**与五项连续精确值形式化证书。在**不使用任何外部 $r_3$ / $\tau_3$ 预言机、不使用 `native_decide` 或 `bv_decide`、不放宽默认 `maxHeartbeats`**的前提下，通过同一套可复用引擎（[`SA3FarkasEngine.lean`](SA3FarkasEngine.lean)，向 $W(3,7)=46$ 推进时**零引擎改动**）以 `decide +kernel` 无条件证明了 `FormalConjectures` / Palomar 标准谓词 `Green14.W` 与 Goldbach 平台 `good` 谓词下的全部五项连续精确值：

- **$W(3, 3) = 9$**：**零分支**纯 $\mathrm{SA}_3$ Farkas 证明（**1 节点 / 0 分支**，34 条加权割，最大权重 2）；
- **$W(3, 4) = 18$**：**零分支**纯 $\mathrm{SA}_3$ Farkas 证明（**1 节点 / 0 分支**，427 条加权割，最大权重 3,874）；
- **$W(3, 5) = 22$**：**7 节点 / 5 叶子**镜像 $\mathrm{SA}_3$ Farkas 树（深度 2，495 条加权割）；
- **$W(3, 6) = 32$**：**14 节点 / 9 叶子**（8 枚 Farkas 叶 + 1 枚单元传播叶）镜像 $\mathrm{SA}_3$ 树（深度 3，1,612 条加权割）——相较 Palomar 已注册的 `17,103` 节点穷举搜索树证明（[`PALOMAR-2026-12-06-000047`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000047&version=1)）实现 **`1,222×` 节点压缩**；
- **$W(3, 7) = 46$**：**45 节点 / 26 叶子**（6 次回文镜像 + 13 次二分 + 25 枚纯 $\mathrm{SA}_3$ Farkas 叶 + 1 枚单元传播叶）镜像 $\mathrm{SA}_3$ 树（深度 6，5,865 条加权割）——相较 Palomar 已注册的 `160,477` 节点穷举搜索树证明（[`PALOMAR-2026-12-03-000044`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000044&version=1)）实现 **`3,566×` 节点压缩**。

> **范围与状态声明**：这五个精确数值（$9, 18, 22, 32, 46$）为 1965–1979 年已知经典值；本仓库的原创贡献在于**纯三阶 Sherali–Adams 精确整数 Farkas Positivstellensatz 证明引擎及零分支 / 14 节点 / 45 节点超压缩 Lean 4.36.0 形式化方法**（详见 [PRIORITY.md](PRIORITY.md)）。全部 27 条引擎/证书定理与 5 条 `Green14` 顶层导出已通过 Lean 4.36.0 内核无条件验证，仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`。

This repository provides a single reusable **Lean 4.36.0 pure-kernel degree-3 Sherali–Adams ($\mathrm{SA}_3$) mirror-Farkas Positivstellensatz proof engine** ([`SA3FarkasEngine.lean`](SA3FarkasEngine.lean), requiring **zero engine modifications** to scale to `W(3, 7) = 46`) and exact-integer certificates unconditionally proving five consecutive two-color mixed van der Waerden numbers $W(3, k) \coloneqq w(2; 3, k)$ (OEIS [A007783](https://oeis.org/A007783), Ben Green's Open Problem #14) under both the canonical `Green14.W` predicate (`google-deepmind/formal-conjectures` / Palomar Registry) and the Goldbach platform `good` predicate — with **zero $r_3$/$\tau_3$ oracles, zero `native_decide`, zero `bv_decide`, and default Lean heartbeats**:

- **$W(3, 3) = 9$**: **zero-branching** pure $\mathrm{SA}_3$ Farkas certificate (**1 node / 0 branches**, 34 weighted cuts, max weight 2);
- **$W(3, 4) = 18$**: **zero-branching** pure $\mathrm{SA}_3$ Farkas certificate (**1 node / 0 branches**, 427 weighted cuts, max weight 3,874);
- **$W(3, 5) = 22$**: **7-node / 5-leaf** mirror-$\mathrm{SA}_3$ Farkas tree (depth 2, 495 weighted cuts);
- **$W(3, 6) = 32$**: **14-node / 9-leaf** (8 Farkas leaves + 1 UCP leaf) mirror-$\mathrm{SA}_3$ tree (depth 3, 1,612 weighted cuts) — **`1,222×` fewer nodes** than the `17,103`-node exhaustive search tree in [`PALOMAR-2026-12-06-000047`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000047&version=1);
- **$W(3, 7) = 46$**: **45-node / 26-leaf** (6 mirror + 13 binary + 25 pure-$\mathrm{SA}_3$ Farkas leaves + 1 UCP leaf) mirror-$\mathrm{SA}_3$ tree (depth 6, 5,865 weighted cuts) — **`3,566×` fewer nodes** than the `160,477`-node exhaustive search tree in [`PALOMAR-2026-12-03-000044`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000044&version=1).

> **Scope notice**: The five classical numerical values $9, 18, 22, 32, 46$ have been known since 1965–1979; the original contribution here is the **pure degree-3 Sherali–Adams exact-integer Positivstellensatz proof engine and its zero-branching / 14-node / 45-node compressed formalization in Lean 4.36.0** (see [PRIORITY.md](PRIORITY.md)). All 27 engine/certificate theorems plus 5 `Green14` solution exports are kernel-verified (`decide +kernel`, zero `sorry`, standard axioms only).

[Palomar 挑战接口](Challenge.lean) · [Palomar 证明导出](Solution.lean) · [SA3 证明引擎](SA3FarkasEngine.lean) · [W(3,3..6) 证书](SA3FarkasCert.lean) · [W(3,7) 证书](SA3FarkasW37.lean) · [公理审计](VerifyAxioms.lean) · [先例对照](PRIORITY.md) · [复现与核验](VERIFICATION.md)

---

## 主要结果 / Main results

| 目标定理 / Target | 证明模式 / Proof mode | 节点与深度 / Nodes & depth | 叶子 (`Farkas + UCP`) | 总有效割 (`nnz`) | 最大整数权重 / Max weight | 既往 Palomar 节点数 | 压缩倍数 / Compression | 下界位掩码 (`M = N - 1`) | 形式化入口 / Entry |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| **`Green14.W 3 3 = 9`** | 零分支纯 `SA3` | **1（0 分支，深度 0）** | **1 + 0** | **34** | `2` | — | **零分支** | `0x33` (`M = 8`) | [`Green14.W_3_3_eq_9`](Solution.lean) |
| **`Green14.W 3 4 = 18`** | 零分支纯 `SA3` | **1（0 分支，深度 0）** | **1 + 0** | **427** | `3,874` | — | **零分支** | `0x2c58` (`M = 17`) | [`Green14.W_3_4_eq_18`](Solution.lean) |
| **`Green14.W 3 5 = 22`** | 镜像 `SA3` | **7（2 镜像，深度 2）** | **5 + 0** | **495** | `22,267` | — | — | `0xa6163` (`M = 21`) | [`Green14.W_3_5_eq_22`](Solution.lean) |
| **`Green14.W 3 6 = 32`** | 镜像 `SA3` + UCP | **14（3 镜像 + 2 二分，深度 3）** | **8 + 1** | **1,612** | `9,467,857` | `17,103` (`PALOMAR-2026-12-06-000047`) | **`1,222×`** | `0x41826143` (`M = 31`) | [`Green14.W_3_6_eq_32`](Solution.lean) |
| **`Green14.W 3 7 = 46`** | 镜像 `SA3` + UCP | **45（6 镜像 + 13 二分，深度 6）** | **25 + 1** | **5,865** | `10,435,684` | `160,477` (`PALOMAR-2026-12-03-000044`) | **`3,566×`** | `0x10241881a140` (`M = 45, \|R\|=11`) | [`Green14.W_3_7_eq_46`](Solution.lean) |

---

## 数学原理与引擎架构 / Proof architecture

为何必须是**三阶** Sherali–Adams（$\mathrm{SA}_3$）？配套仓库 [`Helton091/vdw-relaxation-barriers-lean4`](https://github.com/Helton091/vdw-relaxation-barriers-lean4) 已在 Lean 4 内核中证明：所有一阶 Lasserre（`T2`）及完整二阶 Sherali–Adams 甚至叠加 Lasserre-1 PSD 与 $r_3(L)$ 填充割（`T2-EXT`），均存在闭式可行点，永远无法单独反驳有限 $W(3,k)$ 实例。跃升至三阶（degree-3 多重线性多项式）后，红点指示变量 $x_i \in \{0,1\}$ 满足精确等式 $x_a x_b x_c = 0$（对每条 3-AP）以及全部三阶有效不等式 $g_m(x) \le 0$（三元象限割、提升 $k$-AP 击中割、提升 3-AP 排除割与局部零对割）。

[`SA3FarkasEngine.lean`](SA3FarkasEngine.lean) 围绕四项内核高效原语实现无条件可信校验，并由 [`SA3FarkasW37.lean`](SA3FarkasW37.lean) 的逐叶模块化组合器自然扩展至 $W(3,7)=46$：
1. **位掩码约化规范单项式（`addMonoReduced`, `isZeroPair`）**：以位掩码 `(f1Mask, f0Mask)` 表示当前节点的固定变量，在 $O(1)$ 内识别与 $F_1$ 构成 3-AP 的局部零对（证明 $x_a x_b = 0$ 与 $x_a + x_b - 1 \le 0$），并动态消去幂等项与零多项式项。
2. **参数化零数组拷贝 `SparseTree` 累加器**：以最低位优先的稀疏二叉树（深度 $3 \cdot \text{shift}$：`shift = 4` 支持 $N \le 16$，`shift = 5` 支持 $N \le 32$，`shift = 6` 支持 $N \le 64$，直接支撑 $W(3,7)=46$ 零引擎改动）按 $O(\log M)$ 累积非负整数对偶权重之和 $\sum_m w_m g_m(x) = C_0 + \sum_S C_S m_S(x) \le 0$，利用 $0 \le m_S(x) \le 1$ 导出 $C_0 + \sum_S \min(0, C_S) \le 0$；当内核验证 $0 < C_0 + \sum_S \min(0, C_S)$ 时即得矛盾 `False`。
3. **可靠单元传播、回文镜像对称与逐叶模块化校验**：当节点位掩码关于 $i \mapsto N - 1 - i$ 回文对称时，由反射 $f'(n) = f(N + 1 - n)$ 直接消去对称分支 `(0, 1)`；对于 $W(3,7)=46$ 的 25 枚 Farkas 叶，每片叶子独立执行 `decide +kernel` 再自底向上组合，在默认心跳上限下快速完成全树核验。
4. **双谓词无 Hales–Jewett 精确桥接**：先由 $\mathrm{SA}_3$ 证明上界 $N \in \mathrm{mixedMonoAPGuaranteeSet}(3, k)$，直接将其本身作为 `le_csInf` 的非空见证，再配对 $N-1$ 上的移位位掩码下界见证一步得出精确等式 `Green14.W 3 k = N`。

完整复现命令、锁定工具链、模块编译耗时、文件 SHA-256 与 32 条声明的 `#print axioms` 原始审计日志统一归档于 [VERIFICATION.md](VERIFICATION.md)。

---

## 仓库目录与配套项目 / Repository layout & companion repos

- [`Challenge.lean`](Challenge.lean) — Palomar 极简信任面（75 行，仅 5 个 Mathlib 导入，与 `FormalConjectures/14.lean` 逐字节一致）
- [`Solution.lean`](Solution.lean) — Palomar 顶层导出（`Green14.W_3_3_eq_9`–`Green14.W_3_7_eq_46`）
- [`SA3FarkasEngine.lean`](SA3FarkasEngine.lean) — 可复用纯内核 $\mathrm{SA}_3$ Farkas + UCP + 镜像对称引擎与双谓词桥接（8 条核心引擎定理）
- [`SA3FarkasCert.lean`](SA3FarkasCert.lean) — `W(3,3)=9`, `W(3,4)=18`, `W(3,5)=22`, `W(3,6)=32` 精确整数证书与证明（16 条证书定理）
- [`SA3FarkasW37.lean`](SA3FarkasW37.lean) — `W(3,7)=46` 的 45 节点 / 26 叶子模块化逐叶纯 $\mathrm{SA}_3$ Farkas 证明（3 条顶层定理 + 25 条独立叶证书）
- [`VerifyAxioms.lean`](VerifyAxioms.lean) — 跨模块导入冒烟测试与全量 `#print axioms` 审计（32 条声明）
- [`formalization.yaml`](formalization.yaml) / [`comparator.json`](comparator.json) / [`lakefile.toml`](lakefile.toml) / [`lake-manifest.json`](lake-manifest.json) / [`lean-toolchain`](lean-toolchain) — Palomar Registry 锁定配置
- **配套仓库**：
  - [`Helton091/mixed-vdw-w3k-lean4`](https://github.com/Helton091/mixed-vdw-w3k-lean4) — 世界纪录下界 $W(3,46..50)$ 与完整英文论文
  - [`Helton091/vdw-relaxation-barriers-lean4`](https://github.com/Helton091/vdw-relaxation-barriers-lean4) — $\mathrm{SA}_2$/Lasserre-1 障碍定理、Dirichlet–Hitting 谱隙与扭曲纤维积库（53 条定理）

---

## 贡献、引用与许可证 / Attribution, citation, and license

- **维护者 / Maintainer**: `Helton091` (`OurGoldbachProofs`)
- **AI 协作披露**：整数 Farkas 证书提取与 Lean 4 形式化过程在人类主导下由多智能体 AI 协作完成；全部数学结论均无条件通过 Lean 4.36.0 内核验证（零 `sorry`，仅标准公理）。
- **推荐引用 / BibTeX**：

```bibtex
@misc{helton091_sa3_farkas_vdw_2026,
  author       = {{Helton091} and {OurGoldbachProofs}},
  title        = {Pure Level-3 Sherali-Adams (SA3) Mirror-Farkas Proofs of Mixed van der Waerden Numbers W(3, 3) = 9 through W(3, 7) = 46 in Lean 4},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/Helton091/sa3-farkas-vdw-lean4}},
  note         = {Lean 4.36.0 pure-kernel SA3 Positivstellensatz proof engine and certificates (1,222x compression on W(3,6)=32 and 3,566x compression on W(3,7)=46)}
}
```

- **许可证**：**Apache License 2.0**（完整文本见 [`LICENSE`](LICENSE)）。`Green14.W` 相关定义适配自 `google-deepmind/formal-conjectures`（Apache-2.0）。
