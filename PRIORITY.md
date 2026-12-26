# 公开先例与证明范围 / Prior work and scope

> **核查截止日期 / Audit cutoff**：`2026-12-26`（UTC）  
> **适用范围**：本文件分别核查 `W(3, 3)=9`, `W(3, 4)=18`, `W(3, 5)=22`, `W(3, 6)=32`, `W(3, 7)=46` 的**经典数值先例**、**既往 Lean 4 形式化先例**以及**纯三阶 Sherali–Adams（$\mathrm{SA}_3$）镜像 Farkas 证明方法**的原创性边界。

---

## 1. 目标命题与出处

对二色混合范德瓦尔登数 $W(3, k) \coloneqq w(2; 3, k)$（OEIS [A007783](https://oeis.org/A007783)，Ben Green *100 Open Problems* #14，`google-deepmind/formal-conjectures` [`FormalConjectures/GreensOpenProblems/14.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/14.lean)），本仓库形式化五项连续精确等式：
`Green14.W 3 3 = 9`、`Green14.W 3 4 = 18`、`Green14.W 3 5 = 22`、`Green14.W 3 6 = 32`、`Green14.W 3 7 = 46`（同时证明 Goldbach 平台 `good k N` 谓词下的对应上界）。

---

## 2. 公开先例对照表

| 公开时间 | 来源与版本 | 已证明/公开范围 | 与本仓库的关系 |
| --- | --- | --- | --- |
| `1965`–`1979` | Chvátal (1970); Stevens & Shantaram (1978); Beeler & O'Neil (*Discrete Math.* 28, 1979) | 计算并确定经典精确值 $W(3,3)=9$, $W(3,4)=18$, $W(3,5)=22$, $W(3,6)=32$, $W(3,7)=46$（及 $k \le 10$） | 确立这五个经典数值的数学优先权；使用回溯/组合穷举，非代数松弛证书，无 Lean 形式化 |
| `1990` | Sherali & Adams (*SIAM J. Discrete Math.* 3, 1990) | 提出 0–1 规划的 Sherali–Adams 线性化层次框架 | 一般凸松弛理论基础；未涉及范德瓦尔登数或交互式定理证明器证书 |
| `2014`–`2026-10` | Ahmed–Kullmann–Snevily (2014); Kouril (2015); Nahmias (Zenodo `23776306`, 2026) | SAT / Cube-and-Conquer 确定至 $W(3,21)=416$（含 `cake_lpr` 检查的 DRAT/LPR 证明） | 面向更大 $k$ 的 SAT 证明树；非多面体 $\mathrm{SA}_3$ Positivstellensatz 零分支/极浅树 |
| `2026-12-03` | Kevin Buehler (`Kbuehler17`), [`PALOMAR-2026-12-03-000044`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000044&version=1) | 首个在 Lean 4 中按 `Green14.W` 形式化 $W(3,7)=46$ 的证明，采用 **`160,477` 节点**穷举分支搜索树 | **直接形式化基线 (`W(3,7)=46`)**：确立 `Green14.W 3 7 = 46` 的首次 Lean 形式化优先权；本仓库以纯 $\mathrm{SA}_3$ 镜像 Farkas 树将其压缩至 **45 节点 / 26 叶子（`3,566×` 更小）** |
| `2026-12-06` | Kevin Buehler (`Kbuehler17`), [`PALOMAR-2026-12-06-000047`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000047&version=1) | 首个在 Lean 4 中按 `Green14.W` 形式化 $W(3,6)=32$ 的证明，采用 **`17,103` 节点**穷举分支搜索树 | **直接形式化基线 (`W(3,6)=32`)**：确立 `Green14.W 3 6 = 32` 的首次 Lean 形式化优先权；本仓库以纯 $\mathrm{SA}_3$ 镜像 Farkas 树将其压缩至 **14 节点 / 9 叶子（`1,222×` 更小）** |
| `2026-12-26` | **本仓库 (`Helton091/sa3-farkas-vdw-lean4`)** · [`SA3FarkasEngine.lean`](SA3FarkasEngine.lean) · [`SA3FarkasCert.lean`](SA3FarkasCert.lean) · [`SA3FarkasW37.lean`](SA3FarkasW37.lean) | 单一纯内核 $\mathrm{SA}_3$ 镜像 Farkas 引擎，零分支证明 $W(3,3)=9$ 与 $W(3,4)=18$，7 节点证明 $W(3,5)=22$，14 节点证明 $W(3,6)=32$，45 节点证明 $W(3,7)=46$ | **原创证明方法与极端压缩形式化**：不主张经典数值本身的首证，仅主张纯 $\mathrm{SA}_3$ Positivstellensatz 证明方法及可复用 Lean 4.36.0 引擎的原创性 |

---

## 3. 检索记录与结论

- **检索来源**（截至 `2026-12-26` UTC）：Palomar Registry API（全部 `Green14` / van der Waerden 条目，含 `PALOMAR-2026-12-03-000044`, `12-06-000047`, `12-06-000048`, `12-08-000037`, `12-15-000006`, `12-18-000041`）、GitHub（`google-deepmind/formal-conjectures`、`Kbuehler17`、`rodrigueroland`、`MelQiao`、`CGandGameEngineLearner/goldbach-proofs`）、OEIS `A007783`、arXiv（`math.CO`, `math.OC`, `cs.LO`）。
- **检索局限**：无法覆盖未公开仓库、审稿中未挂网稿件或尚在审阅队列的条目。
- **数学数值优先权**：五个精确数值 $9, 18, 22, 32, 46$ 归属历史文献（1965–1979），**不作为新数值发现收录**。
- **方法与 Lean 4 形式化优先权**：截至 `2026-12-26`，在所查公开来源中**未发现更早的**面向混合范德瓦尔登数 $W(3,k)$ 的纯三阶 Sherali–Adams（$\mathrm{SA}_3$）零分支 / 镜像 Farkas Positivstellensatz Lean 4 证明引擎与证书，亦未发现节点数少于 `14` 的 `Green14.W 3 6 = 32` 或节点数少于 `45` 的 `Green14.W 3 7 = 46` Lean 4 内核形式化证明。
