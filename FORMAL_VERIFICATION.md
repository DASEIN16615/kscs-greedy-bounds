# 防作弊语义对齐报告（FORMAL_VERIFICATION.md）

> **审计日期**：2026-12-03（R2 端到端升级版）  
> **目标工程**：`kscs_greedy_bounds`（固定长度 $k$-SCS 贪心近似比下界，纯 Lean 4 `v4.14.0` Core，零外部依赖）  
> **审计结论**：**FULL END-TO-END PASS**（`lake clean && lake build -- -DwarningAsError=true` 与 `lake env lean -DwarningAsError=true Audit.lean` 均 0 错误 0 警告真机通过；13/13 核心定理 `#print axioms` 仅依赖 Lean 标准公理 `[propext, Classical.choice, Quot.sound]`；静态扫描 0 `sorry` / `admit` / `native_decide` / `decide` / 自定义 `axiom`）

## 1. 人类自然语言陈述 vs. Lean 4 形式化签名逐条对照表

| 编号 | 人类自然语言命题 / 定义 | Lean 4 形式化签名与位置 | 语义对齐审查结论 |
| :--- | :--- | :--- | :--- |
| **D1** | 有限字母表 $\Sigma_t = \{A, B, X_0, \dots, X_{t-1}\}$ 与有限字符串 | `inductive Sym \| A \| B \| X (i : Nat)`，`abbrev Str := List Sym`（`KSCS/Basic.lean`） | **严格对齐**：对任意固定 $t$，实例 `S4 t` / `S5 t` 仅使用 $t+2$ 个符号，属于有限字母表。 |
| **D2** | 连续子串关系 $u \sqsubseteq w$ 与公共超串 | `def IsSubstring (u w : Str) : Prop := ∃ p s, w = p ++ u ++ s`；`def CommonSuperstring S w := ∀ s ∈ S, IsSubstring s w` | **严格对齐**：要求连续切片拼接，绝非子序列（subsequence）。 |
| **D3** | 最大后缀-前缀重叠 $\mathrm{ov}(u, v)$ 与合并 $u \odot v$ | `def ov (u v : Str) : Nat` + 双向正确性定理 `ov_hasOverlap` 与 `ov_max`；`def merge u v := u ++ v.drop (ov u v)` | **严格对齐**：由双向规格定理认证，非黑盒近似。 |
| **D4** | 贪心算法单步规则与可达集合 $\operatorname{GREEDY}(S)$ | `inductive RemoveOne` + `inductive GreedyStep`（要求 `u ≠ v` 且 `MaxOverlap M (ov u v)`）+ `def GreedyReachable S g := GreedySteps S [g]` | **严格对齐**：`RemoveOne` 严格保持多重集基数（每次精确删 2 个、加 1 个），`MaxOverlap` 强制每步必须取全局最大重叠。 |
| **L-LIFT** | 置换不变性与逐块归约提升引理 | `KSCS.greedySteps_of_perm`, `KSCS.localGreedySteps_map_swapX`, `KSCS.greedySteps_concatMap`（`KSCS/Basic.lean`） | **完全形式化**：利用对合重命名 `swapX i` 与置换不变性，将块 0 上经纯内核 `rfl` 验证的局部归约严格提升到任意块数 $t$ 的全局池。 |
| **T1-INST** | $k=4$ 实例 $S_t^{(4)}$ 含 $12t$ 个**两两互异**的长度为 $4$ 的串 | `KSCS.K4.S4_allLen`, `S4_length`, `S4_nodup`（`KSCS/TheoremK4.lean`） | **完全形式化**：含 `S4_nodup : (S4 t).Nodup` 严格互异性证明。 |
| **T1-OPT** | $w_t^{*(4)}$ 是 $S_t^{(4)}$ 的公共超串且长度为 $12t + 3$ | `KSCS.K4.wOpt4_length`, `wOpt4_commonSuperstring`（`KSCS/TheoremK4.lean`） | **完全形式化**：对所有 $t \in \mathbb{N}$ 成立，逐条给出 12 个 4-mer 的显式切片见证。 |
| **T1-GRD** | **端到端**：从原始 4-mer 集合 $S_t^{(4)}$ 出发经完整 3 阶段贪心归约到达长度 $23t$ 的单个超串 | `KSCS.K4.greedySteps_S4_to_mid4`, `greedySteps_mid4_to_post2`, `greedySteps_post2_to_B4`, `greedy_B4_blocks`, `greedy_S4_full`（`KSCS/TheoremK4.lean`） | **100% 端到端形式化**：直接证明 `GreedyReachable (S4 t) g ∧ g.length = 23 * t`，彻底消除 R1 断桥。 |
| **T1-ASY** | 对任意 $q > 0, 12p < 23q$，存在 $t \ge 1$ 与 $g \in \operatorname{GREEDY}(S_t^{(4)})$ 使 $p|w_t^{*(4)}| < q|g|$ | `KSCS.K4.rho4_ge_23_12`（`KSCS/TheoremK4.lean`） | **完全端到端形式化**：合取 `1 ≤ t ∧ AllLen 4 (S4 t) ∧ (S4 t).Nodup ∧ CommonSuperstring (S4 t) (wOpt4 t) ∧ GreedyReachable (S4 t) g ∧ p * (wOpt4 t).length < q * g.length`。 |
| **T2-INST** | $k=5$ 实例 $S_t^{(5)}$ 含 $20t$ 个**两两互异**的长度为 $5$ 的串 | `KSCS.K5.S5_allLen`, `S5_length`, `S5_nodup`（`KSCS/TheoremK5.lean`） | **完全形式化**：含 `S5_nodup : (S5 t).Nodup` 严格互异性证明。 |
| **T2-OPT** | $w_t^{*(5)}$ 是 $S_t^{(5)}$ 的公共超串且长度为 $20t + 4$ | `KSCS.K5.wOpt5_length`, `wOpt5_commonSuperstring`（`KSCS/TheoremK5.lean`） | **完全形式化**：对所有 $t \in \mathbb{N}$ 成立，逐条给出 20 个 5-mer 的显式切片见证。 |
| **T2-GRD** | **端到端**：从原始 5-mer 集合 $S_t^{(5)}$ 出发经完整 3 阶段贪心归约到达长度 $39t$ 的单个超串 | `KSCS.K5.greedySteps_S5_to_mid5`, `greedySteps_mid5_to_post2`, `greedySteps_post2_to_B5`, `greedy_B5_blocks`, `greedy_S5_full`（`KSCS/TheoremK5.lean`） | **100% 端到端形式化**：直接证明 `GreedyReachable (S5 t) g ∧ g.length = 39 * t`，彻底消除 R1 断桥。 |
| **T2-ASY** | 对任意 $q > 0, 20p < 39q$，存在 $t \ge 1$ 与 $g \in \operatorname{GREEDY}(S_t^{(5)})$ 使 $p|w_t^{*(5)}| < q|g|$ | `KSCS.K5.rho5_ge_39_20`（`KSCS/TheoremK5.lean`） | **完全端到端形式化**：合取 `1 ≤ t ∧ AllLen 5 (S5 t) ∧ (S5 t).Nodup ∧ CommonSuperstring (S5 t) (wOpt5 t) ∧ GreedyReachable (S5 t) g ∧ p * (wOpt5 t).length < q * g.length`。 |

## 2. 防作弊专项自检（退化定义 / 空前提 / 公理洁净度）

1. **空前提检查（Vacuous Truth）**：
   - `rho4_ge_23_12` 与 `rho5_ge_39_20` 仅假设 `0 < q` 与 `12 * p < 23 * q`（或 `20 * p < 39 * q`），显式构造 `t := 3 * p + 1 ≥ 1`（或 `4 * p + 1 ≥ 1`），并在结论中同时证出 `AllLen`、`Nodup`、`CommonSuperstring` 与端到端 `GreedyReachable (S4 t) g` / `GreedyReachable (S5 t) g`。
   - 独立的暴力验证脚本 `verify.py` 在 $t = 1..4$（$k=4$）与 $t = 1..3$（$k=5$）上重放全部步骤并通过 3 组负对照测试（退出码 0）。
2. **真机编译与公理洁净度签收**：
   - 在 Lean `v4.14.0`（Lake `5.0.0-410fab7`）下实跑 `lake clean && lake build -- -DwarningAsError=true` 与 `lake env lean -DwarningAsError=true Audit.lean`，均返回退出码 **0**，**0 错误、0 警告**（完整实跑日志存档于 `records/lean_audit.log`，依赖锁文件存档于 `lake-manifest.json`）。
   - 全部 13 条被审计定理的 `#print axioms` 仅依赖 Lean 标准公理（`propext`, `Classical.choice`, `Quot.sound`），无 `sorryAx`、`Lean.ofReduceBool` 或 `Lean.trustCompiler`。
   - 静态扫描 `grep -rnE '\b(sorry|admit|axiom|native_decide|decide|unsafe|implemented_by|extern)\b' KSCS/ Audit.lean` 严格 **0 命中**。

## 3. 仍位于 Lean 核外的次要推论（透明披露）

- 论文中的两个**零残余重叠次要推论**（Corollary 1b: $\rho_4 \ge 19/10$ 与 Corollary 2b: $\rho_5 \ge 33/17$）以及第 4 节的穷举 $2n-1$ 障碍搜索统计，均由独立的 `verify.py` 与 `search.cpp` 计算验证（均弱于已 100% Lean 端到端证明的主定理 $23/12$ 与 $39/20$），未重复在 Lean 4 中编码。
