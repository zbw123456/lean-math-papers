# Alon（1999）：定理 4.1 的受限和下界

## 原文与范围

Noga Alon, *Combinatorial Nullstellensatz*, Combinatorics, Probability and Computing 8 (1999), 7–29。
[期刊 DOI](https://doi.org/10.1017/S0963548398003411)；[作者公开稿](https://www.tau.ac.il/~nogaa/PDFS/null2.pdf)。
2026-11-19 核对并渲染目视检查作者稿第 5–6 页中的定义、定理 4.1 及完整证明。
这里使用作者稿页码，不是期刊页码。原文将此结果归于参考文献 [11]；本项目重建的是这里的多项式证明，不声称首次发现或首次形式化。

状态：**`kernel_checked`**。已完成定理 4.1、所需辅助引理和七个边界/取等检查。
后续命题 4.2 与引理 4.4 也已完成，见[两两不同受限和对照](alon-1999-distinct-sums.md)；[定理 4.3 的二元界](alon-1999-erdos-heilbronn.md) 和[定理 4.5 的一般集合族下界](alon-1999-general-restricted-sums.md) 已由 4.2 推出。尚未完成整篇论文；此前定理 3.2 的工作另见 [Cauchy–Davenport 对照](alon-1999.md)。
同一集合的[定理 4.6 的 s 元下界](alon-1999-fixed-cardinality-sums.md) 也已由 4.5 推出，包含所有选择大小和整数减法边界。
[命题 4.7 的乘积限制下界](alon-1999-product-restricted-sums.md) 已用 `h=X₀X₁−1` 直接由本条目推出，包含二项式系数、饱和和单元素边界。

## 数学陈述与 Lean 编码

对素数 `p`、有限非空集合 `Aᵢ ⊆ ZMod p` 和多项式 `h`，定义

\[
S_h=\left\{\sum_i a_i:\ a_i\in A_i,\ h(a)\ne0\right\}.
\]

设 `|Aᵢ| = cᵢ + 1`，`deg h ≤ ∑ᵢ cᵢ`，并置 `m = ∑ᵢ cᵢ − deg h`。如果

\[
\left[\prod_i X_i^{c_i}\right]\left(\left(\sum_i X_i\right)^m h\right)\ne0,
\]

则 `|Sₕ| ≥ m + 1`，从而 `m < p`。

[主文件](../MathPapers/Combinatorics/RestrictedSums.lean) 中的命名空间为
`MathPapers.Combinatorics.AlonRestricted`。公开接口 `theorem_4_1` 返回基数下界与 `m < p` 的合取。

| 数学对象/条件 | Lean 编码及范围说明 |
| --- | --- |
| `x₀,…,xₖ` | 任意有限指标类型 `σ`；取 `σ = Fin (k + 1)` 即原文变量族 |
| 集合 `Aᵢ` | `A : σ → Finset (ZMod p)`，基数计数不同的和 |
| 限制多项式 | `h : MvPolynomial σ (ZMod p)`；条件是求值非零 |
| 指数向量 | `c : σ →₀ ℕ`；`c.degree` 等于所有坐标之和，有限支撑不限制有限指标上的向量 |
| 非空及基数 | `∀ i, (A i).card = c i + 1` 已蕴含逐个非空 |
| `m` 的含义 | 显式要求 `h.totalDegree ≤ c.degree`，使自然数减法与原文非负指数一致 |
| 原文隐含的指数条件 | 若 `deg h > ∑cᵢ`，原式负指数并非多项式；本接口不将其截断为零后误纳入定理 |
| `h = 0` | mathlib 定义零多项式总次数为零；非零系数假设自动排除此情况，无需额外前提 |
| 特征界 | 没有预设 `m < p`；证明下界后由 `|Sₕ| ≤ p` 推出 |

核心接口 `restricted_sum_card_lower_bound` 更一般：系数可在任意交换整环中，网格有限；
给定自然数 `m`、`m + h.totalDegree = t.degree` 及 `t i < (A i).card`，证明同一基数下界。
素数域接口是这一证明的特化；一般整环接口本身不宣称特征界。

## 证明与关键引理

反设 `|Sₕ| ≤ m`，将所有受限和列入长度为 `m` 的列表 `E`，不足部分补零。
列表保留重复元素，所以即使 `m ≥ p`，构造仍然合法。构造

\[
L=\sum_i X_i,\qquad P_E=\prod_{e\in E}(L-e),\qquad Q=hP_E.
\]

每个网格点处，或 `h` 为零，或该点的和属于 `E`，两种情形都使 `Q` 为零。
另一方面，`Q` 的目标系数与 `L^m h` 的相同，且总次数至多目标单项式的次数。
非零目标系数又给出相反的次数不等式，于是满足组合零点定理的精确次数条件，得到非零网格点并导出矛盾。

| 原文步骤/补齐细节 | 本地定义或引理 |
| --- | --- |
| 坐标之和及求值 | `linearSum`, `linearSum_totalDegree_le`, `linearSum_eval` |
| 受限和集合及成员条件 | `restrictedSums`, `mem_restrictedSums` |
| 允许重复的因子乘积 | `shiftedProduct`（对列表递归定义） |
| 选取有 `m` 个元素的多重集 | `exists_covering_list`：`S.toList ++ replicate (m - S.card) 0` |
| 乘积总次数至多因子个数 | `shiftedProduct_totalDegree_le` |
| 平移因子只改变较低次项 | `shiftedProduct_sub_pow_totalDegree_lt` |
| 乘上任意 `h` 后仍保持目标最高次系数 | `shiftedProduct_top_coeff` |
| 输入和等于某根时乘积为零 | `shiftedProduct_eval_zero` |
| 原文公式 (6)：整个网格上为零 | `restricted_product_eval_zero` |
| 组合零点定理矛盾 | `restricted_sum_card_lower_bound` |
| 定理 4.1 及 `m < p` | `theorem_4_1` |

系数引理没有将原文的“系数相同”作为前提。先对列表归纳，证明非空列表满足
`totalDegree (P_E − L^|E|) < |E|`，再乘 `h`，用超次数系数为零得到系数相等。
空列表单独处理，避免零多项式的总次数为零时出现错误的严格不等式 `0 < 0`。
整个证明不需要假设所有最高次项都不相消；精确总次数由给定的非零目标系数保证。

## 验证、依赖与边界

复用 mathlib 的组合零点定理
[`MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Combinatorics/Nullstellensatz.lean#L249)
（文件作者 Antoine Chambert-Loir）及有限集、多项式、整环等基础接口。没有重新证明组合零点定理本身。

验证命令 `python3 scripts/verify.py` 构建所有模块、逐项检查公理，并运行
[编译后依赖审计](../scripts/CheckAlonDependencies.lean)。对本条目的两个主接口：

- 禁止导入任何 `Mathlib.Combinatorics.Additive.*` 模块。
- 递归遍历类型和证明项，拒绝非本项目名称中含 `cauchy_davenport`、`restricted_sum`、`sumset` 或 `erdos_heilbronn` 的声明。
- 必须到达组合零点定理、列表补齐、最高次系数保持及网格消失三个本地辅助引理。
- 额外拒绝依赖本项目先前的 `Alon.*` 或 Cauchy–Davenport 公共接口。

导入边界与声明名检查是可执行的路线防护；它们不能凭名称识别任意改名后的和集定理。
本次也人工检查了完整主证明及其直接调用。该审计程序不作为证明公理使用。
公理只涉及 `propext`、`Classical.choice`、`Quot.sound`，没有占位证明或额外公理。

[七个检查](../MathPapers/Examples/RestrictedSums.lean) 包括：零限制多项式给空集、模 2 的零次情形、模 2 下长度为 3 的重复补根、
`h = X` 且 `A = {0,1,2} ⊆ ZMod 5` 时的下界及精确受限和 `{1,2}`、模 2 的二元关键系数相消，以及省去系数假设后下界失败。

本条目新增 11 个一般结果/辅助引理、3 个定义、7 个实例；准确版本和源码哈希见
[验证记录](../reports/verification.json)。
