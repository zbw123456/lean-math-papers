# Alon（1999）：定理 4.6 的 s 元受限和下界

## 原文与范围

Noga Alon, *Combinatorial Nullstellensatz*, Combinatorics, Probability and Computing 8 (1999), 7–29。
[期刊 DOI](https://doi.org/10.1017/S0963548398003411)；[作者公开稿第 8 页](https://www.tau.ac.il/~nogaa/PDFS/null2.pdf#page=8)。
2026-11-19 核对正文并目视检查第 8 页定理 4.6 及其证明。原文将结果归于 Dias da Silva 和 Hamidoune [21]，这里重建的是 Alon 从定理 4.5 推出的路线，不声称重建 [21] 的原始证明或首次形式化。

对素数 `p`、非空 `A ⊆ ZMod p`，设 `s∧A` 为 `A` 中恰好 `s` 个两两不同元素的和所组成的集合。定理断言

\[
|s^{\wedge}A|\ge\min\{p,\;s|A|-s^2+1\}.
\]

本条目覆盖这个下界、贪心序列公式、所有选择大小的边界及整数减法。它依赖已验证的[定理 4.5 下界](alon-1999-general-restricted-sums.md)。4.5 的普遍取等构造另已验证。[命题 4.7](alon-1999-product-restricted-sums.md) 另已直接由定理 4.1 推出；整篇论文尚未完成。
状态：**`kernel_checked`**。全项目构建、公理审计、正向依赖入口及拒绝负例均通过；最新计数见验证报告。

## Lean 对象与接口

源文件：[FixedCardinalitySums.lean](../MathPapers/Combinatorics/FixedCardinalitySums.lean)，命名空间 `MathPapers.Combinatorics.AlonFixed`。

| 数学对象 | Lean 表示及保证 |
| --- | --- |
| 恰好 `s` 项的受限和 | `distinctSumsOfCard A s := distinctSums (fun _ : Fin s => A)` |
| 两两不同 | `mem_distinctSumsOfCard` 使用单射 `v : Fin s → R`，所有 `v i ∈ A` |
| 无序子集的解释 | `mem_distinctSumsOfCard_iff_subset` 证明等价于存在 `B⊆A`、`B.card=s` 且 `∑ x∈B,x=z` |
| 原文接口 | `theorem_4_6 hp A hA s`，保留 `A.Nonempty`，在 `ℤ` 中写下界 |
| 更一般接口 | `fixed_cardinality_bound` 对所有有限 `A`、所有 `s : ℕ` 成立 |
| 自然数接口 | `fixed_cardinality_bound_nat` 给出 `min p (s * A.card + 1 - s^2) ≤ card (s∧A)` |
| 饱和接口 | `saturated_eq_univ` 在整数表达式至少为 `p` 时推出 `s∧A=univ` |

子集解释通过单射元组的像，以及有限子集与 `Fin s` 的等价来证明。集合像消除了排列带来的重复，基数计数不同的和，而非选择方法的数量。
这些语义与边界引理对任意交换加法幺半群成立；素数域条件用于下界定理。

原文未单独讨论 `s=0`。这里采用空和为零的约定，显式覆盖该情形；底层接口还允许空集 `A`。原文接口中的非空条件保留用于对照，证明可以使用更强的全有限集版本。

## 证明路线

记 `a=|A|`。

1. **常值贪心序列。** 对 `Fin (k+1)` 归纳，证明 `greedySizes (fun _ => a) i = a−i`。该自然数恒等式在越过零以后仍成立；当 `k+1≤a` 时，末项严格为正。
2. **精确总和。** 在 `s=k+1≤a` 时，逐项证明 `(a−i)+i=a` 并求和，得到 `∑b′ᵢ + binom(s,2)=s*a`。先写加法恒等式，确保转为整数时不会隐藏自然数减法的截断。
3. **三角数合并。** 归纳证明 `binom(s,2)+binom(s+1,2)=s²`，由此在 `ℤ` 中得到 `∑b′ᵢ−binom(s+1,2)+1=s*a−s²+1`。
4. **可行的正选择大小。** 将所有 `Aᵢ` 取为 `A`，直接调用本地 `AlonGeneral.theorem_4_5`。基数非增条件由常值性满足，`s≤a` 保证最后一个贪心基数为正。第 3 步将其下界化成定理 4.6 的表达式。饱和情形已经包含在 4.5 中。
5. **零选择。** 单独证明 `0∧A={0}`，所以基数为一，符合下界。
6. **选择大小过大。** 当 `a<s` 时，大小为 `s` 的子集不存在，故 `s∧A=∅`。另一方面 `s≥1` 且 `a+1≤s`，所以 `s*a−s²+1≤1−s≤0`。原文“没有需要证明的内容”在这里被落实为两个命名引理。
7. **全局接口。** 合并以上分支，保留原文的整数减法，再导出自然数接口及饱和等于全域的推论。

| 步骤 | 命名声明 |
| --- | --- |
| 常值公式、末项正性 | `greedySizes_const`, `greedySizes_const_last_pos` |
| 总和与整数恒等式 | `sum_greedySizes_const`, `adjacent_choose_sum`, `greedy_bound_identity` |
| `s≤|A|`，含 `s=0` | `bound_of_le_card` |
| 过大选择的空和集 | `distinctSumsOfCard_eq_empty_of_card_lt` |
| 对应整数界非正 | `bound_nonpos_of_card_lt` |
| 全部有限集的整数界 | `fixed_cardinality_bound` |
| 原文接口、自然数接口 | `theorem_4_6`, `fixed_cardinality_bound_nat` |
| 饱和 | `saturated_eq_univ` |

## 整数与自然数减法

原文的 `s*a−s²+1` 在 `s>a` 时可以为负，因此主接口使用 `ℤ`。
自然数版本采用 `s*a+1−s²`，即先加一再截断；它等于整数表达式与零的最大值。
不能把全局自然数下界写成 `(s*a−s²)+1`：当 `a=2,s=3` 时，该表达式为一，而受限和为空。这个错误公式有专门的 Lean 反例。
在 `s≤a` 的可行范围，二者均等于 `s*(a−s)+1`，但主定理不把此范围假设偷偷推广到所有 `s`。

`distinctSumsOfCard_one` 给出 `1∧A=A`；`distinctSumsOfCard_card` 给出 `|A|∧A={∑x∈A,x}`。它们包含单点集、空集及全基数选择的准确含义。

## 验证与依赖审计

运行 `python3 scripts/verify.py` 检查默认构建、所有命名声明的公理依赖、证明路线及拒绝负例。本条目新增 17 个一般结果/辅助引理、1 个定义、[14 个检查](../MathPapers/Examples/FixedCardinalitySums.lean)。全项目最新计数见验证报告；这些数量不是独立新数学结果或论文完成数。

检查覆盖：贪心序列越过零、空选择、空集上的正选择、单项和、全基数选择、过大选择的负整数界、错误自然数减法、三项和下界及取等、临界饱和、严格饱和、素数 2、空集整数接口，以及合数模数反例。有限计算只使用内核检查的 `decide`。

[依赖审计](../scripts/CheckAlonDependencies.lean) 新增五个入口：

| 入口 | 可达声明数 |
| --- | ---: |
| `bound_of_le_card` | 14,443 |
| `fixed_cardinality_bound` | 14,459 |
| `theorem_4_6` | 14,460 |
| `fixed_cardinality_bound_nat` | 14,461 |
| `saturated_eq_univ` | 14,460 |

这些入口必须到达本地 `theorem_4_5`、常值贪心公式、末项正性、总和、三角数恒等式、整数化简及零选择引理。完整范围的入口还必须到达子集解释、过大选择的空集结论及整数界非正证明。
此前 4.5 的子集缩减与饱和、4.2、Vandermonde 系数、4.1 及组合零点定理检查继续适用。
禁止接受的证明导入 `Mathlib.Combinatorics.Additive.*` 或调用现成和集下界，也禁止绕经先前的本地 Cauchy–Davenport 证明。

[拒绝负例](../scripts/check_alon_negative_controls.py) 从九个扩展为 11 个：新增省略常值集合族特化、仅给出 `s≤|A|` 范围却省略过大选择边界两种情况。脚本仅修改审计临时副本，要求失败信息匹配预期诊断；语法错误或缺缓存不算通过。
后续命题 4.7 增加五个拒绝检查，该阶段合计 16 个。
名称检查有其局限，本次也人工核对主证明和直接调用；审计程序不作为数学公理。

本次没有增加 mathlib 导入或改变版本。最终验证状态、公理依赖、正向入口与拒绝负例，以及精确源码/配置哈希见 [verification.json](../reports/verification.json)。
