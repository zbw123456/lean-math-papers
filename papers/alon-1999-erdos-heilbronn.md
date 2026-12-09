# Alon（1999）：定理 4.3 的二元 Erdős–Heilbronn 界

## 来源与范围

Noga Alon, *Combinatorial Nullstellensatz*, Combinatorics, Probability and Computing 8 (1999), 7–29。
[期刊 DOI](https://doi.org/10.1017/S0963548398003411)；[作者公开稿](https://www.tau.ac.il/~nogaa/PDFS/null2.pdf)。
2026-11-19 核对并渲染目视检查作者稿第 6 页的命题 4.2 后续段落及定理 4.3。
这里是作者稿页码。Alon 指出取 `A₀ = A`、`A₁ = A \ {a}` 可得到临界基数以下的界，再说明定理 4.3 容易推出；本条目补齐这个推导。
原文将定理归于参考文献 [21]；这里不声称重建 [21] 的原始证明或首次形式化。

状态：**`kernel_checked`**。完成定理 4.3、子集缩减、饱和情形和小基数边界；
后续[定理 4.5 的下界](alon-1999-general-restricted-sums.md)、[定理 4.6 的 s 元界](alon-1999-fixed-cardinality-sums.md) 和[命题 4.7](alon-1999-product-restricted-sums.md) 另已完成；4.7 的取等范围另已验证，整篇论文尚未完成。前置证明见 [命题 4.2 与引理 4.4](alon-1999-distinct-sums.md)。

## 陈述与两种减法接口

对素数 `p` 和非空 `A ⊆ ZMod p`，定义

\[
S_2(A)=\{a+b:\ a,b\in A,\ a\ne b\}.
\]

定理断言

\[
|S_2(A)|\ge\min\{p,2|A|-3\}.
\]

[ErdosHeilbronn.lean](../MathPapers/Combinatorics/ErdosHeilbronn.lean) 中的命名空间是
`MathPapers.Combinatorics.AlonErdosHeilbronn`。

| 数学对象/条件 | Lean 编码及范围 |
| --- | --- |
| 素数与输入集合 | `hp : p.Prime`，`A : Finset (ZMod p)` |
| 二元受限和 | `restrictedPairSums A B := AlonDistinct.distinctSums ![A, B]` |
| 成员含义 | `mem_restrictedPairSums` 给出 `∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ a + b = z` |
| 原文接口 | `theorem_4_3` 保留 `A.Nonempty`，在 `ℤ` 中写 `min p (2 * card A - 3) ≤ card S₂(A)` |
| 自然数接口 | `erdos_heilbronn` 对所有有限 `A` 成立，包括空集；减法在 `ℕ` 中截断 |
| 单点集 | 受限和为空。原文整数下界为 `-1`，自然数接口下界为 `0`，二者明确区分 |
| 两点集 | 对不同的 `a,b`，受限和精确等于 `{a+b}`，不依赖域或素数条件 |

整数版本由已证的自然数界及整数算术导出，不把原文的 `-1` 悄悄改成 `0`。
集合基数始终计数不同的和，不计表示方法的个数。

## 推导路线

令 `a = |A|`。

1. **小基数。** 当 `a ≤ 1` 时不存在两个不同元素，直接证明受限和为空。此分支不调用需要两个非空集合的命题 4.2。
2. **临界值及以下。** 当 `a ≥ 2` 且 `2a ≤ p+3` 时，取 `x ∈ A`，对 `A` 与 `A.erase x` 应用命题 4.2。它们的基数是 `a`、`a−1`，非空且不同，总基数满足原文上界。由此得到 `2a−3`。
3. **删点不损失二元和。** 若某个表示的第二项恰好是 `x`，交换两项；两项不同保证交换后的第二项仍在 `A.erase x`。因此其实有 `restrictedPairSums A (A.erase x) = S₂(A)`，不只是包含关系。
4. **饱和子集。** 若 `p ≤ 2a−3`，先由 `a ≤ p` 排除 `p=2`。其余素数为奇数，故 `q=(p+3)/2` 满足 `2q=p+3` 且 `q≤a`。选择 `B ⊆ A`、`|B|=q`，并证明 `|B|≥2`。
5. **饱和。** 第 2 步对 `B` 给出 `|S₂(B)|≥2q−3=p`。由子集单调性，`S₂(B)⊆S₂(A)`，而整个域只有 `p` 个元素，故 `S₂(A)=univ`。
6. **合并。** 自然数主定理分小基数、临界值及以下、超过临界值三支，得到 `min` 形式，再转换成原文的整数接口。

专门的 `saturated_eq_univ` 接口覆盖阈值等号 `2a−3=p`。自然数主定理在等号处也可直接使用第 2 步。
`p=2` 时全域只有两个元素，受限和仅有一个元素；饱和前提在此不可能成立，不能错误套用奇素数的临界子集公式。

## 原文步骤到 Lean

| 步骤 | 声明 |
| --- | --- |
| 二元成员条件 | `mem_restrictedPairSums` |
| 子集单调性 | `restrictedPairSums_mono` |
| 从第二个集合删去一个点 | `restrictedPairSums_erase_right` |
| 空集、单点集 | `restrictedPairSums_self_of_card_le_one` |
| 精确两点边界 | `restrictedPairSums_pair` |
| 命题 4.2 的二集合接口 | `two_set_bound` |
| `2a ≤ p+3` 下的下界 | `bound_of_small_card` |
| 临界子集及其大小、奇偶条件 | `exists_saturating_subset` |
| 饱和时等于整个域 | `saturated_eq_univ` |
| 自然数主界 | `erdos_heilbronn` |
| 原文整数形式 | `theorem_4_3` |

取子集只复用 `Finset.exists_subset_card_eq`，以及基础的基数、素数奇偶和有限集算术引理。
新文件不需要额外的 mathlib 导入。其和集下界来自本项目命题 4.2，继续追溯到本地 Vandermonde 系数公式、定理 4.1 和 mathlib 组合零点定理。

## 验证与依赖审计

`python3 scripts/verify.py` 构建全部模块、逐声明运行 `#print axioms`、审计传递依赖并运行 88 个拒绝负例（包括后续 4.5、4.6、4.7 的检查）。
全部声明仅使用 `propext`、`Classical.choice`、`Quot.sound`，没有占位证明、自定义公理或原生求值证明绕过。

[依赖审计](../scripts/CheckAlonDependencies.lean) 对本条目新增四个入口：

| 审计入口 | 可达声明数 |
| --- | ---: |
| `bound_of_small_card` | 14,274 |
| `saturated_eq_univ` | 14,327 |
| `erdos_heilbronn` | 14,345 |
| `theorem_4_3` | 14,351 |

这些入口必须到达本地命题 4.2、二集合特化、删点等价式，以及此前的系数公式和组合零点定理。
饱和与完整主定理入口还必须到达临界子集、单调性和临界基数下界；完整主定理必须到达饱和结果与空/单点边界。
所有正向入口禁止导入 `Mathlib.Combinatorics.Additive.*`，禁止命中既有和集定理名称片段的外部依赖，并禁止借用先前的本地 Cauchy–Davenport 证明。

[拒绝负例脚本](../scripts/check_alon_negative_controls.py) 在此前四个检查上增加：
用一般命题 4.2 冒充尚未完成二元缩减的结果；用临界值以下的界冒充已完成饱和情形的主定理。
必须被正确的依赖检查诊断拒绝，不能以语法错误或缺少缓存冒充成功。临时副本不修改接受的数学代码。
名称检查不能识别任意改名后的数学定理；本次也人工核对了主证明及直接调用，审计程序不作为数学公理使用。

## 边界检查与计数

[九个检查](../MathPapers/Examples/ErdosHeilbronn.lean) 覆盖：空集、单点整数边界、模 2 的精确受限和、模 11 的临界值以下下界及取等、模 5 的阈值等号、模 7 的严格饱和、五点真子集缩减，以及模 8 子群的合数反例。

本条目新增 11 个一般结果/辅助引理、1 个定义和 9 个检查；全项目的最新计数见验证报告。
这不等于独立新数学结果或论文完成数。状态、公理和精确源码哈希见 [验证报告](../reports/verification.json)。
