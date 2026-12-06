# Alon（1999）：命题 4.2 与引理 4.4

## 来源与完成范围

Noga Alon, *Combinatorial Nullstellensatz*, Combinatorics, Probability and Computing 8 (1999), 7–29。
[期刊 DOI](https://doi.org/10.1017/S0963548398003411)；[作者公开稿](https://www.tau.ac.il/~nogaa/PDFS/null2.pdf)。
2026-11-19 核对作者稿第 6–7 页，渲染目视检查命题 4.2、引理 4.4 和命题证明。
页码属于作者稿，不是期刊页码。引理 4.4 在原稿中仅陈述并引用文献 [11]；这里补上基于多项式展开和下降阶乘行列式的本地证明，不声称逐行复刻 [11]。

状态：**`kernel_checked`**。已完成命题 4.2、引理 4.4 及所需辅助结果；
后续[定理 4.3 的二元界](alon-1999-erdos-heilbronn.md) 和[定理 4.5 的一般集合族下界](alon-1999-general-restricted-sums.md) 也已从本命题推出；[定理 4.6 的 s 元界](alon-1999-fixed-cardinality-sums.md) 已进一步由 4.5 推出。[命题 4.7](alon-1999-product-restricted-sums.md) 另直接由 4.1 推出。4.7 的取等范围另已验证，整篇论文尚未完成，也不声称首次形式化。

## 命题陈述与编码

令 `p` 为素数，`A₀,…,Aₙ₋₁ ⊆ ZMod p` 非空，且基数两两不同。若

\[
\sum_{i=0}^{n-1}|A_i|\le p+\binom{n+1}{2}-1,
\]

则两两不同的代表元所形成的和集合满足

\[
\left|\left\{\sum_i a_i:\ a_i\in A_i,\ i\ne j\Rightarrow a_i\ne a_j\right\}\right|
\ge \sum_i|A_i|-\binom{n+1}{2}+1.
\]

原文使用 `k + 1` 个集合，这里用 `n`；取 `n = k + 1` 即原式。
公开接口为 [DistinctSums.lean](../MathPapers/Combinatorics/DistinctSums.lean) 中的
`MathPapers.Combinatorics.AlonDistinct.proposition_4_2`。

| 原文条件/对象 | Lean 编码及注意事项 |
| --- | --- |
| 素数模数与集合族 | `hp : p.Prime`，`A : Fin n → Finset (ZMod p)` |
| 每个集合非空 | `∀ i, (A i).Nonempty` |
| 基数两两不同 | `Function.Injective (fun i => (A i).card)`，没有假设基数按大小排序 |
| 两两不同的代表元 | `distinctSums` 是网格中单射选择的求和像；没有用多项式定义代替这一本义 |
| 总基数上界 | `≤ p + (n + 1).choose 2 - 1`，保留原文的非严格上界 |
| 减法语义 | 先证明不同非负整数之和至少为 `n.choose 2`，确保 `m ≥ 0`，没有隐藏的截断情形 |
| 零个变量 | Lean 接口也覆盖 `n = 0` 的空和情形；原文对应 `n ≥ 1` |

## 关键系数公式

设 `cᵢ ∈ ℕ`、`m ∈ ℕ`，且 `∑cᵢ = m + binom(n,2)`，令

\[
L=\sum_i X_i,\qquad V(X)=\prod_{i<j}(X_j-X_i),\qquad
K=[X_0^{c_0}\cdots X_{n-1}^{c_{n-1}}]L^mV(X).
\]

[VandermondeCoefficient.lean](../MathPapers/Combinatorics/VandermondeCoefficient.lean)
首先证明任意交换整环上的清分母恒等式：

\[
\left(\prod_i c_i!\right)K=m!\prod_{i<j}(c_j-c_i).
\]

这是 `AlonVandermonde.vandermonde_coeff_identity`，不要求阶乘可逆，也不要求指数两两不同。
随后在域中、显式假设每个阶乘非零时，得到 `vandermonde_coeff_formula`：

\[
K=\frac{m!}{\prod_i c_i!}\prod_{i<j}(c_j-c_i).
\]

差在系数环中计算，允许负数，不是自然数截断减法。清分母版本可取整数系数；商版本可取有理数或满足分母条件的素数域。

系数证明分三步：

1. 从 multinomial theorem 提取 `L^m` 的单项式系数。
2. 对任意单项式 `X^b`，证明乘以 `∏cᵢ!` 的目标系数等于 `m! ∏cᵢ^(下降 bᵢ)`。当某个 `bᵢ > cᵢ` 时，分别证明系数与下降阶乘为零；其余情形用阶乘乘积恒等式。
3. 按置换展开 Vandermonde 行列式，逐项转成下降阶乘。下降阶乘多项式首一、次数依次为 `0,…,n−1`，其求值行列式等于普通 Vandermonde 行列式，得到差积。

`vandermondePolynomial` 使用行列式编码，并单独证明它等于原文方向的乘积 `∏ᵢ<ⱼ(Xⱼ−Xᵢ)`。
反向指数例子核对符号，三变量例子核对交错展开。

## 从系数到命题 4.2

取 `cᵢ = |Aᵢ| − 1`、`m = ∑cᵢ − binom(n,2)`：

- 非空和不同基数给出不同的非负整数 `cᵢ`；通过有限集最大元归纳证明 `binom(n,2) ≤ ∑cᵢ`，从而 `m ≥ 0`。
- 总基数条件给出 `m < p`，每个集合的基数至多为 `p` 则给出 `cᵢ < p`。
- 因此 `m!`、每个 `cᵢ!` 模 `p` 非零，`cᵢ` 的模 `p` 像仍两两不同，Vandermonde 差积也非零。
- 乘积总次数至多 `binom(n,2)`；非零目标系数与 `L^m` 的次数上界给出相反的不等式，得到本次应用所需的精确次数。
- 证明 `eval a V ≠ 0 ↔ Function.Injective a`，把 `distinctSums` 对应到定理 4.1 的受限和。
- 调用本项目的 `AlonRestricted.theorem_4_1` 得到 `m + 1` 下界，再换回基数表达式。

原稿第 7 页证明末句印成 `m = ∑cᵢ + deg(h)`，与同页前面定义矛盾。
本实现按前面的定义、引理 4.4 和定理 4.1 使用 `m + deg(h) = ∑cᵢ`，没有把笔误作为假设。

## 声明对应

| 步骤 | 命名空间中的声明 |
| --- | --- |
| 多项式展开的系数 | `AlonVandermonde.linearSum_pow_coeff` |
| 阶乘加权的单项式系数 | `AlonVandermonde.scaled_monomial_coeff` |
| 下降阶乘行列式 | `AlonVandermonde.falling_factorial_det` |
| 引理 4.4 | `AlonVandermonde.vandermonde_coeff_identity`, `vandermonde_coeff_formula` |
| 原文乘积与行列式编码 | `AlonVandermonde.vandermondePolynomial_eq_prod`, `vandermondePolynomial_expansion` |
| 次数上界与单射限制 | `AlonVandermonde.vandermondePolynomial_totalDegree_le`, `vandermondePolynomial_eval_ne_zero` |
| 非负指数 | `AlonDistinct.choose_card_le_sum`, `choose_le_sum_of_injective` |
| 模素数非零系数 | `AlonDistinct.factorial_cast_ne_zero`, `vandermonde_coeff_ne_zero` |
| 集合对应 | `AlonDistinct.mem_distinctSums`, `distinctSums_eq_restrictedSums` |
| 应用定理 4.1 | `AlonDistinct.distinct_sum_card_lower_bound` |
| 命题 4.2 的基数接口 | `AlonDistinct.proposition_4_2` |

## 复用与审计

固定 mathlib 提交 `c44e0c8ee63ca166450922a373c7409c5d26b00b`，主要复用：

- [Multinomial.lean](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Data/Nat/Choose/Multinomial.lean)：Kyle Miller、Pim Otte 的多项式展开及阶乘关系。
- [Vandermonde.lean](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/LinearAlgebra/Vandermonde.lean)：Anne Baanen、Peter Nelson 的 Vandermonde 行列式与首一多项式求值矩阵接口。
- [Pochhammer.lean](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/RingTheory/Polynomial/Pochhammer.lean)：Kim Morrison 的下降阶乘多项式。
- 本项目已验证的定理 4.1，它再复用 mathlib 的组合零点定理。

没有调用现成和集定理，也没有使用先前的 Cauchy–Davenport 结果。
[依赖审计](../scripts/CheckAlonDependencies.lean) 从编译后的证明项和类型递归检查：

- 所有被检查的证明不得导入 `Mathlib.Combinatorics.Additive.*`，不得调用命中禁止名称片段的外部和集声明。
- 命题 4.2 必须到达本地定理 4.1、系数公式和单射限制等价式，进而到达组合零点定理。
- 系数恒等式及商形式必须到达本地的 `scaled_monomial_coeff` 和 `falling_factorial_det`；系数公式本身不需要组合零点定理。
- 命题的显式指数接口与基数接口分别检查 14,226 / 14,238 个可达声明；系数恒等式及商形式分别检查 11,165 / 11,175 个声明。

`python3 scripts/verify.py` 还自动运行[拒绝负例](../scripts/check_alon_negative_controls.py)。本阶段引入四个：
故意导入旧和集模块、用旧 Cauchy–Davenport 证明充当受限和根、用定理 4.1 充当尚未完成系数应用的命题 4.2、用单独的多项式展开充当完整系数推导。
必须失败且出现预期诊断，语法错误或缺失缓存不算通过。修改只在临时文件中进行。
缓存脚本为第一个负例另备旧和集模块，接受的数学证明不导入它。
定理 4.3 阶段另增加二元缩减与饱和缺失的拒绝检查，4.5 阶段增加一般子集缩减、精确总和缩减和贪心序列缺失的检查，4.6 阶段增加常值特化和选择大小边界缺失的检查，4.7 阶段增加五个检查，该阶段合计 16 个。

名称与导入检查不能识别任意改名后的数学定理，因此本次也人工核对了主证明与直接调用。
全部声明仅使用 `propext`、`Classical.choice`、`Quot.sound`；审计程序不参与数学证明。

## 检查与成果计数

[九个检查](../MathPapers/Examples/DistinctSums.lean)：三变量系数、反向指数负号、含零指数、模 2 单集合、模 5 两集合下界及精确取等、`m = p−1` 边界、相同基数反例、去掉总基数上界的反例。
有限实例辅助检查编码，不替代一般证明。

本条目新增 21 个一般结果/辅助引理、3 个定义和 9 个检查；全项目最新计数见验证报告。
计数不等于独立新数学结果或整篇论文完成数。状态、公理与精确源码哈希见 [verification.json](../reports/verification.json)。
