# Bhatia–Davis 方差上界：首个形式化条目

## 来源与核对范围

- Rajendra Bhatia, Chandler Davis, *A Better Bound on the Variance*, American Mathematical Monthly 107(4), 353–357 (2000). [出版方记录](https://www.tandfonline.com/doi/abs/10.1080/00029890.2000.12005203)，DOI `10.1080/00029890.2000.12005203`。出版页面的 2018 年是上线日期，论文年份为 2000。
- Vedula N. Murty, *An Elementary Proof of the Inequality: variance ≤ (M − x̄)(x̄ − m)*, Crux Mathematicorum 29(5), 309–310 (2003). [出版方公开全文](https://cms.math.ca/wp-content/uploads/crux-pdfs/CRUXv29n5.pdf)。PDF 第 53–54 页即印刷页 309–310；已渲染并目视核对公式 (1)–(5)、非负差值恒等式和等号说明。
- 查阅日期：2026-11-19。2000 原论文全文本次未取得；不声称逐行核对其证明，也不替它猜定理编号。采用可读的 2003 证明核对标量公式。

## 正式数学对象

设 `s` 为有限索引集，实权重 `wᵢ ≥ 0` 且 `∑ wᵢ = 1`。令

\[
\mu=\sum_{i\in s}w_i x_i,\qquad
V=\sum_{i\in s}w_i(x_i-\mu)^2.
\]

在每个 `i ∈ s` 满足 `m ≤ xᵢ ≤ M` 时，要证

\[
V\le (M-\mu)(\mu-m)\le\frac{(M-m)^2}{4}.
\]

核心等式是

\[
(M-\mu)(\mu-m)-V
=\sum_{i\in s}w_i(M-x_i)(x_i-m).
\]

右侧逐项非负。这个表示也明确了取等与端点支持的联系。

## 语义差异必须保留

- Murty 原文是等权有限样本；这里首先证明任意非负归一权重版本，等权样本是特例。
- 原文的 `m,M` 是样本最小值和最大值；这里允许任意有效上下界，因而范围更一般。
- 使用总体方差，非带 `n−1` 分母的无偏样本方差。
- 允许零权重；零权重处的数据不影响均值和方差，但主定理为便于使用仍要求所有 `i ∈ s` 满足区间条件。
- 空集无法满足权重和为 1；退化区间 `m=M` 可以包含在定理中。
- 当前不是一般测度空间、无限分布或矩阵/算子版本的形式化。

## 与现有形式化的关系

固定 mathlib 提交 `c44e0c8ee63ca166450922a373c7409c5d26b00b` 已包含
[`ProbabilityTheory.variance_le_sub_mul_sub`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Probability/Variance.lean#L358)。
本项目的有限和证明没有调用这个已存在的方差定理，只使用 mathlib 的代数、实数和证明策略。
本条目不声称首次形式化 Bhatia–Davis；新增价值是清楚的论文映射、有限权重接口、可复现审计及后续扩展基础。

## 声明映射

所有声明位于 `MathPapers.Probability` 命名空间。

| Lean 声明 | 数学含义 / 原文位置 |
| --- | --- |
| `mean`, `variance` | 加权均值与总体方差定义；对应 p.309 定义的加权版本 |
| `variance_nonneg` | 辅助引理：方差非负 |
| `variance_eq_second_moment_sub_mean_sq` | p.309 公式 (5) 前的二阶矩展开式的加权版本 |
| `bhatia_davis_gap` | p.310 首个求和恒等式的归一、加权版本 |
| `bhatia_davis` | p.309 公式 (2) 的有限加权版本 |
| `bhatia_davis_eq_iff` | p.310 的等号条件，精确加入零权重分支 |
| `mean_bound_le_range_bound` | p.310 中段的完全平方比较 |
| `variance_le_range_sq` | p.309 公式 (1)；经典推论，不能作为 2000 年新结果计数 |
| `uniform_bhatia_davis` | 直接给出非空有限样本的 `1/n` 形式，对应 p.309 公式 (2) |

证明状态以 `reports/verification.json` 的成功记录及对应源码哈希为准。
