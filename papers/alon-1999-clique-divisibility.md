# Alon（1999）命题 6.2 · 与非空顶点集相交的团数

设 \(p\) 为素数，\(G=(V,E)\) 为有限简单图，\(d\) 为自然数。若 \(|V|>d(p-1)\)，就存在非空顶点集 \(U\)，使与 \(U\) 至少共有一个顶点的 \(d\) 阶团数被 \(p\) 整除。每个团由无序顶点集确定，只计一次，即使它与 \(U\) 有多个共同顶点。Lean 接口直接对 `G.cliqueFinset d` 按交集非空进行筛选，对所得基数断言自然数整除。[Alon 作者稿第 11 页，命题 6.2](https://www.tau.ac.il/~nogaa/PDFS/null2.pdf#page=11) · [Lean 主证明](../MathPapers/Combinatorics/CliqueDivisibility.lean)

## 容斥公式与布尔网格

令 \(\mathcal H\) 为全部 \(d\) 阶团，\(K(I)=|\{T\in\mathcal H:I\subseteq T\}|\)。原文的容斥多项式和最终用于组合零点定理的多项式分别为

\[
 Q(X)=\sum_{\varnothing\ne I\subseteq V}(-1)^{|I|+1}K(I)\prod_{i\in I}X_i,
 \qquad
 F(X)=\prod_{v\in V}(1-X_v)-1+Q(X)^{p-1}.
\]

| Lean 声明 | 原文对应及证明 |
| --- | --- |
| `signed_powerset_sum`、`inclusionPolynomial_regroup` | 先按包含 \(I\) 的团 \(T\) 交换求和，再展开乘积，得到 \(Q=\sum_{T\in\mathcal H}(1-\prod_{v\in T}(1-X_v))\)。幂集中的空项对应常数 1。 |
| `inclusionPolynomial_eval` | 取示性向量 \(1_U\)。与 \(U\) 相交的团对应的项等于 1，其余项等于 0。该等式对任意交换环成立，特别给出整数中的精确计数以及它在 \(\mathbb F_p\) 中的像。 |
| `extensionCount_zero`、`power_degree_lt` | \(\lvert I\rvert>d\) 时没有团包含 \(I\)，故 \(\deg Q\le d\)，而 \(\deg Q^{p-1}\le d(p-1)<\lvert V\rvert\)。 |
| `cliquePolynomial_coeff`、`boolean_nonzero` | 常数项和 \(Q^{p-1}\) 对全变量单项式的系数贡献均为零，故 \([\prod_v X_v]F=(-1)^{\lvert V\rvert}\ne0\)，并且 \(\deg F=\lvert V\rvert\)。原文定理 1.2 应用于每个坐标的取值集 \(\{0,1\}\)。 |
| `cliquePolynomial_eval_ne_zero_iff`、`proposition_6_2` | 空集给出 \(F(0)=0\)。对非空 \(U\)，原点指示乘积为零。费马小定理给出 \(F(1_U)\ne0\) 当且仅当相交团数为零模 \(p\)。这把网格见证转成了所求顶点集。 |

## 边界与严格性

- \(d=0\) 时，唯一的零阶团是空集，对每个 \(U\) 相交团数都是 0。没有顶点时，严格基数假设无法成立。图中没有 \(d\) 阶团时，相交数也总为 0，包括 \(d>|V|\) 的情况。
- \(d=1\) 时，相交团数恰为 \(|U|\)。在 \(K_3\) 中取一个顶点会遇到两条边。在 \(K_5\) 中取三个顶点会遇到九条边，分别给出 \(p=2\) 和 \(p=3\) 的正计数例子。两个例子的顶点数都恰比阈值多 1。
- **对每个素数 \(p\) 和每个 \(d>0\)，等号处都有反例。** 取 \(p-1\) 个两两不相连的 \(K_d\)，顶点数正好是 \(d(p-1)\)。Lean 证明每个 \(d\) 阶团恰是其中一块。每个非空 \(U\) 遇到的块数介于 1 与 \(p-1\) 之间。[边界引理及参数化反例](../MathPapers/Examples/CliqueDivisibility.lean)

## 依赖审计

主模块含 12 个定理及辅助引理、5 个定义。实例模块另含 10 个检查及 2 个定义。8 个审计入口分别检查幂集展开、按团重排、每团贡献、次数、关键系数、布尔网格、费马判据和最终命题。主命题的传递依赖有 12,439 个声明，图论库依赖限于图与团的定义、可判定性、团成员关系和基数投影。布尔网格与原点乘积的通用引理复用了定理 6.1 模块中的实现。6 个拒绝负例检查省略重排、次数、系数、组合零点定理、费马步骤和引入包装后的外部图论结果。[审计脚本](../scripts/CheckAlonCliqueDependencies.lean) · [团计数依赖日志](../reports/alon-clique-dependencies.log) · [验证报告](../reports/verification.json)
