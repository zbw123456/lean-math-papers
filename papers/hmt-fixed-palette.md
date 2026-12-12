# 固定调色板的分层界与方形图的列表预算

Hanson、MacGillivray、Toft 的《Choosability of Bipartite Graphs》在印刷页 187–188 由定理 1 推导两个下界。该文发表于 1996 年《Ars Combinatoria》44 卷，第 183–192 页。本批对照期刊扫描本的公式、下标及分母约定。[原文第 187 页](https://combinatorialpress.com/article/ars/Volume%20044/volume-44-paper-14.pdf#page=5)

## 推论 1.1

设 N 为一个坏列表实例使用的颜色数，k 为每份列表的大小。对 0≤ℓ≤N，记 D 为 C(N−k,ℓ)+C(N−k,ℓ−k)，第二项在 ℓ<k 时记为零。原文以 2 C(N,ℓ)/D 的层最大值，再对 N≥2k−1 取下界。图的阶数是整数，Lean 先将每层比值向上取整，再取有限层的最大值和所有可用 N 的自然数下确界。HMTLayerOrders.weight_pos 验证分母在原文域内严格为正。corollary_1_1 用原图实际达到的最小坏实例完成证明；没有假定实数比值在某个有限 N 上取最小值。[推论 1.1](https://combinatorialpress.com/article/ars/Volume%20044/volume-44-paper-14.pdf#page=5)

## 推论 1.2 与性质 B

在 N 个标号元素的底集上，用 m_N(k) 表示不能用两种颜色使每个 k 元超边都同时接触两种颜色的最小超边数。边族是有限集合，重复的输入行不重复计数，底集可含孤立元素。HMTPropertyB.layer_fails 证实 N≥2k−1 时这个最小值有见证。对 k≤M，以固定的 M 元层计数得到

$$m_{2M-1}(k)\ge m_{2M}(k)\ge\frac{\binom{2M}{M}}{2\binom{2M-k}{M-k}}.$$

当 k≥1 时，该分式等于原文的有理数乘积

$$2^{k-1}\prod_{i=0}^{k-1}\left(1+\frac{i}{2M-2i}\right).$$

HMTMiddleProduct.balance 使用二次选择的恒等式约去阶乘，formula 与 erdos_product 逐项核对分母非零和自然数减法。原文将此推论归给 Erdős [7]，这里验证的是 HMT 所列证明。HMTPropertyB.m_three 以十四点下界和七组三元组证明无固定底集时 m(3)=7。exact_double 给出第 188 页公式中的 n(3)=2m(3)。[推论 1.2 及其证明](https://combinatorialpress.com/article/ars/Volume%20044/volume-44-paper-14.pdf#page=5)

## 有限数值与全着色应用

结合最小坏调色板的两色覆盖计数和中间层不等式，可由一个有限的自然数表排除坏实例。每个表由 Lean 内核重新计算，二项式的阶乘算法另有一般正确性证明。分别得到 n(4)≥25，n(5)≥47，n(6)≥89，n(7)≥168，n(8)≥320。由原文定理 3 的递推，还有 n(4)≤40，n(5)≤102，n(6)≤304。这些是本库从原文不等式推出的数值界，未断言最优。[分层不等式](https://combinatorialpress.com/article/ars/Volume%20044/volume-44-paper-14.pdf#page=5) · [递推构造](hmt-recurrence.md)

取 Kₜ,ₜ 的每条边至少 t 色。通过正则二部图剩余顶点列表的等价关系，7≤t≤12 时保证全着色的最小统一顶点预算为 t+4，20≤t≤23 时为 t+5。前一项使用七组三元组反例，后一项使用递推的四元列表反例。两处反例均给出实际列表，并保留所有顶点和边各自独立选取列表的量词。[正则剩余列表等价](bkw-regular-residual.md)
