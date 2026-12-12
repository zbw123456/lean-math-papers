# 奇素数阶皇冠图的精确列表全色数

设 $p>2$ 为素数。用 $H_p$ 表示从 $K_{p,p}$ 中删去一组完美匹配得到的皇冠图。每个顶点和每条边各自有一个列表，去重后均含至少 $p$ 种颜色。可以从这些列表选出合法全着色，且 $p$ 是保证所有此类输入均可着色的最小统一界。

## 结论对应的文献范围

- [Borodin、Kostochka 和 Woodall，1997 年发表本，第 7 节，第 202 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 的猜想 C 对二部多重图要求每个顶点有 $\Delta+2$ 色，每条边有 $\Delta+1$ 色。这里 $\Delta=p-1$，所以统一的 $p$ 色结论还可少用一种顶点候选色。本组只证明上述皇冠图族的结论。
- MacKeigan 与 Janssen，*Total Colourings of Direct Product Graphs*，[预印本元数据](https://arxiv.org/abs/1807.05842v2)记载 2018 年首发、2019 年修订。[2020 年发表本，第 69–70 页](https://cdm.ucalgary.ca/article/download/62679/54021/204863#page=3)在定理 2.3 的证明中，用彩虹完美匹配构造皇冠图的普通全着色。让匹配的两端在删边后继承该边颜色，就能把普通着色与带指定对角线的拉丁方联系起来。
- 本地证明把这种联系用于独立列表，使用 [Alon，1999 年发表，作者版第 2 页定理 1.2](https://web.math.princeton.edu/~nalon/PDFS/null2.pdf#page=2) 的组合零点定理及[奇素数阶幂等拉丁方的符号和](bkw-prime-crown-excess.md)。不主张数学或形式化首创。结论是存在性与最优统一界，未给出多项式时间算法。

## 从图到格点

以下名称均省略前缀 `MathPapers.Combinatorics.BKWCrownGeneral`。Lean 写 $p=n+1$，先对所有正阶建立系数判据，最后才加上奇素数假设。

1. 令左右两侧顶点分别为 $L_i,R_i$。`Graph.occurs`、`cross_iff` 和 `bipartite` 验证两侧之间恰有索引不同的边，每对出现一次。`Graph.maximum` 由两侧度数均为 $n$ 得到。边用行号 $i$ 和跳过 $i$ 的列号编码，故图有 $2p$ 个顶点及 $p(p-1)$ 条边。
2. 设 $p^2$ 个矩阵变量 $X_{ij}$ 和 $p$ 个额外变量 $Y_j$。对角元 $X_{ii}$ 代表 $L_i$，$Y_j$ 代表 $R_j$，非对角元代表边。每行按列序取 Vandermonde 乘积，每列把对角元换作 $Y_j$ 后按行序取同样的乘积。再乘 $\prod_{i\ne j}(Y_j-X_{ii})$ 得到 $P$。`Polynomial.formula_ne_zero` 将非零求值等同于所有冲突均已分色。`degree_bound` 给出总次数上界 $2p\binom p2+p(p-1)=(p-1)(p^2+p)$。
3. 在统一格点 $\{0,\ldots,p-1\}$ 上，合法着色必有 $X_{ii}=Y_i$。否则第 $i$ 个左顶点的颜色出现在每个列星的非对角元中。这 $p$ 个位置分属不同的行，必有一个落入第 $i$ 行，与该行的对角元冲突。`Grid.aligned` 形式化这个论证。于是对角颜色给出置换 $d$，逐项施加 $d^{-1}$ 得到幂等拉丁方 $A$。`Grid.gridEquiv` 同时证明逆构造，故不会漏项或重复计数。

## 整数系数

令 $V=(i^k)_{0\le i,k<p}$，$D=\det V$，$w_i=\operatorname{adj}(V)_{p-1,i}$。删去最后一列及第 $i$ 行后仍为不同节点的 Vandermonde 矩阵，所以 $D$ 及全部 $w_i$ 非零。`Moment.moment` 将伴随矩阵恒等式写成
$$
\sum_i w_i i^k = D [k=p-1]\qquad (0\le k\le p-1).
$$
`Polynomial.extract` 调用 `BKWTensorDifference.coefficient`。对每个变量使用上述权重，在次数上界内，任何非目标单项式都至少有一项指数低于 $p-1$，故加权求和为零。

记 $C=[\prod_v v^{p-1}]P$，$W=\prod_i w_i$，$T=\prod_{i\ne j}(j-i)$，$S$ 为全部幂等拉丁方的行列置换符号积之和。每个合法格点的权重乘积为 $W^{p+1}$。颜色置换 $d$ 的符号出现 $2p$ 次，故乘积为一。`Weights.paint_score` 逐项核实格点贡献，再由 `Coefficient.weighted_identity` 得到
$$
C D^{p^2+p} = p! \, S \, W^{p+1}D^{2p}T .
$$
等式在整数环中成立。`Coefficient.coefficient_iff` 由此得到 $C\ne0\iff S\ne0$。奇素数阶时 `BKWCrownTransport.signed_count` 给出 $S\ne0$。这里在整数中使用 $p!$，没有在模 $p$ 下消去它。

## 选色、下界与边界

`Selection.select` 将每个列表独立嵌入整数环，使用 mathlib 的组合零点定理，再将取到的颜色读回自然数。Alon 在域上陈述定理，mathlib 的 `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero` 允许整环，所以这里能直接使用整数。`Endpoints.realize` 用单射将顶点和边列表写入矩阵槽位，调用 `BKWCubicPullback.extend_lists` 与 `total_of_items` 还原合法全着色。这两个辅助结果只负责搬运列表和检查冲突。

`Lists.lists_of_excess` 对任意正阶给出符号和非零时的充分条件。`Lists.lists` 和 `Lists.list_number` 对奇素数阶给出存在性和最优性。下界来自同一个顶点及其 $p-1$ 条关联边必须互异，统一列表只有 $p-1$ 色时无法满足。`Lists.conjecture_C` 保留猜想中的两种不同列表条件。`Lists.six_cycle` 和 `Lists.order_seven` 分别给出 $p=3,7$。当 $p=2$ 时图是两条独立边，每条边和它的两端已经需要三种颜色，因此不能删去奇性条件。
