# 素数阶完全二部图的列表全着色

设 $p$ 为素数。对完全二部图 $K_{p,p}$，每个顶点的列表有至少 $p+2$ 个不同颜色、每条边的列表有至少 $p+1$ 个不同颜色，就存在一个列表全着色。更细地，两岸列表大小可分别为 $p+1$ 与 $p+2$，并可将每条对角匹配边的预算减到 $p$。函数 `matching_lists` 接收任意有限自然数颜色列表，`conjecture_C_prime_square` 给出端点表上的全称结论。`sharp_budgets` 在 $p\ge3$ 给出两个统一预算的下端反例，将顶点或边的统一预算单独减一均可失效。

## 文献范围

Borodin、Kostochka 和 Woodall 的论文于 1996 年收稿，1997 年刊于 *Journal of Combinatorial Theory, Series B* 71，184–204。第 7 节第 202 页提出对任意二部多重图的猜想 C。这里研究的素数阶平衡完全二部图是该猜想的一个无限子族。[BKW，1997，第 202 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19)

Cames van Batenburg、Goedgebeur、Mazzuoccolo 和 Negrini 的 2026 年预印本 v1，第 6 页引理 8 处理 $K_{t-1,t}$，$t\ge3$。第 6–9 页用总图的团分解与定向证明不同岸大小时的列表预算。本文对 $K_{p,p}$ 给出本地推导。下文的循环范数、素数阶系数与加强后的匹配预算均按该本地证明登记，数学优先权未调查。[CGMN，预印本 v1，引理 8 及证明](https://arxiv.org/pdf/2611.37707v1#page=6)

## 从原图到折叠系数

用 $(i,j-i)$ 记录一条边。两岸同时平移 $k$ 时，左端点与右端点同步移动，边的相对偏移保持。令 $B$ 为第零个左星团的 Vandermonde 乘积、第零个右星团的 Vandermonde 乘积，以及第零个左顶点与每个右顶点之间的差的乘积。将 $B$ 的 $p$ 个平移相乘得到整系数多项式 $F$。`all_conflicts` 为每个异岸点对、每个关联点边对和每对有公共端点的边提供实际差因子。

给左右顶点分别指定指数 $p,p+1$，给对角边与其他边分别指定指数 $p-1,p$。每个平移块有两个 $(p+1)$ 元星团和 $p$ 个跨岸差，`pair_count`、`degree_bound`、`target_degree` 核对乘积总次数与目标指数和 $p^2(p+2)$。

在 $\mathbf F_p$ 中记 $N(P)=\prod_k kP$，任一在平移轨道上恒定的目标指数记为 $\widetilde d$。展开 $N(P+Q)$ 得到按二元词 $b:\mathbf Z/p\mathbf Z\to\{0,1\}$ 索引的项。提取 $\widetilde d$ 的系数后，每个取值的纤维都受循环移位作用。$p$ 群作用的计数同余把其大小模 $p$ 化为纤维内的不动点数；固定词恰为常值词，因而系数提取对 $P$ 可加。对单项式，所有平移相乘使同一轨道中的指数相加，系数满足 $c^p=c$。由加法及单项式归纳，`coeff_fold` 将原图系数化为识别每种平移坐标之后的块的系数。[固定 mathlib 版本的 $p$ 群计数定理](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/GroupTheory/PGroup.lean)

`folded_nodes` 证明列星团观察到的偏移顺序为行星团偏移的取负序。`reduce_mod_prime` 将整系数映到 $\mathbf F_p$ 后应用 `coeff_fold`。折叠侧的两组排列与 Wilson 定理给出系数 $-1$，因此原图的整系数非零。[折叠多项式的系数证明及符号约定](bkw-prime-folded-coefficient.md)

## 从整数网格到全着色

`local_lists` 将各个有限列表取单射像到整数，应用 Alon 组合零点定理。由 `separate`，任一非零求值的每个异色约束都成立；再逐坐标将颜色取回原列表。这个步骤允许颜色标签任大，顶点和边各有独立列表。[Alon，1999，定理 1.2](https://doi.org/10.1017/S0963548398003411)

边界含 $p=2$，其模 $2$ 的 $-1$ 等于 $1$；另有 $p=7$ 的图级测试。两项锐性同时使用时假设 $p\ge3$。素数假设用于纤维固定点同余、有限域 Frobenius 和 Wilson 同余。合数阶的同样列表命题需要另行证明，当前证明也不给出整数系数的精确值或多项式时间着色算法。
