# 皇冠图多项式的精确系数与奇素数整除次数

这一批继续[皇冠图的列表全着色](bkw-crown-general.md)，沿用其中的变量次序和符号约定。令 $p=n+1$，$S$ 为全部幂等拉丁方的行列符号积之和，$C$ 为每个变量指数均为 $n$ 的系数。对每个正阶都有

$$
C = (-1)^{p\binom p2}p!\,S.
$$

当 $p>2$ 为素数时，$p\mid C$ 且 $p^2\nmid C$。因此用特征 $p$ 的域直接检测这个系数会得到零。整数系数与幂等方符号和在模 $p$ 下扮演不同的角色。

## 证明与 Lean 入口

记 $D$ 为节点 $0,\ldots,p-1$ 的 Vandermonde 行列式，$w_i$ 为伴随矩阵末行第 $i$ 项，$W=\prod_i w_i$，$T=\prod_{i\ne j}(j-i)$。

1. `BKWCrownExact.moment_prod` 对节点子集 $J$ 归纳，把先前的矩恒等式推广到 $x^k\prod_{j\in J}(x-j)$，其中 $k+|J|\le n$。取 $k=0$ 且只漏掉节点 $i$，加权和中只剩 $w_i\prod_{j\ne i}(i-j)=D$。`weight_row` 和 `mass_links` 由此得到 $WT=D^p$。
2. `links_sign` 按 $i<j$ 和 $j<i$ 拆开乘积。每一对贡献一个负号，故 $T=(-1)^{\binom p2}D^2$。这里 `pairs n` 枚举 $i<j$ 的对数，`BKWCrownGeneralPolynomial.double_pairs` 已证它的两倍等于 $p(p-1)$。
3. `scale_value` 将系数恒等式右侧的公共因子 $W^{p+1}D^{2p}T$ 整理为 $(WT)(WD^2)^p$，等于 $(-1)^{p\binom p2}D^{p+p^2}$。`exact_coefficient` 在整数中消去非零的 $D^{p+p^2}$，得到精确公式。
4. `BKWCrownExactPrime.signed_sum` 用 `BKWCrownTransport.transport_sign` 将[奇素数阶符号和](bkw-prime-crown-excess.md)的模素数结论直接转移到有限索引。`factor` 证明 $C=pQ$，其中 $Q=(-1)^{p\binom p2}(p-1)!\,S$。mathlib 的 `Nat.Prime.dvd_factorial` 保证 $(p-1)!$ 模 $p$ 非零，因而 `quotient_nonzero` 和 `exact_power` 给出整除次数恰为一。

## 文献范围与边界

这是为 [BKW，1997 年发表本，第 7 节第 202 页猜想 C](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 特例所作的本地系数计算。MacKeigan 和 Janssen [2020 年发表本第 69–70 页定理 2.3 的证明](https://cdm.ucalgary.ca/article/download/62679/54021/204863#page=3)提供普通全着色背景，[预印本元数据](https://arxiv.org/abs/1807.05842v2)记载 2018 年首发、2019 年修订。精确系数与整除次数均为这里的推导，不主张首创。

三阶时 $p\binom p2=9$，四阶时该指数为 $24$，故删去符号会在三阶给出错误方向。二阶不存在幂等拉丁方，精确公式仍给出零，而奇素数整除结论不适用。
