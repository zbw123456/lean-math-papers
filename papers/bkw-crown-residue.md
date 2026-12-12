# 素数阶及升一阶皇冠图的系数模素数平方

记 $C_m$ 为每岸有 $m$ 个顶点的皇冠图按[行星、列星与右减左因子方向](bkw-crown-general.md)构造的整数多项式中，每个变量指数均为 $m-1$ 的单项式系数。对每个奇素数 $q$，有
$$
C_q\equiv q\pmod{q^2},\qquad C_{q+1}\equiv q(-1)^{(q+1)/2}\pmod{q^2}.
$$
这两条同余给出除以 $q$ 后的剩余类，因而也解释此前的[素数阶](bkw-crown-exact.md)和[升一阶](bkw-crown-plus.md)整除次数。证明从精确乘积公式重新推导，不调用旧的整除次数结论。

## 乘法置换的符号

记 $K=\mathbb Z/q\mathbb Z$，$\chi(x)$ 为乘以 $x$ 在 $K$ 上的置换符号，约定 $\chi(0)=0$。以下名称省略 `MathPapers.Combinatorics.BKWCrown`。

- `Multiplier.scaled` 把 Vandermonde 行列式的全部节点同时乘以 $x$，行列式因而乘上 $x^{\binom q2}$。当 $x\ne0$ 时，这又恰好对应一次行置换。`multiplier_power` 以 $K$ 中全部元素为互异节点，约去非零行列式，得到 $\chi(x)=x^{\binom q2}$ 在 $K$ 中的等式。
- `pair_count` 用 $\binom q2=q(q-1)/2$，`value` 用 $x^q=x$ 得到 $\chi(x)=x^{(q-1)/2}$。零元单独处理，所用指数为正。`character_sum` 由 mathlib 的 `FiniteField.sum_pow_lt_card_sub_one` 得到 $\sum_x\chi(x)=0$，因为指数小于 $q-1$。
- `weight_sum` 结合 `BKWCrownFixed.complete_sum` 与 `BKWCrownCharacter.sign_sum_eq`，求得归一化完全映射的签名和为 $-(-1)^{(q-1)/2}$。

## 两种阶数

令 $S_m$ 为 $m$ 阶幂等拉丁方行列符号积的整数和。`Residue.prime_excess` 与 `plus_excess` 分别用平移不动点和升阶双射，得到
$$
S_q\equiv-(-1)^{(q-1)/2},\qquad S_{q+1}\equiv(-1)^{(q-1)/2}\pmod q.
$$

由 $C_m=(-1)^{m\binom m2}m!S_m$，素数阶的方向符号为 $(-1)^{(q-1)/2}$，升一阶后为正一。`prime_quotient` 和 `plus_quotient` 在整数中先提出因子 $q$，再用 mathlib 的 `ZMod.wilsons_lemma` 得到 $(q-1)!\equiv-1\pmod q$。`lift_congruence` 将两边乘回 $q$，`prime_coefficient` 及 `plus_coefficient` 给出开头的同余。源码前者参数为 $n=q-1$，后者参数为 $p=q$。

例如四阶的 $+48$ 模 $9$ 等于 $3$，五阶的 $+2880$ 模 $25$ 等于 $5$。四阶若改用八点立方体宿主的旧方向，需按照[已核对的 21 对反转](bkw-crown-four.md)改变符号。

## 文献范围

这是对 [BKW，1997 年发表本，第 7 节第 202 页猜想 C](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 中两族图的本地系数计算。升阶构造的文献依据为 Ian M. Wanless，[2004 年发表本第 401–402 页定理 7、9、10](https://users.monash.edu.au/~iwanless/papers/DiagCycEuJC.pdf#page=9) 关于循环拉丁方的结果，未核定独立预印本年份。这里给出精确同余，不声称上述论文陈述了这两条公式或本地推导为首创。所用 mathlib 结果见固定版本的[有限域幂和](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/FieldTheory/Finite/Basic.lean)与[Wilson 定理](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/Wilson.lean)。
