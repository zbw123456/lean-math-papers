# 素数阶完全二部图的折叠多项式系数

设 $p$ 为任意素数。用 $p+2$ 个变量分别记录左顶点 $L$、右顶点 $R$、对角边 $D$ 及 $p-1$ 个非零边偏移。取行星团和列星团各自的 Vandermonde 乘积（后项减前项），再乘 $(R-L)^p$。列在相反方向观察偏移，故它将偏移 $a$ 换成 $-a$。本批验证该折叠多项式的系数

$$
[L^p R^{p+1}D^{p-1}\prod_{a\ne0} E_a^p]\, P_{\rm fold}=-1\quad\text{于 }\mathbb F_p .
$$

Borodin、Kostochka 和 Woodall 在 1997 年论文第 7 节、第 202 页提出猜想 C。该猜想给二部多重图每顶点 $\Delta+2$、每边 $\Delta+1$ 个列表颜色。本项给出的系数引理是本仓为研究这一问题所作的局部推导，数学优先权未调查。由折叠系数推出原图着色还需要原多项式与折叠多项式的系数归约以及组合零点定理。本文的 `prime_coefficient` 只登记在折叠多项式一侧。[1997 年期刊原文，第 202 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19)

## 排列与符号

设 $n=p-1$，每个星团有 $n+2=p+1$ 个标签。两个行列式展开为行排列 $q$ 和列排列 $r$。

1. 弗罗贝尼乌斯公式将岸间因子化为 $R^p-L^p$。取第二项会要求列排列有秩 $p+1$，超出排列的取值范围。
2. 取 $R^p$ 后，左岸点与右岸点的秩为 $p$ 与 1。列排列里的 0 只能落在对角位置，否则普通边的左秩必须为 $p$，与左岸点重复。因此对角位置的左秩固定为 $p-1$。其余 $p-1$ 个左秩可任意排列。
3. 给定可用的 $q$ 与列的偏移重排 $f$，`partner` 先按 $f$ 重排普通偏移，再施加 $q$，最后将秩 $p,p-1$ 分别送到 1、0，将每个 $x<p-1$ 送到 $p-x$。`column_unique` 证明这就是唯一相容列。连续两次按首像分解置换群，得到恰好 $(p-1)!$ 个可用行。
4. 将非零余数写成 $i+1$，其中 $0\le i<p-1$。取负对应反序 $i\mapsto p-2-i$。`twice_value` 将值的置换分解为加两次 1 后对最后 $p-1$ 个坐标作反序。循环移位的平方为偶置换，于是标准偏移顺序下每项的符号积为 1。`prime_coefficient` 再用 Wilson 定理将阶乘化为 $-1$。[mathlib 固定版本的 Wilson 定理](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/Wilson.lean)

## Lean 对应与边界

| 声明 | 验证内容 |
| --- | --- |
| `BKWPrimeFoldedTerms.clique_terms`、`coefficient_sum` | 真实 `MvPolynomial` 的双行列式展开、特征 $p$ 的二项式化简和两个分支。 |
| `BKWPrimeFoldedRanks.good_of_compatible`、`partner_compatible`、`column_unique` | 两个强制秩、其余秩的相容列及唯一性。 |
| `BKWPrimeFoldedCount.count_rows` | 两个指定像的排列数为 $(p-1)!$。 |
| `BKWPrimeFoldedOffsets.offsets_once`、`negate_offset`、`canonical_sign` | 非零偏移的无重复覆盖、模 $p$ 取负与符号。 |
| `BKWPrimeFoldedValue.coefficient_factorial`、`coefficient_nonzero` | 在普通偏移任意重排下，系数为阶乘乘一个显式符号，始终非零。 |
| `BKWPrimeFoldedValue.prime_coefficient` | 标准逆偏移顺序下，各素数阶的折叠系数均为 $-1$。 |
| `BKWPrimeFoldedExamples` | $p=2$ 的系数为 1，$p=5$ 为 4。$p=3$ 时将列偏移改为与行同序，系数变为 1。模 4 时弗罗贝尼乌斯公式在 $1+1$ 处失败。 |

`Slot n` 有两个岸点标签、一个对角标签和 $n$ 个普通偏移标签。代码中的 `ZMod (n+1)` 在素数参数下是 $\mathbb F_p$。对排列的组合引理允许 $n=0$；提取多项式系数的主定理显式要求 $n+1$ 为素数。
