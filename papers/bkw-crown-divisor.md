# 皇冠图系数与幂等方符号和的素数整除分类

设 $m\ge1$，$q\le m$ 为素数。用 $S_m$ 表示全部有标号的 $m$ 阶幂等拉丁方的行列符号积之和，$C_m$ 表示[皇冠图行列星多项式](bkw-crown-general.md)中每个变量指数均为 $m-1$ 的单项式系数。

`BKWCrownDivisor.signed_iff`、`square_iff` 和 `square_iff_signed` 给出
$$
q\mid S_m \quad\Longleftrightarrow\quad q^2\mid C_m
\quad\Longleftrightarrow\quad
(m\ge q+2)\ \lor\ (m=q=2).
$$
`residue` 进一步给出完整的模 $q^2$ 同余。下表给出有符号代表元。代码用 `p` 表示 $q$，`n+1` 表示 $m$。

| 条件 | $C_m\bmod q^2$ 的代表元 |
| --- | ---: |
| $m\ge q+2$ | $0$ |
| $q>2,\ m=q$ | $q$ |
| $q>2,\ m=q+1$ | $q(-1)^{(q+1)/2}$ |
| $q=2,\ m=2$ | $0$ |
| $q=2,\ m=3$ | $2$ |

## 两个以上固定点时的配对

以下名称省略 `MathPapers.Combinatorics.BKWCrownDivisor`。令 $r=m-q\ge2$，将行、列、符号各分为 $K=\mathbb Z/q\mathbb Z$ 及 $r$ 个固定点。`Action.sum_fixed` 使用 `BKWCrownOrbit.fixed_weight` 将全部幂等方的符号和模 $q$ 化为同时平移三个坐标后保持不变的方阵上的符号和。

1. 设 $A$ 是这样的不动方。对固定列 $j$，零行的值必为有限符号。若它是固定符号，同时平移会在该列不同的行得到相同值，违反单射性。因而存在 $b_j\in K$，使每个有限行 $i$ 中的值为 $i+b_j$。`Twist.boundary` 验证了这一点。
2. 选定固定列上的置换 $\sigma$，只在有限行中用第 $\sigma(j)$ 列的值替换第 $j$ 列。没有碰到任何主对角元。每一有限行只做了一次列置换，每一固定列则等价于把有限行号平移 $b_{\sigma(j)}-b_j$，其他位置不变。`Twist.col_shift` 和 `twist` 证明所得方阵仍是幂等拉丁方且仍为不动点。
3. 对奇素数，平移为偶置换。`Twist.sign_twist` 证明列的符号积保持不变，行的符号积乘以 $\operatorname{sgn}(\sigma)^q=\operatorname{sgn}(\sigma)$。选取两个不同固定列交换。`Cancel.moved` 由行单射性证明变换无不动点，`Twist.untwist` 给出逆变换。这一对的权重相反。若 $q=2$，正负一在域中相等，此时同样两项之和为零，不能通过除以二得到这个结论。
4. `Cancel.cancel` 用 mathlib 的 `Finset.sum_involution` 逐对消去，`excess_zero` 再用等价同时搬运行、列、符号，得到 $q\mid S_m$。由[精确公式](bkw-crown-exact.md) $C_m=(-1)^{m\binom m2}m!S_m$ 及 $q\mid m!$，得到 $q^2\mid C_m$。

## 必要性与边界

当 $q>2$ 且 $m=q$ 或 $m=q+1$ 时，[已核对的同余](bkw-crown-residue.md)表明系数只含一个因子 $q$。在二阶，[幂等方集合为空](bkw-crown-boundary.md)，故系数为零。三阶由 `Three.unique` 逐点证明每个非对角位置只能取不同于行号、列号的第三个符号。方阵是对称的，故行、列符号积相同，`Three.signed_sum` 得到 $S_3=1$，`Three.coefficient` 得到 $C_3=-6$。这处理了所有 $q\le m$ 的情况。

## 与文献的对应

Ian M. Wanless，[Diagonally cyclic latin squares，2004 年发表本，第 398 页第 3 节定理 1 的证明](https://users.monash.edu.au/~iwanless/papers/DiagCycEuJC.pdf#page=6)讨论固定列在移动行中不能出现固定符号的原因。这里取移动部分为素数阶，并要求主对角逐点固定。`Twist.boundary` 采用该论证，再用平移协变性写出固定列的显式公式。没有核定独立预印本年份。固定列局部置换、符号配对及素数整除分类为本地推导，不主张首创。

这批结果补充 [BKW，1997 年发表本，第 7 节第 202 页猜想 C](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 特例所用的整数系数分析。模素数消失无法单独判定整数系数是否为零，也不能据此判定某阶皇冠图不存在列表全着色。
