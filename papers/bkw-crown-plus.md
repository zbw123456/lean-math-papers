# 奇素数加一阶皇冠图与拉丁方升阶

令 $q>2$ 为素数。在每岸各有 $q+1$ 个顶点的完全二部图中删去一组完美匹配，所得皇冠图最大度为 $q$。允许每个顶点、每条边各自有一个列表，去重后各含至少 $q+1$ 种颜色。`BKWCrownPlusLists.lists` 证明可以从所有列表同时选出合法全着色，`list_number` 证明统一界 $q+1$ 最优。六阶和八阶分别取 $q=5,7$。下文源码名称均省略 `MathPapers.Combinatorics.BKWCrownPlus`，源码的 `p` 表示这里的 $q$。

## 与文献的对应

- Ian M. Wanless，[Diagonally cyclic latin squares](https://doi.org/10.1016/j.ejc.2003.09.014)，*European Journal of Combinatorics* 25 (2004), 393–413。[作者网站上的发表本第 401–402 页](https://users.monash.edu.au/~iwanless/papers/DiagCycEuJC.pdf#page=9)给出了边界关系、升阶与降阶。本组只取一个无穷符号、奇素数底阶和主对角幂等的情形。第 401 页定理 7 在总阶 $q+1$ 为偶数时给出 $L_{0,\infty}=L_{\infty,0}+d$。`Fill.bottom` 给出等价的减法形式。`Lift.square`、`Lift.lift` 实现定理 9 中只升一阶的构造。`Bijection.restore` 与 `extract_lift` 对应第 402 页定理 10 奇数底阶可降阶的方向，且把选择的循环对角线记入参数。本文没有处理偶数底阶的逆命题或一般多重升阶。发表本标注 2003 年收稿，未核定独立预印本年份。
- [Borodin、Kostochka 和 Woodall，1997 年发表本，第 7 节第 202 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 的猜想 C 要求顶点 $q+2$ 色、边 $q+1$ 色。这里的统一界还可少用一种顶点候选色。`Lists.conjecture_C` 给出原来两种不同的预算。
- 升阶的带符号计算、整数系数的整除次数和独立列表应用都是本地推导。普通全着色与彩虹匹配的联系、[Alon 定理 1.2](https://web.math.princeton.edu/~nalon/PDFS/null2.pdf#page=2) 及图多项式的定义见[皇冠图笔记](bkw-crown-general.md)。这里不主张数学或形式化首创，也不声称给出多项式时间算法。

## 不动点与缺位填补

令 $K=\mathbb Z/q\mathbb Z$，行、列和符号均取 $K\cup\{\infty\}$。`Action.Point` 用 `Option` 表示，无穷点为 `none`。方阵满足拉丁方条件及 $A(i,i)=i$。对行、列、符号同时平移有限点，固定无穷点。每个行列置换的符号在共轭下不变，故行列符号积不变。`Action.sum_fixed` 使用 `BKWCrownOrbit.fixed_weight` 将全部幂等方的符号和模 $q$ 化为不动点上的符号和。

在任一不动方 $A$ 的第零行中，无穷符号出现在唯一有限列 $a$。幂等条件排除 $a=0$。`Fill.f` 和 `Fill.g` 用 mathlib 的 `Equiv.removeNone` 分别收缩第零行、第零列，得到 $K$ 上的两个置换 $f,g$。在第零行中，这一步把 $A(0,\infty)$ 填回第 $a$ 列。特别地 $f(0)=0$。

对 $x\ne a$，平移 $-x$ 给出 $g(-x)=f(x)-x$。由于 $q$ 为奇数，有限域元素总和为零，故 $\sum_x g(-x)=0=\sum_x(f(x)-x)$。两侧去掉 $x=a$ 后逐项相等，缺位处也必须相等。这就是 `Fill.complement`。因此 $x\mapsto x-f(x)$ 也为置换，且
$$
A(0,\infty)=f(a),\qquad A(\infty,0)=f(a)-a.
$$
`Fill.extract` 将 $f$ 交给已有的[归一化完全映射](bkw-prime-crown-excess.md)接口。

## 升阶的逆构造

任选归一化完全映射 $f$ 和 $a\ne0$。对有限 $i,j$ 放置
$$
A(i,j)=\begin{cases}
\infty & j-i=a,\\
i+f(j-i)&j-i\ne a.
\end{cases}
$$
额外一列为 $A(i,\infty)=i+f(a)$，额外一行为 $A(\infty,j)=j+f(a)-a$，右下角为 $\infty$。每个有限行由旧行置换延拓固定无穷点，再交换输入位置 $\infty$ 与 $i+a$ 得到。列的对应交换位置为 $\infty$ 与 $j-a$。`Lift.row_eq` 和 `Lift.col_eq` 分别验证这两条公式，`last_row` 和 `last_col` 验证边界是平移，保证所有行列均为双射。非零偏移保证没有改动主对角线。

`Bijection.fixed_ext` 说明完整第零行和 $A(\infty,0)$ 决定整个不动方。`Bijection.correspondence` 的两个复合等式证明上述还原精确无重，无需对同构类取代表。

## 为什么符号不会抵消

有限行、有限列各新增一个对换，两组共 $2q$ 个对换。额外行和列都是奇素域上的平移，符号均为正一。`Lift.parity_lift` 因而把新方阵的行列符号积还原成旧方阵的权重 $w(f)=\operatorname{sgn}(f)\operatorname{sgn}(x\mapsto x-f(x))$。有 $q-1$ 种非零偏移，故 `Bijection.weighted` 与 `Lists.residue` 在 $K$ 中给出
$$
S_{q+1}=(q-1)\sum_f w(f)=-\sum_f w(f).
$$
`BKWCrownFixed.complete_nonzero` 已证最后的求和非零。这里按 $q$ 取模，随后将整数符号和非零送入 `BKWCrownGeneralLists.lists_of_excess`，无需把 $q+1$ 当作素数。

[精确系数公式](bkw-crown-exact.md)还给出 $C=\pm(q+1)!\,S_{q+1}$。将 $(q+1)!$ 写成 $q(q+1)(q-1)!$，后两因子均不被 $q$ 整除。`Power.exact_power` 因而证明 $q\mid C$ 且 $q^2\nmid C$。`Small.small` 和 `Small.small_conjecture_C` 结合[一至五阶结果](bkw-crown-boundary.md)及七阶素数情形，汇总每岸一至八点的精确统一界与猜想 C 特例。唯一例外是每岸两点时统一界为三。
