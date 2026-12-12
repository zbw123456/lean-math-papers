# 局部团的 Hall 补色与重数限制

沿用[差距问题笔记](cgmn-color-gap.md)、[极小性约定](bkw-crown-edge.md)和[平行边计数](bkw-crown-multi.md)。[CGMN，2026 年预印本 v1，第 5 节第 10 页](https://arxiv.org/pdf/2611.37707v1#page=10) 讨论简单图，[Noel，2026 年预印本 v2，第 5 页](https://arxiv.org/pdf/2609.38417v2#page=5) 讨论无自环多重图。两篇预印本期刊发表情况本批未另行核实。以下为项目内推导，不主张文献首创。

## 逐边上界

假设所选图类中存在列表全色数比普通全色数 $T$ 至少大二的图。先取顶点数最少者，再取其中边行数最少者。记度数为 $d$，边重数为 $\mu$。`BKWCrownBundle.pair_bound` 对每一对相邻顶点 $x,y$ 证明
$$\mu(x,y)+2\le\max\{d(x),d(y)\}.$$
因此不可能有 $\Delta-1$ 条或更多平行边连在同一对端点上。这个推论并未声称每个顶点至少有三个不同邻点。

## 局部构形

反设 $x,y$ 的度数均至多为 $\mu+1$。两端各有至少两个不同邻点，所以各有恰好一条边行不属于该边束。令 $B$ 为两个端点和全部 $\mu$ 条边行组成的冲突团，$b=|B|=\mu+2$。另取 $x$ 端那条外部边 $t$。它与 $B$ 中除 $y$ 以外的每一项冲突。

对每项给出至少 $k=T+1\ge\Delta+2\ge b+1$ 种不同颜色。先删去边束及 $t$，由边数极小性得到剩余图的一次列表全着色。暂时去掉 $x,y$ 的颜色，转回原图的部分着色。`row_subset`、`holds` 和 `BKWCrownEdgeRows.back` 保证顶点编号不变，保留的顶点之间没有漏检的冲突。

令 $P_i$ 为删去外部已着色冲突项所用颜色后的剩余色集。

- 对 $i\in B$，原冲突度至多为 $\mu+3=b+1$。团内已有 $b-1$ 项与之冲突。当 $i\ne y$ 时，$t$ 也与之冲突，因此 $|P_i|\ge b$。对 $y$ 有 $|P_y|\ge b-1$。
- 边 $t$ 的冲突度至多为 $d(x)+\Delta$，其中 $b-1$ 个冲突项在团内，所以 $|P_t|\ge2$。

`BKWCrownBundleCounts` 和 `BKWCrownBundleRoom.count_free` 通过集合不交和冲突计数核对这些预算，即使两条外部边在团外共享一个端点也成立。

## 选择额外颜色并使用 Hall 定理

从 $P_t$ 选颜色 $c$，使 $|(P_x\setminus\{c\})\cup P_y|\ge b$。若 $|P_y|\ge b$，任选即可。否则取 $a\in P_x\setminus P_y$，让 $c$ 避开 $a$。给 $t$ 用色 $c$，再从团内除 $y$ 以外的列表删去 $c$。每个列表仍至少有 $b-1$ 色，足以覆盖每个真子集的 Hall 条件。全团的并集大小由上式保证。

`BKWCrownBundleHall.near_full` 使用固定版本 mathlib 中的 [有限 Hall 定理](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Combinatorics/Hall/Finite.lean) 选出互异代表。`reserve`、`BKWCrownBundlePaste.block` 和 `BKWCrownBundleRoom.finish` 将这些颜色和已着色部分拼合，得到原图的 $T+1$ 列表全着色，与差距假设矛盾。此次只验证存在性及逐项补色正确性，没有单独建立执行时间界。

## 最大度至多三

在**同一个极小性假设**下，若 $\Delta\le3$，则逐边上界排除平行边。由[逐点度下界](bkw-crown-brooks.md)，图必为简单三正则图。结合 $T\ge\Delta+1$、$T+2\le L$ 和正差距时的 $L\le2\Delta$，`cubic_case` 得出 $T=4,L=6$。这是必要条件，未声称构造出这样的图或判定两项原始问题。
