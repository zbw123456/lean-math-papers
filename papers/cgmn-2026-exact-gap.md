# 从四个分支块的坏列表到定理 2

Cames van Batenburg、Goedgebeur、Mazzuoccolo 和 Negrini 在 2026 年 11 月 27 日的 v1 预印本中，从任意非空有限简单 $t$ 正则图（$t\ge3$）构造 $R_t(G)$。定理 2 断言其普通全色数恰为 $t+1$，列表全色数恰为 $t+2$。这里的列表参数要求**顶点和边各自都有相同的最低可选颜色数**。BKW 猜想 C 允许二部图每个顶点选自至少 $\Delta+2$ 色、每条边选自至少 $\Delta+1$ 色的列表。下述反例在顶点上只给 $\Delta+1$ 色，BKW 猜想 C 的一般陈述仍单独登记。[预印本定理 2 及构造](https://arxiv.org/pdf/2611.37707v1#page=2) · [BKW 条目](borodin-kostochka-woodall-1997.md)

## 引用的细分引理

命题 6 的证明在第 4 页引用 Dirac [4] 取得一个 $K_4$ 细分。Lean 的证书给出四个两两不同的分支顶点和六条逐边相邻的简单路径。每条路径的内部避开全部分支顶点，各条路径的内部彼此不交。相应的无向边集也两两不交，因此沿六条路径指定列表时，同一连接边的列表始终唯一。[细分证书与边不交性](../MathPapers/Combinatorics/CGMNSubdivision.lean)

形式化采用如下加强命题归纳。若有限简单图至少有两个顶点，且至多一个点度数低于三，则存在这样的细分。遇到度为二的顶点可以在适当条件下把两条边暂时换成一条，归纳后再展开；用于代替两条边的无向边至多属于一条证书路径。其余情形处理低度顶点落在三角形内、三度顶点的三个邻点两两相邻，以及所有点度都至少为四。对非空图取全体顶点即可得到所需的最小度三版本。三点图没有四个分支，完全四点图本身给出证书。Dirac 1952 年论文作书目核对，归纳细节参考了公开的讲义证明。[Dirac 出版记录](https://doi.org/10.1112/jlms/s1-27.1.85) · [Kostochka 讲义定理 3.23](https://kostochk.web.illinois.edu/math581/581Lec20-F23.pdf#page=4) · [恢复细分路径](../MathPapers/Combinatorics/CGMNSubdivisionLift.lean) · [Lean 归纳与边界](../MathPapers/Combinatorics/CGMNSubdivisionDirac.lean)

## 命题 6 的列表

记 $a=\lfloor(t+1)/2\rfloor$，$e=(t+1)\bmod 2$。取互不相交的三个 $a$ 色集合 $A_1,A_2,A_3$ 和一个 $e$ 色集合 $E$。第 $i$ 个外围块的列表由另外两组及 $E$ 组成，中心块取三组并集中的 $t+1$ 色。Lean 以连续的自然数区间实现色组，证明四张列表的实际基数均等于 $t+1$。把中心列表分配给中心到三个外围块的路径，把第 $i$ 份外围列表分配给连接另外两个外围块的路径。路径内部的块与路径上的连接边共用该路径列表，细分之外的对象补上足额列表。[原文第 4–5 页与图 2](https://arxiv.org/pdf/2611.37707v1#page=4) · [四张列表的构造](../MathPapers/Combinatorics/CGMNFourLists.lean)

由共同列表的推论 5，经过一个内部块的相邻两条连接边都取该块私有色。沿路径归纳，首尾连接边同色；没有内部块时，路径只含一条连接边。中心块使三条向外的路径传送同一颜色 $c$。设 $c\in A_i$，则另外两个外围块也被迫使用私有色 $c$。连接它们的路径须取第 $i$ 张列表里的颜色 $d$，故 $d\ne c$；而 $d$ 属于这两个外围块中至少一个的列表，在该端又必须等于 $c$。这给出了实际端点表上没有合法全着色的顶点列表和边列表。[路径归纳](../MathPapers/Combinatorics/CGMNChainPropagation.lean) · [全图赋值与矛盾](../MathPapers/Combinatorics/CGMNBadAssignment.lean)

## 二部实例与边界

基图二部时，把每个块的端点放在原顶点所在的一侧，私有点放在另一侧。反之，当 $t\ge2$，同一块内任意两个端点有共同的私有邻点，必在同侧；再沿连接边得到基图的二部划分。Lean 还分别处理 $t=0,1$，这个等价允许基图有平行边。[二部性等价](../MathPapers/Combinatorics/CGMNBipartiteReplacement.lean)

对任意 $t\ge3$，取基图 $K_{t,t}$。在一个 $K_{3,3}$ 子图里，两侧各选两个分支点；四对异侧分支各用一条直边，两对同侧分支各经过对侧剩下的第三个点。这直接给出六条所需路径。得到的二部替换图有普通全色数 $t+1$、列表全色数 $t+2$。当 $t=3$ 时它有 30 个顶点、45 条边。原文第 2 页提到的 Noel 三正则图则以 $K_4$ 为基图，有 20 个顶点和 30 条边。[定理 2 后的二部性说明](https://arxiv.org/pdf/2611.37707v1#page=2) · [显式二部族](../MathPapers/Combinatorics/CGMNCompleteBase.lean) · [此前验证的上下界](cgmn-2026-replacement.md)

## 图级结论和多重图边界

简单基图中每个邻点对应一条关联边，因而正则度 $t$ 给出底层简单图的最小度至少三。依次应用细分引理和坏列表构造，Lean 得出每一个可行的统一列表门槛 $k$ 都满足 $k\ge t+2$。与命题 7 的上界以及命题 3 的普通全色数合并，得到定理 2 的两个精确最小值。[图级主定理](../MathPapers/Combinatorics/CGMNTheoremTwo.lean)

若基图有平行边，关联边数可以大于不同邻点数。依照第 10 页的推广，只要底层简单图中有一个 $K_4$ 细分，便仍可验证两项最小值。替换图本身总是简单图。每条块内边由一对私有点与端点唯一确定；每个端点只关联一条连接边，可沿任一端口找回基图的边标识。[原文第 10 页](https://arxiv.org/pdf/2611.37707v1#page=10) · [替换图简单性](../MathPapers/Combinatorics/CGMNReplacementSimple.lean)

## 定理 2 后的点连通性

原文第 3 页还指出，当 $k\le t$，若基图是 $k$ 点连通的，替换图也如此。Lean 采用图阶大于 $k$ 且删去任意少于 $k$ 个顶点仍连通的定义。若替换图删点集合为 $D$，受损的原块至多有 $|D|$ 个，完好块由基图的连通性连在一起。若一块还有私有点，块内幸存顶点相互可达，且至少一个端口连到完好块。否则每个被封死的端口都要耗用一个不同的删点，这用到基图简单。若某块的 $t-1$ 个私有点全删了，所有其余块都完好，剩余端点可各沿自己的连接边离开。证明覆盖 $t\ge2$；$k=0$ 和 $k=1$ 的接口分别明确了非空和图阶条件。[预印本第 3 页](https://arxiv.org/pdf/2611.37707v1#page=3) · [幸存端口](../MathPapers/Combinatorics/CGMNConnectivityPorts.lean) · [图级表述](../MathPapers/Combinatorics/CGMNConnectivityRemark.lean)

运行 `python3 scripts/verify.py` 可复核主定理与所用引理。此批新增 23 个正向依赖入口及 25 个拒绝对照，检查六条路径、Dirac 归纳、实际列表的矛盾、两项最小值和二部例。拒绝对照还检查由上界代替坏列表构造，以及在提供显式细分的分支绕用 Dirac 定理。[实图实例](../MathPapers/Examples/CGMNGap.lean) · [机器报告](../reports/verification.json)

第 5 节末段关于普通、列表边色数和全色数的[比较与二部等号族](cgmn-color-gap.md)另有独立验证。

包含指定支撑的非正则子图同样达到这两个精确色数。只替换部分顶点时，列表下界仍然成立，普通着色另有条件。[第 5 节开头两段](cgmn-2026-final-remarks.md)
