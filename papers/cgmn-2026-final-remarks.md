# CGMN 第 5 节的非正则子图与部分替换

Wouter Cames van Batenburg、Jan Goedgebeur、Giuseppe Mazzuoccolo 和 Pietro Negrini 的预印本于 2026 年 11 月发布。本批核对 arXiv v1 正文第 9 页第 5 节开头两段及命题 6 的图 2。文献条目沿用预印本年份。[论文与版本](https://arxiv.org/abs/2611.37707v1) · [第 9 页正文](https://arxiv.org/pdf/2611.37707v1#page=9)

## 包含细分块的子图

给定 $t\ge3$，从一个有限无自环 $t$ 正则底图 $G$ 及其中的一组 $K_4$ 细分路径出发。子图 $F_T$ 保留路径上每个底图顶点对应的完整 $K_{t-1,t}$ 块，并且只保留六条路径使用的连接边。定理允许任意给定的底图关联端口编号。若底图含有平行边，形式化为每条无向路径边选编号最小的一条连接边，并证明选择唯一。简单底图直接恢复原文的构造。[细分支撑](../MathPapers/Combinatorics/CGMNSubdivisionSupport.lean)

对任意 $F_T\subseteq J\subseteq R_t(G)$，Lean 证明 $\Delta(J)=t$、普通全色数恰为 $t+1$、列表全色数恰为 $t+2$。两个色数中的最小值都表为自然数上的 `IsLeast`。顶点和边各由独立的有限子集指定，每条保留边的两个端点均须保留。这个模型包括只删边、删顶点，以及保留额外孤点的情形。私有顶点保留全星，额外加入的孤点度数为零。[精确色数](../MathPapers/Combinatorics/CGMNSubgraphGap.lean) · [度数与边界](../MathPapers/Combinatorics/CGMNSubgraphDegrees.lean)

下界在实际子图端点表上赋恰含 $t+1$ 个不同颜色的列表，再从任意假设的合法着色读取六条路径的局部信息。中间块沿路径强制连接边同色，四个支点由命题 6 的调色板引出矛盾。上界从整个替换图限制，任意指定的子图列表先按嵌入扩充到整个图，解再拉回。由此还得到统一列表上界，给出上述第二个精确最小值。[局部路径证明](../MathPapers/Combinatorics/CGMNPartialTrace.lean) · [实际坏列表](../MathPapers/Combinatorics/CGMNSubgraphObstruction.lean) · [着色限制](../MathPapers/Combinatorics/CGMNSubgraphColoring.lean)

对每个 $t\ge3$，在 $K_{t,t}$ 中使用来自 $K_{3,3}$ 的六点细分。两个内部顶点分别位于不同路径，它们之间的连接边未进入 $F_T$。相应终端度为 $t-1$，私有顶点度为 $t$，每个顶点的度数均为正。这给出每个最大度的非正则、无孤点实例，在 $t=3$ 时两个色数分别为 4 与 5。[非正则例族](../MathPapers/Combinatorics/CGMNNonregularExamples.lean)

## 只替换部分顶点

设 $R\subseteq V(G)$ 包含指定细分的全部顶点。对 $R$ 中的顶点使用完整替换块，其余顶点作为单个顶点保留，原边按其两端是否已替换接到相应终端或原顶点。得到的图仍为 $t$ 正则。局部路径信息再次给出列表全色数至少 $t+2$，并覆盖只替换细分顶点的取法。[图模型](../MathPapers/Combinatorics/CGMNPartialReplacement.lean) · [度数](../MathPapers/Combinatorics/CGMNPartialDegrees.lean) · [列表下界](../MathPapers/Combinatorics/CGMNPartialLower.lean)

若 $G[R]$ 连通且一个未替换顶点有两个不同的邻点在 $R$ 中，所有相连替换块的私有色相同。在统一的 $t+1$ 色调色板里，这两条原边因此被迫同色，却在该未替换顶点相遇。这一普通全着色障碍仅使用连通条件及两个不同邻点。对 $K_{4,4}$ 保留左侧一个顶点、替换另外七个顶点，得到 50 个顶点和 100 条边。Lean 同时证明四正则性、列表下界 6 和普通五色着色不可能；这个实例的两种色数只登记已证明的下界。[普通着色障碍](../MathPapers/Combinatorics/CGMNPartialOrdinary.lean) · [部分替换例](../MathPapers/Combinatorics/CGMNPartialExample.lean)

全量验证命令为 `python3 scripts/verify.py`。依赖审计分别检查端点行的限制、局部四支点阻碍、任意中间子图的两项精确最小值、部分替换的三类顶点度数及未替换顶点上的两条边冲突。[源码哈希和验证报告](../reports/verification.json)
