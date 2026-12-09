# Borodin–Kostochka–Woodall 的列表边着色与列表全着色

对于有限二部多重图，令 $D(e)=\max(d(u),d(v))$，其中 $e=uv$。给定 $t\geq 0$，只要每条边的列表含至少 $tD(e)$ 个不同颜色，`BKWMultiple.solve G L t` 就为每条边返回恰好 $t$ 个互异的表内颜色。共享端点的不同边所得颜色集不交。端点由左右两张向量表给出，平行边分别计入度数，孤立顶点可以省略。[多重着色源码](../MathPapers/Combinatorics/BKWMultiple.lean) · [单色需求接口](../MathPapers/Combinatorics/BKWTheoremThree.lean)

一般无自环多重图可用定理 4 的逐边界。对于边 $uv$，只要提供至少 $\max(d(u),d(v))+\lfloor\min(d(u),d(v))/2\rfloor$ 个不同颜色，程序便能给整张图作列表边着色。[定理 4 及 Shannon 界](../MathPapers/Combinatorics/BKWShannon.lean)

## 原文与 Lean 的对应

O. V. Borodin、A. V. Kostochka、D. R. Woodall 的 *List Edge and List Total Colourings of Multigraphs* 发表于 1997 年的 *Journal of Combinatorial Theory, Series B* 71 卷，第 184–204 页。期刊首页记载 1996 年 6 月 5 日收稿，预印本年份未核实。查阅范围包括期刊正文第 187–191 页。第 187 页给出逐边需求定理及其统一需求推论，第 188–189 页用局部度数秩证明定理 3 的两种结论。[期刊正文](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=4)

| 原文位置 | Lean 声明 | 验证内容 |
| --- | --- | --- |
| 第 188 页，引理 3.1 | `BKWHallBlock.lemma_3_1_minimal` | 在非空边集上，若左侧关联顶点数至多为右侧关联顶点数，构造非空匹配 $M$。其右端集 $X$ 与左端集 $N(X)$ 被完全配对，且每个非空真子集 $Y\subsetneq X$ 均有 $|N(Y)|>|Y|$。 |
| 第 189 页，定理 3 的边数归纳 | `BKWLocalRank.ranks_good` | 对每条边构造一个整数秩。相邻边的秩不同，每条边看到的边数均严格小于该边两端度数的最大值。 |
| 第 187 页，引理 1.1、定理 1 及推论 1.1 | `BKWListColoring.rounds_spec`、`BKWVariableLists.paint_correct` | 对每种颜色，在仍可用该色的边中求吸收匹配，再将该色分给匹配里的全部边。每条边最终都获得一个表内颜色。 |
| 第 188–189 页，定理 3 的单色需求结论 | `BKWTheoremThree.theorem_3` | `solve G L` 返回 `some w`，并验证整张着色向量。 |
| 第 190 页，算法说明 | `BKWTheoremThree.time_bound` | 原文说明引理 1.1 和 3.1 的过程是多项式时间。项目给出这份顺序实现的显式五次上界。 |
| 第 187 页，定理 1 | `BKWMultipleRounds.theorem_1` | 在给定正常整数边着色下，处理可随边而异的需求 $g(e)$，构造等量的互异颜色。 |
| 第 187 页，推论 1.1 | `BKWMultipleRounds.corollary_1_1` | 取 $g(e)=t$，由可见边数严格小于 $f(e)$ 推出每边有 $tf(e)$ 种可选色即足够。 |
| 第 188–189 页，定理 3 的多重结论 | `BKWMultiple.theorem_3_multiple`、`BKWMultiple.time_bound` | 自动构造秩，输出每边的颜色集并验证基数、包含、不交及同一程序的计时界。 |
| 第 189 页，引理 4.1 | `BKWDecomposition.lemma_4_1`、`lemma_4_1_cover` | 给定二部子图及其两侧，在补图着色后用定理 3 完成列表着色，允许输入的两个子图有公共边。 |
| 第 190 页，定理 4 与算法说明 | `BKWCut.greedyCut_correct`、`BKWShannon.theorem_4`、`shannon_list_bound`、`time_bound` | 计算满足逐顶点度数条件的割，验证逐边与统一列表界及完整程序的顺序时间。 |
| 第 190 页，定理 5 | `BKWVertexTheorem.theorem_5`、`vertex_correct` | 连通图的顶点度数列表着色及其逐分量版本。 |
| 第 191 页，推论 5.1 | `BKWTotalColoring.corollary_5_1`、`bipartite_uniform` | 自动构造二部划分，先给顶点着色，再调用定理 3。 |
| 第 191 页，推论 5.2 | `BKWTotalColoring.corollary_5_2`、`shannon_uniform` | 从每条边的列表去掉端点颜色，调用定理 4，推出统一全着色界。 |
| 两条推论的构造与计时 | `BKWTotalTime.execute_value`、`time_bound` | 计时程序与正确性定理中的求解器返回相同的顶点、边着色向量。 |

## 每种颜色如何减少需求

固定原文的参考边着色，记 $O(e)$ 为边 $e$ 看到的边集。定理 1 的假设写成 $g(e)+\sum_{h\in O(e)}g(h)\leq |L(e)|$，以避免自然数减法截断。处理中把右边换成列表中尚未处理的不同颜色数。只需对仍有需求的边保持该不等式。平行边在两个端点相接，求和按可见边的边号计数。[原文第 187 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=4) · [加权不变量](../MathPapers/Combinatorics/BKWDemand.lean)

处理颜色 $c$ 时，只让仍需颜色且列表含 $c$ 的边参加匹配。入选的边得到 $c$，自身需求减一。未入选的参加边至少看到一条入选边，其可见需求之和因此至少减一。没有 $c$ 的边保留其可用颜色数，各个需求都只会下降。原文对总需求归纳，程序按去重后的输入颜色序列递归。序列耗尽时，不变量保证每条边的需求已归零。每个颜色只分发一次，且只分给同一匹配中的边。[对应的递归程序和定理 1](../MathPapers/Combinatorics/BKWMultipleRounds.lean)

推论 1.1 令所有初始需求为 $t$，每条边所需的预算便是 $t(1+|O(e)|)$。定理 3 的局部度数秩满足 $|O(e)|<D(e)$，故预算至多为 $tD(e)$。输出用无重复列表表示，定理将它们转为有限集并验证基数和不交性。零需求产生空集，空图允许任意 $t$ 以及空颜色类型。[定理 3 多重版本](../MathPapers/Combinatorics/BKWMultiple.lean)

## 如何构造原文的极小邻集

引理 3.1 从极小非空集 $X$ 出发，用 Hall 条件得到完全配对。程序先求出一个邻点已被完全匹配的右端集，再从中提取原文要求的极小集合。对没有边的图，主算法直接结束。只有在当前边集非空时才调用该引理。[引理 3.1 原文](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=5)

1. 每个左顶点有一个初值为零的价格。程序在右端尚未匹配的边中，选取左端价格最低的一条，同价时选最小边号。将该边加入匹配，替换同一左端点处的旧边，并把这个左顶点的价格增加一。Lean 证明，每条匹配边的左端价格最多比同一右端点处任意邻点的价格高一。[竞价过程与不变量](../MathPapers/Combinatorics/BKWTightMatching.lean)
2. 每次加价使当前所有边的左端价格之和至少增加一。只要每个价格至多为 $m$，该和就至多为 $m^2$，其中 $m$ 是输入边数。若所有右顶点都已匹配，左右顶点数的条件保证所有左顶点也已匹配。若某个价格超过 $m$，则 $1,\ldots,m$ 中有一个未被使用的价格。取价格高于这个缺口的匹配边，根据价格不变量，它们的右端点只能邻接同样处于缺口以上的左顶点，从而得到非空的闭合匹配。[终止与价格缺口证明](../MathPapers/Combinatorics/BKWTightMatching.lean)
3. 将闭合匹配中的每一对端点看成一个点。从一个已匹配右端点，经任意关联边到左顶点，再沿匹配回到右侧，得到有向可达关系。程序比较各起点的可达集大小，挑出最小的一组 $X$。其匹配覆盖 $X$ 和 $N(X)$。若非空真子集 $Y$ 也有 $|N(Y)|\leq|Y|$，限制到 $Y$ 的匹配便已覆盖 $N(Y)$，于是从 $Y$ 出发始终留在 $Y$ 中。这会产生一个比 $X$ 更小的可达集，矛盾。该程序至多考察 $m$ 个起点。[极小性证明](../MathPapers/Combinatorics/BKWHallBlock.lean) · [可达集的计时实现](../MathPapers/Combinatorics/BKWHallTime.lean)

删去这个匹配后，程序递归处理剩余边。一边若在右端看到新放回的高秩边，至多多看到一条，而且两个端点各有一条匹配边被删去，恰好为原来的局部度数界腾出一位。若右侧顶点较少，程序交换左右两侧，并将秩取负。最后，逐色分配维持每条边的剩余颜色数严格大于它仍能看到的待着色边数。[秩与度数的归纳](../MathPapers/Combinatorics/BKWLocalRank.lean) · [逐色分配](../MathPapers/Combinatorics/BKWVariableLists.lean)

## 时间界和运行示例

记 $m$ 为边数，$L$ 为全部输入列表的原始总长度。重复的颜色计入 $L$，在可着色条件中同一个标签只算一次。对同一可执行程序，Lean 证明其顺序操作计数至多为 $10000(m+L+1)^5$。计数包含匹配竞价、比较各起点的可达集、删边与赋秩、输入列表去重、逐色匹配及最终向量的写出。端点与颜色的比较、索引字算术和向量访问按单位成本计算。该界针对求解过程，额外读取计时器所花的时间及 Lean 编译后的机器指令数另计。[匹配扫描](../MathPapers/Combinatorics/BKWMatchingTime.lean) · [秩构造计时](../MathPapers/Combinatorics/BKWRankTime.lean) · [整段执行的定理](../MathPapers/Combinatorics/BKWTheoremThree.lean)

下面的图由一个四度星和一条独立边组成。最后一条边只需一种颜色，列表中的两个 9 算作同一种。执行 `bash scripts/lake.sh env lean Demo.lean` 可复现输出。

```lean
import MathPapers.Combinatorics.BKWTheoremThree

open MathPapers.Combinatorics.BKWReference MathPapers.Combinatorics.BKWVariableLists
open MathPapers.Combinatorics.BKWTheoremThree

def G : Graph 5 := ⟨#v[0,0,0,0,1], #v[0,1,2,3,4]⟩
def L : Input 5 ℕ := #v[[0,1,2,3], [2,4,0,1,2], [5,4,3,0], [1,5,4,2], [9,9]]

#eval (solve G L).map (fun v => v.toList)  -- some [3, 4, 0, 1, 9]
#eval (execute G L).clock ()               -- 22745
```

另外的运行检查覆盖四条平行边、必须触发价格缺口的非连通图、极小邻集包含两个顶点的四圈，以及颜色类型为空的空图。机器报告登记了源码哈希和定理的公理依赖。[运行检查](../MathPapers/Examples/BKWTheoremThree.lean) · [验证报告](../reports/verification.json)


### 多重着色的输出与成本

取两条平行边和一条独立边，需求均为 2。平行边各需至少 4 个不同颜色，独立边只需 2 个。输入与实际输出如下。颜色 1 可以在第一条边和独立边上复用。[运行实例和逐边检查器](../MathPapers/Examples/BKWMultiple.lean)

| 边 | 输入列表 | 程序返回 |
| --- | --- | --- |
| 第一条平行边 | `[0,1,2,3,0]` | `[0,1]` |
| 第二条平行边 | `[3,2,1,0]` | `[3,2]` |
| 独立边 | `[1,1,4]` | `[1,4]` |

这里 $m=3$、$L=12$，模型计数为 6,272 步。多重着色仍满足 $10000(m+L+1)^5$ 的顺序操作界。构造秩和去重后，每个不同颜色触发一轮，分别计入筛选正需求边、求吸收匹配、更新剩余需求和写出颜色列表。所有循环的次数都由边数或输入列表长度控制。需求字的比较、减一，端点和标签的比较，以及向量访问均按单位成本计算。测试还覆盖不同边的需求分别为 1、3、0 的情形。[计时定理](../MathPapers/Combinatorics/BKWMultiple.lean) · [依赖审计](../scripts/CheckAlonFinalDependencies.lean)


## 引理 4.1 与一般多重图

期刊第 189 页设 $G=F\cup H$ 且 $F$ 二部。对每条边 $e=uv$，需要的不同列表颜色数为
$$
b(e)=\max\{d_G(u)+d_H(v),\ d_H(u)+d_G(v)\}.
$$
输入给出有限顶点表、逐边的两个不同端点、两张子图成员表及 $F$ 的二部划分。两张成员表可以有重叠。程序把重叠边交给 $F$，这只会降低补图度数。以下用 $H$ 表示这样得到的补图。[引理 4.1 原文](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=6) · [Lean 引理](../MathPapers/Combinatorics/BKWDecomposition.lean)

1. 依次给 $H$ 的边上色。对 $e=uv\in H$，可能封锁颜色的是与 $u$ 或 $v$ 关联的其他 $H$ 边。这个并集删去 $e$ 后，基数严格小于 $d_H(u)+d_H(v)$。因此其列表中总能找到一个尚可用的颜色。平行边保有各自的边号，同一颜色多次出现只算一个禁色。[贪心着色与禁色计数](../MathPapers/Combinatorics/BKWGreedyEdges.lean)
2. 从 $F$ 的边列表中去掉相邻 $H$ 边用过的颜色。每条边至多损失 $d_H(u)+d_H(v)$ 个不同颜色，而 $b(e)$ 正好是这两项加上 $\max(d_F(u),d_F(v))$。剩余列表满足已验证的定理 3。实现沿用原边号，把 $F$ 边按给定两侧排列，把已着色的 $H$ 边在二部输入里接到各自私有的端点，并把它们的列表限制为已选颜色。Lean 分别验证两类边的度数及原图相邻边的颜色相异。[构造剩余列表](../MathPapers/Combinatorics/BKWBipartitePart.lean) · [调用定理 3 并转回原图](../MathPapers/Combinatorics/BKWDecomposition.lean)

## 定理 4、Shannon 界与时间

程序从所有顶点同侧开始。如果某个顶点的同侧边数大于跨割边数，就将其翻到另一侧。每次翻转使跨割边数严格增加，故 $m$ 条边至多发生 $m$ 次翻转，再扫描一次即可确认结束。终止时每个顶点满足 $d_H(v)\leq\lfloor d_G(v)/2\rfloor$。原文先取最大割，再指出具备这一度数性质的割可由贪心算法构造。[第 190 页的证明与算法说明](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=7) · [贪心割与终止证明](../MathPapers/Combinatorics/BKWCut.lean)

将两个端点的度数界代入引理 4.1，即得每条边的门槛 $\max(d(u),d(v))+\lfloor\min(d(u),d(v))/2\rfloor$。令 $\Delta$ 为图中最大度数，统一提供 $\lfloor3\Delta/2\rfloor$ 个不同列表颜色就足够。这给出列表边色数的 Shannon 型上界。对于三正则图，定理 4 的门槛为四种可选颜色。[逐边定理及统一推论](../MathPapers/Combinatorics/BKWShannon.lean)

同一程序包含求割、补图着色、构造二部端点表、过滤列表、运行定理 3 及输出着色向量。$n$ 为显式顶点数（含孤立点），$m$ 为边数，$L$ 为全部输入列表的原始总长度（含重复项）。顺序字操作模型中，Lean 证明总操作数至多为 $21000(n+m+L+1)^5$。计数按单位成本处理索引字算术、颜色比较和向量访问。过滤后原始列表总长度至多为 $L$，据此把同一个二部程序的计时界计入总界。[列表长度证明](../MathPapers/Combinatorics/BKWBipartitePart.lean) · [整段计时定理](../MathPapers/Combinatorics/BKWShannon.lean)

运行实例包含一个有一对平行边的三角形、一条独立边及一个孤立顶点。平行边的两个端点按相反次序输入。五条边的局部门槛依次为 `[4,4,4,4,1]`，独立边的输入列表 `[8,8]` 只有一种颜色。程序返回 `[3,1,2,0,8]`，模型计 27,049 步。可执行检查遍历所有邻边对，也覆盖零顶点和仅有孤立顶点的图。同一示例模块还用引理 4.1 验证了 $F$ 和 $H$ 有公共边的分解。[运行实例](../MathPapers/Examples/BKWShannon.lean)

## 定理 5 的引用与块条件

BKW 在第 190 页引用 Borodin [3, 4] 和 Erdős–Rubin–Taylor [10]。对连通简单图，顶点 $v$ 的列表须含至少 $d(v)$ 个不同颜色。此外，至少一个顶点有多余颜色，或至少有一个块既非完全图也非奇圈。对多重图，BKW 要求把这两个条件施加于底层简单图的每个连通分量。孤立点自成一个完全块，因而需要至少一种颜色。本文用实际列表的不同颜色数表示原文的 $f(v)$，原始列表允许重复。[定理 5](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=7)

[3] 是 Borodin 1977 年的俄文会议摘要，[4] 是他 1979 年的俄文学位论文，两项仅核对了 BKW 书目。[10] 的会议举行于 1979 年，会议录第 26 卷出版于 1980 年，BKW 的书目作 1979 年，预印本年份未核实。已核对 [10] 印刷页 140–142 的判据、诱导子图扩张引理及证明。该文从完全图和奇圈出发，通过在割点处拼接描述度数列表不可选的连通图。这里形式化 BKW 所用的充分方向。[BKW 书目](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=20) · [Erdős–Rubin–Taylor 正文](https://old.renyi.hu/~p_erdos/1980-07.pdf#page=17) · [会议及出版年份](https://ftp.gwdg.de/pub/EMIS/classics/Erdos/cit/46905032.htm)

Lean 把块表示为按包含关系极大的诱导顶点集，要求它连通且删去任意一点后仍连通。桥的两个端点、孤立顶点也适用。奇圈使用连通简单图上的等价描述，即各点内部度数均为二且不可二着色。程序从连通分量中的一对顶点出发，遇到割点就保留该割点及包含锚点的分支。只要初选的两个不同顶点属于同一块，删减始终保留整个块，并在至多 $n$ 轮内由极大性得到该块。[块的定义](../MathPapers/Combinatorics/BKWVertexGraph.lean) · [块搜索](../MathPapers/Combinatorics/BKWBlockSearch.lean)

若有顶点的颜色数多于剩余邻点数，程序将它留到回溯时着色。若只有块条件可用，先给块外顶点着色，扣掉它们已占的颜色，每个块内顶点仍有至少其内部度数个颜色。对于列表恰好等于度数的块，本实现采用另一种构造。[10] 第 136–139 页的 Theorem R 使用诱导偶圈或只有一条弦的偶圈。本实现检查下列局部情况。[原文的结构定理](https://old.renyi.hu/~p_erdos/1980-07.pdf#page=13) · [扣除禁色与扩张](../MathPapers/Combinatorics/BKWVertexPaint.lean)

- 相邻顶点的列表不同时，先在一端选择另一端没有的颜色。删去已着色顶点后，另一端便有多余颜色。
- 各点列表相同时，内部度数相同。度数为二的合格块是偶圈，可交替着色。
- 度数至少为三时，块内有两个互不相邻、具有共同邻点的顶点，同时删去两点后仍连通。给两点相同的表内颜色，共同邻点就少了两个邻点却至多损失一种颜色。存在性证明使用极大连通集，执行程序只试顶点对与列表项。[非分离顶点对引理](../MathPapers/Combinatorics/BKWBlockPair.lean) · [三种着色构造](../MathPapers/Combinatorics/BKWBlockColors.lean) · [顶点求解器与定理 5](../MathPapers/Combinatorics/BKWVertexTheorem.lean)

## 推论 5.1、5.2 与全程序时间

两条推论都先固定顶点颜色，再从每条边 $uv$ 的原始列表删去两端所选的颜色。Lean 证明每条边至多损失两种不同颜色，并逐一核对输出满足顶点相邻、边相邻、顶点与关联边三类互异要求。设 $a=\max(d_G(u),d_G(v))$，$b=\min(d_G(u),d_G(v))$，此处的度数计入所有平行边。[推论 5.1、5.2 原文](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=8) · [全着色的正确性](../MathPapers/Combinatorics/BKWTotalColoring.lean)

| 图类 | 每条边的不同颜色数下界 | 对全部顶点和边统一给表时的充分大小 |
| --- | --- | --- |
| 二部多重图 | $a+2$ | $\Delta+2$ |
| 任意无自环多重图 | $a+\lfloor b/2\rfloor+2$ | $\lfloor3\Delta/2\rfloor+2$ |

二部程序从每个分量的最小编号顶点出发，按距离奇偶生成一致的两侧标记，再把端点表交给定理 3。一般程序将剩余列表交给定理 4。由不同邻点数不超过关联边数，统一列表在每个非空分量都为顶点提供余量。两个程序均只接收端点、原始顶点列表和原始边列表。块和二部性的假设写在正确性命题中，相应数据由程序计算。[两条推论与统一界](../MathPapers/Combinatorics/BKWTotalColoring.lean)

令 $N=n+m+L_V+L_E$，$L_V,L_E$ 为含重复项的原始总长度。Lean 证明两条入口的模型时钟都不超过 $10^6(N+1)^{12}$。该保守界对应这份逐分量重复求解的顺序实现。模型按单位成本处理索引字、颜色比较和向量访问，对底层有限集操作采用显式扫描预算。行预算为 $R=64(N+1)^3$，包含关联边查找、颜色去重或成员测试。整表预算为 $16(N+1)^2(R+4)$。顶点列表和边约束检查按索引扫描，递归只计实际进入的分支。每次块试探至多使用 $n^2$ 对锚点，每个块至多试 $n^2 N$ 个同色种子及 $N^2$ 对交替颜色。末阶段计入删色、输出和相应边求解器的五次界。核验对象是上述模型时钟，机器运行秒数及底层 Lean 容器的逐指令成本未作建模。[循环与时钟](../MathPapers/Combinatorics/BKWVertexClock.lean) · [候选数与顶点阶段](../MathPapers/Combinatorics/BKWVertexTime.lean) · [全程序时间定理](../MathPapers/Combinatorics/BKWTotalTime.lean)

四圈各顶点只获得两种不同颜色时，程序输出顶点颜色 `[0,1,0,1]`、边颜色 `[3,2,3,2]`。在一个含一条加倍边的三角形和一个孤立点上，输出顶点颜色 `[2,1,0,9]`、边颜色 `[0,3,2,1]`。测试还覆盖带悬挂边的四圈、列表恰好等于度数的 $K_{3,3}$、三角形相同两色表的失败边界、空图及孤立点空列表。[可执行实例](../MathPapers/Examples/BKWTotalColoring.lean)
