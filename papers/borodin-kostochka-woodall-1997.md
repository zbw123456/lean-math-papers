# Borodin–Kostochka–Woodall 的列表边着色与列表全着色

对于有限二部多重图，令 $D(e)=\max(d(u),d(v))$，其中 $e=uv$。给定 $t\geq 0$，只要每条边的列表含至少 $tD(e)$ 个不同颜色，`BKWMultiple.solve G L t` 就为每条边返回恰好 $t$ 个互异的表内颜色。共享端点的不同边所得颜色集不交。端点由左右两张向量表给出，平行边分别计入度数，孤立顶点可以省略。[多重着色源码](../MathPapers/Combinatorics/BKWMultiple.lean) · [单色需求接口](../MathPapers/Combinatorics/BKWTheoremThree.lean)

一般无自环多重图可用定理 4 的逐边界。对于边 $uv$，只要提供至少 $\max(d(u),d(v))+\lfloor\min(d(u),d(v))/2\rfloor$ 个不同颜色，程序便能给整张图作列表边着色。[定理 4 及 Shannon 界](../MathPapers/Combinatorics/BKWShannon.lean)

## 原文与 Lean 的对应

O. V. Borodin、A. V. Kostochka、D. R. Woodall 的 *List Edge and List Total Colourings of Multigraphs* 发表于 1997 年的 *Journal of Combinatorial Theory, Series B* 71 卷，第 184–204 页。期刊首页记载 1996 年 6 月 5 日收稿，预印本年份未核实。本次核对期刊第 192–198 页的定理 7、表 I、式 (1)–(12) 和推论 7.1、7.2。该节提及的 [7,9] 在本次仅核对 BKW 的引述与书目。此前查阅范围包括期刊正文第 187–192 页。第 187 页给出逐边需求定理及其统一需求推论，第 188–189 页用局部度数秩证明定理 3 的两种结论。[期刊正文](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=4)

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
| 第 192–196 页，表 I、定理 7(a)、7(b) 和式 (1)–(11) | `BKWTheoremSeven` 下的 `theorem_7a_edges`、`theorem_7a_total`、`theorem_7b_edges`、`theorem_7b_total` | 两种稀疏假设下的构造、三类全着色例外、正则等号及度二边界。 |
| 第 197–198 页，推论 7.1、7.2 和式 (12) | `BKWSevenCorollaries.corollary_7_1`、`corollary_7_2`、`BKWSevenCycles.corollary_7_1_walks` | 五档围长门槛、负欧拉特征的整数阈值和两个列表色数的精确值。 |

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

## 定理 6 的普通全着色

期刊第 191–192 页以同一个调色板给顶点和边着色。相邻顶点、共享端点的两条不同边，以及一条边与它的任一端点均须异色。定理的调色板大小为 $K=\lfloor 3\Delta/2\rfloor+1$。原文先取极小反例，使图无桥且至多一个点缺度，再在必要时用两份图补到正则。引用 [27] 是 Tutte 的《The factors of graphs》，发表于 1952 年，期刊页码 314–328。原文使用因子存在判据，算法及计时属于本项目的形式化工作。[BKW 定理 6 正文](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=8) · [Tutte 原文](https://doi.org/10.4153/CJM-1952-028-2)

| 已验证的输入 | Lean 结论 |
| --- | --- |
| 任意有限无自环多重图，实际最大度 $D\ge2$ | 存在同时满足顶点相邻、边相邻和点边关联约束的 $\lfloor3D/2\rfloor+1$ 色普通全着色。输入可以不连通，可以有平行边及孤立顶点。 |
| 任意无自环多重图，各点度数至多 3 | 五色结论覆盖有桥图与非二部图；四点完全图的公式对任意顶点编号和边行顺序成立。 |
| 任意无自环多重图，各点度数至多 2 | 程序从端点表构造四色全着色，包括奇圈、平行边和孤立点。 |
| 任意无自环多重图，各点度数至多偶数 $D=2k\ge4$ | 程序从端点表构造 $3k+1$ 色全着色。有完整构造和顺序计时证明。 |
| 任意二部多重图，度数上界 $D\ge2$ | 由推论 5.1 的统一界构造 $\lfloor3D/2\rfloor+1$ 色全着色。特别地，最大度至多 3 的二部多重图有五色全着色。 |
| 度数至多 $D\ge4$，另给一个二因子或 Tutte 辅助图的完美匹配 | 从给定数据构造 $\lfloor3D/2\rfloor+1$ 色全着色。 |
| $K_4$，以及由两顶点和 $m$ 条平行边组成的图 | $K_4$ 有显式五色全着色。平行边图在 $m>0$ 时至少需要 $m+2$ 色，所以 $D=2,3$ 的上界分别达到 4、5。 |

**构造。** 每条平行边始终有独立的行号。两份图的对应点之间补入所缺的边数，补全图有 $2n$ 个顶点，边数至多 $2m+nD$。在原文只有一个可能缺度点的条件下，Lean 另外证明了每个单边割都来自唯一的连接边。对偶数正则图，先将一个点的关联边按输入次序两两配对。在辅助二部图上给每个端口选一位，使同一原边的两端异色，同一对中的两项也异色。所得定向在每点有 $k$ 条入边、$k$ 条出边。在以头、尾为两侧的 $k$ 正则二部图上调用定理 3，选定一个边颜色，每点便恰好得到一条入边、一条出边。这个构造在偶数情形替代原文引用的存在判据。[正则补全](../MathPapers/Combinatorics/BKWSixCompletion.lean) · [均衡定向](../MathPapers/Combinatorics/BKWEvenOrientation.lean) · [偶数度二因子](../MathPapers/Combinatorics/BKWEvenFactor.lean)

**从二因子到着色。** 第一遍只扫描因子的边，在保持二部性和最大度二的条件下尽量加入。第二遍扫描全部边。Lean 证明所得生成子图 $F$ 没有孤点或单边分量，且不能再添加任何边。这给出原文删除每个奇圈一条边所需的性质。用两个低位颜色交替给 $F$ 的边着色，度一顶点取它唯一关联边所缺的颜色。若原图相邻的两个度一顶点缺同色，沿交替定向可将它们分离，翻转一侧后可再加入一条边，与极大性矛盾。$D\ge4$ 时，高位颜色数严格超过 $D$，其余顶点可贪心着色。$D=2$ 时两端均为高位顶点的边必在 $F$ 中，沿 $F$ 的二部划分用两个高位颜色即可。[极大子图](../MathPapers/Combinatorics/BKWSixSubgraph.lean) · [相邻叶点的缺色引理](../MathPapers/Combinatorics/BKWSixLeaves.lean) · [四色边界](../MathPapers/Combinatorics/BKWSixFactorColor.lean)

对剩余边排除两个低位颜色和两个端点已经使用的高位颜色。按零个、一个、两个高位端点分别至多排除 2、3、4 色。补图的关联边基数由原始行号上的删除掩码精确计算，因此每个列表满足定理 4 的局部门槛。用定理 4 实际返回的边着色填回剩余行，再把结果限制回原图。[剩余边调用定理 4](../MathPapers/Combinatorics/BKWSixRemainder.lean) · [偶数度正确性](../MathPapers/Combinatorics/BKWSixEvenColor.lean)

**桥和 Tutte 二因子。** 搜索逐一删除零条或一条边，从各顶点求连通分量。非平凡分量给出大小至多一的割。两岸按紧凑编号递归，回来时通过至多两次颜色交换，让桥的两端异色并留出同一个桥色。每次分裂严格减少顶点数，两个非空子问题的顶点数之和等于原来的顶点数。无桥连通块的正则补全至多有一条桥。辅助图为每条边建两个端口、每个顶点建两个槽。端口对边权为 $D-2$，端口到槽的边权为 1，各点的加权度恰为 $D$。小于 $D$ 的奇割对应原图的一条桥。合计奇分量的不等式与奇偶性排除了 Tutte 障碍，完美匹配中与槽相配的原边构成二因子。[桥分解](../MathPapers/Combinatorics/BKWSixCutsInduction.lean) · [加权奇割](../MathPapers/Combinatorics/BKWTutteGadget.lean) · [二因子](../MathPapers/Combinatorics/BKWTuttePorts.lean)

存在性证明回移了 Pim Otte 的 mathlib 完美匹配判据充分性，固定上游提交为 `358193a686dedec6d9d4d69374d1bdd6ecad9b25`。移植保留作者标注和 Apache 2.0 许可。加权奇割计数、辅助图和端口提取在本项目验证。算法对辅助图执行逐边删减，删除后仍有完美匹配就丢弃该行。最终保留的每条边都不可删除，保留行本身就是完美匹配。[上游源码](https://github.com/leanprover-community/mathlib4/blob/358193a686dedec6d9d4d69374d1bdd6ecad9b25/Mathlib/Combinatorics/SimpleGraph/Tutte.lean) · [本地移植](../MathPapers/Combinatorics/BKWTutteMatching.lean) · [删减正确性](../MathPapers/Combinatorics/BKWMatchingSearch.lean)

**三次边界。** 在无桥的次三次连通图中，若删去一个点会产生两个不连通的部分，每部分至少有两条边通向所删点，和度数至多三矛盾。对允许三色顶点着色的块调用定理 5，在第二份图上轮换这三个颜色。剩下的例外是简单四点完全图。给顶点 $i$ 用 $2i\bmod 5$，边 $ij$ 用 $(i+j)\bmod 5$，直接核对三种冲突即可。两个顶点间的两条、三条平行边分别需要四、五色，两个边界上界都可达到。[三次块](../MathPapers/Combinatorics/BKWCubicBlock.lean) · [定理 6](../MathPapers/Combinatorics/BKWTheoremSix.lean) · [边界检查](../MathPapers/Examples/BKWTheoremSix.lean)

**匹配判定的出处和计时。** 确定性判定使用 OpenAI 公开 Lean 库的 `OAI.BinaryMatching.Raw.InputData.runInput`，上游提交为 `231fff3d84657fd4e36282e32c099d048bbe6b68`。其有限字母表图灵机输出一个计数估计，估计为零当且仅当完美匹配数为零，所以每个删边决策都是精确判定。适配器使用重数均为一的简单边记录，并证明本地二进制包与上游输入编码相同。主程序、归约及全着色在 Lean 4.19 核验；匹配程序、精确零判定、通信入口和机器时钟在其固定的 Lean 4.34.1 核验。两个版本共享同一份图接口与位编码源码。[上游算法与机器证明](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Computability/MatchingCount/BinarySolve.lean) · [适配器](../integrations/bkw-matching/Adapter.lean) · [输入编码](../MathPapers/Combinatorics/BKWMatchingWire.lean)

记 $p$ 为上游固定的机器时间多项式。一般算法的上界是 `BKWProtocolTime.polynomial p` 在 $n+m$ 的取值。计时包含连通分量搜索、两个递归分支、匹配判定的全部查询、调色板置换、顶点与剩余边着色以及查询分派。每个端口图的查询次数等于辅助图最初的边行数，每个查询的位数都有统一上界。图表处理沿用前文的顺序字操作模型。构表、过滤和校验中的若干矩形扫描按声明的整趟成本计费，`BKWSixClock.scan` 将该成本统一放大至 $10^5(q+1)^8$；$q$ 是由输入大小算出的表尺寸上界。Lean 对这套计费规则下的各阶段、循环和递归求和。匹配判定另按编码后的实际位机器步数计费。偶数度独立程序给出显式上界 $10^{23}(n+m+D+2)^{27}$。这些是最坏情形上界，未以机器耗时测量替代证明。[整体多项式](../MathPapers/Combinatorics/BKWFullTime.lean) · [查询计时](../MathPapers/Combinatorics/BKWProtocolTime.lean) · [偶数度程序](../MathPapers/Combinatorics/BKWSixEvenTime.lean)

### 从端点表运行

输入是一个 JSON 对象，顶点从 0 开始编号。每条边占一行；相同的端点对可以重复。返回的 `vertices` 和 `edges` 数组分别按输入顶点和原始边行排序，两个数组共用编号从 0 开始的调色板。下面的图用一条桥连接两个三角形。

```json
{"vertices":6,"edges":[[0,1],[1,2],[2,0],[2,3],[3,4],[4,5],[5,3]]}
```

在仓库根目录运行以下命令。第一行构建固定版本的匹配服务，需要可用的 Elan 和 Lake。可把服务目录放在有足够空间的另一块磁盘；主项目仍使用自己的版本锁。上述例图也可直接用 `bash scripts/bkw-total-six.sh graph.json` 运行。程序遇到真正的匹配查询时才启动服务。

```sh
bash integrations/bkw-matching/build-service.sh "$PWD/.tools/bkw-matching"
BKW_MATCHING_DIR="$PWD/.tools/bkw-matching" bash scripts/bkw-total-six.sh graph.json
```

在上述例图上，程序返回顶点颜色 `[3,2,4,0,2,4]` 和边颜色 `[1,0,2,3,1,3,2]`。输出前会再次检查三种冲突。默认 Lean 构建还在三条平行边的例子上用独立的小图匹配检验器走完整查询路径。通过命令行管道连接独立小图检验器时，三条平行边触发 30 次判定，返回顶点颜色 `[3,2]` 和边颜色 `[1,0,4]`。正式匹配服务的四组线路测试及其步数证明见独立内核运行。[运行入口](../scripts/BKWTotalSix.lean) · [匹配内核运行](https://github.com/zbw123456/lean-math-papers/actions/runs/48395992815) · [本地公理与路线审计](../reports/verification.json)

## 定理 7 与稀疏图的列表着色

期刊第 192–196 页的表 I 和式 (1)–(11) 给出定理 7。设图有限、无自环，允许平行边，$D\ge2$ 是最大度的上界，$k\ge1$。以下列表大小均指不同颜色数。程序接受含重复颜色的列表，输出按输入顶点和边的顺序排列。[期刊正文](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=9) · [Lean 定理与程序入口](../MathPapers/Combinatorics/BKWTheoremSeven.lean)

- **7(a)** 当图是 $k$-退化图时，每边 $D+k-1$ 色足以作列表边着色，每个顶点和每条边各有 $D+k$ 色足以作列表全着色。$\operatorname{mad}(G)<k+1$ 蕴含退化假设。Lean 对每个非空边集取其端点支撑并证明握手恒等式，孤立点可以单独着色。[退化与最大平均度](../MathPapers/Combinatorics/BKWSevenDensity.lean)
- **7(b)** 给定 $2\le p\le D-k$，由 $p=\binom q2+r$ 和 $1\le r\le q$ 唯一确定 $q,r$。若 $\operatorname{mad}(G)\le q+r/q+k-1$，边着色仍用 $D+k-1$ 色。全着色用 $D+k$ 色还须满足以下两种情形之一，即 $D-k>p$，或 $p\notin\{2,4\}$ 且 $(p,k)\notin\{(3,1),(3,2)\}$。取 $k=1$ 时，Lean 也给出了原文第 193 页的列表色数等式，包括 $D=5,\operatorname{mad}\le3$ 与 $D=4,\operatorname{mad}\le5/2$ 两档全着色特例。[整数阈值](../MathPapers/Combinatorics/BKWSevenThreshold.lean) · [原文表格与必要下界](../MathPapers/Combinatorics/BKWSevenChoice.lean)

**从极小反例到程序。** 程序优先删去可由原列表贪心补色的顶点或边，递归返回后逐项恢复颜色。全着色还保留一项约束，要求两个待着色顶点之间的原边必须仍在当前边集。没有可删单项时，程序按式 (5) 搜索交替子图。它依次尝试度数截点 $d$，从高侧集合 $W$ 删除不满足局部度数要求的顶点，在得到的二部边集上调用定理 3。每条边的剩余列表均达到两个当前端点度数的最大值。式 (7)–(11) 的加权计数保证能找到合适的截点，或进入可用定理 4、推论 5.2 着色的正则边界。原文第 194 页留作练习的最大度二四列表全着色，在饱和分量内删去并恢复一个四点菱形；双平行边另有单项可删。[式 (5) 的剪枝](../MathPapers/Combinatorics/BKWSevenPrune.lean) · [度数加权](../MathPapers/Combinatorics/BKWSevenBalance.lean) · [调用定理 3](../MathPapers/Combinatorics/BKWSevenBatch.lean) · [四列表边界](../MathPapers/Combinatorics/BKWSevenFour.lean)

**平行边处的计数。** 第 195 页删去 $w$ 时，一个低侧顶点可能经多条边连接到 $w$。因此失去的低侧顶点数至多为 $d_F(w)$，这个方向已足以保持剪枝不变式。当 $W=\{w\}$ 时，每个留下的低侧顶点至少通过两条边连接到 $w$，从而 $d_F(w)\ge2|U(W)|$。这一步保证程序不会删掉最后一个高侧顶点，适用于邻点数小于度数的多重图。[原文式 (7) 的证明](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=12) · [两条计数引理](../MathPapers/Combinatorics/BKWSevenAlternator.lean)

### 推论 7.1 和 7.2

在欧拉特征 $\chi\ge0$ 的曲面上，包括平面、射影平面、环面与克莱因瓶，推论 7.1 给出的五档门槛如下。这里 $\Delta$ 是图的实际最大度。[期刊第 197 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=14) · [推论与五行阈值](../MathPapers/Combinatorics/BKWSevenCorollaries.lean)

| 围长至少 | 导出的最大平均度上界 | 列表边色数等于 $\Delta$ 的门槛 | 列表全色数等于 $\Delta+1$ 的门槛 |
| ---: | ---: | ---: | ---: |
| 3 | 6 | 16 | 16 |
| 4 | 4 | 7 | 7 |
| 5 | $10/3$ | 5 | 6 |
| 6 | 3 | 4 | 5 |
| 10 | $5/2$ | 3 | 4 |

对于 $\chi\le0$ 的曲面，推论 7.2 假设图是简单图。令 $t=\lceil2+\sqrt{16-6\chi}\rceil$。当 $\Delta\ge\binom t2+1$ 时，两个列表色数同时取上述值。Lean 用整数平方根刻画向上取整，证明简单子图的平均度至多为 $t$，再取 $p=\binom t2$、$q=r=t-1$。两条推论的反向下界都来自最大度顶点的星形子图。其关联边的颜色各异，全着色还需给中心顶点留一种颜色。[期刊第 197–198 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=15) · [式 (12) 与简单图界](../MathPapers/Combinatorics/BKWSevenSurface.lean) · [列表色数下界](../MathPapers/Combinatorics/BKWSevenChoice.lean)

**嵌入与围长的输入。** 源码用有限胞腔数据表示给定的嵌入。输入图可嵌入更大的连通胞腔图，因此原图可不连通，面也可有桥。每条边有两个面侧，沿面的后继置换保证边界闭合。证明只需整张胞腔图的一条欧拉不等式，通过模二关联矩阵的秩与零化度推出每个子图的欧拉不等式。多个面合并、只剩一个面以及稀疏的无圈部分分别处理。在简单图上可直接给出普通圈的长度下界。每个非空模二圈支撑都包含长度不超过其边数的简单圈。曲面分类或从连续绘图提取胞腔数据属于此表示的外部输入。[面边界构造](../MathPapers/Combinatorics/BKWSevenFaceWalks.lean) · [子图欧拉界](../MathPapers/Combinatorics/BKWSevenEuler.lean) · [普通圈接口](../MathPapers/Combinatorics/BKWSevenCycles.lean)

### 运行与计时

边着色与全着色分别使用 `BKWTheoremSeven.edgeAlgorithm` 和 `totalAlgorithm`。首个布尔参数为 `false` 时按退化情形执行，为 `true` 时按密度情形执行。图类假设进入正确性定理。运行只需端点表、原始颜色列表及 $D,k$，无需提供 $p$、退化序、交替子图或曲面嵌入。

设 $N$ 为顶点数加边数和所用列表原始长度之和，含重复项。两入口均有 $10^{18}(N+7)^{25}$ 的保守上界。成本模型按单位字操作计算端点、参数和颜色比较，有限表构造与检查按项目的矩形扫描额度计费。每次递归最多选一个子问题，深度至多 $n+m$。每轮最多试 $m+1$ 个度数截点，每个截点至多有 $n$ 轮删点。四列表边界最多试 $nm^2$ 个顶点与边行三元组。定理 3、一般图求解器和四点子程序均复用已有时钟。Lean 检查计时版本的输出等于正确性定理中的程序输出。这个显式指数对应本项目的计费规则。[搜索计时](../MathPapers/Combinatorics/BKWSevenSearchTime.lean) · [子程序计时](../MathPapers/Combinatorics/BKWSevenSolverTime.lean) · [全程序时间界](../MathPapers/Combinatorics/BKWSevenTime.lean)

构建中的 $K_{2,3}$ 例使用不同的三色边列表，第一行还含重复颜色。单项删除失败后，程序在 $d=2$ 找到交替子图，按输入边序输出 `[1,3,2,3,1,0]`。例程还独立核对三角形和双平行边的四列表全着色，并对球面上的四叶星构造封闭面行走、证明任意有限围长下界和两个列表色数 $4,5$。[可执行实例与独立检查器](../MathPapers/Examples/BKWTheoremSeven.lean)

## 第 6 节定理 8

1997 年期刊版第 198 页定义两种交替构形。第 199 页的定理 8 断言，非空简单图嵌入欧拉特征非负的曲面且最小度至少为 2 时，若不含这两种构形，就有一条端点度和至多 13 的边。证明止于第 201 页。作者称 13 最佳，文中没有给出该构造，本项目验证的是上界。[原文第 198–201 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=15) · [直接使用原文两岸条件的 Lean 定理](../MathPapers/Combinatorics/BKWTheoremEight.lean)

| 构形 | 搜索返回值 | 已证明的性质 |
| --- | --- | --- |
| 轻边 | 一条输入边的编号 | 两端在原图内的度数之和至多 13。 |
| 2-交替圈 | 一组输入边 | 存在一条普通偶简单圈，经过的边恰好是这组边。每隔一个顶点在原图的度数为 2。定义允许另一侧也有二度点。 |
| 3-交替子图 | 低度侧顶点集 $U$ | 取 $U$ 的全部关联边和另一侧 $N(U)$。对每个 $u\in U$ 有 $2\le d_F(u)=d_G(u)\le3$。另一侧每个 $w$ 满足 $d_F(w)\ge3$，或恰有两个邻点且**两个**邻点在原图的度数都等于 $14-d_G(w)$。后一情形只可能是 $d_G(w)=11,12$。 |

`paper_iff` 证明用低度侧表示的构形与显式给定两岸及边集的原文定义等价。`ordinary_cycle` 给出圈的简单性、偶长度、边集等式和交替条件。[3-交替子图的等价表示](../MathPapers/Combinatorics/BKWEightConfigurations.lean) · [普通偶圈接口](../MathPapers/Combinatorics/BKWEightAlternating.lean)

### 放电证明

原文先扩大到受限制的嵌入多重图，取极小反例，证明删去二度点后得到三角剖分，再对顶点和面使用式 (13) 及放电规则。Lean 在定理所述的简单图上直接对两个子图汇总电荷，沿用原文对主点及其从属点的度数限制。曲面数据复用定理 7 的有限胞腔嵌入证书，只在存在性证明中使用。[原文证明](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=16) · [子图欧拉估计](../MathPapers/Combinatorics/BKWEightEuler.lean)

令 $n,m$ 为顶点数和边数。反设每条边的端点度和至少为 14。用 $T,L,M,Y$ 分别表示度数为 2、为 2 至 3、为 3 至 5、至少为 9 的顶点。删去 $T$ 连带删去恰好 $2|T|$ 条边。对剩余简单图应用欧拉界，得 $2m+2|T|\le6n$。以 $M$ 与其邻点构成第二个子图。$M$ 独立，另一岸在 $Y$ 内，每个非空模二圈支撑至少有四条边，所以 $\sum_{u\in M}d(u)\le2|M|+2|Y|$。[计数与模二证明](../MathPapers/Combinatorics/BKWEightEuler.lean)

从 $L$ 开始，找一个不满足高端条件的邻点 $w$，让它担任当前所有低端邻点的主点，同时移去这些低端邻点。度 11 的主点至多接收一个，度至少 12 的主点至多接收两个。若仍有低端顶点却找不到这样的主点，剩余两岸就是一个 3-交替子图。若剥离到空且 $L$ 非空，最后一批中任取一个低端顶点。它在简单图中有另一个不同的邻点，贡献严格剩余的主点容量。[主点容量、严格余量与剥离](../MathPapers/Combinatorics/BKWEightMasters.lean)

具体地，令 $c(d)$ 在 $d<11,d=11,d\ge12$ 时分别取 $0,1,2$。逐点核对
$$
6+2c(d)+2\mathbf1_M+2\mathbf1_Y
\;\le\;d+2\mathbf1_T+2\mathbf1_L+d\mathbf1_M .
$$
对顶点求和，结合上述两个欧拉界，得到 $\sum_v c(d(v))\le |L|$。若 $L$ 非空而被全部剥离，则严格剩余给出相反的严格不等式。若 $L$ 为空，则所有顶点的容量均为零，故度数小于 11。非空和最小度条件保证有边，端点度和又至少为 14，故有一个顶点度在 7 至 10 之间。在该点逐点估计严格，再次矛盾。这里显式用到图非空，空图上“每个顶点的度数至少为 2”可空真。[逐点估计与总电荷](../MathPapers/Combinatorics/BKWEightDischarge.lean)

### 搜索与时间

程序先扫描轻边。若扫描失败，二度点独立，所有候选 2-交替圈都穿过它们确定的割。在割中逐条暂时删除边，检查其端点是否仍可达。再剔除删除后仍有圈的冗余边。若没有交替圈，就运行主点剥离。正确性定理还证明，在任意简单图上，只要三类见证中有其一，搜索就能找到一个。最小度和嵌入条件用于保证这种见证一定存在。[可达性](../MathPapers/Combinatorics/BKWEightReach.lean) · [精确圈边集的提取](../MathPapers/Combinatorics/BKWEightCycles.lean) · [总入口](../MathPapers/Combinatorics/BKWTheoremEight.lean)

设 $N=n+m$。在项目的顺序字操作模型中，有限表的局部运算按矩形扫描额度计费。每次可达性搜索至多扩张 $n$ 轮，每次判圈至多试 $m$ 条边，缩圈至多尝试删除 $m$ 次，主点剥离至多 $n$ 轮。Lean 验证逐层组合的时钟与可执行搜索返回相同结果，并给出保守上界 $10^7(N+1)^{11}$。该界针对本项目的实现与计费模型。构建示例涵盖空图、三角形、四边形和 $K_{2,12}$ 的四圈。用 $K_{3,11}$ 单独检验无需嵌入的搜索分支，得到一个 3-交替子图。两个完全二部图的例子还分别检查 12、11 度高端恰有两个邻点的分支。[计时实现](../MathPapers/Combinatorics/BKWEightTime.lean) · [可执行实例](../MathPapers/Examples/BKWTheoremEight.lean)

## 第 6 节定理 9

期刊版第 201–202 页。设 $G$ 为嵌入非负欧拉特征曲面的有限简单图，$\Delta(G)\le D$ 且 $D\ge12$。每条边的列表至少含 $D$ 种不同颜色时，`edgeAlgorithm G E` 返回合法的列表边着色。顶点和边的列表各至少含 $D+1$ 种不同颜色时，`totalAlgorithm G V E` 返回合法的列表全着色。$D$ 可以严格大于实际最大度，原始列表可含重复项。运行只需要端点表及列表。$D$、嵌入证书及度数假设进入正确性定理。[期刊原文](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=18) · [定理与算法](../MathPapers/Combinatorics/BKWTheoremNine.lean)

| 当前图上的情形 | 递归后的补色 | Lean 证明 |
| --- | --- | --- |
| 轻边 $uw$，$d(u)\le d(w)$，$d(u)+d(w)\le13$ | $d(u)\le6$。给边选色时至多有 11 条已着色邻边。全着色模式多计高端 $w$ 的一种颜色。最后给 $u$ 恢复颜色时，至多有 $2d(u)\le12$ 个着色冲突项。 | `small_safe`、`single_edge`、`run_correct` |
| 2-交替圈 | 在圈上的每个端点，圈内度数恰为 2。二度侧的全部现存边均在圈上。每条圈边还剩至少两种颜色，调用定理 3 一次补完整圈。 | `cycle_degree`、`cycle_block`、`batch_correct` |
| 3-交替子图 $F$，低端为 $u$，高端为 $w$ | 保留低端的全部现存边给定理 3，证明每边剩余列表至少有 $\max(d_F(u),d_F(w))$ 种颜色。补完边后再恢复需要着色的低度顶点。 | `exceptional_supply`、`alternator_block`、`block_extension` |

具体地，令 $\varepsilon=0,1$ 分别代表边着色、全着色。对上述二部构形，$uw$ 的外部冲突至多有 $d_G(w)-d_F(w)+\varepsilon$ 项，其中 $G$ 表示当前图。原列表含 $D+\varepsilon$ 种颜色，故至少留下 $D-d_G(w)+d_F(w)$ 种。这一定覆盖高端需求。若 $d_F(w)\ge3$，也覆盖低端需求。若 $d_F(w)=2$，两个低端邻点的度数都等于 $14-d_G(w)$。当高端度为 11 时剩余至少 3 色，当高端度为 12 时低端只需 2 色。此处“不同颜色”的计数通过实际删去冲突色后的剩余列表证明。[圈度数和两个邻点的例外](../MathPapers/Combinatorics/BKWNineBlocks.lean) · [剩余列表界](../MathPapers/Combinatorics/BKWNineExtension.lean) · [定理 3 的调用与拼接](../MathPapers/Combinatorics/BKWSevenBatch.lean)

原文使用极小反例。程序将这个归纳改写成对尚待着色的顶点和边递归，每步只有一个严格更小的子问题。全着色时可预先移走当前度至多 6 的顶点，回溯时它至多受到 12 个限制。孤点、空图和叶边分别在调用定理 8 之前处理。其余情形把仍存在的边及其端点重新编号后调用定理 8 的构形搜索。`compact_drawing` 将两张编号表的嵌入与原证书复合，同一曲面上的简单性和逐点度数均得到保留。把圈或交替子图映回原编号后，边和顶点仍使用原列表。两个仍待着色的顶点之间的原边保持在当前状态中，确保回溯所得的全着色也满足原图的顶点相邻约束。[编号与嵌入证书](../MathPapers/Combinatorics/BKWNineRestriction.lean) · [构形选择及叶边边界](../MathPapers/Combinatorics/BKWNineSearch.lean)

当实际最大度 $d=\Delta(G)\ge12$ 时，原文还给出列表边色数和列表全色数恰好为 $d$ 和 $d+1$。`exact_at_maximum` 将两个已构造的上界与最大度顶点处的星形下界合并。在边着色中，$d$ 条关联边颜色互异。在全着色中，该顶点还要再占一种颜色。[精确值](../MathPapers/Combinatorics/BKWTheoremNine.lean) · [星形下界](../MathPapers/Combinatorics/BKWSevenChoice.lean)

### 顺序时间与运行实例

令 $N=n+m+\sum |L|$，边着色只计边列表，全着色计所有顶点和边列表。重复项计入原始长度。两个公开算法在项目的顺序字操作和有限表扫描模型下各有上界 $10^{18}(N+1)^{25}$。证明分别计入低度点与叶边扫描、子图重编号、定理 8 的搜索、定理 3 的求解、递归回填和最终输出。递归深度最多 $n+m$。该指数是本实现的保守计时界。Lean 同时检验计时版本返回的颜色向量与正确性定理所用程序的输出相同。[计时实现与时间界](../MathPapers/Combinatorics/BKWNineTime.lean)

构建实际运行含重复项、按行变化的列表。三角形走轻边分支，$K_{2,12}$ 找到四边的交替圈并完成全着色，$K_{3,11}$ 找到 33 条边的 3-交替子图并完成边着色。最后一个图用于单独检验无需嵌入输入的程序分支。独立检查器复核输出的表内性及冲突。两个局部列表实例在高端编号 0 处测得，11 度与 12 度例外分别只剩 3 色与 2 色。这个余量也能出现在合法的部分全着色中。将两岸分别编号为 $i,j$，保留低端 $j=0,1$ 的全部关联边待补，以 $(i+j)\bmod 12$ 着其余边，高端顶点均取色 12。对 $i=0$ 的待补边，从 $\{0,\ldots,12\}$ 删除冲突色即可复算上述两个数。带球面嵌入证书的星图另以 $D=12>\Delta(G)$ 调用正式定理。[运行示例与球面实例](../MathPapers/Examples/BKWTheoremNine.lean)

## 第 7 节定理 C、D

期刊第 202 页把定理和猜想分别写了两遍 C、D。下表给出定理的量词。$\Delta$ 是图的实际最大度，平行边分别计数。每格表示每张相应列表至少要有多少种**不同**颜色，原始输入允许有重复项。原文以列表大小等于指定值表述，取子列表即得「至少」的版本。[期刊原文第 202 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) · [Lean 定理](../MathPapers/Combinatorics/BKWSectionSeven.lean)

| 结论 | 适用的有限无自环多重图 | 顶点列表 | 边列表 | 构造依据 |
| --- | --- | --- | --- | --- |
| 定理 C | 二部，$\Delta\ge2$，允许不连通 | $\Delta$ | $\Delta+2$ | 推论 5.1 |
| 定理 C 的统一界 | 同上 | $\Delta+2$ | $\Delta+2$ | 放宽顶点预算 |
| 定理 D 的统一界 | 任意 | $\lfloor3\Delta/2\rfloor+2$ | $\lfloor3\Delta/2\rfloor+2$ | 推论 5.2 |
| 定理 D 的混合界 | 连通，且排除简单完全图与奇圈 | $\Delta$ | $\lfloor3\Delta/2\rfloor+2$ | 推论 5.2 |

### 从块条件得到顶点着色

推论 5.1、5.2 的顶点阶段使用底层简单图。只要一个连通分量中有顶点的不同邻点数小于其列表大小，就满足该分量的条件。否则，各顶点的不同邻点数、计重度数、全图最大度和列表大小都等于 $\Delta$。在这种分量中，从割点的各个分支中取一个避开原附着点的分支，保留分支及割点，再递归到顶点数严格更少的连通诱导子图，直至得到端块。删去唯一可能的附着点会把块的内部与外界分开，因而它确实是极大的块。[端块的构造与极大性](../MathPapers/Combinatorics/BKWEndBlock.lean)

若端块是分量的真子集，附着点在块内损失至少一个邻点，内部点保有全部 $\Delta$ 个邻点。这样的块有两个度数不同的顶点，从而同时排除了完全图块和奇圈块。若端块已是整个分量，C 用二部性排除奇圈，且一个点有至少两个邻点，这两个邻点同在另一侧，故分量不能是完全图。D 在连通图上使用原文的例外条件。由于这时每点的不同邻点数等于其计重度数，端点到邻点的映射在每个星上单射，图本身简单。这一步保留了底图完全但含平行边的输入。[分量及简单性引理](../MathPapers/Combinatorics/BKWSectionSeven.lean)

### 算法、时间与边界

`BKWTotalColoring.solve true G V E` 执行 C 的构造，`solve false G V E` 执行 D 的构造。程序先着色顶点，从每条边的列表剔除两个端点使用的颜色，再调用已有的二部或一般边着色程序。返回两张向量，分别按原顶点和原边编号索引。两种模式都只需端点表和原始列表。Lean 的 `algorithm_time` 同时证明计时程序与着色程序返回值相等，以及顺序字操作模型的上界 $10^6(N+1)^{12}$。这里 $N=|V|+|E|+L_V+L_E$，两个 $L$ 包含重复项。颜色判等、索引按单位成本计，有限表操作按扫描预算计。端块存在性的归纳用于证明输入满足推论的前提，实际程序复用推论的块搜索。[着色实现](../MathPapers/Combinatorics/BKWTotalColoring.lean) · [计时实现](../MathPapers/Combinatorics/BKWTotalTime.lean)

带孤点的四圈检验 C 的非连通输入。两条平行边检验 D 的混合界。把两个各细分一条边的 $K_4$ 在新顶点之间连一条桥，得到十个顶点的三正则图，用三色顶点列表和六色边列表检验 D。各例逐项检查输出颜色属于相应列表、相邻顶点异色、相邻边异色及边与端点异色。$K_4$、五圈、孤点及空图检验 D 的统一界。对 $K_4$ 的相同三色顶点列表和五圈的相同二色顶点列表，Lean 另外证明任意边列表都无法得到全着色。$K_2$ 的相同单色顶点列表也说明定理 C 的混合界需要小度数限制。[运行实例与边界证明](../MathPapers/Examples/BKWSectionSeven.lean)

### 定理 C 后的完全二部图反例

期刊第 202 页在定理 C 和猜想 C 之间指出，完全二部图同时给出两条反例。第一条的量词是「对每个固定常数 $c$，都存在一张图和一组失败的列表」，因而图的最大度可以随 $c$ 变化。第二条说顶点和边各有 $\Delta+1$ 种可选颜色仍可能失败。原文点明了图族和两种列表大小，下面的逐张列表与计数证明是本项目补出的细节。[期刊原文](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) · [Lean 反例](../MathPapers/Combinatorics/BKWTheoremCCounterexamples.lean)

**边列表只有 $\Delta$ 色。** 固定自然数 $c$，令 $p=\max(2c-1,0)$，取 $d=\max\{2,\binom{p}{c}\}$ 和 $G=K_{d,d}$。所有边的列表都取 $B=\{0,\ldots,d-1\}$。另取与 $B$ 不相交的 $p$ 种颜色。在两侧各为每个额外颜色的 $c$ 元子集 $S$ 安排一个顶点，其列表为 $B\cup S$。在 $c=0,1$ 时重复唯一一行，使两侧各有两个顶点。这样每个顶点列表恰有 $d+c$ 种，每个边列表恰有 $d$ 种，实际最大度恰为 $d$。[可执行列表及大小公式](../MathPapers/Combinatorics/BKWCounterPalettes.lean) · [两侧编号、边的唯一性与度数](../MathPapers/Combinatorics/BKWCompleteBipartite.lean)

在任何假定的全着色中，每个顶点的 $d$ 条关联边颜色互异，恰好用尽 $B$，所以每个顶点必须选额外颜色。令 $A$ 为左侧顶点所选额外颜色的集合。如果 $|A|\ge c$，右侧有一张列表的额外部分完全落在 $A$ 中，该顶点必与左侧某个邻点同色。如果 $|A|<c$，额外颜色中至少有 $c$ 种在 $A$ 外，左侧有一个顶点只能选 $A$ 外的颜色，与 $A$ 的定义矛盾。$c=0$ 时顶点没有额外颜色，Lean 的同一论证也覆盖了这个边界。比如 $c=2$ 时可取 $K_{3,3}$，每侧三张顶点列表都是在 $\{0,1,2\}$ 上分别添加 $\{3,4\}$、$\{3,5\}$、$\{4,5\}$。[列表枚举与实例](../MathPapers/Examples/BKWSectionSeven.lean)

**统一的 $\Delta+1$ 色。** 对每个 $d\ge1$，给 $K_{d,d}$ 的所有顶点和边同一张列表 $\{0,\ldots,d\}$。取一个左顶点 $u$，设其颜色为 $z$。每个右顶点与 $u$ 相邻，顶点颜色都异于 $z$。它的 $d$ 条关联边必须用尽除自身颜色以外的全部 $d$ 色，所以恰有一条颜色为 $z$ 的边。这 $d$ 条边的左端点两两不同，因而覆盖全部 $d$ 个左顶点，包括 $u$，与边和端点异色矛盾。特别地，四圈 $K_{2,2}$ 的统一三色列表已经失败。$d=0$ 的空图则满足统一一色可选性。[统一列表证明](../MathPapers/Combinatorics/BKWTheoremCCounterexamples.lean) · [边界实例](../MathPapers/Examples/BKWSectionSeven.lean)

### 原文猜想 C、D

| 1997 年论文的陈述 | 顶点列表 | 边列表 |
| --- | --- | --- |
| 猜想 C，二部多重图 | $\Delta+2$ | $\Delta+1$ |
| 猜想 D，任意多重图，$\Delta\ge4$ | $\lfloor3\Delta/2\rfloor$ | $\lfloor3\Delta/2\rfloor$ |
| 猜想 D 的加强，另加连通且非完全 | $\Delta$ | $\lfloor3\Delta/2\rfloor$ |

两条猜想在独立模块中各有一个 `def … : Prop`，以自然数标签表示有限输入中出现的颜色。目录状态为 `stated_conjecture`，记录其在原论文中的身份。验证器检查两项登记，并在传递依赖中拒绝任何使用这些猜想的定理路线。[猜想声明](../MathPapers/Combinatorics/BKWSectionSevenQuestions.lean) · [审计源码](../scripts/CheckAlonFinalDependencies.lean)

## 猜想 C 的完全二部图特例

对一般二部多重图，顶点 $\Delta+2$、边 $\Delta+1$ 的组合继续登记为猜想。对所有 $K_{2,n}$，本地程序先用定理 3 给边着色，再在剩余列表中给顶点着色，Lean 已验证其输出。后续文献还给出了近均衡完全二部图上逐侧预算的结果。[文献、假设与证明对照](matsuo-zhou-nishizeki-2007.md)

猜想 C 现已在所有 $1\le a<t$ 的简单完全二部图 $K_{a,t}$ 上验证。先在 $K_{t-1,t}$ 上证明逐侧顶点预算 $t+2$ 和 $t$、边预算 $t+1$，再补点并限制着色。$K_{1,2}$ 单独检验。[2026 年预印本引理 8 与补点推论](cgmn-2026-lemma-8.md)

[平衡 K₃,₃ 的任意列表与精确预算](bkw-three-three.md)也已验证。猜想 C 的附加充分条件涵盖[单岸关联边数与邻点数之和](bkw-local-shore.md)，以及[嵌入度数保持矩形的分量](bkw-rectangle-subgraphs.md)。

对猜想 C，支撑森林有可执行的贪心算法和精确的普通及列表全色数。单侧预着色和二部支撑度条件还给出两个充分条件，后者包括任意重数的偶多重圈。[森林](bkw-forest.md) · [单侧预着色](bkw-shore-precolor.md) · [偶多重圈与支撑度](bkw-support-lists.md)

BKW 猜想 C 可归约至底层简单图的 2-核。若核可二分且每个核顶点的度数与不同核邻点数之和至多为 D+2，则完整多项式算法从顶点 D+2 色、边 D+1 色的列表构造全着色，适用于任何全图度数上界 D。[2-核归约及其列表全着色](bkw-core-lift.md)

BKW 猜想 C 的共同边调色板和逐点调色板情形有可执行的顶点优先求解器。任意列表下，还验证了一岸各点至多相接一条高端点边的情形，包括唯一最大度顶点处无平行边的二部多重图。[紧边调色板及唯一最大度顶点](bkw-edge-palette.md)

底层简单图顶点两色可选时，边列表的局部门槛为两个端点度数的最大值，顶点列表只需度数加二。已验证整族偶长 θ 图、2-核回填和完全二部图的两个边界。[两色可选支撑图](ert-two-choosability.md)

在完全二部图 K₄,₄ 上，两岸列表至少分别含四、六个颜色且每条边至少含五个颜色时存在全着色。内核核定总图多项式系数为 +576，并核验两个统一预算的下端反例。[四阶方形的列表全着色](bkw-four-four.md)

[六点以内的简单二部图、逐岸矩形预算与平衡图限制](bkw-small-bipartite.md)

[正则二部图的剩余顶点列表、七组三元组与精确预算](bkw-regular-residual.md)

在完全二部图 K₅,₅ 上，顶点七色、边六色足以作任意列表全着色。两岸预算还可取六、七，对角匹配的边可取五。内核验证循环范数、模五系数四和两个统一预算的下端反例。[五阶方形的列表全着色](bkw-five-five.md)

[素数阶的折叠多项式系数](bkw-prime-folded-coefficient.md)

对任意素数 p，完全二部图的两岸均为 p 点，列表全着色可用顶点 p+2 和边 p+1 的预算。循环轨道的系数同余给出匹配边可减到 p 的加强式。[素数阶完全二部图的列表全着色](bkw-prime-square.md)

[任意部分匹配的素数阶列表预算与三颗星反例](bkw-arbitrary-matching-lists.md)

两岸各六个顶点时，七阶归约拉丁方有符号差 276480 给出图系数 199065600。左岸六色、右岸八色、每条边七色可保证列表全着色。[六阶完全二部图的列表全着色](bkw-six-square.md)

[三色列表二部反例的最小阶与方形图的精确预算](hmt-three-choosability.md)

[二部列表反例阶数递推和具体的 40、304 阶列表](hmt-recurrence.md)

[非对称列表的乘积门槛及八点以内的全着色应用](ack-asymmetric-threshold.md)

[固定调色板的推论 1.1、1.2 与方形图的精确顶点预算](hmt-fixed-palette.md)

[八个顶点以内简单二部图的猜想 C 混合预算、立方体和两份系数证书](bkw-eight-vertices.md)

[任意正阶的整数折叠系数与复合模数边界](bkw-integer-folded-coefficient.md)

[素数阶方图的可执行求解器、输入长度界和分量限制](bkw-prime-solver.md)

[任意实际颜色的素数阶和非方形求解器与参数化费用](bkw-named-lists.md)

[九点以内的混合列表预算、五种缺列型与小核连通分量](bkw-nine-vertices.md)

[十点三正则宿主的混合列表全着色和普通全色数](bkw-ten-cubic-hosts.md)

[任意阶小核分量的原色求解、分量局部预算及多项式成本](bkw-component-solver.md)

[十点三度简单二部图、五宿主分类与核分量推论](bkw-ten-subcubic.md)

[十点高次数简单二部图、四点岸及 ACK 命题 19 的二色阈值](bkw-ten-high-degree.md)

[六阶矩形的分岸列表、分量独立方向与核外逐点预算](bkw-six-core-profile.md)

[十点皇冠图的五色列表全着色](bkw-crown-five.md)

[奇素数阶幂等拉丁方的行列符号和与两次平移归约](bkw-prime-crown-excess.md)

[奇素数阶皇冠图的精确列表全色数](bkw-crown-general.md)

[四点岸、最大度至多四的简单二部图与四乘六的三类构形](bkw-four-shore-degree-four.md)

[皇冠图多项式的精确系数与奇素数整除次数](bkw-crown-exact.md)

[四阶幂等拉丁方分类与立方体图系数核对](bkw-crown-four.md)

[一至五阶皇冠图的统一界与二阶例外](bkw-crown-boundary.md)

[十点简单二部图归约到一个十九边宿主与稠密情形](bkw-ten-five-reduction.md)

[奇素数加一阶皇冠图与拉丁方升阶](bkw-crown-plus.md)

[任意阶的四点岸、列表缺额与度数和阶数的充分条件](bkw-four-width.md)

[素数阶及升一阶皇冠图的系数模素数平方](bkw-crown-residue.md)

[二元列表的一单位缺额精确门槛与十七点全着色应用](ack-binary-deficit.md)

[皇冠图系数与幂等方符号和的素数整除分类](bkw-crown-divisor.md)

[十九边五乘五宿主图的六点差分证书与列表全着色](bkw-host-four.md)

[十点以内全部简单二部图的列表全着色及二核分量推论](bkw-ten-final.md)

[补图完美匹配与正则二部端点表的精确列表界](bkw-crown-host.md)

[皇冠图嵌入的 Hall 障碍与无四圈推论](bkw-crown-hall.md)

[简单支撑 2-核统一列表回填与饱和平行边束判据](bkw-crown-core.md)

[任意无自环多重图两种全色数的 2-核精确公式](bkw-crown-numbers.md)

[十一点以内及任意阶五点岸的最大度至多三情形](bkw-eleven-cubic.md)

[十一点以内最大度五的混合列表预算](bkw-eleven-five.md)

[十一点以内最大度四的十五表等价归约](bkw-eleven-four.md)

[Juvan–Mohar–Škrekovski 引理 3.2 的带半边圈及精确系数](jms-cycle-halfedges.md)

[Juvan–Mohar–Škrekovski 引理 3.3 与任意圈长的单半边预着色](jms-thick-halfedges.md)

[三圈半边两两异色与四圈两组相对半边异色](jms-small-halfedges.md)

[三正则简单图的最短圈、外邻点重合与完整行标](jms-ring.md)

[按共享圈外点数统一最短圈局部列表全着色](jms-pattern.md)

[三正则最短圈的五列表回填与极小差距见证的度下界](jms-paste.md)

[定理 3.1 次三次无环多重图含半边的五列表全着色及紧性](jms-bound.md)

[十一点最大度四的双二度列四表](bkw-eleven-easy.md)

[推论 3.1 的最短圈局部动态规划与扫描时钟](jms-dp.md)

[无立即折返的闭合游走与最短支撑圈搜索](jms-walk.md)

[三类删行后的可执行局部回填与五对象枚举上界](jms-local.md)

[次三次无半边多重图的可执行五列表全着色与整图正确性](jms-run.md)

[含半边的次三次图五列表全着色程序与逐项贪心补色](jms-half.md)

[推论 3.1 次三次图五列表全着色整图扫描时钟与多项式界](jms-time.md)

[十一点最大度四的单二度列六表](bkw-eleven-single.md)

[十一点以内最大度四的混合列表预算](bkw-eleven-high.md)

[十一点以内全部简单二部图的列表全着色及二核分量推论](bkw-eleven-final.md)

[任意可判等颜色的含半边五列表程序与长列表线性预处理](jms-codec.md)

[混合预算下的删点核、逐项保色回填与次三次剩余图判据](bkw-threshold-kernel.md)

[混合预算下的删点核算法、剩余图着色和顺序扫描时间界](bkw-threshold-kernel-run.md)

[支撑二核每分量至多一个分支点的二部多重图](bkw-bouquet.md)

[二部多重图的同岸多中心指定色和半度边界](bkw-hubs.md)

[一岸支撑度至多二的二部多重图与单调投影](bkw-two-bank.md)

[混合核降度判据、稳定图等价归约与反例必要条件](bkw-threshold-kernel-stable.md)

[混合预算下的独立低度集批量回填与交替构形排除](bkw-threshold-kernel-alt.md)

[允许删去侧内部边的混合回填与高阶顶点诱导图判据](bkw-threshold-kernel-general.md)

[边预着色扩张、高度顶点支撑稀疏判据与四点界](bkw-threshold-kernel-vertex.md)

[一岸至多三点的二部多重图、三列饱和与指定边色](bkw-three-bank.md)

[高度支撑的五点分量界与固定边着色延拓的六点障碍](bkw-threshold-kernel-ert.md)

[固定边色延拓的充要条件、正则图等价与三乘三精确边表界](bkw-threshold-kernel-fixed.md)

[最高度顶点的精确余量归约、次三次图等价与四度分量判据](bkw-threshold-kernel-valent.md)

[满度集合外含圈分量的度列表回填与四度局部判据](bkw-threshold-kernel-slack.md)

[同时补齐全部亏度的两份拷贝构造与猜想 C 的三正则归约](bkw-threshold-kernel-double.md)

[四点岸多重图的匹配预着色及 Hall 缺额归约](bkw-four-bank.md)

[次三度二部多重图中相邻双重束的混合表回填](bkw-threshold-kernel-chain.md)

[单个双重束的精确补色障碍和邻点度数归约](bkw-threshold-kernel-corner.md)

[共有外邻点的两个双重束同步补色及进一步归约](bkw-threshold-kernel-fork.md)

[四点岸三难列的横截组、共同色与剩余预算](bkw-four-disjoint.md)

[四点岸三难列且至多两行饱和的多重图](bkw-four-two.md)

[四点岸三难列的非饱和行与列约束](bkw-four-mixed.md)

[双重束的顶点计数、稀疏界及十行以内的混合表全着色](bkw-threshold-kernel-pack.md)

[分离双重束覆盖全部三度点时的全着色及取等排除](bkw-threshold-kernel-tight.md)

[双重束外三度点的分岸回填和十一行以内特例](bkw-threshold-kernel-rest.md)

[八点单束三正则图的保色构造与九点或十三行以内特例](bkw-threshold-kernel-cube.md)

[四点岸三难列含非饱和行的全着色](bkw-three-full.md)

[四点岸三难列与可成批补色的易列](bkw-detach.md)

[四点岸三难列的非空易列数与度数界](bkw-sparse-tail.md)

[指定双边束的预留延拓、十四边界及十点归约](bkw-threshold-kernel-hold.md)

[四点岸每行须至少接触两个难列](bkw-hard-contact.md)

[十点单束的两种局部列表着色引理](bkw-threshold-kernel-theta.md)

[四点岸三难列的公共邻行与九条邻接下界](bkw-contact-star.md)

[十点三正则双边束与十一点以内的混合表宽定理](bkw-threshold-kernel-ten.md)

[三度点的二核、剩余反例密度与十五边界](bkw-threshold-kernel-fifteen.md)

[四点岸三难列的三条公共邻行与十一对邻接下界](bkw-triple-contact.md)

[四点岸三难列的十二对邻接归约](bkw-full-contact.md)
