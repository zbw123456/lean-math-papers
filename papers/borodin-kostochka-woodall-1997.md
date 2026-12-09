# Borodin–Kostochka–Woodall 定理 3 的二部多重图列表边着色算法

对于有限二部多重图，令 $D(e)=\max(d(u),d(v))$，其中 $e=uv$。给定 $t\geq 0$，只要每条边的列表含至少 $tD(e)$ 个不同颜色，`BKWMultiple.solve G L t` 就为每条边返回恰好 $t$ 个互异的表内颜色。共享端点的不同边所得颜色集不交。端点由左右两张向量表给出，平行边分别计入度数，孤立顶点可以省略。[多重着色源码](../MathPapers/Combinatorics/BKWMultiple.lean) · [单色需求接口](../MathPapers/Combinatorics/BKWTheoremThree.lean)

## 原文与 Lean 的对应

O. V. Borodin、A. V. Kostochka、D. R. Woodall 的 *List Edge and List Total Colourings of Multigraphs* 发表于 1997 年的 *Journal of Combinatorial Theory, Series B* 71 卷，第 184–204 页。期刊首页记载 1996 年 6 月 5 日收稿，预印本年份未核实。此次查阅期刊正文第 187–190 页。第 187 页给出逐边需求定理及其统一需求推论，第 188–189 页用局部度数秩证明定理 3 的两种结论。[期刊正文](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=4)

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
