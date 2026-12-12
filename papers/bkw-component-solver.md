# 从九点分量着色到任意阶的可执行算法

Borodin、Kostochka 和 Woodall 在 1997 年论文第 7 节第 202 页提出猜想 C。二部图最大度为 Δ 时，每个顶点的列表有至少 Δ+2 个不同颜色、每条边的列表有至少 Δ+1 个不同颜色，能否总作列表全着色？这里给出一类任意阶简单二部图的可执行算法。只要求反复剥去至多有一个邻点的顶点后，剩余每个连通分量至多有九个顶点。九点上界作用在每个分量，分量数与剥去的顶点数均可任意增加。该算法是项目从已验证的九点特例所作的推导。[原论文第 7 节](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) · [九点情形](bkw-nine-vertices.md)

## 分量上的原色着色

对每个顶点求其连通分量，取该分量编号最小的顶点作代表。只在代表处运行一次局部搜索，取回带原始标签的顶点色和边色。每条边按其第一端点归入分量。相邻顶点、相交的两条边、边和它的端点均归入同一分量，所以可以把局部结果直接写回原来的编号。颜色类型只需支持可判定的相等性，输入列表可以有重复项。直接求解全图分量时，只需满足分量自身的最大度加二或加一的预算。[数据表和求解器](../MathPapers/Combinatorics/BKWComponentTables.lean) · [着色正确性](../MathPapers/Combinatorics/BKWComponentSearch.lean)

若只有 2-核的小分量满足九点条件，先对核求解，再按剥除的反序逐点、逐边扩展。这个接口使用原图的最大度预算。它允许空核和孤立点。验算涵盖空颜色类型上的空图、具有重复字符串标签的一条边和一个孤立点，以及孤立点的列表为空时求解器返回失败。[核的着色与恢复](../MathPapers/Combinatorics/BKWComponentCore.lean) · [可执行边界例](../MathPapers/Combinatorics/BKWComponentExamples.lean)

## 成本

设顶点数、边数、原始列表条目总数分别为 n、m、L，重复条目也计入 L。一个至多九点的简单二部图至多有二十条边，局部搜索最多处理 29 个对象，保留的不同颜色数至多为 10。令 C 是项目逐列表搜索的固定成本函数在对象数 0 至 29、宽度 0 至 10 上的最大值。因为每个原列表恰归于一个分量，全部代表的局部搜索计费总和至多 nC+13L。C 可以很大，且独立于 n、m、L。[不重复计入列表的证明](../MathPapers/Combinatorics/BKWComponentWork.lean) · [局部成本的求和](../MathPapers/Combinatorics/BKWComponentBound.lean)

在项目的有限表扫描模型中，颜色相等测试和访问给定索引按单位计费。计入连通分量搜索、顶点与边重编号、回填和解码，直接按分量着色的上界是 600000(n+m+1)⁹+nC+13L。对于先计算 2-核再恢复叶点的程序，令 q=n+m+L+1，其上界为 2000000(q+1)¹⁰+300000(q+1)⁸+600000(q+1)⁹+qC+13q+3。两个上界都允许原图阶数增长。Lean 证明带计费程序返回的着色等于对应未计费程序的结果。[分量求解计费](../MathPapers/Combinatorics/BKWComponentClock.lean) · [核与叶点恢复计费](../MathPapers/Combinatorics/BKWComponentCoreClock.lean)
