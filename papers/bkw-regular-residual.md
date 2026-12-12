# 正则二部图中，边列表恰到度数门槛时的顶点预算

对于有限无自环 $d$-正则二部多重图 $G$，下面两个量词陈述等价。

1. 任给每点至少 $d+c$ 色、每边至少 $d$ 色的列表，都有合法全着色。
2. 任给每点至少 $c$ 色的列表，都有合法顶点着色。

二部性保证 BKW 定理 3 能先给任意合法边列表着色。删去各点关联边的颜色，至少还剩 $c$ 色，得到从 2 到 1 的证明。反过来，给所有边同一份 $d$ 色调色板，再给每个顶点的原列表加上这份调色板，原有颜色平移到调色板外。各点的 $d$ 条关联边颜色互异，恰好用尽共同调色板。因此全着色的顶点部分一定能还原成原问题的顶点着色。证明也处理零度、空图和平行边。对固定的顶点、边列表，只要每条边的去重列表都是同一个 $d$ 色调色板，定理还给出删去该调色板前后的逐实例等价。[正则图等价及其两个方向](../MathPapers/Combinatorics/BKWRegularLists.lean) · [BKW §7 的原始混合预算](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19)

## 完全二部图的颜色分割

在 $K_{a,t}$ 上，合法顶点选色等价于存在一个有限颜色集 $A$，使每个左列表至少有一种颜色属于 $A$，而每个右列表至少有一种颜色在 $A$ 外。当两岸使用同一列集合族时，这就是性质 B。Erdős、Rubin 和 Taylor 在 1979 年 Arcata 会议论文集（1980 年印行）第 127–129 页用两份 $(2c-1)$ 元集的全部 $c$ 元子集得到反例。Lean 逐行重复列表，得到每个 $t\ge\max\{2,\binom{2c-1}{c}\}$ 上恰为 $t+c$ 色和 $t$ 色的坏列表。自然数约定 $c=0$ 时 $2c-1=0$。在 $c=2$ 的情况下可以确定完整范围：边列表为 $t$ 色、顶点列表为 $t+2$ 色时，所有列表均可全着色当且仅当 $t\le2$。[ERT 第 127–129 页](https://old.renyi.hu/~p_erdos/1980-07.pdf#page=3) · [两岸分割、填充与反例](../MathPapers/Combinatorics/BKWSquareBadLists.lean)

## 有限划分的计数

Alon 和 Tarsi 的《Colorings and orientations of graphs》发表于 1992 年。作者稿推论 3.4 后给出 $k>1$ 时 $K_{2^{k-1},2^{k-1}}$ 顶点 $k$ 色可选的计算。Lean 对颜色总集 $U$ 的所有子集直接计数。一个至少 $c$ 色的列表在指定岸漏选的坏划分至多有 $2^{|U|-c}$ 个。若左岸至少有两个点，空集同时使所有左列表漏选，把它只算一次即可严格改进朴素并界。因此 $a\ge2$ 且 $a+t\le2^c$ 时，两岸均可从任意 $c$ 色列表选色；平衡图再经正则等价得到边 $t$ 色、顶点 $t+c$ 色的混合结论。[Alon–Tarsi 作者稿第 8 页](https://m.tau.ac.il/~nogaa/PDFS/chrom3.pdf#page=9) · [组合计数与论文等岸特例](../MathPapers/Combinatorics/ATColorPartitions.lean)

## 七组三元组和精确数值

ERT 第 129 页的图在两岸各列出同样的七行，依次为 124、235、346、457、561、672、713。它们是 Fano 平面的七条线。Lean 检查七种颜色的全部 128 个子集，每种分割都产生完全落在某一侧的一行。在 $t\ge7$ 时重复第一行补齐任意岸长，得到边列表 $t$ 色、顶点列表 $t+3$ 色的显式反例。该实例与组合计数一起确定了下表。表中顶点预算是能保证着色的最小统一值，允许每条边选用自己任意的 $t$ 色列表。[原图第 129 页](https://old.renyi.hu/~p_erdos/1980-07.pdf#page=5) · [七行输入与 Lean 证明](../MathPapers/Combinatorics/ERTSevenTriples.lean)

| 平衡图 | 每边列表 | 最小统一顶点预算 |
| --- | ---: | ---: |
| $K_{3,3}$ | 3 | 6 |
| $K_{4,4}$ | 4 | 7 |
| $K_{7,7}$ | 7 | 11 |
| $K_{8,8}$ | 8 | 12 |

Hanson、MacGillivray 和 Toft 于 1996 年在《Choosability of Bipartite Graphs》定理 2 证明，任一顶点三色列表反例至少有 14 个顶点。上表的四项 Lean 证明只用七行反例和有限划分计数。[1996 年论文第 187–189 页](https://combinatorialpress.com/article/ars/Volume%20044/volume-44-paper-14.pdf#page=5) · [机器报告](../reports/verification.json)
