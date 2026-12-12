# 从团定向推论到增广全图的列表着色

Cames van Batenburg、Goedgebeur、Mazzuoccolo、Negrini 在 2026 年 11 月 27 日发布的 v1 预印本第 7–9 页，用推论 11 与命题 12 证明引理 8。本次形式化把此前分别验证的出度奇偶计数与矩形秩公式接到同一份图定向证明上。[预印本第 7 页](https://arxiv.org/pdf/2611.37707v1#page=7) · [团定向的奇偶计数](cgmn-2026-orientation-parity.md) · [原有的系数证明](cgmn-2026-lemma-8.md)

## 逐条边的团分解

记 $t=r+1$。增广全图的顶点为小岸的 $a_i$、大岸的 $b_j$、边对象 $e_{ij}$ 和辅助点 $u_i$。每个行团含 $a_i,u_i$ 和同一行的全部边对象，每个列团含 $b_j$ 和该列的全部边对象；另有二点团 $\{a_i,b_j\}$。给定两个不同的同团点，Lean 从它们的标签找回共同团，因此全图的每条边在团分解中只出现一次。形式化将每条团边的一对局部编号同原图无序边集逐项对应。[局部编号与无序边双射](../MathPapers/Combinatorics/CGMNCliqueRankTransport.lean) · [增广图的各团](../MathPapers/Combinatorics/CGMNAugmentedDirections.lean)

## 命题 12 和引理 8

团内传递定向由局部秩的排列给出：弧从较大秩指向较小秩。局部出度恰等于秩，顶点在全部所属团中的局部出度相加是其全图出度。Lean 证明了每个团内传递定向都能从这样的排列得到。由此，矩形秩公式的唯一性变成指定全图出度的实际定向唯一性。[矩形秩的唯一性](../MathPapers/Combinatorics/CGMNUniqueOrder.lean)

采用从零开始的行列编号，$a_i,u_i,b_j$ 的出度分别为 $t+1,t,t-1$。当 $0<j$ 且 $i+j<t$ 时 $e_{ij}$ 的出度为 $t$，其余格为 $t-1$。推论 11 因而允许每个顶点的列表比对应出度至少多一种颜色。给辅助点加上 $t+1$ 种颜色，再限制到原图，得到引理 8 在 $t\ge3$ 时的三项预算：小岸顶点 $t+2$、大岸顶点 $t$、边 $t+1$。保留逐格出度时，低出度格的边还允许仅 $t$ 种颜色。[原文命题 12](https://arxiv.org/pdf/2611.37707v1#page=8) · [完整定向与着色接口](../MathPapers/Combinatorics/CGMNAugmentedDirections.lean)

在 $K_{2,3}$ 上，Lean 分别检查相邻两格的出度 $2$ 和 $3$，并为六个可能长度不同的边列表构造存在性实例。另一个实例令 $t=1$；剩下的一个顶点可从任意单元素列表着色。整仓命令为 `python3 scripts/verify.py`。依赖审计从最终引理逐层检查推论 11、奇偶计数、秩唯一性、无序边双射和限制着色。[实例](../MathPapers/Examples/CGMNAugmentedDirections.lean) · [验证报告](../reports/verification.json)
