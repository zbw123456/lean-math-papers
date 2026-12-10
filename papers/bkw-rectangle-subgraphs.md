# BKW 猜想 C 在部分完全二部图及其不交并上的局部推论

设有限无自环简单二部图的最大度为 $D$。当 $D\ge3$ 时，若每个含边连通分量的两岸可分别安排至多 $D-1$ 和 $D$ 个顶点，则顶点各有 $D+2$ 种不同颜色、边各有 $D+1$ 种不同颜色就能全着色。各分量可以独立交换两岸，孤立顶点可以任意多个。该结论是从已形式化的完全二部图结果推出的本地推论。BKW 在 1997 年论文第 202 页提出了适用于所有二部多重图的猜想 C。[BKW 原文](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19)

## 查阅的原文

Matsuo、Zhou 和 Nishizeki 的期刊论文发表于 2007 年，预印本年份未核实。作者在第 907 页规定简单串并联图和闭邻域度数，在第 908 页定理 1 的式 (1)、(2) 要求顶点 $v$ 的列表至少有 $2+\max_{x\in N[v]}d(x)$ 色，边 $uv$ 至少有 $1+\max(d(u),d(v))$ 色。因此，BKW 猜想给定的统一顶点、边预算在简单串并联图上足以满足该定理。其第 4 节给出了这些局部假设下的线性时间算法。本批的 Lean 结果采用下述矩形补全证明；串并联图的定理 1 及其算法只在此作原文对照。[作者提供的期刊正文](https://www.ecei.tohoku.ac.jp/alg/nishizeki/sub/j/DVD/PDF_J/J169.pdf#page=2) · [期刊记录](https://doi.org/10.1093/ietfec/e90-a.5.907)

Cames van Batenburg、Goedgebeur、Mazzuoccolo 和 Negrini 的 2026 年预印本 v1，第 6 页引理 8，针对 $t\ge3$ 的 $K_{t-1,t}$ 给出行顶点 $t+2$ 色、列顶点 $t$ 色、边 $t+1$ 色的结论。这里采用仓库已经形式化的补行推论，将规模扩展到 $1\le a<t$ 的 $K_{a,t}$。预印本首发于 2026-11-27；所查来源为 v1 正文。[引理 8 原文](https://arxiv.org/pdf/2611.37707v1#page=6) · [已验证的补行推论](../MathPapers/Combinatorics/CGMNLemmaEight.lean)

## 证明与适用范围

1. 给每一组顶点分配独立的矩形。按各岸顶点在有序表中的位置给顶点编号。边的无序端点对确定唯一的行列位置；无重边使不同的原图边占用不同位置。边的存储顺序可以颠倒。
2. 原图顶点和边保留自己的列表，空位置填入足额列表。逐个矩形应用补行推论，再将全着色限制回所有已占用的位置。按具体嵌入陈述的 `pullback_lists` 仍容许列顶点只有 $t$ 色。
3. 在主推论中取 $t=D$，用 $K_{D-1,D}$ 作为每个分量的宿主。相邻顶点属于同一实际连通分量，独立限制各宿主后可逐分量合并。若某顶点没有关联边，它的连通分量恰是一个单点。
4. 当 $D\le2$ 时，二部多重图本身已经足够。先用 BKW 定理 3 从每边 $D$ 色中着边，删去顶点列表中关联边使用的颜色，每点仍至少有两色。现有的二部最大度二顶点列表着色引理给出余图着色，再合并顶点和边。因此此边界也包含空图、匹配、偶圈及允许重边的图。

删除某些边后，子图的实际最大度可能下降。固定嵌入一个 $K_{a,t}$ 保证的是顶点 $t+2$ 色、边 $t+1$ 色。主推论重新使用子图的实际 $D$ 检查两个岸的规模后才报告 $D+2,D+1$。对 $D\ge3$ 的方形大分量，必须同样核查较小岸能否放入 $D-1$ 行。

## 边界实例与审计

- 从 $K_{3,4}$ 删除一条边并反向记录另一条边，最大度仍为 4，得到顶点 6 色、边 5 色的保证。若删除指定的三边匹配，最大度降为 3，而原进行补全所需的右岸仍有 4 个顶点。
- 由一个缺边的 $K_{2,3}$、一个二叶星和一个孤立顶点组成的九点例子共有 6 个列顶点。各分量使用独立矩形后仍有最大度 3 的混合列表保证。
- 受检声明的传递依赖要求到达稀疏边定位、原列表保持、色冲突检查、引理 8 的补行推论、连通分量合并及小度数分支。证明没有增加公理。此处形式化的是数学存在性，矩形步骤继承引理 8 的非计算性存在证明。

对应入口是 `BKWRectangleRestriction.pullback_lists`、`BKWRectangleSubgraphs.rectangles`、`BKWRectangleComponents.componentwise` 和 `BKWRectangleComponents.single_rectangle`。[矩形限制](../MathPapers/Combinatorics/BKWRectangleRestriction.lean) · [顶点与边编号](../MathPapers/Combinatorics/BKWRectangleSubgraphs.lean) · [分量结论与边界](../MathPapers/Combinatorics/BKWRectangleComponents.lean)
