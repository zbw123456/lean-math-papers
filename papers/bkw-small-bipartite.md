# 从平衡方形的列表预算到小二部图

Borodin、Kostochka 和 Woodall 在 1997 年论文第 202 页的猜想 C 中给二部多重图各顶点提供至少 $\Delta+2$ 色、各边至少 $\Delta+1$ 色。这里记录由本项目的 $K_{3,3}$ 系数证明、二部图逐边列表着色及 2-核回填推出的特例。在 2026 年 11 月 27 日的 CGMN v1 中，带编号的引理 8 处理近方形 $K_{t-1,t}$。下述几个推论采用本项目的名称。[BKW 原文 §7](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) · [CGMN 引理 8](https://arxiv.org/pdf/2611.37707v1#page=7)

## 完全方形的子图

按分量分别把顶点和边嵌入完全二部图。对已有对象使用原列表，在缺少的顶点和边上分别补一个足以满足该处预算的列表。所有原冲突都对应于同一分量里的冲突，因此限制任意宿主着色可得原图的合法全着色。每个未用位置的预算可以不同，两条边共享端点时，其端点在表中的排列也可以相反。[逐对象限制](../MathPapers/Combinatorics/BKWRectangleRestriction.lean)

若简单二部图每个非平凡分量两岸分别至多三个点，顶点五色、边四色足够。给定实际嵌入时还可保留三行顶点的 $3,4,5$ 色、列顶点五色、对角边三色、其余边四色。对最大度至多三的无自环多重图，只需其简单支撑 2-核的端点表无平行边、可二分且满足相同分量大小条件，核外部分由回填处理。更一般地，任何已经证明的 $K_{t,t}$ 混合预算都可按同一方式限制到分量；将其用于度上界 $t$ 的核回填时，预算为顶点 $t+2$、边 $t+1$。[限制与回填](../MathPapers/Combinatorics/BKWBalancedSubgraphs.lean) · [三阶系数与锐性](bkw-three-three.md)

## 按岸大小和全图阶数给出的判据

设简单二部图的两个岸大小为 $a,b$，阶数为 $n$，最大度为 $D$。若 $2\min(a,b)\le D+1$，顶点给 $D+2$ 色、边给 $D$ 色就足够。先用 BKW 定理 3 给边着色，再给较小一岸的顶点选色。另一岸每个点有至多 $\min(a,b)$ 个邻点；与已着色顶点和关联边发生的冲突总数至多 $2\min(a,b)$。由于最大度不超过较大岸的大小，只检查 $n\le D+\lfloor(D+1)/2\rfloor$ 也足以使用这项结论。[计数与列表着色](../MathPapers/Combinatorics/BKWBalancedOrder.lean)

**所有至多六个顶点的简单二部图都满足猜想 C 的预算。** 当 $D\le2$ 时可直接着色。当 $D\ge3$ 时，若上面的岸大小判据不成立，则两岸都至少三点，由 $n\le6$ 得到恰为三加三。这时利用 $K_{3,3}$ 证书。六点的 $K_{3,3}$ 已有顶点五色、边三色的反例，所以把六点结论中的边预算统一改为 $D$ 会失败。[六点定理](../MathPapers/Combinatorics/BKWBalancedOrder.lean) · [锐性证书](../MathPapers/Combinatorics/BKWThreeThree.lean)

## 更细的矩形列表和可运行算法

对任意二部分割，给每条边 $xy$ 至少 $\max(d(x),d(y))$ 色。先选顶点颜色的一岸，其每个点 $x$ 只需 $d(x)+1$ 色；另一岸的点 $y$ 只需 $d(y)+1+|N(y)|$ 色。度数计算边的重数，邻点数计算不同顶点。Lean 对任意带可判定相等的颜色类型证明，原有的边优先求解器在这些输入下返回满足所有顶点、边及关联约束的着色。[算法与局部预算](../MathPapers/Combinatorics/BKWThinRectangles.lean)

在 $K_{a,t}$ 上相应的三项预算为左岸顶点 $t+1$、右岸顶点 $2a+1$、边 $\max(t,a)$。特别地，当 $a\le t$ 且 $2a\le t+1$ 时，统一顶点预算 $t+2$、边预算 $t$ 已足够。实例核验了 $K_{3,5}$ 的两岸六色及七色、边五色，空图、反向端点，以及从 $K_{3,3}$ 删一条边后再添一片叶的七点图。[Lean 实例](../MathPapers/Combinatorics/BKWBalancedExamples.lean) · [机器报告](../reports/verification.json)
