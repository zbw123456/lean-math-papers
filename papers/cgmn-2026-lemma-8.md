# 完全二部图的三种列表预算与 BKW 猜想 C

对每个整数 $t\ge3$，给简单完全二部图 $K_{t-1,t}$ 的每个对象单独指定一个有限列表。Cames van Batenburg、Goedgebeur、Mazzuoccolo 和 Negrini 的引理 8 保证存在合法全着色，所需不同颜色数如下。[预印本 v1，第 6 页](https://arxiv.org/pdf/2611.37707v1#page=6)

| 对象 | 最少不同颜色数 |
| --- | ---: |
| 较小侧的每个顶点 | $t+2$ |
| 较大侧的每个顶点 | $t$ |
| 每条边 | $t+1$ |

Lean 的 `lemma_8_total` 给出仓库标准多重图表示下的结论。它同时检验取色属于各自列表、相邻顶点异色、同端点的不同边异色，以及每条边与两端异色。`conjecture_C_rectangular` 进一步验证了每个 $1\le a<t$ 的简单 $K_{a,t}$ 都满足 BKW 猜想 C 的混合预算。[引理与推论源码](../MathPapers/Combinatorics/CGMNLemmaEight.lean) · [BKW 原文第 202 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19)

## 文献与编码

主文 *Counterexamples to the List Total Colouring Conjecture from any regular graph* 的预印本 v1 发布于 2026-11-27，本次登记的出版年份留空。已核对正文第 6–9 页的引理 8、推论 11、命题 12 及其证明。文中引用 Jeannette C. M. Janssen 的 *The Dinitz problem solved for rectangles*，其预印本和期刊版年份均为 1993，期刊版载于 *Bulletin of the American Mathematical Society* 29(2), 243–249。已核对 Janssen 预印本第 4–5 页引理 2.4 的出度公式、循环拉丁矩形与唯一性归纳。[2026 年预印本](https://arxiv.org/abs/2611.37707v1) · [Janssen 预印本](https://arxiv.org/pdf/math/9310232#page=4) · [1993 年期刊版](https://doi.org/10.1090/S0273-0979-1993-00430-0)

令 $r=t-1$。预印本把原图的每条边也作为全图中的一个顶点 $e_{ij}$，另加 $r$ 个辅助顶点 $u_i$。每个行团含 $a_i,u_i$ 和同一行的边，每个列团含 $b_j$ 和同一列的边，每对 $a_i,b_j$ 组成一个二元团。一个团的传递定向由各点的局部出度唯一决定。Lean 中这些出度组成从团内位置到 $0,\ldots,k-1$ 的双射，其中 $k$ 为团大小。在每个团内独立置换这些值即可表示其余可能的线性次序。[原文团分解，第 7 页](https://arxiv.org/pdf/2611.37707v1#page=7) · [索引、出度和双射](../MathPapers/Combinatorics/CGMNRankProfile.lean)

## 系数与唯一性

对每个团构造一个 Vandermonde 行列式，每一列对应一个顶点。若两个团内顶点同色，代入后两列相同，行列式为零。所有行列式的乘积按排列展开后，每一项的指数记录每个顶点在各团内的出度之和，系数为排列符号的乘积。给定总出度只有一个排列组时，对应系数非零。本地证明以行列式展开实现原文推论 11 所用的消去，并调用组合零点定理在逐点列表网格中找到非零取值。[行列式与网格证明](../MathPapers/Combinatorics/CliqueRankPolynomial.lean)

命题 12 给出的总出度在行团内强制 $a_i$ 排第一、$u_i$ 排第二。于是每个跨岸二元团都从 $b_j$ 指向 $a_i$，每个列团中的 $b_j$ 排在最后。剩余部分恰是 Janssen 引理 2.4 的近方形矩形。下面的平方和论证给出该特例的本地证明。[原文命题 12](https://arxiv.org/pdf/2611.37707v1#page=8) · [强制次序与目标系数](../MathPapers/Combinatorics/CGMNUniqueOrder.lean)

使用从零开始的 $0\le i<r$、$0\le j<t$。令 $R_{ij}=(i+j)\bmod t$。当 $j>0$ 且 $i+j<t$ 时置 $H_{ij}=1$，其余置零。取列团出度 $C_{ij}=r+H_{ij}-R_{ij}$。于是边顶点总出度为 $r+H_{ij}$，正好对应原文两档。对任意另一组满足同样总出度的行、列出度 $R',C'$，令 $d=R'-R=C-C'$。每行、每列中的出度是原集合的排列，故 $d$ 各行和、各列和均为零，行、列出度的平方和也分别保持。[循环出度和平方和恒等式](../MathPapers/Combinatorics/JanssenRectangle.lean)

循环公式给出 $rR_{ij}+tC_{ij}=t(r+\mathbf{1}_{j\ne0})-j-i$。右侧分成仅依赖列与仅依赖行的两项，因此 $\sum_{ij}(rR_{ij}+tC_{ij})d_{ij}=0$。把行平方和之差乘以 $r$、列平方和之差乘以 $t$，再作差并展开，即得 $\sum_{ij}d_{ij}^2=0$。这逐格确定所有出度。在代码采用的行列式次序下，唯一排列组是恒等排列组，目标系数恰为 $+1$。此处复用 Janssen 的循环出度，给出了近方形情形的代数证明。[唯一性与系数 1](../MathPapers/Combinatorics/CGMNUniqueOrder.lean)

为每个 $u_i$ 加上任意足额列表即可。Lean 取 $0,\ldots,t$，共 $t+1$ 色。Lean 接口以自然数作为颜色标签，以去重后的基数计算门槛。对于其他名称的颜色，所有输入列表的并集有限，逐色一一编号后，列表基数和所有异色条件均保持。证明将标签单射到整数上使用网格定理，再取回原标签并去掉所有 $u_i$。所得结论是任意逐对象列表的存在性定理。[从扩充图回到原图](../MathPapers/Combinatorics/CGMNLemmaEight.lean)

## 补点与边界

给 $K_{a,t}$ 的较小侧补入 $t-1-a$ 个顶点及其到较大侧的全部边。旧对象沿索引嵌入逐项保留原列表，新顶点取 $t+2$ 色，新边取 $t+1$ 色。把扩充图的着色限制回旧顶点和旧边，保留所有列表成员条件和冲突条件。这个论证仍容许较大侧只有 $t$ 色。由于 $a\ge1$ 且 $a<t$，原图最大度恰为 $t$，BKW 所规定的较大侧 $t+2$ 色满足上述 $t$ 色门槛，遂得猜想 C 的这一特例。[补点与限制](../MathPapers/Combinatorics/CompleteTotalLists.lean) · [推论接口](../MathPapers/Combinatorics/CGMNLemmaEight.lean)

当 $a=t-1$ 时无需新增顶点。$1\le a<t<3$ 唯一可能是 $K_{1,2}$，此时使用同一个已证的行列式构造在一行两列上的结果。实例检查了 $t=3$ 的三种精确列表基数（含重复标签）、$t=4$ 的循环出度，以及需要补入两行的 $K_{3,6}$。[边界实例](../MathPapers/Examples/CGMNLemmaEight.lean)

## 复核

在仓库根目录运行 `bash scripts/lake.sh build MathPapers.Examples.CGMNLemmaEight` 可检查特例和边界，`python3 scripts/verify.py` 会重做全项目的公理、依赖和拒绝对照审计。17 个新增依赖入口检查行列式、网格定理、循环唯一性、引理 8、原图全着色以及补点与限制。18 项新增拒绝对照包括把旧的两行特例包装起来替代一般矩形的测试。BKW 猜想 C 的一般二部多重图陈述继续单独登记。[审计源码](../scripts/CheckAlonFinalDependencies.lean) · [机器报告](../reports/verification.json)

把引理 8 用于正则图替换构造时，先给连接边取色，再依次处理各块，得到命题 7 的全图列表上界。[构造与逐块扩展](cgmn-2026-replacement.md)

在由边不相交的团组成的图上，给定全图出度，非分团传递的偶方向与奇方向可以逐一配对。唯一分团传递方向使两种计数恰差一，从而由 Alon–Tarsi 定理得到列表着色。[实际方向的奇偶抵消](cgmn-2026-orientation-parity.md)

[方形图的 Hall 扩展与逐格预算](cgmn-2026-square-extension.md)

[由推论 11 与命题 12 直接推出引理 8](cgmn-2026-augmented-directions.md)

[矩形图的三角边列表、逐行短边与可执行列选择](cgmn-triangular-lists.md)

[部分替换图的外部着色延伸、列表上界与精确色数](cgmn-partial-upper.md)

[矩形上任意 t−1 个短列表与全长列的密度条件](cgmn-short-density.md)

[替换图上连接边的损失计数、关联边分配与局部预算求解](cgmn-connector-budgets.md)

[CGMN 差距二问题的 2-核归约与最小阶见证条件](bkw-crown-witness.md)

[无跨边分割的全色数公式与最小阶见证的连通性](bkw-crown-split.md)

[差距二极小见证的单边回填与度和限制](bkw-crown-edge.md)

[全冲突图删项连通性、列表界与极小见证逐点度下界](bkw-crown-brooks.md)

[平行边重数修正与等号分支的单边结构](bkw-crown-multi.md)

[局部团的 Hall 补色与极小见证的逐边重数上界](bkw-crown-bundle.md)
