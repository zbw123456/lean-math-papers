# 两色可选支撑图的 BKW 逐边预算

Erdős、Rubin 和 Taylor 在 1979 年 Arcata 会议论文集的《Choosability in graphs》中证明，三条路长分别为 $2,2,2m$ 的 θ 图在 $m\ge1$ 时对任意两色顶点列表都可着色。会议论文集的年份为 1979，书目另记印行于 1980，预印本年份未核实。作者在印刷页 130–131 证明剥叶和 θ 图的正面结论，第 132 页给出 A. L. Rubin 的完整分类。本批覆盖剥叶等价、整个 θ 图族的正面方向和下列明确的反面边界；一般图分类的必要方向仍属原论文的其他部分。[原文页 130–132](https://www.renyi.hu/~p_erdos/1980-07.pdf#page=6) · [会议书目](https://ftp.gwdg.de/pub/EMIS/classics/Erdos/cit/46905032.htm)

## 长路如何影响端点选色

每个列表选出两个不同颜色，沿路传递允许的端点选择对。相邻列表之间总有一个完美匹配，能使匹配的两色不同。只要路上出现不同的两色集合，就有相邻一步最多禁止一个端点对；前后再接上有完美匹配的关系，仍然最多禁止一个端点对。若长路所有列表相同，偶数条边允许两端选同色。端点列表不同时，三条路各至多排除四个候选对中的一个；端点列表相同时，两条短路总能延拓两个端点同色的选择，而长路至少保留其中一组。Lean 将三条路各自的选择拼回显式简单图，结论对任意颜色类型成立。原文在列表发生变化处分别向两个方向贪心着色，本地证明采用有限关系的复合。[路上允许的端点对](../MathPapers/Combinatorics/ERTPathLists.lean) · [图级定理](../MathPapers/Combinatorics/ERTTheta.lean)

若第三条路长为奇数，给所有点相同两色即可使着色失败：短路迫使两端同色，长路迫使两端异色。在完全二部图上还验证了 $K_{2,t}$ 恰在 $t\le3$ 时顶点两色可选。$t\ge4$ 时，两点一岸用不交的两色表，另一岸有四点分别收到从这两个列表各取一个颜色的四种组合。[θ 图的奇偶边界](../MathPapers/Combinatorics/ERTThetaParity.lean) · [完全二部图阈值与显式坏列表](../MathPapers/Combinatorics/ERTTwoByMany.lean)

## 从顶点列表到逐边全着色

对有限无自环多重图取底层简单图。若支撑图顶点两色可选，给所有顶点同一两色列表即可得到一个二分。用 BKW 定理 3 从每条边 $xy$ 的至少 $\max(d(x),d(y))$ 色中着边，再从每个顶点列表中删去关联边颜色。只要顶点 $v$ 起初有 $d(v)+2$ 色，就至少余下两色，能在支撑图上完成顶点着色。允许平行边具有不同列表；度数按边的重数计算。统一预算因此是顶点 $\Delta+2$、边 $\Delta$。在 $K_{2,3}$ 上，这给出任意顶点五色、边三色的全着色。[BKW 原文定理 3](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=5) · [局部预算的 Lean 接口](../MathPapers/Combinatorics/ERTTotal.lean)

剥去简单支撑度至多一的点后，顶点两色可选性等价于所得 2-核的两色可选性。每个含圈核分量只要能够嵌入一个上述 θ 图的子图，便得到同样的逐边结果；各分量可以选择不同的长路长度。原文的树核心保留最后一个孤点，本项目的 2-核也会剥去该点，两种约定都满足已经证明的限制和回填等价。[核的限制与回填](../MathPapers/Combinatorics/ERTCoreLists.lean) · [机器报告](../reports/verification.json)

## 可运行的两色顶点算法

给定每个点的两个候选颜色，`ERTThetaAlgorithm.solve` 返回两端、两条短路和长路上每个内部点的选色编号。固定终点颜色后，程序沿长路倒推，在每一步为两个可能的起点颜色各保留一条可行后缀。两条短路同样计算，再尝试两个端点选择。Lean 核对返回证书逐边合法，且在偶长情形总会返回。若长路有 $n$ 个内部顶点，程序至多进行 $8n+28$ 次颜色相等比较；该数统计给定二元颜色后的路上比较。固定示例中，长路长四时返回五个内部点的选择，执行 23 次比较；全图统一两色而长路长一时返回无解，执行 26 次。[动态规划](../MathPapers/Combinatorics/ERTPathAlgorithm.lean) · [返回值和比较次数](../MathPapers/Combinatorics/ERTThetaAlgorithm.lean) · [运行实例](../MathPapers/Combinatorics/ERTThetaExamples.lean)
