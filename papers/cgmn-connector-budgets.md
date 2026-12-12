# 替换图的连接边选色与内部边列表

CGMN 的 2026 年预印本 v1，第 4 节命题 7 在 t≥3 时先着连接边，再按块次序延伸，将每个对象的 t+2 色列表用于替换图 Rₜ(G) 的列表全着色。这里分开计数内部边与连接边的预算。底图可以是无自环的有限 t 正则多重图，关联端口有给定编号。以下条件是项目通过矩形短列表计数得到的推论。[原文命题 7](https://arxiv.org/html/2611.37707v1#S4) · [矩形短列表的总数条件](cgmn-short-density.md)

**固定连接边色。** 每个顶点至少有 t+2 色，每条内部边至少有 t+1 色。对于端口 p 和预选连接边色 c，记 w(p,c) 为该终端列中列表恰有 t+1 色且含 c 的内部边数。其他内部列表删去 c 后仍有至少 t+1 色。每个替换块删除连接边色之后，恰有 Σⱼw((x,j),cⱼ) 条内部边降到 t 色。只要这个和小于 t，就可以在保持所有给定连接边色的前提下完成全着色。[准确的删除计数](../MathPapers/Combinatorics/CGMNConnectorLoss.lean) · [固定连接边的延伸](../MathPapers/Combinatorics/CGMNConnectorBudget.lean)

**选择连接边色。** 对连接边的任意有向端口 p，若能从该边的列表选到某色使本端损失为 0、对端至多为 1，便可同时完成这些局部选择。最小度至少为二时，每个底图顶点可以分得一条关联边且彼此不同。证明对任意顶点集数关联次数，用握手等式和 Hall 定理。令每个顶点所分得的那条边在该端损失为零，其余端口损失至多为一，得到每块总损失至多 t−1。[为顶点分配关联边](../MathPapers/Combinatorics/CGMNAssignedConnectors.lean) · [两端选择](../MathPapers/Combinatorics/CGMNConnectorChoice.lean)

给定连接边列表 P。对每一端 p，令 W(p) 为 P 中所有颜色的 w(p,c) 之和。只要每个方向都满足 W(p)+⌊W(p′)/2⌋<|P|，便存在所需的连接边色。第一端排除的颜色至多 W(p) 个，另一端损失至少为二的颜色至多 ⌊W(p′)/2⌋ 个。由于该列有 t−1 条内部边，能够贡献损失的每个列表恰好有 t+1 个颜色，所以 W(p)≤M=(t−1)(t+1)。因此每个连接边列表有至少 M+⌊M/2⌋+1 色总是足够，例如三正则情形为 13 色。这个与调色板交叠无关的上界允许所有内部边只用 t+1 色。对于实际交叠较小的列表，可以直接使用前述条件。[计数与统一充分界](../MathPapers/Combinatorics/CGMNConnectorMass.lean)

`CGMNConnectorAlgorithm.paint` 接收可计算的顶点、边编号以及原始颜色列表。顶点要求 t+2 色，内部边 t+1 色，连接边使用上述统一充分界。`correct` 证明实际执行可返回合法着色，`cost` 在端点表尺寸固定时对原始列表总长度给出线性查询成本，图规模变化时保留搜索的指数参数项。底图为空时相应的列表条件为空。[按对象设置预算的求解器](../MathPapers/Combinatorics/BKWLocalBudgetSearch.lean) · [替换图的可执行编号](../MathPapers/Combinatorics/CGMNConnectorAlgorithm.lean)
