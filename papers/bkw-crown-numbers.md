# 从简单支撑 2-核算出两种全色数

沿用[统一列表回填](bkw-crown-core.md)对无自环多重图 $G$ 及其核 $H$ 的约定。剥离时按不同邻点计数，诱导时保留每条平行边。普通全色数 $T$ 和列表全色数 $L$ 分别采用项目 `CGMNColorGap.totalNumber` 与 `totalListNumber`。列表预算按不同颜色计。以下为本地推导，不主张文献首创。

## 共用下界和两条公式

`BKWForestSharp.number` 的定义适用于任何端点表。记此值为 $b(G)$。

- 无顶点时取零，有顶点但无边时取一。
- 有边时若存在两个不同顶点，其间恰有 $\Delta(G)$ 条平行边，取 $\Delta(G)+2$。此时该边束占满两端全部度数。
- 其余有边图取 $\Delta(G)+1$。

`BKWCrownNumbers.ordinary_formula` 和 `list_formula` 给出

$$T(G)=\max\{b(G),T(H)\},\qquad L(G)=\max\{b(G),L(H)\}.$$

无需已知核色数的精确值，也无需假设图二部或简单。`BKWCrownNumbersThreshold.ordinary_iff` 与 `list_iff` 对任意自然数 $k$ 直接给出可行性等价式。左侧是原图预算 $k$ 可行，右侧是 $b(G)\le k$ 且核预算 $k$ 可行。两侧使用同一 $k$。

普通着色使用统一的初始区间调色板。`palette_restrict` 证明诱导限制不改变调色板，`ordinary_induced` 限制合法着色，`ordinary_lift` 对该调色板调用回填程序。列表方向则使用任意核列表向原图的扩张和任意列表下的回填。两条下界都用星或平行边束产生的冲突团。`cap_room` 把 $b(G)\le k$ 转成回填条件，单独处理无边图。若无顶点则也无边，直接使用空着色。

`finite_budget` 以逐项贪心和 $|V|+|E|$ 色证明存在可行预算，`list_min` 与 `ordinary_min` 由自然数集下确界给出达到最小值的证明。这里仅复用前述两个参数的定义，专项审计排除原有 `CGMNColorGap.parameters`、`edge_feasible` 和森林专用 `BKWForestSharp.exact_numbers`。普通与列表两条回填路径各自检查。

## 差距与边界

`gap` 和 `gap_le` 使用自然数截断减法给出

$$L(G)-T(G)=L(H)-\max\{b(G),T(H)\}\le L(H)-T(H).$$

`equal_iff` 还给出原图两色数相等的充要条件，即核的两色数已相等，或 $L(H)\le b(G)$。`empty_core` 推出空核图的两色数均为 $b(G)$。`BKWCrownNumbersExamples` 依次核对零顶点、两孤点、两平行边及增加一条叶边的情形，两种色数分别同为 0、1、4、4。

## 文献范围

[BKW，1997 年发表本，第 7 节第 202 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 猜想 C 使用二部多重图及顶点、边两种预算。本文仅涉及统一预算及普通着色，未核定该文独立预印本年份。差距问题沿用项目[已核对的 CGMN 文献笔记](cgmn-color-gap.md)与其所引 2026 年预印本 v1 第 5 节第 10 页，期刊发表情况未核实。本批没有据此假定任何差距上界，也没有判定是否存在差距达到二的图。
