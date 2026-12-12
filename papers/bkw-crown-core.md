# 简单支撑 2-核与统一列表全着色

这里给出与 [Borodin、Kostochka 和 Woodall 1997 年发表本，第 7 节第 202 页猜想 C](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 有关的项目内推论。该文独立预印本年份未核定。猜想 C 讨论二部多重图，顶点列表至少 $\Delta+2$ 色，边列表至少 $\Delta+1$ 色。本页研究顶点和边统一预算，回填本身允许非二部图。结果受核可选性条件限制，猜想 C 仍单独登记。以下判据和例子均为本地推导，不主张文献首创。

## 判据

设 $G$ 为有限无自环多重图，$\Delta$ 按边重数计算，$D\ge\Delta$ 为任意自然数。反复删除在剩余图中相异邻点不超过一个的顶点，得简单支撑的 2-核顶点集。在此顶点集上诱导原多重图 $H$，保留所有原始边行及其平行重数。`BKWCoreTransfer.graph` 实现这个约定。

`BKWCrownCoreTransfer.uniform_iff` 证明，$G$ 可从每项至少 $D+1$ 个不同颜色的列表作全着色，当且仅当以下条件同时成立。

1. $H$ 在同一预算 $D+1$ 下可选。
2. 每对**相邻**顶点 $x,y$ 之间的边数 $\mu(x,y)<D$。

`saturation` 证明条件 2 失败当且仅当某对相邻点间恰有 $D$ 条边且它们占满两个端点各自的全部关联边。这两个点互为唯一邻点，整个边束独立成分。单端度达到上界不构成此障碍。$D>\Delta$ 时该条件自动成立。$D=0$ 时没有相邻对，条件真。若至少有一条边且 $D=\Delta$，`max_iff` 将条件改写为 `¬ MaxBundle G`。零边时不宜这样改写，因为两个孤点之间也有零条边。

## 回填和必要性

`BKWCrownCoreLeaf.vertex_bound` 在恢复叶顶点 $x$ 的最后一步计算已着色冲突项。无存活邻点时没有冲突项。有唯一存活邻点 $y$ 时，冲突项属于 $\{y\}$ 与 $xy$ 边束的不交并，故至多 $1+\mu(x,y)\le D$。恢复 $x$ 前，先按原行号扫描关联边，每步借助 `BKWCoreLeaf.edge_room` 只需避开至多 $D$ 项。`scan_edges`、`add_leaf` 和 `restore_uniform` 沿用 `BKWCoreFill` 的程序和保持性论证，分别核实两个预算。

`solve_uniform` 对任意具有可判定相等性的颜色类型，证明原 `BKWCoreTransfer.solve` 在新条件下成功，并且逐项保持给定核着色。没有增加运行时分支，本批未单独建立新成本界。反向使用 `BKWCoreTransfer.induced_mixed` 限制着色。对饱和边束，取所有列表相同，两个端点与全部平行边两两冲突，至少需要 $D+2$ 色，使用 `BKWForestBundles.bundle_lower`。

## 精确界与例子

`BKWCrownCore.simple_iff` 在简单图且 $D\ge2$ 时消去第二个条件。`exact_core` 对有边多重图，若已知核可从预算 `budget d` 的统一列表全着色，且该预算至多 $\Delta+1$，则列表全色数恰为 $\Delta+1$，有满重边束时为 $\Delta+2$。后一上界在 $D=\Delta+1$ 回填，下界由该束与两端给出。

[皇冠图宿主](bkw-crown-host.md) 的预算在 $d=1$ 时为 3，其余为 $d+1$。`exact_hall` 要求简单二部核两岸各 $d+1$ 点，满足[完全矩形大小条件](bkw-crown-hall.md)。`exact_regular_core` 可改用简单二部 $d$ 正则核和 $2(d+1)$ 个核顶点。两者都要求上述预算限制，以及 $d\le1$、$d$ 为素数、$d+1$ 为素数三者至少一项。简单性只施加于核。

`BKWCrownCoreExamples` 核对反向存储的两条平行边，三色失败、四色成功。增加一条接新顶点的边后，原边束重数仍为二，只有一端度达到三，四色成功。这两个例子的简单支撑 2-核均为空。另对两个孤点核实一色成功。
