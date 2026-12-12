# 皇冠图嵌入的 Hall 障碍与无四圈推论

给定二部图的两个岸，每岸各有 $d+1$ 个顶点。对左岸子集 $X$ 和右岸子集 $Y$，若所有 $xy$ 均为边，就称 $(X,Y)$ 为完全矩形。`BKWCrownHall.matching_iff` 给出如下等价条件。

- 跨岸非边中存在覆盖两岸的完美匹配。
- 每个完全矩形都满足 $|X|+|Y|\le d+1$。

等价条件只使用两岸大小与邻接关系。进一步假设图简单、最大度等于 $d$，且 $d\le1$、$d$ 为素数、$d+1$ 为素数三者中至少一项成立。满足上述任一等价条件时，`exact_no_large` 和 `mixed_no_large` 通过[皇冠图宿主](bkw-crown-host.md)给出精确列表全色数以及 [BKW，1997 年发表本，第 7 节第 202 页猜想 C](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 特例。统一界为 $d+1$，只有 $d=1$ 时改为三色。不同预算的结论始终取顶点 $d+2$ 色、边 $d+1$ 色。

## Hall 条件

令 $F_x$ 为右岸中与 $x$ 不相邻的顶点集。对任意 $X$，取 $Y$ 为右岸去掉 $\bigcup_{x\in X}F_x$ 后剩下的顶点。这恰是 $X$ 的公共邻点集。因此完全矩形的大小界蕴含 $|X|\le|\bigcup_{x\in X}F_x|$。`outside` 和 `into_hall` 实现这个步骤。`matching` 由 Hall 定理选取不同代表，两岸等势把单射提升为双射。反过来，若有非边匹配 $\sigma$，则 $\sigma(X)$ 与 $Y$ 不交。`no_large` 对这两个集合的大小求和得到必要性。

Hall 定理使用项目固定版本 mathlib 中的 [`Finset.all_card_le_biUnion_card_iff_existsInjective'`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Combinatorics/Hall/Finite.lean)。P. Hall，[On Representatives of Subsets，1935 年，26–30 页](https://doi.org/10.1112/jlms/s1-10.37.26) 此处只核对出版元数据，未核定独立预印本年份。本组证明仅使用有限形式。对 Hall 的调用在新加入的皇冠图应用模块中，未改变 BKW 定理 3 的构造。

## 三个充分条件

若存在过大的完全矩形，则两岸子集均非空。由最大度界，各自至多有 $d$ 点，故各自至少有两点。

1. **共同邻点数。** 若同一岸上任意两个不同顶点共有至多 $\lfloor(d+1)/2\rfloor$ 个邻点，从 $X$ 中任选两个点即得到 $Y$ 的大小界，反过来也成立。两界相加排除过大的矩形。`BKWCrownHallCommon.exact_common` 给出精确统一界。
2. **没有四圈。** `NoFour` 明确排除两个不同顶点有两个不同公共邻点的构形。无自环保证这四个顶点互异。`common_one` 给出共同邻点数至多一的条件，$d=0$ 时另由零度得到零个邻点。`exact_no_four` 和 `mixed_no_four` 给出两种列表结论。
3. **边数少于 $2d$。** `BKWCrownHallSparse.area` 对左岸关联边计数，得到 $|X||Y|$ 不超过边数。若 $|X|=2+a$、$|Y|=2+b$ 且 $|X|+|Y|\ge d+2$，则 $|X||Y|=4+2a+2b+ab\ge2d$。`exact_sparse` 和 `mixed_sparse` 将严格的边数上界转为两种列表结论。

`obstruction_simple` 和 `tight` 核对一个简单图，每岸三点，跨岸只有编号为 0、1 的两点与编号为 3、4 的两点之间的四条边。此时 $d=2$，边数恰为 $2d$，存在四点完全矩形，故跨岸非边没有完美匹配。这个例子说明单凭边数无法把宿主嵌入的充分条件放宽为不超过 $2d$，并未否定该图本身的列表全着色。

上述应用与判据为本地推导，不主张首创。图多项式和拉丁方的文献依据见[奇素数阶](bkw-crown-general.md)和[升一阶](bkw-crown-plus.md)笔记。
