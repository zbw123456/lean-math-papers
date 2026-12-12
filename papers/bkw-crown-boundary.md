# 一至五阶皇冠图的统一界与二阶例外

令 $H_p=K_{p,p}-M$，其中 $M$ 是一组完美匹配，$p$ 为每岸顶点数。`BKWCrownBoundary.small` 汇总前五个正阶的精确列表全色数。`small_conjecture_C` 在五种情形下均保留顶点至少 $\Delta+2$ 色、边至少 $\Delta+1$ 色的不同列表条件。

| 每岸顶点数 $p$ | 图 | 最大度 | 精确列表全色数 |
| --- | --- | ---: | ---: |
| 1 | 两个孤立点 | 0 | 1 |
| 2 | 两条不相交的边 | 1 | 3 |
| 3 | 六圈 | 2 | 3 |
| 4 | 立方体图 | 3 | 4 |
| 5 | 十点皇冠图 | 4 | 5 |

## 小阶的两种现象

- 一阶只有一张幂等拉丁方，两条置换都是恒等置换。`excess_one` 得到符号和 1，`coefficient_one` 得到系数 1。即使没有边，给两个顶点空列表也无法选色。`one` 将[皇冠图的符号和判据](bkw-crown-general.md)给出的上界与森林下界结合起来。
- 二阶的非对角位置既不能取行号，也不能取列号，两种符号均被排除。`empty_two`、`excess_two` 与 `coefficient_two` 分别给出不存在幂等方、符号和为零、系数为零。系数消失本身不能证明不可着色。这里另由 `two` 与 `no_two` 证明两色不足，因为一条边及两个端点需要三种不同颜色。
- `forest` 证明这两种图均为森林。若存在圈，则起点的后继和前驱是两个不同的邻点，与最大度至多一矛盾。该证明使用 mathlib 的 `SimpleGraph.Walk.IsCycle.snd_ne_penultimate`。`BKWForestSharp.exact_numbers` 给出最优统一界，`BKWForestColoring.forest_conjecture_C` 还允许二阶时边的列表只有两色而顶点有三色。

## 与既有结果的关系

三、五阶用[奇素数阶一般定理](bkw-crown-general.md)，四阶用[两张幂等拉丁方的完整分类](bkw-crown-four.md)。指数及符号约定见[精确系数公式](bkw-crown-exact.md)。源码沿用参数 $p=n+1$，所以统一界表达式中需要检查的例外为 $n=1$。

[BKW，1997 年发表本，第 7 节第 202 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 提出一般二部多重图猜想 C。MacKeigan 和 Janssen [2020 年发表本第 69–70 页](https://cdm.ucalgary.ca/article/download/62679/54021/204863#page=3)在定理 2.3 的证明中讨论普通全着色，使用至少三阶的彩虹完美匹配构造。[预印本元数据](https://arxiv.org/abs/1807.05842v2)记载 2018 年首发、2019 年修订。这里对一、二阶的处理及五个正阶的列表全着色汇总为本地推导，不主张首创。
