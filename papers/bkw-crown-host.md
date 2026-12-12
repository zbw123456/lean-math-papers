# 补图完美匹配与正则二部端点表的精确列表界

设 $d\ge0$，且 $d\le1$、$d$ 为素数、$d+1$ 为素数三者至少满足一项。每个列表独立给定，颜色数按去重后计算。以下两类简单二部图都有精确列表全色数
$$
B(d)=\begin{cases}3&d=1,\\d+1&d\ne 1.\end{cases}
$$

| 入口 | 条件 |
| --- | --- |
| `BKWCrownHost.exact_matching` | 最大度 $d$，每岸 $d+1$ 点，跨岸非边含有完美匹配 |
| `BKWCrownHost.exact_regular` | 每点度数 $d$，总顶点数 $2(d+1)$ |

`mixed_matching` 与 `regular_conjecture_C` 给出 [BKW，1997 年发表本，第 7 节第 202 页猜想 C](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 中两种不同的预算，即顶点 $d+2$ 色、边 $d+1$ 色。特别是 $d=1$ 时仍允许每条边只有两色。以上均为本地推导。一般二部多重图不在这些特例的范围内。

## 一般情形的嵌入

源码中 `Multi n m` 表示 $n$ 个顶点及 $m$ 条边的端点向量。边的存储方向和顺序不限，`simple` 要求无重复无序端点对。`BKWCrownHostEmbedding.MissingMatching` 将补图完美匹配写成两岸之间的双射 $\sigma$，每个 $x$ 与 $\sigma(x)$ 在原图均不相邻。这里的补图只取跨岸非边。只需给出左岸大小，右岸大小已由双射确定。

给左岸编号为 $0,\ldots,d$，匹配的右岸顶点沿用相同编号。`join_bijective` 核对没有重号或遗漏。`embed` 证明原图中任意边两端编号一定不同，因而它在 $K_{d+1,d+1}$ 删去对角匹配后的皇冠图中仍是边。`restrict` 调用[八点项目的通用子图搬运引理](bkw-eight-vertices.md) `BKWCubicSubgraph.subgraph`。这个引理对任意阶有效，它从简单性得到边行单射，给宿主其余对象补上足够大的列表，然后将全着色限制回原端点表。

`BKWCrownHost.upper` 只依赖上述嵌入及可用的宿主界，即使实际最大度严格小于 $d$ 仍给出统一上界 $B(d)$。`upper_of_excess` 对任何阶还提供独立接口，只要幂等方符号和非零，就可使用 $d+1$ 色。最优性需要另加最大度恰为 $d$。当 $d\ge2$ 时，由最大度顶点和其关联边得到下界。$d=1$ 时任选一条边及两个端点，它们必须取三种颜色。$d=0$ 时两岸仍非空，至少需一种颜色。

## 正则情形如何找到匹配

1. `BKWCrownHostRegular.degree_sum` 对任一岸按关联边计数，得到该岸点数乘以 $d$ 等于边数。$d>0$ 时两岸总点数为 $2(d+1)$，故各有 $d+1$ 点。$d=0$ 时图只有两个孤立点，给定的二分可能将它们放在同一侧。`partition` 在这一分支重新将它们分居两侧。
2. `unique_missing` 用简单性将每点的度数转为不同邻点的个数。对岸 $d+1$ 点中恰有一个不是邻点。分别从左右两岸取这个唯一的非邻点，`matching` 证明两个方向互为逆映射。
3. `exact_regular` 与 `regular_conjecture_C` 因而只需正则性、总点数、简单性、二部性和上述 $d$ 的适用条件，均无需输入额外的匹配证书。`BKWCrownHostExamples.small_regular` 核对从零到七的所有度数均满足条件。

## 边界与文献

`BKWCrownHostExamples.path_exact` 处理端点方向混排的五边路径。它不是正则图，补图完美匹配仍能给出精确统一界三。`no_matching` 检查另一个八点宿主，即将 $K_{3,3}$ 一条边二次细分得到的图。它有最大度三，两个编号为 0、1 的顶点在对岸均只能匹配到 7，因而不能省略一般嵌入定理的补图匹配假设。这个例子只说明该匹配未必存在，没有断言它不能从四色列表全着色。

皇冠图的普通全着色背景见 MacKeigan 与 Janssen [2020 年发表本第 69–70 页定理 2.3 的证明](https://cdm.ucalgary.ca/article/download/62679/54021/204863#page=3)，[预印本元数据](https://arxiv.org/abs/1807.05842v2)记载 2018 年首发、2019 年修订。独立列表部分依次使用本项目的[奇素数阶](bkw-crown-general.md)、[奇素数加一阶](bkw-crown-plus.md)与[一、二阶边界](bkw-crown-boundary.md)。依赖审计要求经过端点搬运及上述宿主界，排除直接调用 BKW 定理 C 或八点宿主的列表着色结论。本组给出存在性和最优界，未验证一般阶上的多项式时间复杂度。
