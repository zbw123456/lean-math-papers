# 相邻双重束

[Borodin、Kostochka 和 Woodall 1997 年发表本，第 7 节第 202 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 猜想 C 要求二部多重图在顶点表宽 $\Delta+2$、边表宽 $\Delta+1$ 下可全着色。独立预印本年份未核定。本页给出该问题在最大度至多三时的一项本地归约，不将此归约归为原文定理，也不主张猜想已解决。[JMS 定理 3.1](jms-bound.md) 给统一五色表，不能由此直接覆盖这里的四色边表。

## 可删构形

`BKWMixedChainShape.Bridge` 取互异的 $x,y,u,v$，在 $xy$ 和 $vu$ 各有恰好两条平行边，并有一条边 $e=yv$。允许 $xu$ 相邻。`Bridge` 只指明这条连接边，没有要求删去它后图不连通。假设有限无自环二部多重图最大度至多三，顶点列表有至少五个不同自然数，边列表至少四个。`BKWMixedChainPaste.extend` 证明从余部的任意合法部分着色可以补回这四个顶点和五条边。余部保留所有其他边，包括可能的 $xu$。

每个双重束的两端和两条边构成四元冲突团。两团间只有 $yv$ 的顶点冲突和可能的 $xu$ 的顶点冲突，二部性排除了三角形。`BKWMixedChainRoom.room` 与 `BKWMixedChainPaste.central` 借助已有的冲突计数，把余部已用颜色从各表中删去。两条平行边各剩至少三色，内端 $y,v$ 各剩至少五色，外端 $x,u$ 各剩至少三色，外端相邻时各剩至少四色，连接边剩至少四色。

## 同步选色

`BKWMixedChainHall.hall` 对一个四元团检查 Hall 条件。各表至少二色、两端各至少三色且两端并表至少四色即可。任何三元子集含一个端点，四元子集包含两端。使用 mathlib 的 `Finset.all_card_le_biUnion_card_iff_existsInjective'` 取不同代表元。

令 $X,Y$ 为 $x,y$ 的余表。先选连接边色 $t$，再给右团 $v,u$ 及其平行边选色，最后给左团选色。`BKWMixedChainChoice.both` 分两种情况保证左团仍满足 Hall 条件。

- 外端不相邻且 $|X|=3$ 时，预留 $Y\setminus X$ 中两色，选择避开它们的 $t$。右团的 $v$ 再删去一色，仍至少留一个 $X$ 外的颜色。若 $|X|\ge4$ 则无须预留。
- 外端相邻时，任取 $t$ 并记 $Y'=Y\setminus\{t\}$。若 $X\subseteq Y'$，右团两端颜色不同，分别从 $X,Y'$ 删去一色后并表仍覆盖 $X$。否则固定 $p\in X\setminus Y'$，令右团的 $u$ 避开 $p$。如此右团仍可用 Hall 选色，而左团除 $Y'$ 剩下的至少三色外还保留 $p$。

## 与既有归约的连接

`BKWMixedChainTransfer.transfer` 保留全部顶点，压缩剩余边行。由缩图的全着色遗忘四个顶点色，再用上述局部扩张。`remaining` 精确证明减少五行。`BKWMixedChainReduction.reduce` 每次先调用 `BKWThresholdDense.residual`，若仍含构形就删去五行并重新处理。行数严格下降，故任何反例都蕴含一个同时满足原结构、避免条件、割不可约以及不含此构形的反例。`equivalent` 另处理最大度至多二的情形，保留原题按实际最大度变化的列表下界。该归约与[正则归约](bkw-threshold-kernel-double.md)分开成立，不断言同时得到三正则性。

`BKWMixedChainExamples` 对含此构形且总行数至多七的图给出无条件结论。五行路径和六行闭合例分别核对外端不相邻与相邻。反向测试故意要求路径外端相邻。证明使用有限存在性，未给出整个着色算法的时间界。
