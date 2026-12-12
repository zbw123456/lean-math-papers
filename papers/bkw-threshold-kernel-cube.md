# 八点单束三正则图的保色构造

[Borodin、Kostochka 和 Woodall 1997 年发表本，第 7 节第 202 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 猜想 C 要求二部多重图在顶点表宽 $\Delta+2$、边表宽 $\Delta+1$ 下可全着色。独立预印本年份未核定。本页给出一个项目内的有限阶推论，继续使用[双重束外三度点归约](bkw-threshold-kernel-rest.md)。不主张解决一般猜想。

## 剩余构形

最大度至多三、至多九点的有限无自环二部多重图若有反例，已有归约给出八点十二行、恰一个双重束的三正则剩余反例，两岸各四点。沿用 `BKWMixedPackPair.Setting` 的分离假设。记双重束为 $xy$，其余两条关联行为 $e=xz$ 和 $f=yw$，$x,w$ 同岸。四点组外每岸各两点。`BKWMixedCubeShape` 通过重数和邻点计数证明，这四个点与对岸除双重束端点外的三个点都相邻。`BKWMixedCubeArm.gap` 特别排除 $zw$ 相邻。以下均按不同颜色计表宽，允许重复列表项和任意行方向。

## 预留两色

记 $X,Y$ 为 $x,y$ 的顶点表，$E,F$ 为 $e,f$ 的行表。首先给 $z,w$ 各自另外两条关联行选色，同端两色不同。`BKWMixedCubeReserve.protect` 同时在 $E,F$ 中分别保留两个未用色组成 $U,V$，满足
$$
|(X\setminus U)\cup(Y\setminus V)|\ge4 .
$$
先选 $w$ 侧两行色，给 $F$ 留下任意二色 $V$。若 $Y\setminus V$ 只有三色，取 $p\in X\setminus(Y\setminus V)$，要求 $U$ 不含 $p$。在 $z$ 侧先选第一行色 $r$，使 $E\setminus\{p,r\}$ 至少有三色。关键的小表情形为 $|E|=4$ 且 $p\in E$，此时第一行表至少四色，能选到 $E\setminus\{p\}$ 外的色。第二行避开 $r$，至多再占一色，故可保留 $U$。

`BKWMixedCubePair.actual` 证明，对以后给 $z,w$ 取的任意颜色 $r,s$，总能选 $p\in U\setminus\{r\}$、$q\in V\setminus\{s\}$ 用于 $e,f$，使
$$
|(X\setminus\{r,p\})\cup(Y\setminus\{s,q\})|\ge4 .
$$
若两处均只剩一个选项，直接使用预留的不等式。否则至少一处有两种选择，用 `BKWCrownBundleHall.choose_extra` 保住并表的第四种颜色。

## 完成着色

1. `BKWMixedCubeRows` 核对中间剩余行的度数至多二。`BKWMixedCubeBatch` 证明每行至多被两条预着色行限制。由已验证的 `BKWSevenBatch.batch_correct` 调用 BKW 定理 3，给这些行选色并保持预着色行不变。`BKWMixedCubePalette` 再从实际余表中找回预留色。
2. 四点组外两岸各两点，每点关联行已用三色，至少余两色。`BKWMixedCubeVertices.paint` 用 `ACKTransversals.small_sharp` 和 $2<2^2$ 划分两岸用色。$z,w$ 各余至少三色，避开对岸两个已着点即可。
3. 按上述预留引理选 $e,f$ 色，双重束内两行各余至少二色，两端各至少三色，并表达到四色。用已有四元 Hall 引理补齐。`BKWMixedCubeFinish` 在原图上检查组内、组间和预着色部分的全部冲突。

## 范围和边界

`BKWMixedCubeResult.nine_or_thirteen` 证明最大度至多三时，只要顶点数至多九或边行数至多十三，猜想 C 的表宽就足够。低度图取实际最大度的预算。证明对反例先取上述剩余反例并排除九点以内；十至十一点的剩余反例必有双重束，单束时有 $m\ge n+4$，两束时有 $m\ge n+5$。十二点以上由 $6n+4B\le5m$ 得行数下界。这是对原图的无条件结论，不要求原图已满足分离假设。

`boundary` 列出十一点以内尚需研究的剩余反例参数 $(n,m,B)$，只有 $(10,14,1),(10,15,1),(10,15,2),(11,15,1)$。这些只是必要条件。`BKWMixedCubeExample` 核对一个八点十二行单束三正则图和一个十点十三行图。证明包含经典选择，本批没有给出整条流程的时间证明。
