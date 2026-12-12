# 指定双边束的预留延拓、十四边界及十点归约

[Borodin、Kostochka 和 Woodall，1997 年发表本，第 7 节第 202 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 猜想 C 要求二部多重图在顶点表宽 $\Delta+2$、边表宽 $\Delta+1$ 时可全着色。独立预印本年份未核定。本页继续[八点单束归约](bkw-threshold-kernel-cube.md)，给出项目内证明，不对一般猜想作结论。

## 指定双边束

令 $G$ 为有限无自环二部多重图，满足 `BKWMixedPackPair.Setting` 的分离、外邻点唯一、简单支撑最小度至少二以及最大度至多三等条件。指定一个双边束 $x_i y_i$，记它的两条外接边为 $e=x_i z_i$、$f=y_i w_i$。顶点列表至少五种颜色，边列表至少四种。列表可有重复，边可任意定向。`BKWMixedHoldPalette.prepare` 着色所有束的内部边及外接边以外的边，保证指定束满足 `Robust` 条件。即使以后任意给定 $z_i,w_i$ 的颜色 $r,s$，也能为 $e,f$ 选取避开相应端色的 $p,q$，使
$$ |(L(x_i)\setminus\{r,p\})\cup(L(y_i)\setminus\{s,q\})|\ge 4. $$
因而两个内端和两条重边可用已有的团着色引理完成。

1. `HoldArm` 和 `HoldReserve` 考虑 $z_i,w_i$ 各自另外两条关联边。这两组至多共用一条边。先给右组分配颜色，再保持公共边颜色为左组分配颜色。关键的 `fixed_color` 在给定公共色后保证还能预留两个外接边候选色，同时保住上述并集界。
2. `HoldCount` 和 `HoldBatch` 证明剩余每条边的任一端至多接触一条预着色边。每端的剩余度加该端预着色边数至多三。因此四种颜色扣除两端禁色后仍满足定理 3 的逐边条件。沿用 `BKWSevenBatch.batch_correct`，无须假设两个外邻点不相邻。
3. `HoldLate`、`HoldSync` 和 `HoldFinish` 允许 $z_i$ 在四点组外的三度点之后着色。这些组外三度点的集合记为 $T$，它们各剩至少两色。`Flexible` 要求其颜色避开其他束的相邻 $z_j$ 色，且内部恰当。此时 $z_i$ 有至少三种候选色，至多两个已着色邻点。最后选所有 $w_j$ 的颜色，补齐各束，回填低度点。

## 数值界

仅一束且 $|T|\le4$ 时，若某岸至多一点就先给该岸着色，否则两岸各两点，调用 `ACKTransversals.small_sharp`。恰有两束且 $|T|\le2$ 时，先着色需避开另一个 $z_j$ 的一岸，再着色另一岸，每步至多避开一种颜色。故由 $|T|+4B+2n=2m$，其中 $B$ 为双边束数，剩余反例在 $B=1$ 时有 $m\ge n+5$，在 $B=2$ 时有 $m\ge n+6$。

`BKWMixedHoldResult.boundary` 推得至多十一点的剩余反例必须是十点十五边、恰有一个双边束的三正则图。此处指归约所得的核，未排除这种核。十二点以上由 $6n+4B\le5m$ 得 $m\ge15$。`nine_or_fourteen` 从而证明最大度至多三且至多九点或至多十四边的原图满足猜想 C。`BKWMixedHoldExample.example_graph` 验证十点十四边实例。以上为存在性证明，没有计算复杂度结论。
