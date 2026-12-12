# 十点三正则双边束与十一点以内的混合表宽定理

[Borodin、Kostochka 和 Woodall 1997 年发表本，第 7 节第 202 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 猜想 C 讨论无自环二部多重图在顶点列表至少 $\Delta+2$ 色、边列表至少 $\Delta+1$ 色时的全着色。独立预印本年份未核定。本页给出该猜想的项目内有限阶推论，继续使用[十点核归约](bkw-threshold-kernel-hold.md)及[两种局部表引理](bkw-threshold-kernel-theta.md)。不主张解决一般猜想。

## 成果与范围

`BKWMixedTenResult.eleven_or_fourteen` 的输入是有限无自环二部多重图 $G$，最大度至多三，并且顶点至多十一个或边至多十四条。结论为 `mixedChoosable G (maxDegree G+2) (maxDegree G+1)`。边按行编号，可任意定向，也可平行。列表允许重复，表宽按不同颜色计。最大度至多二及空图由已有低度结果处理。论证给出存在性，不给出运行时间界。

## 十点三正则剩余图

已有归约把至多十一点的反例缩为十点十五边的三正则图，满足 `BKWMixedPackPair.Setting`，恰有一组双重边 $xy$。由三正则性知两岸各五点。设 $xz,yw$ 为另两条关联边，$x,w$ 同岸。删去这四点后，两岸各余三点。以下把 $z,w$ 除 $xz,yw$ 外的关联边称为外臂，共用的一条只计一次。

- `TenShape`、`TenBank` 和 `TenHoles` 证明每个余点的三个邻点互异，都在对岸的三个余点和一个外点之中。这个四元集内恰有一个点与它不邻接。连接外点的余点因而与对岸一个同样连接外点的余点不相邻，且不同余点的缺邻点也不同。
- `TenSize` 和 `TenTriple` 分两种情况编号。若 $zw$ 不是边，每岸各有两个连接外点的余点，记两岸为 $p,q,r$ 与 $u,v,t$，其中 $pu,qv$ 不邻接。允许的边对应直边 $tr$ 及两条三边路 $t p v r$ 和 $t q u r$。若 $zw$ 是边，每岸只有一个连接外点的余点，记为 $p,u$，它们不邻接。此时只需给 $K_{3,3}-pu$ 着色。着色接口只依赖所列缺边，不需要假设更多边存在。
- `TenLeg` 把连接外点的余点对应到实际外臂行号。共用边不能再关联余点。`TenAssign` 把局部顶点色搬回原顶点编号。

## 重选外臂与回填

`TenPlan.initial` 调用指定束预留及定理 3，得到已有的外臂色和余点之间的边色。固定后者，重新计算剩余列表。`TenMiddle` 与 `TenFree` 证明每个余点至少余两色，连接外点的余点至少余三色，与它关联的外臂至少余两色。共用边的表仍至少四色。每个余点至多关联一条外臂，因此只需删除相应臂色一次。

1. 不相邻时，保持 $w$ 侧臂色，`TenPalette.safe` 提取 $z$ 侧的安全初值。`TenGap.plan` 调用 `BKWMixedThetaSolve.solve`，同时选定两个臂色和余点色，`TenRepaint.gap` 保持另一侧的预留色。
2. 相邻时，`TenCommon.plan` 调用 `BKWMixedThetaCommon.solve`，共同选定两条单独外臂、共用边及全部余点色。`TenRepaint.common` 把公共色写到同一条边。
3. `TenPrepare.ready` 只改外臂，保持其余已着色边的颜色。用 `BKWMixedHoldPalette.preserved` 和 `BKWMixedCubePair.actual` 验证预留颜色和并集下界。`TenFinish.fill` 先选 $z$ 色，再选 $w$ 色，并在相邻时额外避开 $z$ 色。最后补齐 $xz,yw$ 和由 $x,y$ 及两条重边组成的团。`TenFinish.solve` 得到顶点五色、边四色的混合表结论。

`TenExample` 检查两张十点十五边三正则图，每张都只有一组双重边，外点分别相邻或不相邻。`TenResult.boundary` 还记录了下一边界。若归约所得反例至多十五边，它必须是十二点十五边简单图，每岸六点，且二度点共六个。该边界归约本身不排除所有十五边反例。
