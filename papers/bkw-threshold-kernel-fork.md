# 两个双重束共有外邻点

[Borodin、Kostochka 和 Woodall 1997 年发表本，第 7 节第 202 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 猜想 C 要求二部多重图在顶点表宽 $\Delta+2$、边表宽 $\Delta+1$ 下可全着色。独立预印本年份未核定。本页是对[单束归约](bkw-threshold-kernel-corner.md)的本地加强。只给出可删构形、条件归约和有限行数特例。

## 同步扩张

假设有限无自环二部多重图最大度至多三，每点至少五种颜色，每条行至少四种。`BKWMixedForkShape.Fork` 要求 $xy,uv$ 各有恰好两条平行行，$y\ne v$，并存在两行 $e=yz,f=vz$。保留其余所有行，包括 $z$ 可能还有的第三行。`BKWMixedForkTransfer.extend` 证明从任意合法余部着色可以补回 $x,y,u,v,z$ 和上述六条行。

- `BKWMixedForkShape` 从度数界与二部性推出五点互异、$e\ne f$。两个内端 $y,v$ 的全部行已由构形给出。`BKWMixedForkCross` 用两岸划分排除外端相邻，证明两束各自的四元冲突团间无冲突，$z$ 在每团只与内端冲突。
- `BKWMixedForkRoom` 计数。扣掉余部已用颜色后，$z,e,f$ 构成三元冲突团，各余至少三色。每个四元团内端余至少五色，其余三项各余至少三色。
- `BKWMixedForkChoice.strong` 在 $z$ 的余表中挑一色，使第一束无论之后 $e$ 取何色都能完成。理由与[两束直接相连](bkw-threshold-kernel-chain.md)一致。若 $x$ 只余三色，在 $y$ 的余表中预留两种不在 $x$ 余表的色，$z$ 避开这两色后 $e$ 最多再占一种。
- `weak` 在第二束先扣除 $z$ 的颜色。内端 $v$ 仍余至少四色，$f$ 至少有两色可选。应用 `BKWMixedCornerBlock.two` 给 $f$ 及第二束选色。此后 $e$ 在至少三色中只须避开 $z,f$ 两色，故能完成第一束。`sync` 统一上述选择，`BKWMixedForkPaste.fill` 核对构形内的每种冲突。

## 反例归约

`BKWMixedForkTransfer.remaining` 保留点号、压缩剩余行号，证明行数恰减六。`BKWMixedForkReduction.refine_core` 证明一个通用步骤。若每个反例可先归约为具有性质 $P$ 的反例，且不满足附加性质 $Q$ 的此类反例可以按固定表宽严格删行并回填，则每个反例可归约为同时具有 $P,Q$ 的反例。每次删行后重新应用已有归约，点数不增加，行数严格下降。

`reduce` 和 `equivalent` 由此在既有结构、不可约性和外邻点条件上，增加每个点至多相邻一个双重束内端的条件。保留 $\Delta\le2$ 时按实际最大度的预算。没有要求剩余图正则，也没有给出解决所有三次图的算法或时间证明。

`BKWMixedForkExamples.short` 在总行数至多八时，删除上述六行后最大度至多二，得到无条件结论。六点七行实例保留 $z$ 的第三行，核对三度边界。
