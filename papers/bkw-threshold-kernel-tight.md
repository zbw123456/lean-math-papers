# 分离双重束覆盖全部三度点

[Borodin、Kostochka 和 Woodall 1997 年发表本，第 7 节第 202 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 猜想 C 要求二部多重图在顶点表宽 $\Delta+2$、边表宽 $\Delta+1$ 下可全着色。独立预印本年份未核定。这里给出本地推论，继续使用[双重束数值界](bkw-threshold-kernel-pack.md)的记号和分离假设。未解决一般猜想。

## 范围

有限无自环二部多重图的最大度至多三，每点至少有两个不同邻点。每个双重束 $xy$ 的两端有额外行 $e=xz$ 和 $f=yw$，$z,w$ 各三度且只接单边。不同双重束没有共同的外邻点。以固定二部划分令 $x,w$ 在假岸，$y,z$ 在真岸。记双重束数为 $B$。`BKWMixedTightFinish.solve` 证明，当每个三度点都在某个双重束的 $\{x,y,z,w\}$ 中时，五色顶点表与四色边表保证全着色。未覆盖的二度点、不同四点组之间以及同一组内的 $zw$ 边都允许存在。若无三度点，结论仍按固定五色和四色表宽陈述。

## 两步选色

先用已验证的 BKW 定理 3，经 `MZNCompleteBipartite.edgeStage_correct` 对全图选边色。只保留未接触任何双重束端点的边色，不固定任何点色。`BKWMixedTightRoom` 证明扣除这些边色后的余表满足以下下界。

| 位置 | 每表不同色数 |
|---|---:|
| $x,y$ | 5 |
| 两条平行行 | 4 |
| $z,w$ | 3 |
| $e,f$ | 2 |

写 $X,Y$ 为 $x,y$ 的余表。先固定 $f$ 余表中两种不同的颜色 $c,d$。`BKWMixedTightChoice.pair` 先给 $z$ 选色 $r$，保证无论之后 $e$ 取何色 $p$，集合
$$
(X\setminus\{r,p\})\cup(Y\setminus\{c,d\})
$$
都至少有四个元素。这里对至少三色的 $Y\setminus\{c,d\}$ 和至少五色的 $X$ 应用已有的 `BKWMixedChainHall.protect`。随后给 $e$ 选任意可用的 $p\ne r$。

所有 $z$ 在同一岸，可以同时这样选。`BKWMixedTightSync.choose_w` 再给每个 $w$ 选色 $s$，避开所有已着色的相邻 $z$。除本组的 $y$ 外，$w$ 至多还有两个不同邻点。若 $s$ 是 $c,d$ 之一，给 $f$ 取另一色即可。若 $s$ 不在这两色中，`BKWCrownBundleHall.choose_extra` 保证可在 $c,d$ 中选出 $q$，使
$$
|(X\setminus\{r,p\})\cup(Y\setminus\{s,q\})|\ge4 .
$$
两条平行行避开 $p,q$ 后各至少有两色，两端各至少有三色。`BKWMixedTightChoice.clique` 用四元 Hall 判据选取不同代表元。

## 合并和边界

`BKWMixedTightBlock` 证明四点组与对应行互不重叠。`BKWMixedTightLocal` 和 `BKWMixedTightInternal` 检查同组冲突。`BKWMixedTightCross` 证明不同组之间只可能有 $zw$ 型顶点冲突。`BKWMixedTightPaste` 通过唯一归属合并。`BKWElevenCubicFinish.merge` 与 `finish` 复用已证的部分着色合并和贪心补色。其余点至多有两个邻点及两条关联行，五色表足够。

`tight` 排除 $4B=n$ 时的五色、四色表反例。`BKWMixedTightResult.improved` 对归约后的反例再取一个未被覆盖的三度点，结合两岸行数界以及握手等式，得到 $4B+2\le n$ 和 $n+2B+1\le m$。`nine` 说明至多九点的剩余反例只能有一个双重束，若恰九点则恰十二行。没有由必要条件推断存在反例。

`BKWMixedTightExample` 取八点十二行、两个双重束、四个外邻点构成四圈。Lean 核对全部假设、取等式和任意相应列表的全着色结论。取见证和合并使用经典选择，本批没有给出整条流程的时间证明。
