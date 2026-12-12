# 单个双重束的补色障碍

[Borodin、Kostochka 和 Woodall 1997 年发表本，第 7 节第 202 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 猜想 C 要求二部多重图在顶点表宽 $\Delta+2$、边表宽 $\Delta+1$ 下可全着色。独立预印本年份未核定。本页是对[相邻双重束归约](bkw-threshold-kernel-chain.md)的本地加强。只给出局部判据与条件归约，猜想 C 保持登记。

## 余表判据

设 $xy$ 是恰含两条平行行的双重束，$e=yz$，$x,y,z$ 互异。$B$ 包含 $x,y$ 及两条平行行，$D=B\cup\{e\}$。在有限无自环多重图上假设 $\Delta\le3$，顶点和边列表分别至少有五种及四种不同自然数。对 $D$ 之外已用的颜色，逐项扣除与本项冲突的外部颜色，得余表 $P$。写 $X=P(x),Y=P(y),R=P(e)$。`BKWMixedCornerRoom` 证明 $|X|\ge3,|Y|\ge4,|R|\ge4-d(z)$，两条平行行也各余至少三色。计数和局部判据无需二部性。

`BKWMixedCornerLocal.obstruction` 给出不能在固定余表上补齐 $D$ 的充要条件。此时且仅此时 $d(z)=3$，并存在颜色 $t$ 满足以下全部条件。

- $R=\{t\}$，$t\notin X$ 且 $|X|=3$。
- $Y=X\cup\{t\}$。
- $B$ 内每张余表都是 $Y$ 的子集。

`BKWMixedCornerHall.test` 应用 mathlib 的 `Finset.all_card_le_biUnion_card_iff_existsInjective'`。预选 $e$ 的颜色后，从除 $x$ 外的三张表中删去它，四元团各表至少二色，两端各至少三色。三元子集必含端点，因而 Hall 条件只须检验全团并表是否达到四色。若 $|R|\ge2$，`BKWCrownBundleHall.choose_extra` 可令删色后的两端并表至少四色。若唯一可选色为 $t$，失败时全团并表必须等于 $X$ 且只有三色，由此恢复上述等式。反过来这组等式使任何选择都只剩三色可配给四项。

## 归约

若 $d(z)\le2$ 则必可扩张。`BKWMixedCornerTransfer.transfer` 保留全部顶点并精确删去三行，在缩图上得到全着色后遗忘 $x,y$ 的颜色再补齐。`BKWMixedCornerReduction.reduce` 每次先重新应用已有相邻双重束归约，再对存在低度外邻点的情形删行。两个不同邻点的束重数之和不超过三。`BKWMixedCornerShape.separated` 因此排除 $z$ 上的其他重边，若其中存在双重束，就与上一步排除的构形矛盾。最终反例可同时满足已有结构与不可约条件，并在每个这样的 $z$ 处恰有三条各自简单的行。`equivalent` 保留 $\Delta\le2$ 的实际预算，不声称取得正则性或全局算法时间界。

## 六点边界

`BKWMixedCornerWitness` 用 $xy=01$ 两条平行行、$e=12$ 以及 $23,24,05$。顶点表均为 $1$ 至 $5$，普通边表为 $1$ 至 $4$，但 $12$ 的表是 $\{1,2,4,5\}$，$05$ 的表是 $\{1,2,3,5\}$。余部点 $2,3,4,5$ 依次着 $5,4,4,4$，行 $23,24,05$ 依次着 $1,2,5$，形成上述障碍且 $t=4$。将 $05$ 改着 $2$ 后可取两端 $5,2$、两平行行 $1,3$、连接行 $4$。Lean 分别检查了合法部分表、补色失败和完整合法表。这说明保留给定余部颜色的限制确实可能有影响。该例不反驳猜想 C。
