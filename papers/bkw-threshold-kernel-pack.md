# 双重束的顶点计数与稀疏界

[Borodin、Kostochka 和 Woodall 1997 年发表本，第 7 节第 202 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 猜想 C 要求二部多重图在顶点表宽 $\Delta+2$、边表宽 $\Delta+1$ 下可全着色。独立预印本年份未核定。本页沿用[共有外邻点归约](bkw-threshold-kernel-fork.md)，给出本地推论和有限边数特例。一般情形仍保留猜想登记。

## 四个点对应一个双重束

考虑已归约的有限无自环二部多重图，最大度至多三，每点至少有两个不同邻点。计顶点数 $n$，边行数 $m$，按二部划分从假岸到真岸定向的双重束数 $B$。`BKWMixedPackPair.pairs` 按端点计一次，不按原行方向重复计算。每个双重束端点行度为三，恰有一条额外行。两侧各选出外邻点，记端点为 $x,y$，与 $x,y$ 各相邻的外点为 $z,w$，对应额外行记为 $e,f$。

`BKWMixedPackPair.Setting` 要求每个这样的外邻点都为三度、只接单边，并排除不同双重束共用一个外邻点。`BKWMixedPackPort` 分别证明四个位置的单射性。二部划分使 $x,w$ 同岸且 $y,z$ 同岸，每岸内双重束端点不可能兼任外点。`BKWMixedPackCount` 因而得到 $4B\le n$ 和 $6B\le m$。第一个不等式取等恰好指所有点都出现于这四类位置。`BKWMixedPackShore.bounds` 对每岸点数 $s$ 另给出 $2B\le s$ 和 $2s+2B\le m\le3s$。

## 二度点带来的限制

额外假设 `BKWThresholdDense.IrreducibleCut` 成立。若两个二度点相邻，则同时删去这两个点构成可回填的割。每点在割上最多一行，对侧端点在保留子图内最多两行，内行两端度数之和最多为四。`BKWMixedPackLight.light` 逐项核对这一割条件，推出所有二度点组成独立集 $L$。

记 $X$ 为所有 $x$ 的集合。$x$ 的邻点都为三度，故 $L\cup X$ 仍是独立集。每条 $f$ 的两端均为三度且都不在 $X$，这些行互异。对其余行逐行计数，每行至多贡献一次，得到 $2|L|+3B\le m-B$。握手给出 $|L|=3n-2m$，代入即得 `BKWMixedPackSparse.density` 的 $6n+4B\le5m$。

## 反例范围和十行特例

`BKWMixedPackResult.numeric` 引用已有的一岸至多三点结果 `BKWThreeBank.width_three` 和简单次三度图一岸至多五点结果 `BKWElevenCubicWidth.five`。因此归约后的反例每岸至少四点，若无双重束则经证明为简单图，每岸至少六点。这里直接复用已证的小岸结果。结合上式，每个反例可归约为至少八点、至少十一行且点数和行数都不增加的反例。

- `ten_rows` 无条件证明最大度至多三、边行数至多十的二部多重图满足猜想 C 的表宽。最大度至多二时取实际预算。`BKWMixedPackExamples` 验证八点十行、一束双重边、两岸各四点的例子。
- `eleven_rows` 说明归约后若不超过十一行，则恰有八点、十一行和一个双重束，两岸各四点。`eleven_vertices` 说明归约后若至多十一点，则有一至两个双重束。这些数值是必要条件，未声称存在反例。

端点和额外行见证通过有限存在性选择，本批没有给出全局算法时间界。
