# 十一点以内最大度四的混合列表预算

Borodin、Kostochka 和 Woodall [1997 年发表本 PDF 第 19 页，第 7 节猜想 C](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 要求顶点列表至少有 Δ+2 色，边列表至少有 Δ+1 色。以下是本地推导。没有引入新的预印本来源。对象限于简单二部图，用端点表 `Multi`、无重边条件 `simple` 和二分标记 `twoColor` 表示。颜色为自然数，重复标签只计一次。

## 剩余五表

`BKWElevenSingleReduction.equivalence` 将至多十一点、最大度等于四的全部情形归约到五张表。每张表都有十一点、二十条边。先给指定中心及其全部关联边选互异代表元，再把已着色邻居占用的颜色从其他列表删去。`BKWElevenHighProof.solve` 逐项核对原预算能够覆盖邻居数与目标指数加一。最后用 `BKWElevenCubicFinish.merge` 合并部分着色。

| 表 | 中心编号 | 剩余对象数 | 目标整数系数 |
|---|---:|---:|---:|
| 10 | 6 | 27 | −2 |
| 11 | 10 | 26 | −8 |
| 12 | 4 | 26 | −1 |
| 13 | 5 | 27 | 4 |
| 14 | 10 | 26 | 2 |

中心按端点表从零编号。系数的符号取决于 `pairs` 中差因子的方向。`BKWElevenHighGrid10` 至 `BKWElevenHighGrid14` 逐表证明变量编号、冲突覆盖、总次数与系数。网格求和通过有限差分和 `BKWHostSixGrid.signed_sum` 连接到冲突多项式。网格分块只提供中间整数，求和及乘法均由 Lean 内核核验。

第 10、11 号表把最后三个独立变量分别求和，第 12 号表把最后两个独立变量分别求和。对六个已知值 aᵢ，首一多项式 ∏(X−aᵢ) 在零处的五阶前向差分为 120(15−∑aᵢ)。四个值时三阶前向差分为 6(6−∑aᵢ)。`BKWElevenHighDifference` 由环恒等式证明两个公式，`BKWElevenHighEnd.agree` 证明替换网格末段保留原始整数值。

`BKWElevenHighFinal.mixed` 合并全部十五表及低阶归约，给出至多十一点、最大度恰四的简单二部图的顶点六色和边五色列表结论。一般猜想仍未解决。
