# 矩形中任意分布的短边列表

CGMN 的 2026 年预印本 v1，第 4 节引理 8 和命题 12，用三个团族的定向处理 Kₜ₋₁,ₜ 的列表全着色。在 Kₐ,ₜ 上取 0≤a<t，小岸每点至少 t+2 色，大岸每点至少 t 色。每条边至少 t 色，其中只有恰含 t 个不同颜色的列表称为短列表。本文给出可容许的短列表总数以及位置的充分条件。它们是从原文出度公式得到的本地推论。[预印本第 4 节](https://arxiv.org/html/2611.37707v1#S4) · [限制原始三角分布](cgmn-triangular-lists.md)

**任意至多 t−1 条短边都可以。** 它们可集中于少数行、少数列或两者兼有。把行按短列表数非递减排序。对于排序后的前 a−k 行，它们共同不能使用的列数至多为这几行的短列表总数。前缀平均数不超过全体平均数，因为其每一项都不大于后缀的任意一项。Lean 将两者交叉相乘并对所有这样的项对求和。当总短列表数 S<t 时，每个 k=0,…,a−1 都留下至少 k+1 个共同可用列。嵌套的 Hall 条件给出列置换，原图的全着色由行置换拉回。[前后缀计数](../MathPapers/Combinatorics/CGMNShortDensity.lean) · [三角条件](../MathPapers/Combinatorics/CGMNDensityProfile.lean)

若有至少 h 个整列都是长列表，只要 h≥a，或者 (a−h)S<a(t−h)，同一排序也能通过。后一不等式只需在 h<a 时使用。非空小岸下，任何能通过行列重排的三角条件都必须至少有一个全长列。特别地，如果每列至多含一条短边，能通过当且仅当存在一个全长列。[充要条件与计数](../MathPapers/Combinatorics/CGMNDensityBoundary.lean)

仅知道短列表总数时，t−1 对这项证书保证是最好的。把同一行的 t 个列表都缩短，就没有任何全长列。这个例子确定了三角证书失效的边界，图本身在指定列表上是否仍可着色属于另一问题。空小岸的三角条件为空。在 K₂,₄ 的例子中，第一行有三个短列表，原行序不能通过，重新排列后可以通过。[Lean 边界例](../MathPapers/Combinatorics/CGMNDensityExamples.lean)

`CGMNDensityColoring.few_short` 与 `with_common` 证明原始端点编号上的求解器会返回合法总着色。输入允许重复标签，预算按不同颜色计数。两行列表的重排仅用于证明存在性，输出保留原始编号和原始颜色。求解器的比较次数对固定 a、t 和原始列表总长度具有线性界，图规模的参数项含指数。[求解器正确性](../MathPapers/Combinatorics/CGMNDensityColoring.lean) · [已验证的费用函数](bkw-named-lists.md)
