# BKW 猜想 C 在完全二部图上的文献与 Lean 对照

截至 2026-12-10，所核到的文献没有给出对一般有限无自环二部多重图这一猜想的证明或反例。原文第 7 节第 202 页要求每条边至少有 $\Delta+1$ 种不同颜色、每个顶点至少有 $\Delta+2$ 种。每个对象的列表都可单独指定。项目保留一般陈述为猜想，已在 Lean 中证明所有 $K_{2,n}$ 都满足它。[BKW 原文](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) · [一般陈述](../MathPapers/Combinatorics/BKWSectionSevenQuestions.lean) · [特例源码](../MathPapers/Combinatorics/MZNCompleteBipartite.lean)

## 文献范围

| 来源 | 已核对的位置 | 与混合列表预算的关系 |
| --- | --- | --- |
| Matsuo、Zhou、Nishizeki，2007 年期刊版 | 第 907 页定义，第 908 页定理 1 与式 (1)、(2) | 简单串并联图的充分条件覆盖整个 $K_{2,n}$ 族。这是此次 Lean 特例的文献依据。 |
| Jonathan A. Noel，2026 年预印本 v2 | 定理 1.1 及第 2 节 | 给出普通全色数为 4、列表全色数为 5 的三正则图。反例给顶点安排 4 色列表；猜想 C 在该度数要求 5 色顶点列表。 |
| Cames van Batenburg、Goedgebeur、Mazzuoccolo、Negrini，2026 年预印本 v1 | 定理 2、命题 6、引理 8 | 前两项的统一列表反例可取为二部图。引理 8 则对 $K_{t-1,t}$ 给出正面结论，且容许两岸的顶点预算不同。 |

Matsuo、Zhou、Nishizeki 的论文发表于 *IEICE Transactions on Fundamentals*, E90-A(5), 907–916，2007 年 5 月。此次查阅作者提供的期刊正文，预印本年份未核实。定理 1 的顶点条件为 $|L(v)|\ge 2+\max_{x\in N[v]} d(x)$，边条件为 $|L(uv)|\ge 1+\max(d(u),d(v))$。当 $n\ge1$ 时，$K_{2,n}$ 可由两个端点间的 $n$ 条长度为二的路并联得到，每个闭邻域以及每条边的端点都包含最大度顶点。因此两式在这个图族上恰为猜想 C 的预算。$K_{2,0}$ 有两个孤立顶点。[期刊记录](https://doi.org/10.1093/ietfec/e90-a.5.907) · [作者提供的正文，第 908 页](https://www.ecei.tohoku.ac.jp/alg/nishizeki/sub/j/DVD/PDF_J/J169.pdf#page=2)

Noel 的预印本首发于 2026-09-29，所核版本为 2026-10-09 的 v2。其反例涉及统一的列表全色数与普通全色数之间的等式。Cames van Batenburg 等人的 v1 首发于 2026-11-27。对 $t\ge3$，他们构造的反例可同时满足二部、$t$ 正则、普通全色数为 $t+1$、列表全色数为 $t+2$。命题 6 的坏列表给顶点和边各 $t+1$ 色，顶点比猜想 C 的前提少一色。两篇在此均按预印本登记。[Noel v2 正文](https://arxiv.org/pdf/2609.38417v2) · [Cames van Batenburg 等 v1 正文](https://arxiv.org/pdf/2611.37707v1)

后一文第 6 页的引理 8 证明，当 $t\ge3$ 时，$K_{t-1,t}$ 中 $t-1$ 个顶点的一侧各有 $t+2$ 色，另一侧各有 $t$ 色，每条边有 $t+1$ 色，即可全着色。固定 $t\ge3$，若 $1\le a<t$，可给 $K_{a,t}$ 补入 $t-1-a$ 个顶点及其关联边，为新增对象任选足额列表，再限制回原图。这样得到预算为顶点 $t+2$、边 $t+1$ 的结论。后续工作已在 Lean 中验证引理 8 和这一补点推论。[文献与源码](cgmn-2026-lemma-8.md)[引理 8 及其证明](https://arxiv.org/pdf/2611.37707v1#page=6)

检索使用原猜想的定理编号、作者组合、两种列表大小，以及 “bipartite multigraph”、“total-f-choosable”、“list total colouring”、“complete bipartite” 等措辞，分别核对图类、着色对象与两个预算。关于一般情形的登记反映本次检索边界。

## Lean 中的特例及构造

主入口 `k_two_n` 使用仓库中猜想 C 的同一个 `mixedChoosable` 定义，对每个自然数 $n$ 量化任意逐点、逐边列表。图的左岸为两个顶点，右岸为 $n$ 个顶点，每对跨岸顶点有一条边。`maximum_two` 证明 $n=0$ 时 $\Delta=0$，$n>0$ 时 $\Delta=\max(2,n)$。输入保留原始列表，预算按去重后的基数计算。`solve_correct` 对具有可判定相等性的任意颜色类型证明程序返回合法着色。[特例源码](../MathPapers/Combinatorics/MZNCompleteBipartite.lean)

1. 先用本地 BKW 定理 3 给边着色。每边有 $\Delta$ 种颜色已经足够。从每个顶点的列表删除关联边上的颜色，删去的不同颜色数至多为该点的度，因此所有顶点至少余两色。
2. 对 $n\le2$，剩余顶点图的最大度至多为二。度数为二时使用已验证的二部图顶点列表块条件及顶点着色程序，涵盖颜色列表恰好只有两色的四圈。最大度更小时每个列表都有余量。
3. 对 $n\ge3$，先在左岸两个互不相邻的顶点上各选一色。右岸每点度为二，删去边色后至少余 $n$ 色。独立地扫描每个右岸列表，跳过左岸使用的至多两色即可。
4. 将两张颜色表合并，逐项证明顶点和边都取自各自列表、相邻顶点异色、相邻边异色、每条边与两端异色。由 $\Delta\le\Delta+1$ 得到与原猜想预算相同的特例。

以上为针对这个图族的本地证明。其中边预算降至 $\Delta$ 是该证明的直接推论。Matsuo 等人对整个串并联图类另有结构归纳及线性时间算法；此次内核验证的范围是该特例程序的正确性。[本地定理 3](../MathPapers/Combinatorics/BKWTheoremThree.lean) · [论文算法](https://www.ecei.tohoku.ac.jp/alg/nishizeki/sub/j/DVD/PDF_J/J169.pdf)

## 审计与实例

九个依赖入口检查最大度、BKW 边着色、残余列表计数、合并、低度顶点着色、列表扫描、两岸选色、求解器正确性及猜想预算的特化。九项负对照逐一测试必经步骤，另一项检验把同名的 BKW 定理 C 包装为本结论时确实会被拒绝。审计还排除对第 7 节两条猜想的传递引用。五个运行实例覆盖 $n=0,1,2,3,4$，包括重复标签、互不相同的列表以及边预算恰为 $\Delta$ 的例子。实例交给独立检查器复核返回的每个颜色。[实例](../MathPapers/Examples/MZNCompleteBipartite.lean) · [传递依赖审计](../scripts/CheckAlonFinalDependencies.lean) · [机器报告](../reports/verification.json)

在仓库根目录运行 `bash scripts/lake.sh build MathPapers.Examples.MZNCompleteBipartite` 可检查特例及五个实例，运行 `python3 scripts/verify.py` 可重做全项目的公理、依赖和拒绝对照审计。
