# 首批论文目录

首批筛选于 2026-11-20，收录 1999—2024 年的 11 篇候选。优先级反映项目的研究方向。2026-12-09 增列 Borodin–Kostochka–Woodall，2026-12-10 增列 Matsuo–Zhou–Nishizeki，并按近方形完全二部图证明增列 Janssen 与 Cames van Batenburg 等，并补录 Häggkvist–Janssen 的方向计数来源，现共 19 篇。

| 年份 | 论文 | 方向 | 优先级 | 下一步 |
| --- | --- | --- | --- | --- |
| 1980 | [Choosability in graphs](https://www.renyi.hu/~p_erdos/1980-07.pdf) | 组合数学 | P1 | 1979 年会议，1980 年印行。[两色可选支撑图](ert-two-choosability.md) |
| 1993 | [The Dinitz problem solved for rectangles](https://doi.org/10.1090/S0273-0979-1993-00430-0) | 组合数学 | P1 | 验证引理 2.4 在少一行的循环矩形上的出度唯一性。[平方和证明](../MathPapers/Combinatorics/JanssenRectangle.lean) |
| 1997 | [List Edge and List Total Colourings of Multigraphs](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf) | 组合数学 | P1 | 已验证任意有限二部多重图的引理 3.1、定理 1 的逐边需求构造、推论 1.1，以及定理 3 单色与 $t$ 重列表边着色算法的五次时间界。一般多重图的引理 4.1、定理 4、Shannon 列表界与算法时间界也已验证。定理 5 与推论 5.1、5.2 已验证顶点块条件、逐边全着色门槛及统一界。定理 6 覆盖全部最大度 $D\ge 2$，含桥分解、Tutte 二因子、三次边界与多项式时间构造。定理 7 与推论 7.1、7.2 已验证退化及最大平均度界、曲面围长门槛和列表色数等式。定理 8 给出度和至多 13 的轻边或交替构形，附搜索与时间界。定理 9 用这些构形和定理 3 完成曲面简单图的两种列表着色，含实际最大度至少 12 时的取等结论。第 7 节定理 C、D 的混合与统一列表全着色界及时间界已验证，定理 C 后的两项完全二部图反例已验证，两条同名猜想分别登记。[文献与 Lean 对照](borodin-kostochka-woodall-1997.md) · [平衡 K₃,₃ 混合预算](bkw-three-three.md) · [单岸充分条件](bkw-local-shore.md) · [矩形分量推论](bkw-rectangle-subgraphs.md) · [森林](bkw-forest.md) · [单侧预着色](bkw-shore-precolor.md) · [偶多重圈与支撑度](bkw-support-lists.md) · [2-核归约及其列表全着色](bkw-core-lift.md) · [紧边调色板及唯一最大度顶点](bkw-edge-palette.md) [四阶方形的列表全着色](bkw-four-four.md) · [六点以内的简单二部图、逐岸矩形预算与平衡图限制](bkw-small-bipartite.md) · [正则二部图的剩余顶点列表、七组三元组与精确预算](bkw-regular-residual.md) [五阶方形的列表全着色](bkw-five-five.md) · [素数阶的折叠多项式系数](bkw-prime-folded-coefficient.md) [素数阶完全二部图的列表全着色](bkw-prime-square.md) · [任意部分匹配的素数阶列表预算与三颗星反例](bkw-arbitrary-matching-lists.md) [六阶完全二部图的列表全着色](bkw-six-square.md) |
| 1997 | [New Bounds on the List-Chromatic Index of the Complete Graph and Other Simple Graphs](https://doi.org/10.1017/S0963548397002927) | 组合数学 | P1 | 期刊第 299–300 页引理 2.2、命题 2.3 的锦标赛出度和分团奇偶计数。[实际方向的奇偶抵消](cgmn-2026-orientation-parity.md) |
| 1999 | [Combinatorial Nullstellensatz](https://doi.org/10.1017/S0963548398003411) | 组合代数 | P1 | 31 个编号中，29 个结果已核验，另有两项原文猜想。第 10 节的三正则二部图特例有可执行的四次时间列表边着色算法。[编号、来源与代码](alon-1999-final-sections.md) · [7.5 与第 10 节平面搜索联合验证](../reports/alon-7-5-joint.json) |
| 2000 | [A Better Bound on the Variance](https://doi.org/10.1080/00029890.2000.12005203) | 概率不等式 | P0 | 有限标量试点已验证；下一步对接概率 API |
| 2003 | [An Elementary Proof of the Inequality: variance ≤ (M − x̄)(x̄ − m)](https://cms.math.ca/wp-content/uploads/crux-pdfs/CRUXv29n5.pdf) | 不等式初等证明 | P0 | 加权、等权与等号条件已验证 |
| 2007 | [Sufficient Condition and Algorithm for List Total Colorings of Series-Parallel Graphs](https://doi.org/10.1093/ietfec/e90-a.5.907) | 组合数学 | P1 | 定理 1 在所有简单 $K_{2,n}$ 上的特例已验证，覆盖 BKW 猜想 C 的两种列表预算。[范围与源码](matsuo-zhou-nishizeki-2007.md) |
| 2008 | [The cycle structure of two rows in a random Latin square](https://doi.org/10.1002/rsa.20216) | 组合数学 | P1 | 表 1 的七循环补全数 54,720 已核验。[六阶完全二部图的列表全着色](bkw-six-square.md) |
| 2009预印本 / 2010发表 | [A short proof of Combinatorial Nullstellensatz](https://arxiv.org/abs/0904.4573) | 组合代数 | P1 | 阅读全文、拆分归纳步骤 |
| 2013预印本 / 2010发表 | [A generalization of Combinatorial Nullstellensatz](https://arxiv.org/abs/1302.4647) | 组合代数 | P1 | 核对定理2、3的准确假设，再检查库接口 |
| 2012 | [How not to prove the Alon-Tarsi conjecture](https://doi.org/10.1215/00277630-1543769) | 组合数学 | P1 | 归约七阶拉丁方的有符号差 276480 已由独立计数核验。[六阶完全二部图的列表全着色](bkw-six-square.md) |
| 2016预印本 / 2017发表 | [Progression-free sets in Z_4^n are exponentially small](https://arxiv.org/abs/1605.01506) | 组合数论 | P2 | 全文依赖图与现有代码检索 |
| 2016预印本 / 2017发表 | [On large subsets of F_q^n with no three-term arithmetic progression](https://arxiv.org/abs/1605.09223) | 组合数论 | P2 | 审计已有形式化后选择复用或补全任务 |
| 2019 | [Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture](https://arxiv.org/abs/1907.00847) | 组合与谱理论 | P2 | 读取完整证明、核对整数维数边界与谱引理 |
| 2020 | [Geometrical bounds for the variance and recentered moments](https://arxiv.org/abs/2001.11851) | 概率与凸几何 | P2 | 先形式化一个明确的有限维、有限支持特例 |
| 2023 | [Strong Bounds for 3-Progressions](https://arxiv.org/abs/2302.05537) | 加性组合 | P3 | 依赖与工作量评估，选独立可核对的引理 |
| 2024 | [Combinatorial Nullstellensatz and Turán numbers of complete r-partite r-uniform hypergraphs](https://doi.org/10.1016/j.disc.2024.114037) | 极值组合 | P3 | 取得公开全文后决定是否进入证明阶段 |
| 2026 预印本 | [Counterexamples to the List Total Colouring Conjecture from any regular graph](https://arxiv.org/abs/2611.37707v1) | 组合数学 | P1 | [引理 8、命题 12 的团出度及非方形完全二部图推论](cgmn-2026-lemma-8.md)；[替换图命题 3、7、引理 4 和推论 5](cgmn-2026-replacement.md)；[命题 6、定理 2 及二部反例族](cgmn-2026-exact-gap.md) · [第 5 节色数比较与二部差距](cgmn-color-gap.md) · [非正则子图与部分替换](cgmn-2026-final-remarks.md) · [实际方向的奇偶抵消](cgmn-2026-orientation-parity.md) · [方形图的 Hall 扩展与逐格预算](cgmn-2026-square-extension.md) · [由推论 11 与命题 12 直接推出引理 8](cgmn-2026-augmented-directions.md) |

机器可读条目见 [catalog.json](catalog.json)，其中分别记录来源阅读程度、已有 Lean 证据和未完成工作。

Bhatia–Davis / Murty 共用的有限标量方差试点已验证。Alon 一篇的范围按编号登记，含已核对的取等构造、猜想和使用完整四色证明的 7.5。BKW、Janssen、Matsuo 等及 Cames van Batenburg 等论文的已验证范围分别列于上表。[Alon 的范围及证据](alon-1999-final-sections.md)
