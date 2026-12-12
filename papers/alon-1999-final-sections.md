# Alon（1999）全篇编号对照与末三节证明

作者稿共有 31 个编号条目，其中 29 个结果已在记录的模型下通过 Lean 内核验证。7.1 和 8.4 是原文猜想。7.5 使用 Lean 4.34.0-rc2 联合构建，其余 28 个结果使用项目主工具链。第 10 节在作者稿第 22 页结束，第 23–26 页是参考文献。[作者稿](https://web.math.princeton.edu/~nalon/PDFS/null2.pdf) · [逐编号索引](alon-1999-coverage.json)

## 第 1–3 节的基础

| 作者稿 | Lean 中核对的内容 |
| --- | --- |
| 1.1，第 1 页 | 原系数环嵌入域后，每个坐标多项式在域上分裂。直接在原环上做首一多项式除法，用网格消失证明余式为零。因此即使某个根不在原环中，各乘子也仍在原环中。对非零乘子证明 `deg hᵢ + card Sᵢ ≤ deg f`，这也避免了自然数减法截断。 |
| 1.2 和 2.1，第 2 页 | 坐标集允许无限。逐坐标取恰有足够多元素的有限子集，调用 Antoine Chambert-Loir 在 mathlib 中证明的组合零点定理或逐变量网格消失引理。零个变量也在接口范围内。 |
| 3.1，第 4 页 | 给定素域上的一个公共零点和严格的次数和上界，构造整个素域网格上的零点指示多项式，再减去只在指定点可能非零的坐标乘积。最高次系数为 −1；定理 1.2 给出另一个公共零点。 |

[系数下降与任意网格](../MathPapers/Combinatorics/NullstellensatzFoundations.lean) · [公共零点证明](../MathPapers/Combinatorics/CommonZero.lean) · [固定版 mathlib 基础证明](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Combinatorics/Nullstellensatz.lean)

第 3.2 至 7.2 的既有编号结果和取等条目可由全篇索引定位。7.1 将有限无环多重图的列表边着色问题写成 `Prop`。每条边有独立编号，平行边必须异色。编号定理的证明依赖审计会拒绝任何对 7.1 或 8.4 的引用。[3.2 及前期对照目录](CATALOG.md) · [两项猜想的声明](../MathPapers/Combinatorics/AlonConjectures.lean)

## 第 7 节的三个应用

**7.3，作者稿第 15 页。** Hamilton 圈与覆盖全部顶点的三角形族分别给出循环编号，选圈边和选三角形边保留各自的编号。对正数个三角形，证明中心系数模 4 余 2。符号消去后，每个合格的弦选择恰有两个存留项，合格选择的数目为奇数。再用本地 Alon–Tarsi 定理得到任意三元素列表的合法着色。一个三角形排除了两色，从而普通色数和选择数都恰为 3。原文要求两族边不交，Lean 证明也允许圈边与三角形边有相同端点。空图不享有“恰为 3”的结论。[7.3 的模 4 结论、任意颜色类型和任意顶点编号](../MathPapers/Combinatorics/CycleTriangleTheorem.lean)

奇偶计数复用固定提交的 Erdős 842 源码，其中给出 Fleischner–Stiebitz 定理的 Petrov 型证明。12 个模块从上游的 Lean 4.33 移植到本项目的 4.19。首次构建会取回所列源文件并核对每份的 SHA-256，应用版本适配后再次校验，随后在本地编译。项目工具链和 mathlib 的固定版本保留原值。上游署名见其来源清单，项目统计单列这 12 个依赖模块。[上游计数定理](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos842/SurvivorFibres.lean) · [上游出处](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/data/sources.yaml) · [版本适配与哈希](alon-1999-parity-port.json)

**7.4，作者稿第 15 页。** 平面二部图以有限组合嵌入表示。输入有左右顶点、边、端点旋转、相邻面和全图欧拉等式，连通分量包括孤立点。由欧拉等式和关联矩阵的秩，证明原图的环流恰为对偶图上面势之差。删边后收缩相应的对偶边，得出每个子图的边数至多为其顶点数的两倍。Hall 定理给出最大出度至多 2 的定向，二部图的平衡边集基数均为偶数，最后调用 7.2。对普通有限简单图的公开接口接受球面组合嵌入和任意类型的调色板。实平面连续弧画法到旋转系统的拓扑转换在本项目范围之外。[旋转系统与欧拉公式](../MathPapers/Combinatorics/SphericalRotationColoring.lean) · [对偶和子图密度](../MathPapers/Combinatorics/PlanarDualColoring.lean) · [定向和列表着色](../MathPapers/Combinatorics/ColoringApplications.lean)

原文随后给出紧性例子。对完全二部图 K₂,₄，给左边两点不相交的二元素列表，四个右点的列表逐一封锁左边四种选择。列表大小为 3 时，任取两个左侧颜色，每个右点总能避开它们。因此选择数恰为 3。[K₂,₄ 的下界和上界](../MathPapers/Combinatorics/BipartiteSharpness.lean)

**7.5，作者稿第 15 页。** 对平面三次图，先在三点网格上证明线图多项式的中心系数公式。一个正确三边着色在每个顶点恰用一次中间颜色，因此所有着色的插值权重相同。给定一个与着色无关的球面树–余树证书，可以把三边着色积分为 Klein 四元群上的面颜色。沿边配对消去两端符号，得到每个正确三边着色的相同取值 `(−2)^|V| (−1)^|E|`。于是只要存在一个正确面四色着色，中心系数就非零，7.2 给出列表边色数恰为 3。Lean 的列表用整数标记颜色。对有限图，所有边列表的并集有限，可以用项目中的一般引理把颜色重新编号。四面体给出具体嵌入证书。[有限列表的颜色重编号](../MathPapers/Combinatorics/FiniteColorLists.lean) · [插值和边着色归约](../MathPapers/Combinatorics/CubicEdgeColoring.lean) · [平面同号与 Tait 着色](../MathPapers/Combinatorics/PlanarColorSigns.lean) · [四面体实例](../MathPapers/Examples/PlanarColorSigns.lean)

在 Lean 4.19 的中间引理中，删去任何顶点后仍连通可推出无桥。利用替代路径证明每条边的两侧面相异，再把面四色着色变成三边着色。[图论归约](../MathPapers/Combinatorics/PlaneFourColorBridge.lean)

固定上游的 633 个可约构型与度数 5–11 的七项放电结论共同给出有限平面无桥超地图的四色赋值。联合环境用此证明实例化本地归约，得出无四色参数的结论。输入仍包括三价旋转系统的树–余树证书、亏格为零和逐顶点删除后的连通性。四面体实例明确给出后两项证明。审计还逐层核对从中心系数到列表着色的依赖。[无条件源码](../integrations/fourcolor/FromUpstream.lean) · [固定四色证明](https://github.com/corun1024/4ct/tree/3db71e0a786a1f19be04c5266fe3d06fed216885) · [联合验证证据](../reports/alon-7-5-joint.json)

## 第 8 节的永久式引理

| 作者稿 | Lean 证明与边界 |
| --- | --- |
| 引理 8.1，第 16 页 | 展开仿射行乘积，平方自由最高次单项式恰对应指标置换，系数为永久式。该系数非零时对任意两点网格应用 1.2，所得向量在每一行都避开指定值。 |
| 命题 8.2，第 17 页 | 将序列按剩余类代表元排序。若有连续 p 个相同值，直接取该块。否则构造 p−1 个不相交的不同值对，用全一矩阵的永久式 (p−1)! 和 8.1 指定所选元素之和，再加入最后一个位置。 |
| 引理 8.3，第 18 页 | 用非零域元素编号 p−1 个重复行块，布尔网格给出指标子集。对每个坐标排除目标外的全部 p−1 个数值，同时得到指定目标向量。重复向量仍对应不同位置。 |
| 猜想 8.4，第 18 页 | p 个非奇异方阵组成重复行块，最后 n 行可以自由补全。非零永久式的存在写成独立猜想声明。 |
| 命题 8.5，第 18 页 | 由逐顶点入出度均为 1 的生成子图得到顶点置换；实邻接矩阵的永久式至少有一个正项。8.1 给出每个出邻域所选颜色之和非零。 |

[永久式系数与 8.1](../MathPapers/Combinatorics/PermanentLemma.lean) · [零和子序列](../MathPapers/Combinatorics/PrimeZeroSum.lean) · [加性基与圈覆盖](../MathPapers/Combinatorics/PermanentApplications.lean) · [小素数、空矩阵与重复向量实例](../MathPapers/Examples/PermanentLemma.lean)

第 17 页的一维格点结论也已补齐。对每个正整数 n，先由素数情形作乘法归纳，得到 2n−1 个位置中恰有 n 个的和被 n 整除。为了证明长度最优，用互不相同的格点实现 n−1 个余 0 和 n−1 个余 1 的反例。Lean 中的 `fOne` 直接使用有理质心属于整数的定义，证明 `fOne n = 2*n−1`，包括 n=1 和合数 n。[精确阈值与乘法归纳](../MathPapers/Combinatorics/CompositeZeroSum.lean)

8.1 后的布尔列子集推论，以及在多于三个元素的特征二域上 Jaeger 断言的特例，也已验证。后一证明用行列式等于永久式，再给各坐标两个非零可选值。8.4 后的蕴含则单独形式化为条件命题：若这样的矩阵补全存在，p 组线性基的列向量就能按位置选子集表示任意目标。这条蕴含保留 8.4 为假设。[正文的三个推论](../MathPapers/Combinatorics/PermanentConsequences.lean)

## 第 9 节的五个理想判据

| 作者稿 | 判据与实现 |
| --- | --- |
| 9.1，第 19 页 | 无 k+1 元独立集，当且仅当图多项式属于由 k 个不相交团的图多项式生成的理想。逐变量作贪心赋值并控制首单项式，证明分块 Vandermonde 多项式足以生成对角消失理想。按 Li–Li 的原始约定可有空块。当 k≤n 时，另证所有 k 块均非空也生成同一个理想。其生成元也不要求是 G 的子图。 |
| 9.2，第 19 页 | 不可 k-着色，当且仅当图多项式属于所有 k+1 顶点完全图的图多项式生成的理想。将变量两两识别，除去所有相应线性因子，再对余下变量和系数归纳；对角消失条件和理想成员资格双向成立。任意系数域以及 k=0 均适用。 |
| 9.3，第 19 页 | 对 k>0，在含 k 个相异 k 次单位根的扩域上，以根作颜色。1.1 将理想成员证书下降到原环，覆盖整数、有理数、实数、复数等特征零整环。 |
| 9.4，第 20 页 | 全体变量间的 Vandermonde 乘积排除重复位置，每条边的有符号偏移因子排除距离超过 k 的标号。整数网格上的置换恰是顶点布局；取所有布局的最小值，得到带宽至少 k+1 的充要条件，包括空图。 |
| 9.5，第 20 页 | 三元边的三个符号之和只可能为 ±1 或 ±3。边因子为零恰对应单色边；在所有点的 ±1 网格上应用消失理想判据。结论推到任意特征零交换环。 |

[Li–Li 原文](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/LiandLi2.pdf) · [Lovász 关于对角理想的证明](https://lovasz.web.elte.hu//morepapers/malta) · [9.1](../MathPapers/Combinatorics/IndependentSetIdeal.lean) · [9.2](../MathPapers/Combinatorics/CliqueColorIdeal.lean) · [9.3 和 9.4](../MathPapers/Combinatorics/GraphIdeals.lean) · [9.5](../MathPapers/Combinatorics/HypergraphIdeal.lean) · [系数环与下降](../MathPapers/Combinatorics/IdealCoefficientRings.lean)

五边形验证了 9.1 中“属于理想”和“图自身能分成团”的差别。三元超图一边可二着色，五点全体三元边构成不可二着色的反例。这两个方向分别测试了 9.5 的理想判据。[图理想实例](../MathPapers/Examples/GraphIdeals.lean) · [超图、零和与搜索实例](../MathPapers/Examples/AlonFinalSections.lean)

## 第 10 节与文末

第 21–22 页讨论如何有效地找出存在性证明给出的见证。原文以 6.1 的三正则子图、7.3 的顶点列表着色、7.5 的边列表着色为例，还讨论 9.5 的理想成员证书大小。该节没有新的编号定理。这里记录的是 1999 年文本提出的问题。

项目补充了可执行的有限网格穷举器 `findWitness`。Lean 证明它返回的点满足给定布尔判据，并证明在 1.2 的系数条件下，若测试函数正确计算“求值非零”，搜索一定返回一个见证。候选列表的长度恰为各坐标列表长度的乘积，布尔网格为 2ⁿ；零维有一个候选。项目还把原文的三个搜索例子接到可执行入口。正则子图搜索枚举边的布尔选择，着色搜索枚举各顶点或线图顶点的列表。前两项的完备性分别使用 6.1 和 7.3。平面边着色使用已闭合的 7.5，程序从顶点关联表判断两条边是否相邻。输入列表允许重复，条件是每条边去重后恰有三色。Lean 证明程序返回 `some c`，每条边取到本表中的颜色，且相邻边异色。枚举的候选数是各边原始列表长度的乘积。若有 $m$ 条边且每表恰有三项，候选数为 $3^m$。[平面边着色程序](../MathPapers/Combinatorics/ListColorSearch.lean) · [搜索成功定理](../integrations/fourcolor/FromUpstream.lean)

这一穷举算法的候选数可随边数指数增长。作者稿第 22 页另问能否在多项式时间内求出见证。[三种图见证搜索](../MathPapers/Combinatorics/GraphWitnessSearch.lean) · [已验证的搜索与候选数](../MathPapers/Combinatorics/GridSearch.lean) · [作者稿第 22 页](https://web.math.princeton.edu/~nalon/PDFS/null2.pdf#page=22)

验证命令为 `python3 scripts/verify.py`。机器报告记录项目声明、公理、递归依赖检查、负例和源码哈希；编号覆盖清单另行区分已证条目、条件推论、猜想。[全篇编号清单](alon-1999-coverage.json) · [验证报告](../reports/verification.json)

### 任意三色边列表的算法文献（2026-12-09 核对）

检索针对以下输入和输出。给定二连通三正则平面图及每条边各自的三元素颜色集合，算法须在输入长度的多项式时间内输出合法边着色。本次未找到覆盖这些输入并给出时间界的确定性或随机算法。Alon 在 1999 年作者稿第 22 页提出此问题，又在 2002 年国际数学家大会综述第 130–131 页将其列为开放问题。David Eppstein 对 Alon 2022 年讲座的记录再次提到逐边给定三色列表的搜索问题。二连通条件见 Alon 的两篇原文。[1999 年作者稿](https://web.math.princeton.edu/~nalon/PDFS/null2.pdf#page=22) · [2002 年综述](https://arxiv.org/pdf/math/0212390#page=13) · [2022 年讲座记录](https://11011110.github.io/blog/2022/01/27/open-algorithmic-problems.html)

| 核对的结果 | 对第 10 节问题的适用范围 |
| --- | --- |
| Goddyn–Spencer，2012 年预印本，定理 1.1、引理 2.1 和第 6 节 | 无桥时定理给出任意逐边三色列表的可着色性。证明利用非零系数推出存在性，文中未给出从输入列表提取着色的多项式时间界。[预印本正文](https://arxiv.org/pdf/1210.7944#page=2) |
| Borodin–Kostochka–Woodall，1997 年，定理 3、4 | 对二部多重图，定理 3 的构造可处理三正则图上每边三色的输入。定理 4 覆盖非二部多重图，但在两个端点度数均为三时，其列表长度条件为四。二连通三正则平面图可以含三角形，例如四面体图。[论文正文](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf) |
| Inoue 等，2026 年 10 月预印本，定理 1 | 线性时间界针对平面图的普通顶点四色。对偶变换可以得到共用三种颜色的边着色。若四面体的一对对边给定互不相交的三色列表，普通三边着色让这两条边同色，任何全局颜色重命名都无法同时满足这两个列表。[预印本定理 1](https://arxiv.org/abs/2610.39753) |

### 二部图特例的构造和复杂度

Borodin、Kostochka 和 Woodall 的《List Edge and List Total Colourings of Multigraphs》发表于 1997 年的 *Journal of Combinatorial Theory, Series B* 71 卷，第 184–204 页。本项目按期刊版第 187–188 页的引理 1.1、定理 1、推论 1.1 及定理 2 的正则特例实现。定理 3 陈述在第 188 页，证明从第 189 页开始。它还允许边的列表长度随两个端点的度数变化。这里每条边输入三个不同的标签。[期刊正文第 187 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=4)

输入按边编号给出左、右端点表。左右两侧分别编号，同一对端点可以出现多次。输出向量与输入使用相同的边编号。正确性定理适用于最大度至多三的二部多重图，因而涵盖三正则、非连通、非平面以及空图。执行程序只读取端点和颜色列表，度数和列表大小条件用于证明。[算法入口和定理](../MathPapers/Combinatorics/BKWAlgorithm.lean) · [可执行实例](../MathPapers/Examples/BKWListColoring.lean)

1. 先为边编上三个普通颜色作为秩。原文定理 2(b) 通过反复取匹配得到普通着色。这里用二部图的交错路算法实现这一准备步骤。逐条插边，在左、右端点各找一个缺失秩，交换左端可达分支中的两个秩，再给新边赋秩。Lean 证明右端点在分支之外，并证明换色保持先前所有边的合法性。[参考着色证明](../MathPapers/Combinatorics/BKWReference.lean)
2. 同一左端点处，大秩边“看到”小秩边，同一右端点处方向相反。每条边最多看到两条边。对当前允许某个颜色的边，每个左端点提出秩最小的边。若两个提案在右端点冲突，删去其中秩较小者，再递归求匹配。原文删去冲突右端点所有候选边中秩最小的一条，这里只在相互冲突的提案中选一条秩较小者。保留下来的较大提案要么进入匹配，要么在同一右端点看到更大秩的匹配边，故被删边也受到该匹配覆盖。[吸收匹配证明](../MathPapers/Combinatorics/BKWKernel.lean)
3. 按定理 1，把当前颜色分给匹配里的全部边。从其余边的列表中扣除此色时，每条能用此色而未入选的边都少看到至少一条待着色边。由此维持“剩余颜色个数严格大于还能看到的边数”。所有输入颜色处理完毕后，每条边均已着色。[逐色分配证明](../MathPapers/Combinatorics/BKWListColoring.lean)

设边数为 $m$。`BKWAlgorithm.solve` 返回输出向量，`BKWAlgorithm.execute` 还给出该次执行的计时函数。顺序模型按元素扫描列表，逐项计入短路比较、向量读写和结果物化。端点编号和颜色相等测试按单位成本计算。任意自定义标签的比较开销取决于其实现。提取输入中至多 $3m$ 个标签、普通三边着色、每轮的匹配搜索以及写出最终结果均纳入计时。一次匹配至多删去 $m$ 条边，每次比较至多两层边列表。普通着色的每次插边至多进行 $m$ 轮可达性更新。Lean 证明同一程序的计时值至多为 $2000(m+1)^4$。原文第 190 页在讨论定理 4 的算法时，明确指出引理 1.1 和 3.1 的两个过程均为多项式时间。这里的四次上界和常数针对本项目的顺序操作模型。`solve` 只返回颜色向量。额外调用 `clock ()` 可以读取模型步数，计数器自身的运行开销和特定 Lean 编译器的机器指令数在此界的范围之外。[计时模型](../MathPapers/Combinatorics/BKWMachine.lean) · [初始着色的计时](../MathPapers/Combinatorics/BKWReferenceTime.lean) · [匹配搜索的计时](../MathPapers/Combinatorics/BKWKernelTime.lean) · [总时间界](../MathPapers/Combinatorics/BKWAlgorithm.lean)

以下输入有三条平行边。把代码存为项目根目录的 `Demo.lean` 后，执行 `bash scripts/lake.sh env lean Demo.lean` 即可按边号查看输出和计时。

```lean
import MathPapers.Combinatorics.BKWAlgorithm

open MathPapers.Combinatorics.BKWReference MathPapers.Combinatorics.BKWListColoring
open MathPapers.Combinatorics.BKWAlgorithm

def G : Graph 3 := ⟨#v[0, 0, 0], #v[0, 0, 0]⟩
def L : Lists 3 ℕ := #v[#v[0, 1, 2], #v[1, 2, 3], #v[0, 2, 3]]

#eval (solve G L).toList       -- [2, 1, 0]
#eval (execute G L).clock ()   -- 1583
```

一般二部多重图允许每条边按自己的两个端点度数确定列表大小。项目另行验证了 Borodin–Kostochka–Woodall 定理 3 的单色及多重需求结论，包括引理 3.1 的极小邻集和匹配构造。对多重需求，原文定理 1 和推论 1.1 允许每条边从至少 $t\max(d(u),d(v))$ 种颜色中选出 $t$ 种，相邻不同边的选择不交。[定理 3 的文献笔记和程序](borodin-kostochka-woodall-1997.md)

BKW 定理 4 将列表着色扩展到一般无自环多重图，使用引理 4.1、贪心割及二部子图算法。三正则时其逐边门槛为四个不同颜色。Alon 第 10 节提出的平面三正则问题要求每条边只有三个可选颜色。[局部界与文献对照](borodin-kostochka-woodall-1997.md)

BKW 第 5 节的定理 7 及推论 7.1、7.2 给出稀疏条件下的构造。对平面最大度三的图，推论 7.1 的三列表边着色门槛要求围长至少十。它不能覆盖所有三正则平面图。[两种稀疏条件与曲面门槛](borodin-kostochka-woodall-1997.md)

BKW 第 6 节定理 8 在非负欧拉特征的曲面上给出结构性结论。对嵌入的非空简单图，最小度至少为 2 时，搜索得到轻边、2-交替圈或 3-交替子图。轻边的端点度和至多 13。[定理 8 的放电证明与构形搜索](borodin-kostochka-woodall-1997.md#第-6-节定理-8)

BKW 定理 9 从这三类构形得到两种多项式时间着色算法。度数上界 $\Delta\ge12$ 时，边列表需要 $\Delta$ 个不同颜色，全着色的顶点和边列表各需 $\Delta+1$ 个。该门槛高于本节三正则平面图问题的最大度 3。[构造、边界及时间界](borodin-kostochka-woodall-1997.md#第-6-节定理-9)

BKW 第 7 节定理 C、D 进一步给出二部和一般多重图的列表全着色。它们从推论 5.1、5.2 得到，并允许顶点列表短于边列表。两条同名猜想的列表门槛另有登记。[定理、猜想与算法对照](borodin-kostochka-woodall-1997.md#第-7-节定理-cd)

对全着色，BKW 定理 C 后的完全二部图反例说明，边列表降为 $\Delta$ 色时，顶点列表增加任意固定常数都不足以保证成功。即使各顶点和边统一有 $\Delta+1$ 色，四圈也可失败。[两组列表的构造与不可着色性](borodin-kostochka-woodall-1997.md#定理-c-后的完全二部图反例)

在第 10 节的 BKW 后续工作中，猜想 C 的混合列表预算已在所有简单 $K_{2,n}$ 上得到验证。[完全二部图特例及后续文献](matsuo-zhou-nishizeki-2007.md)

2026 年预印本引理 8 的行列式证明把组合零点定理用于扩充全图，并通过补点得到所有正的非方形完全二部图上的 BKW 猜想 C。[论文与证明对照](cgmn-2026-lemma-8.md)

这项后续工作还给出正则图替换构造的普通全色数 $t+1$、共同列表的块内颜色约束，以及由引理 8 推出的列表全色数上界 $t+2$。[命题 3、7、引理 4 与推论 5](cgmn-2026-replacement.md)

CGMN 的替换图由命题 6 的坏列表补齐，定理 2 的两种全色数相差一。其二部反例族在顶点与边上统一使用较短的列表，BKW 猜想 C 的混合门槛另有登记。[细分引理、主定理与具体二部族](cgmn-2026-exact-gap.md)

[平衡 K₃,₃ 的混合预算及两种边界](bkw-three-three.md)已有独立的整数系数证书。BKW 猜想 C 的局部补充给出了[单岸条件](bkw-local-shore.md)与[矩形子图及分量条件](bkw-rectangle-subgraphs.md)。CGMN 第 5 节的[色数比较与二部差距](cgmn-color-gap.md)也已验证。

CGMN 第 5 节证明包含细分支撑的子图仍有一色差距，并给出部分替换时的列表下界与普通着色障碍。[两个构造及其边界](cgmn-2026-final-remarks.md)

在由边不相交的团组成的图上，给定全图出度，非分团传递的偶方向与奇方向可以逐一配对。唯一分团传递方向使两种计数恰差一，从而由 Alon–Tarsi 定理得到列表着色。[实际方向的奇偶抵消](cgmn-2026-orientation-parity.md)

对猜想 C，支撑森林有可执行的贪心算法和精确的普通及列表全色数。单侧预着色和二部支撑度条件还给出两个充分条件，后者包括任意重数的偶多重圈。[森林](bkw-forest.md) · [单侧预着色](bkw-shore-precolor.md) · [偶多重圈与支撑度](bkw-support-lists.md)

BKW 猜想 C 可归约至底层简单图的 2-核。若核可二分且每个核顶点的度数与不同核邻点数之和至多为 D+2，则完整多项式算法从顶点 D+2 色、边 D+1 色的列表构造全着色，适用于任何全图度数上界 D。[2-核归约及其列表全着色](bkw-core-lift.md)

BKW 猜想 C 的共同边调色板和逐点调色板情形有可执行的顶点优先求解器。任意列表下，还验证了一岸各点至多相接一条高端点边的情形，包括唯一最大度顶点处无平行边的二部多重图。[紧边调色板及唯一最大度顶点](bkw-edge-palette.md)

底层简单图顶点两色可选时，边列表的局部门槛为两个端点度数的最大值，顶点列表只需度数加二。已验证整族偶长 θ 图、2-核回填和完全二部图的两个边界。[两色可选支撑图](ert-two-choosability.md)

在完全二部图 K₄,₄ 上，两岸列表至少分别含四、六个颜色且每条边至少含五个颜色时存在全着色。内核核定总图多项式系数为 +576，并核验两个统一预算的下端反例。[四阶方形的列表全着色](bkw-four-four.md)

[方形图的 Hall 扩展与逐格预算](cgmn-2026-square-extension.md)

[由推论 11 与命题 12 直接推出引理 8](cgmn-2026-augmented-directions.md)

[六点以内的简单二部图、逐岸矩形预算与平衡图限制](bkw-small-bipartite.md)

[正则二部图的剩余顶点列表、七组三元组与精确预算](bkw-regular-residual.md)

在完全二部图 K₅,₅ 上，顶点七色、边六色足以作任意列表全着色。两岸预算还可取六、七，对角匹配的边可取五。内核验证循环范数、模五系数四和两个统一预算的下端反例。[五阶方形的列表全着色](bkw-five-five.md)

[素数阶的折叠多项式系数](bkw-prime-folded-coefficient.md)

对任意素数 p，完全二部图的两岸均为 p 点，列表全着色可用顶点 p+2 和边 p+1 的预算。循环轨道的系数同余给出匹配边可减到 p 的加强式。[素数阶完全二部图的列表全着色](bkw-prime-square.md)

[任意部分匹配的素数阶列表预算与三颗星反例](bkw-arbitrary-matching-lists.md)

两岸各六个顶点时，七阶归约拉丁方有符号差 276480 给出图系数 199065600。左岸六色、右岸八色、每条边七色可保证列表全着色。[六阶完全二部图的列表全着色](bkw-six-square.md)

[三色列表二部反例的最小阶与方形图的精确预算](hmt-three-choosability.md)

[二部列表反例阶数递推和具体的 40、304 阶列表](hmt-recurrence.md)

[非对称列表的乘积门槛及八点以内的全着色应用](ack-asymmetric-threshold.md)

[固定调色板的推论 1.1、1.2 与方形图的精确顶点预算](hmt-fixed-palette.md)

[八个顶点以内简单二部图的猜想 C 混合预算、立方体和两份系数证书](bkw-eight-vertices.md)

[任意正阶的整数折叠系数与复合模数边界](bkw-integer-folded-coefficient.md)

[素数阶方图的可执行求解器、输入长度界和分量限制](bkw-prime-solver.md)

[任意实际颜色的素数阶和非方形求解器与参数化费用](bkw-named-lists.md)

[九点以内的混合列表预算、五种缺列型与小核连通分量](bkw-nine-vertices.md)

[矩形图的三角边列表、逐行短边与可执行列选择](cgmn-triangular-lists.md)

[十点三正则宿主的混合列表全着色和普通全色数](bkw-ten-cubic-hosts.md)

[部分替换图的外部着色延伸、列表上界与精确色数](cgmn-partial-upper.md)

[任意阶小核分量的原色求解、分量局部预算及多项式成本](bkw-component-solver.md)

[十点三度简单二部图、五宿主分类与核分量推论](bkw-ten-subcubic.md)

[十点高次数简单二部图、四点岸及 ACK 命题 19 的二色阈值](bkw-ten-high-degree.md)

[矩形上任意 t−1 个短列表与全长列的密度条件](cgmn-short-density.md)

[替换图上连接边的损失计数、关联边分配与局部预算求解](cgmn-connector-budgets.md)

[六阶矩形的分岸列表、分量独立方向与核外逐点预算](bkw-six-core-profile.md)

[十点皇冠图的五色列表全着色](bkw-crown-five.md)

[奇素数阶幂等拉丁方的行列符号和与两次平移归约](bkw-prime-crown-excess.md)

[奇素数阶皇冠图的精确列表全色数](bkw-crown-general.md)

[四点岸、最大度至多四的简单二部图与四乘六的三类构形](bkw-four-shore-degree-four.md)

[皇冠图多项式的精确系数与奇素数整除次数](bkw-crown-exact.md)

[四阶幂等拉丁方分类与立方体图系数核对](bkw-crown-four.md)

[一至五阶皇冠图的统一界与二阶例外](bkw-crown-boundary.md)

[十点简单二部图归约到一个十九边宿主与稠密情形](bkw-ten-five-reduction.md)

[奇素数加一阶皇冠图与拉丁方升阶](bkw-crown-plus.md)

[任意阶的四点岸、列表缺额与度数和阶数的充分条件](bkw-four-width.md)

[素数阶及升一阶皇冠图的系数模素数平方](bkw-crown-residue.md)

[二元列表的一单位缺额精确门槛与十七点全着色应用](ack-binary-deficit.md)

[皇冠图系数与幂等方符号和的素数整除分类](bkw-crown-divisor.md)

[十九边五乘五宿主图的六点差分证书与列表全着色](bkw-host-four.md)

[十点以内全部简单二部图的列表全着色及二核分量推论](bkw-ten-final.md)

[补图完美匹配与正则二部端点表的精确列表界](bkw-crown-host.md)

[皇冠图嵌入的 Hall 障碍与无四圈推论](bkw-crown-hall.md)

[简单支撑 2-核统一列表回填与饱和平行边束判据](bkw-crown-core.md)

[任意无自环多重图两种全色数的 2-核精确公式](bkw-crown-numbers.md)

[CGMN 差距二问题的 2-核归约与最小阶见证条件](bkw-crown-witness.md)

[无跨边分割的全色数公式与最小阶见证的连通性](bkw-crown-split.md)

[差距二极小见证的单边回填与度和限制](bkw-crown-edge.md)

[十一点以内及任意阶五点岸的最大度至多三情形](bkw-eleven-cubic.md)

[全冲突图删项连通性、列表界与极小见证逐点度下界](bkw-crown-brooks.md)

[平行边重数修正与等号分支的单边结构](bkw-crown-multi.md)

[局部团的 Hall 补色与极小见证的逐边重数上界](bkw-crown-bundle.md)

[十一点以内最大度五的混合列表预算](bkw-eleven-five.md)

[十一点以内最大度四的十五表等价归约](bkw-eleven-four.md)

[Juvan–Mohar–Škrekovski 引理 3.2 的带半边圈及精确系数](jms-cycle-halfedges.md)

[Juvan–Mohar–Škrekovski 引理 3.3 与任意圈长的单半边预着色](jms-thick-halfedges.md)

[三圈半边两两异色与四圈两组相对半边异色](jms-small-halfedges.md)

[三正则简单图的最短圈、外邻点重合与完整行标](jms-ring.md)

[按共享圈外点数统一最短圈局部列表全着色](jms-pattern.md)

[三正则最短圈的五列表回填与极小差距见证的度下界](jms-paste.md)

[定理 3.1 次三次无环多重图含半边的五列表全着色及紧性](jms-bound.md)

[十一点最大度四的双二度列四表](bkw-eleven-easy.md)

[推论 3.1 的最短圈局部动态规划与扫描时钟](jms-dp.md)

[无立即折返的闭合游走与最短支撑圈搜索](jms-walk.md)

[三类删行后的可执行局部回填与五对象枚举上界](jms-local.md)

[次三次无半边多重图的可执行五列表全着色与整图正确性](jms-run.md)

[含半边的次三次图五列表全着色程序与逐项贪心补色](jms-half.md)

[推论 3.1 次三次图五列表全着色整图扫描时钟与多项式界](jms-time.md)

[十一点最大度四的单二度列六表](bkw-eleven-single.md)

[十一点以内最大度四的混合列表预算](bkw-eleven-high.md)

[十一点以内全部简单二部图的列表全着色及二核分量推论](bkw-eleven-final.md)

[任意可判等颜色的含半边五列表程序与长列表线性预处理](jms-codec.md)

[混合预算下的删点核、逐项保色回填与次三次剩余图判据](bkw-threshold-kernel.md)

[混合预算下的删点核算法、剩余图着色和顺序扫描时间界](bkw-threshold-kernel-run.md)

[支撑二核每分量至多一个分支点的二部多重图](bkw-bouquet.md)

[二部多重图的同岸多中心指定色和半度边界](bkw-hubs.md)

[一岸支撑度至多二的二部多重图与单调投影](bkw-two-bank.md)

[混合核降度判据、稳定图等价归约与反例必要条件](bkw-threshold-kernel-stable.md)

[混合预算下的独立低度集批量回填与交替构形排除](bkw-threshold-kernel-alt.md)

[允许删去侧内部边的混合回填与高阶顶点诱导图判据](bkw-threshold-kernel-general.md)

[边预着色扩张、高度顶点支撑稀疏判据与四点界](bkw-threshold-kernel-vertex.md)

[一岸至多三点的二部多重图、三列饱和与指定边色](bkw-three-bank.md)

[高度支撑的五点分量界与固定边着色延拓的六点障碍](bkw-threshold-kernel-ert.md)

[固定边色延拓的充要条件、正则图等价与三乘三精确边表界](bkw-threshold-kernel-fixed.md)

[最高度顶点的精确余量归约、次三次图等价与四度分量判据](bkw-threshold-kernel-valent.md)

[满度集合外含圈分量的度列表回填与四度局部判据](bkw-threshold-kernel-slack.md)

[同时补齐全部亏度的两份拷贝构造与猜想 C 的三正则归约](bkw-threshold-kernel-double.md)

[四点岸多重图的匹配预着色及 Hall 缺额归约](bkw-four-bank.md)

[次三度二部多重图中相邻双重束的混合表回填](bkw-threshold-kernel-chain.md)

[单个双重束的精确补色障碍和邻点度数归约](bkw-threshold-kernel-corner.md)

[共有外邻点的两个双重束同步补色及进一步归约](bkw-threshold-kernel-fork.md)

[四点岸三难列的横截组、共同色与剩余预算](bkw-four-disjoint.md)

[四点岸三难列且至多两行饱和的多重图](bkw-four-two.md)

[四点岸三难列的非饱和行与列约束](bkw-four-mixed.md)

[双重束的顶点计数、稀疏界及十行以内的混合表全着色](bkw-threshold-kernel-pack.md)

[分离双重束覆盖全部三度点时的全着色及取等排除](bkw-threshold-kernel-tight.md)

[双重束外三度点的分岸回填和十一行以内特例](bkw-threshold-kernel-rest.md)

[八点单束三正则图的保色构造与九点或十三行以内特例](bkw-threshold-kernel-cube.md)

[四点岸三难列含非饱和行的全着色](bkw-three-full.md)

[四点岸三难列与可成批补色的易列](bkw-detach.md)

[四点岸三难列的非空易列数与度数界](bkw-sparse-tail.md)

[指定双边束的预留延拓、十四边界及十点归约](bkw-threshold-kernel-hold.md)

[四点岸每行须至少接触两个难列](bkw-hard-contact.md)

[十点单束的两种局部列表着色引理](bkw-threshold-kernel-theta.md)

[四点岸三难列的公共邻行与九条邻接下界](bkw-contact-star.md)

[十点三正则双边束与十一点以内的混合表宽定理](bkw-threshold-kernel-ten.md)

[三度点的二核、剩余反例密度与十五边界](bkw-threshold-kernel-fifteen.md)

[四点岸三难列的三条公共邻行与十一对邻接下界](bkw-triple-contact.md)

[四点岸三难列的十二对邻接归约](bkw-full-contact.md)
