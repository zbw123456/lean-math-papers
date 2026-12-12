# Lean for Math Papers · 数学论文形式化项目

把近几十年的数学论文逐步转化为 Lean 4 可以检查的定义、公式和定理。
每个成果都要回答：**来自哪篇论文、保留了哪些假设、具体证明了什么、如何复现验证。**

初始检索范围约为 1990—2026 年，当前首批 11 篇候选实际覆盖 1999—2024 年。
用户已确认优先做**不等式、组合数学和代数**；概率作为不等式的应用方向，逐步积累有限集、有限域与多项式工具。

## 从哪里看

- [论文目录](papers/CATALOG.md)：11 篇初选论文、原始来源与优先级。
- [路线与验收标准](docs/ROADMAP.md)：后续阶段、论文处理流程和状态含义。
- [首个试点的原文对照](papers/bhatia-davis-2000.md)：Bhatia–Davis / Murty 方差界及范围说明。
- [Lean 主证明](MathPapers/Probability/BhatiaDavis.lean) 和 [边界实例](MathPapers/Examples/BhatiaDavis.lean)。
- [组合条目的原文对照](papers/alon-1999.md)：Alon（1999）定理 3.2 的多项式证明、推论与边界实例。
- [受限和的原文对照](papers/alon-1999-restricted-sums.md)：第 4 节定理 4.1、次数条件与关键系数引理。
- [两两不同元素的和](papers/alon-1999-distinct-sums.md)：命题 4.2、引理 4.4 的 Vandermonde 系数公式及依赖审计。
- [二元 Erdős–Heilbronn 界](papers/alon-1999-erdos-heilbronn.md)：定理 4.3、子集缩减、饱和与小基数边界。
- [一般集合族受限和](papers/alon-1999-general-restricted-sums.md)：定理 4.5 的下界、基数序列缩减，以及对每组允许基数取等的区间构造。
- [同一集合的 s 元受限和](papers/alon-1999-fixed-cardinality-sums.md)：定理 4.6、常值贪心公式、选择大小边界与整数减法。
- [乘积限制受限和](papers/alon-1999-product-restricted-sums.md)：命题 4.7、`ab≠1` 的限制多项式、二项式系数、饱和与单元素边界。
- 第 5 节定理 5.1 的有限域与多项式证明见[向量空间的 Hopf–Stiefel 下界与初始段取等](papers/alon-1999-vector-space-sums.md)。
- 第 6 节定理 6.1 的布尔网格多项式、关键系数和非空正则子图见[原文对照与证明](papers/alon-1999-regular-subgraph.md)。
- 第 6 节命题 6.2 的容斥求和、团数整除和严格阈值见[原文对照与证明](papers/alon-1999-clique-divisibility.md)。
- 定理 6.3 的坐标翻转、作者稿中的符号校正与取等构造见[立方体的超平面覆盖](papers/alon-1999-hypercube-cover.md)。
- 第 7 节定理 7.2 的欧拉边集计数、逆序边符号与整数列表着色见[Alon–Tarsi 定理](papers/alon-1999-list-coloring.md)。
- [Alon 全篇编号与验证范围](papers/alon-1999-final-sections.md) 涵盖基础定理、7.3–7.5、永久式、第 9 节五个理想判据和第 10 节算法问题。
- [机器验证报告](reports/verification.json)：构建状态、逐项公理依赖和源码 SHA-256。

## 首个试点

对有限实数族、非负权重及区间界，假设

\[
\sum_i w_i=1,\quad m\le x_i\le M,\quad
\mu=\sum_iw_ix_i,\quad V=\sum_iw_i(x_i-\mu)^2.
\]

证明

\[
V\le(M-\mu)(\mu-m)\le\frac{(M-m)^2}{4},
\]

并给出差值恒等式、含零权重的等号条件以及等权样本接口。
主文件有 8 个定理，边界文件有 4 个定理，另有 2 个定义；它们共用一个数学试点，不等于完成 12 篇论文。

本项目仅覆盖这个有限标量结果，尚未形式化整个 Bhatia–Davis 论文的矩阵/算子部分。
mathlib 已有一般概率空间版本；此处采用有限求和证明，不声称首次形式化。

## 第二个条目：组合与代数

Alon（1999）作者稿的定理 3.2 给出素数模数下的和集界：

\[
|A+B|\ge\min\{p,|A|+|B|-1\},\quad A,B\ne\varnothing.
\]

[多项式证明](MathPapers/Combinatorics/CauchyDavenportPolynomial.lean) 按原文完成了鸽巢情形、扩充和集、消失多项式、最高次系数及其模素数非零证明，最后应用 mathlib 的组合零点定理导出矛盾。
[公共接口](MathPapers/Combinatorics/CauchyDavenport.lean) 及两个推论均使用这条新证明，没有调用现成的和集定理。
[六个实例](MathPapers/Examples/CauchyDavenport.lean) 检查可取等、假设必要性、最小素数、稠密分支和零次空乘积。

第 4 节的[定理 4.1](MathPapers/Combinatorics/RestrictedSums.lean) 也已完成：若 `m = ∑cᵢ − deg h ≥ 0` 且
`(∑Xᵢ)^m h` 中 `∏Xᵢ^cᵢ` 的系数非零，则 `h` 非零的网格点所形成的受限和至少有 `m + 1` 个，进而 `m < p`。
证明补齐了重复根列表、最高次系数保持和网格消失引理；核心论证还适用于任意整环中的有限网格。
[七个检查](MathPapers/Examples/RestrictedSums.lean) 覆盖零次情形、非恒定限制取等、重复补根与系数假设的必要性。

命题 4.2 也已完成：对非空、基数两两不同的 `n` 个集合，若总基数不超过 `p + binom(n+1,2) − 1`，
则两两不同代表元的和至少有 `∑|Aᵢ| − binom(n+1,2) + 1` 个。
本地证明补齐了引理 4.4 的 Vandermonde 系数公式，再调用定理 4.1；新增九个系数、边界及取等检查。

定理 4.3 已从命题 4.2 推出：同一集合的两个不同元素所形成的和至少有 `min(p, 2|A|−3)` 个。
证明补齐删点、临界子集缩减与饱和情形；空集、单点、两点和素数 2 的边界均已处理。
同时提供自然数版本和保留原文整数减法的接口，新增九个边界、取等与反例检查。

定理 4.5 的下界已从命题 4.2 推出：按式 (7) 构造 `b′₀=b₀`、`b′ᵢ=min(b′ᵢ₋₁−1,bᵢ)`，末项为正时得到
`min(p, ∑b′ᵢ−binom(k+2,2)+1)` 的一般集合族下界。
证明补齐阶梯下界、逐项减一、精确目标总和与独立子集选择；新增 13 个检查。
所有允许参数的取等构造也已验证。取每个集合为对应基数的模素数初始区间，排序代表元给出匹配上界。[普遍取等证明](MathPapers/Combinatorics/GreedySharpness.lean)

定理 4.6 已从定理 4.5 推出：同一集合中 `s` 个两两不同元素的和至少有 `min(p, s|A|−s²+1)` 个。
证明补齐常值贪心公式、相邻三角数恒等式、`s>|A|` 的空和集与非正整数界；同时覆盖 `s=0`、单项、全基数及饱和，新增 14 个检查。
全局自然数接口使用 `s|A|+1−s²`，先加一再作截断减法。

命题 4.7 已直接从定理 4.1 推出：满足 `ab≠1` 的和至少有 `min(p, |A|+|B|−3)` 个。
证明使用 `h=X₀X₁−1`，补齐二项式系数及非零性、缩减到总基数 `p+3` 的饱和证明，以及单元素侧的删逆元估计，新增 17 个检查。

取等分类覆盖所有非空基数。两侧基数至少为 2 时，仅有模 2 的 (2,2) 和模 3 的 (2,3)、(3,2) 三个例外。[取等定理和构造](MathPapers/Combinatorics/ProductSharpness.lean)

定理 5.1 已对任意维素域向量空间验证。程序计算式 (8) 的最小次数，证明网格乘积的关键系数为二项式系数，并经有限张成空间将域上的下界传回原空间。取等证明给出了两个坐标初始段的和集等式，并在每个能容纳给定基数的空间中构造达到下界的集合对。

定理 6.1 已对允许平行边的有限无自环图验证。布尔网格上的非零点选出非空边集，所有选中端点的度数恰为素数 `p`。加倍三角形给出平均度等号处的反例。

命题 6.2 已用容斥多项式验证。按团重排求和证明每个相交的团只计一次。对每个素数及正团阶，项目另证阈值等号处存在反例。

定理 6.3 已对任意指定漏点验证。覆盖其余布尔顶点至少需 `n` 个实仿射超平面，逐坐标取与漏点相对的面即可达到此下界。

定理 7.2 已从图多项式的整数系数推出。给定定向后，若偶欧拉边集和奇欧拉边集的数量不同，则给每个顶点任意指定一个比其出度多一种颜色的列表，都能从中选出合法着色。

全篇 31 个编号中，29 个结果在所列模型下通过内核检查，7.1 和 8.4 为原文猜想。推论 7.5 在上游四色定理的 Lean 4.34.0-rc2 环境中完成，调用者只需提供图和嵌入假设。[逐项清单](papers/alon-1999-coverage.json) · [7.5 联合验证报告](reports/alon-7-5-joint.json) · [主项目验证报告](reports/verification.json)

## 复现

在项目根目录执行：

```bash
python3 scripts/verify.py
```

该命令在 Lean 4.19 主项目中执行 `lake build` 和 `#print axioms`，并将联合报告中的原始及移植源码哈希与当前文件逐一比对。独立的联合构建检查 633 个构型、推论 7.5 及第 10 节平面边列表着色搜索的完备性。[联合验证的复现步骤](integrations/fourcolor/README.md)

只接受 `propext`、`Classical.choice`、`Quot.sound` 这些标准基础公理；排除占位证明和额外公理。
同时递归检查 Alon 定理 3.2、4.1 及接口的证明依赖，要求到达组合零点定理，并拒绝现成和集定理及其模块。
定理 4.1 还必须依赖本地的三个关键引理，并且不依赖此前的 Cauchy–Davenport 证明。
命题 4.2 必须依赖定理 4.1 与已证明的 Vandermonde 系数公式；系数推导也单独审计。
定理 4.3 必须继续依赖命题 4.2，以及二元删点、子集缩减、饱和与小基数处理。
定理 4.5 必须依赖命题 4.2，以及一般子集选择、严格递减序列的精确总和缩减和贪心递推。
定理 4.5 的取等证明还须到达区间的基数、排序上界和已验证的整数下界。
定理 4.6 必须依赖定理 4.5 的整数接口、常值贪心公式、总和化简，以及零选择和过大选择的边界证明。
命题 4.7 必须直接依赖定理 4.1，且包含限制多项式、二项式系数提取、饱和缩减与单元素边界；它不能借用此前的其他本地和集下界。
定理 5.1 的下界须到达有限张成空间、有限域模型和网格多项式。其后的初始段取等须独立到达两个集合包含及相应的无进位引理，原空间的最小值须同时到达取等构造和本地下界。
定理 6.1 的独立审计检查平方自由系数、组合零点定理、非空边集和端点度数，并检查传递依赖中的外部正则子图定理。
定理 6.3 的审计追踪坐标翻转、原点消去、关键系数和组合零点定理，并单独核验坐标面构造独立于下界。
定理 7.2 的审计检查边集展开、逐点入出度平衡、整数系数差与顶点编号符号，以及整数网格给出的合法着色。
验证自动运行 2733 个临时负例，确认导入旧和集模块或省略必要证明步骤会被拒绝。
失败会把报告状态改为 `failed`，不会保留旧的成功标记。报告只对其中记录的源码哈希有效。
声明与论文语义是否一致仍要查看人工对照说明。

单独构建或打开 Lean 环境：

```bash
bash scripts/lake.sh build
bash scripts/lake.sh env lean MathPapers/Probability/BhatiaDavis.lean
```

## 工具链与新环境

- Lean：`leanprover/lean4:v4.19.0`。
- mathlib：`c44e0c8ee63ca166450922a373c7409c5d26b00b`，对应 `v4.19.0`。
- 其余依赖：见 `lake-manifest.json`，不要删除锁文件来获得“最新版本”。

这是一套可复现基线，不声称为最新发行版。当前 Mac 的工具链安装在项目 `.tools/` 中，
没有修改全局 shell 配置。由于启动时磁盘空间不足，Lean 和依赖库的 `.olean` 使用 macOS 透明压缩，
压缩前后逐文件核对过 SHA-256；安装过程中暂时移除的静态原生库和编辑器元数据现已从官方发行包恢复。

其他机器先按 [Lean 官方安装说明](https://lean-lang.org/install/) 安装 elan。
`scripts/lake.sh` 在本地工具链不存在时自动使用 PATH 中的 Lake。然后运行：

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 bash scripts/lake.sh update
bash scripts/cache.sh
python3 scripts/verify.py
```

首次构建 7.3 时会读取固定提交的 12 份奇偶证明源文件，逐文件核对上游与移植后的 SHA-256 后本地编译。原始文件缓存在 `.tools/alon-parity-sources/`，可供离线重建。见[移植清单](papers/alon-1999-parity-port.json)。

安装需要网络和磁盘空间。缓存脚本获取当前条目及审计负例的依赖，并通过 Lean 解释执行缓存工具；
旧 Cauchy–Davenport 模块仅用于必须被拒绝的导入负例，不进入接受的数学证明。
扩展论文时需同步增加导入与缓存范围。初次安装曾遇到磁盘不足，应先检查可用空间，避免无需求地下载全量 mathlib 缓存。
论文 PDF、下载工具链及依赖缓存不纳入 Git；原始链接保存在论文目录中。

2026-11-22 的构建及下载缓存已另存于[私有缓存仓库的 Release](https://github.com/zbw123456/lean-math-papers-cache/releases/tag/cache-2026-11-22)。
本地清理后，在平台、源码及依赖版本均匹配的原项目中运行 `python3 scripts/restore-cache.py` 即可下载并恢复；
脚本核对归档和全部文件的 SHA-256，拒绝覆盖已有缓存目录。备份摘要保存在 `reports/cache-backup.json`。
清理保留 Lean 工具链、依赖源码及奇偶证明原始文件；再次验证前须恢复缓存，或运行 `bash scripts/cache.sh` 重新获取。

## Alon 作者稿的文末

第 10 节讨论如何在多项式时间内寻找见证。项目实现的穷举器有正确性和完备性归约，布尔网格候选数为 2ⁿ。平面边列表着色程序从三价关联表和颜色列表计算着色。联合构建用 7.5 证明它总能为满足图假设且每表有三种不同颜色的输入返回合法解。[第 7–10 节与实例](papers/alon-1999-final-sections.md) · [7.5 复现步骤](integrations/fourcolor/README.md)

第 10 节的二部图特例已有多项式时间实现。输入左右端点表和每边三个不同颜色后，程序直接返回边着色向量。顺序扫描模型把初始普通边着色和最终写出都计入，$m$ 条边的时间上界为 $2000(m+1)^4$。[Lean 算法](MathPapers/Combinatorics/BKWAlgorithm.lean) · [文献与计时说明](papers/alon-1999-final-sections.md)

Borodin–Kostochka–Woodall 定理 3 将算法扩展到任意有限二部多重图。每条边的列表可以有不同长度，只要不同颜色数达到两个端点度数的最大值。令 $L$ 为原始列表总长度，已验证的顺序时间界为 $10000(m+L+1)^5$。[源码](MathPapers/Combinatorics/BKWTheoremThree.lean) · [引理 3.1、文献对照与运行示例](papers/borodin-kostochka-woodall-1997.md)

定理 3 的多重版本按原文定理 1 和推论 1.1 构造着色。当每条边有至少 $t\max(d(u),d(v))$ 个不同的可选颜色时，程序为它选出恰好 $t$ 个，相邻不同边的颜色集不交。Lean 验证了包括写出这些颜色在内的 $10000(m+L+1)^5$ 顺序时间界。[多重着色算法](MathPapers/Combinatorics/BKWMultiple.lean) · [加权需求与平行边实例](papers/borodin-kostochka-woodall-1997.md)

BKW 定理 4 给一般无自环多重图的每条边 $uv$ 保留局部门槛 $\max(d(u),d(v))+\lfloor\min(d(u),d(v))/2\rfloor$，并推出 $\lfloor3\Delta/2\rfloor$ 的 Shannon 列表上界。程序计算贪心割，经引理 4.1 调用定理 3，验证的顺序时间上界为 $21000(n+m+L+1)^5$。[Lean 算法](MathPapers/Combinatorics/BKWShannon.lean) · [引理、论文与实例](papers/borodin-kostochka-woodall-1997.md)

CLP、Ellenberg–Gijswijt 和 Huang 等论文仍列为研究候选。

BKW 定理 5 的顶点列表着色已接入推论 5.1 和 5.2。先在底层简单图的各分量处理块条件，再从边列表删去两个端点的颜色。二部多重图可统一提供 $\Delta+2$ 种颜色，一般无自环多重图可统一提供 $\lfloor3\Delta/2\rfloor+2$ 种颜色。逐边版本保留两个端点各自的度数。[全着色源码](MathPapers/Combinatorics/BKWTotalColoring.lean) · [模型时间界](MathPapers/Combinatorics/BKWTotalTime.lean) · [来源与运行实例](papers/borodin-kostochka-woodall-1997.md)

BKW 定理 6 已覆盖所有有限无自环多重图。最大度 $D\ge2$ 时可用 $\lfloor3D/2\rfloor+1$ 色作普通全着色，两条和三条平行边分别达到四、五色。构造包含桥分解、正则补全、Tutte 二因子、极大二部子图及定理 4 的剩余边着色。主项目和匹配子程序分别在固定的 Lean 4.19 和 4.34.1 核验，用共享位编码衔接；完整程序有关于顶点数加边数的多项式时间界。[定理与文献笔记](papers/borodin-kostochka-woodall-1997.md) · [全程序时间界](MathPapers/Combinatorics/BKWProtocolTime.lean)

BKW 定理 7 给出两种稀疏条件下的列表边着色与全着色程序。推论 7.1、7.2 验证了曲面上的五档围长门槛和负欧拉特征阈值，给出实际最大度对应的列表色数等式。[定理与算法](MathPapers/Combinatorics/BKWTheoremSeven.lean) · [曲面推论](MathPapers/Combinatorics/BKWSevenCorollaries.lean) · [时间界与实例对照](papers/borodin-kostochka-woodall-1997.md)

BKW 第 6 节定理 8 验证了非负欧拉特征曲面上简单图的轻边定理。对具有这种嵌入、最小度至少为 2 的非空简单图，程序会返回端点度和至多 13 的边、一个 2-交替圈或一个 3-交替子图。搜索只读取端点表。[定理与算法](MathPapers/Combinatorics/BKWTheoremEight.lean) · [放电证明与计时说明](papers/borodin-kostochka-woodall-1997.md#第-6-节定理-8)

BKW 第 6 节定理 9 将定理 8 的构形搜索接到定理 3 的二部列表边着色。对嵌入非负欧拉特征曲面、最大度至多 $\Delta$ 的简单图，$\Delta\ge12$ 时，边列表各含 $\Delta$ 个不同颜色即可构造边着色，顶点和边列表各含 $\Delta+1$ 个不同颜色即可构造全着色。[两个着色入口](MathPapers/Combinatorics/BKWTheoremNine.lean) · [时间界与文献对照](papers/borodin-kostochka-woodall-1997.md#第-6-节定理-9)

BKW 第 7 节定理 C、D 已从推论 5.1、5.2 接入全着色程序。二部多重图在 $\Delta\ge2$ 时可给顶点 $\Delta$ 色、给边 $\Delta+2$ 色。连通且排除完全图和奇圈的一般多重图可给顶点 $\Delta$ 色、给边 $\lfloor3\Delta/2\rfloor+2$ 色。后一数值也是所有多重图的统一上界。[定理源码](MathPapers/Combinatorics/BKWSectionSeven.lean) · [同名猜想](MathPapers/Combinatorics/BKWSectionSevenQuestions.lean) · [文献与计时说明](papers/borodin-kostochka-woodall-1997.md#第-7-节定理-cd)

BKW 定理 C 后的两项反例也已验证。对任意固定自然数 $c$，程序给出一个完全二部图和恰有 $\Delta+c$ 种顶点颜色、$\Delta$ 种边颜色的列表赋值，并证明无法全着色。对每个 $d\ge1$，$K_{d,d}$ 上统一使用同一张 $d+1$ 色列表也无法全着色。[显式列表与证明](MathPapers/Combinatorics/BKWTheoremCCounterexamples.lean) · [文献笔记](papers/borodin-kostochka-woodall-1997.md#定理-c-后的完全二部图反例)

BKW 猜想 C 的顶点 $\Delta+2$ 色、边 $\Delta+1$ 色预算，已在每个简单完全二部图 $K_{2,n}$ 上通过 Lean 验证。对一般二部多重图，目前核到的文献尚无定论。[源码](MathPapers/Combinatorics/MZNCompleteBipartite.lean) · [文献与验证范围](papers/matsuo-zhou-nishizeki-2007.md)

对每个 $1\le a<t$，简单完全二部图 $K_{a,t}$ 的 BKW 猜想 C 混合列表预算也已验证。证明从 2026 年预印本引理 8 出发，保留较大侧只需 $t$ 色的结论，补入缺少的行后再限制回原图。[源码](MathPapers/Combinatorics/CGMNLemmaEight.lean) · [三种预算、证明与文献](papers/cgmn-2026-lemma-8.md)

对每个非空、有限、无自环的 $t$ 正则基图，$t\ge3$ 时，替换图 $R_t(G)$ 的普通全色数恰为 $t+1$，且每个顶点和每条边有 $t+2$ 个可选颜色就足以全着色。[构造、共同列表与证明](papers/cgmn-2026-replacement.md)

对于非空简单基图，替换图的列表全色数恰为 $t+2$。证明为每个对象构造一张恰含 $t+1$ 色的坏列表。以 $K_{t,t}$ 为基图得到二部反例族；$t=3$ 的成员有 30 个顶点，普通全色数为 4，列表全色数为 5。[定理 2、显式反例与原文](papers/cgmn-2026-exact-gap.md)

$K_{3,3}$ 任意五色顶点列表和四色边列表均能全着色。在同一图上，将任一共同预算减少一色都可能失败。[精确系数及预算](papers/bkw-three-three.md)

BKW 猜想 C 的混合列表预算还适用于满足单岸局部度数条件的二部多重图，以及每个非平凡分量分别容纳于度数保持矩形的简单二部图。对任意二部多重图，列表全色数至多比普通全色数多一，CGMN 的二部族达到此界。[单岸条件](papers/bkw-local-shore.md) · [矩形分量](papers/bkw-rectangle-subgraphs.md) · [色数差距](papers/cgmn-color-gap.md)

CGMN 第 5 节还给出了每个最大度 $t\ge3$ 的无孤点非正则反例。包含其六条细分路径及完整块的任何中间子图，普通与列表全色数也分别为 $t+1$ 与 $t+2$。[非正则子图与部分替换](papers/cgmn-2026-final-remarks.md)

在由边不相交的团组成的图上，给定全图出度，非分团传递的偶方向与奇方向可以逐一配对。唯一分团传递方向使两种计数恰差一，从而由 Alon–Tarsi 定理得到列表着色。[实际方向的奇偶抵消](papers/cgmn-2026-orientation-parity.md)

对猜想 C，支撑森林有可执行的贪心算法和精确的普通及列表全色数。单侧预着色和二部支撑度条件还给出两个充分条件，后者包括任意重数的偶多重圈。[森林](papers/bkw-forest.md) · [单侧预着色](papers/bkw-shore-precolor.md) · [偶多重圈与支撑度](papers/bkw-support-lists.md)

BKW 猜想 C 可归约至底层简单图的 2-核。若核可二分且每个核顶点的度数与不同核邻点数之和至多为 D+2，则完整多项式算法从顶点 D+2 色、边 D+1 色的列表构造全着色，适用于任何全图度数上界 D。[2-核归约及其列表全着色](papers/bkw-core-lift.md)

BKW 猜想 C 的共同边调色板和逐点调色板情形有可执行的顶点优先求解器。任意列表下，还验证了一岸各点至多相接一条高端点边的情形，包括唯一最大度顶点处无平行边的二部多重图。[紧边调色板及唯一最大度顶点](papers/bkw-edge-palette.md)

底层简单图顶点两色可选时，边列表的局部门槛为两个端点度数的最大值，顶点列表只需度数加二。已验证整族偶长 θ 图、2-核回填和完全二部图的两个边界。[两色可选支撑图](papers/ert-two-choosability.md)

在完全二部图 K₄,₄ 上，两岸列表至少分别含四、六个颜色且每条边至少含五个颜色时存在全着色。内核核定总图多项式系数为 +576，并核验两个统一预算的下端反例。[四阶方形的列表全着色](papers/bkw-four-four.md)

[方形图的 Hall 扩展与逐格预算](papers/cgmn-2026-square-extension.md)

[由推论 11 与命题 12 直接推出引理 8](papers/cgmn-2026-augmented-directions.md)

[六点以内的简单二部图、逐岸矩形预算与平衡图限制](papers/bkw-small-bipartite.md)

[正则二部图的剩余顶点列表、七组三元组与精确预算](papers/bkw-regular-residual.md)

在完全二部图 K₅,₅ 上，顶点七色、边六色足以作任意列表全着色。两岸预算还可取六、七，对角匹配的边可取五。内核验证循环范数、模五系数四和两个统一预算的下端反例。[五阶方形的列表全着色](papers/bkw-five-five.md)

[素数阶的折叠多项式系数](papers/bkw-prime-folded-coefficient.md)

对任意素数 p，完全二部图的两岸均为 p 点，列表全着色可用顶点 p+2 和边 p+1 的预算。循环轨道的系数同余给出匹配边可减到 p 的加强式。[素数阶完全二部图的列表全着色](papers/bkw-prime-square.md)

[任意部分匹配的素数阶列表预算与三颗星反例](papers/bkw-arbitrary-matching-lists.md)

两岸各六个顶点时，七阶归约拉丁方有符号差 276480 给出图系数 199065600。左岸六色、右岸八色、每条边七色可保证列表全着色。[六阶完全二部图的列表全着色](papers/bkw-six-square.md)

[三色列表二部反例的最小阶与方形图的精确预算](papers/hmt-three-choosability.md)

[二部列表反例阶数递推和具体的 40、304 阶列表](papers/hmt-recurrence.md)

[非对称列表的乘积门槛及八点以内的全着色应用](papers/ack-asymmetric-threshold.md)

[固定调色板的推论 1.1、1.2 与方形图的精确顶点预算](papers/hmt-fixed-palette.md)

[八个顶点以内简单二部图的猜想 C 混合预算、立方体和两份系数证书](papers/bkw-eight-vertices.md)

[任意正阶的整数折叠系数与复合模数边界](papers/bkw-integer-folded-coefficient.md)

[素数阶方图的可执行求解器、输入长度界和分量限制](papers/bkw-prime-solver.md)

[任意实际颜色的素数阶和非方形求解器与参数化费用](papers/bkw-named-lists.md)

[九点以内的混合列表预算、五种缺列型与小核连通分量](papers/bkw-nine-vertices.md)

[矩形图的三角边列表、逐行短边与可执行列选择](papers/cgmn-triangular-lists.md)

[十点三正则宿主的混合列表全着色和普通全色数](papers/bkw-ten-cubic-hosts.md)

[部分替换图的外部着色延伸、列表上界与精确色数](papers/cgmn-partial-upper.md)

[任意阶小核分量的原色求解、分量局部预算及多项式成本](papers/bkw-component-solver.md)

[十点三度简单二部图、五宿主分类与核分量推论](papers/bkw-ten-subcubic.md)

[十点高次数简单二部图、四点岸及 ACK 命题 19 的二色阈值](papers/bkw-ten-high-degree.md)

[矩形上任意 t−1 个短列表与全长列的密度条件](papers/cgmn-short-density.md)

[替换图上连接边的损失计数、关联边分配与局部预算求解](papers/cgmn-connector-budgets.md)

[六阶矩形的分岸列表、分量独立方向与核外逐点预算](papers/bkw-six-core-profile.md)

[十点皇冠图的五色列表全着色](papers/bkw-crown-five.md)

[奇素数阶幂等拉丁方的行列符号和与两次平移归约](papers/bkw-prime-crown-excess.md)

[奇素数阶皇冠图的精确列表全色数](papers/bkw-crown-general.md)

[四点岸、最大度至多四的简单二部图与四乘六的三类构形](papers/bkw-four-shore-degree-four.md)

[皇冠图多项式的精确系数与奇素数整除次数](papers/bkw-crown-exact.md)

[四阶幂等拉丁方分类与立方体图系数核对](papers/bkw-crown-four.md)

[一至五阶皇冠图的统一界与二阶例外](papers/bkw-crown-boundary.md)

[十点简单二部图归约到一个十九边宿主与稠密情形](papers/bkw-ten-five-reduction.md)

[奇素数加一阶皇冠图与拉丁方升阶](papers/bkw-crown-plus.md)

[任意阶的四点岸、列表缺额与度数和阶数的充分条件](papers/bkw-four-width.md)

[素数阶及升一阶皇冠图的系数模素数平方](papers/bkw-crown-residue.md)

[二元列表的一单位缺额精确门槛与十七点全着色应用](papers/ack-binary-deficit.md)

[皇冠图系数与幂等方符号和的素数整除分类](papers/bkw-crown-divisor.md)

[十九边五乘五宿主图的六点差分证书与列表全着色](papers/bkw-host-four.md)

[十点以内全部简单二部图的列表全着色及二核分量推论](papers/bkw-ten-final.md)

[补图完美匹配与正则二部端点表的精确列表界](papers/bkw-crown-host.md)

[皇冠图嵌入的 Hall 障碍与无四圈推论](papers/bkw-crown-hall.md)

[简单支撑 2-核统一列表回填与饱和平行边束判据](papers/bkw-crown-core.md)

[任意无自环多重图两种全色数的 2-核精确公式](papers/bkw-crown-numbers.md)

[CGMN 差距二问题的 2-核归约与最小阶见证条件](papers/bkw-crown-witness.md)

[无跨边分割的全色数公式与最小阶见证的连通性](papers/bkw-crown-split.md)

[差距二极小见证的单边回填与度和限制](papers/bkw-crown-edge.md)

[十一点以内及任意阶五点岸的最大度至多三情形](papers/bkw-eleven-cubic.md)

[全冲突图删项连通性、列表界与极小见证逐点度下界](papers/bkw-crown-brooks.md)

[平行边重数修正与等号分支的单边结构](papers/bkw-crown-multi.md)

[局部团的 Hall 补色与极小见证的逐边重数上界](papers/bkw-crown-bundle.md)

[十一点以内最大度五的混合列表预算](papers/bkw-eleven-five.md)

[十一点以内最大度四的十五表等价归约](papers/bkw-eleven-four.md)

[Juvan–Mohar–Škrekovski 引理 3.2 的带半边圈及精确系数](papers/jms-cycle-halfedges.md)

[Juvan–Mohar–Škrekovski 引理 3.3 与任意圈长的单半边预着色](papers/jms-thick-halfedges.md)

[三圈半边两两异色与四圈两组相对半边异色](papers/jms-small-halfedges.md)

[三正则简单图的最短圈、外邻点重合与完整行标](papers/jms-ring.md)

[按共享圈外点数统一最短圈局部列表全着色](papers/jms-pattern.md)

[三正则最短圈的五列表回填与极小差距见证的度下界](papers/jms-paste.md)

[定理 3.1 次三次无环多重图含半边的五列表全着色及紧性](papers/jms-bound.md)

[十一点最大度四的双二度列四表](papers/bkw-eleven-easy.md)

[推论 3.1 的最短圈局部动态规划与扫描时钟](papers/jms-dp.md)

[无立即折返的闭合游走与最短支撑圈搜索](papers/jms-walk.md)

[三类删行后的可执行局部回填与五对象枚举上界](papers/jms-local.md)

[次三次无半边多重图的可执行五列表全着色与整图正确性](papers/jms-run.md)

[含半边的次三次图五列表全着色程序与逐项贪心补色](papers/jms-half.md)

[推论 3.1 次三次图五列表全着色整图扫描时钟与多项式界](papers/jms-time.md)

[十一点最大度四的单二度列六表](papers/bkw-eleven-single.md)

[十一点以内最大度四的混合列表预算](papers/bkw-eleven-high.md)

[十一点以内全部简单二部图的列表全着色及二核分量推论](papers/bkw-eleven-final.md)

[任意可判等颜色的含半边五列表程序与长列表线性预处理](papers/jms-codec.md)

[混合预算下的删点核、逐项保色回填与次三次剩余图判据](papers/bkw-threshold-kernel.md)

[混合预算下的删点核算法、剩余图着色和顺序扫描时间界](papers/bkw-threshold-kernel-run.md)

[支撑二核每分量至多一个分支点的二部多重图](papers/bkw-bouquet.md)

[二部多重图的同岸多中心指定色和半度边界](papers/bkw-hubs.md)

[一岸支撑度至多二的二部多重图与单调投影](papers/bkw-two-bank.md)

[混合核降度判据、稳定图等价归约与反例必要条件](papers/bkw-threshold-kernel-stable.md)

[混合预算下的独立低度集批量回填与交替构形排除](papers/bkw-threshold-kernel-alt.md)

[允许删去侧内部边的混合回填与高阶顶点诱导图判据](papers/bkw-threshold-kernel-general.md)

[边预着色扩张、高度顶点支撑稀疏判据与四点界](papers/bkw-threshold-kernel-vertex.md)

[一岸至多三点的二部多重图、三列饱和与指定边色](papers/bkw-three-bank.md)

[高度支撑的五点分量界与固定边着色延拓的六点障碍](papers/bkw-threshold-kernel-ert.md)

[固定边色延拓的充要条件、正则图等价与三乘三精确边表界](papers/bkw-threshold-kernel-fixed.md)

[最高度顶点的精确余量归约、次三次图等价与四度分量判据](papers/bkw-threshold-kernel-valent.md)

[满度集合外含圈分量的度列表回填与四度局部判据](papers/bkw-threshold-kernel-slack.md)

[同时补齐全部亏度的两份拷贝构造与猜想 C 的三正则归约](papers/bkw-threshold-kernel-double.md)

[四点岸多重图的匹配预着色及 Hall 缺额归约](papers/bkw-four-bank.md)

[次三度二部多重图中相邻双重束的混合表回填](papers/bkw-threshold-kernel-chain.md)

[单个双重束的精确补色障碍和邻点度数归约](papers/bkw-threshold-kernel-corner.md)

[共有外邻点的两个双重束同步补色及进一步归约](papers/bkw-threshold-kernel-fork.md)

[四点岸三难列的横截组、共同色与剩余预算](papers/bkw-four-disjoint.md)

[四点岸三难列且至多两行饱和的多重图](papers/bkw-four-two.md)

[四点岸三难列的非饱和行与列约束](papers/bkw-four-mixed.md)

[双重束的顶点计数、稀疏界及十行以内的混合表全着色](papers/bkw-threshold-kernel-pack.md)

[分离双重束覆盖全部三度点时的全着色及取等排除](papers/bkw-threshold-kernel-tight.md)

[双重束外三度点的分岸回填和十一行以内特例](papers/bkw-threshold-kernel-rest.md)

[八点单束三正则图的保色构造与九点或十三行以内特例](papers/bkw-threshold-kernel-cube.md)

[四点岸三难列含非饱和行的全着色](papers/bkw-three-full.md)

[四点岸三难列与可成批补色的易列](papers/bkw-detach.md)

[四点岸三难列的非空易列数与度数界](papers/bkw-sparse-tail.md)
