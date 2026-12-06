# Alon（1999）定理 5.1 与 Hopf–Stiefel 函数

Alon 在第 5 节给出 Eliahou–Kervaire 的结果，并用组合零点定理 1.2 重建下界证明。作者稿第 9 页给出式 (8)、定理 5.1 及其证明。这里的 `A + B` 是有限集的逐点和，每个向量只计一次。[Alon 作者稿，第 9 页](https://www.tau.ac.il/~nogaa/PDFS/null2.pdf#page=9)

## 定理与定义

设 `p` 为素数，`V` 为任意维数的 `𝔽ₚ` 向量空间，`A,B⊆V` 为非空有限集，`r=|A|,s=|B|`。定义 `βₚ(r,s)` 为满足以下条件的最小正整数 `n`：对每个满足 `n−r<k<s` 的整数 `k`，都有 `p∣binom(n,k)`。定理断言
\[
\beta_p(|A|,|B|)\le |A+B|.
\]

代码只需测试 `0≤k≤n`，用 `n−k<r` 和 `k<s` 表示两个坐标的指数限制。`condition_iff_integer_indices` 将这一有限判定与原文的严格整数端点对齐，区间外的二项式系数按零处理。尤其当 `n<r` 时，指标零可以入选。直接把左端点 `n−r` 写成自然数减法会漏掉它。

`beta` 对这一可判定条件取 `Nat.find`。在 `n=r+s−1` 时没有符合要求的指数，因此搜索有界。非空时，取两个端点系数 `binom(n,0)=binom(n,n)=1` 可得 `max(r,s)≤βₚ(r,s)`，故这里求得的值确是原文的最小正整数。输入基数有零时定义取零，与空和集一致。[式 (8)、最小性与关键系数](../MathPapers/Combinatorics/HopfStiefel.lean)

## 从系数到向量空间

1. 在特征 `p` 的域中记 `C=A+B`、`n=|C|`。若 `n<βₚ(r,s)`，式 (8) 失败，得到 `k≤n`、`n−k<r`、`k<s`，且 `p∤binom(n,k)`。
2. 取 `Q(X,Y)=∏_{c∈C}(X+Y−c)`。项目已有的二元多项式引理以 Pascal 递推计算最高次项。结合二项式对称性，`grid_top_coeff` 将 `X^(n−k) Y^k` 的系数写为 `binom(n,k)`。特征公理将其非零性与整除条件联系起来，这一步允许 `n≥p`。
3. 该项非零且总次数为 `n`，而乘积的总次数至多为 `n`。组合零点定理给出 `A×B` 上的非零值。但每一点 `(a,b)` 都使 `c=a+b` 对应的因子为零，得到矛盾。
4. 在原空间取 `W=span(A∪B)`。它由有限集生成。若其维数为 `d>0`，由 `GaloisField.finrank` 及同维线性同构把 `W` 识别为 `𝔽_(p^d)` 的加法空间。零维时，唯一的向量线性嵌入一次扩域。`transport_bound` 证明单射加法映射保持输入基数及和集基数，分别用于有限域识别和从 `W` 返回原空间。原空间无需有限，也无需提供基。[任意维数版本和原文接口](../MathPapers/Combinatorics/VectorSpaceSums.lean)

## 边界与验证

| 情形 | Lean 验证内容 |
| --- | --- |
| 单点、空集 | 非空另一侧大小为 `t` 时，`βₚ(1,t)=βₚ(t,1)=t`；任一侧为空时扩展值为零。 |
| 特征边界 | 对所有素数 `p` 都有 `βₚ(p,p)=p`。相同的输入基数有 `β₂(2,2)=2` 和 `β₃(2,2)=3`。 |
| 界超过特征 | `β₂(3,3)=4`。二元域平面中的三点集 `{(0,0),(1,0),(0,1)}` 与自身的和等于整个四点平面。 |
| 零维、无限维 | 空指标向量空间的全域和集只有一个元素；无穷序列空间 `ℕ → ZMod 3` 的任意非空有限子集可直接使用定理。 |

下界模块合计 22 个一般定理及辅助引理、3 个定义和 9 个边界检查。审计分别追踪整数端点、最小性、整除与关键系数、网格矛盾、有限域模型和有限张成空间。四个反向检查分别测试遗漏系数证明、改用本地 Cauchy–Davenport、遗漏有限域识别及遗漏有限张成空间。[边界检查](../MathPapers/Examples/VectorSpaceSums.lean) · [依赖审计](../scripts/CheckAlonDependencies.lean) · [验证报告](../reports/verification.json)

## 定理 5.1 后的普遍取等

Alon 作者稿第 9 页末至第 10 页首给出两组极值向量的坐标，并明确写出和集的全部元素。参考文献 [23] 是 Eliahou 与 Kervaire 的 *Sumsets in Vector Spaces over Finite Fields*，刊于 *Journal of Number Theory* 71(1) (1998), 12–39。本次直接核对了 [23] 的出版信息与期刊摘要。日内瓦大学馆藏的出版全文需要登录，未逐页核对。两位作者在 2001 年论文第 2 节第 4 页式 (3) 后重述了 [EK1] 的最小值及容量条件，第 6 页又重述了 [EK1] 引理 (7.2) 的无进位判据。该节以奇素数为前提；Alon 第 5 节和这里的 Lean 定理覆盖所有素数，包括 2。[Alon 作者稿](https://www.tau.ac.il/~nogaa/PDFS/null2.pdf#page=9) · [[23] 期刊摘要](https://doi.org/10.1006/jnth.1998.2235) · [日内瓦大学馆藏](https://archive-ouverte.unige.ch/unige:12716) · [两位作者 2001 年论文第 2 节](https://emis.de/ft/19437#page=4)

在 `V = Fin d → ZMod p` 中，`digits p d n` 的第 `i` 个坐标为 `⌊n/pⁱ⌋ mod p`，坐标 0 对应个位。令 `I(t)` 为编号 `0 ≤ n < t` 的这些向量构成的有限集，即 `initial p d t`。编号与向量在 `0 ≤ n < pᵈ` 上互逆。`initial_attainment` 对每个素数及每对 `0 ≤ r,s ≤ pᵈ` 同时证明

\[
 |I(r)|=r,\qquad |I(s)|=s,\qquad
 I(r)+I(s)=I(\beta_p(r,s)),\qquad |I(r)+I(s)|=\beta_p(r,s).
\]

| Lean 声明 | 数学步骤 |
| --- | --- |
| `no_carry_iff`、`digits_add_of_no_carry` | 由 Lucas 同余剥去或添回最低位。对两个小于 `pᵈ` 的编号，`p∤binom(a+b,b)` 当且仅当每个位置的两个数字之和小于 `p`。此时逐坐标相加给出普通整数和的数字。 |
| `split_value_add`、`sum_subset_initial` | 给定任意两个输入向量，设一位的数字为 `u,v`，其模和为 `z`。取 `i=min(u,z)` 与 `j=z−i`，则 `i≤u`、`j≤v`、`i+j=z<p`。逐位组合得到较小的编号 `a<r,b<s` 和同一向量和。若其编号至少为 β，Pascal 递推传播式 (8)，将迫使 `p∣binom(a+b,b)`，矛盾。 |
| `initial_subset_sum` | 给定 `n<β`，式 (8) 的失败给出 `k≤n`、`n−k<r`、`k<s` 与 `p∤binom(n,k)`。于是编号 `n−k` 和 `k` 的向量就是所求加数。 |
| `beta_le_capacity`、`feasible_iff` | 若 `pᵈ<β`，上一步会把 `pᵈ` 表成两个小于 `pᵈ` 的编号的无进位和，而两者第 `d` 位都是零。故目标初始段也装得下。任一输入超过容量时，该空间内不存在所需大小的集合。 |
| `embedded_attainment`、`minimum_for_inputs` | 单射线性映射把三个初始段一起送入原空间。取已有输入的有限张成空间并选基，即可为原空间中每一对可实现的有限基数构造取等例。结合本地定理 5.1 得到所有同基数集合对的和集基数最小值。 |

零维时容量为 1。任意一侧为空时和集及目标初始段均为空；另一侧非空时，满空间与它的和为满空间。两个非满段也可能饱和，例如二元平面中的 `I(3)+I(3)=I(4)`。三元平面中的 `I(5)+I(3)=I(6)` 则保留了一个真初始段。该部分包含 24 个一般结果和辅助引理、3 个定义及 8 个检查。[构造及证明](../MathPapers/Combinatorics/DigitInitialSegments.lean) · [边界实例](../MathPapers/Examples/DigitInitialSegments.lean)

审计单独追踪两个集合包含、Lucas 同余、容量和原空间中的取等构造。两个包含方向均独立于组合零点定理和定理 5.1 的多项式下界，只有最终的最小值比较调用该本地下界。四个拒绝负例分别检验缺失上包含的算术论证、缺失下包含的加数见证、只证单向包含和只证全局下界。[依赖脚本](../scripts/CheckAlonDependencies.lean) · [验证报告](../reports/verification.json)
