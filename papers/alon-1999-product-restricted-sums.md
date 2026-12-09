# Alon（1999）：命题 4.7 的乘积限制受限和

## 来源与范围

Noga Alon, *Combinatorial Nullstellensatz*, Combinatorics, Probability and Computing 8 (1999), 7–29。
[期刊 DOI](https://doi.org/10.1017/S0963548398003411)；[作者公开稿第 8 页](https://www.tau.ac.il/~nogaa/PDFS/null2.pdf#page=8)。
2026-11-19 核对正文并目视检查第 8 页命题 4.7 及紧随其后的证明说明。
原文指定使用定理 4.1、`h=x₀x₁−1` 和 `m=|A|+|B|−4`；本条目补齐系数计算、饱和及小基数处理。

对素数 `p` 和非空 `A,B ⊆ ZMod p`，令

\[
S(A,B)=\{a+b:\ a\in A,\ b\in B,\ ab\ne1\}.
\]

命题断言

\[
|S(A,B)|\ge\min\{p,\ |A|+|B|-3\}.
\]

本条目形式化该下界，并对每组非空基数证明取等的充要条件。文末逐项对照文献 [10] 的刊本和作者稿，给出临界线构造与三个小域例外。
状态：**`kernel_checked`**。全项目构建、公理检查、202 个正向依赖入口及 133 个拒绝负例均通过，最终源码/配置哈希已核对。

## 编码与接口

源文件：[ProductRestrictedSums.lean](../MathPapers/Combinatorics/ProductRestrictedSums.lean)，命名空间 `MathPapers.Combinatorics.AlonProduct`。

| 原文对象 | Lean 表示 |
| --- | --- |
| 限制多项式 | `productRestriction : MvPolynomial (Fin 2) R := X 0 * X 1 - 1` |
| 受限和 | `productRestrictedSums A B := AlonRestricted.restrictedSums ![A,B] productRestriction` |
| 代入和成员含义 | `productRestriction_eval` 与 `mem_productRestrictedSums` 证明等价于 `∃ a∈A, ∃ b∈B, a*b≠1 ∧ a+b=z` |
| 多项式核心 | `polynomial_bound` 写 `|A|=u+2`、`|B|=v+2`，保留 `u+v<p` |
| 自然数下界 | `product_restricted_sum_bound` 使用自然数的 `|A|+|B|−3` |
| 原文整数下界 | `proposition_4_7` 在 `ℤ` 中写基数相加、减法及 `min` |
| 饱和 | `saturated_eq_univ` 给出 `S(A,B)=univ` |

两个主下界接口都保留 `A.Nonempty` 和 `B.Nonempty`。若一个集合为空而另一个集合很大，下界可能为正但受限和为空，所以不能擅自去掉非空假设。
对两个单点集，原文整数表达式是 `−1`，自然数接口截断为零；代码显式保留这一区别。

## 关键系数与定理 4.1

当两侧基数至少为二时，设 `u=|A|−2`、`v=|B|−2`、`m=u+v`。目标单项式是 `X₀^(u+1) X₁^(v+1)`。
代码证明，对任意非平凡交换环，

\[
[X_0^{u+1}X_1^{v+1}](X_0+X_1)^{u+v}(X_0X_1-1)
=\binom{u+v}{u}.
\]

证明分两步：

1. `(X₀+X₁)^m` 的总次数不超过 `m`，所以乘上常数 `−1` 的部分对次数 `m+2` 的目标系数贡献为零。
2. 乘上 `X₀X₁` 将系数分别平移一位，余下的系数是二元多项式展开系数。这里复用本地 `AlonVandermonde.linearSum_pow_coeff` 的通用多项式系数引理，再用 mathlib 的二元多项式系数与二项式系数恒等式。

这个复用不调用 Vandermonde 限制多项式、其行列式系数公式或命题 4.2 的和集下界。
另由 `u=v=0` 的系数为一和次数上界，严格证明 `productRestriction.totalDegree=2`。

若 `m<p`，二项式系数整除 `m!`，而素数 `p` 不整除 `m!`，故该系数在 `ZMod p` 中非零。
随后对 `![A,B]`、`h` 和指数向量 `![u+1,v+1]` 直接应用本地 `theorem_4_1`：
基数分别为指数加一，总次数为 `m+2`，指数 `m` 非负，得到 `m+1=|A|+|B|−3` 的下界。

条件 `|A|+|B|≤p+3` 恰好保证 `m≤p−1`。没有把 `m≥p` 时可能为零的系数错误当作非零。

## 小基数与饱和

**单元素侧。** 固定一个 `a∈A`，从 `B` 删除 `a⁻¹`。任何余下的 `b` 都满足 `ab≠1`，而 `b↦a+b` 为单射，所以 `|S(A,B)|≥|B|−1`。当 `a=0` 时此论证仍有效；另有精确结论 `S({0},B)=B`。若 `|A|≤1`，非空条件保证能选择 `a`，上述较强估计给出所需下界。右侧只有一个元素时使用对称性。这里没有套用负指数的多项式公式。

**饱和。** 若 `p≤|A|+|B|−3`，利用 `|A|,|B|≤p`，选择

\[
D\subseteq B,\qquad |D|=p+3-|A|.
\]

代码证明该大小不超过 `|B|`，两侧基数均至少为二，而且 `|A|+|D|=p+3`。
在 `A,D` 上使用前面的多项式证明，此时 `m=p−1`，得到至少 `p` 个和。
由 `S(A,D)⊆S(A,B)` 及域只有 `p` 个元素，推出 `S(A,B)=univ`。
此论证包含阈值等号，不需要素数奇偶分类；在 `p=2` 时，饱和前提自动不可能成立。

| 证明步骤 | 命名声明 |
| --- | --- |
| 次数上界与关键系数 | `linearSum_power_degree_le`, `productRestriction_coeff` |
| 限制多项式次数 | `productRestriction_totalDegree` |
| 模素数非零 | `binomial_ne_zero`, `productRestriction_coeff_ne_zero` |
| 调用定理 4.1 | `polynomial_bound` |
| 总基数不超过阈值 | `bound_of_small_cards` |
| 单元素侧 | `right_card_sub_one_le`, `bound_of_small_side` |
| 饱和子集、单调性 | `exists_saturating_right_subset`, `productRestrictedSums_mono` |
| 饱和与完整下界 | `saturated_eq_univ`, `product_restricted_sum_bound`, `proposition_4_7` |

## 检查与审计

下界部分包含 19 个一般结果/辅助引理、2 个定义和 [17 个检查](../MathPapers/Examples/ProductRestrictedSums.lean)。全项目统计与逐项公理见[机器验证报告](../reports/verification.json)。

检查覆盖：二项式系数、指数零、`m=p` 的系数相消、零乘数、互逆单点、单点整数边界、两侧分别为单点、素数 2、正指数下界和取等、不同基数取等、临界饱和、严格饱和、真子集缩减、非空假设及素数假设反例。
系数相消例子在模 5 上取 `u=2,v=3`，对应可实现的基数 `4,5`，说明超过阈值时需要缩减。取等例子经 Lean 内核验证，有限计算仅使用 `decide`。

[依赖审计](../scripts/CheckAlonDependencies.lean) 新增六个入口：

| 入口 | 可达声明数 |
| --- | ---: |
| `productRestriction_coeff` | 6,549 |
| `polynomial_bound` | 11,680 |
| `bound_of_small_cards` | 11,685 |
| `saturated_eq_univ` | 11,749 |
| `product_restricted_sum_bound` | 11,828 |
| `proposition_4_7` | 11,834 |

系数入口必须到达通用系数展开、乘变量系数平移和低次数项系数为零的引理。下界入口必须到达定理 4.1、次数二、系数非零及此前的重复补根、最高次系数和网格消失证明。饱和入口必须到达临界右子集和受限和单调性；完整界必须到达单元素侧与饱和分支。

全局继续禁止 `Mathlib.Combinatorics.Additive.*` 及现成和集定理依赖。4.7 的入口还单独禁止借用 `AlonDistinct`、`AlonErdosHeilbronn`、`AlonGeneral`、`AlonFixed` 的下界路线，保持直接来自定理 4.1。
新系数入口与此前两个系数入口一样，不要求依赖组合零点定理；所有和集下界入口都要求。

[拒绝负例](../scripts/check_alon_negative_controls.py) 从 11 个扩展为 16 个，新增：省略限制多项式证明、绕用其他本地和集下界、省略系数提取、省略饱和缩减、省略单元素边界。只修改审计临时副本，并要求匹配具体拒绝诊断；语法错误或缺缓存不算通过。
名称检查不能识别任意改名后的数学定理；本次同时人工核对了主证明和直接调用，审计程序不进入数学证明的公理依赖。

复现命令为 `python3 scripts/verify.py`。最终状态、公理、202 个正向入口、133 个拒绝负例及精确源码/配置哈希见 [verification.json](../reports/verification.json)。本次没有增加 mathlib 缓存需求或修改工具链版本。

## 文献 [10] 的版本与取等范围

[10] 是 Noga Alon、Melvyn B. Nathanson 和 Imre Ruzsa 的 *Adding Distinct Congruence Classes Modulo a Prime*，发表于 *American Mathematical Monthly* 102 (1995), 250–255。期刊第 254 页的定理 **4** 给出乘积限制下界。其后构造取等集合对时写明 `k,l≥2` 且 `k+l−1≤p`，段末将紧性概括为两侧基数至少为 2，并另述单点侧的最优界。作者稿第 6 页称该结果为定理 **3**，将构造条件写为 `k+l−3≤p`。已目视比对两个版本的取等段落。Alon（1999）在命题 4.7 后引用了这篇论文。[1995 期刊第 254 页](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1995-85.pdf#page=6) · [1995 作者稿第 6 页](https://www.tau.ac.il/~nogaa/PDFS/annr3.pdf#page=6) · [1999 作者稿第 8 页](https://www.tau.ac.il/~nogaa/PDFS/null2.pdf#page=8)

设 `1≤k,l≤p`。对每个素数和每组非空基数，`proposition_4_7_sharp_iff` 给出存在基数恰为 `k,l` 的集合对、且达到原文**整数**下界的充要条件
\[
k,l\ge 2\quad\text{且}\quad(k+l\ne p+2\ \text{或}\ p\ge5).
\]
以下第一行重建刊本构造。临界线的反射构造与小素数排除是本项目补充的证明。[Lean 源码](../MathPapers/Combinatorics/ProductSharpness.lean)

| 基数条件 | 见证与精确受限和 |
| --- | --- |
| 两侧至少 2，且 `k+l≤p+1` | 令 `u=k−1,v=l−1`，取非零公差 `d=−(u+v)/(uv)`。两侧都是首项为 1、公差为 `d` 的等差数列，长度分别为 `k,l`。受限和恰为 `{2+td : 1≤t≤k+l−3}`。 |
| `k+l=p+2, p≥5` | 取 `r=2,s=1/2,c=r+s`。令 `A` 为从 `r` 开始、公差 `s−r`、长 `k` 的等差数列。令 `B={c−t : t∈Aᶜ∪{r,s}}`，则 `card(B)=l` 且受限和恰为全域去掉 `c`。 |
| `k+l≥p+3` | 所有这种基数的集合对都给出全域，可直接取从 0 开始的两个初始区间。包含阈值等号。 |
| `k+l=p+2, p=2,3` | 有序参数组恰为 `(2,2,2),(3,2,3),(3,3,2)`。所有集合对均给出全域，实际最小值为 `p`，命题给出 `p−1`。 |
| 一侧为单点，另一侧基数为 `m≥1` | 最小值为 `m−1`。单点取 1，另一侧取含 1、首项与公差都是 1 的长度 `m` 等差数列。反向次序由交换律得到。两个单点时，互为逆元给出空和集，原文整数下界为 `−1`。 |

等差数列的两个极端指标只分别来自首项对和末项对，二者乘积均为 1。其余合法和落在表中给出的指标区间内，本地命题 4.7 则给出同样大的基数下界。这同时证明了集合等式。端点方程展开为 `d(u+v+uvd)=0`。当 `k+l=p+2` 时，`u+v=p`，而 `uv≠0`，方程强迫 `d=0`。Lean 声明 `endpoint_step_degenerates` 证明了这个障碍。

对临界线上的反射构造，`r,s` 是 `A` 中两个不同的互逆元。固定和 `c` 的表示必须同时满足 `a∈A` 和 `a∈Aᶜ∪{r,s}`，因此只能来自 `(r,s)` 或 `(s,r)`，两者均被乘积限制排除。原下界为 `p−1`，从而其余每个剩余类都能表示。例如在模 5 下，`A={2,3,4}`、`B={0,2,3,4}` 恰好缺少 0。对两个小素数，Lean 内核以 `decide` 检查了所有集合对和目标剩余类。也可直接计数理解这个边界：每个和至少有 `k+l−p=2` 个表示，而在这两个域中同一和至多有一个乘积为 1 的表示。[八个边界检查](../MathPapers/Examples/ProductSharpness.lean)

依赖审计核对等差数列与反射补集的上界、原命题的多项式下界、全域饱和、左右单点极值和两个小域的穷举。三个反向检查分别移除临界反射构造、完整的基数分支或必要性证明，并核对对应的失败原因。[依赖审计](../scripts/CheckAlonDependencies.lean) · [验证报告](../reports/verification.json)
