# Alon（1999）定理 4.5 的一般集合族受限和下界与取等

## 来源与范围

Noga Alon, *Combinatorial Nullstellensatz*, Combinatorics, Probability and Computing 8 (1999), 7–29。
[期刊 DOI](https://doi.org/10.1017/S0963548398003411)；[作者公开稿第 8 页](https://www.tau.ac.il/~nogaa/PDFS/null2.pdf#page=8)。
2026-11-19 重新取得作者稿并渲染、目视核对第 8 页定理 4.5 与递推式 (7)。页码采用作者稿页码。

本条目形式化定理 4.5 的下界，并对每组允许的基数构造达到该下界的集合族。
状态：**`kernel_checked`**，全项目验证、公理审计、正向依赖入口及拒绝负例均已通过；最新计数见验证报告。
末节证明嵌套初始区间达到下界，并给出其受限和集合。后续[定理 4.6](alon-1999-fixed-cardinality-sums.md) 已从本条目的下界推出。
前置结果见 [命题 4.2 / 引理 4.4](alon-1999-distinct-sums.md)；本证明不依赖先前的二元定理 4.3 或 Cauchy–Davenport 证明。

## 数学陈述与编码

令 `p` 为素数，`A₀,…,Aₖ` 为 `ZMod p` 的非空有限子集，`bᵢ=|Aᵢ|` 且 `b₀≥…≥bₖ`。
按原文式 (7) 定义

\[
b'_0=b_0,\qquad b'_i=\min(b'_{i-1}-1,b_i)\quad(1\le i\le k).
\]

若 `b′ₖ>0`，则

\[
\left|\left\{\sum_{i=0}^k a_i:\ a_i\in A_i,\ a_i\ne a_j\ (i\ne j)\right\}\right|
\ge \min\left\{p,\sum_{i=0}^k b'_i-\binom{k+2}{2}+1\right\}.
\]

源文件：[GeneralRestrictedSums.lean](../MathPapers/Combinatorics/GeneralRestrictedSums.lean)，
命名空间 `MathPapers.Combinatorics.AlonGeneral`。受限和沿用 `AlonDistinct.distinctSums`：先筛选单射代表元函数，再对总和取像，因此计数不同的和。

| 原文对象/条件 | Lean 表示 |
| --- | --- |
| `k+1` 个集合 | `A : Fin (k + 1) → Finset (ZMod p)` |
| 基数递推式 (7) | `greedySizes b`，用 `Fin.induction` 定义；零项与后继递推分别有命名定理 |
| 非空、基数非增 | `theorem_4_5` 显式保留 `∀ i, (A i).Nonempty` 和 `Antitone (fun i => (A i).card)` |
| 关键正性 | `0 < greedySizes (fun i => (A i).card) (Fin.last k)` |
| 原文整数减法 | `theorem_4_5` 在 `ℤ` 上陈述总和、减法与 `min` |
| 自然数接口 | `greedy_sum_bound` 使用 `ℕ` 减法；另证总和至少为三角数，保证此处没有截断损失 |
| 更一般接口 | `bound_of_profile` 接受任何逐坐标不超过集合基数的正严格递减序列 |

底层证明不需要输入基数已排序，也不需要另给非空条件：末项正性已经推出所有选定基数为正，并逐坐标不超过原基数。因此 `greedy_sum_bound` 允许任意输入顺序，只要最后一项为正。原文接口保留原有两项假设，以便对照；代码中用下划线参数明确它们不参与这个更强证明。

递推在 `ℕ` 中定义，在不满足正性时允许减法截断。末项为正时所有项为正且严格递减，每一步的前项大于后项，因而与原文整数递推一致。`family_length_le_prime` 还推出 `k+1≤p`，不把这个隐含限制当作额外前提。

## 从命题 4.2 到一般下界

记 `n=k+1`，`C=binom(n+1,2)`，`dᵢ=b′ᵢ`。

1. **递推性质。** 先证 `dᵢ≤bᵢ` 和非增性，再从最后一项为正推出所有项为正及严格递减。另证任何严格递减且不超过输入的序列都不超过贪心序列。于是末项为正恰好等价于存在一个可选的正严格递减基数序列。
2. **阶梯下界。** 对任意正严格递减序列 `d : Fin n → ℕ`，反向归纳给出 `dᵢ≥n−i`，故 `∑dᵢ≥C`。这保证下界中的减法和多项式指数合法。
3. **精确缩减一单位。** 当 `∑dᵢ>C` 时，选择最后一个满足 `dᵢ>n−i` 的位置，将其减一。此前各项仍严格大于它；此后各项已等于阶梯值，所以它仍严格大于后续项。正性与逐坐标上界均保留，总和恰好减少一。
4. **任意目标总和。** 对总差归纳，得到：每个 `C≤t≤∑dᵢ` 都能由正严格递减的 `e≤d` 实现。这是 `exists_profile_sum`，没有假定原集合等大、嵌套或不相交。
5. **未饱和。** 若 `∑dᵢ≤p+C−1`，分别选取 `Bᵢ⊆Aᵢ`、`|Bᵢ|=dᵢ`。正性保证非空，严格递减保证基数互异，故本地命题 4.2 给出下界。任何 `B` 的单射选择也是 `A` 的单射选择，基数界随包含关系传递。
6. **饱和。** 若 `p≤∑dᵢ−C+1`，用第 4 步取 `t=p+C−1`。它位于允许区间内。对缩减序列应用第 5 步得到至少 `p` 个和；域只有 `p` 个元素，故受限和等于整个域。这里包括阈值等号，也不需要对素数的奇偶分类。
7. **合并与整数接口。** 合并得到自然数的 `min` 下界，再利用第 2 步将其转为原文整数陈述。

| 证明步骤 | 命名声明 |
| --- | --- |
| 式 (7) 与逐坐标上界 | `greedySizes_zero`, `greedySizes_succ`, `greedySizes_le` |
| 正性与严格递减 | `greedySizes_antitone`, `greedySizes_pos`, `greedySizes_strictAnti` |
| 序列最大性、可行性 | `le_greedySizes`, `greedySizes_last_pos_iff` |
| 阶梯及其总和 | `staircase_le`, `sum_staircase`, `staircase_sum_le` |
| 一单位缩减、精确总和 | `exists_decrement`, `exists_profile_sum` |
| 选择子集、受限和单调性 | `exists_subfamily_card`, `distinctSums_mono` |
| 未饱和下界 | `bound_of_small_profile` |
| 饱和时等于全域 | `saturated_eq_univ_of_profile` |
| 任意可选序列 | `bound_of_profile` |
| 贪心序列下界、原文接口 | `greedy_sum_bound`, `theorem_4_5` |

## 边界及覆盖限制

[13 个检查](../MathPapers/Examples/GeneralRestrictedSums.lean) 覆盖：

- 重复基数和较小末项：`(6,6,2)` 变为 `(6,5,2)`。
- 末项为零的不可行正基数序列；另给不交单点集反例，说明末项为零不等于没有不同代表元。
- 空坐标的受限和为空；单集合的受限和就是自身；空集合族的受限和是 `{0}`。
- `(6,4,2)` 下可精确实现总和 `10`，检查缩减目标不是只取两个端点。
- 三个等大集合的未饱和下界、原文整数接口。
- 基数序列 `(5,4,1)` 的阈值等号、`(5,4,3)` 的严格饱和缩减。
- `n=p=2` 的有效边界，以及 `n>p` 不满足末项正性的证明。

原文用 `k+1` 个非空集合，不含空集合族。空族是通用 `Fin n` 接口的额外边界检查。所有例子都用 Lean 内核证明，有限计算只使用 `decide`。

## 验证与审计

运行 `python3 scripts/verify.py`：默认构建包含新主模块和例子；逐声明检查公理，只允许 `propext`、`Classical.choice`、`Quot.sound`。没有占位证明、自定义公理或原生求值绕过。

下界证明包含 23 个一般结果/辅助引理、1 个定义、13 个检查；全项目最新计数见验证报告。这些数量不是独立新数学结果或完成论文数。

[传递依赖审计](../scripts/CheckAlonDependencies.lean) 新增五个入口：

| 入口 | 可达声明数 |
| --- | ---: |
| `bound_of_small_profile` | 14,281 |
| `saturated_eq_univ_of_profile` | 14,350 |
| `bound_of_profile` | 14,354 |
| `greedy_sum_bound` | 14,373 |
| `theorem_4_5` | 14,380 |

它们必须到达本地命题 4.2、子集选择、受限和单调性；饱和相关入口还必须到达阶梯界、单次缩减与精确总和引理；贪心入口必须到达式 (7) 的递推、正性、严格递减和逐坐标上界。
此前的定理 4.1、Vandermonde 系数推导及组合零点定理检查继续适用。全部入口禁止 `Mathlib.Combinatorics.Additive.*` 导入和既有和集定理依赖，也禁止借用先前的本地 Cauchy–Davenport 证明。

[负例脚本](../scripts/check_alon_negative_controls.py) 从六个拒绝控制扩展为九个：新增省略一般子集缩减、省略饱和序列缩减、省略贪心构造三种情况。仅修改审计的临时副本，要求失败信息匹配对应依赖诊断，语法错误或缺缓存不算通过。
后续定理 4.6 增加常值集合族特化及选择大小边界两个拒绝检查，命题 4.7 再增加五个检查，该阶段合计 16 个。
名称检查不能识别任意改名后的数学定理；本次同时人工检查了主证明和直接调用。审计工具不进入数学证明的公理依赖。

最终状态、公理及精确源码/配置哈希见 [verification.json](../reports/verification.json)。取等证明另用 mathlib 的 `Mathlib.Data.Fin.Tuple.Sort` 对有限序列排序，沿用项目固定的工具链版本。

## 对每组基数取等

作者稿第 8 页定理 4.5 最后一句给出普遍紧性。设集合数为 `n=k+1`，给定任意满足 `p≥b₀≥⋯≥bₖ` 且 `b′ₖ>0` 的基数序列，取每个集合为模 `p` 的初始区间 `Aᵢ={0,…,bᵢ−1}`。区间里的自然数均小于 `p`，因此每个集合的基数恰为原来的 `bᵢ`。末项为正保证所有集合非空。[原文第 8 页](https://www.tau.ac.il/~nogaa/PDFS/null2.pdf#page=8) · [构造和存在性定理](../MathPapers/Combinatorics/GreedySharpness.lean)

设 `xᵢ∈[0,bᵢ)` 是某个合法选择的最小非负代表元。单射性保证这些整数互异。将它们降序排列为 `y₀>⋯>yₖ`。前 `i+1` 个值都至少是 `yᵢ`，它们原来所在的不同坐标都有容量至少 `yᵢ+1`。因为容量已经降序排列，得到 `yᵢ+1≤bᵢ`。由式 (7) 的最大性，`yᵢ+1≤b′ᵢ`。这一步允许原选择的坐标次序任意。

令 `L=binom(n,2)`。互异非负整数的和至少为 `L`。对上述逐项上界求和，得到未取模的总和至多为 `U=∑b′ᵢ−n`。所有受限和都在闭区间 `[L,U]` 的模 `p` 像中，故至多有 `min(p,W)` 个，其中 `W=U−L+1=∑b′ᵢ−binom(n+1,2)+1`。本地整数接口 `theorem_4_5` 给出相同的下界。此前已证的阶梯下界保证将这个宽度转成自然数时减法精确。

| Lean 声明 | 验证内容 |
| --- | --- |
| `card_initial` | 显式集合保留指定基数，包括 `bᵢ=p` |
| `sorted_profile`、`lift_sum_bounds` | 降序重排后仍满足逐项容量限制，整数总和位于两端界之间 |
| `sums_subset_interval`、`initial_upper_bound` | 取模后仍落入所给区间像，基数至多为 `min(p,W)` |
| `initial_exact`、`theorem_4_5_sharp` | 显式集合族达到下界，给出对所有允许基数的存在量词 |
| `unsaturated_interval` | `W≤p` 时受限和恰是 `[L,L+W−1]` 的模像，可跨越零点 |
| `saturated_univ` | `W≥p` 时受限和等于全域，包含 `W=p` |
| `infeasible_empty` | `b′ₖ=0` 时这组嵌套区间的受限和为空 |

最后一行也适用于含零基数的输入。它描述这组具体区间的行为。原文取等断言的下界以末项正性为前提。七个边界检查包括 `p=7,b=(5,4,2)` 的未饱和绕回区间，此时六个和恰为 `{3,4,5,6,0,1}`，以及单集合、素数 2 的唯一和、重复基数、饱和等号、严格饱和和零末项。[边界检查](../MathPapers/Examples/GreedySharpness.lean)

依赖审计对区间上界及不可行边界检查排序和贪心最大性，并检查两者与组合零点定理独立。取等定理必须同时到达该上界、见证集合的基数证明和本地定理 4.5 的下界。两个新增拒绝检查分别检验遗漏区间包含证明和仅使用下界的情况。[依赖审计](../scripts/CheckAlonDependencies.lean) · [机器验证报告](../reports/verification.json)
