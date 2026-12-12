# Juvan–Mohar–Škrekovski 引理 3.2 的整数多项式证明

M. Juvan、B. Mohar、R. Škrekovski，[List Total Colourings of Graphs](https://doi.org/10.1017/S0963548397003210)，Combinatorics, Probability and Computing 7(2)，1998 年，181–188 页。独立预印本年份未核实。出版社页面用于核对书目信息，[公开论文文本](https://www.academia.edu/92571669/List_Total_Colourings_of_Graphs) 用于核对第 3 节式 (3.2)、引理 3.2（185–186 页）及定理 3.1 的证明。转录文本丢失了部分不等号字形，列表下界结合原证明中取等的步骤核对。

## 结论与编码

长 $m\ge2$ 的圈，每个顶点接一条半边。下标取模 $m$，令 $v_i$ 为顶点，$e_i$ 连接 $v_i,v_{i+1}$，$h_i$ 为 $v_i$ 处半边。半边与本点及两条关联的整边冲突，不同半边之间无额外冲突。$m=2$ 对应两条不同平行整边。`JMSCycleLists.lemma_3_2` 证明每个顶点至少 4 色、每条整边至少 5 色、每条半边至少 2 色时存在合法全着色。列表是任意颜色类型的有限集。

原文使用对半边列表的分类、圈着色与引理 3.1。本批采用独立多项式路线，不主张新颖性。`sharpened` 实际证明以下逐项充分条件。

| 项目 | $i=0$ | $i\ne0$ |
|---|---:|---:|
| 顶点 $v_i$ | 3 | 4 |
| 整边 $e_i$ | 5 | 4 |
| 半边 $h_i$ | 2 | 2 |

## 七因子和唯一项

每处按 $(a,u,v,b,t)=(v_{i-1},e_{i-1},v_i,e_i,h_i)$ 排列变量。局部因子为
$$(a-v)(u-v)(u-b)(v-b)(t-u)(t-v)(t-b).$$
后六项编码四个两两冲突的着色项。`JMSCycleIdentity.expansion` 在任意交换环上逐项核对全部 48 个带符号单项式。离线生成候选行只用于发现展开，Lean 通过环恒等式独立核验该表。

全局取各处因子之积。目标指数是上表各格减一，指数总和为 $7m$。一行中 $a,u$ 的指数为 $\alpha,\beta$，状态用 $4\alpha+\beta$ 编码，恰落在 0 至 7。`JMSCycleCoefficient.collect` 通过循环换指标把下一处的 $\alpha,\beta$ 加到本处的 $v,b$ 指数。`powers_iff` 把达到目标指数化为局部相容条件。

特殊位置的后继状态只能为 5、1 或 6。普通位置不接受前两者，故特殊位置选第 0 行，其后选第 1 行，再后均选第 2 行，行号从零起。`JMSCycleWalk.exists_walk` 和 `unique` 覆盖长度二的闭合情形。第 0 行系数为正一，其余所用行均为负一。`JMSCycleCoefficient.coefficient` 因而得到精确整数系数 $(-1)^{m-1}$。

`JMSCycleGrid.top` 用七个一次因子给出次数上界，非零系数给出反向。`grid` 使用项目固定版本 mathlib 的 [组合零点定理](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Combinatorics/Nullstellensatz.lean)，对应 [Alon 1999 定理 1.2](https://web.math.princeton.edu/~nalon/PDFS/null2.pdf#page=2) 的整环形式。`finite_labels` 先给有限列表并集编整数号，最后拉回着色。专项审计追踪展开、状态分类、闭合唯一性、精确系数及选色，并排除直接使用原有定向系数和全着色界。

本页只验证引理 3.2 的结论及所述局部加强。没有把后续带额外半边冲突的引理 3.3、结构引理 3.4、定理 3.1 或算法复杂度计入本组。
