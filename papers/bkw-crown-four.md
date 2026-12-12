# 四阶幂等拉丁方分类与立方体图系数核对

$K_{4,4}$ 删去一组完美匹配后得到八点立方体图。四阶不满足[奇素数阶皇冠图定理](bkw-crown-general.md)的假设，但仍可使用对一切正阶成立的[精确系数公式](bkw-crown-exact.md)。本组给出第二条证明路径。它从四阶幂等拉丁方的完整分类得到系数 $+48$ 和精确列表全色数四，再单独与[八点简单二部图结果](bkw-eight-vertices.md)中的系数 $-48$ 核对。

## 两个方阵

用 $0,1,2,3$ 同时标号行、列和符号。固定 $A(i,i)=i$ 后，全部方阵为

$$
\begin{pmatrix}
0&2&3&1\\3&1&0&2\\1&3&2&0\\2&0&1&3
\end{pmatrix},
\qquad
\begin{pmatrix}
0&3&1&2\\2&1&3&0\\3&0&2&1\\1&2&0&3
\end{pmatrix}.
$$

以下名称省略前缀 `MathPapers.Combinatorics.BKWCrownFour`。`Latin.inverse` 逐项核实两张表的第 $i$ 行置换与第 $i$ 列置换互逆。`Latin.model` 用这两个复合等式证明每行、每列均为双射。

1. 由行列单射性，$A(0,1)$ 只能为 $2$ 或 $3$。`Latin.key_choice` 用这个值选定候选表。
2. `Latin.Possible` 只检查局部条件。对角元等于下标，非对角元避开行号及列号。第零行必须满足已指定的第二个位置，其他行必须避开同一列第零行的值。
3. `Latin.Viable` 要求选定一个值后，同一行每个其他位置都还能取某个不同的候选值。再对筛过的候选重复一次。`Latin.forced` 通过 Lean 内核的 `decide` 对两张表、四个行号、四个列号和四个候选值逐项核对，证明剩余值只能等于表中的值。例如第一张表的行号 1 最初有 $\{2,3\},\{1\},\{0\},\{0,2\}$ 四个候选集。第一轮排除末位的 0，第二轮排除首位的 2。
4. `Latin.row` 从任意合法方阵给出两轮筛选所需的见证。`Latin.classify` 先确定第零行，再确定其余各行。`Latin.distinct` 在 $(0,1)$ 区分两张表，`Latin.card` 将总数固定为二。

## 符号、着色与旧结果

`Latin.positive` 用对应行列互逆证明符号积为正一。故 `Latin.signed_sum` 得到 $S=2$，并由
$$
(-1)^{4\binom42}\,4!\,S=48
$$
得到 `BKWCrownFour.coefficient`。`lists` 用组合零点定理为每个顶点、每条边各自至少四色的列表选色。`list_number` 结合顶点及其三条关联边的下界得到最优性。这两个主模块不导入旧立方体宿主的系数与选色模块。

`Comparison.graph_eq` 证明新旧端点向量在 Lean 中定义相等。`Comparison.position_slot` 核对二十个对象各自的变量位置。`Comparison.orientations` 逐个列出行星、列星与相邻两侧顶点间的差因子，将每对变量编号按降序排列后，恰为旧的 60 个因子组成的列表的一个排列。其中需要反转 21 对，故两个系数相反。`Comparison.coefficients` 以两边的独立数值证明此等式。`Comparison.cube` 直接用新证明在旧图上重得最优统一界，未诉诸旧的 `BKWCubicEight.cube_exact`。

## 与论文的对应

[BKW，1997 年发表本，第 7 节第 202 页猜想 C](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 在最大度三时要求顶点五色、边四色。这里顶点也只需四色。普通全着色与彩虹完美匹配的联系见 MacKeigan 和 Janssen [2020 年发表本，第 69–70 页定理 2.3 的证明](https://cdm.ucalgary.ca/article/download/62679/54021/204863#page=3)，[预印本元数据](https://arxiv.org/abs/1807.05842v2)记载 2018 年首发、2019 年修订。独立列表部分使用 [Alon，1999 年发表，作者版第 2 页定理 1.2](https://web.math.princeton.edu/~nalon/PDFS/null2.pdf#page=2)。此次分类和系数核对均属本地证明，不作首创声明。
