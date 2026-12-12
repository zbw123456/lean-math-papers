# 五阶皇冠图的五色列表全着色

五阶皇冠图由完全二部图 \(K_{5,5}\) 删去对角完美匹配组成，有十个顶点、二十条边，度数均为四。每个顶点和每条边各自得到一份至少含五种不同颜色的列表。目标是从这些列表选色，使邻顶点、共端点边及关联的顶点和边各自异色。列表允许彼此不同。

## 普通着色的文献依据

MacKeigan 与 Janssen 的 *Total Colourings of Direct Product Graphs*，预印本于 2018 年首次提交，2019 年修订，发表于 2020 年《Contributions to Discrete Mathematics》15(1), 67–71。第 69–70 页定理 2.3 的证明引用 Yap 关于完美彩虹匹配的结果，从完全二部图的边着色构造皇冠图的普通全着色。删去匹配后，让每对端点同时取这条匹配边的颜色。这说明普通五色如何实现。本项目用整数图多项式处理五阶皇冠图的独立列表，并计算下面选定方向的精确系数。[预印本](https://arxiv.org/abs/1807.05842) · [期刊全文，第 69 页](https://cdm.ucalgary.ca/article/download/62679/54021/204863#page=3)

## 多项式与计数

用 5×5 矩阵的对角元表示左侧五个顶点，非对角元表示边，另置五个右侧顶点变量。每一行的五个变量组成一颗星。每一列用该列的右侧顶点替换对角元，构成另一颗星。十颗星各贡献一个按递增索引排列的 Vandermonde 乘积。余下二十个因子取相邻两岸顶点之差，方向为右减左。被提取的单项式在三十个对象中的每一个上指数均为四，总次数为 120。

有限差分在各坐标使用整数点 0,1,2,3,4 及权重 1,−4,6,−4,1，四阶矩为 24。如果某颜色出现在左顶点 i，却没有出现在与它配对的右顶点，它就同时缺席整个右岸。每一列对应的星必须在某条边使用该颜色，各行内的单射性将五个列指标映入除 i 之外的四个行指标，产生矛盾。故对角处的左右顶点同色，且五个这样的颜色互异。用颜色置换将它们依次变成 0,…,4 后，矩阵的每行和每列都是置换，且第 i 个对角项等于 i。由此得到所有有效网格点与“颜色置换、五阶幂等拉丁方”之间的双射。

每张幂等方的符号取五个行置换与五个列置换的符号之积。五色在每行以及右岸各使用一遍，权重之积为 96⁶。每个星的 Vandermonde 绝对值为 288，二十个两岸因子的乘积为 82,944。恒等式 96⁶ × 288¹⁰ × 82,944 = 24³⁰ 抵消有限差分提取公式的分母。全局颜色置换对十个星贡献偶数次符号，故每个有效网格点留下其幂等方的符号。五阶 48 张幂等方中正号 36 张、负号 12 张，所求整数系数为 5! × (36−12) = 2,880。

由 Alon 的组合零点定理，非零系数保证在任意上述列表上有一个多项式值非零的格点。端点表保留全部顶点和边的原始列表以及所有全着色冲突。一个顶点和它的四条关联边构成五个必须互异的对象，得到统一列表阈值五。整数系数的方向、五阶幂等方的符号分解与任意列表的推导作为项目内的证明登记。[Alon，*Combinatorial Nullstellensatz*，定理 1.2](https://web.math.princeton.edu/~nalon/PDFS/null2.pdf)

## Lean 对照

- `BKWCrownGrid.gridEquiv` 在五色格点上给出双射。`BKWCrownPolynomial.extract` 对每个对象提取四次项。`BKWCrownWeights.paint_score` 验证符号和大小。`BKWCrownCoefficient.coefficient_by_sign` 将整数系数归约到签名和。
- `BKWCrownCatalogue.encode_mem` 证明逐行搜索的完备性。`BKWCrownLatinExhaustion.exhaustive` 用 24 个分支核验搜索输出。`BKWCrownLatinValue` 中的 `card`、`positive_card`、`negative_card`、`signed_count` 分别给出总数、正负数和符号和。独立复算可运行 `python3 scripts/bkw_crown_five_count.py --lean-data MathPapers/Combinatorics/BKWCrownLatinData.lean`。Lean 内核独立核查分支等式。
- `BKWCrown.coefficient` 和 `BKWCrown.lists` 将系数与五色列表全着色联系起来。`BKWCrown.list_number` 给出最小统一阈值。图的编号为左岸 0 至 4、右岸 5 至 9，行列编号不同的二十对各有一条边。`BKWCrownEndpoints.cross_iff` 和 `BKWCrownEndpoints.same_shore` 逐一刻画跨岸邻接和同岸独立性。自然数颜色列表按不同标签计数，允许重复。`BKWCrownExamples` 分别验证正贡献、负贡献和常值着色的零贡献。
