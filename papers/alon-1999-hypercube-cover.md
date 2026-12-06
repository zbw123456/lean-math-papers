# Alon（1999）定理 6.3 · 漏掉一个顶点的立方体覆盖

在实空间 \(\mathbb R^n\) 中指定一个顶点 \(w\in\{0,1\}^n\)。若 \(m\) 个仿射超平面都避开 \(w\)，且每个其余顶点都至少落在一个平面上，则 \(m\ge n\)。对每个 \(w\)，最少所需的平面数恰为 \(n\)。Alon 作者稿第 12 页给出定理 6.3 和多项式证明，末句指出界可取等。文献 [7] 的期刊第 79 页给出同一下界，并用 \(n\) 个坐标面说明取等。[Alon 作者稿，第 12 页](https://www.tau.ac.il/~nogaa/PDFS/null2.pdf#page=12) · [Alon–Füredi（1993），第 79 页](https://web.math.princeton.edu/~nalon/PDFS/Publications/Covering%20the%20cube%20by%20affine%20hyperplanes.pdf#page=1)

## 坐标翻转

Lean 用非零实法向量和实截距表示方程 \(a\cdot x=b\)，用 `Fin m` 编号平面，允许重复。谓词 `CoversExcept H w` 同时要求 \(w\) 是顶点、每个平面避开 \(w\)，以及其余每个顶点都被覆盖。[定义与证明](../MathPapers/Combinatorics/HypercubeCover.lean)

在 \(w_i=1\) 的坐标上取 \((T_w x)_i=1-x_i\)，在 \(w_i=0\) 的坐标上保持 \(x_i\)。这个映射是对合，保持布尔顶点，且 \(T_w(0)=w\)。将 \(a\cdot x=b\) 沿 \(T_w\) 拉回，得到 \(a'\cdot x=b-a\cdot w\)，其中 \(a'_i=(-1)^{w_i}a_i\)（这里将比特视为整数指数）。符号翻转保持法向量非零。`liesOn_pullback` 证明新旧方程的点归属等价，`cover_at_origin` 将整个覆盖归约到漏掉原点的覆盖。

## 原点归一化与关键系数

归约后把各平面记为 \(a_j\cdot X=b_j\)。它们都避开原点，因此每个 \(b_j\ne0\)。写

\[
Q(X)=\prod_{j=1}^{m}(a_j\cdot X-b_j),\qquad
D(X)=\prod_{i=1}^{n}(1-X_i),\qquad
P(X)=Q(0)D(X)-Q(X).
\]

**作者稿第 12 页的符号需修正。** 该页把第一项写成 \((-1)^{n+m+1}(\prod_j b_j)\prod_i(X_i-1)\)，然后减去 \(Q(X)\)。照此代入原点得到 \(-2Q(0)\)，而 \(Q(0)=\prod_j(-b_j)\ne0\)。保留两项之间的减号时，指数应为 \(n+m\)。`printed_sign_at_origin` 核对印刷式的原点值，`normalized_indicator` 证明修正后的第一项恰为 \(Q(0)D(X)\)，`coverPolynomial_eval_zero` 证明 \(P(0)=0\)。[作者稿的公式](https://www.tau.ac.il/~nogaa/PDFS/null2.pdf#page=12) · [符号核验](../MathPapers/Examples/HypercubeCover.lean)

| Lean 声明 | 证明的步骤 |
| --- | --- |
| `factorProduct_degree_le`、`coverPolynomial_coeff` | 每个仿射因子的次数至多为 1。若 \(m<n\)，则 \(Q\) 对全变量单项式的系数贡献为零，从而 \([X_1\cdots X_n]P=(-1)^n Q(0)=(-1)^{n+m}\prod_j b_j\ne0\)。 |
| `boolean_nonzero` | 这个系数和次数上界给出 \(\deg P=n\)。向每个坐标的二元集 \(\{0,1\}\) 应用组合零点定理，得到一个 \(P(x)\ne0\) 的顶点。 |
| `coverPolynomial_vanishes` | 原点处两项相消。其余每个顶点至少有一个坐标为 1，又至少在一个给定平面上，所以 \(D(x)=Q(x)=0\)。 |
| `origin_bound`、`theorem_6_3` | 网格上的两种结论矛盾，故 \(n\le m\)。再用坐标翻转得到任意漏点版本。 |

## 逐顶点取等与边界

对给定的 \(w\)，取 \(n\) 个平面 \(x_i=1-w_i\)。每个平面都避开 \(w\)。任意其他顶点至少有一个坐标与 \(w\) 不同，因而落在对应的平面上。`oppositeFaces_cover` 给出显式覆盖，`least_cover_size` 将这个见证和下界合成最小值声明。零维立方体只有一个顶点，空族恰好漏掉它，最小值为 0。[取等证明](../MathPapers/Combinatorics/HypercubeCover.lean)

七个检验涵盖印刷式的符号、零维、正维空族、一维漏掉 1、斜直线 \(2x+3y=7\) 翻转为 \(-2x+3y=5\)、三维混合顶点取等，以及去掉“避开指定顶点”后两个平行平面即可覆盖三维立方体的全部顶点。[边界与实例](../MathPapers/Examples/HypercubeCover.lean)

## 依赖审计

九个入口分别追踪坐标归约、原点消去、符号恒等式、关键系数、布尔网格非零点、逐点消失、主定理、取等构造及最小值。主定理的传递依赖有 12,467 个声明，显式取等构造有 5,903 个。构造独立于下界和组合零点定理。主证明复用本项目第 6.1 条目中的通用平方自由单项式、原点指示乘积及其引理。其传递依赖中的 mathlib 组合学模块仅有提供组合零点定理的模块。[审计程序](../scripts/CheckAlonCubeDependencies.lean) · [依赖日志](../reports/alon-cube-dependencies.log)

七项拒绝测试分别省略坐标归约、原点消去、平方自由系数、网格非零点、逐点消失、取等构造，或引入包装后的外部覆盖结果。可在项目根目录运行 `python3 scripts/verify.py` 复现构建、公理检查、传递依赖检查和拒绝测试。[拒绝测试](../scripts/check_alon_negative_controls.py) · [机器验证报告](../reports/verification.json)
