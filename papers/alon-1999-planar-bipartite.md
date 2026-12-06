# Alon 定理 7.4 · 平面二分图的三元列表着色

设 \(G\) 是有限简单平面二分图。给每个顶点一个至少含三种颜色的有限列表，可以从各自列表选出一种颜色，使相邻顶点异色。Alon 在作者稿第 15 页引述定理 7.4，并以 \(K_{2,4}\) 说明常数 3 达到。Alon 与 Tarsi 的原证明见 1992 年期刊版第 130–131 页引理 3.1、定理 3.2 和推论 3.4。作者稿与该引文均已核对全文。[Alon 作者稿，第 15 页](https://web.math.princeton.edu/~nalon/PDFS/null2.pdf#page=15) · [Alon–Tarsi 期刊版，第 131 页](https://kostochk.web.illinois.edu/math581/Alon-Tarsi92.pdf#page=7)

## 定理的输入

`theorem_7_4_graph` 接受一个 `SimpleGraph`、把相邻顶点分开的二分，以及一个球面旋转系统。边标签由所有横跨二分的相邻点对给出，每条边出现一次。颜色可以属于任意类型。证明把所有列表的有限并单射编码为整数，在得到整数着色后逐点解码。[普通图与调色板接口](../MathPapers/Combinatorics/SphericalRotationColoring.lean)

球面模型 `SphereRotation` 为每条边指定左右面，并在二分的每一侧给出绕顶点转动的边置换。左右面在相继的两条边之间相接。全图满足欧拉等式
\[
|V|+|F|=|E|+c(G)+c(G^*).
\]
这里的两个分量数都由相邻端点生成的等价关系计算。连通球面图的两个分量数都为一。若多个连通分量共用一个外面，对偶可连通，此时右侧为 \(|E|+c(G)+1\)。Lean 从这些全图数据推导每个边子图需要的性质。把任意几何无交叉画法转换成这组旋转数据属于几何与组合嵌入之间的接口，当前模块以组合嵌入为输入。[球面旋转与欧拉公式](../MathPapers/Combinatorics/SphericalRotationColoring.lean)

## 从欧拉等式到定向

1. 对偶面上的有理势函数给每条边赋值为左右面势之差。顶点周围的旋转使这些差望远镜相消，因此在每个顶点平衡。势梯度的核是所有在各连通分量上恒定的函数。关联矩阵与转置矩阵等秩，结合欧拉等式可得每个平衡流均由面势产生。[势梯度与秩](../MathPapers/Combinatorics/SphericalRotationColoring.lean)
2. 对任意保留的边集 \(S\)，将流在删除的边上延拓为零。面势沿被删边的对偶两端相等，因此可下降到面集的商。这样得到 \(S\) 的流与势差对偶。简单二分图上的非零流至少使用四条边。分别取活动面的指示势，每个活动面至少邻接四条区分它与另一面的边，而每条边最多计数两次。结合关联空间的秩，得到 \(|S|\le 2|V(S)|\)，其中 \(V(S)\) 取所有被 \(S\) 触及的顶点。[删边、非零流与密度](../MathPapers/Combinatorics/PlanarDualColoring.lean)
3. 每个顶点准备两个位置，把每条边用 Hall 匹配分派给它某个端点的一个位置，再从这个端点定向。上一条密度不等式给出 Hall 条件，故最大出度至多二。二分图的任意平衡边集都含偶数条边，空边集给出至少一个偶项。局部已验证的定理 7.2 给出列表着色。[Hall 定向与奇偶证明](../MathPapers/Combinatorics/ColoringApplications.lean) · [Alon–Tarsi 多项式定理](../MathPapers/Combinatorics/AlonTarsi.lean)

Alon–Tarsi 在推论 3.4 援引平面简单二分图的经典边界。此处的推导仅使用 \(|S|\le 2|V(S)|\)，直接覆盖至多两个顶点的子图。另一个入口从单个球面树与对偶余树出发，沿对偶树积分，在原图的树上依次消去叶边，也可得到上述对偶性。[树与对偶余树证明](../MathPapers/Combinatorics/PlanarDualColoring.lean)

## 边界与取等

`edgelessMap` 处理任意个孤立点。`matchingMap` 处理任意多条互不相交的桥，所有边的左右面都是同一个外面。包含零条边和一条边的情形。取等图 \(K_{2,4}\) 的二元列表反例通过四个右侧顶点分别封锁左侧两点的四种颜色组合。上界与下界合在一起给出选择数恰为三。[孤立点与桥](../MathPapers/Combinatorics/SphericalRotationColoring.lean) · [取等图](../MathPapers/Combinatorics/BipartiteSharpness.lean)
