# 共享圈外点的局部列表全着色

接续[引理 3.2](jms-cycle-halfedges.md)及[引理 3.3](jms-thick-halfedges.md)。主文献为 M. Juvan、B. Mohar、R. Škrekovski，[List Total Colourings of Graphs](https://doi.org/10.1017/S0963548397003210)，1998 年正式发表，独立预印本年份未核实。核对[公开文本](https://www.academia.edu/92571669/List_Total_Colourings_of_Graphs)第 3 节 187–188 页，引理 3.4 及定理 3.1 的证明。原文借助换圈及单独处理完全图、完全二部图，使后续补色至多需要一对额外的半边冲突。以下是项目内另一种局部处理，不主张文献首创。

## 统一预算

沿用[最短圈的行标](jms-ring.md)。$z_i$ 是位置 $i$ 的圈外邻点，$r_i$ 表示所有满足 $z_j=z_i$ 的位置个数，包括 $i$。`JMSPatternColor.frame_color` 假设每个圈顶点、每条圈边及每条圈外边的可选颜色数分别至少为 $4,5,r_i+1$。它同时满足圈内部全着色冲突和所有共享外端点的异色要求。颜色类型不要求有限，列表是有限集。

1. 所有外端点互异时，各圈外边至少两色，直接应用[引理 3.2](jms-cycle-halfedges.md)。
2. 恰一对重合时，该对至少三色，应用[引理 3.3](jms-thick-halfedges.md)。
3. 有两组不同的无序重合对时，最短性迫使圈长为三或四。三圈的两对必相交且覆盖三点，所以三条圈外边均至少四色。四圈的两对都是对角位置且覆盖四点，每条至少三色。分别应用[小圈多项式](jms-small-halfedges.md)的三边全异或两对异色结论。

`JMSPatternCases.tri_pairs` 和 `quad_pairs` 仅检查有限位置关系，由 Lean 内核归约。列表取色仍从多项式结论推导。这里尚未证明从原图删去圈并着色以后，一定可以获得这些可用列表。
