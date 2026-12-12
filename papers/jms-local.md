# 删去局部构形后的可执行回填

M. Juvan、B. Mohar、R. Škrekovski，[List Total Colourings of Graphs](https://doi.org/10.1017/S0963548397003210)，*Combinatorics, Probability and Computing* 7 (1998)，181–188 页。独立预印本年份未核实。出版社页面用于题录，论证核对[公开文本](https://www.academia.edu/92571669/List_Total_Colourings_of_Graphs)第 3 节 187–188 页的定理 3.1 及其证明。

第 188 页推论 3.1 的整图算法需要把较小问题的答案扩充到原图。本批对应[本项目的定理 3.1 归纳](jms-bound.md)中的三个删行分支。输入的局部列表以自然数标签表示，可含重复项。假设每个列表有至少五个不同颜色，顶点度按普通边重数计算，最大度至多三。

- `JMSLocalLight.solve` 对度至多二的端点，先用剩余列表首色补一条关联边，再补端点。两次均至多遇到四个已着色冲突对象。
- `JMSLocalParallel.success` 适用于两条平行边及一条从其中一端接到别处的边。删去这三条边及两个端点，共五个对象。沿用此前平行束的局部计数和 Hall 引理，证明存在局部可行赋值。程序按顶点和行号顺序枚举这五个对象的原始列表，寻找满足剩余列表条件和局部冲突条件的第一个赋值。`JMSLocalEnumerate.trials` 给出枚举数量上界 $(q+1)^5$，其中 $q$ 是含重复项的最大列表长度。
- `JMSLocalCubic.solve` 从余下图的着色中生成圈顶点、圈边和圈外边的剩余列表，调用[局部动态规划](jms-dp.md)。`JMSLocalCubic.recover` 用有限位置扫描得到每个被删对象的颜色，不需不可计算的逆函数。正确性证明用[圈内冲突核对](jms-paste.md)及槽位单射性。

后两个分支共用 `JMSLocalPaint.paint`。它只写入被删对象，保留其余已着色对象。证明给出实际返回表的合法性。这里只验证局部回填，枚举上界不能当作整图算法的运行时间。
