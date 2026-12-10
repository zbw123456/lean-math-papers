# 度数、不同邻点数与偶多重圈

设 $G$ 为有限无自环二部多重图。对顶点 $v$，令 $d(v)$ 为计入重数的度数，$s(v)$ 为不同邻点数。若每条边 $uv$ 的列表有至少 $\max\{d(u),d(v)\}$ 个不同颜色，每个顶点 $v$ 的列表有至少 $d(v)+\max\{2,s(v)\}$ 个不同颜色，则存在列表全着色。Lean 给出了在端点表上运行的求解器。这是本项目组合 BKW 的定理 3 与顶点列表着色引理得到的推论。[BKW 原论文，印刷页 185–191](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=2) · [求解器和正确性](../MathPapers/Combinatorics/BKWSupportLists.lean)

先用定理 3 对边着色。删去每个顶点的关联边已经使用的颜色，该顶点至少保有 $\max\{2,s(v)\}$ 种颜色。对每个连通分量，若有一点的列表大于该点的不同邻点数，可从该点的富余颜色完成顶点着色。其余情形中，分量内每一点至少有两个不同邻点。取只有一个可能与外部相连的端块，这个块的某个内部点在块中仍有两个不同邻点。由二部性，该块既不完全也不是奇圈，满足已验证的顶点列表着色块条件。顶点从删色后的列表中取色，所以拼接时仍避开所有关联边。[端块存在](../MathPapers/Combinatorics/BKWEndBlock.lean) · [顶点列表着色](../MathPapers/Combinatorics/BKWVertexTheorem.lean)

特别地，令 $\Delta$ 为按重数计算的最大度。当每个 $v$ 都满足 $d(v)+s(v)\le\Delta+2$ 时，边列表只需 $\Delta$ 色，顶点列表只需 $\Delta+2$ 色。这覆盖每点至多有两个不同邻点的全部二部多重图，包含环长为偶数、每束重数任意的多重圈。Lean 允许两组完美匹配中的边反向存储、重复或缺失，以一个置换指定其中一组。四个顶点七条边的实例两侧各有一个四度点，每点均有两个不同邻点，检查了边四个颜色、顶点六个颜色时的求解输出。[偶多重圈接口](../MathPapers/Combinatorics/BKWEvenMulticircuit.lean) · [实例](../MathPapers/Combinatorics/BKWSupportExamples.lean)

Kostochka 和 Woodall 2002 年关于偶多重圈的结果研究列表全色数与普通全色数的精确相等性。本条目核对了其论文前两节的陈述，所验证的逐对象混合预算推论直接使用前述 BKW 证明。[期刊论文全文](https://kostochk.web.illinois.edu/docs/2004/jgt02w2.pdf)
