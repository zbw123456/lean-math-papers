# 四点岸恰有三列不能贪心补色的情形

[BKW 1997 年发表本第 202 页第 7 节](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19)的猜想 C 给二部多重图每点 Δ+2、每边 Δ+1 种列表色。本批保留点预算，允许边 uv 仅给 max(d(u),d(v))+1 色。原文独立预印本年份未核定。下面是项目内推导的特例及障碍，未判断数学首创性。

使用[四点岸的匹配归约](bkw-four-bank.md)中的约定。X 是四个顶点的岸，另一岸中满足 d(y)+|N(y)|≥Δ+2 的顶点组成 H，称为难列。d 逐条数平行边，N 只数不同邻点。假设 H 恰好三列。顶点或边的列表按不同的自然数标签计大小。下面任一条件保证全着色。

- X 至多一行达到最大度。
- 某难列度数至多 Δ−2，或某难列 t 的顶点列表至少有 d(t)+4 色。
- 三个难列的原顶点列表两两不交。
- 三个难列的原顶点列表有一个共同色。

前三项中可单由图判定的低度条件由 [mixed](../MathPapers/Combinatorics/BKWFourDisjointCases.lean) 量化任意列表。三列没有共同色但存在一对相交的情形仍有未决分支，不能据此宣称四点岸或三难列全部完成。

## 两两不交时的八组选择

用[原文定理 3](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=5)着边后，每个顶点从原列表删去关联边颜色，余下至少两种颜色。若不存在全着色，则无论怎样给三个难列各选一个剩余色，总有一行的整个剩余列表都被该行实际相邻的难列颜色覆盖。否则各行独立选色，H 外的列最后贪心补色即可。

三列列表两两不交时，各取两色，得到八组选择。任意阻塞行至少固定两列，故每行至多阻塞两组。Lean 将每组选择编码为阻塞行与一个二进制位，利用从八元集到八元集的单射必满射，证明每行恰剩两色且至少邻接两个难列。[横截组计数](../MathPapers/Combinatorics/BKWFourDisjointPacking.lean) · [实际邻点](../MathPapers/Combinatorics/BKWFourDisjointBlock.lean)

由于对任意边着色都成立，预先强制任一边使用任一合法色，得到边列表包含于对应行列表。上一批 Hall 缺额引理给出至少两列的集合 Y，所含各列均为饱和紧列。把能用边色避开 Y 中对应列列表的行记为 U，则 |U|≤|Y|−2。U 外每行至多邻接 Y 中一列，否则该行的至多 Δ+2 色须容纳两份不交且各至少 Δ+1 色的边列表。因此 Y 只有两列，U 为空，每行恰遇 Y 中一列。

剩下一列 z 的原列表与每行原列表至多共享一色。Δ≥3 时 z 列至少五色，可预留一个四行列表外的颜色。让每条边避开此色后仍可使用定理 3。把该色给 z，各行实际只需避开另一难列的一个颜色，得到矛盾。更小度数时直接使用一岸支撑度至多二的结论。[两列归约](../MathPapers/Combinatorics/BKWFourDisjointTwo.lean) · [预留与收尾](../MathPapers/Combinatorics/BKWFourDisjoint.lean)

## 共同色的双向约束

三列共有一色时，可预留该色并同时给三列。若只有两列含有 c，另一列为 z，先在所有边上避开 c。给前两列同取 c 后，z 的每个剩余色 a 必须对应一个不同的阻塞行，其剩余列表恰为 {c,a}。该行饱和、原表恰有 Δ+2 色、原表含 c，并且邻接 z 和至少一个含 c 的难列。记这样的行集为 A。四行不能全含 c，否则可反向预着整个 X。

由此在失败实例中，任一这样的共同色都满足 2≤|A|≤3 和 |L(z)|≤d(z)+|A|。若 z 未饱和，A 恰有三行。把三行着为 c 再对另一行的每个剩余色作反向阻塞计数，推出四行均饱和，另两列均饱和且原表恰为 Δ+2 色。[正向约束](../MathPapers/Combinatorics/BKWFourDisjointShared.lean) · [反向约束](../MathPapers/Combinatorics/BKWFourDisjointOpposite.lean) · [必要条件](../MathPapers/Combinatorics/BKWFourDisjointProfile.lean)

## 第四色的作用

若 t 列原表至少有 d(t)+4 色，另两列 y、z 的列表必须不交，否则上面的共同色约束立即矛盾。对这两列的任意一对剩余色 a、b，假设没有行被这两项实际选择完全阻塞，则 t 的每个剩余色必须补足一行的阻塞，且不同色对应不同行。至少四个颜色用尽了四行，因此每行的剩余列表都含 a 或 b。此时改给三列各选一个异于 a、b 的剩余色即可。

故两列的任意配对都单独阻塞某一行。这迫使两列和四行均恰剩两色，且存在共同邻接两列的一行。再强制单边取任一合法色，可推出该行列表同时容纳两份不交且各至少 Δ+1 色的列表，不可能。[四项选择](../MathPapers/Combinatorics/BKWFourDisjointFourth.lean) · [两列刚性](../MathPapers/Combinatorics/BKWFourDisjointWide.lean)

[八点二十边样例](../MathPapers/Combinatorics/BKWFourDisjointExamples.lean)有两列和两行饱和，第三难列恰为 Δ−2 度。另检查了一组两两不交的顶点列表。结论是存在性，本批没有验证总运行时间。
