# 奇素数阶幂等拉丁方的行列符号和

设 $p>2$ 是素数。对每张以素域为行、列和符号集合的拉丁方 $A$，要求逐点满足 $A(i,i)=i$。把每一行和每一列看作置换，将这 $2p$ 个置换的符号相乘，记为 `parity A`。本组证明满足条件的全部方阵的符号和模 $p$ 非零，从而整数和也非零。求和遍历有标号的方阵，行、列均可任意取值，只需满足拉丁方约束和指定的主对角线。

## 与文献的对应

这是为研究 [BKW 猜想 C（1997，第 7 节，第 202 页）](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 中皇冠图特例准备的本地辅助结果。MacKeigan 和 Janssen 在定理 2.3 的证明中从完全二部图的彩虹完美匹配构造皇冠图的普通全着色。匹配可以排到主对角线上，再把该位置的颜色标成其行号。这解释了幂等条件的来源。本组的结论止于符号和，图多项式系数及任意列表的全着色需要另行证明。[2018 年预印本，2019 年修订，版本元数据](https://arxiv.org/abs/1807.05842) · [2020 年发表本，第 69–70 页](https://cdm.ucalgary.ca/article/download/62679/54021/204863#page=3)

Drisko 在 1998 年论文第 1 页把 fixed diagonal 定义为主对角元全为 0，即常对角（unipotent）条件。其定理 4 的公式 (4) 计算这一常对角归一化计数的同余，证明中的公式 (5)–(9) 按轨道处理带符号和。本组使用类似的轨道思想，作用同时平移行、列和符号，以保持各对角元互不相同的幂等条件。Lean 的结论只断言本组计数非零，未将它等同于 Drisko 的计数。该参考文献采用发表本，未核定单独的预印本年份。[Drisko，EJC 5，R28，第 1、3–4 页](https://ftp.gwdg.de/pub/misc/EMIS/journals/EJC/Volume_5/PDF/v5i1r28.pdf)

## 两次取不动点

1. `BKWCrownOrbit.fixed_weight` 先按模 $p$ 权重分层，在每一层应用 mathlib 的 `IsPGroup.card_modEq_card_fixedPoints`。任意平移不变的权重都可以只在不动点上求和。
2. `BKWCrownDiagonal.move` 将 $A(i,j)$ 换成 $A(i+s,j+s)-s$。行列置换在重排后各自共轭，故 `BKWCrownExcess.invariant` 保持符号。`BKWCrownDiagonal.correspondence` 把不动点写成 $i+f(j-i)$。精确条件是 $f(0)=0$，且 $f$ 与 $x\mapsto x-f(x)$ 都是双射。本文采用这个减法约定来描述归一化完全映射。`extend_weight` 用奇性将方阵符号化为上述两个置换符号的乘积。
3. 再作平移 $f_s(x)=f(x+s)-f(s)$。奇素域里的平移是偶置换，因每个平移都是另一个平移的平方。`BKWCrownFunction.classification` 证明不动点恰是 $f(x)=kx$，其中 $k\notin\{0,1\}$。这一步用了素域加法群由 1 生成，结论只覆盖素数阶。
4. 令 χ 为乘以非零元素时所得置换的符号，并在 0 处延拓为 0。`BKWCrownFixed.complete_sum` 把带符号和模 $p$ 化为 $\sum_k\chi(k)\chi(1-k)$。两个排除的斜率在该和中贡献零。`BKWCrownCharacter.sign_sum_eq` 用双射 $x\mapsto x/(1-x)$ 将和化为 $\sum_x\chi(x)-\chi(-1)$。平凡特征给出 $p-2$，非平凡特征给出 $-\chi(-1)$，两者模奇素数均非零。
5. `BKWCrownExcess.excess_mod` 和 `excess_ne_zero` 分别给出模素数和整数结论。`BKWCrownTransport.signed_count` 用同一个等价同时搬运行、列、符号，在 `Fin (n+1)` 上得到整数和非零，假设 $p=n+1$ 且 $p>2$。作为边界说明，二阶时幂等条件迫使两个非对角位置同时避开 0、1，因此没有这样的拉丁方。

## mathlib 对照

`BKWCrownCharacter` 直接导入 `Mathlib.NumberTheory.MulChar.Basic`、`Mathlib.GroupTheory.Perm.Sign` 与项目的 `BKWPrimeOrbit`。乘法特征由 `MulChar.ofUnitHom` 定义，分别使用 `MulChar.sum_one_eq_card_units` 和 `MulChar.sum_eq_zero_of_ne_one`。分式变换参考 Michael Stoll 在 mathlib 中的 `jacobiSum_nontrivial_inv` 证明，本地 `mobius_sum` 将其表为对任意整数值函数成立的换元式。七个源模块均无 `Mathlib.NumberTheory.JacobiSum.Basic` 的直接导入。[固定版本 MulChar/Basic](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/MulChar/Basic.lean#L550-L570) · [JacobiSum/Basic，第 135–157 行](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/JacobiSum/Basic.lean#L135-L157)
