# 混合预算下的删点核算法

这是 [Borodin、Kostochka 和 Woodall 1997 年发表本，第 7 节第 202 页猜想 C](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 的条件性算法，采用 [Juvan、Mohar 和 Škrekovski 1998 年发表本推论 3.1，第 188 页](https://doi.org/10.1017/S0963548397003210) 的项目内构造。两文独立预印本年份均未核定。原文阅读范围及项目构造的差异见 [次三次图程序笔记](jms-time.md)。以下混合删点规则、组合程序和具体时间常数是项目内推导。

## 输入和输出

`BKWThresholdAPI.run` 在无自环多重图上接受自然数颜色，按每张输入表中的不同颜色数判断宽度，允许重复项。它先检查两个预算 $a,b$ 是否均至少为 5，所有顶点表宽度是否至少 $a$、边表宽度是否至少 $b$。然后计算 [混合删点核](bkw-threshold-kernel.md)，保留核内所有平行行。若核的最大度不超过 3，复用 `JMSRunAPI.run`，再逆序回填。当 $D\ge4$ 时可选 $a=D+2,b=D+1$。取 $D=\Delta$ 并保留二部性即为带核条件的猜想 C 特例。一般猜想依旧开放登记。

`success` 和 `correct` 分别保证满足上述充分条件时有合法输出、任何成功输出都合法。`failure` 刻画返回空值的充要条件，即至少有一项充分条件失败。这不判定着色是否存在。四条平行边的例子使用两端相同的六色表和每条边相同的五色表。预算 $(6,5)$ 时核为空，程序成功。把预算改为 $(5,5)$，核为全集，程序拒绝，但输入表本身未变，原解仍合法。

## 时间界

令 $q=n+m+\sum_x |V_x|+\sum_e |E_e|+1$，表长按原始项数计。`BKWThresholdCorollary.mixed` 给出上述混合特例的合法输出和 $1002000000(q+1)^{22}$ 上界。`guarantee` 对任意满足条件的 $a,b$ 给出同一结论。`time_bound` 对拒绝分支也有效。

沿用 `BKWMachine.Work` 和 `BKWVertexClock.Meter` 顺序扫描模型。预算和颜色按单字比较。输入检查、构造诱导表、每轮选点按 `BKWSixClock.phase` 收费。选点扫描顶点及关联行，测试每条候选边的两端关联行并集，均为固定层数的表扫描。删点和回填递归各至多 $n$ 轮，回填复用 `BKWCoreTime.addM` 的逐行扫描。`BKWCoreTime.overhead` 给出 $2000000(q+1)^{10}$ 的查核和回填预算。核表的各维度与每行长度受原参数控制，`JMSTimeRecursion.runM` 计算剩余图着色，`JMSTimeCorollary.polynomial` 的原有余量也覆盖新程序的输入和诱导表扫描。`BKWThresholdMeter.polynomial` 合并上述界。该模型不计算自然数的逐位操作，也没有对 Lean 编译器或实际运行秒数给出界。
