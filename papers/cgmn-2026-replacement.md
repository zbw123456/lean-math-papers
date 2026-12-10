# 正则图的块替换与全着色

Cames van Batenburg、Goedgebeur、Mazzuoccolo 和 Negrini 的预印本于 2026 年 11 月 27 日发布 v1。这里对应正文第 2 页的替换构造、第 3 页命题 3、第 4 页引理 4 与推论 5，以及第 6 页命题 7。出版年份尚未登记。[原文 v1](https://arxiv.org/pdf/2611.37707v1)

## 替换图

设有限无自环基图有 $b$ 个顶点、$m$ 条边，每个顶点关联 $t$ 条边，且 $t\ge3$。将每个顶点换成一个 $K_{t-1,t}$。较小侧称为私有顶点，较大侧的 $t$ 个端点与原顶点的关联边一一配对。每条原边在对应端点之间变为一条连接边。Lean 的图保留每条边的标识，因此即使基图有平行边，也能区别这些配对。构造接受各顶点的任意关联边编号，并能从度数等式选取编号。[原文第 2 页](https://arxiv.org/pdf/2611.37707v1#page=2) · [端点和图](../MathPapers/Combinatorics/CGMNReplacement.lean)

替换图有 $(2t-1)b$ 个顶点和 $bt(t-1)+m$ 条边。私有顶点关联 $t$ 条块内边，每个端点关联 $t-1$ 条块内边与一条连接边，故替换图仍为 $t$ 正则。块内着色、两端点异色以及连接边与其相邻对象异色，一起给出端点表上的全着色。从全着色也可限制回任意一个块。[基数与度数](../MathPapers/Combinatorics/CGMNReplacementDegrees.lean) · [两种表示间的转换](../MathPapers/Combinatorics/CGMNBlockTransfer.lean)

## 命题 3 的普通全色数

在非空基图上，私有顶点及其 $t$ 条关联边必须使用 $t+1$ 个不同颜色。为构造达到下界的着色，原文在端点辅助图上使用 Brooks 定理。Lean 改用等价的关联二部图，其两侧分别为块和连接边，每个端点成为一条关联边。这张图两侧的度数分别为 $t$ 和 $2$，本项目的 BKW 定理 3 给出端点的 $t$ 色着色，使同块的端点两两异色，同一连接边的两个端点也异色。然后按原文作模 $t$ 的循环平移为块内边着色，并将额外的颜色 $t$ 用于私有顶点及连接边。图级结论以最小值表达普通全色数恰为 $t+1$。[原文第 3 页](https://arxiv.org/pdf/2611.37707v1#page=3) · [端点着色与循环平移](../MathPapers/Combinatorics/CGMNOrdinaryBlocks.lean) · [图级命题](../MathPapers/Combinatorics/CGMNReplacementBounds.lean)

## 引理 4 与推论 5 的共同列表

在一个块内，若全部顶点和块内边共用恰有 $t+1$ 色的集合 $L$，则每种合法全着色都满足下列三点。

- $t$ 个端点使用两两不同的颜色。
- $t-1$ 个私有顶点共用某个颜色 $\ell\in L$。
- 每个端点连同它的全部块内关联边恰好使用 $L\setminus\{\ell\}$。

如果两个端点重复用色，每个私有顶点都必须在关联边上使用该色。这样需要把 $t-1$ 条互不冲突的同色边放到剩下的 $t-2$ 个端点上。Lean 用有限集像的基数排除这种情形。于是任一合法连接边都避开 $L\setminus\{\ell\}$，若连接边也从 $L$ 取色，它必取 $\ell$。三次块的实例还检查了连接边从 $L$ 外取色的情形。[原文第 4 页](https://arxiv.org/pdf/2611.37707v1#page=4) · [引理、推论与实例](../MathPapers/Combinatorics/CGMNBlockPalette.lean)

## 命题 7 的列表上界

给替换图的每个顶点、每条边独立指定至少 $t+2$ 个不同颜色。连接边构成匹配，可先从各自的列表取色。接着按块的编号递增着色。每个端点避开其连接边颜色，若对端所在的块已处理，再避开对端颜色。每条块内边只需避开其关联端点的连接边颜色。由此每个块的私有顶点、端点和块内边分别至少保有 $t+2,t,t+1$ 色，正好可以应用引理 8。Lean 的良基递归保证此前处理的块始终保持原着色。图级定理对空基图也成立。[原文第 6 页](https://arxiv.org/pdf/2611.37707v1#page=6) · [逐块扩展](../MathPapers/Combinatorics/CGMNBlockUpper.lean) · [引理 8](cgmn-2026-lemma-8.md)

## 范围与复核

上述普通全色数和列表上界覆盖非空的有限无自环正则多重基图。对命题 7 可去掉非空条件。实例包括 $K_4$ 基图产生的 20 点、30 边三正则图，两点间三条平行边的基图，以及空图。命题 6 的坏列表构造是确定最小列表全色数所需的另一项结论。[边界实例](../MathPapers/Examples/CGMNReplacement.lean) · [机器报告](../reports/verification.json)

运行 `python3 scripts/verify.py` 可以重做全项目的公理检查和依赖审计。此批的 15 个入口覆盖端点配对、度数、全图拼装、共同列表、两个图级命题及其合取。17 个拒绝对照检查必要步骤的遗漏，以及把普通着色与列表着色两条证明相互替代的尝试。[依赖审计](../scripts/CheckAlonFinalDependencies.lean) · [拒绝对照](../scripts/check_alon_negative_controls.py)

命题 6 补上统一列表下界后，得到非空简单基图的两种精确色数与二部反例族。[定理 2 与坏列表](cgmn-2026-exact-gap.md)
