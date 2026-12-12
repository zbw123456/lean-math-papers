# 十九边宿主图的六点差分证书

## 文献与适用范围

Borodin、Kostochka 和 Woodall 的 [1997 年发表本，第 7 节猜想 C，PDF 第 19 页](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf#page=19) 对二部图要求边列表有 Δ+1 色，顶点列表有 Δ+2 色。此处证明一个固定的简单二部图特例。该图及其系数计算是本项目的局部推导，原文没有列出这条计算。多项式取非零值的依据为 Alon 的 [1999 年论文定理 1.2，作者版第 2 页](https://www.math.tau.ac.il/~nogaa/PDFS/null2.pdf#page=2)。两篇均按发表年登记，未另认定预印本年份。

图为 `BKWTenFiveHosts.host4`。左右各五点，各自从 0 开始编号，右岸在端点表中再加 5。从完整五乘五表删除 (0,1)、(0,2)、(1,0)、(2,0)、(3,3)、(4,4)，两岸各有一个三度点，其余均四度。`BKWHostFour.lists4` 证明顶点列表至少六种颜色、边列表至少五种颜色时可全着色。各表独立，重复自然数标签只算一次。其他图的归约需另证。

## 证书如何工作

29 个对象各用一个变量。冲突分为 19 对相邻顶点、38 对关联顶点与边、54 对有公共端点的边。`position` 把对象单射到按求值次序编号的变量，`conflicts` 检查每个冲突都被 `pairs` 覆盖。每对乘一个后变量减前变量的差，得到 111 次齐次多项式。按下列求值顺序对应的指数向量取系数，顺序详见 `BKWHostFour.position`。

```text
0 1 2 3 4 3 4 4 4 4 4 4 5 4 4 4 5 5 4 4 4 4 5 4 4 4 4 5 5
```

`BKWHostSixGrid.moments` 对 0 ≤ d ≤ 5 和 0 ≤ k ≤ d 检查有限差分权重。位置 j 的权重为 (−1)^(d−j) 乘以二项式系数 C(d,j)，当 j>d 时为零。权重乘 j^k 的和在 k<d 时为零，在 k=d 时为 d!。因总次数受限，其他指数向量必有一处低于目标。由此 `signed_sum` 将加权求值和化为系数乘全部阶乘。`trace_agrees` 核对求值表与冲突多项式的因子排列。

`BKWHostSixLight` 以 0 至 5 为六个分支，跳过零因子。`assemble` 核验每个前缀的所有非零延续及各子树加权贡献。`BKWHostSixLightBridge.scan_eq` 把该求值器接回数学定义。生成时的非零前缀树含根共 41,234 个节点，其中 6,562 个走完全部行。902 次拼接和各段终值均由 Lean 检查。节点统计仅说明生成规模，证明不采信外部计算输出。

| 整数项 | 核验值 |
|---|---:|
| 加权和 | 15004527489565696400052166569492480000000 |
| 阶乘乘积 | 1500452748956569640005216656949248000000 |
| 目标系数 | 10 |

经 `BKWCubicPullback.table` 和 `BKWCubicGrid.choose_slots` 调用 mathlib 的 `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero`。这里使用整数整环版本。各列表大小严格超过相应指数，故存在使所有差非零的选色。这一固定图的证书没有给出任意阶的复杂度结论。

## 单进程重算 13 个分片

从项目根目录执行以下 Bash 命令。先构建公共依赖，再把 17 个模块的输出写到独立目录。使用仓库锁定的 Lean 环境，每步独立启动一个内核。分片 0 定义求值表，1 至 11 顺次引用前片。最后一片名为 `BKWHostFourBlocks`，无数字后缀，导出 `numerical`。最后才检查图与列表的对应关系。

```bash
set -eu
bash scripts/lake.sh build MathPapers.Combinatorics.BKWTenFiveHosts \
  MathPapers.Combinatorics.BKWCubicPullback MathPapers.Combinatorics.BKWSectionSevenQuestions
work=$(mktemp -d)
python3 - "$work" <<'PYTHON'
import sys
from pathlib import Path
base = Path(".lake/build/lib/lean")
for obj in (base / "MathPapers").rglob("*.olean"):
    out = Path(sys.argv[1]) / obj.relative_to(base)
    out.parent.mkdir(parents=True, exist_ok=True)
    if not obj.stem.startswith(("BKWHostFour", "BKWHostSix")):
        out.symlink_to(obj.resolve())
PYTHON
for mod in BKWHostSixLight BKWHostSixGrid BKWHostSixLightBridge \
  BKWHostFourBlocks{0..11} BKWHostFourBlocks BKWHostFour
do
  file="MathPapers/Combinatorics/$mod"
  bash scripts/lake.sh env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"
    exec lean -j1 -DwarningAsError=true -R . -o "$1/$2.olean" "$2.lean"' sh "$work" "$file"
done
```

全仓核验仍使用 `python3 scripts/verify.py`。本组八个审计入口覆盖矩、差分恒等式、分片拼接、求值器桥接、数值证书、加权和、系数及着色。十个拒绝对照包括八个缺失依赖与两次错误路线替换。
