# Alon 推论 7.5 的四色定理接入

Alon 作者稿第 15 页的推论 7.5 断言，二连通三次平面图的列表边色数为 3。项目用旋转系统及球面树–余树证书表示平面嵌入，用删除任一顶点后仍连通表示二连通条件。Lean 的结论给出两个最小值，普通边色数与列表边色数都为 3。[作者稿](https://web.math.princeton.edu/~nalon/PDFS/null2.pdf#page=15) · [本地归约](../../MathPapers/Combinatorics/PlaneFourColorBridge.lean)

## 联合构建

上游是 Chris Emery 的 `corun1024/4ct`，固定提交 `3db71e0a786a1f19be04c5266fe3d06fed216885`。联合构建使用该提交的 Lean `v4.34.0-rc2` 与 mathlib `141f6b6455959bfeb0b2a6b04118031191d62683`。项目主构建固定在 Lean `v4.19.0`。[固定上游](https://github.com/corun1024/4ct/tree/3db71e0a786a1f19be04c5266fe3d06fed216885) · [联合构建用的 mathlib 兼容补丁](lean-4.34.patch)

在安装了 elan、Python、NumPy、Git 和 GCC 的 Linux 主机上，从本项目根目录执行以下命令。上游构建会生成可约性证书、编译四色定理并执行其审计。上游公布的单模块峰值内存约为 20 GiB。[上游构建说明及实测资源](https://github.com/corun1024/4ct/tree/3db71e0a786a1f19be04c5266fe3d06fed216885#building)

```sh
git clone https://github.com/corun1024/4ct.git .tools/4ct
git -C .tools/4ct checkout --detach 3db71e0a786a1f19be04c5266fe3d06fed216885
(cd .tools/4ct && ./build.sh)
python3 integrations/fourcolor/check_closed.py cache .tools/4ct
python3 integrations/fourcolor/check_closed.py complete .tools/4ct --report /tmp/alon-7-5-joint.json
```

`complete` 在同一个环境编译本地归约、四面体实例、四色证明的适配器，再运行类型和依赖检查。`--report` 写入实际编译的源码 SHA-256、工具链、依赖边和公理。客户端文件可以写 `import MathPapers.Integrations.FourColor`，把 `--client /path/to/Client.lean` 加到最后一条命令即可检查对 `MathPapers.Integrations.FourColor.corollary_7_5` 的调用。[联合检查器](check_closed.py) · [无条件入口](FromUpstream.lean)

`Assemble.lean` 将构型可约性与中心度数 5 至 11 的七项放电结论合成为有限超地图定理。`Translate.lean` 将上游的四种颜色编号为 `Fin 4`，保留面上颜色恒定与跨边异色两个条件。`FromUpstream.lean` 为这些计算前提逐项提供上游证明，再调用本地的删点连通、Tait 边着色和平面同号归约。[有限超地图定理](Assemble.lean) · [颜色与超地图转换](Translate.lean) · [上游计算前提的实例](https://github.com/corun1024/4ct/blob/3db71e0a786a1f19be04c5266fe3d06fed216885/FourColor/Complete.lean)

联合审计检查无四色参数的完整类型、四面体的实际应用、旧条件声明的拒绝对照、放电七项、16 个可约性分块与编号 0 至 632 的构型证明。另一项审计沿图论和多项式证明检查由删点连通推出无桥、面色转三边着色、平面同号、中心系数、Alon–Tarsi 列表着色以及组合零点定理。[闭合声明与上游审计](CheckClosed.lean) · [多项式路线审计](CheckReduction.lean) · [四面体几何条件](../../MathPapers/Examples/PlaneFourColorDomain.lean)

GitHub Actions 的完整构建在标准 Ubuntu runner 上分组检查放电证明与可约构型。汇总任务恢复上游原始模块入口，按源码、工具链与传递依赖的摘要核对各组编译结果，构建完整的四色定理，再执行上游及本项目的审计。在仓库的 Actions 页面手动运行工作流时，留空 `checkpoint` 会从头构建。重试同一上游版本时可填入上一次生成缓存的运行编号，GitHub 仍可读取的已完成分组会被复用。[工作流](../../.github/workflows/alon-fourcolor.yml) · [分组构建脚本](partition_build.py)

## 第 10 节的平面边列表着色搜索

`MathPapers.Combinatorics.AlonGraphSearch.findPlaneEdges` 以顶点的三条关联边和逐边颜色列表为输入。边编号为 `Fin m`，颜色类型可由调用者选择。程序枚举各边列表的笛卡尔积，按关联表逐对检查颜色，返回首个合法赋值。联合环境中的 `MathPapers.Integrations.FourColor.find_plane_edge_coloring` 用 7.5 证明，有给定球面嵌入、删点连通性和每表三种不同颜色时，返回值为 `some c`。四面体实例使用带重复项的非统一列表，并测试只有两种颜色时的失败结果。[搜索与正确性](../../MathPapers/Combinatorics/ListColorSearch.lean) · [可运行的四面体实例](../../MathPapers/Examples/PlaneEdgeSearch.lean) · [联合定理](FromUpstream.lean)

## Lean 4.19 接口复查

在项目根目录执行以下命令，可单独复查 `Translate.lean`。检查器核对五个上游文件的完整 SHA-256，取出下表列明的定义，然后编译同一份着色转换源码。此项检查的输入包括有限超地图的四色存在性。

```sh
python3 integrations/fourcolor/check_interface.py --source-dir .tools/4ct/FourColor
```

如果省略 `--source-dir`，检查器会从上述固定提交下载这五个文件，并缓存在系统临时目录。行号从 1 起算，两端均计入。

| 上游文件 | 定义所在行 | 完整文件的 SHA-256 |
|---|---|---|
| Color.lean | 39–41 | `7c693678b9c95facceb5d1c0295de54b5965991c62b1f9cbd1a42fdb4481ede0` |
| Perm.lean | 102 | `417a61b96d6ac743b653bb5c2e06e0b23a35ca19d966a08d2b47b6a97db57b95` |
| Hypermap.lean | 125–133、211、222、245–246、249、291、294–295、299、307 | `c69b8d55d06e78a2faa27ce8921d334910547c410817eb947652730c320d41de` |
| Geometry.lean | 204、1311–1315 | `a375bf0d5b3ac21298c4cc55224770007f0a5ee45219fb7e5844a0eff8868bab` |
| Coloring.lean | 72–76、79 | `e5f7cc6351fb6380fc15e51f84c4efe16af31e221ac84f453892bfa21b48512d` |
