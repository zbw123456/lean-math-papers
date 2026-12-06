# Alon 7.5 的有限超地图四色接口

在项目根目录运行以下命令。首次运行下载五个 Lean 源文件，核对各文件完整的 SHA-256，然后在项目固定的 Lean 4.19.0 中以 `-DwarningAsError=true` 检查组合定理并打印其公理依赖。

```sh
python3 integrations/fourcolor/check_interface.py
```

若已有源码，可离线执行。目录中应直接包含下表的五个文件。

```sh
python3 integrations/fourcolor/check_interface.py --source-dir /path/to/4ct/FourColor
```

固定上游提交为 `3db71e0a786a1f19be04c5266fe3d06fed216885`。缓存位于系统临时目录的 `alon-fourcolor-3db71e0a786a1f19be04c5266fe3d06fed216885` 子目录。行号均从 1 起算，两端均计入。[固定版本](https://github.com/corun1024/4ct/tree/3db71e0a786a1f19be04c5266fe3d06fed216885)

| 上游 FourColor 目录中的文件 | 抽取行 | 完整文件的 SHA-256 |
|---|---|---|
| Color.lean | 39–41 | `7c693678b9c95facceb5d1c0295de54b5965991c62b1f9cbd1a42fdb4481ede0` |
| Perm.lean | 102 | `417a61b96d6ac743b653bb5c2e06e0b23a35ca19d966a08d2b47b6a97db57b95` |
| Hypermap.lean | 125–133、211、222、245–246、249、291、294–295、299、307 | `c69b8d55d06e78a2faa27ce8921d334910547c410817eb947652730c320d41de` |
| Geometry.lean | 204、1311–1315 | `a375bf0d5b3ac21298c4cc55224770007f0a5ee45219fb7e5844a0eff8868bab` |
| Coloring.lean | 72–76、79 | `e5f7cc6351fb6380fc15e51f84c4efe16af31e221ac84f453892bfa21b48512d` |

检查器逐行抽取声明，恢复外层命名空间和变量绑定。Lean 核对半边的三个置换及其乘积关系、置换轨道、连通分量计数、Euler 亏格、无桥条件和面着色的两个约束。随后，检查器用实际适配器验证四色的编号、着色转换及最终的 Alon 7.5 组合。外部有限四色定理作为显式参数，断言每个有限的平面无桥超地图都有一个四色赋值。

`FromUpstream.lean` 给出了完整上游环境中的 `corollary_7_5` 入口。它从 633 个构型的可约性与七项放电结论合成有限四色定理，再将其传入本项目。实际证明项核对过以下源码。

| 上游 FourColor 目录中的文件 | 人工核对行 | 完整文件的 SHA-256 |
|---|---|---|
| Combinatorial.lean | 28、55–61 | `cdfd470937de1c735924b727cc5d54a28142191c244dadaaaa17d02250e51087` |
| Unavoidability.lean | 49–57 | `44d52f17d2200bfb2743ed8f5ad3c37c3dcd2e27a13b08f47a57dcee85530a93` |
| Main.lean | 18–29 | `8e68ebb86706c518c9cb5f1df141c7ade7fbbb8647ce0e34c97072c7a21be6ad` |
| Complete.lean | 34–45 | `449e6ac2b5a9d15a2ae64d0ffd732cf92377247164d23e12283f92caae16943a` |

本项目默认构建验证的是通用有限四色命题推出 Alon 7.5 的归约。原图由同一套三价旋转系统、球面树–余树证书、零亏格和逐顶点删除后的连通性给出。上游完整四色证明的固定工具链为 Lean 4.34.0-rc2，其计算证书与 `FromUpstream.lean` 的无条件入口尚未在同一内核环境联合构建。
