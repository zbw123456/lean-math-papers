# 首批论文目录

核对日期：2026-11-20。初始候选 11 篇，实际覆盖 1999—2024 年；优先级为项目判断，不是论文质量排名。

| 年份 | 论文 | 方向 | 优先级 | 下一步 |
| --- | --- | --- | --- | --- |
| 1999 | [Combinatorial Nullstellensatz](https://doi.org/10.1017/S0963548398003411) | 组合代数 | P1 | 全篇 31 个编号已登记。28 个结果通过，7.5 保留通用四色定理前提，2 项为原文猜想。[编号、来源与代码](alon-1999-final-sections.md) |
| 2000 | [A Better Bound on the Variance](https://doi.org/10.1080/00029890.2000.12005203) | 概率不等式 | P0 | 有限标量试点已验证；下一步对接概率 API |
| 2003 | [An Elementary Proof of the Inequality: variance ≤ (M − x̄)(x̄ − m)](https://cms.math.ca/wp-content/uploads/crux-pdfs/CRUXv29n5.pdf) | 不等式初等证明 | P0 | 加权、等权与等号条件已验证 |
| 2009预印本 / 2010发表 | [A short proof of Combinatorial Nullstellensatz](https://arxiv.org/abs/0904.4573) | 组合代数 | P1 | 阅读全文、拆分归纳步骤 |
| 2013预印本 / 2010发表 | [A generalization of Combinatorial Nullstellensatz](https://arxiv.org/abs/1302.4647) | 组合代数 | P1 | 核对定理2、3的准确假设，再检查库接口 |
| 2016预印本 / 2017发表 | [Progression-free sets in Z_4^n are exponentially small](https://arxiv.org/abs/1605.01506) | 组合数论 | P2 | 全文依赖图与现有代码检索 |
| 2016预印本 / 2017发表 | [On large subsets of F_q^n with no three-term arithmetic progression](https://arxiv.org/abs/1605.09223) | 组合数论 | P2 | 审计已有形式化后选择复用或补全任务 |
| 2019 | [Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture](https://arxiv.org/abs/1907.00847) | 组合与谱理论 | P2 | 读取完整证明、核对整数维数边界与谱引理 |
| 2020 | [Geometrical bounds for the variance and recentered moments](https://arxiv.org/abs/2001.11851) | 概率与凸几何 | P2 | 先形式化一个明确的有限维、有限支持特例 |
| 2023 | [Strong Bounds for 3-Progressions](https://arxiv.org/abs/2302.05537) | 加性组合 | P3 | 依赖与工作量评估，选独立可核对的引理 |
| 2024 | [Combinatorial Nullstellensatz and Turán numbers of complete r-partite r-uniform hypergraphs](https://doi.org/10.1016/j.disc.2024.114037) | 极值组合 | P3 | 取得公开全文后决定是否进入证明阶段 |

机器可读条目见 [catalog.json](catalog.json)，其中分别记录来源阅读程度、已有 Lean 证据和未完成工作。

Bhatia–Davis / Murty 共用的有限标量方差试点已验证。Alon 一篇的范围按编号登记，含已核对的取等构造、猜想和以四色定理为前提的 7.5。其余论文仍列为候选。[Alon 的范围及证据](alon-1999-final-sections.md)
