# 核验记录

运行平台为 Windows x64，使用 Lean 4.36.0。以 5 个任务并行时，本次空目录重建用时 3,532.9 秒，约 58 分 53 秒。该时间不含单独进行的内核重放。全部编译和搜索临时目录位于 E 盘。复核方法见[主文档](../README.md)。

| 记录 | 阅读方式 |
| --- | --- |
| [build.txt](build.txt) | 从空目录重建的输出。主阈值和边界各自从 Run000 开始。标在每段后面的数值是该段的用时，单位为秒。 |
| [axioms.txt](axioms.txt) | 总定理、关键引理和 `#print axioms` 的实际输出。 |
| [replay.txt](replay.txt) | 对照公式及从空环境重放的结果。 |
| [legacy-main.txt](legacy-main.txt) | 迁移后旧版主程序的完整复跑输出，省去了临时目录前缀。 |
| [records.txt](records.txt) | 独立读取所有区域索引后的计数。可用 `python -B tools/read_case.py` 重做。 |
| [budgets.tsv](budgets.tsv) | 按预算、量词数、原子数、否定数汇总的形状数、批次数、候选记录数和例外数。 |

[旧边界程序更正后的完整运行](../../results/Rayo-optimality/boundary/corrected.log)独立记录。两条路线采用不同的规范化和删减方法，记录数不应直接比较。

分段计算采用 Lean 自带的 `native_decide`。核验入口会报告各项原生判定依赖。数据文件的计数和搜索器输出不作为证明前提。