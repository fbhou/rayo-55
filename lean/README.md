# 用 Lean 核验 Rayo 的最短性

[总定理](Rayo.lean) 给出四个结论。符号上限是非严格的。这里 $x$ 和每个绑定变量的名字都计一个符号。

| Lean 名称 | 结论 |
| --- | --- |
| [Rayo.global_tokens](Proofs/Result.lean) | 存在一个长度至多 $n$ 的原始符号串，解析后恰以 $x$ 为唯一自由变量，且唯一命名某个 $m\ge2$，当且仅当 $55\le n$。 |
| [Rayo.global_threshold](Proofs/Result.lean) | $3\le\mathrm{Rayo}(n)\iff55\le n$。 |
| [Rayo.global_plateau](Proofs/Result.lean) | $30\le n\le54$ 时，$\mathrm{Rayo}(n)=2$。 |
| [Rayo.global_value](EdgeProofs/Finish.lean) | $\mathrm{Rayo}(55)=3$。 |

具名语法树版本是 [Rayo.global_single_free](Proofs/Result.lean)。前面三项的证明与第四项的计算分开。只想核验最短性时可以省去边界计算。

## 复核

在本目录运行 [verify.py](verify.py)。依赖 Python 3.9 以上和 [lean-toolchain](lean-toolchain) 指定的 Lean 4.36.0 完整工具链。验证只用 Lean 标准库、工具链自带的 `leanc` 和 Python 标准库。这里直接调用工具链，无需 Lake、Mathlib、联网、独立的 C++ 搜索器或原始搜索缓存。

~~~powershell
python -B verify.py --jobs 4 --kernel
~~~

若 PATH 上有其他同名程序，可指定实际工具链中的编译器。脚本也识别环境变量 `LEAN4`，例如：

~~~sh
python -B verify.py --lean /path/to/leanprover--lean4---v4.36.0/bin/lean --jobs 4 --kernel
~~~

- 默认输出和编译临时文件都放在工程内的 `.build/`。用 `--out .rebuild` 可以更换输出目录。默认重新编译并重新做全部闭合判定。
- `--main-only` 只跑阈值证明。省略 `--kernel` 会跳过最后一次 `leanchecker --fresh` 重放，Lean 编译本身仍会检查证明。
- `--reuse` 允许复用时间戳较新的中间模块和分段证明，适合中断后继续。正式独立复核请使用空输出目录并省略此选项。
- `--inspect` 仅读取已有编译产物、运行两个上界对照并打印公理依赖。选用非默认输出目录时，检查也要带上相同的 `--out`。
- `--jobs` 调节同时运行的分段任务数。本机用 5 个并行任务从空目录重建约需 59 分钟，额外的内核重放另计。运行结束时会显示每段耗时、审计结果和总用时。

[本次构建记录](verification/build.txt)、[公理报告](verification/axioms.txt)、[索引统计](verification/records.txt)和[分组计数](verification/budgets.tsv)可以直接查看。[核验细节](PROOF.md)列出每一层的语义和证明入口。

## 结果的含义

`Rayo55.Frame` 参数给出良基隶属、外延性、空集、单元素插入和自然数索引值域。[Images](Rayo/Sets.lean) 与 [Unions](Rayo/Checker/Universe.lean) 增加取像和并集。边界证明还使用 [Extra](../results/Rayo-optimality/boundary/Boundary.lean) 中的集合运算。所有这些操作都只用于证明，原始命名文法没有这些符号。

[Universe.lean](Rayo/Universe.lean) 从允许任意小类型作子节点指标的良基树出发，对外延等价取商，给出具体的迭代集合宇宙 `Rayo.Iterative.V.{u}`。[边界入口](EdgeProofs/Finish.lean) 为该模型构造了 `Extra`。总定理对宇宙层级 $u$ 多态。对象语言的量词遍历该宇宙的所有集合，只在构造个别见证时使用有限集。对其他满足上述接口的模型，可直接用 [Proofs.threshold](Proofs/Finish.lean) 和 [BoundaryProofs.exact_value](EdgeProofs/Finish.lean)。

## 可信范围

1. 原始公式的符号数、具名变量的遮蔽和改名、枚举覆盖、删减规则、证明指令语义、比较矩阵的可靠性、所有手写证明和集合模型都由 Lean 核验。这些结构定理的公理报告至多包含 `propext`、`Classical.choice` 和 `Quot.sound`。
2. 具体的海量计算使用 Lean 的 `native_decide`。主阈值定理依赖 54 个原生判定，边界部分新增 41 个，合并定理共 95 个。它们对应 91 个分段、两个批次数覆盖检查和两张例外表检查。每项都对确定的 Lean 表达式求值。此处还要信任 Lean 原生编译器及运行时。
3. `leanchecker --fresh Rayo` 从空环境重放声明。本机还用工具链的 `leanchecker-paranoid --fresh Rayo` 作了额外重放。两者检查证明项，同时保留原生判定的可信假设。若要求连大规模布尔计算也只用内核归约，目前这份工程未做这种复核。
4. Python、C++ 搜索、证书转码和压缩均不作为数学前提。Lean 在重建时从文法重新枚举，对每一条记录自行判断是否接受。脚本里的统计数只用于运行报告。源码中没有以 `sorry` 或自设公理代替待证结论。

## 文件入口

- [Rayo/](Rayo/) 是核心定义与证明。[Checker/](Rayo/Checker/) 是主证书检查器，[Edge/](Rayo/Edge/) 是补充边界规则。
- [Proofs/](Proofs/) 和 [EdgeProofs/](EdgeProofs/) 保存分段定理、例外证明与合并步骤。
- [evidence/](evidence/) 与 [evidence55/](evidence55/) 保存需由 Lean 重放的数据，共约 79 MB。两张区域清单分别是 [主清单](evidence/regions.tsv)和[边界清单](evidence55/regions.tsv)。
- [tools/](tools/README.md) 中的编译、审计和可选搜索工具分开列出。已有的 [Manual.lean](../results/Rayo-optimality/Manual.lean)、[Boundary.lean](../results/Rayo-optimality/boundary/Boundary.lean) 和两个原始公式从仓库相对路径读取。复制工程时请保留整个仓库根目录（包含 `lean/`、`results/` 与 `formula.txt`）。