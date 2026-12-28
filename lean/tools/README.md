# 复核与查阅

以下命令从 `lean/` 运行。完整证明入口为 [verify.py](../verify.py)。

## 正式复核所需工具

| 文件 | 作用 |
| --- | --- |
| [check.py](../check.py) | 从本地源码按导入顺序编译 Lean 定义、引理和检查器。 |
| [native.py](native.py) | 用同一套 Lean 工具链的 `lean -c` 和 `leanc` 编译 Lean 源码，供大规模判定调用。 |
| [certify.py](certify.py) | 并行编译各分段定理，最后编译覆盖定理。 |
| [Controls.lean](Controls.lean) | 检查两个 55 符号原始串。证明任何字节串都不能让阈值检查器错误排除这两个正例。 |
| [Audit.lean](Audit.lean)、[Inspect.lean](Inspect.lean) | 分别打印总证明和主阈值部分的定理、公理依赖。 |

`verify.py` 会把 Lean 搜索路径限制在选定的构建目录和工具链标准库中。原有两个外部 Lean 源文件通过相对路径直接编译。代码、证书和重建结果的说明在[主文档](../README.md)。

## 查阅具体例外

[read_case.py](read_case.py) 是单独的只读工具，使用 Python 标准库。从 0 开始编号。

~~~powershell
python -B tools/read_case.py
python -B tools/read_case.py 54 0 --limit 8
python -B tools/read_case.py 54 12082
python -B tools/read_case.py 55 5150
~~~

不带参数时，它逐个检查区域的索引边界与记录数，并检查每条例外是否按顺序被引用一次。带预算及例外索引时，它显示解码后的公式、证明类别和具体指令或手证名称。显示时用合并的量词和简写括号表示作用域。原始符号数以 Lean 中的 `Expr.tokens` 为准。这个查看工具的输出不参与任何 Lean 定理。

## 证书格式

每一行区域清单的五列分别是模块名、起始批次、结束批次、候选记录数、不同指令串数。批次区间左闭右开。字典与索引的解释见 [Packed.lean](../Rayo/Checker/Packed.lean)。

- `RunNNN.dict` 每行存一种指令串，`RunNNN.idx` 按遍历顺序指定字典条目。字节偏移按 ASCII 33 编码。字典序号小于 93 时占一个字节，其余使用转义符和三位 94 进制数。
- 常规指令串的首字为 1 至 4。0 表示要求另查例外表，其后给出例外编号。各条指令及整数字段的语义见 [Replay.lean](../Rayo/Checker/Replay.lean) 与 [Action.lean](../Rayo/Checker/Action.lean)。
- `exceptions.dat` 逐行存放块的语法树，第一层记录局部变量数、原子数和孩子数，随后为每个原子的两个 de Bruijn 索引及关系种类，最后递归记录孩子。Lean 会与实际生成的语法树比较。
- `solutions.dat` 与例外表逐行对应。两种预算的首字分派规则分别见 [References.lean](../Rayo/Checker/References.lean) 和 [Claims.lean](../Rayo/Edge/Claims.lean)。

这些数据需要逐字节保留。仓库属性文件禁用了对证书载荷的自动换行转换。

## 可选搜索工具

以下是生成或诊断证书时用过的工具。它们不在正式重建路径中，运行搜索还需要支持 C++17 的 g++。部分工具以搜索过程中的中间文件为输入。重新生成的区域或清单可能改变次序，研究新搜索规则时请使用工作副本。

- `Dump.lean`、`DumpEdge.lean`、`dump.py` 从 Lean 枚举器导出精确的候选顺序。
- `produce.py` 复用旧搜索器，扩大句法数组容量。`recode.cpp` 与 `pack.py` 输出有显式标记和独立名字的证明指令。`archive.py` 写出压缩证书和各分段 Lean 模块。
- `chase.cpp`、`focus.cpp`、`terms.cpp`、`finite.cpp`、`chase55.cpp`、`further.cpp` 搜索额外的分支、集合见证和序数尾部证明。
- `domains.py`、`domains5.py`、`imply.cpp`、`imply55.cpp`、`minima.cpp`、`project55.cpp`、`group5.py`、`bridge.py` 与 `bridge55.py` 找到蕴含和量词变换的候选。最终比较由 Lean 从语法重新计算。
- `manual.py` 和 `standard.py` 生成对原有手证的 Lean 连接证明。相应源码已经保存在 [Hand.lean](../Proofs/Hand.lean) 和 [Standards.lean](../EdgeProofs/Standards.lean) 中。
- `Dry.lean`、`dry.py`、`Trial.lean`、`AuditExtra.lean`、`EdgeTrial.lean` 和 `CheckExceptions.lean` 方便调查失败记录。诊断程序可能跳过某些记录以报告更多问题，正式的 `packed_ok` 和 `finish_ok` 要求所有相关检查成功。