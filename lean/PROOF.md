# 证明路线与复核位置

## 命题

考虑一阶纯集合论的原始文法

$$
u\in v,\quad u=v,\quad (\neg\varphi),\quad
(\varphi\land\psi),\quad \exists u(\varphi).
$$

每个变量名是一个符号，关系符、逻辑符和每个括号也各算一个符号。有限序数取 $0=\varnothing$，$m+1=m\cup\{m\}$。命名要求在整个集合宇宙中恰好只有一个解。长度至多 $n$ 的公式可命名的有限序数构成有限集，$\mathrm{Rayo}(n)$ 是严格大于其中每一个数的最小自然数。

[Parsing.lean](Rayo/Parsing.lean) 给出从原始符号列表到公式的确定性解析器。定理 `Expr.read_iff` 证明，解析为指定公式当且仅当输入与该公式的全部符号逐一相同，尾部不能多出符号。它还推出序列化的单射性。`tokens_iff` 把长度预算和唯一自由变量条件一路传递到内部文法。

[Named.lean](Rayo/Named.lean) 的 `Expr` 允许任意自然数作变量名，允许遮蔽。\(\mathrm{OnlyX}\) 要求唯一的自由变量恰为编号 0 的 $x$。编译时查找名字在绑定栈中的第一次出现。反方向按深度取名。两个方向都证明了符号数和语义保持。内部的 [Form](Rayo/Syntax.lean) 使用 de Bruijn 索引。这样，同一个公式的不同绑定变量命名不会造成无穷枚举。

[Enumerate.lean](Rayo/Enumerate.lean) 中的 `Form.mem_enumerate` 是参考枚举的精确规格。给定作用域和预算，列表中的公式恰好是合法且不超预算的公式，列表允许重复。配合 `unique_index`、`exists_bound` 和 `least`，可得到 `rayo` 的定义和 `rayo_le_iff`。参考枚举用于证明有限性。真正的大规模排除采用后文的等价变换和最短反例论证。

## 上界

[Form.two](Rayo/Syntax.lean) 的具名输出为

~~~text
(¬∃a((¬(∃b((b∈x∧(¬a=b)))∧(¬(∃b(b∈a)∧∃b((b∈x∧a∈b))))))))
~~~

它要求 $x$ 至少有两个成员，同时禁止 $c\in a\in d\in x$。任何 $d\in x$ 的成员都只能是空集，所以 $d$ 是 0 或 1。两项条件迫使 $x=2$。原始串与文件的对应、长度 55、唯一性分别由 `literal_equal`、`literal_length`、`Form.two_unique` 检查。30 个符号的 `Form.one` 同理唯一命名 1。

[Controls.lean](tools/Controls.lean) 另行检查原仓库的构造。它还证明，不论给 [Tape.check](Rayo/Checker/Check.lean) 提供什么字节串和开始位置，这两个命名 2 的公式都无法获得一条排除证书。

## 下界的归约

若公式有 $k$ 个原子、$q$ 个量词和 $r$ 个否定，那么合取有 $k-1$ 个，长度满足

$$
L+3=6k+4q+3r.
$$

[Block.lean](Rayo/Block.lean) 和 [Normalize.lean](Rayo/Normalize.lean) 将无否定隔开的存在量词与合取放到同一块中。一个块有若干局部绑定、正原子和被否定的孩子。局部取值在所有原子和孩子中共享。块的权重为 $L+3$，合并合取块时权重相加。

[Minimal.lean](Rayo/Minimal.lean) 假设存在反例，先取最小权重，再在等长的结构编码中取字典序最小者。每个必要子式在其上下文中仍具有最小性。只在祖先条件和其他合取支成立时替换该子式，就足以在原公式中保持等价。

| 归约 | 核验入口 |
| --- | --- |
| 正确前束化、量词博弈、量词不足三次的全部情况 | [Prefix](Rayo/Prefix.lean)、[Prenex](Rayo/Prenex.lean)、[two_bound](Rayo/Two.lean) |
| 纯同向量词、自由变量只在集合位置单调出现 | [Sets](Rayo/Sets.lean)、[Root](Rayo/Root.lean) |
| 自环、局部等式、重复原子、相邻孩子和绑定顺序、双重否定 | [Local](Rayo/Local.lean)、[Structural](Rayo/Structural.lean) |
| 局部变量能否删除以及删除后正负文字如何变化 | [Edit](Rayo/Edit.lean)、[Drop](Rayo/Drop.lean)、[Saturate](Rayo/Saturate.lean)、[Pin](Rayo/Pin.lean) |
| 由祖先正原子推出的等式、冗余边和隶属环 | [Ancestor](Rayo/Ancestor.lean) |
| 分层置换、量词与原子计数 | [Levels](Rayo/Levels.lean)、[Counts](Rayo/Counts.lean) |

例如，两轮异向量词需要从新输入把第二轮选择送回旧输入。取第一轮响应时，只需保证新位置可能出现的原子关系图都能在旧位置实现。对序数外部的第一轮取值，一个额外标记足够。量词方向一致时则用按良基递归定义的嵌入 $f(t)=\{f(u):u\in t\}\cup\{0\}$。它把 $m$ 送到 $m+1$，并保持和反映实际隶属及相等关系。

## 覆盖全部最短反例

对 $L\le54$，必要条件是 $3\le q\le7$、$2\le k\le7$、$1\le r\le11$、$q+1\le2k$ 及 $6k+4q+3r\le57$。即使图不连通也保留这些组合。这样三量词与更多量词可以统一处理。

1. [Shapes](Rayo/Shapes.lean) 枚举有序作用域树、绑定数和原子数分配。`Shape.schedule_complete` 证明每个最短反例的树形都被覆盖。
2. [Pool](Rayo/Pool.lean) 证明候选块的原子构成有序池的子序列。[Visit](Rayo/Visit.lean) 的 `choose_covers` 保证固定长度的选择不会漏掉它。
3. [Generate](Rayo/Generate.lean) 的 `Rules.covers` 把局部覆盖提升为整棵树的覆盖。[Filters](Rayo/Filters.lean) 的 `Rayo.sound` 逐一证明实际筛选条件保留每个最短反例。
4. [Batch](Rayo/Batch.lean) 的分段函数满足 `split_flat`。工作量估计只影响分段位置。每个分段的检查执行整个枚举器，消费者必须成功接受遇到的每个块。`Done.join` 将相邻分段联结。`Done.all` 要求末端覆盖全部批次。

主证明遍历了 89,764 种树形与计数分配。各个 $(q,k,r)$ 组合见[分组计数](verification/budgets.tsv)。以下数量表示经过删减后交给证书检查的记录数。可信结论来自覆盖定理和逐式检查，数量不参与推理。

| 量词数 | 候选记录 | 第一轮留下 |
| --- | ---: | ---: |
| 3 | 16,757,107 | 11,923 |
| 4 | 2,761,142 | 160 |
| 5 | 39,738 | 0 |
| 6 或 7 | 0 | 0 |
| 合计 | 19,557,987 | 12,083 |

与早期 [三量词计算](../results/Rayo-optimality/THREE.md) 的关系值得区分。新证明直接从三量词的最短反例块出发。无需假设原有的矩阵搜索器遍历了所有真值表，也无需把无限集合的取值域截断在某个有限层。

## 证书的语义

令一个状态表示若干已命名的集合、已知事实以及被假定不成立的子式。状态可实现，表示存在一组实际集合使所有条件成立。未命名位置将来取何值都不能影响已经使用的事实。

- [Table](Rayo/Checker/Table.lean)、[World](Rayo/Checker/World.lean)、[Closure](Rayo/Checker/Closure.lean) 证明事实传播保持可实现性。隶属路径单独存储。只有在相应的传递性条件下，路径才可当作直接隶属。
- [Witness](Rayo/Checker/Witness.lean) 证明新增对象确实存在。有限表、并入指定集合的成员、极小成员、传递闭包和新标记各有相应规则。新证明给每个标记显式编号，按依赖顺序构造。
- [Goal](Rayo/Checker/Goal.lean)、[Fire](Rayo/Checker/Fire.lean)、[Action](Rayo/Checker/Action.lean) 的核心不变量是，若当前状态可实现，则一次成功执行的指令至少有一个可实现的后继。例如否定一个存在块之后，给它一组已知满足全部正原子的取值，至少有一个被否定的孩子必须为真。各后继必须全部检查。
- [Replay](Rayo/Checker/Replay.lean) 的 `runWith_closed` 证明，若以空待办列表结束，则原列表的每个状态都不可实现。遍历深度不足和指令失败不产生排除证明。
- [Basis](Rayo/Checker/Basis.lean)、[Hereditary](Rayo/Checker/Hereditary.lean) 和 [Check](Rayo/Checker/Check.lean) 将闭合状态解释为实际的数学结论。支持统一为真、统一为假、逐个小序数加任意长尾，以及两个相异的具体解。

`Tape.sound` 对任意字节串成立。分段重放使用[词典编码](Rayo/Checker/Packed.lean)，压缩算法无需可信。例外记录必须通过 [sameTree_ok](Rayo/Checker/Lookup.lean) 与当前块逐节点相等。例外表自身又要逐项证明。主证明例外表的分工为

| 处理办法 | 记录数 |
| --- | ---: |
| 补充证明指令，允许一个明确的非目标解 | 11,172 |
| 和另一条已带证书的公式作矩阵比较 | 134 |
| 与 131 条手证代表式比较 | 617 |
| 四量词逐式证明，包括与原有手证的等价性 | 160 |

[Diagrams](Rayo/Diagrams.lean) 和 [Matrix](Rayo/Matrix.lean) 证明四点关系图对实际赋值的覆盖以及无量词真值计算。只要每张允许的图上蕴含成立，按同一量词前缀提升就得到公式蕴含。[References](Rayo/Checker/References.lean) 根据结论选择蕴含方向，不能从单向蕴含直接推断两个公式都不唯一。

## 补充边界

[Edge/Schedule](Rayo/Edge/Schedule.lean) 先调用主证明覆盖 $L\le54$。对 $L=55$，目标换成任意 $m\ge3$，权重恰好为 58。分层置换可以再多提升一层。五组预算总计 30,104 种树形与计数分配。

| $(q,k,r)$ | 候选记录 | 第一轮留下 |
| --- | ---: | ---: |
| $(4,3,8)$ | 0 | 0 |
| $(4,4,6)$ | 143,437 | 21 |
| $(4,5,4)$ | 20,112,111 | 9,974 |
| $(4,6,2)$ | 1,037,203 | 230 |
| $(7,4,2)$ | 0 | 0 |
| 合计 | 21,292,751 | 10,225 |

[Support](Rayo/Edge/Support.lean) 将与自由变量相连的至多两轮选择投影出来，其他变量在两边取相同值。[Duplicate](Rayo/Edge/Duplicate.lean) 和 [Marked](Rayo/Edge/Marked.lean) 处理三个存在量词后接一个全称量词的情况。目标序数有未被见证占用的成员时，复制这个成员得到另一解。全部占用时只剩下 3 和对三个成员的六种排列。

[Five](Rayo/Edge/Five.lean)、[Vectors](Rayo/Edge/Vectors.lean) 将比较推广到五点关系图，证明了向量的每一位与相应赋值的一致性。[Order](Rayo/Edge/Order.lean) 证明相邻同类量词的交换，以及在指定位置插入冗余量词的语义，从而可以引用三量词证明。实际的 10,225 条例外分为

| 处理办法 | 记录数 |
| --- | ---: |
| 分量投影 266 条，复制引理 3,697 条 | 3,963 |
| 扩充的直接证书 | 3,934 |
| 用已检查的比较公式传递结论 | 1,465 |
| 旧边界标准式及完整矩阵等价 | 253 |
| 新的四量词手证和三量词代表式 | 610 |

[Edge/Claims](Rayo/Edge/Claims.lean) 要求所有例外都有证明。[EdgeProofs/Finish](EdgeProofs/Finish.lean) 将两次覆盖合并，得到上界 $\mathrm{Rayo}(55)\le3$。用第一部分已核验的 55 符号公式得到反向不等式。

## 依赖边界

原生判定只用于对闭合的具体输入执行已形式化的有限计算。证明入口会显式导入每个分段定理。没有读取外部进程的退出码来构造 Lean 证明。两套 C++ 候选生成或搜索程序即使遗漏一项，Lean 中的枚举仍必须为该项找到可接受的证据。外部程序可以造成重建失败，无法自行把失败转成定理。