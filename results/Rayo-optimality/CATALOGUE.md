# 末尾公式清单

编号与 [分组证明](MANUAL.md) 对应。量词作用于其后的整个合取，直到本层括号结束。连续量词合写，同层合取省略二叉括号。例如 ∃ab 表示 ∃a∃b。这里的排印缩写只用于阅读，符号数按原始文法计算。

## 49 个符号，两个否定

| 编号 | 公式 |
| --- | --- |
| L0 | ∃a x∈a ∧ ¬(∃b b∈a ∧ ¬(∃cd b∈c ∧ c∈a ∧ d∈b)) |
| L1 | ∃a x∈a ∧ ¬(∃b b∈a ∧ ¬(∃cd b∈c ∧ c∈d ∧ d∈a)) |
| L2 | ∃a x∈a ∧ ¬(∃b b∈a ∧ ¬(∃cd b∈d ∧ c∈a ∧ d∈c)) |
| L3 | ∃a x∈a ∧ ¬(∃b b∈a ∧ ¬(∃cd c∈b ∧ d∈a ∧ d∈c)) |
| L4 | ∃ab x∈a ∧ ¬(∃c c∈a ∧ ¬(∃d b∈c ∧ c∈d ∧ d∈a)) |
| L5 | ∃ab x∈b ∧ ¬(∃c c∈b ∧ ¬(∃d x∈d ∧ a=c ∧ d∈b)) |
| L6 | ∃ab x∈b ∧ ¬(∃c c∈b ∧ ¬(∃d a∈c ∧ d∈a ∧ d∈b)) |
| L7 | ∃ab x∈b ∧ ¬(∃c c∈b ∧ ¬(∃d a=c ∧ a∈d ∧ d∈b)) |
| L8 | ∃ab x∈b ∧ ¬(∃c c∈b ∧ ¬(∃d a=c ∧ c∈d ∧ d∈b)) |
| L9 | ∃ab x∈b ∧ ¬(∃c c∈b ∧ ¬(∃d a∈d ∧ c∈a ∧ d∈b)) |
| L10 | ∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d x∈c ∧ b∈d ∧ d∈a)) |
| L11 | ∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d x∈c ∧ c∈d ∧ d∈a)) |
| L12 | ∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d x∈c ∧ d∈x ∧ d∈a)) |
| L13 | ∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d x∈c ∧ d∈a ∧ d∈b)) |
| L14 | ∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d x=c ∧ x∈d ∧ d∈a)) |
| L15 | ∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d x=c ∧ b∈d ∧ d∈a)) |
| L16 | ∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d x=c ∧ c∈d ∧ d∈a)) |
| L17 | ∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d x∈d ∧ c∈x ∧ d∈a)) |
| L18 | ∃abc b∈a ∧ ¬(∃d d∈a ∧ ¬(x∈d ∧ c∈a ∧ c∈b)) |
| L19 | ∃abc c∈b ∧ ¬(∃d d∈b ∧ ¬(x∈d ∧ a∈b ∧ c∈a)) |
| L20 | ∃abc a∈c ∧ b∈c ∧ ¬(∃d d∈c ∧ ¬(x∈d ∧ b∈a)) |
| L21 | ∃abc b∈c ∧ c∈a ∧ ¬(∃d d∈a ∧ ¬(x∈d ∧ b∈a)) |
| L22 | ∃abc c∈a ∧ c∈b ∧ ¬(∃d d∈a ∧ ¬(x∈d ∧ b∈a)) |
| L23 | ∃a a∈x ∧ ¬(∃bc b∈c ∧ c∈x ∧ ¬(∃d b∈d ∧ d∈a)) |

## 52 个符号，三个否定

| 编号 | 公式 |
| --- | --- |
| B0 | ¬(∃a x∈a ∧ ¬(∃b b∈a ∧ ¬(∃cd b∈c ∧ c∈a ∧ d∈b))) |
| B1 | ¬(∃a x∈a ∧ ¬(∃b b∈a ∧ ¬(∃cd b∈c ∧ c∈d ∧ d∈a))) |
| B2 | ¬(∃a x∈a ∧ ¬(∃b b∈a ∧ ¬(∃cd b∈d ∧ c∈a ∧ d∈c))) |
| B3 | ¬(∃ab x∈a ∧ ¬(∃c c∈a ∧ ¬(∃d b∈c ∧ c∈d ∧ d∈a))) |
| B4 | ¬(∃ab x∈b ∧ ¬(∃c c∈b ∧ ¬(∃d x∈a ∧ b∈a ∧ d∈c))) |
| B5 | ¬(∃ab x∈b ∧ ¬(∃c c∈b ∧ ¬(∃d x∈d ∧ a=c ∧ d∈b))) |
| B6 | ¬(∃ab x∈b ∧ ¬(∃c c∈b ∧ ¬(∃d a=c ∧ a∈d ∧ d∈b))) |
| B7 | ¬(∃ab x∈b ∧ ¬(∃c c∈b ∧ ¬(∃d a=c ∧ c∈d ∧ d∈b))) |
| B8 | ¬(∃ab x∈b ∧ ¬(∃c c∈b ∧ ¬(∃d a∈d ∧ c∈a ∧ d∈b))) |
| B9 | ¬(∃ab x∈b ∧ ¬(∃c c∈b ∧ ¬(∃d b∈a ∧ c∈a ∧ d∈c))) |
| B10 | ¬(∃ab x∈b ∧ ¬(∃c c∈b ∧ ¬(∃d b∈a ∧ d∈a ∧ d∈c))) |
| B11 | ¬(∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d x∈c ∧ c∈d ∧ d∈a))) |
| B12 | ¬(∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d x∈c ∧ d∈x ∧ d∈a))) |
| B13 | ¬(∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d x=c ∧ x∈d ∧ d∈a))) |
| B14 | ¬(∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d x=c ∧ b∈d ∧ d∈a))) |
| B15 | ¬(∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d x=c ∧ c∈d ∧ d∈a))) |
| B16 | ¬(∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d x∈d ∧ c∈x ∧ d∈a))) |
| B17 | ¬(∃abc x∈b ∧ ¬(∃d d∈b ∧ ¬(x∈a ∧ b∈a ∧ c∈d))) |
| B18 | ¬(∃abc x∈b ∧ ¬(∃d d∈b ∧ ¬(b∈a ∧ c∈d ∧ d∈a))) |
| B19 | ¬(∃abc x∈c ∧ ¬(∃d d∈c ∧ ¬(x∈b ∧ a=d ∧ c∈b))) |
| B20 | ¬(∃abc x∈c ∧ ¬(∃d d∈c ∧ ¬(a∈b ∧ a=d ∧ c∈b))) |
| B21 | ¬(∃abc x∈c ∧ ¬(∃d d∈c ∧ ¬(a=d ∧ c∈b ∧ d∈b))) |
| B22 | ¬(∃abc x∈c ∧ ¬(∃d d∈c ∧ ¬(b∈a ∧ b∈d ∧ c∈a))) |
| B23 | ¬(∃abc c∈b ∧ ¬(∃d d∈b ∧ ¬(x∈a ∧ x∈d ∧ b∈a))) |
| B24 | ¬(∃abc c∈b ∧ ¬(∃d d∈b ∧ ¬(x∈a ∧ x=d ∧ b∈a))) |
| B25 | ¬(∃abc c∈b ∧ ¬(∃d d∈b ∧ ¬(x∈d ∧ b∈a ∧ c∈a))) |
| B26 | ¬(∃abc c∈b ∧ ¬(∃d d∈b ∧ ¬(x∈d ∧ b∈a ∧ d∈a))) |
| B27 | ¬(∃abc c∈b ∧ ¬(∃d d∈b ∧ ¬(x=d ∧ b∈a ∧ c∈a))) |
| B28 | ¬(∃abc c∈b ∧ ¬(∃d d∈b ∧ ¬(x=d ∧ b∈a ∧ d∈a))) |
| B29 | ∃a ¬(∃b x∈b ∧ ¬(∃c c∈a ∧ c∈b ∧ ¬(∃d d∈b ∧ d∈c))) |
| B30 | ∃a ¬(∃b ¬(∃cd x∈a ∧ x∈d ∧ c∈a ∧ d∈c ∧ ¬b∈c)) |
| B31 | ∃a ¬(∃b ¬(∃cd x∈c ∧ c∈a ∧ c∈d ∧ d∈a ∧ ¬b=c)) |
| B32 | ∃a ¬(∃b ¬(∃cd x∈d ∧ c∈a ∧ d∈a ∧ d∈c ∧ ¬b∈c)) |
| B33 | ∃a ¬(∃b a∈b ∧ ¬(∃cd a∈c ∧ c∈x ∧ d∈a ∧ ¬b∈x)) |
| B34 | ∃a ¬(∃b a∈b ∧ ¬(∃cd a∈c ∧ c∈d ∧ d∈x ∧ ¬b∈x)) |
| B35 | ∃a ¬(∃b a∈b ∧ ¬(∃cd a∈d ∧ c∈x ∧ d∈c ∧ ¬b∈x)) |
| B36 | ∃a x∈a ∧ ¬(∃b ¬(∃cd x∈d ∧ c∈a ∧ d∈c ∧ ¬b∈c)) |
| B37 | ∃a ¬(∃bc x∈c ∧ ¬(∃d a∈d ∧ d∈c ∧ ¬(b∈c ∧ d∈b))) |
| B38 | ∃a ¬(∃bc a∈c ∧ ¬(∃d x∈d ∧ d∈c ∧ ¬(b∈c ∧ d∈b))) |
| B39 | ∃ab ¬(∃c ¬(∃d x∈d ∧ b∈a ∧ d∈a ∧ d∈b ∧ ¬c=d)) |
| B40 | ∃ab ¬(∃c a∈c ∧ ¬(∃d a∈d ∧ b∈a ∧ d∈x ∧ ¬c∈x)) |
| B41 | ∃ab b∈a ∧ ¬(∃c ¬(∃d x∈d ∧ d∈a ∧ d∈b ∧ ¬c=d)) |
| B42 | ∃ab b∈a ∧ ¬(∃c a∈c ∧ ¬(∃d a∈d ∧ d∈x ∧ ¬c∈x)) |
| B43 | ∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d c∈d ∧ d∈a ∧ ¬x∈a)) |
| B44 | ∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d c∈d ∧ d∈a ∧ ¬x∈c)) |
| B45 | ∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d c∈d ∧ d∈a ∧ ¬x=c)) |
| B46 | ∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d c∈d ∧ d∈a ∧ ¬x∈d)) |
| B47 | ∃abc ¬(∃d ¬(x∈b ∧ b∈c ∧ c∈a ∧ ¬(x∈d ∧ d∈a))) |
| B48 | ∃abc ¬(∃d ¬(x∈c ∧ b∈x ∧ c∈a ∧ ¬(b∈d ∧ d∈a))) |
| B49 | ∃abc ¬(∃d ¬(x∈c ∧ b∈a ∧ c∈b ∧ ¬(x∈d ∧ d∈a))) |
| B50 | ∃abc ¬(∃d x∈d ∧ ¬(x∈b ∧ b∈c ∧ c∈a ∧ ¬d∈a)) |
| B51 | ∃abc ¬(∃d x∈d ∧ ¬(x∈c ∧ b∈a ∧ c∈b ∧ ¬d∈a)) |
| B52 | ∃abc ¬(∃d b∈d ∧ ¬(x∈b ∧ b∈c ∧ c∈a ∧ ¬a=d)) |
| B53 | ∃abc ¬(∃d c∈d ∧ ¬(x∈b ∧ b∈a ∧ c∈x ∧ ¬d∈a)) |
| B54 | ∃abc ¬(∃d c∈d ∧ ¬(a∈x ∧ b∈a ∧ c∈b ∧ ¬d∈x)) |
| B55 | ∃abc ¬(∃d c∈d ∧ ¬(a∈b ∧ b∈x ∧ c∈a ∧ ¬d∈x)) |
| B56 | ∃abc b∈x ∧ ¬(∃d c∈d ∧ ¬(a∈b ∧ c∈a ∧ ¬d∈x)) |
| B57 | ∃ab ¬(∃c ¬(a∈b ∧ c∈x) ∧ ¬(∃d x∈a ∧ b∈a ∧ d∈c)) |
| B58 | ∃ab ¬(∃c ¬(a∈b ∧ c∈a) ∧ ¬(∃d x∈a ∧ b∈a ∧ d∈c)) |
| B59 | ∃ab ¬(∃c ¬(a∈b ∧ c∈b) ∧ ¬(∃d x∈a ∧ b∈a ∧ d∈c)) |
| B60 | ∃ab ¬(∃c ¬(b∈a ∧ c∈x) ∧ ¬(∃d x∈a ∧ a∈b ∧ d∈c)) |
| B61 | ∃ab ¬(∃c ¬(b∈a ∧ c∈a) ∧ ¬(∃d x∈a ∧ a∈b ∧ d∈c)) |
| B62 | ∃ab ¬(∃c ¬(b∈a ∧ c∈b) ∧ ¬(∃d x∈a ∧ a∈b ∧ d∈c)) |
| B63 | ∃ab ¬(∃c ¬(x∈a ∧ a∈b ∧ c∈x) ∧ ¬(∃d b∈a ∧ d∈c)) |
| B64 | ∃ab ¬(∃c ¬(x∈a ∧ a∈b ∧ c∈a) ∧ ¬(∃d b∈a ∧ d∈c)) |
| B65 | ∃ab ¬(∃c ¬(x∈a ∧ a∈b ∧ c∈b) ∧ ¬(∃d b∈a ∧ d∈c)) |
| B66 | ∃ab ¬(∃c ¬(x∈b ∧ a∈b ∧ c∈x) ∧ ¬(∃d b∈a ∧ d∈c)) |
| B67 | ∃ab ¬(∃c ¬(x∈b ∧ a∈b ∧ c∈a) ∧ ¬(∃d b∈a ∧ d∈c)) |
| B68 | ∃ab ¬(∃c ¬(x∈b ∧ a∈b ∧ c∈b) ∧ ¬(∃d b∈a ∧ d∈c)) |
| B69 | ∃ab ¬(∃c ¬(∃d a∈b ∧ d∈c) ∧ ¬(x∈a ∧ b∈a ∧ c∈x)) |
| B70 | ∃ab ¬(∃c ¬(∃d a∈b ∧ d∈c) ∧ ¬(x∈a ∧ b∈a ∧ c∈a)) |
| B71 | ∃ab ¬(∃c ¬(∃d a∈b ∧ d∈c) ∧ ¬(x∈a ∧ b∈a ∧ c∈b)) |
| B72 | ∃ab ¬(∃c ¬(∃d a∈b ∧ d∈c) ∧ ¬(x∈b ∧ b∈a ∧ c∈a)) |
| B73 | ∃ab ¬(∃c ¬(∃d b∈a ∧ d∈c) ∧ ¬(x∈a ∧ a∈b ∧ c∈x)) |
| B74 | ∃ab ¬(∃c ¬(∃d b∈a ∧ d∈c) ∧ ¬(x∈a ∧ a∈b ∧ c∈a)) |
| B75 | ∃ab ¬(∃c ¬(∃d x∈a ∧ a∈b ∧ d∈c) ∧ ¬(b∈a ∧ c∈x)) |
| B76 | ∃ab ¬(∃c ¬(∃d x∈a ∧ a∈b ∧ d∈c) ∧ ¬(b∈a ∧ c∈a)) |
| B77 | ∃ab ¬(∃c ¬(∃d x∈a ∧ b∈a ∧ d∈c) ∧ ¬(a∈b ∧ c∈a)) |
| B78 | ∃ab ¬(∃c ¬(∃d x∈b ∧ a∈b ∧ d∈c) ∧ ¬(b∈a ∧ c∈x)) |
| B79 | ∃ab ¬(∃c ¬(∃d x∈b ∧ a∈b ∧ d∈c) ∧ ¬(b∈a ∧ c∈a)) |
| B80 | ∃ab ¬(∃c ¬(∃d x∈b ∧ b∈a ∧ d∈c) ∧ ¬(a∈b ∧ c∈a)) |
| B81 | ∃ab b∈a ∧ ¬(∃c c∈a ∧ ¬(∃d c∈d ∧ d∈a)) ∧ ¬x∈a |
| B82 | ∃ab b∈a ∧ ¬x∈a ∧ ¬(∃c c∈a ∧ ¬(∃d c∈d ∧ d∈a)) |
