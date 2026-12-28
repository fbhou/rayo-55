"""Display the compact tree codes used by the sparse-graph calculation."""
import sys


def decode(code):
    vs = 'xabcde'
    parts = ('0'+code.strip()).split('/')
    children = [[] for _ in parts]
    terms = []
    count = 1
    for i,p in enumerate(parts):
        if i:
            children[int(p[0])].append(i)
        bound = vs[count:count+int(p[1])]
        count += len(bound)
        atoms = [(int(p[j]),p[j+1],int(p[j+2])) for j in range(3,len(p),3)]
        terms.append((bound,atoms))
    return terms,children


def display(code):
    terms,child=decode(code)
    def pretty(i):
        b,atoms=terms[i]
        vs='xabcde'
        body = [vs[u]+('∈' if r=='@' else '=')+vs[v] for u,r,v in atoms]
        body.extend('¬'+pretty(j) for j in child[i])
        result = ' ∧ '.join(body)
        if b:
            result='∃'+b+' '+result
        if i and (b or len(body)>1):
            return '('+result+')'
        return result
    return pretty(0)


def render_catalogue(rows):
    out=['# 末尾公式清单','',
         '编号与 [分组证明](MANUAL.md) 对应。量词作用于其后的整个合取，直到本层括号结束。'
         '连续量词合写，同层合取省略二叉括号。例如 ∃ab 表示 ∃a∃b。'
         '这里的排印缩写只用于阅读，符号数按原始文法计算。','']
    for label,code in rows:
        if label in ('L0','B0'):
            heading='49 个符号，两个否定' if label=='L0' else '52 个符号，三个否定'
            out.extend(['## '+heading,'','| 编号 | 公式 |','| --- | --- |'])
        out.append(f'| {label} | {display(code)} |')
        if label=='L23':
            out.append('')
    return '\n'.join(out)+'\n'


if __name__=='__main__':
    lines=open(sys.argv[1]).read().splitlines()
    for line in lines:
        print(line,display(line))
