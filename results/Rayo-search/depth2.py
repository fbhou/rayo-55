"""Exact two-round semantics in V on the 16 inputs x in V_4."""
from itertools import combinations


def subsets(items):
    items = tuple(items)
    for k in range(len(items)+1):
        for choice in combinations(items, k):
            yield frozenset(choice)


def ordinal(n):
    s = frozenset()
    for _ in range(n):
        s = s.union([s])
    return s


def diagram(values):
    return tuple(2*(a in b)+(a == b) for a in values for b in values)


def profile(x):
    # S is a finite transitive set containing x.
    S = {x}
    while True:
        bigger = S.union(*S)
        if bigger == S:
            break
        S = bigger
    # For a outside S only a's intersection with S and the existence
    # of each of two kinds of extra members can affect the diagram.
    marker = ordinal(6)
    fresh = (frozenset([marker]), frozenset([marker,x]))
    examples = set(S)
    for t in subsets(S):
        for extra in subsets(fresh):
            examples.add(t | extra)
    records = set()
    tag = ordinal(9)
    for a in examples:
        choices = {x,a}.union(x,a)
        # If b is neither a parameter nor a member of one, its only
        # remaining choices are which parameters it contains.
        choices.update(t.union([tag]) for t in subsets({x,a}))
        records.add((diagram((x,a)),frozenset(diagram((x,a,b)) for b in choices)))
    return frozenset(records)


def generate(p, rows, seeds, limit):
    """Independent syntax recursion. Rows are exact atomic diagrams."""
    cap = limit - 4*(p-1)
    full = (1 << len(rows))-1
    layers = [[] for _ in range(cap+1)]
    names = 'xab'
    known = {0: None, full: None}
    for i in range(p):
        for j in range(p):
            if i == j:
                continue
            for rel, code in [('∈',2),('=',1)]:
                bits = sum(1 << k for k, row in enumerate(rows) if row[i*p+j] == code)
                seeds.append((bits,names[i]+rel+names[j]))
    for bits, expr in seeds:
        layers[len(expr)].append((bits,expr))
    for cost in range(3,cap+1):
        for bits, expr in layers[cost-3]:
            layers[cost].append((bits ^ full, f'(¬{expr})'))
        for left in range(3,(cost-3)//2+1):
            for a,f in layers[left]:
                for b,g in layers[cost-3-left]:
                    if a & b not in known:
                        layers[cost].append((a & b,f'({f}∧{g})'))
        minimal = []
        for bits, expr in layers[cost]:
            if bits not in known:
                assert cost == len(expr)
                known[bits] = expr
                minimal.append((bits,expr))
        layers[cost] = minimal
    del known[0], known[full]
    return known


def eliminate(name, children, parents, formulas):
    index = {child:i for i,child in enumerate(children)}
    masks = [sum(1 << index[child] for child in parent) for parent in parents]
    best = {}
    for bits, expr in formulas.items():
        out = sum(1 << i for i,mask in enumerate(masks) if mask & bits)
        if out not in best or len(best[out]) > len(expr)+4:
            best[out] = f'∃{name}({expr})'
    return list(best.items())


def solve(limit=55):
    objects = frozenset()
    for _ in range(4):
        objects = frozenset(subsets(objects))
    inputs = [ordinal(i) for i in range(4)]
    inputs.extend(objects.difference(inputs))
    outer = [profile(x) for x in inputs]
    pairs = list(frozenset.union(*outer))
    triples = list(frozenset.union(*(r[1] for r in pairs)))
    t = generate(3,triples,[],limit)
    seeds = eliminate('b',triples,[r[1] for r in pairs],t)
    u = generate(2,[r[0] for r in pairs],seeds,limit)
    seeds = eliminate('a',pairs,outer,u)
    v = generate(1,[diagram((x,)) for x in inputs],seeds,limit)
    print('Exact depth 2: rows',len(triples),len(pairs),len(inputs),
          'classes',len(t),len(u),len(v))
    return [v.get(1 << i) for i in range(4)]


if __name__ == '__main__':
    for i,f in enumerate(solve()):
        print(i,len(f) if f else '-',f)
