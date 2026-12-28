"""Reproduce the bounded result and (optionally) the unbounded-model filter."""
import itertools
from pathlib import Path
import sys
from search import atoms, domain, project, search
from depth2 import solve as exact_depth_two

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parents[1]))
from count import parse, recursive_size, serialize


def check_operations():
    # Check actual bits against direct evaluation on each test domain.
    for d in [domain(3,'rich'), domain(15,'none'), domain(3,'one')+[4,5,6]]:
        n = len(d)
        for p in (2,3):
            for bits, atom in atoms(p, d):
                i, j = ('xab'.index(atom[t]) for t in (0,2))
                direct = 0
                for index, rev in enumerate(itertools.product(range(n), repeat=p)):
                    v = rev[::-1]
                    ok = (v[i] == v[j]) if atom[1] == '=' else (d[v[j]] >> v[i]) & 1
                    if ok:
                        direct |= 1 << index
                assert bits == direct
                width = n**(p-1)
                projected = 0
                for k in range(n):
                    projected |= (bits >> (k*width)) & ((1 << width)-1)
                assert project(bits, width, n) == projected


def models():
    return [domain(3,'one')+[4,5,6],domain(7,'none'),domain(3,'one')+[19,16,83]]


def evaluate(tree, domain, env):
    if tree.kind == 'atom':
        left, rel, right = tree.parts
        a, b = env[left], env[right]
        return (a == b) if rel == '=' else bool((domain[b] >> a) & 1)
    if tree.kind == 'exists':
        name, child = tree.parts
        return any(evaluate(child,domain,{**env,name:v}) for v in range(len(domain)))
    if tree.kind == 'and':
        return all(evaluate(child,domain,env) for child in tree.parts)
    assert tree.kind == 'not'
    return not evaluate(tree.parts[0],domain,env)


def verify():
    if not __debug__:
        raise RuntimeError("Please run with assertions enabled.")
    check_operations()
    for fn in ('guarded55.txt','alternate55.txt'):
        raw = (ROOT / fn).read_text(encoding='utf8').strip()
        tree = parse(raw)
        assert serialize(tree) == raw and recursive_size(tree) == len(raw) == 55
        for d in models():
            assert [i for i in range(8) if evaluate(tree,d,{'x':i})] == [2]
    for candidate, model, counter in (
        ('∃a((a∈x∧∃b((b∈a∧(¬∃c((c∈x∧((¬b=c)∧(¬(b∈x∧a=c))))))))))',0,7),
        ('(¬∃a((¬∃b((b∈x∧((¬a=b)∧(¬∃c((a∈x∧(c∈a∧(¬b=c)))))))))))',2,5),
    ):
        tree = parse(candidate)
        assert recursive_size(tree) == 54
        assert all(evaluate(tree,models()[model],{'x':i}) for i in (2,counter))
    exact = exact_depth_two()
    assert [len(s) if s else None for s in exact] == [10,30,55,None]
    print('Bounded quantifiers, V_4')
    r = search(domain(3,'rich'),54,6,True,3)
    assert [len(r[i]) for i in [0,1]] == [10,30]
    assert r[2] is None and r[3] is None
    print('Bounded quantifiers, ordinals 0..15')
    r = search(domain(15,'none'),54,6,True,15)
    assert all(r[i] is None for i in range(3,16))
    print('Bounded quantifiers, positive control')
    r = search(domain(3,'one')+[4,5,6],55,6,True,3)
    assert r[2] and len(r[2]) == 55
    print('Unbounded quantifiers in three finite models, depth <= 2')
    d = models()
    r = search(d[0],55,3,False,3,other=d[1:])
    assert r[2] and len(r[2]) == 55
    print('Depth 2, shortest hit for 2:', r[2])
    if '--four' in sys.argv:
        print('Unbounded quantifiers in three finite models, depth <= 3')
        r = search(d[0],54,3,False,3,other=d[1:],four=ROOT / 'four.bin')
        print('Depth 3, limit 54:', r)
        assert r[2] is None and r[3] is None
    print('Checks passed.')


if __name__ == '__main__':
    verify()
