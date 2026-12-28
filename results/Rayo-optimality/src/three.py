"""Build the two matrix exclusion tests."""
from sandwich import upper, standard, towers, exact_pair, transitive, powerset, ordinal, V
from diagrams import FOURS, IN, HAS
from circuits import Circuit, eea, eaa
from functools import lru_cache


@lru_cache(None)
def witnesses(x):
    S = transitive(x)
    lo,one=ordinal(0),ordinal(1)
    chosen = set(powerset(S))
    for extra in powerset([frozenset([x]),frozenset([lo,x]),frozenset([one])]):
        for base in (lo,x,S,frozenset([x]),one,frozenset([lo,x])):
            chosen.add(base|extra)
    tests = {exact_pair(x,a)[0] for a in chosen}
    for base in (lo,x,S,frozenset([x]),one,frozenset([lo,x])):
        for L in (lo,x,S,frozenset([x])):
            tests.add(towers(x,base,[L]))
    return tests


def tests(c,targets=range(2,7)):
    common = c.DNF(standard())
    # b subset of {t in a: x not in t, t != x}, b not in a.
    # Always available for x a finite ordinal >=2.
    check = c.op('|',(c.input[v] for (_,_,ab,xc,ac,bc),v in FOURS.items()
                     if ab!=HAS and (bc!=HAS or (ac==HAS and xc!=IN))))
    alts = V(4)
    for n in targets:
        x = ordinal(n)
        other = alts-{x}
        yes = c.DNF(upper(x))
        no = c.DNF(witnesses(x))
        c.hit('EAE'+str(n),42,[check,yes],[common]+[c.DNF(witnesses(y)) for y in other])
        c.hit('AEA'+str(n),39,[check]+[c.DNF(upper(y)) for y in other],[common,no])


if __name__ == '__main__':
    c = Circuit()
    eea(c)
    eaa(c)
    c.export('onechange.in')
    c = Circuit()
    tests(c)
    c.export('nested.in')
