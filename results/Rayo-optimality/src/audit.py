"""Extra checks on the finite abstractions. No external packages needed."""
from functools import lru_cache
from itertools import product
from math import comb
from diagrams import (V, ordinal, transitive, powerset, FOURS, TRIPLES, diagram,
                      exact_aa, exact_pair, exact_eea, exact_eaa, extend, units,
                      reduce_rows, IN, INC, EQ, HAS, relation)
from sandwich import dominates, upper, extbar
from three import witnesses


@lru_cache(None)
def raw_count(free, quantifiers, atoms, negations, root=True):
    """Count the plane scope trees before incidence-graph filtering.
    A single coefficient recursion, independent of the C++ generator.
    """
    result = 0
    for local in range(quantifiers+1):
        n = free+local
        available = n*(n-1)+comb(free,2)
        for here in range(min(available, atoms)+1):
            for degree in range(negations+1):
                if not here and (not degree or (not root and degree == 1 and not local)):
                    continue
                result += comb(available,here)*forest(
                    n,quantifiers-local,atoms-here,negations,degree)
    return result


@lru_cache(None)
def forest(free, q, k, r, groups):
    if groups == 0:
        return int(q==k==r==0)
    if k<groups or r<groups:
        return 0
    return sum(raw_count(free,i,j,l-1,False)*forest(free,q-i,k-j,r-l,groups-1)
               for i in range(q+1) for j in range(1,k+1) for l in range(1,r+1))


def check_diagrams():
    # Use rank-ordered vertices with arbitrary forward edges, then
    # arbitrary vertex names (including repeats), instead of cycle tests.
    types=set()
    for edges in range(1<<6):
        vertices=[]
        for j in range(4):
            mark=frozenset([ordinal(7+j)])
            members=[val for i,val in enumerate(vertices) if edges>>(j*(j-1)//2+i)&1]
            vertices.append(frozenset([mark,*members]))
        for row in product(vertices,repeat=4):
            types.add(diagram(*row))
    assert set(FOURS)==types and len(types)==715
    assert set(TRIPLES)=={d[:3] for d in types}


def concrete_c(x,a,b):
    """Directly instantiate all three-parameter extension types."""
    high=ordinal(1+max(rank(x),rank(a),rank(b)))
    options=set([x,a,b])|x|a|b
    options.update(U|{high} for U in powerset({x,a,b}))
    return sum(set(FOURS[diagram(x,a,b,c)] for c in options))


def concrete_b(x,a):
    H=transitive(x,a)
    extra=[U|{ordinal(15)} for U in powerset({x,a})]
    choices=set(H)
    for group in powerset(H):
        choices.add(group)
        choices.update(group|{t} for t in extra)
    groups=set()
    together=0
    for b in choices:
        line=concrete_c(x,a,b)
        assert line==extend(x,a,b)
        groups.add(line)
        together |= line
    return reduce_rows(groups),together


@lru_cache(None)
def rank(s):
    return 1+max((rank(a) for a in s),default=-1)


def check_examples():
    n=0
    roots=V(4)
    for x in roots:
        S=transitive(x)
        t=frozenset([x])
        candidates=roots|{S,t,frozenset([t]),frozenset([x,t]),frozenset([t,x,ordinal(1)])}
        for a in candidates:
            rows,union=concrete_b(x,a)
            assert (rows,union)==exact_pair(x,a)
            assert union==exact_aa(x,a)
            assert any(not (v&~union) for v in exact_eaa(x))
            for row in rows:
                assert any(not (v&~row) for v in exact_eea(x))
            assert any(dominates(rows,u) for u in upper(x))
            if a-S:
                flags={}
                for y in a-S:
                    key=IN if x in y else INC
                    flags[key]=min(flags.get(key,rank(y)),rank(y))
                ordered=tuple(sorted(flags,key=flags.get))
                assert dominates(rows,extbar(x,a&S,ordered))
            n+=1
    print(f'Concrete profile checks: {n} parameter pairs')


def check_pumping():
    # The proof of the arbitrary tail is in THREE.md. Check the first
    # instance separately, without assuming identical syntactic witnesses.
    x,y=ordinal(6),ordinal(7)
    for source in upper(y):
        assert any(dominates(source,t) for t in upper(x))
    possible=witnesses(y)
    for source in witnesses(x):
        assert any(dominates(source,t) for t in possible)
    print('Ordinal tail: both directions checked at 6 -> 7')


def realize(x,mask):
    """Invert a minimal EEA obligation directly as a tuple of actual sets.
    A successful return is justified only by re-evaluating the entire
    c-profile of that concrete tuple, independently of its construction.
    """
    S=transitive(x)
    ts=[t for t,bit in FOURS.items() if bit & mask]
    xa,xb,ab=ts[0][:3]
    fixed=[[a for a in S if relation(x,a)==r] for r in (xa,xb)]
    for i,r in enumerate((xa,xb)):
        if r in (IN,INC):
            fixed[i].append(None)
    for a,b in product(*fixed):
        if a is not None and b is not None:
            if concrete_c(x,a,b)==mask:
                return True
            continue
        if ab==EQ and (a is not None or b is not None):
            continue
        # Extra c's need only be made if they are members of an
        # exterior parameter. Keep one of every applicable colour.
        extras=[(xc,ac,bc) for _,_,_,xc,ac,bc in ts
                if EQ not in (xc,ac,bc) and xc!=HAS and HAS in (ac,bc)
                and (a is None or ac!=HAS) and (b is None or bc!=HAS)]
        def parts(v,r):
            if v is not None:
                return [v]
            return [t for t in powerset(S) if (x in t)==(r==IN)]
        for u,v in product(parts(a,xa),parts(b,xb)):
            if ab==EQ and u!=v:
                continue
            # Slots 0 and 1 are a and b, the rest are possible c's.
            base=[u,v]
            link=[set(),set()]
            if ab==IN:link[1].add(0)
            if ab==HAS:link[0].add(1)
            for i,(xc,ac,bc) in enumerate(extras,2):
                private=frozenset([ordinal(8+i)])
                base.append(frozenset([private,x] if xc==IN else [private]))
                link.append(set())
                for j,r in enumerate((ac,bc)):
                    if r==HAS:link[j].add(i)
                    if r==IN:link[i].add(j)
            values={}
            for _ in link:
                for i,deps in enumerate(link):
                    if i not in values and all(j in values for j in deps):
                        values[i]=base[i].union(values[j] for j in deps)
            if len(values)!=len(link):
                continue
            left,right=values[0],values[1]
            if diagram(x,left,right)!=(xa,xb,ab):
                continue
            if concrete_c(x,left,right)==mask:
                return True
    return False


def check_realizations():
    total=0
    for x in V(4):
        for mask in exact_eea(x):
            if not realize(x,mask):
                raise ValueError(('no concrete realization',x,[d for d,u in FOURS.items() if u&mask]))
            total+=1
    print('All minimal EEA rows individually realized:',total)
    # Universal b,c. If b is outside H, it can have arbitrary incidences
    # with x,a. For a diagram with one more named member c of b, it
    # suffices to add that one c to b, and then recompute all c diagrams.
    def test_union(x,a):
        H=transitive(x,a)
        large=ordinal(1+max(rank(x),rank(a)))
        movable=[pair|{large} for pair in powerset({x,a})]
        choices=set(H).union(movable)
        choices.update(b|{t} for b in movable for t in H.union(movable))
        answer=0
        for b in choices:
            answer |= concrete_c(x,a,b)
        return answer
    total=0
    for x in V(4):
        needed=set(exact_eaa(x))
        S=transitive(x)
        tags=[frozenset([ordinal(8)]),frozenset([ordinal(8),x])]
        outsiders=[U|{tag} for U in S for tag in tags]
        outsiders.extend(U for U in powerset(S) if U not in S)
        library=set(powerset(S))
        library.update(A|{t} for A in S for t in outsiders)
        for a in library:
            if exact_aa(x,a) in needed:
                row=test_union(x,a)
                assert row==exact_aa(x,a)
                needed.remove(row)
                total+=1
        assert not needed
    print('All minimal EAA rows individually realized:',total)


if __name__=='__main__':
    check_diagrams()
    check_examples()
    check_pumping()
    check_realizations()
