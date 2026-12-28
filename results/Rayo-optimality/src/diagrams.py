"""Atomic diagrams and exact projections for three-quantifier tests."""
from itertools import combinations, product
from functools import lru_cache


# The two-bit relation is read from left to right.
INC, EQ, IN, HAS = range(4)
REV = (INC, EQ, HAS, IN)


def admissible(t):
    """Order of edges: xa, xb, ab, xc, ac, bc."""
    n = {1:2,3:3,6:4}[len(t)]
    table = [[EQ]*n for _ in range(n)]
    for j in range(n):
        for i in range(j):
            r = t[j*(j-1)//2+i]
            table[i][j] = r
            table[j][i] = REV[r]
    for i,j in combinations(range(n),2):
        if table[i][j] == EQ and table[i] != table[j]:
            return False
    left = set(range(n))
    while left:
        roots = {i for i in left if all(table[i][j] != HAS for j in left)}
        if not roots:
            return False
        left -= roots
    return True


TRIPLES = [t for t in product(range(4), repeat=3) if admissible(t)]
FOURS = {}
for i,t in enumerate(TRIPLES):
    j = 0
    for c in product(range(4), repeat=3):
        if admissible(t+c):
            FOURS[t+c] = 1 << (32*i+j)
            j += 1
    assert j <= 32
assert (len(TRIPLES),len(FOURS)) == (35,715)


def relation(a,b):
    return EQ if a == b else IN if a in b else HAS if b in a else INC


def diagram(*vs):
    return tuple(relation(vs[i],vs[j]) for j in range(len(vs)) for i in range(j))


def powerset(items):
    items = tuple(items)
    for k in range(len(items)+1):
        for group in combinations(items,k):
            yield frozenset(group)


def transitive(*items):
    S = frozenset(items)
    while True:
        bigger = S.union(*S)
        if bigger == S:
            return S
        S = bigger


@lru_cache(None)
def ordinal(n):
    return frozenset(ordinal(i) for i in range(n))


def V(n):
    return frozenset(powerset(V(n-1))) if n else frozenset()


def subsume(items):
    """Keep inclusion-minimal nonnegative integer masks."""
    out = []
    for v in sorted(set(items),key=lambda a: (bin(a).count('1'),a)):
        if not any(v & u == u for u in out):
            out.append(v)
    return tuple(sorted(out))


def reduce_rows(items):
    by_prefix = {}
    for v in items:
        assert v
        by_prefix.setdefault((v.bit_length()-1)//32,set()).add(v)
    return tuple(sorted(u for group in by_prefix.values() for u in subsume(group)))


def units(mask):
    result = []
    while mask:
        result.append(mask & -mask)
        mask &= mask-1
    return tuple(result)


@lru_cache(None)
def fixed3(t):
    """All c equal to a parameter or belonging to none of them."""
    xa,xb,ab = t
    forced = {(EQ,REV[xa],REV[xb]),(xa,EQ,REV[ab]),(xb,ab,EQ)}
    forced.update(product((INC,IN),repeat=3))
    return sum(FOURS.get(t+tail,0) for tail in forced)


def extend(x,a,b):
    """Full set of diagrams of c in V, for actual parameters."""
    t = diagram(x,a,b)
    rows = fixed3(t)
    for c in x | a | b:
        rows |= FOURS[t+(relation(x,c),relation(a,c),relation(b,c))]
    return rows


@lru_cache(None)
def exact_pair(x,a):
    """Return necessary and sufficient tests on the matrix after fixing x,a.
    For the suffix EE with last universal (i.e. b existential, c universal)
    only minimal sets are necessary. Same for universal b and existential c.
    For both universals we need the union, not just the minimal sets.
    """
    S = transitive(x,a)
    fixed = {extend(x,a,b) for b in S}
    union = 0
    for v in fixed:
        union |= v
    xa = relation(x,a)
    extras = [(rx,ra) for rx,ra in product((INC,IN),repeat=2)
              if xa != EQ or rx == ra]
    # Outside S the intersection of b with S determines b's relations
    # with S. Each further member has just four possible types vs x,a.
    # For minima we need at most one, for the union use all four together.
    for subset in powerset(S):
        t = (xa, IN if x in subset else INC, IN if a in subset else INC)
        rows = fixed3(t)
        for c in S:
            rows |= FOURS[t+(relation(x,c),relation(a,c),HAS if c in subset else INC)]
        extra = [FOURS[t+e+(HAS,)] for e in extras]
        if subset not in S:
            fixed.add(rows)
        else:
            fixed.update(rows | bit for bit in extra)
        # For c outside S, c distinct from b and neither in x nor in a:
        # c below b is supplied by extra, all other cases by fixed3.
        union |= rows
        for bit in extra:
            union |= bit
    return reduce_rows(fixed),union


def reverse_ab(mask):
    out = 0
    while mask:
        bit = mask & -mask
        mask ^= bit
        out |= REMAP[bit]
    return out


REMAP = {v:FOURS[(xb,xa,REV[ab],xc,bc,ac)]
         for (xa,xb,ab,xc,ac,bc),v in FOURS.items()}

SWAP_LAST = {v:FOURS[(xa,xc,ac,xb,ab,REV[bc])]
             for (xa,xb,ab,xc,ac,bc),v in FOURS.items()}


def exact_aa(x,a):
    """Union of all possible b,c diagrams for concrete parameters."""
    xa = relation(x,a)
    result = 0
    for b in transitive(x,a):
        result |= extend(x,a,b)
    for bit in units(result):
        result |= SWAP_LAST[bit]
    # Remaining b,c both outside the transitive closure. They can be
    # fresh sets containing any compatible selection of parameters.
    for t in product((INC,IN),repeat=4):
        for r in range(4):
            result |= FOURS.get((xa,)+t+(r,),0)
    return result


@lru_cache(None)
def exact_eaa(x):
    """Inclusion-minimal b,c obligations with existential a."""
    S = transitive(x)
    markers = [frozenset([ordinal(8)]),frozenset([ordinal(8),x])]
    options = set()
    for A in powerset(S):
        options.add(exact_aa(x,A))
        if A not in S:
            continue
        for U in powerset(S):
            for u in ([U] if U not in S else [U.union([t]) for t in markers]):
                options.add(exact_aa(x,A.union([u])))
    return tuple(subsume(options))


def outside_pair(x):
    """Inclusion-minimal c-diagrams when distinct a,b are both outside TC(x).
    Each selected extra member can be realized with a private high marker.
    """
    S = transitive(x)
    choices = list(powerset(S))
    for A,B in product(choices,repeat=2):
        xa = IN if x in A else INC
        xb = IN if x in B else INC
        for ab in (IN,HAS,INC):
            t = (xa,xb,ab)
            rows = fixed3(t)
            for u in S:
                rows |= FOURS[t+(relation(x,u), HAS if u in A else INC,
                                 HAS if u in B else INC)]
            needA = ab != HAS and A in S
            needB = ab != IN and B in S
            diff = ab == INC and A == B
            if not (needA or needB or diff):
                yield rows
                continue
            options = [(ac,bc,FOURS[t+(xc,ac,bc)])
                       for xc in (INC,IN) for ac,bc in product((INC,IN,HAS),repeat=2)
                       if HAS in (ac,bc) and t+(xc,ac,bc) in FOURS]
            for count in (1,2):
                for selection in combinations(options,count):
                    if needA and not any(ac == HAS for ac,bc,_ in selection):
                        continue
                    if needB and not any(bc == HAS for ac,bc,_ in selection):
                        continue
                    if diff and not any((ac == HAS) != (bc == HAS) for ac,bc,_ in selection):
                        continue
                    if any(ac == IN for ac,bc,_ in selection) and any(bc == IN for ac,bc,_ in selection):
                        continue  # a in u in b in v in a
                    yield rows | sum(bit for _,_,bit in selection)


@lru_cache(None)
def exact_eea(x):
    """All minimal obligations of an existential-existential-universal prefix."""
    options = set(outside_pair(x))
    for a in transitive(x):
        ms,_ = exact_pair(x,a)
        for e in ms:
            options.update((e,reverse_ab(e)))
    # a=b outside S. The diagrams agree with those for x,x,b after
    # identifying the two copies of b (not the two copies of x).
    for e in exact_pair(x,x)[0]:
        t = 0
        for (xa,xb,ab,xc,ac,bc),bit in FOURS.items():
            if bit & e:
                t |= FOURS[(xb,xb,EQ,xc,bc,bc)]
        options.add(t)
    return reduce_rows(options)
