"""Sound bounds on EAE matrices; all tests apply to the whole universe."""
from diagrams import *

def extbar(x,A,ordered):
    """A=a intersect S, S=TC({x}). a has some members outside S.
    Each such member either contains x (IN) or not (INC).
    For a possible b, include a superset of all c-diagrams.
    """
    S = transitive(x)
    flags = frozenset(ordered)
    xa = IN if x in A else INC
    def ra(c):
        return HAS if c in A else INC
    out = []
    for b in S:
        t = (xa,relation(x,b),ra(b))
        rows = fixed3(t)
        for c in S:
            rows |= FOURS[t+(relation(x,c),ra(c),relation(b,c))]
        for xc in flags:
            for bc in ((xc,) if b==x else (INC,IN)):
                rows |= FOURS[t+(xc,HAS,bc)]
        out.append(rows)

    t = (xa,xa,EQ)
    rows = fixed3(t)
    for c in S:
        rows |= FOURS[t+(relation(x,c),ra(c),ra(c))]
    for xc in flags:
        rows |= FOURS[t+(xc,HAS,HAS)]
    out.append(rows)
    # A fresh high b, consisting of selected parameters, whole colour
    # classes of x union a, and a high member of any outside colour.
    inside = {(relation(x,c),ra(c)) for c in (x|A)-{x}}
    inside.update((xc,HAS) for xc in flags)
    for xb,ab in product((INC,IN),repeat=2):
        t = (xa,xb,ab)
        for chosen in powerset(inside):
            rows = fixed3(t)
            for colour in inside:
                rows |= FOURS[t+colour+(HAS if colour in chosen else INC,)]
            if ab == IN:
                # b contains a, hence lies outside S, not below a.
                out.append(rows)
                continue
            for xc,ac in product((INC,IN),repeat=2):
                out.append(rows | FOURS[t+(xc,ac,HAS)])
            # Also take b to be exactly the union of the selected classes,
            # with x included iff xb=IN. No high marker. Only use it when
            # b is outside S and different from a.
            base = frozenset(c for c in (x|A)-{x} if (relation(x,c),ra(c)) in chosen)
            if xb==IN:
                base = base | {x}
            picked = {r for r in flags if (r,HAS) in chosen}
            if (not picked and base in S) or (base == A and picked==flags):
                continue
            allrows = 0
            for ar in ((INC,) if xb not in flags or xb in picked else (INC,HAS)):
                t2 = (xa,xb,ar)
                allrows |= fixed3(t2)
                for colour in inside:
                    if colour in chosen:
                        allrows |= FOURS[t2+colour+(HAS,)]
                    else:
                        allrows |= FOURS[t2+colour+(INC,)]
                        if colour[0] in flags and colour[1]==HAS:
                            allrows |= FOURS[t2+colour+(IN,)]
            out.append(allrows)

    # A member b outside S, membership-minimal within its colour class.
    for xb in flags:
        t = (xa,xb,HAS)
        rows = fixed3(t)
        for c in S-{x}:
            for bc in (INC,HAS):
                rows |= FOURS[t+(relation(x,c),ra(c),bc)]
        for xc in flags:
            for bc in ((INC,IN) if ordered.index(xc)>=ordered.index(xb) else (INC,IN,HAS)):
                rows |= FOURS[t+(xc,HAS,bc)]
        # c in b outside S and a cannot contain a.
        for xc in (INC,IN):
            rows |= FOURS[t+(xc,INC,HAS)]
        out.append(rows)
    return subsume(out)


def dominates(u,v):
    """Every matrix meeting the clauses u also meets v."""
    return all(any(w & ~z == 0 for w in u) for z in v)


def standard():
    """Sufficient certificates uniform for all x=m>=2."""
    finite,chain = [],{INC:[],IN:[]}
    for t in TRIPLES:
        xa,xb,ab = t
        row=fixed3(t)
        if xa==IN:  # a = V_omega
            if ab==HAS:
                # A high finite c containing b, and containing x only if needed.
                row |= FOURS[t+(IN if xb==EQ else INC,HAS,IN)]
                finite.append(row)
            elif xb in (INC,IN):
                # b not hereditarily finite: it has a member outside x U {x}.
                for xc,ac in product((INC,IN), range(4)):
                    if t+(xc,ac,HAS) in FOURS:
                        finite.append(row | FOURS[t+(xc,ac,HAS)])
        if xa==INC:  # a = {d}, d = {x,{x}} or {{x}}
            for xd in (INC,IN):
                if ab==HAS:
                    if xb==xd:
                        chain[xd].append(row | FOURS[t+(IN,INC,HAS)])
                else:
                    for bc in range(4):
                        if t+(xd,HAS,bc) in FOURS:
                            chain[xd].append(row | FOURS[t+(xd,HAS,bc)])
    return [reduce_rows(f) for f in (finite,*chain.values())]


def absorb(options):
    """Remove a disjunct if a weaker one is available."""
    options = sorted(set(options),key=lambda u:(len(u),-sum(bin(w).count('1') for w in u)))
    keep = []
    for u in options:
        if any(dominates(u,v) for v in keep):
            continue
        keep = [v for v in keep if not dominates(v,u)]
        keep.append(u)
    return tuple(keep)


def towers(x,A,bases):
    """Sufficient clauses. a=A together with finitely many infinite chains
    u[j,0]=L_j union {tag_j}, u[j,n+1]=L_j union {u[j,n]}.
    Tags are distinct, of the same rank above S, containing no S element.
    """
    S = transitive(x)
    xa = IN if x in A else INC
    def ra(c):
        return HAS if c in A else INC
    def rx(L):
        return IN if x in L else INC
    out=[]
    for b in S:
        t=(xa,relation(x,b),ra(b))
        row=fixed3(t)
        for c in S:
            row |= FOURS[t+(relation(x,c),ra(c),relation(b,c))]
        for L in bases:
            row |= FOURS[t+(rx(L),HAS,IN if b in L else INC)]
        out.append(row)
    t=(xa,xa,EQ)
    row=fixed3(t)
    for c in S:
        row |= FOURS[t+(relation(x,c),ra(c),ra(c))]
    for L in bases:
        row |= FOURS[t+(rx(L),HAS,HAS)]
    out.append(row)
    for L in bases:
        t=(xa,rx(L),HAS)
        row=fixed3(t)
        for c in S:
            row |= FOURS[t+(relation(x,c),ra(c),HAS if c in L else INC)]
        for M in bases:
            row |= FOURS[t+(rx(M),HAS,INC)]
        row |= FOURS[t+(rx(L),HAS,IN)]
        out.append(row | FOURS[t+(INC,INC,HAS)])
        out.append(row | FOURS[t+(rx(L),HAS,HAS)])
    # b not in S, not a, not in U. Pick one non-containing c of each
    # colour. It is either in b or incomparable to b.
    colours = {(relation(x,c),ra(c)) for c in (x|A)-{x}}
    colours.update((rx(L),HAS) for L in bases)
    for xb,ab in product((INC,IN),repeat=2):
        t=(xa,xb,ab)
        for chosen in powerset(colours):
            row=fixed3(t)
            for colour in colours:
                row |= FOURS[t+colour+(HAS if colour in chosen else INC,)]
            out.append(row)
    return reduce_rows(out)


@lru_cache(None)
def upper(x):
    S = transitive(x)
    tests = []
    for A in powerset(S):
        tests.append(exact_pair(x,A)[0])
        for flags in [(INC,),(IN,),(INC,IN),(IN,INC)]:
            tests.append(extbar(x,A,flags))
    return absorb(tests)
