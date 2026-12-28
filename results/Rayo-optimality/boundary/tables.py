"""Finite rows of parameter types in V for optional boundary witnesses."""
from pathlib import Path
from itertools import product, combinations
from functools import lru_cache
import sys
from saturation import tree
from shorten import flatten
from diagrams import (V,transitive,powerset,ordinal,diagram,relation,FOURS,admissible,
                      EQ,INC,IN,HAS,REV)


def extend_types(d):
    T=[[EQ]*4 for _ in range(4)]
    for i in range(4):
        for j in range(i):
            r=d[i*(i-1)//2+j]
            T[j][i]=r;T[i][j]=REV[r]
    for col in set(zip(*T)):yield d+col
    for extra in product((INC,IN,HAS),repeat=4):
        if any(T[i][j]==EQ and extra[i]!=extra[j] for i,j in combinations(range(4),2)):continue
        # The new point is above the IN class and below the HAS class.
        down=set(i for i in range(4) if extra[i]==IN)
        for _ in range(3):
            down |= {i for j in down for i in range(4) if T[i][j]==IN}
        if not any(extra[i]==HAS for i in down):yield d+extra

ALL5={v:i for i,v in enumerate(t for d in FOURS for t in extend_types(d))}
FULL=(1<<len(ALL5))-1
WIDTH=(len(ALL5)+7)//8
@lru_cache(None)
def atom(i,r,j):
    if j<i:
        return atom(j,REV[r],i)
    k=j*(j-1)//2+i
    buf=bytearray(WIDTH)
    for row,index in ALL5.items():
        if row[k]==r:buf[index//8]|=1<<(index%8)
    return int.from_bytes(buf,'little')


def matrix(s):
    nodes=tree(s)
    def walk(i):
        _,_,ats,kids=nodes[i]
        val=FULL
        for u,r,v in ats:val&=atom(u,IN if r=='@' else EQ,v)
        for j in kids:val &= ~walk(j)
        return val
    return walk(0)


def prefix(s):
    return ''.join('E' if q else 'A' for q,v in flatten(tree(s))[1])


@lru_cache(None)
def generic(t):
    out=0
    for rel in product((INC,IN),repeat=4):
        if t+rel in ALL5:out|=1<<ALL5[t+rel]
    return out


@lru_cache(None)
def extend(params):
    t=diagram(*params)
    mask=generic(t)
    for d in set(params).union(*params):
        mask|=1<<ALL5[t+tuple(relation(v,d) for v in params)]
    return mask


@lru_cache(None)
def ae(params):
    """All inclusion-minimal d rows for universal c. Three parameters."""
    S=transitive(*params)
    req={extend(params+(c,)) for c in S}
    t3=diagram(*params)
    colours={c:tuple(relation(v,c) for v in params) for c in S}
    for U in powerset(S):
        t=t3+tuple(IN if v in U else INC for v in params)
        bits=generic(t)
        for d,col in colours.items():
            bits|=1<<ALL5[t+col+(HAS if d in U else INC,)]
        for i,col in enumerate(params):
            bits|=1<<ALL5[t+tuple(relation(v,col) for v in params)+(HAS if col in U else INC,)]
        bits|=1<<ALL5[t+t[-3:]+(EQ,)]
        if U not in S:req.add(bits)
        else:
            for col in product((INC,IN),repeat=3):
                pat=t+col+(HAS,)
                if pat in ALL5:req.add(bits | (1<<ALL5[pat]))
    return tuple(req)


def aa(params):
    """Universal c,d against concrete parameters."""
    S=transitive(*params)
    groups=set(S)
    for U in powerset(set(params)):
        tag=ordinal(10)
        groups.add(U|{tag})
        for t in S:
            groups.add(U|{tag,t})
        for W in powerset(set(params)):
            groups.add(U|{tag,W|{ordinal(9)}})
    bits=0
    for c in groups:bits|=extend(params+(c,))
    return bits


@lru_cache(None)
def ee(params):
    """All c,d diagrams (for the existential suffix)."""
    return aa(params)


def options_aee(params):
    # As in EAA in the principal proof, except with two parameters.
    S=transitive(*params)
    for A in powerset(S):
        yield ee(params+(A,))
        if A not in S:continue
        for U in powerset(S):
            if U not in S:
                yield ee(params+(A|{U},))
            else:
                for colour in powerset(set(params)):
                    high=colour|{ordinal(7)}
                    yield ee(params+(A|{U|{high}},))


def options_aae(params):
    # Test a pair of arbitrary variables b,c. Use one external point
    # per required colour, with at most two such extra points.
    S=transitive(*params)
    for b in S:
        for bits in ae(params+(b,)):
            yield bits
            yield swap(bits)
    for mask in ae(params+(params[0],)):
        v=0
        while mask:
            b=mask&-mask;mask^=b
            xa,xb,ab,xc,ac,bc,xd,ad,bd,cd=ORDER[b.bit_length()-1]
            v|=1<<ALL5[(xa,xc,ac,xc,ac,EQ,xd,ad,cd,cd)]
        yield v
    pair=diagram(*params)
    common=tuple(powerset(S))
    hues=[tuple(IN if v in selection else INC for v in params)
          for selection in powerset(set(params))]
    for B,C in product(common,repeat=2):
        for bc in (INC,IN,HAS):
            pref=pair+tuple(IN if v in B else INC for v in params)+tuple(
                IN if v in C else INC for v in params)+(bc,)
            mask=generic(pref)
            for d in S:
                mask|=1<<ALL5[pref+tuple(relation(v,d) for v in params)+(
                    HAS if d in B else INC,HAS if d in C else INC)]
            xb,ab,xc,ac=pref[1:5]
            mask|=1<<ALL5[pref+(xb,ab,EQ,REV[bc])]
            mask|=1<<ALL5[pref+(xc,ac,bc,EQ)]
            needB=bc!=HAS and B in S
            needC=bc!=IN and C in S
            diff=bc==INC and B==C
            if not (needB or needC or diff):
                yield mask
                continue
            extra=[(bd,cd,1<<ALL5[pref+hue+(bd,cd)]) for bd,cd in product((INC,IN,HAS),repeat=2)
                   for hue in hues if HAS in (bd,cd) and pref+hue+(bd,cd) in ALL5]
            for n in (1,2):
                for group in combinations(extra,n):
                    if needB and not any(u==HAS for u,v,_ in group):continue
                    if needC and not any(v==HAS for u,v,_ in group):continue
                    if diff and not any((u==HAS)!=(v==HAS) for u,v,_ in group):continue
                    if any(u==IN for u,v,_ in group) and any(v==IN for u,v,_ in group):continue
                    yield mask|sum(b for _,_,b in group)


ORDER=list(ALL5)
def swap(bits):
    v=0
    while bits:
        b=bits&-bits;bits^=b
        xa,xb,ab,xc,ac,bc,xd,ad,bd,cd=ORDER[b.bit_length()-1]
        v|=1<<ALL5[(xa,xc,ac,xb,ab,REV[bc],xd,ad,cd,bd)]
    return v


def options_aea(params):
    # Offer c in S or equal to b. For b outside S, take all colours
    # of extra b-members at once to impose the strongest universal test.
    S=transitive(*params)
    for b in S:
        yield tuple(extend(params+(b,c)) for c in S)
    for B in powerset(S):
        opts=[]
        for c in S:
            base=tuple([*params,c])
            rel=tuple(IN if t in B else INC for t in base)
            t=diagram(*params)+rel[:2]+tuple(relation(v,c) for v in params)+(REV[rel[2]],)
            mask=generic(t)
            for d in S:
                mask|=1<<ALL5[t+tuple(relation(v,d) for v in params)+(
                    HAS if d in B else INC,relation(c,d))]
            mask|=1<<ALL5[t+rel[:2]+(EQ,rel[2])]
            for hue in powerset(set(base)):
                mask|=1<<ALL5[t+tuple(IN if v in hue else INC for v in params)+(
                    HAS,IN if c in hue else INC)]
            opts.append(mask)
        yield tuple(opts)


def test_group(prefix,values):
    if prefix not in ('EEAE','EEAA','EAEE','EAEA','EAAE'):return values
    for x in (ordinal(0),ordinal(1),ordinal(2),frozenset([ordinal(1)])):
        if not values:break
        S=transitive(x)
        pool=sorted(V(4),key=lambda u:len(transitive(x,u)))
        if prefix in ('EEAE','EEAA'):
            for a,b in product(pool,repeat=2):
                if not values:break
                if len(transitive(x,a,b))>6:continue
                if prefix=='EEAE':
                    for mask in ae((x,a,b)):
                        pass
                    req=ae((x,a,b))
                    values={s:M for s,M in values.items() if not all(M&m for m in req)}
                else:
                    req=aa((x,a,b))
                    values={s:M for s,M in values.items() if M&req!=req}
        else:
            for a in pool:
                if not values:break
                if len(transitive(x,a))>4:continue
                current=list(values)
                player={'EAEE':options_aee,'EAEA':options_aea,'EAAE':options_aae}[prefix]
                for mask in player((x,a)):
                    if prefix=='EAEA':
                        current=[s for s in current if any((values[s]&m)==m for m in mask)]
                    else:
                        current=[s for s in current if values[s]&mask]
                    if not current:break
                for s in current:del values[s]
                ee.cache_clear()
        extend.cache_clear()
        ae.cache_clear()
    return values


if __name__=='__main__':
    cases={}
    print(len(ALL5))
    for s in Path(sys.argv[1]).read_text().splitlines():
        cases.setdefault(prefix(s),{})[s]=matrix(s)
    with open(sys.argv[2],'w') as out:
        for k,d in cases.items():
            cnt=len(d)
            left=test_group(k,d)
            print(k,cnt,len(left),flush=True)
            for s in left:print(s,file=out)
