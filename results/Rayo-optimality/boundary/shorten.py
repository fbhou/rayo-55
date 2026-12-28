"""Move quantifiers through independent branches and compute the cost."""
from functools import lru_cache
from itertools import combinations,permutations,product
from saturation import tree
import sys


def atom(u,r,v,p):
    return ('lit',p,u,r,v)


def support(t):
    if t[0]=='lit':return (1<<t[2])|(1<<t[4])
    if t[0]=='q':return support(t[3])&~(1<<t[2])
    if t[0]=='const':return 0
    a=0
    for x in t[2]:a|=support(x)
    return a


def both(p,items):
    parts=[]
    for t in items:
        if t[0]=='const':
            if p!=t[1]:return t
            continue
        if t[0]=='op' and t[1]==p:
            parts.extend(t[2])
        else:
            parts.append(t)
    parts=sorted(set(parts))
    if not parts:return ('const',p)
    if len(parts)==1:return parts[0]
    return ('op',p,tuple(parts))


def cost(t,p=1):
    flip=3*(t[1]!=p)
    if t[0]=='lit':return 3+flip
    if t[0]=='const':return 0
    if t[0]=='q':return 4+flip+cost(t[3],t[1])
    return flip+3*(len(t[2])-1)+sum(cost(x,t[1]) for x in t[2])


def close(q,v,t):
    if not support(t)>>v&1:return t
    if t[0]=='lit':
        _,p,u,r,w=t
        if r=='=' or v==w:
            return ('const',q)
        if q!=p:
            return ('const',q)
    return ('q',q,v,t)


def put(q,v,t):
    yield close(q,v,t)
    if t[0]!='op':return
    active=[];passive=[]
    for x in t[2]:
        (active if support(x)>>v&1 else passive).append(x)
    if not passive:return
    if len(active)==1:
        for w in put(q,v,active[0]):
            yield both(t[1],[w]+passive)
    else:
        yield both(t[1],[close(q,v,both(t[1],active))]+passive)


def flatten(blocks,i=0,p=1):
    _,vs,atoms,kids=blocks[i]
    terms=[atom(u,r,w,p) for u,r,w in atoms]
    prefix=[]
    for j in kids:
        term,pf=flatten(blocks,j,1-p)
        terms.append(term);prefix.extend(pf)
    return both(p,terms),[(p,v) for v in vs]+prefix


def reduction(code):
    t,pref=flatten(tree(code))
    # Quantifiers adjacent in the chosen prefix and of the same kind commute.
    orders=[()]
    for q in range(len(pref)):
        p,v=pref[q]
        orders=[o+((p,v),) for o in orders]
    many=[]
    for perm in permutations(range(len(pref))):
        pos=[perm.index(i) for i in range(len(perm))]
        if all(pref[i][0]==pref[j][0] or pos[i]<pos[j] for i,j in combinations(range(len(perm)),2)):
            many.append(perm)
    best=100
    for perm in many:
        variants=[t]
        for i in reversed(perm):
            variants=[out for expr in variants for out in put(*pref[i],expr)]
        c=min(map(cost,variants))
        if c<=54:return c
        best=min(c,best)
    return best


if __name__=='__main__':
    from collections import Counter
    from pathlib import Path
    freq=Counter()
    with open(sys.argv[2],'w') as out:
        for l in Path(sys.argv[1]).read_text().splitlines():
            price=reduction(l)
            freq[price]+=1
            if price>54:print(l,file=out)
    print(freq)
