"""One-sided continuations of diagrams with a guaranteed two-step descent."""
from tables import *
from functools import lru_cache
from itertools import permutations


def type_of(t,a,b):
    if a==b:return EQ
    if a>b:return REV[type_of(t,b,a)]
    return t[b*(b-1)//2+a]


def ok_ordinal(t):
    # x an ordinal. All of its members are also ordinals.
    q=[0]+[i for i in range(1,5) if type_of(t,i,0)==IN]
    for j in q:
        for i in range(5):
            if type_of(t,i,j)!=IN:continue
            if type_of(t,i,0)!=IN:return False
            for l in range(5):
                if type_of(t,l,i)==IN and type_of(t,l,j)!=IN:return False
        for i in q:
            if type_of(t,i,j)==INC:return False
    return True


def positions(t):
    return [i for i in range(5) if all(type_of(t,i,j)!=EQ for j in range(i))]


@lru_cache(None)
def extensions(t,n):
    """Choose n existential suffix points, existing or new high."""
    if n==5:return 1<<ALL5[t]
    rows=0
    pos=[i for i in range(n) if all(type_of(t,i,j)!=EQ for j in range(i))]
    for i in pos:
        rows |= extensions(t+tuple(type_of(t,j,i) for j in range(n)),n+1)
    for selected in powerset(pos):
        rows |= extensions(t+tuple(IN if any(type_of(t,j,i)==EQ for i in selected) else INC for j in range(n)),n+1)
    return rows


def descent(X,a,M):
    # a outside x ordinal >= 2 has c in d in a.
    for t in by3[X]:
        if type_of(t,3,4)!=IN or type_of(t,4,a)!=IN:continue
        if not M>>ALL5[t]&1:
            swapped=X+t[6:9]+t[3:6]+(REV[t[9]],)
            if not M>>ALL5[swapped]&1:return False
    return True


typed=[t for t in ALL5 if ok_ordinal(t)]
by3={}
for t in typed:by3.setdefault(t[:3],[]).append(t)


def aaee(M):
    for P in by3:
        if extensions(P,3)&M:continue
        if any(type_of(P,i,0)!=IN and descent(P,i,M) for i in (1,2)):continue
        return False
    return True


def aeee(M):
    for P in sorted({t[:1] for t in typed}):
        if extensions(P,2)&M:continue
        if P==(HAS,):return False
        for t in typed:
            if t[:1]!=P or type_of(t,2,3)!=IN or type_of(t,3,1)!=IN:continue
            if not extensions(t[:6],4)&M:return False
    return True


if __name__=='__main__':
    count=0
    with open(sys.argv[2],'w') as out:
        for s in Path(sys.argv[1]).read_text().splitlines():
            pr=prefix(s)
            if (pr=='AAEE' and aaee(matrix(s))) or (pr=='AEEE' and aeee(matrix(s))):count+=1
            else:print(s,file=out)
    print('rank',count)
