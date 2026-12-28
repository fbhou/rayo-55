"""Candidate comparison by quantifier prefix and exact atomic truth columns."""
import sys
from pathlib import Path
from functools import lru_cache
from collections import Counter
from standard import ROOT,OLD,parse,specs
from check import OUT
from inspect_cases import decode,display

def read_tables():
    with (OUT/'domains5.dat').open() as f:
        size=int(next(f))
        rows=[list(map(int,s.split())) for s in f]
    assert len(rows)==size
    table={}
    def tobits(p):
        return int(''.join('1' if p(r) else '0' for r in rows),2)
    for i in range(5):
        for j in range(i+1,5):
            col=j*(j-1)//2+i
            a=tobits(lambda r:r[col]==1)
            table[i,'=',j]=table[j,'=',i]=a
            table[i,'@',j]=tobits(lambda r:r[col]==2)
            table[j,'@',i]=tobits(lambda r:r[col]==3)
    return (1<<size)-1,tobits(lambda r:r[10]),tobits(lambda r:r[11]),table
full,ordinal,empty,table=read_tables()
identity=tuple(range(5))
ed=OUT/'edge'

@lru_cache(None)
def orders(w):
    # Permute the slots to which the source's variables refer.
    labels={identity:''}
    q=[identity]
    for p in q:
        for j in range(3):
            if w[j]!=w[j+1]:continue
            t=tuple(j+1 if x==j+2 else j+2 if x==j+1 else x for x in p)
            if t not in labels:
                q.append(t)
                labels[t]=labels[p]+str(j)
    return labels

def shape(s):
    b,ch=decode(s)
    sign=['E']*len(b);w=''
    ren={0:0}
    for i,(xs,_) in enumerate(b):
        for j in ch[i]:sign[j]='A' if sign[i]=='E' else 'E'
        for k in range(len(xs)):ren[len(w)+1+k]=len(w)+len(xs)-k
        w+=sign[i]*len(xs)
    return w,ren,b,ch

def evaluate(x,perm=identity):
    w,ren,b,ch=x
    def val(i):
        z=full
        for u,r,v in b[i][1]:
            z&=table[perm[ren[u]],r,perm[ren[v]]]
        for j in ch[i]:
            z&=~val(j)
        return z
    return val(0)

def standard(t,perm):
    if t[0]=='atom':
        _,n,i,r,j=t
        return table[perm[i],r,perm[j]]^(full if n else 0)
    if t[0]=='&':
        z=full
        for c in t[1]:z&=standard(c,perm)
        return z
    z=0
    for c in t[1]:z|=standard(c,perm)
    return z

def word(i):
    if i<93:return chr(33+i)
    return '~'+''.join(chr(33+((i>>(6*j))&63))for j in reversed(range(6)))
def swap(s):return chr(33+len(s))+''.join(chr(33+int(x)) for x in s)

def main(file,dst):
    catalog={}
    for j,(label,src) in enumerate(specs()):
        w,t=parse(src)
        for perm,l in orders(w).items():
            key=w,standard(t,perm)
            if key not in catalog:catalog[key]=(j,label,l)
    left=[]
    stats=Counter()
    with (ed/(dst+'.yes')).open('w',encoding='ascii',newline='\n') as out:
        for line in (ed/file).read_text().splitlines():
            i,s=line.split();x=shape(s)
            row=catalog.get((x[0],evaluate(x)))
            if row:
                j,label,l=row
                print(i,word(j)+swap(l),file=out);stats[label]+=1
            else:left.append((i,s))
    print('matched',sum(stats.values()),'different proofs',len(stats),'left',len(left))
    (ed/(dst+'.left')).write_text(''.join(f'{i} {s}\n'for i,s in left))
    print(Counter(shape(s)[0] for _,s in left))

if __name__=='__main__':main(*sys.argv[1:])
