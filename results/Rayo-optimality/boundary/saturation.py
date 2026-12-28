"""Positive diagram chase for optional exact value at the threshold."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from inspect_cases import decode,display


def tree(code):
    terms,kids=decode(code)
    return [(len(vs),['xabcde'.index(v) for v in vs],atoms,cs)
            for (vs,atoms),cs in zip(terms,kids)]


class Contradiction(Exception):pass


class State:
    def __init__(self,blocks):
        self.blocks=blocks
        # 0, 1, 2, m, m-1, m-2. Names are not assumed distinct.
        self.n=6
        self.root=3
        self.rep=list(range(6))
        self.edges=[0,1,3,55,33,1]
        self.minima=[]
        self.cut=0
        self.rules=[]
        self.done=set()

    def fresh(self):
        z=self.n
        self.n+=1
        self.rep.append(z)
        self.edges.append(0)
        return z

    def merge(self,a,b):
        a,b=sorted((self.rep[a],self.rep[b]))
        if a==b:return
        self.rep=[a if t==b else t for t in self.rep]
        self.edges[a]|=self.edges[b]
        self.edges[b]=0
        for i,flags in enumerate(self.edges):
            if flags>>b&1:
                self.edges[i]=(flags^(1<<b))|(1<<a)

    def add(self,b,env):
        _,vs,atoms,children=self.blocks[b]
        ids=list(env)
        for u in vs:ids[u]=self.fresh()
        for u,r,v in atoms:
            a,d=map(self.rep.__getitem__,(ids[u],ids[v]))
            if r=='=':self.merge(a,d)
            else:self.edges[d]|=1<<a
        self.rules.extend((k,tuple(ids)) for k in children)

    def complete(self):
        par=self.rep
        rows=self.edges
        n=self.n
        while True:
            before=rows[:]
            below=rows[:]
            for v in range(n):
                if not below[v]:continue
                for j in range(n):
                    if below[j]>>v&1:below[j]|=below[v]
            for i in range(n):
                if below[i]>>i&1:raise Contradiction
            if rows[0]:raise Contradiction
            if rows[1]&~1:
                v=(rows[1]&~1).bit_length()-1
                self.merge(0,v)
                par=self.rep
                continue
            for lo,s in self.minima:
                if below[par[lo]] & rows[par[s]]:raise Contradiction
            m,p,q=par[3:6]
            for i in range(n):
                if i==m or below[m]>>i&1:
                    rows[i]=below[i]
                    # No element of m can be above its last element.
                    if i!=m and below[i]>>p&1:raise Contradiction
                    if i!=m and i!=p and (below[i]>>q&1) and (below[p]>>i&1):
                        raise Contradiction
            if before==rows:break
        self.available=[i for i in range(n) if par[i]==i]
        self.available.sort(key=lambda i: ((i<6),i))

    def start(self,positive):
        env=(self.root,0,0,0,0,0)
        if positive:self.add(0,env)
        else:self.rules=[(0,env)]
        self.complete()
        # For known nonempty sets take a member of least rank.
        self.cut=self.n
        self.introduce_minima()
        # Sets containing all current named points always exist.
        for _ in range(2):
            v=self.fresh()
            self.edges[v]=sum(1<<j for j in range(v) if self.rep[j]==j)

    def introduce_minima(self):
        for i in self.available:
            if 6<=i<self.cut and self.edges[i] and all(z!=i for _,z in self.minima):
                low=self.fresh()
                self.edges[i]|=1<<low
                self.minima.append((low,i))

    def trigger(self):
        for j in range(len(self.rules)-1,-1,-1):
            c,env=self.rules[j]
            count,vs,atoms,kids=self.blocks[c]
            ids=[self.rep[i] for i in env]
            for values in product(self.available,repeat=count):
                if (j,values) in self.done:continue
                for v,t in zip(vs,values):ids[v]=t
                ok=True
                for u,r,v in atoms:
                    if not (ids[u]==ids[v] if r=='=' else self.edges[ids[v]]>>ids[u]&1):
                        ok=False
                        break
                if ok:
                    self.done.add((j,values))
                    return kids,tuple(ids)
        return None

    def branch(self):
        t=State(self.blocks)
        t.n=self.n
        t.cut=self.cut
        t.root=self.root
        t.rep=self.rep[:]
        t.edges=self.edges[:]
        t.rules=self.rules[:]
        t.minima=self.minima[:]
        t.done=self.done.copy()
        return t

    def impossible(self,limit=15):
        try:
            for _ in range(limit):
                self.complete()
                self.introduce_minima()
                result=self.trigger()
                if result is None or self.n>26:return False
                kids,ids=result
                if not kids:return True
                if len(kids)>1:
                    if limit<=2:return False
                    for c in kids:
                        t=self.branch()
                        t.add(c,ids)
                        if not t.impossible((limit-1)//2):return False
                    return True
                self.add(kids[0],ids)
        except Contradiction:
            return True
        return False


def test(code,positive,limit=15):
    t=State(tree(code))
    try:
        t.start(positive)
        return t.impossible(limit)
    except Contradiction:
        return True


if __name__=='__main__':
    stats=[0,0,0]
    with open(sys.argv[2],'w') as dst:
        for code in Path(sys.argv[1]).read_text().splitlines():
            result=1 if test(code,True) else 2 if test(code,False) else 0
            stats[result]+=1
            if not result:print(code,file=dst)
    print('open, excluded, forced',stats)
