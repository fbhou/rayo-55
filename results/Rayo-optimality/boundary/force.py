"""Additional positive and negative instances in the optional boundary run."""
from saturation import *
from functools import lru_cache


class Forced(State):
    def __init__(self,b):
        super().__init__(b)
        self.closures=[]
        self.fixed={0:(),1:(0,),2:(0,1)}
        self.against=set()
        self.choices=set()
        self.big=[]

    def ground(self,code,env,vals):
        ls=list(env)
        _,vs,atoms,kids=self.blocks[code]
        for a,b in zip(vs,vals):ls[a]=b
        return [(ls[u],r,ls[v]) for u,r,v in atoms]

    def build(self,contents):
        v=self.fresh()
        self.fixed[v]=tuple(contents)
        self.edges[v]=sum(1<<j for j in set(contents))
        return v

    def start(self,positive,root=3,mode=0):
        self.root=root
        self.mode=mode
        env=(self.root,0,0,0,0)
        if positive:self.add(0,env)
        else:self.rules=[(0,env)]
        self.cut=self.n
        self.complete()
        originals=[root]+list(range(6,self.cut))
        if mode in (1,2):
            # Fixed tiny sets and members of the parameters' singleton and
            # ordered two-step extensions.
            self.build([1])
            self.build([2])
            for u in originals:
                a=self.build([u]);self.build([a])
                if mode==2:self.build([u,a])
        self.complete()
        self.introduce_minima()
        # Two transitive universes containing all values so far
        for _ in range(2):
            q=self.fresh()
            self.edges[q]=(1<<q)-1
            self.big.append(q)
        if mode>=2:
            for i in originals:
                u=self.fresh()
                self.edges[u]=1<<i
                for j in range(u):
                    self.against.add((u,'@',j))
                    if i!=j and self.known(i,'!',j):self.against.add((j,'@',u))

    def complete(self):
        while True:
            super().complete()
            old=self.edges[:]
            eq=self.rep[:]
            for i in self.big:
                a=self.rep[i]
                for j in self.available:
                    if self.edges[a]>>j&1:self.edges[a] |= self.edges[j]
            for v,A in self.fixed.items():
                a=self.rep[v]
                for j in self.available:
                    if self.edges[a]>>j&1:
                        possibilities={self.rep[i] for i in A if not self.known(j,'!',i)}
                        if not possibilities:raise Contradiction
                        if len(possibilities)==1 and j not in possibilities:
                            self.merge(j,next(iter(possibilities)))
            if eq!=self.rep or old!=self.edges:continue
            break
        for a,r,b in self.against:
            if self.known(a,r,b):raise Contradiction
        self.negative=set((self.rep[a],r,self.rep[b]) for a,r,b in self.against)

    def known(self,a,r,b):
        a,b=self.rep[a],self.rep[b]
        if r=='@':return bool(self.edges[b]>>a&1)
        if r=='=':return a==b
        return self.edges[a]>>b&1 or self.edges[b]>>a&1 or (min(a,b)==0 and self.edges[max(a,b)])

    def literals(self,s,env):
        return [(self.rep[env[u]],rel,self.rep[env[v]]) for u,rel,v in self.blocks[s][2]]

    def ruled_out(self,a,r,b):
        if (a,r,b) in self.negative:return True
        if r=='=':
            return self.known(a,'!',b) or (b,r,a) in self.negative
        return a==b or b==0 or self.edges[a]>>b&1

    def status(self,c,ids,foreign=()):
        # -1 impossible, 1 implied, 0 undecided. Only implications and
        # impossibilities are used, shortcuts never choose an unknown atom.
        num,vs,ats,kids=self.blocks[c]
        assigned=not num
        hidden=foreign+tuple(vs)
        for u,r,v in ats:
            if u in hidden or v in hidden:
                assigned=False
                continue
            a,b=ids[u],ids[v]
            if self.ruled_out(a,r,b):return -1
            if not self.known(a,r,b):assigned=False
        for k in kids:
            s=self.status(k,ids,hidden)
            if s==1:return -1
            if s==0:assigned=False
        return int(assigned)

    def unconditional(self,j,c,ids):
        count,vs,ats,kids=self.blocks[c]
        if count:return False
        unknown=[]
        for a,r,b in self.literals(c,ids):
            if self.ruled_out(a,r,b):return False
            if not self.known(a,r,b):unknown.append((a,r,b))
        for k in kids:
            s=self.status(k,ids)
            if s==1:return False
            if s==0:return False
        if len(unknown)==1 and unknown[0] not in self.against:
            self.against.add(unknown[0])
            return True
        return False

    def trigger(self):
        self.available.sort(key=lambda i:(i<6, i not in self.big, i))
        ranked=[]
        for j in reversed(range(len(self.rules))):
            c,env=self.rules[j]
            ids=[self.rep[i] for i in env]
            count,vs,ats,kids=self.blocks[c]
            if self.unconditional(j,c,ids):return 'restart'
            # For each rule take the best match rather than crowding
            # out recent instances with arbitrary new points.
            for values in product(self.available,repeat=count):
                if (j,values) in self.done:continue
                for v,t in zip(vs,values):ids[v]=t
                if any(not self.known(ids[u],r,ids[v]) for u,r,v in ats):continue
                if not kids:raise Contradiction
                statuses=[(y,self.status(y,ids)) for y in kids]
                if any(status==1 for k,status in statuses):
                    self.done.add((j,values));continue
                active=[y for y,s in statuses if s>=0]
                if not active:raise Contradiction
                weight=len(active)*100
                if len(active)<len(kids):weight-=30
                for y in active:
                    _,local,pos,neg=self.blocks[y]
                    weight+=len(local)*3
                    for u,r,v in pos:
                        if u not in local and v not in local and not self.known(ids[u],r,ids[v]):weight-=6
                    for clause in neg:
                        _,ll,pos2,_=self.blocks[clause]
                        for u,r,v in pos2:
                            if u not in local and v not in local and u not in ll and v not in ll:
                                weight+=-4 if self.known(ids[u],r,ids[v]) else 4
                ranked.append((weight,-j,values,active,tuple(ids)))
                if not count:break
        if not ranked:return None
        weight,mj,values,active,ids=min(ranked)
        self.done.add((-mj,values))
        return active,ids

    def branch(self):
        from copy import copy
        new=copy(self)
        for a in ('rep','edges','rules','minima','done','against'):
            setattr(new,a,getattr(self,a).copy())
        return new

    def impossible(self,limit=16):
        try:
            for step in range(limit):
                self.complete()
                if self.n>27:return False
                self.introduce_minima()
                todo=self.trigger()
                if todo is None:return False
                if todo=='restart':continue
                kids,ids=todo
                if len(kids)>1:
                    if limit<=2:return False
                    for k in kids:
                        c=self.branch()
                        c.add(k,ids)
                        if not c.impossible((limit-1)//2):return False
                    return True
                self.add(kids[0],ids)
        except Contradiction:
            return True
        return False


def solve(s,phase=0):
    b=tree(s)
    for root,positive in [(3,True),(2,False),(3,False),(1,False),(0,False)]:
        try:
            t=Forced(b)
            t.start(positive,root,phase)
            if t.impossible(12):return True
        except Contradiction:return True
    return False


if __name__=='__main__':
    p=Path(sys.argv[1])
    from time import perf_counter
    start=perf_counter()
    n=0
    with open(sys.argv[2],'w') as out:
        for i,s in enumerate(p.read_text().splitlines()):
            if not solve(s,int(sys.argv[3])):
                print(s,file=out)
                n+=1
            if i%100==99:
                print(i+1,n,round(perf_counter()-start,2),flush=True)
    print('total',i+1,n,round(perf_counter()-start,2))
