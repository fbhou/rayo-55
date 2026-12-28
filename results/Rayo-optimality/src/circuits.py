"""Projection tests for Boolean matrices of length <= 42 on x,a,b,c."""
from diagrams import *
from pathlib import Path


class Circuit:
    """0-based gates. Inputs 0..714 are the atomic diagrams."""
    def __init__(self):
        self.input = {v:i for i,v in enumerate(FOURS.values())}
        self.memo = {}
        self.ops = []
        self.tests = []

    def op(self, sign, args):
        args = tuple(sorted(set(args)))
        if len(args) == 1:
            return args[0]
        key = (sign,args)
        if key not in self.memo:
            self.memo[key] = len(FOURS)+len(self.ops)
            self.ops.append(key)
        return self.memo[key]

    def DNF(self, options):
        """Disjunction of conjunctions of clauses (one mask per OR clause)."""
        def term(clauses):
            return self.op('&',(self.op('|',(self.input[bit] for bit in units(mask)))
                                for mask in clauses))
        return self.op('|', (term(t) for t in options))

    def hit(self, label, max_len, yes, no):
        self.tests.append((label,max_len,self.op('&',yes),self.op('|',no)))

    def export(self,path):
        names = 'xabc'
        atoms = []
        for j in range(1,4):
            for i in range(j):
                for r in (EQ,IN,HAS):
                    name = names[i]+'='+names[j] if r==EQ else (
                        names[i]+'@'+names[j] if r==IN else names[j]+'@'+names[i])
                    ids = [a for a,t in enumerate(FOURS) if t[j*(j-1)//2+i] == r]
                    atoms.append((name,ids))
        with Path(path).open('w',encoding='ascii') as f:
            print(len(FOURS),len(atoms),len(self.ops),len(self.tests),file=f)
            for name,ids in atoms:
                print(name,len(ids),*ids,file=f)
            for sign,args in self.ops:
                print(sign,len(args),*args,file=f)
            for test in self.tests:
                print(*test,file=f)
        print(path, 'nodes',len(self.ops),'edges',sum(len(a) for _,a in self.ops),
              'queries',len(self.tests),flush=True)


def eea(c):
    # A minimal c-obligation suffices. For m >= 3 the lists do
    # not change at all, by bounded deletion/duplication (see proof).
    for i in range(3,6):
        assert exact_eea(ordinal(i)) == exact_eea(ordinal(i+1))
    two = ordinal(2)
    def exists(options):
        return c.DNF(units(v) for v in options)
    e2 = exact_eea(two)
    others = subsume(e for x in V(4) if x != two for e in exact_eea(x))
    e3 = exact_eea(ordinal(3))
    # Positive: true on 2, false on all the other alternatives.
    pos = [v for v in e2 if not any(u&v==u for u in others)]
    c.hit('EEA2',42,[exists(pos)],[exists(others)])
    # Direct AAE test. The actual matrix meets every obligation at 2,
    # but must miss at least one obligation at each alternative.
    neg = [v for v in e3 if not any(u&v==u for u in e2)]
    c.hit('AAE2',42,[c.DNF([e2])],
          [c.DNF([neg])]+[c.DNF([exact_eea(x)]) for x in V(4) if x not in (two,ordinal(3))])


def eaa(c):
    two = ordinal(2)
    others = subsume(v for x in V(4) if x != two for v in exact_eaa(x))
    need = [v for v in exact_eaa(two) if not any(u&v==u for u in others)]
    print('EAA obligations',len(need),'competitors',len(others))
    c.hit('EAA2',42,[c.DNF(units(v) for v in need)],[c.DNF(units(v) for v in others)])
