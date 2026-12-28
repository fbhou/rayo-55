"""Display bundled exception records or summarize a compressed stream.

This reader is for human inspection only. It does not establish semantic
validity. That is done in the Lean modules.
"""
from pathlib import Path
from collections import Counter
from functools import lru_cache
import argparse
import re

ROOT = Path(__file__).resolve().parents[1]

class Reader:
    def __init__(self,data):
        self.s=data
        self.p=0
    def byte(self):
        b=self.s[self.p]-33
        self.p+=1
        if not 0<=b<94:raise ValueError('invalid digit')
        return b
    def word(self):
        a=self.byte()
        if a!=93:return a
        a=0
        for _ in range(6):a=64*a+self.byte()
        return a
    def names(self):
        return [self.byte() for _ in range(self.byte())]
    def tree(self,env=('x',),depth=0):
        if depth>=16:raise ValueError('nesting outside the reader limit')
        n,a,k=self.byte(),self.byte(),self.byte()
        vs=['abcdefghijklmno'[len(env)-1+j] for j in range(n)]
        scope=tuple(reversed(vs))+tuple(env)
        terms=[]
        for _ in range(a):
            i,j,e=self.byte(),self.byte(),self.byte()
            if e>1:raise ValueError('bad atom')
            terms.append(scope[i]+('∈' if not e else '=')+scope[j])
        terms+=['¬('+self.tree(scope,depth+1)+')' for _ in range(k)]
        return (('∃ '+' '.join(vs)+', ') if vs else '')+' ∧ '.join(terms)
    def sample(self):
        mode,n,i=self.byte(),self.byte(),self.byte()
        return ('ordinal' if mode==0 else 'HF')+f'({i}) [basis size {n}]'
    def tape(self,limit):
        op=self.byte()
        if op==1:desc='Refute on all ordinals at least 2'
        elif op==2:desc='Prove on all ordinals at least 2'
        elif op==3:desc=f'Refute on 2 and above, tail starts at {2+self.byte()}'
        elif op==4:desc='Two solutions at '+self.sample()+' and '+self.sample()
        elif op==5:desc='One non-target solution at '+self.sample()
        elif op==6:desc='Prove on all ordinals at least 3'
        elif op==7:desc=f'Refute on 3 and above, tail starts at {3+self.byte()}'
        else:raise ValueError('invalid proof header')
        lines=[desc]
        args={
            0:('contradiction',''),1:('instantiate','in'),
            2:('split equality','ii'),3:('split membership','ii'),
            4:('split empty','i'),5:('split 0, 1, or a chain','i'),
            6:('finite alternatives','iin'),7:('choose a minimal member','i'),
            8:('limit closure',''),9:('upper set',''),10:('private marker',''),
            11:('finite set','w'),12:('direct members and unions','ww')}
        read={'i':self.byte,'n':self.names,'w':self.word}
        count=0
        while self.p<len(self.s):
            label,fields=args[self.byte()]
            values=[str(read[c]()) for c in fields]
            if count<limit:lines.append(('  '+label+' '+' '.join(values)).rstrip())
            count+=1
        if count>limit:lines.append(f'  ... {count-limit} more instructions')
        return lines
    def end(self):
        if self.p!=len(self.s):raise ValueError('trailing bytes')

@lru_cache(None)
def refs(edge):
    items=sorted((ROOT/('EdgeProofs' if edge else 'Proofs')).glob(
        'Cases?.lean' if edge else 'Refs?.lean'))
    entries=[]
    for p in items:
        line=next(x for x in p.read_text(encoding='utf8').splitlines() if x.startswith('def refs'))
        entries.extend(f'{p.relative_to(ROOT).as_posix()}  {r}' for r in
                       re.findall(r'\b[RE]\d+\b',line))
    return entries+(refs(False) if edge else [])

def folder(edge):return ROOT/('evidence55' if edge else 'evidence')
@lru_cache(None)
def data_for(edge):
    base=folder(edge)
    return ((base/'exceptions.dat').read_bytes().splitlines(), (base/'solutions.dat').read_bytes().splitlines())

def display(edge,n,limit=20):
    cases,answers=data_for(edge)
    if n<0 or n>=len(cases):raise ValueError(f'case index must be between 0 and {len(cases)-1}')
    r=Reader(cases[n])
    lines=[f'Budget {55 if edge else 54}, exception {n}',r.tree()]
    r.end()
    q=Reader(answers[n])
    tag=q.byte()
    if edge and tag==0:lines+=['Component or unmarked-member transfer']
    elif tag==int(edge):lines+=q.tape(limit)
    elif tag==int(edge)+1:
        positive=q.byte()==1
        moves=q.names() if edge else []
        lines.append('Signed matrix comparison, requested truth '+str(positive))
        if moves:lines.append('  Rearrangements '+str(moves))
        lines.append('  Comparison formula  '+q.tree())
        lines+=q.tape(limit)
    elif not edge and tag==3:
        decl=next(s for s in (ROOT/'Proofs'/'Hand.lean').read_text(encoding='utf8').splitlines()
                  if s.startswith('def hand :'))
        index=re.findall(r'\bm(\d+)\b',decl)[q.word()]
        lines+=['Direct proof in Proofs/Hand.lean  avoid'+index]
    elif edge and tag==3:
        j=q.word()
        lines+=['EdgeProofs/Standards.lean  standard'+str(j if j<224 else j+76),
                '  Rearrangements '+str(q.names())]
    elif tag==(4 if edge else 2):
        j=q.word()
        lines+=[refs(edge)[j]]
        if edge:lines.append('  Rearrangements '+str(q.names()))
    else:raise ValueError('unknown record type')
    q.end()
    return '\n'.join(lines)

def stats(edge):
    base=folder(edge)
    ex,answers=data_for(edge)
    if len(ex)!=len(answers):raise ValueError('exception count mismatch')
    seen=0
    total=Counter()
    start=0
    regions=(base/'regions.tsv').read_text().splitlines()
    for line in regions:
        key,lo,hi,n,unique=line.split()
        if int(lo)!=start or int(hi)<start:raise ValueError('noncontiguous region')
        start=int(hi)
        d=(base/(key+'.dict')).read_bytes().splitlines()
        seq=(base/(key+'.idx')).read_bytes()
        if len(d)!=int(unique):raise ValueError('dictionary size')
        pos=0
        count=Counter()
        while pos<len(seq):
            k=seq[pos]-33;pos+=1
            if k==93:
                k=(seq[pos]-33)*8836+(seq[pos+1]-33)*94+(seq[pos+2]-33);pos+=3
            if k<0 or k>=len(d):raise ValueError('dictionary index')
            count[k]+=1
            if d[k][0]==33:
                ref=Reader(d[k][1:])
                if ref.word()!=seen:raise ValueError('exception order')
                ref.end()
                seen+=1
        if sum(count.values())!=int(n):raise ValueError('region size')
        for k,v in count.items():total[d[k][0]-33]+=v
    if seen!=len(ex):raise ValueError('exception records missing')
    for i in range(seen):display(edge,i,limit=0)
    print(f'{55 if edge else 54} symbols, {len(regions)} regions, {start} batches, '
          f'{sum(total.values()):,} candidates, {seen:,} exceptions')
    print('  main record headers',sorted(total.items()))
    print('  exception classes',sorted(Counter(r[0]-33 for r in answers).items()))
    print('  Every exception is referenced once, in order.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('budget',nargs='?',type=int,choices=[54,55])
    p.add_argument('index',nargs='?',type=int)
    p.add_argument('--limit',type=int,default=20)
    a=p.parse_args()
    if a.index is not None:print(display(a.budget==55,a.index,a.limit))
    elif a.budget:stats(a.budget==55)
    else:
        for e in [False,True]:stats(e)
