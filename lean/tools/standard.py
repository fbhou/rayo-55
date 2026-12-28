"""Build Lean matrix literals and direct links to the older boundary theorems."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check import OLD,ROOT
sys.path.insert(0,str(OLD/'boundary'))
from forms import fixed

def specs():
    p=OLD/'boundary'
    for i,s in enumerate((p/'forms.txt').read_text().splitlines()):yield i,s
    for i,s in enumerate((p/'six.txt').read_text().splitlines()):yield 300+i,fixed(s)

def parse(line):
    w,s=line.split()
    def read(i):
        if s[i] not in '&|':
            neg=s[i]=='-'
            i+=int(neg)
            return ('atom',neg,'xabcd'.index(s[i]),s[i+1],'xabcd'.index(s[i+2])),i+3
        op=s[i]
        children=[]
        i+=2
        while True:
            child,i=read(i);children.append(child)
            if s[i]==')':break
            i+=1
        return (op,children),i+1
    term,n=read(0)
    assert n==len(s)
    return w,term

def lean(t):
    if t[0]=='atom':
        _,neg,i,op,j=t
        lit='.atom ⟨%d,%d,%s⟩'%(4-i,4-j,'true' if op=='=' else 'false')
        return '.neg ('+lit+')' if neg else lit
    s=lean(t[1][-1])
    for left in reversed(t[1][:-1]):
        s=('.conj' if t[0]=='&' else 'Edge.disj')+' ('+lean(left)+') ('+s+')'
    return s

def main():
    lines=['''import Rayo.Edge.Reference

namespace Rayo.BoundaryProofs
open Rayo Rayo55 Rayo55.Boundary
universe u
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
''']
    ids=[]
    for n,line in specs():
        w,t=parse(line)
        qs=','.join('true' if x=='E' else 'false' for x in w)
        ids.append(n)
        lines.append(f"""def standard{n} : Matrix := ⟨[{qs}],{lean(t)}⟩

theorem standard{n}_ok {{S : Type u}} [Frame S] [Extra S] :
    Larger (S := S) standard{n}.holds := by
  change Larger (fun x : S => standard{n}.holds x)
  simpa only [standard{n}, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T{n} (S := S))
""")
    lines+=['def standards : List Matrix := ['+','.join(f'standard{i}' for i in ids)+']',
            'theorem standards_ok {S : Type u} [Frame S] [Extra S] : Edge.Standards S standards := by',
            '  unfold Edge.Standards standards']
    lines+=['  refine List.forall_mem_cons.mpr ⟨standard%d_ok,?_⟩'%i for i in ids]
    lines+=['  simp','','end Rayo.BoundaryProofs','']
    (ROOT/'EdgeProofs'/'Standards.lean').write_text('\n'.join(lines),encoding='utf8')
if __name__=='__main__':main()
