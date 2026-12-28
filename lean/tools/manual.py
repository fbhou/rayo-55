"""Generate proof terms linking exact exception trees to Manual.lean."""
from itertools import permutations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check import OLD,ROOT,OUT
sys.path.insert(0,str(OLD/'src'))
from inspect_cases import decode

def tree(s,new=False):
    ts,kids=decode(s)
    def sub(i):
        vs,atoms=ts[i]
        binds=['xabcde'.index(x) for x in vs]
        return (list(reversed(binds)) if new else binds,atoms,[sub(j) for j in kids[i]])
    return sub(0)
def renameEdge(edge,f):
    a,r,b=edge
    return f[a],r,f[b]
def sortEdge(e):
    a,r,b=e
    return (b,r,a) if r=='=' and a>b else e
def canon(t,names=None):
    if names is None:names={0:0}
    vs,atoms,cs=t
    def apply(p):
        f=names|{k:len(names)+i for i,k in enumerate(p)}
        return (len(vs),tuple(sorted(sortEdge(renameEdge(a,f)) for a in atoms)),
            tuple(sorted(canon(c,f) for c in cs)))
    return min(apply(p) for p in permutations(vs))

def match(x,y,names):
    vs,ats,cs=x
    ws,bts,ds=y
    if (len(vs),len(ats),len(cs))!=(len(ws),len(bts),len(ds)):return None
    for p in permutations(ws):
        f=names|dict(zip(vs,p))
        if sorted(sortEdge(renameEdge(a,f)) for a in ats)!=sorted(map(sortEdge,bts)):continue
        for kids in permutations(ds):
            es=[match(c,d,f) for c,d in zip(cs,kids)]
            if all(es):
                for e in es:f.update(e)
                return f
    return None

def name(x):return 'x' if not x else f'v{x}'
def syntax(t,names):
    vs,ats,cs=t
    nv=names|{j:name(j) for j in vs}
    atoms=[nv[u]+(' ∈ᵥ ' if r=='@' else ' = ')+nv[v] for u,r,v in ats]
    atoms+=['¬('+syntax(c,nv)+')' for c in cs]
    return (('∃ '+' '.join(map(name,vs))+', ') if vs else '')+' ∧ '.join(atoms)
def expr(t,env):
    vs,ats,cs=t
    local=list(reversed(vs))+env
    aa=','.join('⟨%d,%d,%s⟩'%(local.index(u),local.index(v),'true' if op=='=' else 'false') for u,op,v in ats)
    cc=','.join(expr(c,local) for c in cs)
    return f'.mk {len(vs)} [{aa}] [{cc}]'
def proof(x,y,names,indent='  ',depth=0):
    f=match(x,y,names)
    if not f:raise ValueError((x,y,names))
    rev={v:k for k,v in f.items()}
    vs,ats,cs=x
    ws,bts,ds=y
    tag='h'+str(depth)
    out=['rintro ⟨'+','.join([name(j) for j in vs]+[tag])+'⟩' if vs else 'intro '+tag]
    if ws:out+=['refine ⟨'+','.join([name(rev[j]) for j in ws]+['?_'])+'⟩']
    def get(i):return tag+'.2'*i+('.1' if i+1<len(ats)+len(cs) else '')
    # Generate witness names in each direction uniformly by using the
    # goal's binders for new witnesses, including shadow-free local slots.
    new=[renameEdge(a,f) for a in ats]
    items=[]
    for b in bts:
        j=next(i for i,a in enumerate(new) if sortEdge(a)==sortEdge(b))
        items.append(get(j)+('' if new[j]==b else '.symm'))
    items+=['?_']*len(ds)
    if len(items)>1:out+=['refine ⟨'+','.join(items)+'⟩']
    elif items[0]!='?_':out+=['exact '+items[0]]
    result=[indent+x for x in out]
    for d in ds:
        j=next(i for i,c in enumerate(cs) if match(c,d,f))
        result.append(indent+('· ' if len(ds)>1 else '')+'refine mt ?_ '+get(len(ats)+j))
        result+=proof(d,cs[j],rev,indent+('  ' if len(ds)>1 else ''),depth+1)
    return result

def main():
    evidence=ROOT/'evidence'
    cases=(OUT/'cases'/'gaps.txt').read_text().splitlines()
    old={}
    for table in ['manual','move']:
        for line in (OLD/(table+'.tsv')).read_text().splitlines():
            label,s=line.split()
            t=tree(s)
            old[canon(t)]=(label,t)
    lines=['''import Rayo.Checker.Lookup
open Rayo55 Rayo55.Frame Rayo
namespace Rayo.Proofs
universe u
variable {S : Type u} [Frame S]
local infix:50 " ∈ᵥ " => Frame.mem

theorem equiv {P Q : S → Prop} (h : Avoids P) (e : ∀ x, P x ↔ Q x) : Avoids Q :=
  (congrArg Avoids (funext fun _ => propext (e _))).mp h

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
''']
    done=[]
    for i,s in enumerate(cases):
        t=tree(s,True)
        if sum(len(p[0]) for p in decode(s)[0])!=4:continue
        lines.extend([f'-- Case {i}',f'def m{i} : Block := {expr(t,[0])}',
            f'theorem avoid{i} : Avoids (S := S) m{i}.holds := by',
            f'  rw [← Block.form_holds]',f'  simp only [m{i},Block.form,List.map_cons,List.map_nil,List.nil_append,List.cons_append, Form.bigAnd, Form.many]',f'  change Avoids (fun x : S => {syntax(t,{0:"x"})})'])
        match0=old.get(canon(t))
        if match0:
            label,a=match0
            lines.extend([f'  apply equiv (Rayo55.{label} (S := S))','  intro x','  constructor','  · next =>'])
            lines.extend(proof(a,t,{0:0},'    '))
            lines+=['  · next =>']
            lines.extend(proof(t,a,{0:0},'    '))
        else:
            if s!='3:1@2/01:3@4/10:2@03@1/20:4@0':raise ValueError(s)
            lines+=['  apply never','  rintro n ⟨c,b,a,ab,h⟩',
             '  have step (d : S) (cd : c ∈ᵥ d) : b ∈ᵥ num (n+2) ∧ c ∈ᵥ a ∧ ¬d ∈ᵥ num (n+2) :=',
             '    Classical.byContradiction fun hn => h ⟨d,cd,hn⟩',
             '  obtain ⟨bx,ca,_⟩ := step (sing c) (self_s c)',
             '  exact (step a ca).2.2 (transitive _ ab bx)']
        done.append(i)
        lines+=['']
    lines.append('def hand : List Block := ['+','.join(f'm{i}' for i in done)+']')
    lines.append('theorem hand_checked : ∀ b ∈ hand, Avoids (S := S) b.holds := by')
    lines.append('  unfold hand')
    for i in done:lines.append(f'  refine List.forall_mem_cons.mpr ⟨avoid{i},?_⟩')
    lines+=['  simp','','end Rayo.Proofs','']
    (ROOT/'Proofs'/'Hand.lean').write_text('\n'.join(lines).replace('· next =>','·'),encoding='utf8')
    print('Manual terminal declarations',len(done))
if __name__=='__main__':main()
