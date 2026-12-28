"""Build the portable evidence and the Lean declarations that check it."""
from collections import Counter
from pathlib import Path
import argparse
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check import ROOT, OUT

OPEN = """open Rayo55 Rayo Rayo.Checker Rayo.Checker.Tape
universe u
namespace Rayo.Proofs
"""

def enc(i):
    if i<93:return bytes([i+33])
    if i>=94**3:raise ValueError('dictionary too large')
    return bytes([126,i//8836+33,(i//94)%94+33,i%94+33])

def main(folder='cases'):
    base=OUT/folder
    edge=folder=='edge'
    evidence=ROOT/('evidence55' if edge else 'evidence')
    proofs=ROOT/('EdgeProofs' if edge else 'Proofs')
    def variant(s):
        if not edge:return s
        return (s.replace('import Rayo.Checker.Packed','import Rayo.Edge.Survey')
                 .replace('import Proofs.','import EdgeProofs.').replace('Rayo.Proofs','Rayo.BoundaryProofs')
                 .replace('Rayo.Checker.Tape','Rayo.Edge').replace('  blocks (','  Tape.blocks (')
                 .replace('../evidence/','../evidence55/').replace('AllAvoid','AllLarger')
                 .replace('lower_of_exceptions','tested_of_exceptions')
                 .replace('Lower S 54 :=','Edge.Tested S Edge.all.flatten :=')
                 .replace('Rules.lower_of_tested ((enumeration h).all (by native_decide))',
                          '(enumeration h).total (by native_decide)'))
    evidence.mkdir(exist_ok=True)
    proofs.mkdir(exist_ok=True)
    data=(base/'gaps.dat').read_bytes()
    (evidence/'exceptions.dat').write_bytes(data)
    (proofs/'Gaps.lean').write_text(
        variant('import Rayo.Checker.Packed\n'+OPEN+'''
def exceptions : Array Block :=
  blocks (include_str "../evidence/exceptions.dat")

end Rayo.Proofs
'''),encoding='utf8')
    meta=[x.split() for x in (base/'pack.log').read_text().splitlines()]
    bounds=[0]
    total=0
    for i,r in enumerate(meta):
        if i>bounds[-1] and (total+int(r[1])>720000 or i-bounds[-1]>=22):
            bounds.append(i)
            total=0
        total+=int(r[1])
    bounds.append(len(meta))
    files=[]
    rows=[]
    for k,(a,b) in enumerate(zip(bounds,bounds[1:])):
        name='Run%03d'%k
        files.append(name)
        freq=Counter()
        for line in meta[a:b]:
            raw=(base/(line[0]+'.tape')).read_bytes().splitlines()
            if len(raw)!=int(line[1]):raise ValueError(line[0])
            freq.update(raw)
        table=sorted(freq,key=lambda x:(-freq[x],x))
        keys={x:enc(i) for i,x in enumerate(table)}
        (evidence/(name+'.dict')).write_bytes(b'\n'.join(table))
        with (evidence/(name+'.idx')).open('wb') as st:
            for line in meta[a:b]:
                st.writelines(keys[x] for x in (base/(line[0]+'.tape')).read_bytes().splitlines())
        src=f'''import Proofs.Gaps
{OPEN}
theorem {name} {{S : Type u}} [Frame S] [Images S] [Unions S]
    (h : AllAvoid S exceptions) : Done S {a} {b} :=
  packed_ok (d := include_str "../evidence/{name}.dict")
    (t := include_str "../evidence/{name}.idx") h (by native_decide)

end Rayo.Proofs
'''
        (proofs/(name+'.lean')).write_text(variant(src),encoding='utf8')
        rows.append((name,a,b,sum(freq.values()),len(table)))
    def join(xs):
        if len(xs)==1:return '('+xs[0]+' h)'
        m=len(xs)//2
        return '(.join '+join(xs[:m])+'\n    '+join(xs[m:])+')'
    out=''.join('import Proofs.'+s+'\n' for s in files)+'\n'+OPEN+f'''
theorem enumeration {{S : Type u}} [Frame S] [Images S] [Unions S]
    (h : AllAvoid S exceptions) : Done S 0 {len(meta)} :=
  {join(files)}

theorem lower_of_exceptions {{S : Type u}} [Frame S] [Images S] [Unions S]
    (h : AllAvoid S exceptions) : Lower S 54 :=
  Rules.lower_of_tested ((enumeration h).all (by native_decide))

end Rayo.Proofs
'''
    if not edge:
        out=out.replace('theorem lower_of_exceptions',f'theorem covered_count : jobs.length ≤ {len(meta)} := by native_decide\n\ntheorem lower_of_exceptions')
        out=out.replace('((enumeration h).all (by native_decide))','((enumeration h).all covered_count)')
    (proofs/'Coverage.lean').write_text(variant(out),encoding='utf8')
    (evidence/'regions.tsv').write_text(''.join('\t'.join(map(str,r))+'\n' for r in rows),encoding='ascii')
    print('regions',len(rows),'bytes',sum(p.stat().st_size for p in evidence.iterdir()),
          'gaps',len(data.splitlines()),'candidates',sum(x[3] for x in rows))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--folder',default='cases')
    main(**vars(p.parse_args()))
