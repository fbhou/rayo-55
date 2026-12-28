"""Run the Rayo threshold calculation. Python 3.9+, C++17. No downloads."""
import argparse
from collections import Counter
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
SRC = ROOT / 'src'
sys.dont_write_bytecode = True
sys.path.insert(0, str(SRC))
from inspect_cases import render_catalogue, decode
from level_filter import keep
from audit import raw_count
from leanlink import check_lean


def check(condition, why):
    if not condition:
        raise RuntimeError(why)


def check_formula():
    s = (ROOT / 'upper55.txt').read_text(encoding='utf8').strip()
    statistics = Counter()

    def read(i):
        if s[i] == '∃':
            check(s[i+1] in 'xab' and s[i+2]=='(', 'quantifier')
            statistics['quantifier'] += 1
            v, end, length, body = read(i+3)
            check(s[end]==')', 'quantifier close')
            return v-{s[i+1]},end+1,length+4,f'(∃ {s[i+1]}, {body})'
        if s.startswith('(¬',i):
            statistics['negation'] += 1
            v,end,length,body = read(i+2)
            check(s[end]==')', 'negation close')
            return v,end+1,length+3,'(¬'+body+')'
        if s[i]=='(':
            statistics['conjunction'] += 1
            v,j,l,first = read(i+1)
            check(s[j]=='∧', 'conjunction')
            u,end,k,second = read(j+1)
            check(s[end]==')', 'conjunction close')
            return v|u,end+1,l+k+3,'('+first+' ∧ '+second+')'
        check(s[i] in 'xab' and s[i+1] in '∈=' and s[i+2] in 'xab', 'bad atom')
        statistics['atom'] += 1
        return {s[i],s[i+2]},i+3,3,s[i]+(' ∈ᵥ ' if s[i+1]=='∈' else ' = ')+s[i+2]

    parsed=read(0)
    check(parsed[:3]==({'x'},55,55) and len(s)==55, 'upper bound formula')
    check(statistics==dict(atom=5,conjunction=4,quantifier=4,negation=4),'upper count')
    print('Upper bound: 55 symbols, free variable x', flush=True)
    return parsed[3]


def cases():
    # Derive, rather than hard-code, the costs left by the mathematical lemmas.
    for q in range(4,6):
        for k in range(q,6):
            for r in range(1,1+(57-4*q-6*k)//3):
                yield q,k,r


def manual():
    rows = [line.split() for line in (ROOT/'manual.tsv').read_text(encoding='ascii').splitlines()]
    check([l for l,_ in rows]==[t+str(i) for t,n in [('L',24),('B',83)] for i in range(n)],
          'unmatched cases in the manual section')
    for label,code in rows:
        terms,_=decode(code)
        q=sum(len(vs) for vs,_ in terms)
        k=sum(len(atoms) for _,atoms in terms)
        check((q,k,len(terms)-1)==(4,5,2 if label.startswith('L') else 3), label)
    check(render_catalogue(rows)==(ROOT/'CATALOGUE.md').read_text(encoding='utf8'),
          'catalogue not consistent with case codes')
    return rows


def run_all(work, args):
    check(__debug__, 'run with Python assertions enabled')
    upper=check_formula()
    rows=manual()
    moves=[line.split() for line in (ROOT/'move.tsv').read_text(encoding='ascii').splitlines()]
    check([l for l,_ in moves]==['M'+str(i) for i in range(108)],'missing transport cases')
    check_lean(ROOT,rows+moves,upper)
    expected = Counter(code for _,code in rows)
    print('Statements in Manual.lean matched the primitive formula and 215 case codes.',flush=True)
    compiler = shutil.which(os.environ.get('CXX','g++'))
    check(compiler, 'g++ not found. Set CXX to a C++17 compiler executable.')
    env=os.environ.copy()
    env.update(TMP=str(work),TEMP=str(work),TMPDIR=str(work),PYTHONUTF8='1',PYTHONDONTWRITEBYTECODE='1')
    print('Work directory:', work, flush=True)
    suffix='.exe' if os.name=='nt' else ''

    def exe(name):
        return work/(name+suffix)

    def run(argv, expect=0, quiet=False):
        result=subprocess.run(list(map(str,argv)),cwd=work,env=env,encoding='utf8',
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if not quiet or result.returncode!=expect:
            print(result.stdout,end='',flush=True)
        check(result.returncode==expect, f'{argv[0]} exited with {result.returncode}')
        return result.stdout.strip()

    def build(*names):
        for name in names:
            print('Compiling',name,flush=True)
            run([compiler,'-std=c++17','-O3',SRC/(name+'.cpp'),'-o',exe(name)])

    if args.lean:
        lean=shutil.which(args.lean)
        check(lean, 'Pass the path to a Lean 4 executable with --lean.')
        labels=['literal_upper']+[l for l,_ in rows+moves]
        audit=(ROOT/'Manual.lean').read_text(encoding='utf8')
        audit+='\n'+'\n'.join('#print axioms Rayo55.'+t for t in labels)+'\n'
        leanfile=work/'Check.lean'
        leanfile.write_text(audit,encoding='utf8')
        axioms=run([lean,'-DwarningAsError=true',leanfile],quiet=True).splitlines()
        check(len(axioms)==len(labels),'Lean did not report every declaration')
        for decl,line in zip(labels,axioms):
            check(line.startswith("'Rayo55."+decl+"' depends on axioms: [") and line.endswith(']'),
                  'Unexpected Lean output '+line)
            check(set(line.split('[')[1][:-1].split(', '))<={'propext','Classical.choice','Quot.sound'},
                  'Additional axiom: '+line)
        print('Lean checked the upper bound and all 215 terminal cases.',flush=True)
    else:
        print('Lean compilation skipped. Pass --lean <executable> for this additional check.',flush=True)
    build('matrix','sparse','reason','replay')
    if not args.quick:
        build('matrix_audit','graph_audit')
        run([sys.executable,'-B',SRC/'audit.py'])
    # Negative controls. The sparse proof search must leave both
    # working 55-symbol names of 2 unresolved.
    controls = ('0:/01:/11:2@0/20:1=2/22:3@11@44@0\n'
                '2:1@21@02@0/02:3@44@0/10:1=3\n')
    (work/'controls.txt').write_text(controls,encoding='ascii')
    run([exe('reason'),'controls.txt','control-rest.txt'], quiet=True)
    check((work/'control-rest.txt').read_text(encoding='ascii')==controls,'55-symbol control failed')
    # A purported contradiction merely from the fact that m has a
    # member must be rejected by the independent checker.
    (work/'nonempty.txt').write_text('1:1@0\n',encoding='ascii')
    (work/'invalid.cert').write_bytes(struct.pack('=III',2,101,112))
    rejected=run([exe('replay'),'nonempty.txt','invalid.cert','unused.txt'],expect=1,quiet=True)
    check('unsupported contradiction' in rejected,'replay negative control failed')
    print('Boundary and invalid-certificate controls passed.',flush=True)

    run([sys.executable,'-B',SRC/'three.py'])
    for data,mode,labels,expected_count in (
        ('onechange.in','plain',['EEA2','AAE2','EAA2'],98173067),
        ('nested.in','nested',[p+str(i) for i in range(2,7) for p in ('EAE','AEA')],9139024)
    ):
        report=run([exe('matrix'),data,mode])
        for label in labels:
            check(label+' 0' in report.splitlines(),label+' not excluded')
        check(f'Matrices tested {expected_count}, survivors 0' in report,'unexpected number of matrices')
        if not args.quick:
            run([exe('matrix_audit'),data,mode])

    pending=Counter()
    reductions=Counter()
    matched_moves=Counter()
    counted=verified=0
    summary=[]
    for q,k,r in cases():
        name=f'{q}{k}{r}'
        strings,proof,tail,other=[work/(name+ext) for ext in ('.txt','.cert','.left','.replay')]
        line=run([exe('sparse'),q,k,r,strings])
        data=list(map(int,line.split()))
        check(data[0]==int(name) and data[1]==raw_count(1,q,k,r), 'scope count mismatch '+name)
        n=data[-1]
        if not args.quick:
            run([exe('graph_audit'),q,k,r,strings])
        line=run([exe('reason'),strings,tail,proof])
        s=line.split(' left ')[0].rsplit(' ',1)[-1]
        check(int(s)==n,'wrong number of proof records')
        report=run([exe('replay'),strings,proof,other])
        check(other.read_bytes()==tail.read_bytes(),'replay left a different list')
        raw=other.read_text(encoding='ascii').splitlines()
        check(report==f'Verified {n-len(raw)} certificates, left {len(raw)}','replay count')
        symbolic=0
        for code in raw:
            rule=keep(code)
            if rule:
                reductions[rule]+=1
                matched_moves[code]+=1
                symbolic+=1
            else:
                pending[code]+=1
        counted+=n
        verified+=n-len(raw)
        summary.append((q,k,r,data[1],n,n-len(raw),symbolic,len(raw)-symbolic))
        if not args.keep:
            for path in (strings,proof,tail,other):
                path.unlink()
    check(reductions=={'equality':60,'monotone':48}, 'symbolic count changed')
    check(matched_moves==Counter(code for _,code in moves),'unmatched transport list')
    check(pending==expected, 'unmatched manual cases: '+str(pending-expected)+' / '+str(expected-pending))
    check((counted,verified)==(4338504,4338289),'sparse count changed')
    print('q k r raw kept replayed symbolic manual')
    for row in summary:
        print(*row)
    print('Sparse formulas:',counted,'certificates:',verified,
          'symbolic:',sum(reductions.values()),'matched to written proofs:',sum(pending.values()))
    print('All computational checks passed. See the accompanying mathematical arguments.')


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--quick',action='store_true',help='omit only secondary enumerations and diagram probes')
    ap.add_argument('--keep',action='store_true',help='keep generated sources of cases and proof traces')
    ap.add_argument('--lean',metavar='EXE',help='also check Manual.lean with the specified Lean 4 compiler')
    args=ap.parse_args()
    start=time.perf_counter()
    if args.keep:
        work=Path(tempfile.mkdtemp(prefix='proof-run-',dir=ROOT))
        run_all(work,args)
    else:
        with tempfile.TemporaryDirectory(prefix='proof-run-',dir=ROOT) as directory:
            work=Path(directory)
            check(work.resolve().parent==ROOT and work.name.startswith('proof-run-'),'unexpected working path')
            run_all(work,args)
    print('Elapsed seconds:',round(time.perf_counter()-start,2))
