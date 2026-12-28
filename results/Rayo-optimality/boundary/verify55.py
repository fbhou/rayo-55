"""Extra calculation at *exactly* length 55. Run the primary proof first."""
import argparse
import collections
import concurrent.futures
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from itertools import permutations

sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parent
SRC=ROOT.parent/'src'
sys.path.insert(0,str(SRC))
from audit import raw_count
from forms import canonical, fixed, header
from shorten import flatten, reduction
from saturation import tree, test
from force import solve as more


def check(ok,reason):
    if not ok:raise RuntimeError(reason)


def three_named(s):
    # EEEA: if not every element of x was named, a type can be copied
    # into x without changing the one-round universal conditions.
    blocks=tree(s)
    t,p=flatten(blocks)
    if p!=[(1,1),(1,2),(1,3),(0,4)]:return False
    def value(i):
        _,_,atoms,kids=blocks[i]
        return all((members[v[j]]>>v[k]&1) if r=='@' else v[k]==v[j]
                   for k,r,j in atoms) and all(not value(h) for h in kids)
    for perm in permutations(range(3)):
        for d in range(20):
            # 0..3 are the named points; the remaining 16 cases are
            # fresh sets containing a chosen subset of those points.
            v=(3,)+perm+(min(d,4),)
            members=(0,1,3,7,max(0,d-4))
            if not value(0):break
        else:return False
    return True


def lean_cases(compiler,work,env):
    five=(ROOT/'forms.txt').read_text(encoding='ascii').splitlines()
    six=(ROOT/'six.txt').read_text(encoding='ascii').splitlines()
    ids={i:v for i,v in enumerate(five)}
    ids.update({300+i:fixed(s) for i,s in enumerate(six)})
    corrections=(ROOT/'corrections.txt').read_text(encoding='ascii').splitlines()
    ids.update({400+i:v for i,v in enumerate(corrections)})
    five.extend(corrections)
    check(len(ids)==322 and len(set(five))==len(five),'incomplete case catalogue')
    doc=(ROOT/'Boundary.lean').read_text(encoding='utf8')
    doc+='\n'+(ROOT/'Corrections.lean').read_text(encoding='utf8').removeprefix('import Boundary')
    actual=[l for l in doc.splitlines() if l.startswith('theorem T')]
    expected=[header('T'+str(i),line) for i,line in ids.items()]
    check([l.replace(' [Extra S] : Larger',' : Larger') for l in actual]==expected,
          'Lean formula mismatch')
    if compiler:
        # Lean module resolution is deliberately local. No Lake targets
        # or external packages are needed for either source file.
        path=shutil.which(compiler)
        check(path,'Lean compiler not found')
        cmd=[path,'-DwarningAsError=true']
        merged=(ROOT.parent/'Manual.lean').read_text(encoding='utf8')+'\n'+doc.removeprefix('import Manual')
        tags=['Rayo55.Boundary.T'+str(i) for i in ids]
        merged+='\n'+'\n'.join('#print axioms '+name for name in tags)+'\n'
        path=work/'Extra.lean'
        path.write_text(merged,encoding='utf8')
        r=subprocess.run(cmd+[path],env=env,cwd=work,encoding='utf8',stdout=subprocess.PIPE)
        if r.returncode:print(r.stdout,flush=True)
        report=r.stdout.splitlines()
        check(r.returncode==0 and len(report)==len(tags),'Lean check failed')
        for name,line in zip(tags,report):
            check(line.startswith("'"+name+"' depends on axioms: [") and line.endswith(']'),'Lean output')
            check(set(line.split('[')[1][:-1].split(', '))<={'propext','Classical.choice','Quot.sound'},
                  'nonstandard axiom in '+name)
        print('Lean checked all 322 statements, including 81 corrections.',flush=True)
    else:
        print('Verified statement texts; pass --lean EXE for kernel compilation.',flush=True)
    return set(five),set(six)


def run(work,options):
    check(__debug__,'run with assertions enabled')
    env=os.environ.copy()
    env.update(TMP=str(work),TEMP=str(work),TMPDIR=str(work),PYTHONDONTWRITEBYTECODE='1',PYTHONUTF8='1')
    five,six=lean_cases(options.lean,work,env)
    compiler=shutil.which(os.environ.get('CXX','g++'))
    check(compiler,'need g++ with C++17')
    ext='.exe' if os.name=='nt' else ''
    def exe(n):return work/(n+ext)
    def call(*argv):
        return subprocess.run([str(x) for x in argv],env=env,cwd=work,check=True)
    for n in ('sparse','graph_audit','parallel','further','play'):
        where=SRC if n in ('sparse','graph_audit') else ROOT
        call(compiler,'-std=c++17','-O3','-pthread',where/(n+'.cpp'),'-o',exe(n))
    def load(n):return (work/n).read_text(encoding='ascii').splitlines()
    def save(n,rows):(work/n).write_text(''.join(s+'\n' for s in rows),encoding='ascii')

    # Positive controls for the direction of the rank-minimum constraint.
    # A member minimal in A may itself belong to a larger member of A.
    # The old checker incorrectly classified both formulas as always false.
    save('minimum.in',['2:/01:/11:4@2/20:3@2/30:0@11@33@4',
                       '2:/01:/11:4@2/20:3@2/30:0@31@03@4'])
    regression=subprocess.run([exe('play'),'minimum.in','minimum.out','180000'],
                             cwd=work,env=env,check=True,stdout=subprocess.PIPE,encoding='ascii')
    counts=list(map(int,regression.stdout.split()[:5]))
    check(sum(counts)==2 and counts[3]==0,'minimum direction regression')
    print('Both upward-chain controls passed.',flush=True)

    def pool(q,k,r,total):
        num=str(100*q+10*k+r)
        full=work/(num+'.txt')
        if options.input_dir:
            # Only for rechecking the second phase of an existing run.
            print('Rechecking saved residual list; generation was skipped.',flush=True)
            return (options.input_dir/(num+'.residual')).read_text(encoding='ascii').splitlines()
        print('Generating',num,flush=True)
        generated=subprocess.run([exe('sparse'),str(q),str(k),str(r),full],
                                  cwd=work,env=env,check=True,stdout=subprocess.PIPE,encoding='ascii')
        stats=list(map(int,generated.stdout.split()))
        print(generated.stdout.strip(),flush=True)
        check(stats[1]==raw_count(1,q,k,r) and stats[-1]==total,'wrong generation count')
        call(exe('graph_audit'),q,k,r,full)
        with full.open('rb') as src:width=len(src.readline())
        check(full.stat().st_size==width*total,'record dimensions')
        call(exe('parallel'),full,options.jobs,width)
        rows=[]
        for i in range(options.jobs):rows.extend(load('spare'+str(i)+'.txt'))
        save(num+'.residual',rows)
        if not options.keep:full.unlink()
        return rows

    def narrow(rows):
        def worker(i):
            save(f'input{i}',rows[i::options.jobs])
            call(exe('further'),f'input{i}',f'out{i}')
            return load(f'out{i}')
        with concurrent.futures.ThreadPoolExecutor(options.jobs) as threads:
            return [s for part in threads.map(worker,range(options.jobs)) for s in part]

    old='2:1@01@22@0/02:3@44@0/10:1=3'
    alt='0:/01:/11:2@0/20:1=2/22:1@33@04@1'
    rows=pool(4,6,2,1772413)
    check(old in rows,'the original 55-symbol formula was lost')
    print('Six atoms before refinement',len(rows),flush=True)
    rows=narrow(rows)
    rows=[s for s in rows if not test(s,True) and not test(s,False)]
    check(set(rows)<=six,'unmatched six-atom cases')
    print('Six atoms: matched',len(rows),'terminal cases',flush=True)

    rows=pool(4,5,4,40764275)
    check(alt in rows,'the depth-two 55-symbol formula was lost')
    print('Five atoms before refinement',len(rows),flush=True)
    rows=[s for s in rows if reduction(s)>54]
    print('After shortening',len(rows),flush=True)
    rows=[s for s in rows if not test(s,True) and not test(s,False)]
    print('After diagram chase',len(rows),flush=True)
    rows=narrow(rows)
    print('After additional point tests',len(rows),flush=True)
    rows=[s for s in rows if not three_named(s)]
    print('After one universal',len(rows),flush=True)
    save('stage0',rows)
    call(exe('play'),'stage0','stage1',25000)
    call(sys.executable,'-B',ROOT/'tables.py','stage1','stage2')
    rows=load('stage2')
    print('After suffix tests',len(rows),flush=True)
    for mode in (0,1):
        rows=[s for s in rows if not more(s,mode)]
        print('After extra instantiation',mode,len(rows),flush=True)
    save('stage3',rows)
    call(exe('play'),'stage3','stage4',180000)
    call(sys.executable,'-B',ROOT/'rankflags.py','stage4','stage5')
    remaining=load('stage5')
    normalized=collections.Counter(canonical(s) for s in remaining)
    missed=set(normalized)-five
    check(not missed,'unproved: '+str(sorted(missed)[:10]))
    print('Five atoms:',len(remaining),'cases matched',len(normalized),'normalized statements')
    print('Boundary check complete. Combine with the main proof and the mathematical reductions.')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--lean')
    p.add_argument('--keep',action='store_true')
    p.add_argument('--jobs',type=int,default=4)
    p.add_argument('--input-dir',type=Path)
    opt=p.parse_args()
    check(1<=opt.jobs<=16,'use 1 to 16 workers')
    start=time.perf_counter()
    if opt.keep:
        d=Path(tempfile.mkdtemp(prefix='extra-run-',dir=ROOT))
        print('Saving to',d,flush=True)
        run(d,opt)
    else:
        with tempfile.TemporaryDirectory(prefix='extra-run-',dir=ROOT) as dn:
            d=Path(dn)
            check(d.resolve().parent==ROOT and d.name.startswith('extra-run-'),'invalid temporary directory')
            run(d,opt)
    print('Elapsed',round(time.perf_counter()-start,2))
