"""Untrusted proof producer for the Lean checker.

Reuse the original search heuristics. Enlarge only the syntactic capacities,
so that the same code can handle the extra quantifier budgets and tree shapes.
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
import os
import sys
from pathlib import Path
import subprocess
import argparse
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check import OLD,OUT

def compile_search(gpp='g++'):
    src=OLD/'src'
    td=OUT/'solver'
    td.mkdir(exist_ok=True)
    for name,changes in {
        'reason.cpp':[('id[7]','id[10]'),('nodes[8]','nodes[13]'),('edges[6]','edges[9]'),
                      ('q>5||k>6||count>6','q>7||k>7||count>12'),('array<int,6> perm','array<int,9> perm')],
        'replay.hpp':[('z<=5','z<=9'),('next<=6','next<=8'),('var[6]','var[10]')],
    }.items():
        code=(src/name).read_text(encoding='utf8')
        for old,new in changes:
            if old not in code:raise RuntimeError('upstream pattern missing: '+old)
            code=code.replace(old,new)
        (td/name).write_text(code,encoding='utf8')
    exe=td/('reason.exe' if os.name=='nt' else 'reason')
    subprocess.run([gpp,'-O3','-std=c++17','-I',str(src),'reason.cpp','-o',str(exe)],
                   cwd=td,check=True,env=dict(os.environ,TMP=str(td),TEMP=str(td),TMPDIR=str(td)))
    return exe

def rows(folder):
    for log in sorted(folder.glob('worker*.log')):
        with log.open('r',encoding='utf8') as f:
            for line in f:
                words=line.split()
                if len(words)==5 and words[0][0].isdigit():
                    yield words[0],int(words[3])

def main(folder='cases', jobs=3, reuse=False, prefix='', gpp='g++'):
    base=OUT/folder
    exe=compile_search(gpp)
    inputs=sorted([(k,n) for k,n in rows(base) if k.startswith(prefix)],key=lambda v:-v[1])
    def run(pair):
        key,n=pair
        dest=base/(key+'.done')
        if reuse and dest.is_file() and dest.stat().st_mtime_ns > (base/(key+'.txt')).stat().st_mtime_ns:
            return dest.read_text().strip()
        proc=subprocess.run([exe,key+'.txt',key+'.left',key+'.cert'],cwd=base,
                            text=True, encoding='utf8', errors='replace',capture_output=True)
        if proc.returncode or len(proc.stdout.split())<2 or int(proc.stdout.split()[1])!=n:
            print(key,proc.returncode,proc.stderr[-400:],file=sys.stderr,flush=True)
            return None
        dest.write_text(proc.stdout,encoding='ascii')
        return proc.stdout.strip()
    failed=0
    with ThreadPoolExecutor(jobs) as pool:
        for fut in as_completed([pool.submit(run,p) for p in inputs]):
            result=fut.result()
            if result is None:failed+=1
            else:print(result,flush=True)
    print('batches',len(inputs),'failed',failed,flush=True)
    if failed:raise SystemExit(1)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs',type=int,default=3)
    p.add_argument('--reuse',action='store_true')
    p.add_argument('--prefix',default='')
    p.add_argument('--folder',default='cases')
    p.add_argument('--gpp',default='g++')
    main(**vars(p.parse_args()))
