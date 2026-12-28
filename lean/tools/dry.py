"""Diagnostic only. Check the external candidate streams and report failed proof rows."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
import os
import shutil
import subprocess
import argparse
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check import ROOT, OUT

def main(jobs=5,folder='cases',lib='Test',lean=None,prefix=''):
    base=OUT/folder
    exe=lean or os.getenv('LEAN4') or shutil.which('lean')
    dll=OUT/(lib+('.dll' if os.name=='nt' else '.so'))
    inputs=[(int(row[1]),row[0]) for row in (s.split() for s in (base/'pack.log').read_text().splitlines()) if row[0].startswith(prefix)]
    loads=[0]*jobs
    work=[[] for _ in range(jobs)]
    for n,key in sorted(inputs,reverse=True):
        if not n:continue
        idx=loads.index(min(loads));loads[idx]+=n;work[idx].append(key)
    def worker(i):
        with (base/f'dry{i}.log').open('w',encoding='utf8') as out:
            subprocess.run([exe,'-j','2','--load-dynlib='+str(dll),'--run','tools/Dry.lean',str(base),*work[i]],
                cwd=ROOT,stdout=out,stderr=subprocess.STDOUT,check=True,
                env=dict(os.environ,LEAN_PATH=str(OUT),TMP=str(OUT),TEMP=str(OUT),TMPDIR=str(OUT)))
        lines=(base/f'dry{i}.log').read_text().splitlines()
        return sum(int(x.split()[1]) for x in lines),sum(int(x.split()[2]) for x in lines)
    with ThreadPoolExecutor(jobs) as pool:
        totals=list(pool.map(worker,range(jobs)))
    print(totals,sum(x[0] for x in totals),'failed',sum(x[1] for x in totals))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs',type=int,default=5)
    p.add_argument('--folder',default='cases')
    p.add_argument('--lib',default='Test')
    p.add_argument('--lean')
    p.add_argument('--prefix',default='')
    main(**vars(p.parse_args()))
