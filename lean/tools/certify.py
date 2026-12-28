"""Compile the disjoint regional Lean theorems and the coverage theorem."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
import sys
import os
import shutil
import time
import subprocess
import argparse
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check import ROOT, OUT

def main(jobs=4,start=0,stop=None,lib=None,lean=None,reuse=False,edge=False):
    lib=lib or ('Survey' if edge else 'Packed')
    namebase='EdgeProofs' if edge else 'Proofs'
    evidence=ROOT/('evidence55' if edge else 'evidence')
    dependency=OUT/'Rayo'/('Edge/Survey.olean' if edge else 'Checker/Packed.olean')
    exe=lean or os.getenv('LEAN4') or shutil.which('lean')
    dll=OUT/(lib+('.dll' if os.name=='nt' else '.so'))
    env=dict(os.environ,LEAN_PATH=str(OUT),TMP=str(OUT),TEMP=str(OUT),TMPDIR=str(OUT))
    dest=OUT/namebase
    dest.mkdir(exist_ok=True)
    rows=[s.split()[0] for s in (evidence/'regions.tsv').read_text().splitlines()]
    def build(name,base=False):
        src=ROOT/namebase/(name+'.lean')
        obj=dest/(name+'.olean')
        logfile=dest/(name+'.log')
        extra=[evidence/'exceptions.dat',dependency]
        if name.startswith('Run'):
            extra.extend([dest/'Gaps.olean',evidence/(name+'.idx'),evidence/(name+'.dict')])
        if name=='Coverage':extra.extend(dest/(k+'.olean') for k in rows)
        if reuse and obj.is_file() and all(p.is_file() and p.stat().st_mtime_ns<obj.stat().st_mtime_ns for p in [src,*extra]):
            print(name,'up to date',flush=True)
            return True
        cmd=[exe,'-j','2','-DwarningAsError=true']
        if not base:cmd.append('--load-dynlib='+str(dll))
        cmd+=['-o',obj,src.relative_to(ROOT)]
        begin=time.monotonic()
        with logfile.open('w',encoding='utf8') as out:
            r=subprocess.run(cmd,cwd=ROOT,stdout=out,stderr=subprocess.STDOUT,env=env)
        print(name,'passed' if not r.returncode else 'failed',round(time.monotonic()-begin,1),flush=True)
        if r.returncode:
            print(logfile.read_text(encoding='utf8',errors='replace')[-600:],flush=True)
        return r.returncode==0
    if not build('Gaps',True):raise SystemExit(1)
    with ThreadPoolExecutor(jobs) as pool:
        outputs=[f.result() for f in as_completed([pool.submit(build,key) for key in rows[start:stop]])]
    if all(outputs) and all((dest/(key+'.olean')).is_file() for key in rows):
        if not build('Coverage'):raise SystemExit(1)
    if not all(outputs):raise SystemExit(2)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean')
    p.add_argument('--start',type=int,default=0)
    p.add_argument('--stop',type=int)
    p.add_argument('--jobs',type=int,default=4)
    p.add_argument('--lib')
    p.add_argument('--edge',action='store_true')
    p.add_argument('--reuse',action='store_true')
    main(**vars(p.parse_args()))
