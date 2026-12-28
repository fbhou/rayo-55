"""Compile the Lean modules to a native library for CPU-intensive decisions.

Run check.py first. The generated C files come exclusively from the Lean compiler.
"""
import argparse
from pathlib import Path
import subprocess
from concurrent.futures import ThreadPoolExecutor
import sys
import shutil
import os
ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT))
from check import OUT,OLD

def build(module, jobs=3, lean=None, output='RayoNative', incremental=False):
    lean=Path(lean or os.getenv('LEAN4') or shutil.which('lean')).resolve()
    leanc=lean.with_name("leanc"+lean.suffix)
    folder=OUT/'native'
    folder.mkdir(parents=True, exist_ok=True)
    src={'Manual':OLD/'Manual.lean','Boundary':OLD/'boundary'/'Boundary.lean'}
    for p in (ROOT/'Rayo').rglob('*.lean'):
        src['.'.join(p.relative_to(ROOT).with_suffix('').parts)]=p
    env = dict(os.environ, LEAN_PATH=str(OUT), TMP=str(OUT), TEMP=str(OUT), TMPDIR=str(OUT))
    inputs = {}
    def include(name):
        if name in inputs:return
        path=src[name]
        for line in path.read_text(encoding='utf8').splitlines():
            if line.startswith('import '):
                dep=line.split()[1]
                if dep in src:include(dep)
        inputs[name]=path
    for m in module: include(m if m in src else 'Rayo.'+m)
    def one(pair):
        name,path=pair
        wd=ROOT if ROOT in path.parents else path.parent
        c=folder/(name+'.c')
        o=folder/(name+'.o')
        ol=OUT/(name.replace('.','/')+'.olean')
        if incremental and o.is_file() and o.stat().st_mtime_ns > max(ol.stat().st_mtime_ns,path.stat().st_mtime_ns):
            return o
        print('Compiling',name,flush=True)
        subprocess.run([lean,'-j','2','-c',c,path.relative_to(wd)],cwd=wd,env=env,check=True)
        subprocess.run([leanc,'-O3','-DNDEBUG','-DLEAN_EXPORTING','-c',c,'-o',o],
                       cwd=ROOT,env=env,check=True)
        return o
    with ThreadPoolExecutor(jobs) as pool:
        files=list(pool.map(one,inputs.items()))
    lib=OUT/(output+('.dll' if os.name=='nt' else '.so'))
    subprocess.run([leanc,'-shared','-o',lib]+files,cwd=ROOT,env=env,check=True)
    print('Compiled',lib,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('module',nargs='+')
    p.add_argument('--lean')
    p.add_argument('--output',default='RayoNative')
    p.add_argument('--jobs',type=int,default=3)
    p.add_argument('-i','--incremental',action='store_true')
    build(**vars(p.parse_args()))
