"""Write the exact ordered candidate streams emitted by the Lean program."""
import sys
import os
import shutil
import subprocess
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check import ROOT, OUT

def main(jobs=4, lean=None, folder='cases', lib='RayoNative'):
    exe=lean or os.getenv('LEAN4') or shutil.which('lean')
    dll=OUT/(lib+('.dll' if os.name=='nt' else '.so'))
    base=OUT/folder
    base.mkdir(exist_ok=True)
    env=dict(os.environ,TMP=str(OUT),TEMP=str(OUT),TMPDIR=str(OUT),LEAN_PATH=str(OUT))
    def worker(i):
        with (base/f'worker{i}.log').open('w',encoding='utf8') as out:
            subprocess.run([exe,'-j','2','--load-dynlib='+str(dll),'--run','tools/DumpEdge.lean' if folder=='edge' else 'tools/Dump.lean',
                            str(base),str(i),str(jobs)],cwd=ROOT,env=env,stdout=out,
                            stderr=subprocess.STDOUT,check=True)
        return i
    with ThreadPoolExecutor(jobs) as pool:
        for i in pool.map(worker,range(jobs)):
            print('Finished part',i,flush=True)
    total=0
    items=[]
    for i in range(jobs):
        lines=(base/f'worker{i}.log').read_text(encoding='utf8').splitlines()
        assert lines[-1].startswith('total ')
        total+=int(lines[-1].split()[-1])
        items.extend(lines[:-1])
    (base/'manifest.tsv').write_text(''.join('\t'.join(x.split()[:4])+'\n' for x in sorted(items)),encoding='ascii')
    print(len(items),'batches,',total,'candidates')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs',type=int,default=4)
    p.add_argument('--lean')
    p.add_argument('--folder',default='cases')
    p.add_argument('--lib',default='RayoNative')
    main(**vars(p.parse_args()))
