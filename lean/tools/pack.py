"""Translate raw search records. The Lean checker receives evidence only."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
import os
import subprocess
import argparse
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check import ROOT, OLD, OUT

def main(jobs=3, debug=False, folder='cases', gpp='g++'):
    base=OUT/folder
    solver=OUT/'solver'
    exe=solver/('recode.exe' if os.name=='nt' else 'recode')
    subprocess.run([gpp,'-O3','-std=c++17','-I',str(solver),'-I',str(OLD/'src'),
                    str(ROOT/'tools'/'recode.cpp'),'-o',str(exe)],
                   env=dict(os.environ,TMP=str(OUT),TEMP=str(OUT),TMPDIR=str(OUT)),check=True)
    tasks=[]
    offset=0
    for key in sorted((x.split()[0] for x in (base/'manifest.tsv').read_text().splitlines()),
                      key=lambda k:list(map(int,k.replace('-','_').split('_')))):
        row=(base/(key+'.done')).read_text().split()
        tasks.append((key,offset,int(row[1]),int(row[3])))
        offset+=int(row[3])
    def pack(task):
        key,start,rows,gaps=task
        line=subprocess.check_output([exe,key,str(start)]+(['trial'] if debug else []),
                                     cwd=base,text=True)
        data=line.split()
        if (data[0],int(data[1]),int(data[2]))!=(key,rows,gaps):
            raise RuntimeError('record number disagreement on '+key)
        return line.strip()
    with ThreadPoolExecutor(jobs) as pool:
        lines=list(pool.map(pack,tasks))
    (base/'pack.log').write_text('\n'.join(lines)+'\n')
    (base/'gaps.dat').write_bytes(b''.join((base/(key+'.gaps')).read_bytes() for key,*_ in tasks))
    (base/'gaps.txt').write_bytes(b''.join((base/(key+'.left')).read_bytes() for key,*_ in tasks))
    print('candidates',sum(q[2] for q in tasks),'gaps',offset,
          'tape',sum(int(x.split()[3]) for x in lines),'peak',max(int(x.split()[4]) for x in lines))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs',type=int,default=3)
    p.add_argument('--debug',action='store_true')
    p.add_argument('--folder',default='cases')
    p.add_argument('--gpp',default='g++')
    main(**vars(p.parse_args()))
