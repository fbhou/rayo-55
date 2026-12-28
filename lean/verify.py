"""Rebuild the Lean proof from sources and bundled evidence, without network access."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent

def lean_binary(option):
    specific = option or os.environ.get('LEAN4')
    if specific:
        found = shutil.which(str(specific))
        if found:
            return Path(found).resolve()
        raise SystemExit('Could not find the Lean 4 executable at '+str(specific))
    if shutil.which('lean'):
        return Path(shutil.which('lean')).resolve()
    raise SystemExit('Provide the location of Lean 4 with --lean or LEAN4.')

def audit(text,main_only):
    statements=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",text)
    ordinary={'propext','Classical.choice','Quot.sound'}
    goal='Rayo.Proofs.threshold' if main_only else 'Rayo.result'
    found=False
    for theorem,names in statements:
        names=[x.strip() for x in names.split(',') if x.strip()]
        others=[x for x in names if x not in ordinary]
        for name in others:
            if not re.fullmatch(r'Rayo\.(?:Proofs|BoundaryProofs)\.[A-Za-z0-9_]+\._native\.native_decide\.ax_\d+_\d+',name):
                raise RuntimeError('Unexpected dependency in '+theorem+' '+name)
        if others and theorem not in {'Rayo.result','Rayo.global_threshold','Rayo.global_value','Rayo.Proofs.threshold'}:
            raise RuntimeError('Unexpected native decision in '+theorem)
        if theorem==goal:found=True
        print('Audit',theorem,'native decisions',len(others),flush=True)
    if not found or 'sorryAx' in text:
        raise RuntimeError('Missing or incomplete theorem audit')

def main(opt):
    begin=time.monotonic()
    lean=lean_binary(opt.lean)
    if not lean.with_name('leanc'+lean.suffix).is_file():
        raise SystemExit('Use the bin/lean executable in the toolchain containing leanc.')
    out=(ROOT/opt.out).resolve()
    out.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ,TMP=str(out),TEMP=str(out),TMPDIR=str(out),
             RAYO_OUT=str(out),LEAN_PATH=str(out),LEAN4=str(lean),
             PYTHONDONTWRITEBYTECODE='1',PYTHONUTF8='1')
    env['PATH']=str(lean.parent)+os.pathsep+env.get('PATH','')
    def run(cmd,**kw):
        return subprocess.run(cmd,env=env,cwd=ROOT,check=True,**kw)
    version=run([lean,'--version'],text=True,stdout=subprocess.PIPE).stdout.strip()
    if 'Lean (version 4.' not in version:raise SystemExit('Expected the Lean 4 theorem prover.')
    print('Toolchain',version.split(',')[0].replace('Lean (version ','Lean '),flush=True)
    def python(*args):
        run([sys.executable,'-B',*args])
    def native(lib,modules):
        python('tools/native.py','-i','--output',lib,'--jobs',str(opt.jobs),*modules)
    def compile(module,lib=None):
        src=Path(module.replace('.','/')+'.lean')
        obj=out/src.with_suffix('.olean')
        obj.parent.mkdir(parents=True,exist_ok=True)
        cmd=[lean,'-DwarningAsError=true','-j','3']
        if lib:
            cmd+=['--load-dynlib='+str(out/(lib+('.dll' if os.name=='nt' else '.so')))]
        print('Lean',module,flush=True)
        run(cmd+['-o',obj,src])
    def regions(edge):
        opts=['--jobs',str(opt.jobs)]
        if edge:opts.append('--edge')
        if opt.reuse:opts.append('--reuse')
        python('tools/certify.py',*opts)
    modules=['Checker.Packed','Checker.References','Parsing','Universe','RefTools']
    if not opt.main_only:modules+=['Edge.Helpers']
    if not opt.inspect:
        python('check.py',*(['-i'] if opt.reuse else []),*modules)
        native('Packed',['Checker.Packed'])
        regions(False)
        for name in ['Hand']+['Refs'+x for x in 'ABCDEFG']+['Templates']:
            compile('Proofs.'+name)
        native('Finish',['Checker.References','Checker.Intervals','RefTools'])
        compile('Proofs.Finish','Finish')
        compile('Proofs.Result')
        if not opt.main_only:
            native('Survey',['Edge.Survey'])
            regions(True)
            for name in ['Standards']+['Cases'+x for x in 'ABCDEFGHI']+['Templates']:
                compile('EdgeProofs.'+name)
            native('Complete55',['Edge.Helpers','Checker.Intervals'])
            compile('EdgeProofs.Finish','Complete55')
            compile('Rayo')
    run([lean,'-DwarningAsError=true','tools/Controls.lean'])
    inspector='tools/Inspect.lean' if opt.main_only else 'tools/Audit.lean'
    text=run([lean,'-DwarningAsError=true',inspector],encoding='utf8',stdout=subprocess.PIPE).stdout
    path=out/'axioms.txt'
    path.write_text(text,encoding='utf8')
    audit(text,opt.main_only)
    print('Axiom report',path,flush=True)
    if opt.kernel:
        checker=lean.with_name('leanchecker'+lean.suffix)
        subprocess.run(
                [checker,'--fresh','-v','Proofs.Result' if opt.main_only else 'Rayo'],
                cwd=ROOT,env=dict(env,LEAN_NUM_THREADS='2'),check=True)
        print('Kernel replay passed',flush=True)
    print('Inspection completed in' if opt.inspect else 'Proof checked in',
          round(time.monotonic()-begin,1),'seconds',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',help='Full path to bin/lean or bin/lean.exe')
    p.add_argument('--out',default='.build',help='Build directory, relative to the Lean project')
    p.add_argument('--jobs',type=int,default=4)
    p.add_argument('--main-only',action='store_true',help='Omit the separate proof of equality at 55')
    p.add_argument('--inspect',action='store_true',help='Inspect existing compiled files and run controls, without rebuilding')
    p.add_argument('--kernel',action='store_true',help='Also replay imported declarations with leanchecker --fresh')
    p.add_argument('--reuse',action='store_true',help='Allow timestamp reuse of intermediate and regional proofs')
    args=p.parse_args()
    if args.jobs<1:p.error('--jobs must be positive')
    main(args)
