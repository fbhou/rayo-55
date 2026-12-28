"""Compile the local Lean development, with derived files kept in .build/."""
from pathlib import Path
import os
import argparse
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent
OLD = ROOT.parent / 'results' / 'Rayo-optimality'
OUT = Path(os.getenv("RAYO_OUT", str(ROOT / ".build"))).resolve()
OUT.mkdir(parents=True, exist_ok=True)

def run():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('modules', nargs='*', help='e.g. Syntax, Rayo.Syntax, Manual')
    cli.add_argument('--lean', default=os.getenv('LEAN4') or shutil.which('lean'))
    cli.add_argument('--incremental', '-i', action='store_true', help='Reuse modules newer than their sources and dependencies')
    opt = cli.parse_args()
    if not opt.lean:
        cli.error('set LEAN4 to the Lean 4 executable')
    env = dict(os.environ, LEAN_PATH=str(OUT), TMP=str(OUT), TEMP=str(OUT), TMPDIR=str(OUT))
    sources = {'Manual': OLD / 'Manual.lean', 'Boundary': OLD / 'boundary' / 'Boundary.lean'}
    for p in sorted((ROOT / 'Rayo').rglob('*.lean')):
        sources['.'.join(p.relative_to(ROOT).with_suffix('').parts)] = p
    if (ROOT / 'Rayo.lean').exists():
        sources['Rayo'] = ROOT / 'Rayo.lean'
    done = set()
    def build(name):
        p = sources[name]
        o = OUT / (name.replace('.', '/') + '.olean')
        if name in done:
            return o
        deps = [build(line.split()[1]) for line in p.read_text(encoding='utf8').splitlines()
                if line.startswith('import ') and line.split()[1] in sources]
        o.parent.mkdir(parents=True, exist_ok=True)
        if not (opt.incremental and o.is_file() and
                all(d.stat().st_mtime_ns < o.stat().st_mtime_ns for d in [p]+deps)):
            print('Lean', name, flush=True)
            work = ROOT if ROOT in p.parents else p.parent
            cp = subprocess.run([opt.lean,'-DwarningAsError=true','-o',str(o),str(p.relative_to(work))],
                                cwd=work, env=env)
            if cp.returncode:
                raise SystemExit(cp.returncode)
        done.add(name)
        return o
    for m in opt.modules or [s for s in sources if s not in ('Boundary','Rayo')]:
        build(m if m in sources else 'Rayo.' + m)
    print('Checked', len(done), 'module(s).')

if __name__ == '__main__':
    run()
