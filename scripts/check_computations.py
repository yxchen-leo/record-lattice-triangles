"""Recompute all finite parts. Use --second-pass for an extra full Python sieve."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / 'computations'


def call(args, show=True):
    result = subprocess.run(args, cwd=ROOT, capture_output=True)
    text = (result.stdout + result.stderr).decode('utf-8','replace').replace('\r\n','\n')
    if result.returncode != 0:
        raise SystemExit(f'Check failed with status {result.returncode}\n{text[-1500:]}')
    if show:
        print(text.strip(), flush=True)
    return text


def compiler():
    if os.environ.get('CC'):
        return shlex.split(os.environ['CC'], posix=os.name != 'nt')
    for cc in ('cc','gcc','clang'):
        if shutil.which(cc):
            return [cc]
    raise SystemExit('A C11 compiler is required. Set CC to a GCC-compatible driver.')


def verify(lean_llvm=None, second_pass=False):
    if sys.version_info < (3, 10) or not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Use Python 3.10 or later with assertions enabled.")
    print('RUN triangle counts', flush=True)
    py = [sys.executable,'-B','-X','utf8']
    for f in ['small_cases','divisor_test','generate_trees','constants']:
        call([*py,SRC/(f+'.py')])
    exact = call([*py,SRC/'lattice_count.py','666'],show=False)
    if exact != (SRC/'counts-1-666.csv').read_text(encoding='utf-8'):
        raise SystemExit('Different exact enumeration of the rotated boxes')
    digest = hashlib.sha256(exact.encode('utf-8')).hexdigest()
    print('Recomputed 666 positive indices, CSV sha256',digest,flush=True)
    if lean_llvm:
        base = lean_llvm.resolve()
        cc = [str(base/'bin/clang.exe'),'-target','x86_64-w64-windows-gnu',
              '--sysroot='+str(base),'-fuse-ld=lld','-DSMALL_CRT']
    else:
        cc = compiler()
    (ROOT/'build').mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT/'build') as directory:
        for name in ('range','three_polygons'):
            binary = Path(directory) / (name+('.exe' if os.name=='nt' else ''))
            call([*cc,'-O3','-std=c11','-Wall','-Wextra',SRC/(name+'.c'),'-o',binary],
                 show=False)
            text = call([binary])
            if name=='range':
                if ('tested=4166579 raw_sufficient=4166480 direct=4 min_gap=539 at=123'
                    not in text or re.findall(r'direct check required n=(\d+)',text)
                    != ['117','189','315','567']):
                    raise SystemExit('Unexpected count or list of exceptions')
            elif ('checked=4166579 witnesses=558 simple=4166517' not in text or
                  'minimum_gap=167 at=315 unresolved=0' not in text):
                raise SystemExit('Unexpected three-polygon result')
    bound = 5_000_000 if second_pass else 20_000
    call([*py,SRC/'independent.py','--limit',str(bound)])
    if second_pass:
        call([*py, SRC/'columns.py'])
        call([*py, SRC/'recount.py'])
    print('PASS integer calculations',flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--second-pass',action='store_true')
    parser.add_argument('--lean-llvm',type=Path,
                        help='Windows Lean distribution root with bin/clang.exe and lib/')
    opts = parser.parse_args()
    verify(opts.lean_llvm, opts.second_pass)


if __name__=='__main__':
    main()
