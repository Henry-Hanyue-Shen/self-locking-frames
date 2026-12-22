#!/usr/bin/env python3
"""Build the library with at most twelve single-threaded Lean jobs on Unix."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--jobs', type=int, default=6, choices=range(1, 13))
args = parser.parse_args()
root = Path(__file__).resolve().parent
lean = shutil.which('lean')
if lean is None:
    raise SystemExit('Lean 4.30.0 is required on PATH')
prefix = Path(subprocess.check_output([lean, '--print-prefix'], cwd=root, text=True).strip())
overlay = root / '.lake' / 'bounded-toolchain'
(overlay / 'bin').mkdir(parents=True, exist_ok=True)
slots = overlay / 'slots'
slots.mkdir(exist_ok=True)
for name in ('lib', 'include', 'src', 'share'):
    source, target = prefix / name, overlay / name
    if source.exists() and not target.exists():
        target.symlink_to(source, target_is_directory=True)
for source in (prefix / 'bin').iterdir():
    target = overlay / 'bin' / source.name
    if source.name != 'lean' and not target.exists():
        target.symlink_to(source)
wrapper = overlay / 'bin' / 'lean'
wrapper.write_text('''#!/usr/bin/env python3
import fcntl, os, subprocess, sys, time
from pathlib import Path
while True:
    for i in range(int(os.environ['FRAME_BUILD_JOBS'])):
        handle = (Path(os.environ['FRAME_BUILD_SLOTS']) / str(i)).open('w')
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            handle.close()
            continue
        result = subprocess.run([os.environ['FRAME_LEAN_BINARY'], '-j1', *sys.argv[1:]])
        sys.exit(result.returncode)
    time.sleep(0.1)
''')
wrapper.chmod(0o755)
env = os.environ.copy()
env.update(LEAN_SYSROOT=str(overlay), LAKE_OVERRIDE_LEAN='true',
           LEAN_NUM_THREADS='1', FRAME_BUILD_JOBS=str(args.jobs),
           FRAME_BUILD_SLOTS=str(slots), FRAME_LEAN_BINARY=str(prefix / 'bin' / 'lean'))
result = subprocess.run([str(prefix / 'bin' / 'lake'), '--no-cache', 'build', 'Conj1'],
                        cwd=root, env=env)
raise SystemExit(result.returncode)
