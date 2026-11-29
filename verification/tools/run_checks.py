"""Guarded entry point for the unchanged r15 finite verifier; standard library only."""
import argparse
from pathlib import Path
import runpy
import sys

if sys.flags.optimize:
    raise SystemExit('REFUSED: verifier relies on assertions; run ordinary python -B, never -O/-OO.')

p = argparse.ArgumentParser()
p.add_argument('--verifier', type=Path)
a = p.parse_args()
if a.verifier is not None:
    target = a.verifier.resolve()
else:
    candidates = [Path(__file__).resolve().parent/'verify_all.py',
                  Path(__file__).resolve().parent.parent/'verify_all.py']
    target = next((x for x in candidates if x.is_file()), None)
    if target is None:
        raise SystemExit('Missing verify_all.py; pass --verifier PATH explicitly.')
runpy.run_path(str(target), run_name='__main__')
