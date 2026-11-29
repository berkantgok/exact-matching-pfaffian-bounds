"""Offline clean custom-module build, using an already prepared pinned Mathlib checkout.

Does not install/download dependencies. --plan records DAG only. Normal execution
requires --lean and --packages; every output directory must be new. No cached
custom .olean is reused. Historical second-kernel replay is a separate operation.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

PIN = '5e932f97dd25535344f80f9dd8da3aab83df0fe6'

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--sources', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--lean', type=Path)
    p.add_argument('--packages', type=Path)
    p.add_argument('--plan', action='store_true')
    a = p.parse_args()
    sources = a.sources.resolve()
    files = {f.stem:f for f in sources.glob('*.lean') if f.name != 'lakefile.lean'}
    if len(files) != 24: raise SystemExit('Expected exactly the 24 frozen custom Lean modules.')
    imports = {n:re.findall(r'^import\s+(\S+)', f.read_text(encoding='utf-8-sig'),re.M) for n,f in files.items()}
    graph = {n:[i for i in imps if i in files] for n,imps in imports.items()}
    order, visiting, done = [],set(),set()
    def visit(n):
        if n in done: return
        if n in visiting: raise RuntimeError('cyclic custom imports')
        visiting.add(n)
        for dep in graph[n]: visit(dep)
        visiting.remove(n); done.add(n); order.append(n)
    for n in sorted(files): visit(n)
    out=a.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    record={'mathlib_commit_required':PIN,'lean_required':'4.29.1','custom_build_order':order,
            'source_sha256':{n:sha(f) for n,f in files.items()},'custom_dependency_graph':graph,
            'mode':'plan-only' if a.plan else 'fresh-custom-build'}
    (out/'build-plan.json').write_text(json.dumps(record,indent=2)+'\n')
    if a.plan:
        print('PLAN ONLY: '+', '.join(order)); return
    if a.lean is None or a.packages is None: raise SystemExit('Offline build requires --lean and --packages.')
    lean=a.lean.resolve(); packages=a.packages.resolve()
    v=subprocess.run([str(lean),'--version'],capture_output=True,text=True)
    if v.returncode or '4.29.1' not in v.stdout: raise RuntimeError('Lean version mismatch')
    git=shutil.which('git')
    if git is None: raise RuntimeError('git required to verify the existing dependency checkout; nothing downloaded')
    head=subprocess.run([git,'-C',str(packages/'mathlib'),'rev-parse','HEAD'],capture_output=True,text=True)
    if head.returncode or head.stdout.strip()!=PIN: raise RuntimeError('Mathlib commit mismatch')
    libs=[d/'.lake/build/lib/lean' for d in sorted(packages.iterdir()) if d.is_dir()]
    libs=[d for d in libs if d.is_dir()]
    if not (packages/'mathlib/.lake/build/lib/lean/Mathlib').is_dir():
        raise RuntimeError('Prepared Mathlib .olean dependencies missing; no auto-download')
    src=out/'src'; src.mkdir(); build=out/'lib';build.mkdir()
    for n,f in files.items(): shutil.copy2(f,src/f.name)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(d) for d in [build,*libs]))
    results=[]
    def execute(n):
        command=[str(lean),'-DwarningAsError=true','-o',str(build/f'{n}.olean'),f'{n}.lean']
        start=time.perf_counter()
        r=subprocess.run(command,cwd=src,env=env,capture_output=True)
        (out/f'{n}.stdout').write_bytes(r.stdout); (out/f'{n}.stderr').write_bytes(r.stderr)
        rec={'module':n,'command':command,'exit':r.returncode,'seconds':time.perf_counter()-start}
        results.append(rec)
        (out/'build-results.json').write_text(json.dumps(results,indent=2)+'\n')
        print(f'{n}: exit {r.returncode}, {rec["seconds"]:.3f}s',flush=True)
        if r.returncode: raise RuntimeError('Lean compile failed; inspect recorded output')
        return r
    for n in order: execute(n)
    targets=['DISC005UChallenge.universal_lower_bound_doubled','DISC005UChallenge.r5_lower_bound',
             'DISC005UChallenge.every_yes_has_hitting_order','Disc005uPlusTwoChallenge.pf_ord_plus_two',
             'Disc005uOrderBridge.represents_universal']
    (src/'ReleaseAudit.lean').write_text('import R6Solution\nimport PlusTwoSolution\nimport OrderBridge\n'+
        '\n'.join(f'#check {t}\n#print axioms {t}' for t in targets)+'\n')
    result=execute('ReleaseAudit')
    output=result.stdout.decode(errors='replace')
    axiom_lines=[line for line in output.splitlines() if 'depends on axioms:' in line]
    allowed={'propext','Classical.choice','Quot.sound'}
    if len(axiom_lines)!=len(targets): raise RuntimeError('Missing target axiom output')
    for line in axiom_lines:
        actual=set(re.findall(r'\[([^]]*)\]',line)[-1].replace(' ','').split(','))
        if not actual<=allowed: raise RuntimeError('Unexpected target axiom')
    record.update({'lean_version':v.stdout.strip(),'lean_executable_sha256':sha(lean),
                   'mathlib_HEAD':head.stdout.strip(),'all_24_fresh_compiled':True,
                   'axiom_lines':axiom_lines,'leanchecker_or_nanoda_executed':False})
    (out/'build-summary.json').write_text(json.dumps(record,indent=2)+'\n')
    print('All 24 custom modules fresh-compiled; five target axiom reports within allowlist.')

if __name__=='__main__': main()
