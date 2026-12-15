#!/usr/bin/env python3
"""Check the exact release inventory, immutable source binding, and optional AFP files."""
import argparse, csv, hashlib, json
from pathlib import Path
p=Path(__file__).resolve().parent.parent
ap=argparse.ArgumentParser(); ap.add_argument('--afp-dir',type=Path); a=ap.parse_args()
def digest(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def checks(root, mf, exact=False):
    rows={}
    for l in mf.read_text().splitlines():
        h,n=l.split('  ',1); rel=Path(n)
        if rel.is_absolute() or '..' in rel.parts or n in rows: raise SystemExit('Invalid manifest path: '+n)
        rows[n]=h
    for n,h in rows.items():
        f=root/n
        if not f.is_file() or f.is_symlink() or digest(f)!=h: raise SystemExit('Missing/changed file: '+n)
    if exact:
        found={x.relative_to(root).as_posix() for x in root.rglob('*') if x.is_file() or x.is_symlink()}
        found.discard(mf.relative_to(root).as_posix())
        if found!=set(rows): raise SystemExit('Unexpected inventory: '+str(sorted(found^set(rows))))
    return len(rows)
n=checks(p,p/'SHA256SUMS',True)
with (p/'verification/SOURCE_BINDING.tsv').open() as f:
    rows=list(csv.DictReader(f,delimiter='\t'))
for r in rows:
    if digest(p/r['path'])!=r['sha256']: raise SystemExit('Execution-lock mismatch: '+r['path'])
s=json.loads((p/'verification/sessions.json').read_text())
for sess,r in s.items():
    root=p/r['root']; assert root.is_file()
    for t in r['theories']: assert (root.parent/(t+'.thy')).is_file()
print(f'PACKAGE_PASS files={n}; EXECUTION_SOURCE_BINDING_PASS files={len(rows)}; sessions={len(s)}; registered_theories={sum(len(x["theories"]) for x in s.values())}')
if a.afp_dir:
    print('AFP_FINGERPRINT_PASS files='+str(checks(a.afp_dir.resolve(),p/'verification/AFP_SHA256SUMS')))
else:
    print('AFP_NOT_CHECKED (pass --afp-dir for exact listed dependency fingerprints)')
