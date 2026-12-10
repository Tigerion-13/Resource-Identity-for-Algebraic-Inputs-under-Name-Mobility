#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c --quiet --strict SHA256SUMS
python3 -I - <<'PY'
from pathlib import Path
import csv,hashlib,re,sys
p=Path('.')
rows=list(csv.DictReader(open('verification/frozen_sources.tsv'),delimiter='\t'))
assert len(rows)==252 and len({r['path'] for r in rows})==252
for r in rows:
    f=p/r['path']; assert f.is_file() and not f.is_symlink(), f
    assert hashlib.sha256(f.read_bytes()).hexdigest()==r['sha256'], f
for s,count in [('DIM2_D_group',239),('IF9C_R16',9),('IF10',1)]:
    d=p/'theories'/s; root=(d/'ROOT').read_text()
    assert re.search(r'^session '+s+r' = ',root,re.M)
    assert len(list(d.glob('*.thy')))==count
    assert set(re.search(r'\btheories\s+(.*)',root,re.S)[1].split())=={f.stem for f in d.glob('*.thy')}
# No unmanifested regular file may be present in this distribution.
listed={l.split(None,1)[1].lstrip('*') for l in Path('SHA256SUMS').read_text().splitlines()}
actual={str(f) for f in p.rglob('*') if f.is_file() and str(f)!='SHA256SUMS'}
assert listed==actual, (listed-actual,actual-listed)
print('PASS: distribution hashes, frozen source hashes and 3 ROOT inventories')
PY
