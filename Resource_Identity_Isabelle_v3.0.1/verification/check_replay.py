#!/usr/bin/env python3
"""Check observed audit markers and exact historical statement/oracle inventories.
A pretty-print difference is a review blocker, not a claim of mathematical inequivalence.
"""
import collections, json, re, sys
from pathlib import Path
base=Path(__file__).resolve().parent; run=Path(sys.argv[1]); selected=set((run/'sessions.txt').read_text().split()); expected=json.loads((base/'EXPECTED_AUDIT_RECORDS.json').read_text()); errors=[]; counts={}
for n in sorted(selected):
    p=run/(n+'.detail.log')
    if not p.is_file(): errors.append(n+': missing detailed log');continue
    s=p.read_text(errors='replace')
    for l in s.splitlines():
        m=re.match(r'^\w+_ORACLE \S+ count=(\d+)\s*$',l)
        if m and int(m.group(1)):errors.append(n+': '+l)
        if re.match(r'^\w+_NEW_AXIOM_COUNT ',l) and not l.endswith('unclassified=0'):errors.append(n+': '+l)
    if n=='IF9C_R16':
        if 'IF9C_R16_ORACLE_PASS' not in s:errors.append(n+': missing core oracle completion marker')
        a=re.findall(r'^IF9C_R16_ORACLE (\S+) facts=(\d+) oracles=(\d+)\s*$',s,re.M)
        if len(a)!=23 or any(int(x[2])!=0 for x in a):errors.append(n+': incorrect core oracle inventory')
        counts[n]={'core_groups':len(a),'facts':sum(int(x[1]) for x in a)}
    if n=='IF10' and 'IF10_FOUR_FACT_ORACLE_PASS' not in s:errors.append(n+': missing four-factor marker')
    if n not in expected:continue
    x=expected[n]; y={'oracle_records':re.findall(r'^(\w+_ORACLE) (\S+) count=(\d+)\s*$',s,re.M),'statement_records':re.findall(r'^(\w+_STATEMENT) (\S+) (.*)$',s,re.M),'premise_records':re.findall(r'^(\w+_PREMISES) (\S+) count=(\d+)\s*$',s,re.M),'registration_records':[l for l in s.splitlines() if re.match(r'^\w+_NEW_AXIOM(?:_COUNT)? ',l)],'completion_records':[l for l in s.splitlines() if re.match(r'^\w+(?:AUDIT|INVENTORY|ORACLE)_COMPLETE(?:\s|$)',l)]}
    for k,v in y.items():
        norm=lambda seq:collections.Counter(tuple(a) if isinstance(a,(list,tuple)) else a for a in seq)
        if norm(v)!=norm(x[k]):errors.append(n+': '+k+' differs from accepted log')
    counts[n]={'oracle_records':len(y['oracle_records']),'statements':len(y['statement_records'])}
res={'status':'SELECTED_AUDIT_REPLAY_MATCH' if not errors else 'REVIEW_REQUIRED','selected_sessions':len(selected),'counts':counts,'errors':errors,'scope':'core interface + IF10 + exact EXT/R6/R11/F1 printed audit records; not full axiom independence or paper correspondence'}
(run/'replay_audit.json').write_text(json.dumps(res,indent=2)+'\n'); print(json.dumps(res,indent=2));sys.exit(bool(errors))
