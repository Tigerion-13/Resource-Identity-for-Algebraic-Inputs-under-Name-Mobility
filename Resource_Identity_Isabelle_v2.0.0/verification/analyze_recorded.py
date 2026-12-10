#!/usr/bin/env python3
"""Parse only retained graph emitted by ML. Absence of an edge is NOT proof of independence."""
import sys, json, collections, re
from pathlib import Path
log=Path(sys.argv[1]).read_text(errors='replace'); targets=set(Path(sys.argv[2]).read_text().splitlines()); roots={}; nodes={}; oracle={}; edges=collections.defaultdict(set); problems=[]; end=False
for line in log.splitlines():
    if 'IF10\t' not in line: continue
    f=line.split('IF10\t',1)[1].split('\t'); tag=f[0]
    try:
        if tag=='ROOT':
            assert len(f)==3; assert f[1] not in roots or roots[f[1]]==f[2]; roots[f[1]]=f[2]
        elif tag=='NODE':
            assert len(f)==5; assert f[1] not in nodes or nodes[f[1]]==f[2:]; nodes[f[1]]=f[2:]
        elif tag=='EDGE':
            assert len(f)==3; edges[f[1]].add(f[2])
        elif tag=='ORACLE_COUNT':
            assert len(f)==3; v=int(f[2]); assert v>=0; assert f[1] not in oracle or oracle[f[1]]==v; oracle[f[1]]=v
        elif tag=='RECORDED_GRAPH_END': end=True
    except (ValueError, AssertionError, IndexError): problems.append('Malformed or conflicting '+tag)
groups={x.removeprefix('root:').rsplit(':',1)[0] for x in roots}; missing=targets-groups
if missing:problems.append('Missing groups: '+','.join(sorted(missing)))
if not end:problems.append('Missing end marker')
if set(roots)!=set(oracle):problems.append('Root/oracle count mismatch')
if any(x not in roots and x not in nodes for x in edges) or any(y not in nodes for ys in edges.values() for y in ys):problems.append('Unresolved edge endpoints')
def reach(start, fact):
    starts=[x for x in roots if x.startswith('root:'+start+':')]; prev={s:None for s in starts}; q=collections.deque(starts)
    while q:
        x=q.popleft()
        if x in nodes and nodes[x][0].split('.')[-1]==fact:
            path=[]; cur=x
            while cur is not None: path.append({'id':cur,'name':nodes[cur][0] if cur in nodes else cur}); cur=prev[cur]
            return {'status':'RETAINED_NAME_MATCH_REVIEW_STATEMENT','path':path[::-1]}
        for y in edges.get(x,()):
            if y not in prev:prev[y]=x;q.append(y)
    return {'status':'NOT_FOUND_IN_RETAINED_GRAPH_ONLY','visited':len(prev)}
summary={'status':'INCOMPLETE_LOG' if problems else 'PARSED_RETAINED_GRAPH_ONLY','problems':problems,'root_count':len(roots),'group_count':len(groups),'node_count':len(nodes),'edge_count':sum(map(len,edges.values())),'oracle_counts':oracle,'trace_to_old_step':reach('ri_rc_b_supplied_trace_match','ri_rc_b_supplied_match') if not problems else None,'positive_control_factor_to_trace':reach('ri_if10_supplied_star_match','ri_rc_b_supplied_trace_match') if not problems else None,'complete_kernel_graph':False,'complete_axiom_audit':False}
print(json.dumps(summary,indent=2,ensure_ascii=False));sys.exit(1 if problems else 0)
