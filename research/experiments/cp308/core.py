"""Look for a recurrent relative word. Restrict to the interiors of components."""
from pathlib import Path
from runpy import run_path
from collections import defaultdict,Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
import json,sys,time
folder=Path(__file__).resolve().parent
lib=run_path(str(folder/'height.py'))
mod=run_path(str(folder/'align.py'))
def cycles(edges):
    reach=defaultdict(set)
    for a,b,_ in edges:
        reach[a].add(b)
    for k in list(reach):
        for v in list(reach):
            if k in reach[v]:
                reach[v].update(reach[k])
    return {e for e in edges if e[0] in reach[e[1]]}

def save(edges,key):
    raw=json.dumps(sorted(edges),separators=(',',':')).encode()
    print(key,'count',len(edges),sha256(raw).hexdigest(),flush=True)
    (folder/(key+'.json')).write_bytes(raw)

def run(key,height):
    start=time.monotonic()
    lib['lib']['join_trim'].__globals__['adjacent']=cache(lambda u,v:lib['adjacent'](u,v,height=height))
    edges=lib['enumerate_edges'](17,height)
    lib['report']('all',edges)
    save(edges,key+'initial')
    for i,stage in enumerate([(3,5,7,9),(3,5,7,9,11),(3,5,7,9,11,13)]):
        edges=cycles(edges)
        lib['report']('cycles',edges)
        for m in stage:
            edges,r=lib['modulus_trim'](edges,m)
            lib['report']('peel '+str(m),edges,r)
            edges=cycles(edges)
        if not edges:
            break
        save(edges,key+'m'+str(i))
        edges,r=lib['join_trim'](edges,stage)
        lib['report']('joint',edges,r)
        edges=cycles(edges)
        save(edges,key+'j'+str(i))
        print('elapsed',int(time.monotonic()-start),flush=True)
        if len(edges)>1200 or not edges:
            break
        if len(edges)<150:
            edges,r=mod['joint'](sorted(edges),stage)
            edges=cycles(edges)
            save(edges,key+'a'+str(i))
    print(Counter((e[0],e[1]) for e in edges).most_common(15))

if __name__=='__main__':
    key=sys.argv[1]
    with (folder/(key+'.log')).open('w',encoding='ascii',buffering=1) as stream:
        sys.stdout=stream
        run(key,F(sys.argv[2]))
