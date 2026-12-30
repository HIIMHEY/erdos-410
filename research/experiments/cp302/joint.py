"""Intersect cyclic support using the same assignment at every modulus."""
from pathlib import Path
from runpy import run_path
lib=run_path(str(Path(__file__).with_name('period.py')))
local,trim=lib["local"],lib["trim"]
def shorten(edges):
    r=0
    while True:
        src={x for e in edges for x,y in e}
        dst={y for e in edges for x,y in e}
        nxt=[{(x,y) for x,y in e if x in dst and y in src} for e in edges]
        if nxt==edges:
            return r,nxt
        r+=1
        edges=nxt
if __name__=="__main__":
    edges=[{((),())} for i in range(4)]
    radius=0
    for m in (7,11,19,29,13,17,23,31):
        b=local(m,True)
        s,b=shorten([a if t else set() for a,t in zip(b,edges)])
        print(m,'per-letter local sizes',list(map(len,b)),'rounds',s)
        if sum(len(s)*len(t) for s,t in zip(b,edges))>2000000:
            break
        j,edges=shorten([{((x,u),(y,v)) for x,y in z for u,v in t} for z,t in zip(edges,b)])
        radius+=s+j
        print('joint',list(map(len,edges)),'rounds',j,'total radius',radius,flush=True)
        if not any(edges):
            break
