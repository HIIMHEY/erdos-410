"""Try periodic labelled words. Letter order runs backwards B <- A <- B."""
from pathlib import Path
from runpy import run_path
from fractions import Fraction as F
from itertools import product
lib=run_path(str(Path(__file__).with_name('labels.py')))
local,mat,AB,configs,keep=[lib[k] for k in ('local','mat','AB','configs','keep')]
BA=[ba for ij,ba in configs()]
def step(u,i):
    y=(u,F(8,3)-u,F(1))
    x=tuple(z/2 for z in mat(AB,y))
    return mat(BA[i],x)[0]/4,x,y
def real(w):
    def residual(u):
        s=u
        for i in w:
            s=step(s,i)[0]
        return s-u
    u=residual(0)/(residual(0)-residual(1))
    ans=[]
    for i in w:
        u,x,y=step(u,i)
        if min(x+y)<1 or len(set(x))<4 or len(set(y))<3:
            return []
        ans.append((x,y))
    return ans
def trim(edges):
    all_arcs=set.union(*edges)
    while True:
        s={u for u,v in all_arcs}&{v for u,v in all_arcs}
        a={(u,v) for u,v in all_arcs if u in s and v in s}
        if len(a)==len(all_arcs):
            break
        all_arcs=a
    return [e&all_arcs for e in edges]
def passes(edges,w):
    arcs=edges[w[0]]
    for k in w[1:]:
        adj={}
        for x,y in edges[k]:
            adj.setdefault(y,set()).add(x)
        arcs={(x,z) for y,z in arcs for x in adj.get(y,())}
        if not arcs:
            return 0
    return keep(arcs)
if __name__=="__main__":
    words=[w for n in range(1,8) for w in product(range(4),repeat=n)
           if all(w<w[i:]+w[:i] for i in range(1,n))]
    for m in (7,19,11,13,23,29,31,17,3,5,9,25,27,2,4,8,16):
        edges=trim(local(m,True))
        words=[w for w in words if passes(edges,w)]
        print(m,list(map(len,edges)),len(words),words[:3],flush=True)
        if not words:
            break
    candidates=[w for w in words if real(w)]
    print("feasible",len(candidates),candidates[:4])
    if candidates:
        for x,y in real(candidates[0]):
            print("x",*x,"y",*y)
