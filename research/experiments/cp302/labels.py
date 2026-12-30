"""Exact AB[1] label search. Python 3.12, no packages, no writes."""
from fractions import Fraction as F
from itertools import product
from math import prod, gcd
from collections import defaultdict
from pathlib import Path
from runpy import run_path
lib=run_path(str(Path(__file__).resolve().parents[1]/"cp301_audit"/"independent_windows.py"))
A,B,preimages,residues,factors=[lib[k] for k in ("A","B","preimages","residues","factors")]
AB=((0,1,1),(1,0,1),(1,2,0),(2,1,4))
def configs():
    for i,j in product(range(2),repeat=2):
        b1=tuple(2*(k==i)+(k==2+j) for k in range(4))
        b2=tuple(2*(k==1-i)+(k==3-j) for k in range(4))
        yield (i,j),(b1,b2,(0,0,1,1))
def mat(m,x):
    return tuple(sum(u*v for u,v in zip(r,x)) for r in m)
def sol(ba):
    def residual(u):
        return mat(ba,mat(AB,(u,F(8,3)-u,F(1))))[0]-8*u
    u=residual(0)/(residual(0)-residual(1))
    y=(u,F(8,3)-u,F(1))
    x=tuple(z/2 for z in mat(AB,y))
    assert mat(ba,x)==tuple(e*v for e,v in zip(B,y))
    assert sum(e*v for e,v in zip(A,x))==F(50,3)
    return x,y
def keep(arcs):
    while arcs:
        src={u for u,v in arcs}
        dst={v for u,v in arcs}
        trim={(u,v) for u,v in arcs if u in dst and v in src}
        if trim==arcs:
            break
        arcs=trim
    return len(arcs)
def local(m,return_edges=False):
    prime,=factors(m)
    tables=[preimages(e,m) for e in B]
    edges={ij:set() for ij,ba in configs()}
    for x,y in residues((A,B,AB),m,named=True):
        if prime==5 and any(xi%5!=1 for xi in x):
            continue
        if prime==7 and any(xi%7!=1 for xi in x[2:]):
            continue
        for ij,ba in configs():
            values=[prod(a**b for a,b in zip(x,r))%m for r in ba]
            for z in product(*(t.get(v,()) for t,v in zip(tables,values))):
                edges[ij].add((z,y))
    if return_edges:
        return [edges[ij] for ij,ba in configs()]
    return [keep(edges[ij]) for ij,ba in configs()]
if __name__=="__main__":
    for ij,ba in configs():
        x,y=sol(ba)
        print(ij,"x",*x,"y",*y,"feasible distinct",min(x+y)>=1 and len(set(x))==4 and len(set(y))==3)
    for m in (2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31):
        print("mod",m,"trimmed B-to-B arc counts",local(m),flush=True)
