"""Conservative exact upper relaxation for the relative height problem."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import gcd,prod
from pathlib import Path
from runpy import run_path
import sys,json,hashlib

folder=Path(__file__).resolve().parent
audit=folder.parent/'cp301_audit'/'independent_windows.py'
lib=run_path(str(audit))
for name in ('allocations','factors','partitions','unary_lower','canonical','linear_conditions','report','component_trim','modulus_trim','join_trim','feasible','adjacent'):
    globals()[name]=lib[name]

@cache
def blocks(e,b,row):
    """Return possible ordered decompositions into cyclotomic packets."""
    if e not in (8,14):
        return ((),)
    orders=(3,9) if e==8 else (3,5,15)
    degrees=(2,6) if e==8 else (2,4,8)
    live=[i for i,c in enumerate(row) if c]
    if len(live)<len(orders):
        return ()
    result=[]
    for choices in product(range(len(orders)),repeat=len(live)):
        if len(set(choices))!=len(orders):
            continue
        if any(gcd(orders[k],b[i]+1)>1 for i,k in zip(live,choices)):
            continue
        pieces=tuple(tuple(c if j in live and choices[live.index(j)]==k else 0 for j,c in enumerate(row)) for k in range(len(orders)))
        if all(gcd(*r)==1 for r in pieces):
            result.append(tuple(zip(degrees,pieces)))
    return tuple(result)

def feasible_edge(a,b,rows,height):
    opts=[blocks(e,b,row) for e,row in zip(a,rows)]
    if not all(opts):
        return False
    lo=unary_lower(a,b,rows)
    for split in product(*opts):
        cond=list(linear_conditions(a,rows))
        for e,row,parts in zip(a,rows,split):
            for d,piece in parts:
                diff=tuple(e*c-d*r for c,r in zip(piece,row))
                cond.extend(((diff,0),(tuple(-c for c in diff),0)))
        if feasible(b,lo,cond,height):
            return True
    return False

def enumerate_edges(cap,height):
    """Column DFS of cp301 with a variable row cap, exact factor partition and LP."""
    shapes=sorted(s for s in partitions(cap) if len(s)>=2)
    print('cap',cap,'height',height,'shapes',len(shapes),flush=True)
    out=set()
    for a in shapes:
        room0=tuple(cap-sum(a)+e for e in a)
        for b in shapes:
            pools=[allocations(tuple(c if any((f+1)%p for p in factors(e+1))
                                     else 0 for c,e in zip(room0,a)),f) for f in b]
            if any(not p for p in pools):
                continue
            tails=[sum(b[j:]) for j in range(len(b)+1)]
            same=tuple(i for i in range(1,len(a)) if a[i]==a[i-1])
            def dfs(cols,room,ties,odd):
                j=len(cols)
                if j==len(b):
                    if ties or not all(odd):
                        return
                    rows=tuple(zip(*cols))
                    if all(gcd(*row)==1 for row in rows) and feasible_edge(a,b,rows,height):
                        out.add((a,b,canonical(a,b,rows)))
                    return
                if odd.count(False)>tails[j]:
                    return
                for col in pools[j]:
                    if j and b[j-1]==b[j] and col<cols[-1]:
                        continue
                    if any(c>r for c,r in zip(col,room)) or any(col[i-1]>col[i] for i in ties):
                        continue
                    dfs(cols+(col,),tuple(r-c for r,c in zip(room,col)),
                        tuple(i for i in ties if col[i-1]==col[i]),
                        tuple(z or bool(c%2) for z,c in zip(odd,col)))
            dfs((),room0,same,(False,)*len(a))
    return out

def stages(cap,height):
    print('cp301 module SHA256',hashlib.sha256(audit.read_bytes()).hexdigest(),flush=True)
    env=lib['join_trim'].__globals__
    env['adjacent']=cache(lambda u,v: adjacent(u,v,height=height))
    edges=enumerate_edges(cap,height)
    report('enumeration',edges)
    edges,singles=component_trim(edges)
    report('shapes',edges,singles)
    joints=0
    for i,(stage,mods) in enumerate([((3,5,7,3,5,7,9,3,5,7),(3,5,7,9)),((4,8,11,13,3,5,7,9,11,13),(3,5,7,9,11,13))]):
        for m in stage:
            edges,r=modulus_trim(edges,m)
            singles+=r
            report('mod '+str(m),edges,r)
        edges,r=join_trim(edges,mods)
        joints+=r
        report('joint',edges,r)
        print('radius',singles,joints,singles+2*joints,flush=True)
        if not edges:
            break
    print('remaining',sorted(edges) if len(edges)<50 else len(edges),flush=True)
    return edges,singles+2*joints

if __name__=='__main__':
    cap=int(sys.argv[1])
    height=F(sys.argv[2])
    edges,radius=stages(cap,height)
    if len(sys.argv)>3:
        (folder/sys.argv[3]).write_text(json.dumps(sorted(edges),separators=(',',':')),encoding='ascii')
