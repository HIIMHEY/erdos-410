"""Same middle permutation for the residue and height tests."""
from pathlib import Path
from runpy import run_path
from functools import cache
from collections import Counter
from fractions import Fraction as F
import sys
folder=Path(__file__).resolve().parent
a=run_path(str(folder/'align.py'))
core=run_path(str(folder/'core.py'))
g=core['lib']['lib']
pull,lin,lo,feas=(g[n] for n in ('pull','linear_conditions','unary_lower','feasible'))

@cache
def layers(edge):
    a,b,m=edge
    return tuple(tuple(F(t,e) for t in row) for row,e in zip(m,a)),tuple(lin(a,m)),lo(a,b,m)

def allowed(e,f,back):
    # x_f[i]=y_e[p[i]], so y_e[k]=x_f[back[k]]
    a,b,m=e
    d,c,n=f
    assert b==d
    left=layers(e)[1]
    mid,right,low=layers(f)
    aligned=tuple(mid[i] for i in back)
    cond=(*right,*((pull(row,aligned),t) for row,t in left))
    return feas(c,low,cond,height)

def run(key):
    edges=a['read'](key)
    for i,mods in enumerate(((3,5,7,9),(3,5,7,9,11),(3,5,7,9,11,13))):
        edges,r=a['joint'](sorted(edges),mods,allowed)
        core['save'](edges,key+'p'+str(i))
        print('radius',2*r,flush=True)
        if not edges or (i==0 and len(edges)>170):
            break
    print(Counter((e[0],e[1]) for e in edges).most_common(10))

if __name__=='__main__':
    height=F(sys.argv[2])
    with (folder/(sys.argv[1]+'p.log')).open('w',encoding='ascii',buffering=1) as stream:
        sys.stdout=stream
        run(sys.argv[1])
