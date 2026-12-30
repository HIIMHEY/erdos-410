"""Relative integer windows with no constant absolute tolerance on the logs."""
from runpy import run_path
from pathlib import Path
from itertools import combinations
from functools import cache
from math import gcd
import sys,json,hashlib
folder=Path(__file__).resolve().parent
lib=folder.parent/'cp290'/'verify_integer_s18_s20.py'
g=run_path(str(lib))
env=g['run_s'].__globals__

@cache
def strict(v,items):
    if sum(1 for e,w,m in items if e==2 and w<v)>1:
        return False
    for e,k in {(e,m) for e,w,m in items}:
        counts=[1]+[0]*(k*v-1)
        for f,w,m in items:
            if f==e and m>=k:
                for i in range(w,len(counts)):
                    counts[i]+=counts[i-w]
        if sum(counts)>e+1:
            return False
    return True

def cols(v,A,col):
    return strict(v,tuple((e,w,m) for (e,w),m in zip(A,col) if m))

def rows(A,B,M):
    if any(gcd(*r)>1 for r in M):
        return False
    for i,j in combinations([i for i,(e,w) in enumerate(A) if e==2],2):
        x,y=A[i][1],A[j][1]
        diff=[b-a for a,b in zip(M[i],M[j])]
        if all(t%2==0 for t in diff):
            if sum(max(0,t//2)*v for t,(_,v) in zip(diff,B))<x:
                return False
            if min(diff)>=0 and y<3*x:
                return False
    return True

def save(edges,s,step):
    print(step,len(edges),hashlib.sha256(json.dumps(sorted(edges),separators=(',',':')).encode()).hexdigest(),flush=True)
    (folder/f's{s}_{step}.json').write_text(json.dumps(sorted(edges),separators=(',',':')),encoding='ascii')

def run(s):
    env['quad_square_parity_ok']=rows
    env['column_passes']=cols
    sh=g['all_shapes'](s)
    edges=[(a,b,m) for a in sh for b in sh for m in g['enumerate_matrices_row_based'](a,b)]
    print('module',hashlib.sha256(lib.read_bytes()).hexdigest(),flush=True)
    print('total',s,'shapes',len(sh),'edges',len(edges),flush=True)
    r=0
    while edges:
        live={a for a,b,m in edges}&{b for a,b,m in edges}
        ee=[e for e in edges if e[0] in live and e[1] in live]
        if len(ee)==len(edges):
            break
        edges=ee
        r+=1
    print('shapes',len(edges),'radius',r,flush=True)
    for i,(stage,mods) in enumerate([((3,5,3,7,5,3,9,3,5,7),(3,5,7,9)),((4,8,11,3,5,7,13,11,3,5,7),(3,5,7,8,9,11,13))]):
        for mod in stage:
            if not edges:
                break
            edges,h=g['peel'](edges,mod)
            r+=len(h)-1
            print(mod,len(edges),'rounds',len(h)-1,flush=True)
        if edges:
            edges,h=g['joint_stitch'](edges,mods)
            r+=2*len(h)
            print('joint',len(edges),len(h),'radius',r,flush=True)
        save(edges,s,i)
        if len(edges)>3000 or not edges:
            return

if __name__=='__main__':
    with (folder/f'slots{sys.argv[1]}.log').open('w',encoding='ascii',buffering=1) as stream:
        sys.stdout=stream
        run(int(sys.argv[1]))
