"""Exact residue propagation with a common middle permutation at each pair."""
from collections import defaultdict,Counter
from itertools import product,permutations,groupby
from math import gcd,prod
from functools import cache
from pathlib import Path
import json,sys,hashlib

folder=Path(__file__).resolve().parent
def tuples(v):
    return tuple(map(tuples,v)) if isinstance(v,list) else v
def read(name):
    return tuples(json.loads((folder/(name+'.json')).read_bytes()))

@cache
def perms(shape):
    cells=(tuple(c) for _,c in groupby(range(len(shape)),shape.__getitem__))
    return tuple(sum(p,()) for p in product(*(permutations(c) for c in cells)))

@cache
def inverse(e,m):
    d=defaultdict(list)
    for x in range(1,m):
        u=sum(pow(x,k,m) for k in range(e+1))%m
        if gcd(x*u,m)==1:
            d[u].append(x)
    return dict(d)
def exponent(label):
    return label[0] if isinstance(label,tuple) else label
def relations(edge,m):
    a,b,rows=edge
    a,b=tuple(map(exponent,a)),tuple(map(exponent,b))
    l=next(i for i in range(2,m+1) if m%i==0)
    def power(n):
        while n%l==0:
            n//=l
        return n==1
    tables=[inverse(e,m) for e in a]
    pools=[]
    for j,f in enumerate(b):
        one=any(power(e+1) and r[j] for e,r in zip(a,rows))
        pools.append([x for group in inverse(f,m).values() for x in group if not one or x%l==1])
    # Order rows by the length of the assigned prefix needed to evaluate them.
    idx=sorted(range(len(a)),key=lambda i:sum(bool(x) for x in rows[i]))
    order=[]
    for i in idx:
        for j,c in enumerate(rows[i]):
            if c and j not in order:
                order.append(j)
    finish=[[] for _ in b]
    for i,r in enumerate(rows):
        nonzero=[(j,c) for j,c in enumerate(r) if c]
        finish[max(order.index(j) for j,c in nonzero)].append((i,nonzero))
    y=[0]*len(b)
    choices=[()]*len(a)
    def rec(k):
        if k==len(order):
            for x in product(*choices):
                yield x,tuple(y)
            return
        j=order[k]
        for y[j] in pools[j]:
            for i,cells in finish[k]:
                val=prod(y[col]**e for col,e in cells)%m
                choices[i]=tables[i].get(val)
                if not choices[i]:
                    break
            else:
                yield from rec(k+1)
    return set(rec(0))

def permuted(y,perm):
    return tuple(y[i] for i in perm)

def joint(edges,mods,allowed=None):
    src=defaultdict(list)
    for i,e in enumerate(edges):
        src[e[0]].append(i)
    pairs=[(i,j,p,tuple(p.index(k) for k in range(len(p)))) for i,e in enumerate(edges)
           for j in src[e[1]] for p in perms(e[1])]
    print('input',len(edges),'alignments',len(pairs),flush=True)
    if allowed is not None:
        pairs=[(i,j,p,b) for i,j,p,b in pairs if allowed(edges[i],edges[j],b)]
        print('after height',len(pairs),flush=True)
    rel={}
    for m in mods:
        rel[m]=[relations(e,m) for e in edges]
        print('mod',m,'total',sum(map(len,rel[m])),flush=True)
    rounds=0
    while pairs:
        ns=len(pairs)
        before=sum(sum(map(len,v)) for v in rel.values())
        xy={}
        for m in mods:
            X=[{x for x,y in r} for r in rel[m]]
            Y=[{y for x,y in r} for r in rel[m]]
            xy[m]=X,Y
            pairs=[(i,j,p,b) for i,j,p,b in pairs if any(permuted(y,p) in X[j] for y in Y[i])]
        for m in mods:
            X,Y=xy[m]
            left=defaultdict(set)
            right=defaultdict(set)
            for i,j,p,b in pairs:
                for y in Y[i]:
                    x=permuted(y,p)
                    if x in X[j]:
                        left[j].add(x)
                        right[i].add(y)
            rel[m]=[{(x,y) for x,y in r if x in left[i] and y in right[i]} for i,r in enumerate(rel[m])]
        alive={i for i in range(len(edges)) if all(rel[m][i] for m in mods)}
        pairs=[e for e in pairs if e[0] in alive and e[1] in alive]
        after=sum(sum(map(len,v)) for v in rel.values())
        print('round',rounds+1,'edges',len(alive),'pairs',len(pairs),'states',after,flush=True)
        rounds+=1
        if ns==len(pairs) and before==after:
            break
    if not pairs:
        # If the preceding supports were all lost, trim one further edge.
        return [],rounds+1
    return [edges[i] for i in sorted(alive)],rounds

def run(name,mods):
    edges=read(name)
    kept,r=joint(edges,mods)
    raw=json.dumps(sorted(kept),separators=(',',':')).encode()
    print('radius <=',2*r,'count',len(kept),'digest',hashlib.sha256(raw).hexdigest())
    (folder/(name+'_a.json')).write_bytes(raw)

if __name__=='__main__':
    with (folder/(sys.argv[1]+'_a.log')).open('w',encoding='ascii',buffering=1) as stream:
        sys.stdout=stream
        run(sys.argv[1],list(map(int,sys.argv[2:])))
