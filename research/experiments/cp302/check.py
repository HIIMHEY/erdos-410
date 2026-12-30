"""Forward integer equations, independent of the graph generator. No packages."""
from itertools import product
from collections import defaultdict
from fractions import Fraction as F
def edges(m):
    unit=range(1,m)
    def U(n,x):
        return sum(x**i for i in range(n))%m
    cubes,first,last=[defaultdict(list) for _ in range(3)]
    for y in unit:
        cubes[pow(y,3,m)].append(y)
        first[U(5,y)].append(y)
        last[U(7,y)].append(y)
    out=set()
    pool=[(x,U(3,x)) for x in unit if U(3,x)]
    for (a,A),(b,B),(c,C),(d,D) in product(pool,repeat=4):
        if m==7 and (c!=1 or d!=1):
            continue
        for r in cubes[B*A*A*pow(C,-1,m)%m]:
            u,v=B*pow(r,-1,m)%m,A*pow(r,-1,m)%m
            if not U(5,u)*U(5,v)*U(7,r) or u*u*v*r**4%m!=D:
                continue
            assert (v*r%m,u*r%m,u*v*v%m)==(A,B,C)
            for letter,(i,j) in enumerate(product(range(2),repeat=2)):
                k,h=(a,b)[i],(a,b)[1-i]
                l,g=(c,d)[j],(c,d)[1-j]
                for start in product(first[k*k*l%m],first[h*h*g%m],last[c*d%m]):
                    out.add((start,letter,(u,v,r)))
    return out
def prune(arcs):
    rounds=0
    while arcs:
        live={x for x,j,y in arcs}&{y for x,j,y in arcs}
        nxt={(x,j,y) for x,j,y in arcs if x in live and y in live}
        if len(nxt)==len(arcs):
            break
        rounds+=1
        arcs=nxt
    return rounds,arcs
def verify():
    graph={((),i,()) for i in range(4)}
    radius=0
    for m in (7,11,19,29):
        allowed={i for x,i,y in graph}
        raw=edges(m)
        a,side=prune({e for e in raw if e[1] in allowed})
        b,graph=prune({(x+(u,),i,y+(v,)) for x,i,y in graph for u,j,v in side if i==j})
        radius+=a+b
        print(m,'all B arcs',len(raw),'local filter',len(side),'product',len(graph),'radius',radius)
    assert not graph and radius<=29
    print('No 59 consecutive aligned BAB blocks')
    for y in ((F(1),F(5,3),F(1)),(F(5,3),F(1),F(1)),(F(1),F(1),F(13,9))):
        u,v,r=y
        x=((v+r)/2,(u+r)/2,(u+2*v+2*r)/2,(2*u+v+2*r)/2)
        assert 4*u+4*v+6*r==F(50,3)
        assert min(x[2]+x[j]-sum(y) for j in (0,1,3))>=F(1,6)
        assert min((x[2]+x[j])*F(98,100)-sum(y) for j in (0,1,3))>0
    print('AB2 selected radical margins positive at all three vertices')
if __name__=='__main__':
    verify()
