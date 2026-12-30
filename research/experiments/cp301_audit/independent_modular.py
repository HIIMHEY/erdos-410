"""Audit cp296/cp298 modular witnesses and the role of label assignments."""

from collections import defaultdict
from itertools import permutations, product
from math import prod
from pathlib import Path
from runpy import run_path

lib = run_path(str(Path(__file__).with_name("independent_windows.py")))
A,B = lib["A"],lib["B"]
residues,preimages,factors = (lib[n] for n in ("residues","preimages","factors"))
AB1 = ((0,1,1),(1,0,1),(1,2,0),(2,1,4))
BA1 = ((2,0,0,1),(0,2,1,0),(0,0,1,1))
AB2 = ((0,1,1),(1,0,1),(1,2,2),(2,1,2))
BA2 = ((0,1,1,1),(1,0,1,1),(1,1,0,0))


def recurrent(ab,ba):
    while True:
        u1 = {a for a, _ in ab}
        v1 = {b for _, b in ab}
        u2 = {a for _, a in ba}
        v2 = {b for b, _ in ba}
        u,v = u1 & u2, v1 & v2
        reduced_ab = {(a,b) for a,b in ab if a in u and b in v}
        reduced_ba = {(b,a) for b,a in ba if a in u and b in v}
        if len(reduced_ab)==len(ab) and len(reduced_ba)==len(ba):
            return u,v
        ab,ba = reduced_ab,reduced_ba


def flex_1():
    for m in (2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31):
        ab=set(residues((A,B,AB1),m))
        ba=set(residues((B,A,BA1),m))
        u,v=recurrent(ab,ba)
        assert len(u) and len(v)
        print("AB1/BA1 mod",m,"permutation relaxation, recurrent A/B",len(u),len(v),flush=True)


def setup_ba(xs, height_alignment):
    for x in xs:
        if height_alignment:
            # BA2 row 3 must consume the two largest log coordinates from AB2.
            gs = {hi+lo for hi in permutations(x[2:]) for lo in permutations(x[:2])}
            ak = tuple(sorted(x[:2])),tuple(sorted(x[2:]))
        else:
            gs = set(permutations(x))
            ak = tuple(sorted(x))
        for p in gs:
            yield ak, p


def flex_2(m, order_rule, height_alignment):
    def akey(x):
        return (tuple(sorted(x[:2])),tuple(sorted(x[2:]))) if height_alignment else tuple(sorted(x))
    def bkey(y):
        return tuple(sorted(y[:2])) + (y[2],)
    def polytables(e):
        return {x:z for z,xs in preimages(e,m).items() for x in xs}

    ab_named=set(residues((A,B,AB2),m,named=True,order_rule=order_rule))
    ab={(akey(x),bkey(y)) for x,y in ab_named}
    bc={b for _,b in ab}
    q, = factors(m)
    u5,u7=polytables(4),polytables(6)
    ends=defaultdict(set)
    for b in bc:
        ends[tuple(p[y] for p,y in zip((u5,u5,u7),b))].add(b)
        bswap=(b[1],b[0],b[2])
        ends[tuple(p[y] for p,y in zip((u5,u5,u7),bswap))].add(b)
    ba=set()
    for ak,x in setup_ba({x for x,_ in ab_named},height_alignment):
        if order_rule and (q==5 and any(z%5!=1 for z in x)
                           or q==7 and any(z%7!=1 for z in x[:2])):
            continue
        vv=tuple(prod(a for a,i in zip(x,r) if i) % m for r in BA2)
        for bk in ends.get(vv,()):
            ba.add((bk,ak))
    return recurrent(ab,ba)


if __name__=="__main__":
    flex_1()
    for mod in (4,8,16,32,9,27,25,49):
        u,v=flex_2(mod,False,False)
        uh,vh=flex_2(mod,True,True)
        print("AB2/BA2 mod",mod,"unordered recurrent A/B",len(u),len(v),
              "order and height aligned A/B",len(uh),len(vh),flush=True)
