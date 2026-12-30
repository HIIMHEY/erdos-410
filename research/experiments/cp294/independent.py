"""Standalone rough-window elimination for cp294. Standard library, integer arithmetic."""
from collections import defaultdict, Counter
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from math import gcd, lcm, prod
import sys

# H = 16 + 1/D, an upper bound for the limiting total.
D = int(sys.argv[1])
assert D >= 2
H = 16*D+1
types = (2,4,6,10,12)


def log(*args):
    print(*args, flush=True)


@cache
def columns(a, f):
    rows = [i for i, g in enumerate(a) if g != f]
    return [tuple(c.count(i) for i in range(len(a)))
            for c in combinations_with_replacement(rows, f)
            if all(c.count(i) <= a[i]+16-sum(a) for i in rows)]


def can_reach(b, v, need, lo):
    # y>=lo entrywise, b.y<=16+1/D. Can v.y >= need hold?
    room = H-D*sum(x*f for x,f in zip(lo,b))
    if room < 0:
        return False
    debt = D*(need-sum(x*n for x,n in zip(lo,v)))
    return debt <= 0 or any(c*room >= h*debt for c,h in zip(v,b))


def screen(a,b,m):
    lo = [1]*len(b)
    for i,(e,row) in enumerate(zip(a,m)):
        if gcd(*row) != 1:
            return False
        if i and a[i-1] == e and m[i-1] == row:
            return False
        if sum(row) == 1:
            j = row.index(1)
            lo[j] = max(lo[j],e)
    for i,(e,row) in enumerate(zip(a,m)):
        if sum(c*x for c,x in zip(row,lo)) > 16-sum(a)+e:
            return False
        if not can_reach(b,row,e,lo):
            return False
        if e == 2:
            for f,s in zip(a,m):
                if f != 2 or s == row:
                    continue
                if all(x>=y and (x-y)%2==0 for x,y in zip(row,s)):
                    if not can_reach(b,tuple(x-3*y for x,y in zip(row,s)),0,lo):
                        return False
    # Subsets need only contain rows which are short at lo.
    need = [(e,r) for e,r in zip(a,m) if sum(x*y for x,y in zip(r,lo)) < e]
    for mask in range(1,1<<len(need)):
        if mask & (mask-1):
            s = [need[i] for i in range(len(need)) if mask>>i & 1]
            if not can_reach(b,tuple(map(sum,zip(*(r for _,r in s)))),sum(e for e,_ in s),lo):
                return False
    return True


def generate():
    shapes = [a for j in range(2,9) for a in combinations_with_replacement(types,j) if sum(a)<=16]
    log("height", H, D, "shapes", len(shapes))
    for a,b in product(shapes,repeat=2):
        cap = [e+16-sum(a) for e in a]
        pools = [columns(a,f) for f in b]
        if not all(pools):
            continue
        def extend(cols,ties,avail,odd):
            j = len(cols)
            if j == len(b):
                m = tuple(zip(*cols))
                if screen(a,b,m):
                    yield a,b,m
                return
            remain = sum(b[j+1:])
            for c in pools[j]:
                if j and b[j]==b[j-1] and cols[-1]>c:
                    continue
                if any(c[i-1]>c[i] for i in ties):
                    continue
                if any(x>z for x,z in zip(c,avail)):
                    continue
                left = tuple(i for i in odd if c[i]%2==0)
                if len(left)>remain:
                    continue
                yield from extend(cols+(c,), tuple(i for i in ties if c[i-1]==c[i]),
                                  tuple(z-x for z,x in zip(avail,c)),left)
        yield from extend((),tuple(i for i in range(1,len(a)) if a[i-1]==a[i]),cap,range(len(a)))


@cache
def permutations_for(b):
    return [p for p in permutations(range(len(b))) if tuple(b[i] for i in p)==b]


@cache
def possible(e,f):
    a,b,m = e
    bb,c,n = f
    assert b==bb
    scale = lcm(*b)
    lo = [max([1]+[g for g,row in zip(a,m) if row[j]==sum(row)==1]) for j in range(len(b))]
    # Transfer each lower bound on an intermediate coordinate forward one step.
    one = [1]*len(c)
    for perm in permutations_for(b):
        v = [n[i] for i in perm]
        if sum(max(sum(r),k*x) for r,k,x in zip(v,b,lo))>16:
            continue
        if any(not can_reach(c,r,k*x,one) for r,k,x in zip(v,b,lo)):
            continue
        for g,row in zip(a,m):
            w = [sum(t*y*(scale//k) for t,y,k in zip(row,col,b)) for col in zip(*v)]
            if sum(w)*D>(H+D*(g-sum(a)))*scale or not can_reach(c,w,g*scale,one):
                break
        else:
            return True
    return False


@cache
def lookup(e,u):
    tab = defaultdict(list)
    for x in range(1,u):
        y = sum(x**j for j in range(e+1)) % u
        if gcd(x*y,u)==1:
            tab[y].append(x)
    return tab


def relation(edge,u):
    a,b,m = edge
    choose = []
    for j,f in enumerate(b):
        vals = (x for xs in lookup(f,u).values() for x in xs)
        need = prod(l for l in {e+1 for e,row in zip(a,m) if row[j]} if u%l==0)
        choose.append([x for x in vals if (x-1)%need==0])
    maps = [lookup(e,u) for e in a]
    pairs = set()
    for y in product(*choose):
        rows = []
        for r,tab in zip(m,maps):
            group = tab.get(prod(z**k for z,k in zip(y,r))%u)
            if not group:
                break
            rows.append(group)
        else:
            target = tuple(sorted(zip(b,y)))
            for x in product(*rows):
                pairs.add((tuple(sorted(zip(a,x))),target))
    return pairs


def strip(edges,u):
    # Recompute both incoming and outgoing residue support after each round.
    graph = {e:relation(e,u) for e in edges}
    sizes = []
    for _ in range(40):
        sizes.append((len(graph),sum(map(len,graph.values()))))
        left = {x for rel in graph.values() for x,_ in rel}
        right = {y for rel in graph.values() for _,y in rel}
        nxt = {}
        for e,rel in graph.items():
            new = {(x,y) for x,y in rel if x in right and y in left}
            if new:
                nxt[e] = new
        if nxt==graph or not nxt:
            graph = nxt
            break
        graph = nxt
    log("mod",u,sizes,"left",len(graph))
    return list(graph),len(sizes)


def joint(edges,mods):
    # An edge must have adjacent edges whose end states match, per modulus.
    graph = {e:[relation(e,u) for u in mods] for e in edges}
    starts = defaultdict(list)
    for e in edges:
        starts[e[0]].append(e)
    sizes = []
    for _ in range(30):
        first = {e:[{x for x,y in rel} for rel in many] for e,many in graph.items()}
        last = {e:[{y for x,y in rel} for rel in many] for e,many in graph.items()}
        pred,succ = defaultdict(list),defaultdict(list)
        for e in graph:
            for f in starts[e[1]]:
                if f in graph and all(not x.isdisjoint(y) for x,y in zip(last[e],first[f])) and possible(e,f):
                    pred[f].append(e)
                    succ[e].append(f)
        sizes.append((len(graph),sum(map(len,succ.values()))))
        nxt = {}
        for e in graph:
            if not pred[e] or not succ[e]:
                continue
            keep = []
            for i,rel in enumerate(graph[e]):
                a = set().union(*(last[f][i] for f in pred[e]))
                b = set().union(*(first[f][i] for f in succ[e]))
                keep.append({(x,y) for x,y in rel if x in a and y in b})
            if all(keep):
                nxt[e] = keep
        if nxt==graph or not nxt:
            graph = nxt
            break
        graph = nxt
    log("joint",mods,sizes,"left",len(graph))
    return list(graph),len(sizes)


def main():
    edges = list(generate())
    log("raw matrices",len(edges))
    radius = 0
    stages = (3,5,7,9,3,5,7,4,(3,5,7),8,9,5,7,11,13,3,5,7,(3,5,7,11,13))
    for stage in stages:
        edges,cost = (joint if isinstance(stage,tuple) else strip)(edges,stage)
        radius += cost
        if not edges:
            break
    log("survivors",len(edges),"radius",radius)
    if edges:
        log(Counter((a,b) for a,b,m in edges).most_common(15))
        log(edges[:12])


if __name__=="__main__":
    main()
