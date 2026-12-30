"""Independent cp296/cp298 finite window audit.

Uses integer allocations, a canonical representative found by sorting one
side for each permutation of the other, and exact simplex-vertex clipping.
No imports from the submitted solvers.
"""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import combinations, groupby, permutations, product
from math import factorial, gcd, prod
import json
import time

H = F(50, 3)
A = (2, 2, 2, 2)
B = (4, 4, 6)


def partitions(cap, minimum=2):
    yield ()
    for e in range(minimum, cap + 1, 2):
        for rest in partitions(cap - e, e):
            yield (e,) + rest


@cache
def factors(n):
    return tuple(p for p in range(2, n + 1)
                 if n % p == 0 and all(p % i for i in range(2, p)))


@cache
def allocations(caps, total):
    if not caps:
        return ((),) if total == 0 else ()
    return tuple((v,) + tail for v in range(max(0, total - sum(caps[1:])),
                                            min(total, caps[0]) + 1)
                 for tail in allocations(caps[1:], total - v))


@cache
def cells(shape):
    return tuple(tuple(g) for _, g in groupby(range(len(shape)), shape.__getitem__))


@cache
def permutations_of_shape(shape):
    return tuple(sum(seq, ()) for seq in product(*(permutations(c) for c in cells(shape))))


def sorting_order(shape, keys):
    return tuple(i for c in cells(shape) for i in sorted(c, key=keys.__getitem__))


def canonical(a, b, rows):
    if prod(factorial(len(c)) for c in cells(a)) <= prod(factorial(len(c)) for c in cells(b)):
        def representative(order):
            block = tuple(rows[i] for i in order)
            cols = sorting_order(b, tuple(zip(*block)))
            return tuple(tuple(row[j] for j in cols) for row in block)
        return min(map(representative, permutations_of_shape(a)))
    def representative(order):
        block = tuple(tuple(r[j] for j in order) for r in rows)
        return tuple(block[i] for i in sorting_order(a, block))
    return min(map(representative, permutations_of_shape(b)))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def ratio_vectors(a, rows):
    for i, j in permutations([i for i, e in enumerate(a) if e == 2], 2):
        if all(x >= y and (x - y) % 2 == 0 for x, y in zip(rows[i], rows[j])):
            yield tuple(x - 3 * y for x, y in zip(rows[i], rows[j]))


def linear_conditions(a, rows, abc=False):
    yield from zip(rows, a)
    yield from ((v, 0) for v in ratio_vectors(a, rows))
    if abc:
        for e, row in zip(a, rows):
            yield tuple((m - e * (m - 1)) if m else 0 for m in row), 0


def feasible(b, lo, constraints, height=H):
    """Intersect a simplex with exact affine halfspaces.

    The remaining height may all be allocated because every original
    inequality is homogeneous or has a nonnegative constant on the right.
    A vertex of a cut polytope is an old retained vertex or an intersection
    of the cut with an old edge. Joining *all* mixed pairs is sufficient:
    extra points lie in the intersection and cannot change its convex hull.
    """
    slack = height - dot(b, lo)
    if slack < 0:
        return False
    vectors = []
    for row, need in constraints:
        gap = dot(row, lo) - need
        values = tuple(gap + slack * F(c, f) for c, f in zip(row, b))
        if max(values) < 0:
            return False
        if min(values) < 0:
            vectors.append(values)
    if not vectors:
        return True
    # Store the affine function values. Further cuts can be made directly
    # in this image of the simplex. At each cut discard the used coordinate.
    vertices = set(zip(*vectors))
    while vertices:
        if any(all(z >= 0 for z in v) for v in vertices):
            return True
        j = min(range(len(next(iter(vertices)))),
                key=lambda j: sum(v[j] > 0 for v in vertices)
                * sum(v[j] < 0 for v in vertices))
        pos = [v for v in vertices if v[j] > 0]
        neg = [v for v in vertices if v[j] < 0]
        keep = {v[:j] + v[j+1:] for v in vertices if v[j] >= 0}
        for x, y in product(pos, neg):
            keep.add(tuple((x[j]*u - y[j]*v) / (x[j] - y[j])
                           for i, (v, u) in enumerate(zip(x, y)) if i != j))
        vertices = keep
    return False


def unary_lower(a, b, rows):
    lo = [1] * len(b)
    for e, row in zip(a, rows):
        if sum(row) == 1:
            j = row.index(1)
            lo[j] = max(lo[j], e)
    return tuple(lo)


def enumerate_matrices(shapes):
    out = set()
    for a in shapes:
        cap = tuple(16 - sum(a) + e for e in a)
        for b in shapes:
            pools = [allocations(tuple(c if any((f + 1) % p for p in factors(e + 1))
                                       else 0 for c, e in zip(cap, a)), f) for f in b]
            if any(not p for p in pools):
                continue
            tails = [sum(b[j:]) for j in range(len(b) + 1)]
            same_row = tuple(i for i in range(1, len(a)) if a[i] == a[i-1])

            def descend(cols, room, ties, odd):
                j = len(cols)
                if j == len(b):
                    if ties or not all(odd):
                        return
                    rows = tuple(zip(*cols))
                    if any(gcd(*row) != 1 for row in rows):
                        return
                    lo = unary_lower(a, b, rows)
                    if feasible(b, lo, linear_conditions(a, rows)):
                        out.add((a, b, canonical(a, b, rows)))
                    return
                if odd.count(False) > tails[j]:
                    return
                for col in pools[j]:
                    if j and b[j-1] == b[j] and col < cols[-1]:
                        continue
                    if any(col[i] > room[i] for i in range(len(a))):
                        continue
                    if any(col[i-1] > col[i] for i in ties):
                        continue
                    descend(cols+(col,), tuple(r-c for r,c in zip(room,col)),
                            tuple(i for i in ties if col[i-1] == col[i]),
                            tuple(z or bool(c % 2) for z,c in zip(odd,col)))

            descend((), cap, same_row, (False,) * len(a))
    return out


def abc_filter(edge):
    a, b, rows = edge
    return feasible(b, unary_lower(a, b, rows), linear_conditions(a, rows, True))


def pull(row, expr):
    return tuple(dot(row, col) for col in zip(*expr))


@cache
def adjacent(left, right, abc=False, height=H):
    a, b, rows = left
    source, c, nxt = right
    assert b == source
    # A conservative skip for a large equal-exponent symmetry group, used
    # only for cp296/cp298's ordinary two-edge filter.
    if not abc and prod(factorial(len(cel)) for cel in cells(b)) > 720:
        return True
    lo = unary_lower(b, c, nxt)
    middle = tuple(tuple(F(x,e) for x in row) for row,e in zip(nxt,b))
    cond_left = tuple(linear_conditions(a,rows,abc))
    cond_right = tuple(linear_conditions(b,nxt,abc))
    for order in permutations_of_shape(b):
        aligned = tuple(middle[i] for i in order)
        lower = tuple(max(e, dot(nxt[i],lo)) for i, e in enumerate(b))
        if sum(lower) > height:
            return False
        conditions = (*cond_right, *((pull(v,aligned), need) for v,need in cond_left))
        if feasible(c,lo,conditions,height):
            return True
    return False


@cache
def preimages(e, m):
    out = defaultdict(list)
    for x in range(1,m):
        if gcd(x,m) == 1:
            y = sum(pow(x,j,m) for j in range(e+1)) % m
            if gcd(y,m) == 1:
                out[y].append(x)
    return dict(out)


def residues(edge, m, named=False, order_rule=True):
    a,b,rows = edge
    prime, = factors(m)
    forced = tuple(any(row[j] and factors(e+1) == (prime,)
                       for e,row in zip(a,rows)) for j in range(len(b)))
    targets = [tuple(y for group in preimages(f,m).values() for y in group
                     if not (order_rule and need) or y % prime == 1)
               for f,need in zip(b,forced)]
    tables = tuple(preimages(e,m) for e in a)
    for y in product(*targets):
        lifts = [table.get(prod(pow(v,k,m) for v,k in zip(y,row)) % m, ())
                 for table,row in zip(tables,rows)]
        for x in product(*lifts):
            if named:
                yield x, y
            else:
                yield (tuple(sorted(zip(a,x))),tuple(sorted(zip(b,y))))


def component_trim(edges, asymmetric=False):
    rounds = 0
    while True:
        outputs = {b for _,b,_ in edges}
        inputs = {a for a,_,_ in edges}
        kept = {e for e in edges if e[0] in outputs and e[1] in inputs
                and (asymmetric or (e[0] in inputs and e[1] in outputs))}
        if kept == edges:
            return kept,rounds
        rounds += 1
        edges = kept


def modulus_trim(edges, m):
    triples = {(e,x,y) for e in edges for x,y in residues(e,m)}
    rounds = 0
    while True:
        sources = {x for _,x,_ in triples}
        targets = {y for _,_,y in triples}
        reduced = {(e,x,y) for e,x,y in triples if x in targets and y in sources}
        if reduced == triples:
            return {e for e,_,_ in triples}, rounds
        triples = reduced
        rounds += 1


def projections(rel, index):
    return {e: {xy[index] for xy in pairs} for e,pairs in rel.items()}


def join_trim(edges, mods):
    rel = {m:{e:p for e in edges if (p:=set(residues(e,m)))} for m in mods}
    live = set.intersection(*(set(r) for r in rel.values()))
    by_input = defaultdict(set)
    for e in live:
        by_input[e[0]].add(e)
    allowed = None
    rounds = 0
    while True:
        src = [projections(rel[m],0) for m in mods]
        dst = [projections(rel[m],1) for m in mods]
        supported = {(e,f) for e,f in (allowed if allowed is not None else
                     ((e,f) for e in live for f in by_input[e[1]]))
                     if all(s[f] & t[e] for s,t in zip(src,dst))
                     and (allowed is not None or adjacent(e,f))}
        middle = {e for e,_ in supported} & {f for _,f in supported}
        support = {(e,f) for e,f in supported if e in middle and f in middle}
        prev, foll = defaultdict(set), defaultdict(set)
        for e,f in support:
            prev[f].add(e)
            foll[e].add(f)
        new_rel = {}
        for m,s,t in zip(mods,src,dst):
            rr = {}
            for e in middle:
                left = set().union(*(t[f] for f in prev[e]))
                right = set().union(*(s[f] for f in foll[e]))
                keep = {(x,y) for x,y in rel[m][e] if x in left and y in right}
                if keep:
                    rr[e] = keep
            new_rel[m] = rr
        new_live = set.intersection(*(set(r) for r in new_rel.values()))
        pairs = {(e,f) for e,f in support if e in new_live and f in new_live}
        if (new_live == live and pairs == (allowed if allowed is not None else supported)):
            return live, rounds
        rounds += 1
        allowed, live, rel = pairs, new_live, new_rel


def digest(edges):
    return sha256(json.dumps(sorted(edges),separators=(",",":")).encode()).hexdigest()


def report(label, edges, rounds=None):
    print(label, len(edges), "rounds", rounds, "digest", digest(edges), flush=True)


def run():
    started = time.monotonic()
    shapes = sorted(s for s in partitions(16) if s)
    assert len(shapes) == 66
    raw = enumerate_matrices(shapes)
    report("all even shapes",raw)
    print("enumeration seconds", round(time.monotonic()-started,1),flush=True)
    assert len(raw) == 13310
    small = {e for e in raw if len(e[0]) >= 2 and len(e[1]) >= 2
             and not ({8,14} & set(e[0]+e[1]))}
    assert len(small) == 10677
    assert digest(small) == "ffa3ff785982e583b4a514251fce627ac6b1dbbe28714a2525707a94b2c11422"
    report("46 shapes",small)
    edges, singles = component_trim(small)
    report("shape trim",edges,singles)
    joints = 0
    for stage in [(3,5,7,3,5,7),(4,8,9,11,13,3,5,7,11,13)]:
        for m in stage:
            edges,r = modulus_trim(edges,m)
            singles += r
            report(f"modulus {m}",edges,r)
        edges,r = join_trim(edges, (3,5,7) if stage[0] == 3 else (3,5,7,11,13))
        joints += r
        report("joint",edges,r)
    assert len(edges) == 6 and {(e[0],e[1]) for e in edges} == {(A,B),(B,A)}
    print("cp296 survivors",sorted(edges),"radii",singles,joints,flush=True)
    bab = [(ba,ab) for ba,ab in product(edges, repeat=2) if ba[0] == B and ab[0] == A]
    assert not any(adjacent(ba,ab,height=H-F(1,10**6)) for ba,ab in bab)
    print("BAB feasible at exact H",sum(adjacent(ba,ab) for ba,ab in bab),flush=True)
    edges = {e for e in raw if abc_filter(e)}
    report("ABC filter",edges)
    edges,r = component_trim(edges,True)
    report("ABC reachability",edges,r)
    for m in (3,5,7,11,13):
        edges,r = modulus_trim(edges,m)
        report(f"ABC modulus {m}",edges,r)
    edges,r = join_trim(edges,(3,5,7,11,13))
    report("ABC joint",edges,r)
    while True:
        pairs = {(a,b) for a,b in product(edges,repeat=2) if a[1] == b[0] and adjacent(a,b,True)}
        keep = {a for a,_ in pairs} & {b for _,b in pairs}
        if keep == edges:
            break
        edges = keep
    assert len(edges) == 3
    print("cp298 survivors",sorted(edges),"adjacent pairs",len(pairs),flush=True)
    print("total seconds",round(time.monotonic()-started,1),flush=True)


if __name__ == "__main__":
    run()
