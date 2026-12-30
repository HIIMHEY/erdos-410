"""Exact next-digit tests on the shifted cp275 control. Run in erdos-410."""
from itertools import product
from pathlib import Path
import json
import random
import runpy
import sys

import flint
from flint import nmod_mat as M

audit = runpy.run_path('research/experiments/cp275_audit/checks.py')
groups = [range(2), range(2,12), range(12,16)]


def tests(pairs, start, prime=3):
    columns = 16
    P = M([[int(i == j) for j in range(columns)] for i in range(columns)], prime)
    obs = []
    for j in range(start, len(pairs)):
        A, B = pairs[j]
        if j > start:
            P = -M(A,prime) * low
        low = M(B,prime) * P
        K = M(audit['kernel'](B),prime)
        mask = M([[int(i == j and i < 8) for j in range(24)] for i in range(24)],prime)
        D = K * mask * low
        obs.append((D,K,low,P))

    # After one backward push the collapsed digit pair has the cp275 cycle.
    results = []
    for omit in range(3):
        linear = M([row for i,(D,_,_,_) in enumerate(obs) if i%3 != omit
                    for row in D.tolist()],prime)
        # Gauge a representative in each role to zero.
        matrix = M(linear.tolist()+[[int(j==g[0]) for j in range(columns)]
                                     for g in groups],prime)
        basis,dim = matrix.nullspace()
        assert dim == columns-linear.rank()-3
        surviving = []
        for coeff in product(range(prime),repeat=dim):
            v = basis * M(columns,1,list(coeff)+[0]*(columns-dim),prime)
            offsets = []
            for i,(D,K,L,_) in enumerate(obs):
                if i%3 != omit:
                    continue
                d = D*v
                q = K*M(24,1,[int(x)**2 for x in (L*v).entries()],prime)
                # A pair distinct before depth k imposes the linear test.
                # A tie up through depth k gives the quadratic test with offset.
                choices = [b for b in range(prime) if not any((q+b*d).entries())]
                if not any(d.entries()):
                    choices.append('separated')
                offsets.append(choices)
            if all(offsets):
                surviving.append((v,offsets))
        def collapsed(v):
            return all(len({int(v[j,0]) for j in g})==1 for g in groups)
        results.append(dict(omit=omit,linear_nullity=dim+3,linear_classes=prime**dim,
                            survivors=len(surviving),
                            by_shift=[sum(not collapsed(H*v) for v,_ in surviving)
                                      for _,_,_,H in obs],
                            vectors=[(list(map(int,v.entries())),o) for v,o in surviving]))
    return results


def main():
    rng = random.Random(27304)
    pairs = [audit['lift2'](rng) for _ in range(4)]
    result = dict(seed=27304,python=sys.version,flint=flint.__version__,
                  mod5_control=audit['orbit'](5,(2,4,3),[22,24,3],4,True),
                  shifted=tests(pairs,1))
    assert [x['linear_nullity'] for x in result['shifted']] == [6,6,5]
    for x in result['shifted']:
        print({k:v for k,v in x.items() if k!='vectors'})
    if len(sys.argv)>1:
        with Path(sys.argv[1]).open('x',encoding='utf-8') as out:
            json.dump(result,out,indent=2)
            out.write('\n')


if __name__=='__main__':
    main()
