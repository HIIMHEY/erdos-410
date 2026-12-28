"""Verifier only. Recount the finite tests via row HNF and actual high digits.
No cp273 code is imported. The input is the cp256 pair of incidence lists.
"""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import sys
import flint
from flint import fmpz_mat as Z, nmod_mat as M

Ar = [(8,9,10),(8,12,13),(9,14,15),(10,16,17),
      (11,18,19),(11,12,14),(13,15,16),(17,18,19)]
Br = [(0,1),(0,2),(0,3),(0,4),(1,2,6),(2,3,6),(3,4,6),(4,5,6),
      (5,1,7),(1,5,7),(2,4,7),(3,5,7)]
A = [[row.count(i) for i in range(8,20)] for row in Ar]
B = [[row.count(i) for i in range(8)] for row in Br]
ones = [1]*12
u = [1]*4 + [0]*8

def kernel(mat):
    # Rows of a unimodular transformation attached to zero HNF rows.
    obj = Z(mat)
    H,T = obj.hnf(transform=True)
    r = obj.rank()
    k = Z(T.tolist()[r:])
    assert k * obj == Z(len(mat)-r, obj.ncols())
    return k

def system(l, residues):
    # High digit X. At 3 use -(p+1)/3, at 5 use d(p).
    lam = [-1]*8 if l==3 else [((x-1)*pow(4*x,-1,l))%l for x in residues]
    U = M([row+[int(l==5)] for row in B], l)
    J = M([[lam[i]*v for v in row] for i,row in enumerate(A)], l) * U
    J = M([row[:8]+[int(row[8])+int(l==3)] for row in J.tolist()]+[[0]*8+[1]], l)
    b = [U]
    for _ in range(9):
        b.append(b[-1]*J)
    # Compare to role space via equalities x_i=x_j.
    E = M([[int(c==i)-int(c==j) for c in range(8)]
           for i,j in [(1,2),(1,3),(1,4),(1,5),(6,7)]],l)
    X = M([row[:8] for row in J.tolist()[:8]],l)
    return l,b, [E*(X**j) for j in range(4)]

sys3,sys5a,sys5b = system(3,[]),system(5,[4]+[2]*7),system(5,[2]+[4]*5+[3]*2)

def stack(K, sysdata, stop=False):
    l,b,push = sysdata
    Kp = M(K,l)
    rows = []
    for i,D in enumerate(b):
        rows.extend((Kp*D).tolist())
        if (stop and i in (2,5)) or i==9:
            r = M(rows,l).rank()
            hom = M([a[:8] for a in rows],l)
            if r > hom.rank():
                return None
    return hom

def time_to_role(H,sysdata):
    assert H is not None
    ns,n = H.nullspace()
    for t,E in enumerate(sysdata[2]):
        if not (E*ns).rank():
            return t
    return None

def encode(S):
    return [''.join('+' if row[j]==1 else '-' for j in pos) for row,pos in zip(S,Br)]

def decode(signs):
    return [[0 if j not in pos else (1 if sg[pos.index(j)]=='+' else -1)
             for j in range(8)] for sg,pos in zip(signs,Br)]

def candidates():
    # Choose the FIRST occurrence in Q of each nonzero high type.
    # This is a different gauge from the solver's choice.
    locked = {(min(i for i in range(4,12) if j in Br[i]),j) for j in range(1,8)}
    qfree = [(i,j) for i in range(4,12) for j in Br[i] if (i,j) not in locked]
    assert len(qfree)==17
    for sg in product((-1,1),repeat=17):
        S = [row[:] for row in B]
        for (i,j),v in zip(qfree,sg):
            S[i][j] = v
        Q = [row[1:] for row in S[4:]]
        rk = Z(Q).rank()
        if Z([row+[1] for row in Q]).rank()!=rk:
            continue
        for left in ([(1,)*3] if rk==7 else product((-1,1),repeat=3)):
            for i,v in enumerate(left,1):
                S[i][0] = v
            for right in product((-1,1),repeat=4):
                for i,v in enumerate(right):
                    S[i][i+1]=v
                yield S,rk

def main(dest):
    classes, stats = Counter(), Counter()
    survivors = {'I':[], 'II':[]}
    ind = Z([[a,b] for a,b in zip(u,ones)])
    for S,rk in candidates():
        stats['Qrank_'+str(rk)] += 1
        K = kernel(S)
        KI = (K*ind).tolist()
        if any(pair[0] for pair in KI):
            assert rk<7
            continue
        isI = any(pair[1] for pair in KI)
        H = stack(K,sys3,isI)
        if isI:
            if H is None:
                classes['I_fail_3']+=1
                continue
            assert stack(K,sys5b,True) is None
            if stack(K,sys5a,True) is None:
                classes['I_pass_3_fail_both_5']+=1
            else:
                classes['I_pass_3_5a']+=1
                survivors['I'].append(encode(S))
            continue
        t3 = time_to_role(H,sys3)
        if t3 is not None:
            classes['II_3_t'+str(t3)] += 1
            continue
        times = [time_to_role(stack(K,v),v) for v in (sys5a,sys5b)]
        if None not in times:
            classes['II_5_both']+=1
            stats['II_5_t'+str(times)] += 1
        else:
            classes['II_residual']+=1
            survivors['II'].append(encode(S))
    classes['fail_TILT'] = 2**24-sum(classes.values())
    result = dict(python=sys.version, flint=flint.__version__, classes=classes,
                  diagnostics=stats, survivors=survivors)
    print(classes, stats,flush=True)
    Path(dest).write_text(json.dumps(result,indent=1)+'\n',encoding='utf-8')

if __name__=='__main__':
    main(sys.argv[1])
