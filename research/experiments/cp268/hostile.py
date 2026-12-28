"""Independent exact controls for the submitted calculations. Python -I -B from erdos-410."""
from itertools import product
from pathlib import Path
from math import gcd
import json
import sympy as S

def reps(x):
    return min(tuple(sorted((tuple(sorted(y[:2])),tuple(sorted(y[2:])))))
               for u in range(1,5) for y in [[u*a%5 for a in x]])

def audit():
    x,a,b,c,d,A,B,C,D,F,G = S.symbols("x a b c d A B C D F G")
    def coeffs(expr):
        arr = [0]*5
        for (j,),coef in S.Poly(expr,x).terms():
            arr[j%5] += coef
        return [S.expand(t-arr[4]) for t in arr[:4]]
    leaves = {}
    for t in product(range(1,5),repeat=4):
        r = ''.join(str(j) for part in reps(t) for j in part)
        leaves[r] = leaves.get(r,0)+1
    assert set(leaves)==set("1122 1123 1124 1134 1144 1234 1423 1112 1113 1114 1213 1214 1223 1212 1414 1111".split())
    dets = {}
    for o in sorted(leaves):
        i,j,k,l = map(int,o)
        L = coeffs((1-c*x**k)*(1-d*x**l))
        R = coeffs((1-a*x**i)*(1-b*x**j))
        dets[o] = [str(S.expand(L[h]*R[0]-R[h]*L[0])) for h in (1,2,3)]
    special = {}
    for i,j in product(range(1,5),repeat=2):
        cs = coeffs((F-x**i)*(C-x)*(D-x)-(G-x**j)*(A-x)*(B-x))
        if (i,j) == (1,1):
            assert cs[3]==0
        elif (i,j)==(4,4):
            assert cs[3]==C*D-A*B
        elif (i,j)==(2,2):
            assert cs[3]==C+D-A-B and S.expand(cs[1].subs(D,A+B-C)-(G-F)*(A+B))==0
        elif (i,j)==(3,3):
            assert cs[3]==A*B+A+B-C*D-C-D
            assert S.expand(cs[0]-cs[1]-F*(C*D+C+D)+G*(A*B+A+B))==0
        elif (i,j) in ((2,4),(4,2)):
            if i==2:
                assert cs[3]==-A*B+C+D+1 and cs[2]==F-G-A*B-C*D+1
        else:
            poly=S.Poly(cs[3].subs({A:a+2,B:b+2,C:c+2,D:d+2}),a,b,c,d)
            assert poly.TC() and len({S.sign(k) for k in poly.coeffs()})==1
        special[str(i)+str(j)] = list(map(str,cs))
    signatures = {}
    for n in range(1,16,2):
        M = S.eye(n)
        for i in range(n):
            M[i,(i+1)%n] += 1
        inv = 2*M.inv()
        worst = {}
        for mask in range(1,1<<n):
            selected = [i for i in range(n) if (mask>>i)&1]
            k = len(selected)
            count=len({tuple(inv[i,j] for j in selected) for i in range(n)})
            assert count>=min(n,k+1)
            worst[k]=min(worst.get(k,n),count)
        signatures[n] = worst
    q = S.zeros(8,7)
    for i,row in enumerate(((1,2,6),(2,3,6),(3,4,6),(4,5,6),(5,1,7),(1,5,7),(2,4,7),(3,5,7))):
        for j in row:
            q[i,j-1]+=1
    assert q.rank()==6 and S.diag(q,q).rank()==12
    ranks = {}
    for n in (3,5,7,9,11,13,15,21,25,27,33,35,45):
        # Matrices of embeddings equal the invertible power-basis embedding
        # matrix times rational coefficient matrices. No numerical determinant.
        indices = [j for j in range(1,(n+1)//2) if gcd(j,n)==1]
        phi = S.cyclotomic_poly(n,x)
        pair = []
        for sign in (-1,1):
            polys = [S.rem(x**j+sign*x**(n-j),phi,x).expand() for j in indices]
            if sign==1:
                polys=[f-polys[-1] for f in polys[:-1]]
            mat=S.Matrix(2*len(indices),len(polys),lambda i,j:polys[j].coeff(x,i))
            pair.append(mat.rank())
        ranks[n]=pair
    return dict(q_two_copies_rank=12, rational_ranks_odd_and_even_zero_sum=ranks,
                signatures_min_by_length_and_mark_count=signatures,
                orbit_counts=leaves,leaf_minors=dets,all_equal_coefficients=special)

if __name__ == "__main__":
    report=audit()
    Path(__file__).with_name("HOSTILE.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(report["all_equal_coefficients"]["24"])
    print(report["rational_ranks_odd_and_even_zero_sum"])
