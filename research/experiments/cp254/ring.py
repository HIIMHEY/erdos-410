"""Exact harmonic coordinates, lattice test and flat-gradient control for cp254."""
from fractions import Fraction as F
from itertools import combinations,product
from flint import fmpq_mat,nmod_mat
import flint,json,sys
w=[3]+[5]*5+[6]*2
v=[4]*4+[8]*8
p=[0,1,3,4]
edges=[(0,1,5),(1,2,5),(2,3,5),(3,4,5),(0,2,6),(1,3,6),(2,4,6),(4,0,6)]
O=[[0,i+1] for i in p]+[[j+1 for j in row] for row in edges]
E=[[0,1,2],[3,4,7],[0,4,8],[1,5,8],[2,5,9],[3,6,9],[6,10,11],[7,10,11]]
assert all(sum(v[i] for i in row)==4*w[j] for j,row in enumerate(E))
assert [sum(i in row for row in E) for i in range(12)]==[2]*12
assert all(sum(w[i] for i in row)==2*v[j] for j,row in enumerate(O))
assert [sum(i in row for row in O) for i in range(8)]==[4]*8
def harmonic(shiftO,shiftE):
 L=[[int(i==j)*8*w[i]-sum(w[j] for h in E[i] if j in O[h]) for j in range(8)]+[8*w[i]] for i in range(8)]
 L.append([1]+[0]*8)
 r=[[sum(w[j]*(shiftE.get((i,h),0)+shiftO.get((h,j),0)) for h in E[i] for j in O[h])] for i in range(8)]+[[0]]
 h=fmpq_mat(L).solve(fmpq_mat(r))
 return [F(str(o)) for o in h.entries()]
def pweight(h):
 return [(3*h[0]+5*h[i+1])/8 for i in p]

# Vertices are ordered as b,c0..c4,d0,d1 and P0..P3,Q0..Q7.
cut=[0,2,4]
shift={(4,2):1,(6,6):1,(8,7):1}
def checks(S):
    assert all(j in O[i] for i,j in S)
    # Two-step E -> E. The zero-step digraph alone is primitive.
    neighbors=[{j for i in row for j in O[i] if not S.get((i,j),0)} for row in E]
    sets=[{i} for i in range(8)]
    for k in range(1,65):
        sets=[set().union(*(neighbors[i] for i in z)) for z in sets]
        if all(len(z)==8 for z in sets): break
    assert all(len(z)==8 for z in sets) and 1 in S.values()
    h=harmonic(S,{})
    for i,row in enumerate(E):
        assert sum(w[j]*(h[j]+S.get((r,j),0)) for r in row for j in O[r]) == 8*w[i]*(h[i]+h[8])
    return dict(h_and_velocity=list(map(str,h)),P_slopes=list(map(str,pweight(h))),
        zero_shift_power=k)
assert sorted(i-4 for i,j in shift)==cut
rank=nmod_mat([[int(i in row) for i in range(7)] for k,row in enumerate(edges) if k not in cut],2).rank()
assert rank==4
positive=checks(shift)
x=pweight(harmonic(shift,{}))
diff=[(a-x[3])*456480/15 for a in x]
assert diff==[74,3024,-2475,0]
count=0
for a,b,c in product(range(-15,16),repeat=3):
    if not(a or b or c):continue
    count+=1
    assert 74*a+3024*b-2475*c
flat={(i+4,edges[i][j]+1):1-2*j for i in cut for j in (0,1)}
negative=checks(flat)
assert negative["P_slopes"]==["0"]*4
# In the flat case the coefficient of (z-1)^2 on the constant vector
# is the contribution of the -1 edge alone, of the same weight as +1.
forcing={e:1 for e,k in flat.items() if k==-1}
second=harmonic(forcing,{})
slopes=pweight(second)
assert [(a-slopes[-1])*91296 for a in slopes]==[1470,9180,-5985,0]
assert all(98*a+612*b-399*c for a,b,c in product(range(-9,10),repeat=3) if a or b or c)
negative.update(second=list(map(str,second)),second_P=list(map(str,slopes)),
                checked_nonzero_triples=19**3-1)
print(json.dumps(dict(python=sys.version,flint=flint.__version__,rank=rank,
    checked_nonzero_triples=count,ring=positive,flat=negative),indent=2))
