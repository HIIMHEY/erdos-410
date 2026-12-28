"""Finite part of cp253, standard library only. No samples or numerical ranks."""
from collections import Counter
from itertools import combinations,product
import sys,json

E=[(0,1,5),(1,2,5),(2,3,5),(3,4,5),(0,2,6),(1,3,6),(2,4,6),(4,0,6)]
def rank2(rows):
    basis={}
    for row in rows:
        x=sum(1<<i for i in row)
        while x:
            j=x.bit_length()-1
            if j not in basis:
                basis[j]=x
                break
            x^=basis[j]
    return len(basis)
def rank2_by_count(rows):
    size=sum(all(sum(x[i] for i in row)%2==0 for row in rows)
             for x in product((0,1),repeat=7))
    assert size&(size-1)==0
    return 7-(size.bit_length()-1)
def connected(rows):
    s={5}
    for _ in range(7):
        for row in rows:
            if s.intersection(row): s.update(row)
    return len(s)==7
results={}
for k in range(4):
    counts=Counter()
    exceptions=[]
    for cut in combinations(range(8),k):
        rows=[row for i,row in enumerate(E) if i not in cut]
        r=rank2(rows)
        assert r==rank2_by_count(rows)
        if k<=2: assert connected(rows)
        counts[r]+=1
        if r<5: exceptions.append(cut)
    if k<=2: assert exceptions==([] if k<2 else [(1,6),(2,4)])
    results[k]=dict(ranks=dict(counts),low_rank=exceptions)

# Compare the two original templates by checking full incoming counts.
P=[0,1,3,4]
assert Counter(P+[i for row in E for i in row])=={i:4 for i in range(7)}
# Check the three-term expansion and divisibility implication on small integers.
num=0
for b in range(7,201,2):
    for X in range(1,2*b,2):
        if (X*X+3)%b:continue
        for m,n in product(range(-3,4),repeat=2):
            if not m*n or m==n:continue
            for a1,a2 in product(range(-3,4),repeat=2):
                a0=-a1-a2
                if not a0*a1*a2:continue
                Y,Z=X+2*b*m,X+2*b*n
                A=a1*m+a2*n
                R=-X*A+2*b*a0*m*n
                assert a0*Y*Z+a1*X*Z+a2*X*Y==2*b*R
                assert (R*R+3*A*A)%b==0 and R*R+3*A*A>=b
                num+=1
print(json.dumps(dict(python=sys.version,rank_check=results,integer_checks=num),indent=2))
