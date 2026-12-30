"""Exact finite controls for the relative 18-slot calculation."""
from itertools import product
from math import comb
from pathlib import Path
import json

folder=Path(__file__).resolve().parent
A=[[2,1],[2,2],[6,1],[6,1]]
B=[[2,1]]+[[4,1]]*4
def decode(words):
    return [list(map(int,r)) for r in words.split()]
forward=[decode(w) for w in ['00011 00103 03120 21210','00011 00103 03210 21120']]
reverse=[decode(w) for w in ['0011 0102 0111 1012 1030','0011 0102 0120 1003 1030',
                             '0011 0102 0120 1012 1021']]
def f(x,e):
    return sum(x**i for i in range(e+1))%7

def obstruct():
    expected=[[A,B,M] for M in forward]+[[B,A,M] for M in reverse]
    assert json.loads((folder/'s18_1.json').read_bytes())==expected
    for M in forward:
        assert [int(bool(x or y)) for x,y in zip(*M[-2:])]==[1,1,1,1,0]
    for i,M in enumerate(reverse):
        residues=[]
        for x in product(range(1,7),repeat=4):
            if x.count(1)<3:
                continue
            lhs=[3]+[f(t,4) for t in x]
            for a,b,c,d in product(range(1,7),repeat=4):
                if c==1 or d==1 or not f(a,2)*f(b,2):
                    continue
                y=(a,b,c,d)
                if all((a**r[0]*b**r[1]*c**r[2]*d**r[3])%7==v for r,v in zip(M,lhs)):
                    residues.append((x,y))
        print('case',i,'quartic inputs and outputs mod 7',residues)
        assert len(residues)==(1 if i==0 else 2)
        for x,y in residues:
            assert sorted(x)==[1,1,1,3]
            assert (x.index(3)==1 if i==0 else x.index(3)>=2)
        assert [r[:2] for r in M[1:]]==[[0,1],[0,1],[1,0],[1,0]]
        assert [r[3] for r in M[1:]]==[[2,1,2,0],[2,0,3,0],[2,0,2,1]][i]
    print('residual d coefficients for both differences, squared Gaussian norms')
    for i,M in enumerate(reverse):
        norm=[]
        for t in (1,3):
            a,b=M[t][-1],M[t+1][-1]
            norm.append(sorted({a*a+b*b-2*a*b*w for w in (-1,0,1)}))
        assert norm[1 if not i else 0]==[4]
        print(i,norm)
    for residue in (1,3):
        # Reduce (r-z)^20 - (r-z^-1)^20 using z^5=1, then Phi_5(z)=0.
        v=[0]*5
        for i in range(21):
            n=(-1)**i*comb(20,i)*residue**(20-i)
            v[i%5]+=n
            v[-i%5]-=n
        rem=[(c-v[4])%7 for c in v[:4]]
        print('residue',residue,'power 20 difference low degree first',rem)
        assert rem==([0]*4 if residue==1 else [6,5,4,1])
if __name__=='__main__':
    obstruct()
