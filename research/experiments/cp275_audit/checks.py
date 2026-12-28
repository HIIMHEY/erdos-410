"""Independent tests of submitted local, cover and DP assertions. No Lean."""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import product, combinations
from math import prod
from pathlib import Path
import json
import random
import runpy
import sys
import flint
from flint import fmpz_mat as Z, nmod_mat as M
from sympy import primerange, isprime, factorint

folder = Path(__file__).resolve().parent
v = runpy.run_path(str(folder/'census.py'))
Ar,Br,A,B,kernel = [v[k] for k in ['Ar','Br','A','B','kernel']]
F=lambda x: 1+x+x*x
G=lambda x: 1+x+x*x+x**3+x**4

def orbit(l,residues,x,steps,trace=False):
    # Direct inversion modulo l^2 on chosen residue balls. No linearization.
    mod = l*l
    h=list(x)
    f = {F(p)%mod:p for p in range(2 if l==3 else 1,mod,l)}
    g = [{G(a)%mod:a for a in range(r,mod,l)} for r in residues]
    assert len(f)==l and all(len(z)==l for z in g)
    hist=[]
    for _ in range(steps):
        p,q = f[h[0]*h[1]%mod], f[h[1]*h[1]*h[2]%mod]
        digits = [(-(r+1)//3)%3 for r in (p,q)] if l==3 else [(r-1)//5 for r in (p,q)]
        hist.append(dict(high=h,low=[p,q],digits=digits) if trace else digits)
        h = [d[t%mod] for d,t in zip(g,(p**3,p*q*q,q**3))]
    return hist

def density():
    result={}
    for l,r,k in [(3,(1,1,1),3),(5,(4,2,2),8),(5,(2,4,3),4)]:
        counts=Counter()
        tuples={}
        for adds in product(range(l),repeat=3):
            h=[s+l*a for a,s in zip(adds,r)]
            digits=orbit(l,r,h,k)
            equal=sum(p==q for p,q in digits)
            counts[equal]+=1
            tuples.setdefault(equal,dict(terminal=h,digits=digits))
        result[str((l,r))]=dict(counts=counts,max_witness=tuples[max(counts)])
    witness = orbit(5,(2,4,3),[22,24,3],21,trace=True)
    assert witness[0]==witness[20]
    assert [r['low'] for r in witness[:4]]==[[1,1],[6,6],[6,11],[11,11]]
    for u,v in zip(witness,witness[1:]):
        y,z = u['digits']
        assert v['digits']==[(4*y+z+1)%5,(y+1)%5]
    result['cycle_5b_witness']=witness
    remaining = set(product(range(5),repeat=2))
    cycles = []
    while remaining:
        first = current = min(remaining)
        cycle = []
        while current in remaining:
            remaining.remove(current)
            cycle.append(current)
            u,v = current
            current = ((4*u+v+1)%5,(u+1)%5)
        assert current==first
        cycles.append(dict(length=len(cycle),inactive=sum(u==v for u,v in cycle),digits=cycle))
    assert sorted((c['length'],c['inactive']) for c in cycles)==[(1,0),(4,1),(20,4)]
    result['fixed_5b_low_digit_cycles']=cycles
    # cp256 base residue patterns.
    high=[x for x in product((2,3,4),repeat=8) if all(prod(x[j] for j in row)%5==3 for row in Br)]
    result['mod5_patterns']=high
    # The 3-digit sequence may start off the cycle. Actual skip phases.
    result['off_cycle_3']=orbit(3,(1,1,1),[1,1,1],5)
    # At 3, a terminal P product 2 is not an F value. At 5, G can lift at 2,3,4.
    result['F_mod_3']= [F(i)%3 for i in range(3)]
    result['G_roots_1_mod_5']=[i for i in (2,3,4) if G(i)%5==1]
    return result

def base_solutions():
    K = kernel(B).tolist()
    def role(x):
        return len(set(x[1:6]))==1 and x[6]==x[7]
    out=[]
    for tail in product(range(3),repeat=7):
        x=(0,)+tail
        hist=[x]
        for _ in range(4):
            y=[sum(x[j] for j in r)%3 for r in Br]
            if any(sum(c*q*q for c,q in zip(row,y))%3 for row in K):
                break
            x=tuple((1-sum(y[j-8] for j in r))%3 for r in Ar)
            hist.append(x)
        if len(hist)==5:
            out.append(hist)
    return dict(count=len(out),nonrole_by_offset=[sum(not role(h[j]) for h in out) for j in range(5)],
                examples=[h[:3] for h in out if not role(h[0])])

def lift2(rng):
    # Reconstruct sampled incidences in the RNG order stated in test_m2_and_skip.py.
    def make(edges,n,shift):
        rows=[]
        for pos in edges:
            x=[0]*(2*n)
            y=[0]*(2*n)
            for j in pos:
                u=rng.randrange(2)
                x[2*(j-shift)+u]=y[2*(j-shift)+1-u]=1
            rows.extend([x,y])
        return rows
    return make(Ar,12,8),make(Br,8,0)

def sampled_m2():
    rng=random.Random(27304)
    pairs=[lift2(rng) for _ in range(4)]
    Bs=[b for a,b in pairs]
    Ks=[M(kernel(b),3) for b in Bs]
    # Test the actual active masks on the same three earlier returns for
    # the claimed application of Part 2 after one backward step.
    def active(start):
        P=M(Bs[start],3)
        obs=[]
        for j in range(start,4):
            if j>start:
                P=-M(Bs[j],3)*M(pairs[j][0],3)*P
            K=Ks[j]
            mask=M([[int(i==j and i<8) for j in range(24)] for i in range(24)],3)
            obs.append((K*mask*P).tolist())
        return {str(omit):16-M([row for i,set_ in enumerate(obs) if i%3!=omit for row in set_],3).rank()
                for omit in (0,1,2,3)}
    # Different test from Fourier search: group by the two separate sheets'
    # terminal contributions to the 4-tuple of low affine vectors. Enforce
    # all quadratic constraints in entire blocks with finite-field matrices.
    X=[[0]+list(x) for x in product(range(3),repeat=7)]
    Y=list(product(range(3),repeat=8))
    # Constant sheet gauge and anti-part. Use full integral kernels, first test
    # the sheet sum of squares to sort into buckets independent of the other part.
    V=M([[a for a in x for _ in range(2)] for x in X],3).transpose()
    W=M([[u for a in y for u in (a,-a)] for y in Y],3).transpose()
    const=[1]*16
    ke=M(kernel(B),3)
    even,odd=[],[]
    vals=[]
    for i,b in enumerate(Bs):
        if i:
            J=M(pairs[i][0],3)
            V=M([const]*len(X),3).transpose()-J*V
            W=-J*W
        V=M(b,3)*V
        W=M(b,3)*W
        vals.append((V,W))
        for part,store in [(V,even),(W,odd)]:
            sq=M([[int(a)**2 for a in row] for row in part.tolist()[::2]],3)
            store.extend((ke*sq).tolist())
    buckets=defaultdict(list)
    for j,col in enumerate(zip(*odd)):
        buckets[tuple((-int(z))%3 for z in col)].append(j)
    counts=Counter()
    first=[]
    for i,col in enumerate(zip(*even)):
        for j in buckets[tuple(map(int,col))]:
            counts['after_even']+=1
            for k,(C,D) in enumerate(vals):
                y=[(int(C[r,i])+int(D[r,j]))%3 for r in range(24)]
                if any((Ks[k]*M(24,1,[t*t for t in y],3)).entries()):
                    break
            else:
                counts['pass']+=1
                if any(Y[j]):
                    counts['nonconstant']+=1
                first.append([X[i],Y[j]])
    # The numerical base step must be measured one high date earlier.
    role_groups = (range(2),range(2,12),range(12,16))
    check_role_after = []
    for xe, xo in first:
        x = M(16,1,[(a+s*b)%3 for a,b in zip(xe,xo) for s in (1,-1)],3)
        xprev = M(16,1,const,3)-M(pairs[1][0],3)*M(Bs[0],3)*x
        check_role_after.append(all(len({int(xprev[i,0]) for i in group})==1 for group in role_groups))
    assert len(check_role_after)==15 and all(check_role_after)
    return dict(seed=27304,low_image_rank=M(Bs[0],3).rank(),solutions=dict(counts),
                role_agreement_one_return_earlier=sum(check_role_after),
                same_wiring_nullities_before=active(0),same_wiring_nullities_after=active(1),
                key_3='all dates, ignoring inactivity',terminal_representatives=first,
                duplicate_low_pairs=[[(i,j) for i,j in combinations(range(24),2) if b[i]==b[j]] for b in Bs])

def control():
    h,l,*_,edges=runpy.run_path('research/experiments/cp270/verify_control.py')['construct']()
    M0=[[edges[i].count(j) for j in h] for i in l]
    ranks=[Z(M0).rank()]+[Z([b+[int(i[0]==role)] for b,i in zip(M0,l)]).rank() for role in 'LDHT']
    d=defaultdict(list)
    for i,j in combinations(l,2):
        d[tuple(sorted(edges[i]+edges[j]))].append((i,j))
    four=[(a,b) for g in d.values() for a,b in combinations(g,2) if not set(a)&set(b)]
    nontriv=[(a,b) for a,b in four if sorted([edges[s] for s in a])!=sorted([edges[s] for s in b])]
    duplicates=[(i,j) for i,j in combinations(l,2) if sorted(edges[i])==sorted(edges[j])]
    return dict(ranks_B_L_D_H_T=ranks,all_four_distinct_index_pairs=len(four),nonduplicate=nontriv,duplicates=duplicates)

def dp():
    def check(k,label):
        cp=label=='cp256'
        rng=random.Random(12345)
        beta=Q(8 if cp else 5,3)
        d=Q(1,10**k)
        a,b,c=beta,beta,beta
        for n in range(1,100):
            def low(*x):
                return min(beta,sum(x)/2-d)
            def high(*x):
                return min(beta,sum(x)/4-d)
            if cp:
                z,w=low(a,b),low(b,b,c)
                a,b,c=high(z,z,z),high(z,w,w),high(w,w,w)
                vals=[z,w]
            else:
                z,w,g=low(a,b),low(b,c),low(a,b,c)
                f=low(a,a,b if label=='perturbed' and rng.random()<0.5 else c)
                mid=w if label=='perturbed' and rng.random()<0.5 else g
                a,b,c=high(w,w,g),high(z,mid,g),high(f,g,g)
                vals=[z,w,g,f]
            if min(vals+[a,b,c])<1:
                return n
    return {tag:[check(k,tag) for k in (3,6,9,12)] for tag in ['control','cp256','perturbed']}

def residues():
    # Matrix of multiplication by a+b*omega on the basis 1,omega.
    def z(m,a,b=0):
        return M([[a,-b],[b,a-b]],m)
    def inverse(m,U):
        (a,b),(c,d) = [[int(x) for x in row] for row in U.tolist()]
        inv=M([[d,-b],[-c,a]],m)*pow(a*d-b*c,-1,m)
        assert U*inv==z(m,1)
        return inv
    def ratio(m,x):
        return z(m,x,-1)*inverse(m,z(m,x+1,1))
    for m in [3,5,27,25,125]:
        U=z(m,0,1)
        assert len({tuple(map(int,((U**a)*s).entries())) for a in range(3) for s in (1,-1)})==6
    W=z(27,0,1)
    def t3(d):
        return z(27,1+3*d,6*d)
    for i in range(9):
        assert ratio(27,-1+3*i)==W*t3(i-3*i*i)
        assert ratio(27,3*i)==(W**2)*t3(i+3*i*i)
        assert ratio(27,G(1+3*i))*inverse(27,ratio(27,3*i))==(W**2)*t3(-1+3*int(i%3==1))
    for m in [25,125]:
        g=z(m,6,10)*inverse(m,z(m,-4,-10))
        U=z(m,0,1)
        assert len({tuple(map(int,(g**e).entries())) for e in range(m//5)})==m//5
        if m==25:
            for r in (2,3,4):
                for u in range(5):
                    tau={2:1,3:0,4:2}[r]
                    d={2:u,3:2+4*u,4:u+1}[r]
                    assert ratio(m,r-1+5*u)==-(U**tau)*(g**d)
        else:
            for t in range(25):
                assert ratio(m,1+5*t)==-U*(g**((21*(t+10*t*t))%25))
    packets=[p for p in primerange(7,5000) if p%3==1 and p%5!=1 and isprime(G(p))]
    edges=[(p,5,G(p)) for p in packets]
    for p in primerange(3,200):
        for d in range(3,14,2):
            edges.extend((p,d,q) for q in factorint((p**d-1)//(p-1)) if q!=2 and q!=p)
    assert all(pow(p, d+1, q)==p%q for p,d,q in edges)
    return dict(all_congruences=True,packets=packets,legendre_occurrences=len(edges),
                distinct_triples=len(set(edges)),distinct_pairs=len({(p,q) for p,d,q in edges}))

def main():
    out=dict(python=sys.version,flint=flint.__version__,C3=density(),C4_base=base_solutions(),
             C4_M2=sampled_m2(),control=control(),dp_exact=dp(),laws=residues())
    Path(sys.argv[1]).write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
    for k,vv in out.items():
        print(k,str(vv)[:620])
if __name__=='__main__':
    main()
