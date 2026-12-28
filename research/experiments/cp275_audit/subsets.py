"""Hostile cross-checks of the two small residual pools. Start in the problem folder."""
from collections import Counter
import json
from itertools import product
from math import prod
from pathlib import Path
import runpy
import sys
import flint
from flint import fmpz_mat as Z, nmod_mat as M

root = Path(__file__).resolve().parent
v = runpy.run_path(str(root/'census.py'))
S3 = v['sys3']
A,B,Ar,Br = [v[k] for k in ('A','B','Ar','Br')]
kernel, decode = v['kernel'], v['decode']
data = json.loads((root/'CENSUS.json').read_bytes())['survivors']
original = runpy.run_path('research/experiments/cp273/check_1535_and_484.py')
F = { (x*x+x+1)%27: x for x in range(2,27,3) }
G = { sum(x**j for j in range(5))%27: x for x in range(1,27,3) }
assert len(F)==len(G)==9
def direct27(x):
    # Invert the actual polynomial transfers by lookup in the chosen residue classes.
    h = [1+3*t for t in x]
    result = []
    for s in range(5):
        p = [F[prod(h[j] for j in row)%27] for row in Br]
        t = [(a+1)//3 for a in p]
        result.append([(a-3*a*a)%9 for a in t])
        h = [G[prod(p[j-8] for j in row)%27] for row in Ar]
    return Z(result).transpose()

def incon(A,b):
    return M([r+[t] for r,t in zip(A,b)],3).rank() > M(A,3).rank()

def lift_I():
    # X_0=0 gauge modulo 3: ker(B) contains a vector with first coordinate -1.
    # Changing gauge via powers of a common 1+3u fixes each exact product mod 27.
    digits = [(0,)+d for d in product(range(3),repeat=7)]
    X = M([list(d)+[1] for d in digits],3).transpose()
    Zs = [D*X for D in S3[1]]
    stats = Counter()
    witnesses = {}
    for signs in data['I']:
        S = decode(signs)
        K = kernel(S)
        K3 = M(K,3)
        H = [row[:8] for D in S3[1] for row in (K3*D).tolist()]
        cols = [row for D in Zs for row in (K3*D).tolist()]
        good = [i for i,vals in enumerate(zip(*cols)) if not any(vals)]
        assert len(good) == 3**(7-M(H,3).rank()) > 0
        # Solver feeds a with z=B a to X=(h-1)/3, whereas z=-BX.
        wrong_sign = any(any(int(q)%3 for q in (K*direct27([-d for d in digits[i]])).entries()) for i in good[:1])
        checked,dim = original['check_class1_mod9'](S)
        assert dim == 8-M(H,3).rank()
        if checked == 'skipped_high_nul':
            stats['skipped']+=1
            continue
        direct = False
        # For terminal X+3v the change in the 5 blocks divided by 3 is -K times
        # the homogeneous low map at 3. Test if a correction exists by augmented rank.
        H5 = H[:5*K.nrows()]
        for i in good:
            x = digits[i]
            obs = (K*direct27(x)).transpose().entries()
            assert all(int(y)%3==0 for y in obs)
            b = [(int(y)//3)%3 for y in obs]
            if not incon(H5,b):
                direct = True
                break
        key = 'solver_'+str(checked)+'_direct_'+str(direct)+'_sign_error_active_'+str(wrong_sign)
        stats[key]+=1
        if checked!=direct or wrong_sign:
            witnesses.setdefault(key,dict(signs=signs,true_high_mod3=digits[good[0]]))
    return dict(cross_tab=stats,first_examples=witnesses)

def classII():
    propagators = [M([row[:8] for row in X.tolist()],3) for X in S3[1]]
    select = M([[int(i==j and i<4) for j in range(12)] for i in range(12)],3)
    # Only non-role after one return. Use all terminal x, no quotient.
    P = M(A,3)*M(B,3)
    nonrole = []
    for x in product(range(3),repeat=8):
        y = (P*M(8,1,list(x),3)).entries()
        if len(set(map(int,y[1:6])))>1 or y[6]!=y[7]:
            nonrole.append(list(x)+[1])
    X = M(nonrole,3).transpose()
    digits = [(s*X).tolist() for s in S3[1][:6]]
    def as_int(row):
        return [int(a) for a in row]
    # A column consists of all 6 low tuples, tested together; use bit sets
    # memoized per integral relation modulo 3.
    flat = M([as_int(row) for d in digits for row in d],3)
    squares = M([[(int(a)**2)%3 for a in row] for row in flat.tolist()],3)
    masks = [{},{}]
    def mask(which,row):
        key = tuple(as_int(row))
        if key not in masks[which]:
            test = M([([0]*12*j+list(key)+[0]*12*(5-j)) for j in range(6)],3)
            cols = (test*(flat if which==0 else squares)).transpose().tolist()
            masks[which][key] = int(''.join('0' if any(x) else '1' for x in cols),2)
        return masks[which][key]
    counts = Counter()
    examples = []
    capcounts = Counter()
    for signs in data['II']:
        S = decode(signs)
        K = M(kernel(S),3)
        C = M(kernel([a+b for a,b in zip(S,B)]),3)
        capcounts[C.nrows()]+=1
        times = []
        for omit in range(3):
            obs = []
            for i,P in enumerate(propagators):
                obs.extend((K*P).tolist())
                if i%3!=omit:
                    obs.extend((C*select*P).tolist())
            times.append(v['time_to_role'](M(obs,3),S3))
        linear = None not in times
        possible = -1
        for which,rowset in enumerate([K,C]):
            for row in rowset.tolist():
                if possible==0:
                    break
                possible &= mask(which,row)
        nonlinear = possible==0
        counts[f'linear={linear}_quadratic={nonlinear}']+=1
        if not linear and not nonlinear:
            examples.append(dict(signs=signs,same16_17=S[8]==S[9]))
    return dict(cross_tab=counts,cap_dimensions=capcounts,
                neither_identical_rows=sum(x['same16_17'] for x in examples),neither=examples)

if __name__=='__main__':
    r = dict(python=sys.version,flint=flint.__version__,I=lift_I(),II=classII())
    print(r['I']['cross_tab'], r['II']['cross_tab'], r['II']['neither_identical_rows'])
    Path(sys.argv[1]).write_text(json.dumps(r,indent=2)+'\n',encoding='utf-8')
