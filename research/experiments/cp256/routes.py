"""cp256. Deterministic finite checks of the template, capacity bounds, and matrix counts."""
from fractions import Fraction as R
from itertools import product
from collections import Counter
import sys,json
c=R(49,40)
assert R(3,2)-R(5,4)/20-R(6,5)*R(5,4)==-R(1,16)
assert 24*c/25==R(147,125)>R(117,100)
assert R(3,2)/c-R(1,20)==R(1151,980)>R(117,100)
assert R(3,2)>=c*c/4
assert R(117,100)**8*c/4>1
assert c/R(5,4)==R(49,50)
# Exactly the transfer lists in the cp246 script, in its zero-based ordering.
out=[
 [8,9,10],[8,12,13],[9,14,15],[10,16,17],[11,18,19],[11,12,14],
 [13,15,16],[17,18,19],
 [0,1],[0,2],[0,3],[0,4],
 [1,2,6],[2,3,6],[3,4,6],[4,5,6],[5,1,7],[1,5,7],[2,4,7],[3,5,7]]
w=[3]+[5]*5+[6]*2+[4]*4+[8]*8
e=[4]*8+[2]*12
rev=[[i for i in range(20) if j in out[i]] for j in range(20)]
for i,row in enumerate(out):
    assert len(set(row))==len(row)
    assert sum(w[j] for j in row)==w[i]*e[i]
    assert len(rev[i])==e[i]
attached={1,2,3,4}
assert {out[i][1] for i in range(8,12)}==attached
assert all(len(set(rev[i])&attached)==1 for i in range(12,20))
assert all(0<len(set(out[i])&attached)<=2 for i in range(12,20))
assert all(len(set(rev[j])&set(range(12,20)))>=3 for j in range(1,8))
assert all(len(set(rev[i])&attached)==1 for i in range(8,12))

def route(z,finish=False):
    left=[R(0)]*8
    q=[R(0)]*8
    u=z[0]
    assert u<=1
    for i in range(8,12):
        recipients=[k for k in rev[i] if not finish or k in attached]
        for k in recipients:left[k]+=u/(4*len(recipients))
    sink=sum(z[i] for i in attached)*(1 if finish else R(3,4))
    assert sink<=3
    for j in range(1,8):
        load=z[j] if j not in attached else (R(0) if finish else z[j]/4)
        rows=[i for i in rev[j] if i>=12]
        for i in rows:q[i-12]+=load/len(rows)
    for i in range(12,20):
        recipients=[k for k in rev[i] if not finish or k in attached]
        for k in recipients:left[k]+=q[i-12]/len(recipients)
    assert max(q)<=1 and max(left)<=1 and sum(z)==sum(left)+sink
    return left,q,sink

for v in product((R(0),R(1)),repeat=8):
    a,b,c=route(v)
    assert max(a)<=R(7,8) and max(b)<=R(7,12)
    a,b,c=route([x/8 for x in v],True)
    assert max(a)<=R(10,32) and sum(a)<=3 and all(a[i]==0 for i in [0,5,6,7])
assert R(7,8)**16<R(1,8)
z=[R(1)]*8
sinks=[]
for _ in range(16):
    z,q,c=route(z)
    sinks.append(c)
z,q,c=route(z,True)
sinks.extend([c,sum(z)])
assert sum(sinks)==8
# Independent integer network on the base template, via augmenting paths.
def route_int(T):
    from collections import deque,defaultdict
    adj=defaultdict(set)
    cap=Counter()
    def edge(x,y,c=1):
        cap[x,y]+=c
        adj[x].add(y)
        adj[y].add(x)
    for j in range(1,T+1):
        for v in range(8):edge(('in',j,v),('out',j,v))
        for v in attached:edge(('out',j,v),('sink',j))
        edge(('sink',j),'exit',3)
        if j==1:continue
        edge(('out',j,0),('u',j))
        for i in range(8,12):
            for v in rev[i]:edge(('u',j),('in',j-1,v))
        for i in range(12,20):
            edge(('q',j,i),('qout',j,i))
            for v in out[i]:edge(('out',j,v),('q',j,i))
            for v in rev[i]:edge(('qout',j,i),('in',j-1,v))
    for v in range(8):edge('src',('in',T,v))
    val=0
    while True:
        d=deque(['src'])
        prior={'src':None}
        while d:
            k=d.popleft()
            for j in adj[k]:
                if cap[k,j] and j not in prior:
                    prior[j]=k
                    d.append(j)
        if 'exit' not in prior:return val
        k='exit'
        while k!='src':
            j=prior[k]
            cap[j,k]-=1
            cap[k,j]+=1
            k=j
        val+=1
# At T=1 routing must consume all available exits. No primality assumed.
checks={t:route_int(t) for t in (1,2,3,4,18)}
assert checks[18]==checks[3]==8
# Paths follow edges backwards. A number 8..11 means the common u channel.
paths=[[0,8,1],[1],[2],[3],[4,14,2],[5,16,3],[6,13,6,12,1],[7,18,4,14,2]]
assert [r[0] for r in paths]==list(range(8))
for path in paths:
    assert path[-1] in attached
    assert all(i in out[j] for i,j in zip(path,path[1:]))
for idx in range(5):
    stage=[r[idx] for r in paths if len(r)>idx]
    assert len(stage)==len(set(stage))
    assert sum(8<=v<=11 for v in stage)<=1
    assert sum(len(r)==idx+1 for r in paths)<=3
# Match all 59 columns to distinct rows in the reduced system, using the
# particular path family above. Rows and variables are (phase, layer, role).
qangle={1:17,2:18,3:13,4:14,5:15,6:12,7:16}
assert len(set(qangle.values()))==7
assert all(j in out[i] for j,i in qangle.items())
def E(t,i):return ('E',t,i)
def U(t):return ('U',t,0)
def Q(t,i):return ('Q',t,i)
def P(t,i):return ('P',t,i)
def matrix(signs):
    rows={}
    for t in (1,2,3):
        for j in range(8):
            row=Counter({E(t-1,j):4})
            for i in out[j]:
                if i<12:row[U(t)]-=signs[t-1][i-8]
                else:row[Q(t,i)]-=1
            rows[E(t-1,j)]=dict(row)
        for i in range(12,20):
            rows[Q(t,i)]={Q(t,i):2,**{E(t,j):-1 for j in out[i]}}
        for i in range(8,12):
            rows[P(t,i)]={U(t):2*signs[t-1][i-8],E(t,0):-1,E(t,i-7):-1}
    return rows
matching={}
def assign(x,y):
    assert x not in matching and y not in matching.values()
    matching[x]=y
for path in paths:
    t=3
    for i,h,j in zip(path[::2],path[1::2],path[2::2]):
        if i==0:
            assert t==3 and h==8 and j==1
            assign(E(t,0),P(t,11))
            assign(U(t),E(t-1,j))
        else:
            assign(E(t,i),Q(t,h))
            assign(Q(t,h),E(t-1,j))
        t-=1
    assign(E(t,path[-1]),P(t,7+path[-1]))
for t in (1,2,3):
    if U(t) not in matching:assign(U(t),P(t,11))
    for i in range(12,20):
        if Q(t,i) not in matching:assign(Q(t,i),Q(t,i))
    for j in range(8):
        if E(t-1,j) not in matching:assign(E(t-1,j),E(t-1,j))
assert len(matching)==59
for t in (1,2,3):
    assert sum(matching.get(u,('',))[0]=='P' for u in [U(t),E(t,0)])==1
# Check every choice of the four anchor signs in each layer separately.
base=[(1,)*4]*3
for r in range(3):
    for s in product((-1,1),repeat=4):
        signs=base.copy()
        signs[r]=s
        mat=matrix(signs)
        assert len(mat)==60 and set(matching)==set().union(*mat.values())
        assert all(mat[y][x]!=0 for x,y in matching.items())
        invisible={E(3,j):v for j,v in enumerate([-1,1,1,1,1,1,-2,-2])}
        assert all(sum(a*invisible.get(x,0) for x,a in row.items())==0
                   for row in mat.values())
# The Q submatrix and core both have more rows than columns. Counting them
# alone would miss the displayed exact terminal null direction.
omitted=sorted(set(mat)-set(matching.values()))
assert len(omitted)==1
print(json.dumps(dict(python=sys.version,corrected_count_margin=str(R(117,100)**8*R(49,160)-1),base_integer_routing=checks,
    cubes_checked=2*2**8,ratio_after_16=str(R(7,8)**16),total_sink=str(sum(sinks)),
    core_unknowns_per_sheet=len(matching),core_rows_per_sheet=len(mat),paths=paths,
    unmatched_rows=omitted,q_pivots=qangle,terminal_null=[-1,1,1,1,1,1,-2,-2],
    matched_columns=[list(k)+list(v) for k,v in sorted(matching.items())]),indent=2))
