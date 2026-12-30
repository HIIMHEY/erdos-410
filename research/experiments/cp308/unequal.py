from runpy import run_path
from pathlib import Path
lib=run_path(str(Path(__file__).with_name("mixed.py")))
raw,trim,summarize=(lib[n] for n in ("raw","trim","summarize"))
if __name__=="__main__":
    letters=[(i,j) for i in (0,1) for j in (4,5)]
    g={l:{((),())} for l in letters}
    for m in (7,11,19,13,29,17,23,31,49):
        b,r=trim(raw(m,g.keys()))
        print(m,"mod",r,summarize(b),list(map(len,b.values())),flush=True)
        cost=sum(len(g[l])*len(e) for l,e in b.items())
        if cost>2_000_000:
            continue
        z={l:{(a+(x,),c+(y,)) for a,c in g[l] for x,y in e} for l,e in b.items()}
        g,j=trim(z)
        print(m,"joint",j,summarize(g),list(map(len,g.values())),flush=True)
        if not g:
            break
