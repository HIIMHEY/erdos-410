"""Exact row calculations for the two tables and the previous full-span example."""
from collections import Counter
import json

tables = {
    "96/59": ({59:(68,72,96),61:(60,91,93),64:(64,96,96),72:(96,96,96)},
              {60:(59,61),64:(64,64),68:(64,72),72:(72,72),91:(59,59,64),93:(61,61,64),96:(59,61,72)}),
    "23/14": ({14:(16,17,23),15:(14,23,23),17:(22,23,23)},
              {14:(14,14),16:(15,17),17:(17,17),22:(14,15,15),23:(14,15,17)}),
    "5/3": ({42:(49,49,70),46:(44,70,70),52:(68,70,70)},
            {44:(42,46),49:(46,52),68:(42,42,52),70:(42,46,52)}),
}
out={}
for name,(high,low) in tables.items():
    assert all(sum(l)==4*h for h,l in high.items())
    assert all(sum(h)==2*l for l,h in low.items())
    two={h:Counter(r for l in ls for r in low[l]) for h,ls in high.items()}
    degree={h:two[h].total() for h in high}
    assert set(degree.values())=={7,8,9}
    assert all(end[min(high)]>=1 for end in two.values())
    touches=[(l,r) for l in high[min(high)] if len(low[l])==2 for r in low[l] if degree[r]==9 and l<=r]
    assert len(touches)==(2 if name=="5/3" else 3)
    out[name]={"high order":list(high),"return rows":[[two[h][r] for r in high] for h in high],"qualifying copies":touches}
print(json.dumps(out,indent=2))
