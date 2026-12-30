"""Re-enumerate with the column algorithm, replay the moduli on reduced inputs."""
from runpy import run_path
from pathlib import Path
from math import prod,factorial
from hashlib import sha256
import json
folder=Path(__file__).resolve().parent
lib=run_path(str(folder/'slots.py'))
g=lib['g']
env=lib['env']
env['quad_square_parity_ok']=lib['rows']
env['column_passes']=lib['cols']
sh=g['all_shapes'](18)
ee={(a,b,m) for a in sh for b in sh for m in g['enumerate_matrices'](a,b)}
def digest(ee):
    return sha256(json.dumps(sorted(ee),separators=(',',':')).encode()).hexdigest()
print('column',len(ee),digest(ee),flush=True)
assert len(ee)==9338
# Compare at the same shape and first pruning stage.
while True:
    live={a for a,b,m in ee}&{b for a,b,m in ee}
    keep={e for e in ee if e[0] in live and e[1] in live}
    if keep==ee:
        break
    ee=keep
print('shape',len(ee),digest(ee),flush=True)
for m in (3,5,3,7,5,3,9,3,5,7):
    ee,h=g['peel'](ee,m)
ee,h=g['joint_stitch'](ee,[3,5,7,9])
assert json.loads(json.dumps(sorted(ee)))==json.loads((folder/'s18_0.json').read_bytes())
print('first stage',len(ee),digest(ee),flush=True)
print('integer denominator bound',factorial(8)*(48*256)**8)
assert factorial(8)*(48*256)**8<10**60
a=run_path(str(folder/'align.py'))
for e in a['read']('s18_1'):
    for m in (3,5,7,9,11,13):
        alt={(tuple(sorted(zip(e[0],x))),tuple(sorted(zip(e[1],y)))) for x,y in a['relations'](e,m)}
        assert alt==g['build_mod_rel']([e],m).get(e,set())
print('five final relations match by both methods at six moduli')
