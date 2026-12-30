"""Exact relative-window enumeration, starting at the open bound H < 17."""
from fractions import Fraction as F
from math import factorial, prod
from pathlib import Path
from runpy import run_path
from functools import cache
from collections import Counter
import json

lib=run_path(str(Path(__file__).resolve().parents[1]/'cp301_audit'/'independent_windows.py'))
# Work with the actual globals of the imported functions, leaving the source unchanged.
env=lib['feasible'].__globals__
bound=17-F(1,10**60)
base=lib['feasible']
def feasible(b,lo,constraints,height=bound):
    return base(b,lo,constraints,height)
env['feasible']=feasible
two=lib['adjacent']
@cache
def adjacent(left,right):
    return two(left,right,height=bound)
env['adjacent']=adjacent

def sweep():
    shapes=sorted(s for s in lib['partitions'](16) if len(s)>=2 and 8 not in s and 14 not in s)
    assert len(shapes)==46
    edges=lib['enumerate_matrices'](shapes)
    lib['report']('enumeration',edges)
    edges,singles=lib['component_trim'](edges)
    lib['report']('shapes',edges,singles)
    joints=0
    for stage,mods in [((3,5,7,3,5,7,9,3,5,7),(3,5,7,9)),((4,8,11,13,3,5,7,9,11,13),(3,5,7,9,11,13))]:
        for m in stage:
            edges,r=lib['modulus_trim'](edges,m)
            singles+=r
            lib['report']('peel '+str(m),edges,r)
        edges,r=lib['join_trim'](edges,mods)
        joints+=r
        lib['report']('joint',edges,r)
        print('shape pairs', Counter((a,b) for a,b,rows in edges),flush=True)
    print('trimming radius',singles,joints,singles+2*joints,flush=True)
    print('remaining',sorted(edges),flush=True)

if __name__=='__main__':
    sweep()
