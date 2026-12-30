"""Relax the cp290 boundary to limiting log weights. No absolute comparisons."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import runpy
from fractions import Fraction

base = Path(__file__).resolve().parent.parent
def module(file):
    path = base / file
    print(file, hashlib.sha256(path.read_bytes()).hexdigest(), flush=True)
    return runpy.run_path(str(path))

cp = module("cp290/verify_real_lambda16.py")
audit = module("cp292_audit/crosscheck_cp290.py")
audit["real_orbits"].__globals__["source_boundary_ok"] = lambda *args: True
edge_ok = cp["edge_ok_real16"]
edge_env = edge_ok.__globals__
edge_env["check_exact_x_columns"] = lambda *args: True
parity = cp["check_quad_parity_real"]
edge_env["check_quad_parity_real"] = lambda a, xs, b, m: parity(a, None, b, m)


def log(*args):
    print(*args, flush=True)


def save(edges, name):
    path = base / "cp294" / (name+".json")
    path.write_text(json.dumps(edges,separators=(",",":"))+"\n", encoding="utf-8")


def shapes_reduce(edges):
    while edges:
        live = {a for a, _, _ in edges} & {b for _, b, _ in edges}
        nxt = [e for e in edges if e[0] in live and e[1] in live]
        log("shape", len(edges), len(nxt))
        if len(nxt) == len(edges):
            return edges
        edges = nxt
    return edges


def main():
    shapes = cp["all_real16_shapes"]()
    edges = sorted((a,b,m) for a in shapes for b in shapes
                   for m in audit["real_orbits"](a, b, edge_ok))
    log(len(shapes), len(edges), audit["orbit_digest"](edges))
    edges = shapes_reduce(edges)
    for mod in (3,5,7,3,5,7):
        edges, h = cp["peel"](edges, mod)
        log("peel", mod, h, len(edges))
    save(edges, "peel")
    edges, h = cp["stitch"](edges, [3,5,7])
    log("stitch", h, len(edges))
    save(edges, "stitched")
    for mod in (4,8,9,11,13,3,5,7,11,13,3,5,7):
        if not edges:
            break
        edges, h = cp["peel"](edges, mod)
        log("peel", mod, h, len(edges))
    save(edges,"post")
    if edges:
        edges, h = cp["stitch"](edges,[3,5,7,11,13])
        log("stitch", h, len(edges))
    log("survivors", len(edges), Counter((e[0],e[1]) for e in edges).most_common(20))
    save(edges,"last")


if __name__ == "__main__":
    main()
