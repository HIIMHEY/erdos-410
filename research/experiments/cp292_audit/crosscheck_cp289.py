"""Compare cp288 and cp289 terminal orbit sets where cp289 reported counts."""

import hashlib
import json
import runpy
import sys
from pathlib import Path
from unittest.mock import patch


HERE = Path(__file__).resolve().parent


def digest(edges):
    data = json.dumps(sorted(edges), separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def main():
    original = HERE.parent / "cp288" / "weight_graph.py"
    audit = runpy.run_path(str(HERE.parent / "cp289_audit" / "independent_cp288.py"))
    canonical = audit["canonical_row_major_edge"]
    result = {}
    final_orbits = {}
    for mode, total in [("strict", 16), ("bare", 16), ("default", 18)]:
        flag = [] if mode == "default" else [f"--{mode}"]
        with patch.object(sys, "argv", [str(original), *flag]):
            cp = runpy.run_path(str(original))
        shapes = [a for a in cp["shapes"](total) if len(a) > 1]
        edges = [(a, b, M) for a in shapes for b in shapes for M in cp["matrices"](a, b)]
        submitted_initial = {(a, b, canonical(a, b, M)) for a, b, M in edges}
        edges, _ = cp["prune"](edges)
        for m in (3, 5, 3, 7, 5, 3):
            edges, _ = cp["modular"](edges, m)
        submitted_final = {(a, b, canonical(a, b, M)) for a, b, M in edges}
        _, initial, final = audit["run_independent"](total, mode=mode)
        final = set(final)
        assert initial == submitted_initial and final == submitted_final
        key = f"{mode}_{total}"
        final_orbits[key] = final
        result[key] = {"initial_orbits": len(initial), "final_orbits": len(final),
                       "initial_orbit_sha256": digest(initial), "final_orbit_sha256": digest(final)}
        print(f"{key}: exact initial and final orbit equality, {len(initial)} -> {len(final)}", flush=True)
    assert final_orbits["strict_16"] == final_orbits["bare_16"]
    data = json.dumps(result, indent=2) + "\n"
    (HERE / "CROSSCHECK_CP289.json").write_text(data, encoding="utf-8")
    print(data, end="")


if __name__ == "__main__":
    main()
