"""Isolated exact replay of cp294/relative.py without modifying any cp294 files.

Loads research/experiments/cp294/relative.py, monkey-patches ONLY its save()
target to research/experiments/cp295_audit/, captures stdout, verifies pre/post
SHA-256 of every file in research/experiments/cp294/, and compares both stdout
and saved JSON edge sets against Codex's original cp294 outputs.
"""
from __future__ import annotations
import contextlib
import hashlib
import io
import json
from pathlib import Path
import time

ROOT = Path(__file__).resolve().parents[3]
CP294_DIR = ROOT / "research/experiments/cp294"
OUT_DIR = Path(__file__).resolve().parent


def snapshot_dir(d: Path) -> dict[str, str]:
    return {
        p.name: hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted(d.iterdir())
        if p.is_file()
    }


def main() -> None:
    t0 = time.time()
    pre = snapshot_dir(CP294_DIR)
    src = (CP294_DIR / "relative.py").read_text(encoding="utf-8")

    # Execute relative.py in an isolated namespace without triggering __main__
    ns = {"__file__": str(CP294_DIR / "relative.py"), "__name__": "cp294_relative_replay"}
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        exec(compile(src, str(CP294_DIR / "relative.py"), "exec"), ns)

        # Redirect save() to OUT_DIR/replay_cp294_<name>.json
        def redirected_save(edges, name):
            path = OUT_DIR / f"replay_cp294_{name}.json"
            path.write_text(json.dumps(edges, separators=(",", ":")) + "\n", encoding="utf-8")

        ns["save"] = redirected_save
        ns["main"]()

    post = snapshot_dir(CP294_DIR)
    assert pre == post, "Original cp294 directory was modified!"

    captured = buf.getvalue().replace("\r\n", "\n")
    (OUT_DIR / "replay_cp294_relative.log").write_text(captured, encoding="utf-8")
    orig_log = (CP294_DIR / "relative.log").read_text(encoding="utf-8").replace("\r\n", "\n")
    log_exact_match = captured == orig_log

    json_comparisons = {}
    for name in ("peel", "stitched", "post", "last"):
        orig_p = CP294_DIR / f"{name}.json"
        rep_p = OUT_DIR / f"replay_cp294_{name}.json"
        orig_bytes = orig_p.read_bytes()
        rep_bytes = rep_p.read_bytes()
        orig_data = json.loads(orig_bytes.decode("utf-8"))
        rep_data = json.loads(rep_bytes.decode("utf-8"))
        orig_set = sorted(orig_data)
        rep_set = sorted(rep_data)
        assert orig_set == rep_set, f"Edge set mismatch in {name}.json!"
        json_comparisons[name] = {
            "count": len(rep_data),
            "exact_bytes_equal": orig_bytes == rep_bytes,
            "sorted_edge_set_equal": orig_set == rep_set,
            "orig_sha256": hashlib.sha256(orig_bytes).hexdigest(),
            "replay_sha256": hashlib.sha256(rep_bytes).hexdigest(),
        }

    receipt = {
        "cp294_pre_post_identical": pre == post,
        "cp294_files_sha256": pre,
        "stdout_exact_match": log_exact_match,
        "json_comparisons": json_comparisons,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    (OUT_DIR / "REPLAY_CP294_RECEIPT.json").write_text(
        json.dumps(receipt, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(receipt, indent=2))
    assert log_exact_match, "Stdout differed from relative.log!"


if __name__ == "__main__":
    main()
