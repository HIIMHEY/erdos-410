"""Replay an original checkpoint script and save its receipt beside this file."""

import difflib
import hashlib
import json
import runpy
import sys
from pathlib import Path
from unittest.mock import patch


RECEIPT_NAMES = {
    "audit_cp285_288.py": "AUDIT_CHECKS.json",
    "independent_cp288.py": "INDEPENDENT_CP288.json",
    "verify_ultra_tight.py": "ULTRA_TIGHT_RECEIPT.json",
    "verify_real_lambda16.py": "REAL_LAMBDA16_RECEIPT.json",
    "verify_integer_s18_s20.py": "INTEGER_S18_S20_RECEIPT.json",
    "verify_cp291.py": "CP291_RECEIPT.json",
}


def normalize_receipt(obj):
    if isinstance(obj, dict):
        return {key: normalize_receipt(value) for key, value in obj.items()
                if key not in {"elapsed_sec", "total_elapsed_sec", "elapsed_seconds",
                               "wall_seconds", "time_s"}}
    if isinstance(obj, list):
        return [normalize_receipt(value) for value in obj]
    return obj


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    script = Path(sys.argv[1]).resolve(strict=True)
    original = script.with_name(RECEIPT_NAMES[script.name])
    replay = Path(__file__).resolve().parent / ("REPLAY_" + original.name)
    before = {path: digest(path) for path in (script, original)}
    original_write_text = Path.write_text

    def write_replay(path, data, *args, **kwargs):
        if path.resolve() != original:
            raise RuntimeError(f"Unexpected write from submitted script: {path}")
        return original_write_text(replay, data, *args, **kwargs)

    with patch.object(Path, "write_text", write_replay):
        runpy.run_path(str(script), run_name="__main__")
    assert before == {path: digest(path) for path in before}
    a = normalize_receipt(json.loads(original.read_text(encoding="utf-8")))
    b = normalize_receipt(json.loads(replay.read_text(encoding="utf-8")))
    print(f"source_sha256={before[script]} receipt_sha256={before[original]}")
    print(f"replay_sha256={digest(replay)} normalized_receipts_equal={a == b}")
    if a != b:
        for line in difflib.unified_diff(
            json.dumps(a, indent=2, sort_keys=True).splitlines(),
            json.dumps(b, indent=2, sort_keys=True).splitlines(),
            fromfile="submitted", tofile="replay", n=1,
        ):
            print(line)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
