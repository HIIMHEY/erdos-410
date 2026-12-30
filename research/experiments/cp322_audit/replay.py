"""Replay the CP310–CP321 controls in disposable copies and bind the intake."""

import hashlib
import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import platform
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
NOTES = ROOT / "research/notes"
EXPERIMENTS = ROOT / "research/experiments"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_output(path):
    data = path.read_bytes()
    encoding = "utf-16" if data.startswith((b"\xff\xfe", b"\xfe\xff")) else "utf-8-sig"
    return data.decode(encoding).replace("\r\n", "\n")


def replay(number):
    checkpoint = f"cp{number}"
    folder = EXPERIMENTS / checkpoint
    original, = folder.glob("verify_*.py")
    sealed = NOTES / "checkpoints" / f"{checkpoint}.json"
    record = json.loads(sealed.read_text(encoding="utf-8"))
    before = {
        name: digest(ROOT / name)
        for name in record["evidence"]
    }
    assert all(before[c["source"]] == c["source_sha256"] for c in record["claims"])
    with TemporaryDirectory(prefix=f"erdos410-replay-{checkpoint}-") as scratch:
        copy = Path(scratch) / original.name
        shutil.copyfile(original, copy)
        assert digest(copy) == digest(original)
        try:
            result = subprocess.run(
                [sys.executable, "-I", "-B", "-u", str(copy)],
                cwd=ROOT,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=180,
                check=False,
            )
        except subprocess.TimeoutExpired:
            disposition = {"timed_out": True}
        else:
            generated = Path(scratch) / "RESULT.json"
            generated_text = Path(scratch) / "OUTPUT.txt"
            disposition = {
                "exit_code": result.returncode,
                "stdout": result.stdout,
                "stderr": result.stderr,
                "recorded_stdout_matches": result.stdout.strip()
                == read_output(folder / "OUTPUT.txt").strip(),
                "generated_output_matches": (
                    read_output(generated_text) == read_output(folder / "OUTPUT.txt")
                ) if generated_text.exists() else None,
                "generated_json_matches": (
                    json.loads(generated.read_text(encoding="utf-8"))
                    == json.loads((folder / "RESULT.json").read_text(encoding="utf-8"))
                ) if generated.exists() else None,
            }
    assert before == {name: digest(ROOT / name) for name in before}
    return {
        "checkpoint": checkpoint,
        "sealed_record_sha256": digest(sealed),
        "claims": [c["id"] for c in record["claims"]],
        "original_evidence_sha256": before,
        "replay": disposition,
    }


def main():
    with ThreadPoolExecutor(max_workers=3) as executor:
        results = list(executor.map(replay, range(310, 322)))
    environment = subprocess.check_output(
        [sys.executable, "-I", "-B", "-c",
         "import sympy; print(sympy.__version__)"],
        text=True,
    ).strip()
    report = {
        "python": sys.version,
        "platform": platform.platform(),
        "sympy": environment,
        "working_directory": str(ROOT),
        "invocation_from_project_root": (
            ".\\computation\\.venv\\Scripts\\python.exe -I -B -u "
            "research/experiments/cp322_audit/replay.py"
        ),
        "replays": results,
    }
    (HERE / "REPLAY.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    for row in results:
        d = row["replay"]
        print(row["checkpoint"], {k: v for k, v in d.items() if k not in ("stdout", "stderr")})


if __name__ == "__main__":
    main()

