"""Replay only the natural-number growth equivalence through the protected judge."""
from pathlib import Path
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
JUDGE = Path("/opt/erdos410-verifier")
MODULE = HERE.parents[1] / "Research410" / "Lemmas" / "CP238Growth.lean"
TARGET = "Audit238.growth_iff_window"


def files():
    challenge = (HERE / "Challenge.lean").read_text(encoding="utf-8")
    if challenge.count("  sorry\n") != 1:
        raise ValueError("Need exactly one specification slot")
    spec = "import Submission.CP238Growth\n" + challenge.replace(
        "  sorry\n", "  exact Research410.CP238.growth_iff_window\n")
    return challenge, {"Spec.lean": spec.encode(), "CP238Growth.lean": MODULE.read_bytes()}


def main():
    challenge, submission = files()
    sys.path.insert(0, str(JUDGE))
    import verify
    verify.trusted()
    seal = subprocess.run(["/usr/bin/python3", "-I", str(JUDGE / "seal.py"), "check"],
                          capture_output=True, text=True)
    print("SEAL", seal.returncode, seal.stdout, seal.stderr, flush=True)
    seal.check_returncode()
    receipt = verify.check(submission, challenge, TARGET, True)
    print(json.dumps(receipt), flush=True)
    return 0 if receipt.get("accepted") is True else 1


if __name__ == "__main__":
    sys.exit(main())
