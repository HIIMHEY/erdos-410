"""One protected run for the cp239 P1/P2 tensor-square contraction lemma, no prior proof modules."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
JUDGE = Path("/opt/erdos410-verifier")
TARGET = "Audit239.tensorSquareContraction"
CHALLENGE_SHA = "adf4c2052bcbee9cba3bb3c8fa52c7a52e3e428171f485184347688710911234"
SOURCE_SHA = "2de868c12f8a299599c114136d5b6e6e0abc95b0b5d5692deb51125706eb9dc6"


def main():
    challenge = (HERE / "TensorSquare.lean.in").read_bytes()
    source = (HERE / "TensorSquare.lean").read_bytes()
    if hashlib.sha256(challenge).hexdigest() != CHALLENGE_SHA:
        raise RuntimeError("The frozen challenge changed")
    if hashlib.sha256(source).hexdigest() != SOURCE_SHA:
        raise RuntimeError("Unexpected source")
    declaration = challenge.split(b"theorem tensorSquareContraction", 1)[1].split(b" := by\n", 1)[0]
    if source.count(b"theorem tensorSquareContraction" + declaration + b" := by\n") != 1:
        raise RuntimeError("Proposition mismatch")
    print(json.dumps({"target": TARGET, "challenge_sha256": CHALLENGE_SHA,
                       "source_sha256": SOURCE_SHA}), flush=True)
    sys.path.insert(0, str(JUDGE))
    import verify
    verify.trusted()
    seal = subprocess.run(["/usr/bin/python3", "-I", "-B", str(JUDGE / "seal.py"), "check"],
                          capture_output=True, text=True)
    print("SEAL", seal.returncode, seal.stdout, seal.stderr, flush=True)
    seal.check_returncode()
    submission = verify.load_submission(HERE / "TensorSquare.lean")
    if submission != {"Spec.lean": source}:
        raise RuntimeError("Staging mismatch")
    receipt = verify.check(submission, challenge.decode("utf-8"), TARGET, True)
    print(json.dumps(receipt), flush=True)
    if receipt["modules_sha256"] != {"Spec.lean": SOURCE_SHA} or receipt["challenge_sha256"] != CHALLENGE_SHA:
        raise RuntimeError("Receipt mismatch")
    return 0 if receipt.get("accepted") and receipt.get("comparator_exit") == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
