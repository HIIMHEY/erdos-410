"""One protected run for the cp239 L2 reset-contraction lemma, no prior proof modules."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
JUDGE = Path("/opt/erdos410-verifier")
TARGET = "Audit239.resetContraction"
CHALLENGE_SHA = "0247ec86aae55cb65b0eb57dd250b850c96f48d2d7ce778a99b690575ef7fa02"
SOURCE_SHA = "51cec0b52eaf7c673ee3b1ba3f27211a8297017ee83fc2d26c5e252ef68edf86"


def main():
    challenge = (HERE / "ResetContraction.lean.in").read_bytes()
    source = (HERE / "ResetContraction.lean").read_bytes()
    if hashlib.sha256(challenge).hexdigest() != CHALLENGE_SHA:
        raise RuntimeError("The frozen challenge changed")
    if hashlib.sha256(source).hexdigest() != SOURCE_SHA:
        raise RuntimeError("Unexpected source")
    declaration = challenge.split(b"theorem resetContraction", 1)[1].split(b" := by\n", 1)[0]
    if source.count(b"theorem resetContraction" + declaration + b" := by\n") != 1:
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
    submission = verify.load_submission(HERE / "ResetContraction.lean")
    if submission != {"Spec.lean": source}:
        raise RuntimeError("Staging mismatch")
    receipt = verify.check(submission, challenge.decode("utf-8"), TARGET, True)
    print(json.dumps(receipt), flush=True)
    if receipt["modules_sha256"] != {"Spec.lean": SOURCE_SHA} or receipt["challenge_sha256"] != CHALLENGE_SHA:
        raise RuntimeError("Receipt mismatch")
    return 0 if receipt.get("accepted") and receipt.get("comparator_exit") == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
