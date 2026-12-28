"""One protected run for the cp239 Q1 + quartic injection + Q5 theorem, no prior proof modules."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
JUDGE = Path("/opt/erdos410-verifier")
TARGET = "Audit239.largerReceiverAndQ5"
CHALLENGE_SHA = "fca3747bfe04a903fb48fa05f9ff5b8a8e5ab56c9005575630f68782429c4f0a"
SOURCE_SHA = "b61e40ef21d851d749baad7ba28796ee9033077a6f7435fc71ffde1f0aca1869"


def main():
    challenge = (HERE / "LargerReceiverQ5.lean.in").read_bytes()
    source = (HERE / "LargerReceiverQ5.lean").read_bytes()
    if hashlib.sha256(challenge).hexdigest() != CHALLENGE_SHA:
        raise RuntimeError("The frozen challenge changed")
    if hashlib.sha256(source).hexdigest() != SOURCE_SHA:
        raise RuntimeError("Unexpected source")
    declaration = challenge.split(b"theorem largerReceiverAndQ5", 1)[1].split(b" := by\n", 1)[0]
    if source.count(b"theorem largerReceiverAndQ5" + declaration + b" := by\n") != 1:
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
    submission = verify.load_submission(HERE / "LargerReceiverQ5.lean")
    if submission != {"Spec.lean": source}:
        raise RuntimeError("Staging mismatch")
    receipt = verify.check(submission, challenge.decode("utf-8"), TARGET, True)
    print(json.dumps(receipt), flush=True)
    if receipt["modules_sha256"] != {"Spec.lean": SOURCE_SHA} or receipt["challenge_sha256"] != CHALLENGE_SHA:
        raise RuntimeError("Receipt mismatch")
    return 0 if receipt.get("accepted") and receipt.get("comparator_exit") == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
