"""One protected run for the cp239 local-component transversal lemma, no prior proof modules."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
JUDGE = Path("/opt/erdos410-verifier")
TARGET = "Audit239.localComponentTransversalBound"
CHALLENGE_SHA = "863f32e98bce0a7c21d7f9b848c4e453b99694d924aa0c22d1a5dbd10d9d6a52"
SOURCE_SHA = "a0df47aef300fd58da51ee876c0bcbb9480b78f40bb51fee0b9c1908ea264e8c"


def main():
    challenge = (HERE / "LocalComponentTransversal.lean.in").read_bytes()
    source = (HERE / "LocalComponentTransversal.lean").read_bytes()
    if hashlib.sha256(challenge).hexdigest() != CHALLENGE_SHA:
        raise RuntimeError("The frozen challenge changed")
    if hashlib.sha256(source).hexdigest() != SOURCE_SHA:
        raise RuntimeError("Unexpected source")
    declaration = challenge.split(b"theorem localComponentTransversalBound", 1)[1].split(b" := by\n", 1)[0]
    if source.count(b"theorem localComponentTransversalBound" + declaration + b" := by\n") != 1:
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
    submission = verify.load_submission(HERE / "LocalComponentTransversal.lean")
    if submission != {"Spec.lean": source}:
        raise RuntimeError("Staging mismatch")
    receipt = verify.check(submission, challenge.decode("utf-8"), TARGET, True)
    print(json.dumps(receipt), flush=True)
    if receipt["modules_sha256"] != {"Spec.lean": SOURCE_SHA} or receipt["challenge_sha256"] != CHALLENGE_SHA:
        raise RuntimeError("Receipt mismatch")
    return 0 if receipt.get("accepted") and receipt.get("comparator_exit") == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
