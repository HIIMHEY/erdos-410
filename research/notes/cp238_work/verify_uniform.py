"""Submit the exact cp238 auxiliary growth statement to the protected judge."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parents[1]
LEMMAS = RESEARCH / "Research410" / "Lemmas"
CHALLENGE = HERE.parent / "cp238" / "Uniform.lean.in"
CHALLENGE_SHA256 = "964df6982b4f4c92b3d0ef33648706b96fb8e4db61de37701a1dca19e9f8afaf"
JUDGE = Path("/opt/erdos410-verifier")
TARGET = "Audit238.uniformSuperpolynomial"
IMPORT = re.compile(rb"(?m)^import Research410\.Lemmas\.(CP238\w+)")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def files():
    raw = CHALLENGE.read_bytes()
    if sha(raw) != CHALLENGE_SHA256:
        raise ValueError("The frozen auxiliary challenge digest does not match")
    challenge = raw.decode("utf-8").replace("\r\n", "\n")
    slot = "  sorry\n"
    if challenge.count(slot) != 1:
        raise ValueError("Expected one proof slot in the frozen challenge")

    sources = {p.name: p.read_bytes() for p in sorted(LEMMAS.glob("CP238*.lean"))}
    if "CP238Words.lean" not in sources:
        raise ValueError("The uniform theorem module is missing")
    for name, source in sources.items():
        needed = {module.decode("ascii") + ".lean" for module in IMPORT.findall(source)}
        if missing := needed - sources.keys():
            raise ValueError(f"{name} is missing imports: {', '.join(sorted(missing))}")

    staged = {
        name: IMPORT.sub(rb"import Submission.\1", source)
        for name, source in sources.items()
    }
    staged["Spec.lean"] = (
        "import Submission.CP238Words\n"
        + challenge.replace(slot, "  exact Research410.CP238.uniformSuperpolynomial\n")
    ).encode("utf-8")
    manifest = {
        "target": TARGET,
        "frozen_challenge_sha256": sha(raw),
        "judge_challenge_sha256": sha(challenge.encode("utf-8")),
        "canonical_sources_sha256": {name: sha(source) for name, source in sources.items()},
        "staged_sources_sha256": {name: sha(source) for name, source in staged.items()},
    }
    return challenge, staged, manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", action="store_true", help="print source digests without running the judge")
    args = parser.parse_args()
    challenge, staged, manifest = files()
    print(json.dumps(manifest), flush=True)
    if args.manifest:
        return 0

    sys.path.insert(0, str(JUDGE))
    import verify

    verify.trusted()
    seal = subprocess.run(
        ["/usr/bin/python3", "-I", str(JUDGE / "seal.py"), "check"],
        capture_output=True,
        text=True,
    )
    print("SEAL", seal.returncode, seal.stdout, seal.stderr, flush=True)
    seal.check_returncode()
    receipt = verify.check(staged, challenge, TARGET, True)
    print(json.dumps(receipt), flush=True)
    if receipt.get("modules_sha256") != manifest["staged_sources_sha256"]:
        raise ValueError("Comparator module digests disagree with the staged manifest")
    if receipt.get("challenge_sha256") != manifest["judge_challenge_sha256"]:
        raise ValueError("Comparator challenge digest disagrees with the staged manifest")
    return 0 if receipt.get("accepted") is True else 1


if __name__ == "__main__":
    sys.exit(main())
