"""Archive accepted cp238 sources and replay their staged digests after extraction."""

import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
OUT = HERE / "CP238-uniform-proof.zip"
WRAPPER = HERE / "verify_uniform.py"


def read_log(path):
    raw = path.read_bytes()
    if raw.startswith((b"\xff\xfe", b"\xfe\xff")):
        return raw.decode("utf-16")
    return raw.decode("utf-8-sig")


def main():
    spec = importlib.util.spec_from_file_location("cp238_verify_uniform", WRAPPER)
    if spec is None or spec.loader is None:
        raise ValueError("Could not load the cp238 staging wrapper")
    wrapper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(wrapper)
    _, _, manifest = wrapper.files()

    log = read_log(HERE / "UNIFORM_COMPARATOR.log")
    events = [json.loads(line) for line in log.splitlines() if line.startswith("{")]
    if not events or events[0] != manifest:
        raise ValueError("Current proof sources differ from the recorded Comparator submission")
    receipt = events[-1]
    status = json.loads(read_log(HERE / "UNIFORM_COMPARATOR_STATUS.json"))
    strict = json.loads(read_log(HERE / "STRICT_STATUS.json"))
    if (
        not receipt.get("accepted")
        or receipt.get("comparator_exit") != 0
        or receipt.get("target") != wrapper.TARGET
        or status["exit_code"] != 0
        or strict["exit_code"] != 0
        or not any(line.startswith("SEAL 0 ") for line in log.splitlines())
    ):
        raise ValueError("The strict source pass and protected acceptance are required for this archive")

    sources = [wrapper.LEMMAS / name for name in manifest["canonical_sources_sha256"]]
    records = [
        "CheckUniform.lean", "check_strict.sh", "verify_uniform.py", "archive_uniform.py",
        "UNIFORM_AXIOMS.log", "STRICT_SOURCES.log", "STRICT_STATUS.json",
        "UNIFORM_COMPARATOR.log", "UNIFORM_COMPARATOR_STATUS.json", "SECTION8_PROGRESS.md",
    ]
    files = sources + [HERE / name for name in records] + [
        wrapper.CHALLENGE,
        wrapper.CHALLENGE.with_name("SUPERPOLYNOMIAL.md"),
        wrapper.RESEARCH / "lakefile.toml",
        wrapper.RESEARCH / "lake-manifest.json",
        wrapper.RESEARCH / "lean-toolchain",
    ]
    hashes = {p.relative_to(ROOT).as_posix(): wrapper.sha(p.read_bytes()) for p in files}
    with ZipFile(OUT, "w", ZIP_DEFLATED) as archive:
        for path in files:
            archive.write(path, path.relative_to(ROOT).as_posix())

    with tempfile.TemporaryDirectory(prefix="cp238-restore-", dir=HERE) as folder:
        destination = Path(folder)
        with ZipFile(OUT) as archive:
            archive.extractall(destination)
        for name, digest in hashes.items():
            if wrapper.sha((destination / name).read_bytes()) != digest:
                raise ValueError(f"Restored file digest differs: {name}")
        replay = subprocess.run(
            [sys.executable, "-I", "-B", str(destination / WRAPPER.relative_to(ROOT)), "--manifest"],
            check=True,
            capture_output=True,
            text=True,
        )
        if json.loads(replay.stdout) != manifest:
            raise ValueError("Restored sources did not reproduce the staged Comparator digests")

    result = {
        "archive": OUT.name,
        "archive_sha256": wrapper.sha(OUT.read_bytes()),
        "restored_files": len(files),
        "all_file_digests_match": True,
        "restaged_manifest_matches": True,
        "target": wrapper.TARGET,
        "comparator_commit": receipt["comparator_commit"],
    }
    (HERE / "RESTORE_UNIFORM.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
