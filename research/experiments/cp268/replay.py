"""Run Neon cp261-267 scripts verbatim in an isolated copy. From erdos-410 with -I -B."""
import hashlib
import json
import platform
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import mpmath
import sympy

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def replay():
    report = dict(python=platform.python_version(), executable=sys.executable,
                  cwd=str(Path.cwd()), sympy=sympy.__version__, mpmath=mpmath.__version__,
                  hashes={}, runs={})
    root = Path("research")
    files = [root/"experiments/cp256/routes.py"]
    for n in range(259,268):
        cp = f"cp{n}"
        if n >= 261:
            files += list((root/"experiments"/cp).glob("*.py"))
            files += [root/f"experiments/{cp}/RESULT.json",root/f"notes/checkpoints/{cp}.json"]
        if n >= 261:
            files += list((root/"notes"/cp).glob("*.md"))
    files += [root/"notes"/f for f in json.loads((root/"experiments/cp261/RESULT.json").read_text())["audited_file_sha256"]]
    with TemporaryDirectory(dir=Path(__file__).resolve().parent) as td:
        for p in sorted(set(files)):
            report["hashes"][p.as_posix()] = sha(p)
            if p.name != "RESULT.json":
                q = Path(td)/p
                q.parent.mkdir(exist_ok=True,parents=True)
                q.write_bytes(p.read_bytes())
                assert sha(p) == sha(q)
        for n in range(261,268):
            folder = root/f"experiments/cp{n}"
            script, = folder.glob("*.py")
            cmd = [sys.executable,"-I","-B",script.as_posix()]
            run = subprocess.run(cmd,cwd=td,capture_output=True)
            receipt = folder/"RESULT.json"
            new = Path(td)/receipt
            match = new.exists() and sha(new)==sha(receipt)
            report["runs"][f"cp{n}"] = dict(command=cmd,exit=run.returncode,
                stderr=run.stderr.decode(errors="replace"),byte_match=match,
                stdout_json_matches=run.returncode==0 and json.loads(run.stdout)==json.loads(receipt.read_bytes()),
                replay_sha256=sha(new) if new.exists() else None)
        assert all(sha(Path(f)) == h for f,h in report["hashes"].items())
    return report

if __name__=="__main__":
    report = replay()
    print(json.dumps(report["runs"],indent=2))
    Path(__file__).with_name("REPLAY.json").write_text(json.dumps(report,indent=2)+"\n", encoding="utf-8")
    assert all(not e["exit"] and e["byte_match"] and e["stdout_json_matches"] for e in report["runs"].values())
