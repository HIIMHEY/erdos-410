"""Run the nine original scripts unaltered, in disposable working directories.
Run at the problem root with -I -B. No source or original receipt is written.
"""
import hashlib
import json
import platform
import subprocess
import sys
from uuid import uuid4
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import flint
import sympy

files = [
    ("complete_cp256_dichotomy", "RESULT_DICHOTOMY.txt"),
    ("check_1535_and_484", "RESULT_1535_484.txt"),
    ("verify_theorems_AE", "RESULT_THEOREMS_AE.json"),
    ("verify_hensel_bootstrap", "RESULT_HENSEL_BOOTSTRAP.json"),
    ("test_padic_collapse", "RESULT_PADIC_COLLAPSE.json"),
    ("test_m2_and_skip", "RESULT_M2_AND_SKIP.json"),
    ("test_arbitrary_signs_and_cp270", "RESULT_ARBITRARY_AND_CP270.json"),
    ("test_mixed_sign_words", "RESULT_MIXED_WORDS.json"),
    ("verify_cp274", "RESULT.json")
]

def sha(data):
    return hashlib.sha256(data).hexdigest()

def body(raw):
    s = raw.decode('utf-16' if raw[:2] in [b'\xff\xfe', b'\xfe\xff'] else 'utf-8-sig')
    data = json.loads(s[s.index('{'):])
    data.pop('elapsed_sec', None)
    return data

def execute(pair):
    name, target = pair
    cp = 'cp274' if name == 'verify_cp274' else 'cp273'
    base = Path('research/experiments') / cp
    src, ref = base / (name + '.py'), base / target
    args = [sys.executable, '-I', '-B', str(src.resolve())]
    tmp = Path.cwd() / ('audit-temp-' + uuid4().hex)
    tmp.mkdir()
    (tmp / base).mkdir(parents=True)
    try:
        proc = subprocess.run(args, cwd=tmp, capture_output=True)
        raw = proc.stdout
        if cp == 'cp274' and proc.returncode == 0:
            raw = (tmp / ref).read_bytes()
    finally:
        (tmp / ref).unlink(missing_ok=True)
        for d in (tmp / base, tmp / base.parent, tmp / base.parent.parent, tmp):
            d.rmdir()
    expected = ref.read_bytes()
    result = dict(source=src.as_posix(), source_sha256=sha(src.read_bytes()),
                  reference=ref.as_posix(), reference_sha256=sha(expected),
                  exit_code=proc.returncode, stderr=proc.stderr.decode(errors='replace'),
                  actual_sha256=sha(raw))
    if proc.returncode:
        result['stdout'] = proc.stdout.decode(errors='replace')
    else:
        got = body(raw)
        result['equal_json_except_elapsed_and_progress'] = got == body(expected)
        result['result'] = got
    return result

if __name__ == '__main__':
    with ThreadPoolExecutor(4) as pool:
        reports = list(pool.map(execute, files))
    receipt = dict(root=str(Path.cwd()), python=sys.version, executable=sys.executable,
                   platform=platform.platform(), sympy=sympy.__version__, flint=flint.__version__,
                   working_directory="separate temporary directory for each script",
                   command="[executable, '-I', '-B', absolute source path]", records=reports)
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(json.dumps(receipt, indent=2) + '\n', encoding='utf-8')
        for r in reports:
            print(r['source'], r['exit_code'], r.get('equal_json_except_elapsed_and_progress'))
    else:
        print(json.dumps(receipt, indent=2))
    sys.exit(0 if all(r.get('equal_json_except_elapsed_and_progress') for r in reports) else 1)
