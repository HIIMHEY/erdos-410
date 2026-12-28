"""Read-only inventory of the protected auxiliary receipts. No Lean execution."""
from pathlib import Path
import json
import hashlib
import sys

def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def read(f):
    b=f.read_bytes()
    return b.decode("utf-16" if b.startswith((b'\xff\xfe',b'\xfe\xff')) else "utf-8-sig")

def receipt(f):
    rows=read(f).splitlines()
    v=[json.loads(line) for line in rows if line.startswith('{') and '"accepted"' in line]
    assert len(v)==1
    v=v[0]
    ret={key:v[key] for key in ['target','accepted','comparator_exit','challenge_sha256','modules_sha256']}
    ret['log']=f.as_posix()
    ret['log_sha256']=sha(f)
    ret['seal']=next(line for line in rows if 'SEAL 0 ' in line)
    ret['match']={k:[p.name for p in f.parent.glob('*.lean*') if sha(p)==digest]
          for k,digest in {**v['modules_sha256'],'challenge':v['challenge_sha256']}.items()}
    return ret

def inventory():
    d=Path('research/notes/cp239_draft')
    r=[receipt(f) for f in sorted(d.glob('*_COMPARATOR.log'))]
    strict={f.name:read(f).strip().splitlines()[-1] for f in [d/'MOD3_PARITY_Q6_STRICT_2.log',d/'Z2_PART_C_STOPPING_STRICT_2.log']}
    ledger={}
    for n in range(240,275):
        p=json.loads(Path(f'research/notes/checkpoints/cp{n}.json').read_bytes())
        evidence=p['evidence']+[f for c in p['claims'] for f in c['evidence']]
        ledger[n]=sorted(set(f for f in evidence if '.lean' in f.lower() or 'comparator' in f.lower()))
    files=[str(f) for n in range(240,275) for folder in ('research/experiments','research/notes') for d in Path(folder).glob('cp'+str(n)+'*') for f in d.rglob('*') if f.is_file() and ('.lean' in f.name.lower() or 'comparator' in f.name.lower())]
    canonical=[str(f) for n in range(239,275) for f in Path('research/Research410/Lemmas').glob(f'CP{n}*.lean')]
    return dict(cp239=r,local_only=strict,cp240_274_references=ledger,
                cp240_274_lean_or_comparator_files=files,cp239_274_canonical_modules=canonical)

if __name__=='__main__':
    data=inventory()
    for r in data['cp239']:
        print(r['target'],r['accepted'],r['comparator_exit'],r['match'])
    print(data['local_only'],sum(map(len,data['cp240_274_references'].values())),data['cp240_274_lean_or_comparator_files'],data['cp239_274_canonical_modules'])
    Path(sys.argv[1]).write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
