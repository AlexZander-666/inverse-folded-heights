"""Check a pre-existing read-only package cache against the supplied Git lock."""
import hashlib, json, os, pathlib, subprocess, tomllib
from pathlib import Path
root=Path(os.environ['DEPS'])
def run(*args):
    return subprocess.check_output(args,text=True).strip()
def git(p,*args): return run('git','--no-optional-locks','-C',str(p),*args)
def digest(f): return hashlib.sha256(Path(f).read_bytes()).hexdigest()
manifest=json.loads(Path('lake-manifest.json').read_text())
deps={p['name']:p['rev'] for p in manifest['packages']}
lake=tomllib.loads(Path('lakefile.toml').read_text())
assert lake['require'][0]['rev']==deps['mathlib']
assert lake['lean_lib'][0]['roots']==Path('modules').read_text().splitlines()
ml=root/'mathlib'
assert json.loads((ml/'lake-manifest.json').read_text())['name']=='mathlib'
assert Path('lean-toolchain').read_text().strip()==(ml/'lean-toolchain').read_text().strip()
ml_deps=json.loads((ml/'lake-manifest.json').read_text())['packages']
assert {p['name']:p['rev'] for p in ml_deps}=={k:v for k,v in deps.items() if k!='mathlib'}
assert {p.name for p in root.iterdir() if p.is_dir()}==set(deps)
for name,want in sorted(deps.items()):
    p=root/name
    got=git(p,'rev-parse','HEAD')
    assert got==want,(name,got,want)
    git(p,'diff-index','--quiet','HEAD','--')
    print(name,got,'tracked clean')
assert '4.33.1' in run('lean','--version')
print('Mathlib upstream lock',digest(ml/'lake-manifest.json'))
imports={l.split()[1] for p in Path('.').glob('*.lean') for l in p.read_text().splitlines() if l.startswith('import Mathlib.')}
for imp in sorted(imports):
    f=ml/'.lake/build/lib/lean'/Path(*imp.split('.')).with_suffix('.olean')
    print('cached',imp,digest(f))
print('DEPENDENCIES OK',len(deps),'direct Mathlib imports',len(imports))
