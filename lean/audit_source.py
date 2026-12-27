"""Build and validate a source-level audit script for the exact list of local declarations."""
from pathlib import Path
import sys, re, hashlib
modules = Path("modules").read_text().splitlines()
names = []
types = {}
for module in modules:
    text = Path(module + ".lean").read_text()
    if re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern|opaque|noncomputable|run_tac|run_cmd)\b', re.sub(r'/-.*?-/|--[^\n]*', '', text, flags=re.S)):
        raise RuntimeError("Check restricted constructs: " + module)
    scope = []
    for line in text.splitlines():
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        if line.startswith("end "):
            assert scope.pop() == line.split()[1]
        m = re.match(r"^(theorem|structure|def|abbrev|scoped instance) ([^ :({]+)", line)
        if not m:
            continue
        name = ".".join(scope+[m[2]])
        assert name not in types
        types[name] = m[1]
        names.append(name)
    assert not scope
script = 'import VerifiedFibre\nset_option pp.universes false\n\n'
for name in names:
    script += '#check @'+name+'\n#print axioms '+name+'\n'
for name in ['FibreSpecification','Original','letter','count','f','Canon','restore','width','InBox','code','rules','Feasible',
             'Legal','start','following','stage','output','uniqueB','Shape.Partition','Shape.extract',
             'Graph.search','Work.visit','Budget.units','Budget.timedNext','Budget.bitBudget','W','inputBits',
             'Storage.Archive','Storage.save','Storage.accepts','Storage.decode','Storage.fields',
             'Storage.word','Storage.unframe','Storage.restoreData','Storage.encode','Storage.readBinary',
             'Storage.ask','Storage.advance','Storage.decisions','Storage.emit']:
    script += '#print Fold72.' + name + '\n'
if sys.argv[1:] == ['generate']:
    Path('../examples/Audit.lean').write_text(script)
elif sys.argv[1:]:
    assert Path('../examples/Audit.lean').read_text()==script
    raw = Path(sys.argv[1]).read_text()
    assert not re.search(r': (error|warning)|sorryAx|Lean.ofReduceBool',raw)
    found = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",raw)
    names_found = [n for n,_ in found]
    if names_found!=names:
        print("omitted", [n for n in names if n not in names_found][:10])
        raise RuntimeError('axiom lines or order mismatch')
    used = {x.strip() for _,ls in found for x in ls.split(',') if x.strip()}
    assert used <= {'propext','Classical.choice','Quot.sound'},used
    print('ACCEPTED AXIOM SET',sorted(used))
else:
    raise SystemExit('use generate or pass an audit log')
print('declarations',len(names),'theorems',sum(t=='theorem' for t in types.values()),
      'proof modules',len(modules),'audit SHA256',hashlib.sha256(script.encode()).hexdigest())
