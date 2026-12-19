"""Build a complete theorem inventory from Lean and fail closed on proof dependencies."""
from pathlib import Path
import re, subprocess, csv
root = Path(__file__).resolve().parent
sources = sorted(root.glob('papers/lean/Papers/*/*.lean'))
names = {}
for path in sources:
    code = path.read_text()
    if re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|axioms|native_decide)\b',code):
        raise SystemExit(f'Unexpected proof escape in {path.name}')
    namespace = 'Papers.'+path.parent.name
    assert 'namespace '+namespace+'\n' in code
    for n in re.findall(r'^theorem (\w+)',code,re.M):
        name = namespace+'.'+n
        assert name not in names
        names[name] = str(path.relative_to(root))
assert names
audit = root/'Audit.lean'
audit.write_text('import Papers\n'+
                 ''.join(f'#check {n}\n#print axioms {n}\n' for n in names))
result = subprocess.run(['lake','env','lean','Audit.lean'],cwd=root,text=True,
                        stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
if result.returncode:
    raise SystemExit(result.stdout)
rows = []
receipts = []
sig = ''
for line in result.stdout.splitlines():
    if not line.startswith("'"):
        sig += ' '+line.strip()
        continue
    name = list(names)[len(rows)]
    assert sig.strip().startswith(name+' '), (name,sig)
    hit = re.fullmatch("'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line)
    assert hit, line
    deps = set(hit[1].split(', ')) if hit[1] else set()
    assert deps <= {'propext','Classical.choice','Quot.sound'}, deps
    rows.append([name,names[name],sig.strip(),line])
    receipts.append(line)
    sig = ''
assert not sig and len(rows) == len(names)
(root/'axioms.txt').write_text('\n'.join(receipts)+'\n')
with (root/'assumptions.tsv').open('w', newline='') as f:
    out = csv.writer(f,delimiter='\t',lineterminator='\n')
    out.writerow(['theorem','source','Lean signature with hypotheses','axiom receipt'])
    out.writerows(rows)
print(f'{len(rows)} theorem signatures and kernel receipts checked. No custom axioms or placeholders.')
