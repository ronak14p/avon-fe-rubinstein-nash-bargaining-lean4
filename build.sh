#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1797638400
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
export PYTHONDONTWRITEBYTECODE=1
pin=$(cat lean-toolchain)
toolchain=${pin//\//--}
toolchain=${toolchain//:/---}
bindir="${ELAN_HOME:-$HOME/.elan}/toolchains/$toolchain/bin"
if [[ -x "$bindir/lake" ]]; then
    export PATH="$bindir:$PATH"
fi
lean --version
lake build
python3 audit.py
python3 verify.py | tee verification.txt
tectonic -C -Z deterministic-mode --keep-logs main.tex
if grep -E 'Overfull|Underfull|Warning|Missing character' main.log; then
    exit 1
fi
rm main.log
qpdf --check main.pdf
python3 - <<'PY'
from pathlib import Path
import getpass, re, subprocess
meta = subprocess.check_output(['pdfinfo','main.pdf'])
assert re.search(rb'Pages:\s+13\b', meta)
raw = [meta, subprocess.check_output(['pdftotext','main.pdf','-']),
       subprocess.check_output(['qpdf','--qdf','--object-streams=disable','main.pdf','-'])]
files = sorted(str(p) for p in Path('.').rglob('*') if '.lake' not in p.parts
               and p.is_file() and p.name != 'SHA256SUMS.txt')
raw += [Path(p).read_bytes() for p in files if p.endswith(('.tex','.md','.lean','.tsv','.txt'))]
data = b'\n'.join(raw)
local = getpass.getuser().encode()
if (len(local) >= 5 and local in data) or re.search(
        rb'/(?:home|Users|mnt)/|[a-z]:\\[a-z]+\\|\bd-?0[0-9]{3}\b|_[0-9]{4}\b', data, re.I):
    raise SystemExit('Publication privacy check failed')
print("PASS  13 pages, no private identifiers detected")
listed = [line[66:] for line in Path('SHA256SUMS.txt').read_text().splitlines()]
assert listed == files, "Manifest coverage differs"
PY
sha256sum --check SHA256SUMS.txt
