#!/usr/bin/env bash
# Compile the current working tree in a temporary directory from the repository root.
set -euo pipefail
cd "$(dirname "$0")/../.."
project="$PWD"
instance=data/symmetric-sextic-residual
temp="$(mktemp -d)"
trap 'rm -rf "$temp"' EXIT
mkdir "$temp/Proposal"
cp "$instance"/*.lean "$instance/instance.rec" "$temp/Proposal/"
python3 - "$temp" "${1:-local}" <<'PY'
from pathlib import Path
import sys,yaml
sys.path.insert(0,'scripts/proposals')
from check import module_order,target_source,parse_header_imports
out=Path(sys.argv[1])
p=out/'Proposal'
(out/'HodgeTarget.lean').write_text(target_source(yaml.safe_load((p/'instance.rec').read_text())))
files={f.name:f.read_bytes() for f in p.glob('*.lean')}
order,_=module_order(files)
needed=set(order) if sys.argv[2]=='all' else set()
def add(name):
    if name in needed: return
    needed.add(name)
    deps,_=parse_header_imports(name,files[name],allow_proposal=True)
    for dep in deps: add(dep)
for name in ['Projective','Grading','Boundary','Base','Transfer']:
    add(name+'.lean')
(out/'order').write_text(''.join('Proposal/'+name[:-5]+'\n' for name in order if name in needed))
PY
cat "$temp/order"
if [[ "${1:-}" == plan ]]; then exit 0; fi
cd "$project/formal/lean"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake build +HodgeComputer.Verify $(grep -h '^import HodgeComputer' "$temp"/Proposal/*.lean | awk '{print "+"$2}' | sort -u)
export LEAN_PATH="$(lake env printenv LEAN_PATH):$temp"
export PATH="$(lean --print-prefix)/bin:$PATH"
cd "$temp"
compile() {
  echo "Compiling $1"
  lean -DmaxHeartbeats=0 -DmaxRecDepth=0 -o "$1.olean" "$1.lean"
}
compile HodgeTarget
while read -r mod; do
  compile "$mod"
  leanchecker --verbose "${mod//\//.}"
done < order
cat >Axioms.lean <<'LEAN'
import Proposal.Projective
import Proposal.Grading
import Proposal.Base
import Proposal.Boundary
import Proposal.Transfer
open SymmetricSexticResidual
#print axioms Slope.norm_degrees
#print axioms Slope.exact_quotient
#print axioms Slope.section_degree
#print axioms Slope.section_legal
#print axioms SheetCalculus.sum_regular
#print axioms SheetCalculus.sheet_ratio
#print axioms SheetCalculus.mixed_log
#print axioms SheetCalculus.product_clear
#print axioms Boundary.boundary_on_conic
#print axioms Radial.homogeneous_lift
#print axioms Slope.verify342
LEAN
lean Axioms.lean
