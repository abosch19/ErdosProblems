#!/bin/sh
# Build the library and replay the audited declarations. Run from any directory.
set -eu
cd "$(dirname "$0")"
private_elan="$(cd ../../.. && pwd)/.cache/elan"
if [ -x "$private_elan/bin/lake" ]; then
    export ELAN_HOME="$private_elan"
    export PATH="$private_elan/bin:$PATH"
fi
if ! command -v lake >/dev/null 2>&1; then
    echo "Install Lean with elan. See problems/243/lean/README.md." >&2
    exit 1
fi
lake build
lake env lean --trust=0 -DwarningAsError=true CheckAxioms.lean > .lake/build/axioms.txt
cat .lake/build/axioms.txt
diff -u ../checks/axioms.txt .lake/build/axioms.txt
lake env leanchecker -v Erdos243
