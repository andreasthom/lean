#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake env lean --version
lake build
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake build Challenge
python3 scripts/check.py
if [ "$#" -gt 0 ]; then
  python3 scripts/check-reference.py "$1"
fi
