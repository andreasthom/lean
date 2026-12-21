#!/bin/sh
set -eu
cd "$(dirname "$0")"
if ! command -v lake >/dev/null 2>&1; then
  printf '%s\n' 'Install Elan or put its bin directory on PATH.' >&2
  exit 1
fi
lake env lean --version
lake build
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true CheckSolution.lean
lake build Challenge
