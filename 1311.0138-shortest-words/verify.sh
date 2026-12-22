#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake env lean --version
lake build Solution Challenge
lake env lean --trust=0 -DwarningAsError=true Audit.lean
python3 check.py
