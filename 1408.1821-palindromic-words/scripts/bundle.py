"""Write a standalone certificate with only Mathlib and Lean imports."""
from pathlib import Path
import re
import sys

project = Path(__file__).resolve().parents[1]
parts = ("Basic Width Letters Length CommutatorWidth Involutions OddOrder "
         "Alternating Covering ClassCovering ClassSizes Consequences").split()
files = [project / "PalindromicWidth" / (name + ".lean") for name in parts]
assert set(files) == set((project / "PalindromicWidth").glob("*.lean"))
imports, blocks = [], []
for path in files + [project / "Solution.lean", project / "Audit.lean"]:
    text = path.read_text()
    for line in re.findall(r"^(?:public )?import (?:Mathlib|Lean)\..*$", text, re.M):
        if line not in imports:
            imports.append(line)
    body = re.sub(r"^(?:(?:public )?import .*|module)\n", "", text, flags=re.M).strip()
    if "public section" in body:
        body += "\nend"
    blocks.append("/-! ## " + path.name + " -/\n\n" + body)
header = """/-!
# Palindromic words in simple groups

Elisabeth Fink and Andreas Thom, arXiv:1408.1821v2.
Lean formalization by Andreas Thom with substantial assistance from OpenAI Codex.
Apache-2.0. Lean and Mathlib v4.37.1. See namespace PalindromicWidth for the
nine statements, including the conditional results and their explicit inputs.
-/"""
Path(sys.argv[1]).write_text("module\n\n" + "\n".join(imports) + "\n\n" +
                            header + "\n\n" + "\n\n".join(blocks) + "\n")
