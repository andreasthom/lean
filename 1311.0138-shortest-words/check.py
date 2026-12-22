"""Check the package pins, source files and the two independently elaborated interfaces."""
from pathlib import Path
import difflib
import json
import re
import subprocess
import tempfile

def run(*args):
    return subprocess.check_output(args, text=True).strip()

def require(cond, msg):
    if not cond:
        raise SystemExit(msg)

pins = json.loads(Path("lake-manifest.json").read_text())["packages"]
for dep in pins:
    path = Path(".lake/packages") / dep["name"]
    require(dep["type"] == "git" and re.fullmatch("[0-9a-f]{40}", dep["rev"]), dep["name"])
    require(run("git", "-C", str(path), "rev-parse", "HEAD") == dep["rev"], f"Wrong revision in {path}")
    if dep["name"] == "mathlib":
        require((path / "lean-toolchain").read_text() == Path("lean-toolchain").read_text(),
                "Toolchain mismatch")
print(f"Verified {len(pins)} package revisions and the Mathlib toolchain.", flush=True)

for file in [*Path(".").glob("*.lean"), *Path("ShortestWords").rglob("*.lean")]:
    body = file.read_text()
    require(not file.is_symlink() and re.match(r"^(?:/-.*?-/\s*)?module\n", body, re.S), str(file))
    require(len(body.splitlines()) <= 10000, f"Source too long in {file}")
    if file.name == "Challenge.lean":
        require(len(body.encode()) <= 102400 and len(body.splitlines()) <= 1000, "Challenge too long")
    else:
        require(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b", body),
                f"Check proof in {file}")

config = json.loads(Path("comparator.json").read_text())
names = config["theorem_names"]
challenge = Path("Challenge.lean").read_text()
require(challenge.count("by sorry") == len(names), "Unexpected Challenge placeholders")
defs = []
prefix = []
for line in challenge.splitlines():
    if line.startswith("namespace "):
        prefix.append(line.split()[1])
    elif prefix and line == "end " + prefix[-1]:
        prefix.pop()
    elif m := re.match(r"^(?:def|abbrev|structure) ([\w.]+)\b", line):
        defs.append(".".join(prefix+[m[1]]))
cmds = ["set_option pp.universes true", "set_option pp.explicit true",
        "set_option pp.fullNames true", "set_option pp.proofs true"]
cmds += ["#print " + d for d in defs] + ["#check @" + n for n in names]

def interface(module, path):
    path.write_text("module\nimport " + module + "\n" + "\n".join(cmds) + "\n")
    return run("lake", "env", "lean", "--trust=0", "-DwarningAsError=true", str(path))

with tempfile.TemporaryDirectory() as d:
    path = Path(d) / "Inspect.lean"
    first = interface(config["challenge_module"], path)
    second = interface(config["solution_module"], path)
    # Lean shares auxiliary numeral proofs within a file. Their generated
    # names depend on module boundaries. Check actual conversion below.
    def normalize(s):
        return re.sub(r"ShortestWords\.\w+\._proof_\d+\b", "_auxProof", s)
    first, second = normalize(first), normalize(second)
    if first != second:
        print("\n".join(difflib.unified_diff(first.splitlines(), second.splitlines()))[:2000])
        raise SystemExit("Printed interfaces differ")
print(f"Matching output for {len(defs)} declarations and {len(names)} theorem types.")


# Elaborate a second namespace containing exactly the Challenge definitions.
# Every definition must be definitionally equal to the Solution version.
# Fill the seven Challenge proofs with the corresponding Solution terms.
binders = {"shortest_words": "", "rate_lower": " h", "nilpotent_growth": "",
           "almost_law": " k h", "normal_girth": " H", "residual_attained": " n",
           "maximum_error": " k w"}
source = challenge.replace("module\n", "module\npublic import Solution\n", 1)
source = source.replace("namespace ShortestWords", "namespace Comparison")
source = source.replace("end ShortestWords", "end Comparison")
for full in names:
    name = full.split(".")[-1]
    source = source.replace("by sorry", full + binders[name], 1)
for full in defs:
    source += f"\nexample : @{full.replace('ShortestWords.', 'Comparison.')} = @{full} := rfl\n"
with tempfile.TemporaryDirectory() as d:
    path = Path(d) / "Conversion.lean"
    path.write_text(source)
    subprocess.run(["lake", "env", "lean", "--trust=0", "-DwarningAsError=true", str(path)], check=True)
print("All definition equalities and proof applications passed.")
