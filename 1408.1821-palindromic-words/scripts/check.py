"""Check the package pins, source layout and separately elaborated interfaces."""
from pathlib import Path
import json
import re
import subprocess
import tempfile

def run(*cmd):
    return subprocess.check_output(cmd, text=True).strip()

def require(ok, message):
    if not ok:
        raise SystemExit(message)

manifest = json.loads(Path("lake-manifest.json").read_text())
for dep in manifest["packages"]:
    path = Path(".lake/packages") / dep["name"]
    require(dep["type"] == "git" and re.fullmatch("[0-9a-f]{40}", dep["rev"]), dep["name"])
    require(run("git", "-C", str(path), "rev-parse", "HEAD") == dep["rev"], f"Wrong revision in {path}")
    if dep["name"] == "mathlib":
        require((path / "lean-toolchain").read_text() == Path("lean-toolchain").read_text(),
                "Toolchain mismatch")
print(f"Verified {len(manifest['packages'])} Git revisions and the Mathlib toolchain.", flush=True)

for file in [*Path(".").glob("*.lean"), *Path("PalindromicWidth").glob("*.lean")]:
    body = file.read_text()
    require(not file.is_symlink() and body.startswith("module\n"), f"Invalid module {file}")
    require(len(body.splitlines()) <= 10000, f"Source too long in {file}")
    if file.name == "Challenge.lean":
        require(len(body.encode()) <= 102400 and len(body.splitlines()) <= 1000, "Challenge too long")
    else:
        require(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b", body),
                f"Check proof in {file}")

config = json.loads(Path("comparator.json").read_text())
names = config["theorem_names"]
challenge = Path("Challenge.lean").read_text()
require(names == ["PalindromicWidth." + n for n in re.findall(r"^theorem (\w+)", challenge, re.M)],
        "Comparator target list mismatch")
require(challenge.count("by sorry") == len(names), "Unexpected Challenge placeholders")
defs = re.findall(r"^(?:noncomputable )?def ([\w.]+) ", challenge, re.M)
commands = ["set_option pp.universes true", "set_option pp.explicit true",
            "set_option pp.fullNames true", "set_option pp.proofs true"]
commands += ["#print " + (n.removeprefix("_root_.") if n.startswith("_root_.") else
                         "PalindromicWidth." + n) for n in defs] + ["#check @" + n for n in names]

def interface(module, path):
    path.write_text("module\nimport " + module + "\n" + "\n".join(commands) + "\n")
    return run("lake", "env", "lean", "--trust=0", "-DwarningAsError=true", str(path))

with tempfile.TemporaryDirectory() as d:
    path = Path(d) / "Inspect.lean"
    first = interface(config["challenge_module"], path)
    second = interface(config["solution_module"], path)
    if first != second:
        import difflib
        print("\n".join(difflib.unified_diff(first.splitlines(), second.splitlines()))[:2000])
        raise SystemExit("Printed interfaces differ")
print(f"Matching Lean output for {len(defs)} definitions and {len(names)} theorem types.")
