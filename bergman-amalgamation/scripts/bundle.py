"""Assemble the single-file certificate, with its source license and audit."""
from pathlib import Path
import re
import sys

project = Path(__file__).resolve().parent.parent
out = Path(sys.argv[1]) if len(sys.argv) > 1 else project / "BergmanCertificate.lean"
vendor = project / "Vendor/BanachProbability"
deps = [vendor / "Defs.lean"] + [
    vendor / "Schatten" / (name + ".lean") for name in
    "Basic Spectral Dilation Trace Triangle Space Horn Complex".split()
]
order = """Bounds Frames Plucker Schatten Exterior FrameBounds Quadratic Kernel
DirectSum Characters Amalgamation Decomposition Circle Weights Axes Polar Rigidity
Schur Virtual Supported Average Cancel Spectral PeterWeyl Reduction Linearity""".split()
src = [project / "Bergman" / (name + ".lean") for name in order]
assert set(src) == set((project / "Bergman").glob("*.lean"))
assert set(deps) == set(vendor.rglob("*.lean"))
imports = {}
blocks = []
for path in deps + src + [project / "Audit.lean"]:
    body = []
    for line in path.read_text().splitlines():
        if line == "module":
            continue
        match = re.fullmatch(r"(?:public )?import (\S+)", line)
        if match:
            name = match[1]
            if name.startswith(("Mathlib.", "Lean.")):
                imports[name] = None
            else:
                assert name.startswith(("Bergman", "BanachProbability."))
            continue
        body.append(line)
    content = "\n".join(body).strip()
    if path == vendor / "Schatten/Horn.lean":
        content = content.replace("norm_toEuclideanLin_sq", "horn_norm_toEuclideanLin_sq")
    if path.name != "Audit.lean":
        assert content.count("@[expose] public ") >= 1
        content += "\nend"
    blocks.append("/-! ## " + str(path.relative_to(project)) + " -/\n\n" + content)
header = """module

""" + "\n".join("public import " + n for n in imports) + """

/-!
# Bergman's amalgamation problem over the circle

Lean and Mathlib v4.37.1. The main theorem Bergman.paper_certificate assumes
the specialized CatlinDAngelo implication in each positive rank.
The Schur coefficient assertion Bergman.propositionC also requires
signed expansions. The statements and axiom checks are at the end.

The first nine sections adapt the Apache-2.0 sources of
https://github.com/vltanh/lean4-banach-probability at
99a20ee58aba461c66f253ea2a3f56765106b03d. Their imports and section
boundaries were merged. Horn uses an explicit simplification of
Function.swap and a renamed private lemma. Space and Complex use
FiniteDimensional.completeSpace. The original license follows.
-/

 /-
""" + (project / "Vendor/LICENSE").read_text().rstrip() + "\n-/\n\n"
out.write_text(header + "\n\n".join(blocks) + "\n")

