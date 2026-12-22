"""Assemble the single-file certificate, with its source license and audit."""
from pathlib import Path
import re
import sys

project = Path(__file__).resolve().parent.parent
out = Path(sys.argv[1]) if len(sys.argv) > 1 else project / "Bergman2609_27820.lean"
vendor = project / "Vendor/BanachProbability"
deps = [vendor / "Defs.lean"] + [
    vendor / "Schatten" / (name + ".lean") for name in
    "Basic Spectral Dilation Trace Triangle Space Horn Complex".split()
]
order = """Bounds Frames Plucker Schatten Exterior FrameBounds Minors Forms Curvature Kernel
Embedding Pullback DirectSum Schur Models Fourier PropositionC Characters Faithful Amalgamation Decomposition Circle
Weights Axes Polar Rigidity Spectral PeterWeyl Setup Linearity Reduction Construction""".split()
src = [project / "Bergman" / (name + ".lean") for name in order]
assert set(src) == set((project / "Bergman").glob("*.lean"))
assert set(deps) == set(vendor.rglob("*.lean"))
imports = {}
blocks = []
for path in deps + [project / "Grassmannian/HermitianSquares.lean"] + src + [project / "Bergman.lean", project / "Audit.lean"]:
    body = []
    for line in path.read_text().splitlines():
        if line == "module" or (path.name == "Audit.lean" and line.startswith("import all ")):
            continue
        match = re.fullmatch(r"(?:public )?import (\S+)", line)
        if match:
            name = match[1]
            if name.startswith(("Mathlib.", "Lean.", "TauCeti.", "PaperLib.")):
                imports[name] = None
            else:
                assert name.startswith(("Grassmannian.", "Bergman", "BanachProbability."))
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
-- The audit inspects the proof of the central Fourier theorem for its scalar formula.
import all PaperLib.RepresentationTheory.Compact.BochnerGodement.Pontryagin

/-!
# Bergman's amalgamation problem over the circle

Andreas Thom, arXiv:2609.27820v2. Lean and Mathlib v4.37.0.
The project pins TauCeti in lake-manifest.json and includes eight PaperLib modules
from https://github.com/google-deepmind/formal-papers at
c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823 (Apache-2.0).
This conditional formalization follows Sections 2–5. See Bergman.paper_certificate
for the single Catlin–D’Angelo hypothesis and the statements proved from it.
Bergman.amalgamation isolates the proof of Theorem B for the dependency audit.
Developed with substantial AI assistance. Apache-2.0.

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

