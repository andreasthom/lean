"""Check the first argument of width_gt_one_of_odd_order_solvable against a pinned upstream header."""
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import tempfile

REV = "ba8ec35982ceecbd31ca987cbe0cee30477f4883"
BLOB = "b9abdd284e6a055d87755023c414b15dd6bdd07f"
MODULE = "OddOrder/FeitThompson.lean"
if len(sys.argv) != 2:
    raise SystemExit("Pass the path to a separate git checkout of yawara/odd-order.")
repo = Path(sys.argv[1]).resolve()
source = subprocess.check_output(["git", "-C", str(repo), "show", f"{REV}:{MODULE}"])
if hashlib.sha1(f"blob {len(source)}\0".encode() + source).hexdigest() != BLOB:
    raise SystemExit("Unexpected upstream source blob.")
header = re.search(r"^theorem feitThompson (.+?\))\s*:\s+(.*?)\s*:=", source.decode(), re.M | re.S)
if not header:
    raise SystemExit("The expected theorem header is missing.")
binders, result = header.groups()
print(f"yawara/odd-order {REV} · {MODULE}", flush=True)
print(header.group(0)[:-2], flush=True)

# Compare the definition of the first parameter, with one common arbitrary universe.
# No axiom, theorem body or proof of the external result is introduced.
check = """module
import Solution
import Lean
open Lean
set_option linter.unusedVariables false in
def PinnedFT : Prop := ∀ """ + binders + ", " + result + """

-- Check that the source type itself can be applied at the public endpoint.
universe u
example {G : Type u} [Group G] [IsSimpleGroup G] [Finite G]
    (source : PinnedFT.{u}) (hne : ∃ a b : G, a * b ≠ b * a) :
    ∃ X : Set G, Subgroup.closure X = ⊤ ∧ 1 < PalindromicWidth.pw X :=
  PalindromicWidth.finite_simple_exists_width_gt_one source hne

run_cmd do
  let env ← getEnv
  let some thm := env.find? ``PalindromicWidth.width_gt_one_of_odd_order_solvable | throwError "missing result"
  let some ref := env.find? ``PinnedFT | throwError "missing reference"
  unless thm.levelParams.length == 1 && ref.levelParams.length == 1 do
    throwError "unexpected number of universe parameters"
  let u := Level.param `v
  let some input := env.find? ``Group.OddOrderImpliesSolvable | throwError "missing interface"
  unless (thm.instantiateTypeLevelParams [u]).bindingDomain! ==
      mkConst ``Group.OddOrderImpliesSolvable [u] do
    throwError "unexpected first hypothesis"
  let actual := input.instantiateValueLevelParams! [u]
  let expected := ref.instantiateValueLevelParams! [u]
  unless actual.eqv expected do
    throwError "type mismatch: {actual} vs {expected}"
  let mut lhs := actual
  let mut rhs := expected
  for _ in [:4] do
    unless lhs.isForall && rhs.isForall && lhs.binderInfo == rhs.binderInfo do
      throwError "binder mismatch"
    lhs := lhs.bindingBody!
    rhs := rhs.bindingBody!
  logInfo "MATCH. Same type up to bound variable names and universe renaming. Binder modes agree. The public theorem accepts the source type."
"""
with tempfile.TemporaryDirectory() as d:
    name = Path(d) / "CheckReference.lean"
    name.write_text(check, encoding="utf-8")
    subprocess.run(["lake", "env", "lean", "--trust=0", "-DwarningAsError=true", str(name)], check=True)
