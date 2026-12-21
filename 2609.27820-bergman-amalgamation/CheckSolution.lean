module

import Solution
import Lean.Util.CollectAxioms

#check Bergman.conditional_amalgamation

open Lean in
run_cmd do
  let deps ← collectAxioms ``Bergman.conditional_amalgamation
  for ax in deps do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Bergman.conditional_amalgamation   {deps}"
