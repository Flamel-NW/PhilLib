import PhilLibMathlib
import PhilLibMathlibTest.Models
import PhilLibMathlibTest.Parthood
import Lean.Util.CollectAxioms
import Lean.Elab.BuiltinCommand

/-! Check the transitive axiom footprint of every bridge and its clients. -/

open Lean

run_meta do
  let env ← getEnv
  let mut checked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`PhilLibMathlib).isPrefixOf mod || (`PhilLibMathlibTest).isPrefixOf mod then
      for c in data.constants do
        for a in ← collectAxioms c.name do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "Unexpected axiom {a} in {c.name}"
        checked := checked + 1
  if checked == 0 then throwError "Missing adapter declarations"
  logInfo m!"Checked axiom dependencies of {checked} adapter and client declarations."
