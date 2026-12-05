import Lean
import Fl4ProofsA64
open Lean Meta

def stdAxS11 : List Name := [``propext, ``Classical.choice, ``Quot.sound]

-- AX probe: every constant of the Fl4ProofsA64.P3.Ut* modules (merged Untyped line) depends only on the three
-- standard axioms (no sorryAx, no ofReduceBool, no user axiom).
#eval show MetaM Unit from do
  let env ← getEnv
  let mut bad : Array (Name × Name) := #[]
  let mut n := 0
  for i in [0:env.header.moduleNames.size] do
    let mn := env.header.moduleNames[i]!
    if mn.toString.startsWith "Fl4ProofsA64.P3.Ut" then
      for c in env.header.moduleData[i]!.constNames do
        n := n + 1
        let axs ← collectAxioms c
        for a in axs do
          if !stdAxS11.contains a then bad := bad.push (c, a)
  IO.println s!"does not depend on non-standard axioms: checked {n} constants, bad {bad.size}"
  for (c, a) in bad do IO.println s!"BAD {c} {a}"
#print axioms Fl4ProofsA64.P3.Sched.handleInterrupt_presC
#print axioms Fl4ProofsA64.P3.Sched.fl4HandleTimeout_presA
