/-
P3 (aarch64, A64-P3 Untyped, Stage 4 dispatch): **what the whole Retype invocation keeps of the spec state the
dispatch reads** (`Sched.BodyOKA`): the globals (`SpecGlobA`), the last machine time, and every TCB and SC object.

* `UtKeepA σ σ'`: the four facts.
* `UtKeepA.ofNew`: from the body's `UtNewObjA` (`utRtBody_newObjA`) and `utRtBody_lastA`.
* `UtKeepA.vcInit`: across `vcpu::init` on the new VCPUs (`utVcInitA` only rewrites VCPU objects).

No named premise. New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtRtLastA
import Fl4ProofsA64.P3.UtFullIpcA
import Fl4ProofsA64.P3.UtVcInitA
import Fl4ProofsA64.P3.UtKeepCurA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4SpecA64 Classical

noncomputable section

/-- The facts of a Retype invocation `BodyOKA` reads (module docstring). -/
structure UtKeepA (σ σ' : State Unit) : Prop where
  glob : SpecGlobA σ σ'
  last : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime
  tcb : ∀ p x, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb x)
  sc : ∀ p y k, σ.kheap p = some (.schedContext y k) → σ'.kheap p = some (.schedContext y k)

theorem UtKeepA.cur {σ σ' : State Unit} (K : UtKeepA σ σ') : UtKeepCurA σ σ' :=
  ⟨K.glob, K.last, fun x h => K.tcb _ x h, fun y k h => K.sc _ y k h⟩

theorem UtKeepA.ofNew {σ σ' : State Unit} {P : ObjRef → Prop} {d : KernelObject} (O : UtNewObjA σ σ' P d)
    (h : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime) : UtKeepA σ σ' :=
  ⟨O.glob, h, fun p x g => O.keep p _ g (fun _ _ e => by cases e),
    fun p y k g => O.keep p _ g (fun _ _ e => by cases e)⟩

theorem UtKeepA.vcInit {σ σ' : State Unit} (K : UtKeepA σ σ') (Q : ObjRef → Prop) :
    UtKeepA σ (utVcInitA Q σ') := by
  refine ⟨K.glob.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩,
    K.last, fun p x g => ?_, fun p y k g => ?_⟩
  · have h := K.tcb p x g
    show (if Q p then (σ'.kheap p).map utVcObjA else σ'.kheap p) = _
    split_ifs <;> simp [h, utVcObjA]
  · have h := K.sc p y k g
    show (if Q p then (σ'.kheap p).map utVcObjA else σ'.kheap p) = _
    split_ifs <;> simp [h, utVcObjA]

end

end Fl4ProofsA64.P3
