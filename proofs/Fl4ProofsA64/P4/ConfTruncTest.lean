import Fl4ProofsA64.P4.AcCsMon
namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec
noncomputable section
def trunc (s : State DetExt) : State Unit := State.mk s.toAbstractState ()
theorem t_kheap (s : State DetExt) : (trunc s).kheap = s.kheap := rfl
example (p : ObjRef) (s : State DetExt) : readObject (Z := Unit) p (trunc s) = readObject (Z := DetExt) p s := rfl
example (p : ObjRef) (s : State DetExt) : readSchedContext (Z := Unit) p (trunc s) = readSchedContext (Z := DetExt) p s := by
  unfold readSchedContext; rfl
example (p : ObjRef) (s : State DetExt) : readSchedContext (Z := Unit) p (trunc s) = readSchedContext (Z := DetExt) p s := by
  unfold readSchedContext readObject
  simp only [Bind.bind, ReaderT.bind, Option.bind, t_kheap]
example (p : ObjRef) (s : State DetExt) : readScActive (Z := Unit) p (trunc s) = readScActive (Z := DetExt) p s := by
  unfold readScActive readSchedContext readObject
  simp only [Bind.bind, ReaderT.bind, Option.bind, t_kheap]
example (p : ObjRef) (s : State DetExt) : readScActive (Z := Unit) p (trunc s) = readScActive (Z := DetExt) p s := by
  unfold readScActive readSchedContext readObject
  cases hk : s.kheap p <;> simp [Bind.bind, ReaderT.bind, Option.bind, hk, t_kheap, trunc, Lookup.oreturn, Lookup.ofail]
end
end Fl4ProofsA64.P4
