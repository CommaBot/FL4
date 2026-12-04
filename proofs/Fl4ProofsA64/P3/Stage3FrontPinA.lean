/-
P3 (aarch64, A64-P3 Lift 1; Architect-endorsed pinning rule): **the front end's outcomes** (`FrontPinA`), which fix
the spec data a dispatch scope's constructor takes: a constructor binds no spec datum that is not fixed.

`FrontPinA` is verbatim Plan B's (`par/a64-p3-planb` `2feabc686`, `P3/Stage3DispBaseA`): on merging that branch delete
this module.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.FrontEndExtraA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

section pin
open Fl4Spec Fl4SpecA64 Classical

/-- **The front end's outcomes** of the current thread's invocation at the FL4 slot `slot`: message info, the spec
slot and its cap, the extra caps, the IPC buffer and the message words. Each is determined (`σ`, `slot`). -/
structure FrontPinA (th : TypedHeapA) (σ : State Unit) (slot : U64) (mi : MessageInfo) (sl : CslotPtr) (c : Cap)
    (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) (args : List Data) : Prop where
  hmi : getMessageInfo (Z := Unit) σ.curThread σ = ({(mi, σ)}, False)
  hslot : slot = cslotAddrA sl
  habs : AbsSlotA th sl
  hcap : getCap (Z := Unit) sl σ = ({(c, σ)}, False)
  hbuf : lookupIpcBuffer (Z := Unit) false σ.curThread σ = ({(buffer, σ)}, False)
  hex : (lookupExtraCaps (Z := Unit) σ.curThread buffer mi).run σ = ({(.ok excaps, σ)}, False)
  hargs : getMrs (Z := Unit) σ.curThread buffer mi σ = ({(args, σ)}, False)

end pin

end

end Fl4ProofsA64.P3
