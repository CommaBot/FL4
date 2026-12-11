import Fl4ProofsA64.P1.S1aActUtEnd
import Fl4ProofsA64.P1.S1aActUtPlaceN
import Fl4ProofsA64.P1.S1aActUtInvRun
import Fl4ProofsA64.P1.S1aActUtRtG1
import Fl4ProofsA64.P1.S1aActUtRtG2C

/-!
P1 (aarch64, Wave 36 slot 1): **the dispatch over the object types a Retype may create** (`RtFam`).

`RtFam nt p sb` (`S1aActUtPlaceN`) is the family of creatable types the Untyped-Retype entry (`utRetype.entD`) supports. The entry needs four facts about the end of the decode,
each from the type's own lemma; this file is where they are dispatched on `RtFam`, so a new type is one new disjunct of `RtFam` and one new case in each lemma below
(its chain, placement and `RunVcpuInv` lemmas live in the type's own leaf), and `entD` / `runG` / `runXG` do not change:

* `S1aRtEnd.sysPlace_fam`: `SysPlace` over the grown heap `H'`;
* `S1aRtEnd.rvi_fam`: [J] `RunVcpuInv` over `H'.tcbs` at `q`;
* `S1aRtEnd.tcbs_sub`: `H.tcbs ⊆ H'.tcbs`;
* `S1aRtEnd.tcbZero`: the current thread's `RUN_VCPU` word at `q` is `0`;
* `S1aRtEnd.chainD_fam`: the chain over `H'` at `q`.

`RtFam = RtEN ∨ RtSC`: Endpoint / Notification (`S1aActUtPlace`, `…Grow*`, `S1aRtEnd.chainD`) and Scheduling Context (`S1aActUtRtG1`). No new premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H H' : Heap} {Cs : Set U64}
  {OS OS1 Vc Uq Ub U Ac Ac0 Ac' Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {s s1 q : S}
  {ia ie lo hi : Nat} {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi aligned nt us dest off win : U64}

section
variable {dev : Bool}
  (E : S1aRtEnd st H Cs OS Vc Ub U Ac0 s ia ie slot p sb fi dev extra H' OS1 Ac' s1 q lo hi aligned nt us dest off win)
  (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
  (hnt : RtFam st q aligned nt us win p sb)
include E D hnt

/-- **`SysPlace` over the grown heap, for a creatable type.** -/
theorem S1aRtEnd.sysPlace_fam (hd : dev = false) :
    SysPlace st H' Cs H'.frame H'.replies H'.ntfns (s1aRtSlots OS1 dev nt us aligned win) q extra slot :=
  hnt.elim (fun h => E.rt.sysPlace_nt h rfl hd D.ch.col.«case».slot E.sys)
    (fun h => h.elim (fun h => E.rt.sysPlace_sc h.1 rfl hd D.ch.col.«case».slot E.sys h.2)
      (fun h => E.rt.sysPlace_tcb h.1 rfl hd D.ch.col.«case».slot E.sys h.2.1))

/-- **[J] `RunVcpuInv` over the grown heap, for a creatable type.** -/
theorem S1aRtEnd.rvi_fam (hRV : RunVcpuInv st H.tcbs s) : RunVcpuInv st H'.tcbs q :=
  hnt.elim (fun h => E.rvi D (E.rt.tcbs_en h.en rfl) hRV)
    (fun h => h.elim (fun h => E.rvi D (E.rt.tcbs_sc h.1 rfl) hRV) (fun h => E.rvi_tcb D h.1 (fun j hj => (h.2.2 j hj).2) hRV))

/-- **The TCBs of the start heap are TCBs of the grown heap.** -/
theorem S1aRtEnd.tcbs_sub : H.tcbs ⊆ H'.tcbs := fun t ht => by
  rcases hnt with h | h | h
  · rw [E.rt.tcbs_en h.en rfl]; exact ht
  · rw [E.rt.tcbs_sc h.1 rfl]; exact ht
  · exact E.rt.creation.grow t .tcb ht

/-- **The current thread's `RUN_VCPU` word is zero at the end of the decode.** -/
theorem S1aRtEnd.tcbZero (hRV : RunVcpuInv st H.tcbs s) : L.mem q (runVcpuA (L.curW s)) = 0#u64 :=
  have cur : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  (E.tcbKeep D _ cur).1.trans (hRV.zero cur E.rt.pre.nvm)

end

/-- **The chain over the grown heap at the end of the decode, for a creatable type.** -/
theorem S1aRtEnd.chainD_fam (hA : P0.ArchTotal ar) (KT : KTab ar Kt KLv)
    {U0 Ac0 Ac' OS1 : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    {H' : Heap} {s1 q : S} {lo hi : Nat} {aligned nt us dest off win : U64}
    (E : S1aRtEnd st H Cs OS Vc Ub U0 Ac0 s ia ie slot p sb fi dev extra H' OS1 Ac' s1 q lo hi aligned nt us dest off
      win)
    (D0 : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (masks : A64FrameMasks st s) (hsp : SlotPlaced H OS)
    (hfresh : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) → fi = 0#u64)
    {a a' : A} {lbl len buf : U64} {res : core.result.Result Unit error.Exc}
    (run : untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra = ok (res, q, a'))
    (hnt : RtFam st q aligned nt us win p sb) :
    S1aChainD st ar H' Cs (s1aRtSlots OS1 dev nt us aligned win) Vc Uq Ub Pt Pp Tb
      (HvRt st (s1aRtSlots OS1 dev nt us aligned win) q) Te Kt Lv Re bits KLv n ia ie Ac' K Ty q :=
  hnt.elim (fun h => E.chainD hA KT D0 masks hsp hfresh run h.en)
    (fun h => h.elim (fun h => E.chainD_sc hA KT D0 masks hsp hfresh run h.1) (fun h => E.chainD_tcb hA KT D0 masks hsp hfresh run h.1 h.2.1 h.2.2))

end Fl4ProofsA64.P1.W7.R.ST
