import Fl4ProofsA64.P1.S1aActUtFresh
import Fl4ProofsA64.P1.S1aActUtPin
import Fl4ProofsA64.P1.S1aActUtPlace

/-!
P1 (aarch64, Wave 34 slot 4): **the end of a Retype that drops nothing, as one record** (`S1aRtEnd`).

A creation record `S1aRtIn` does not say that the chain's facts hold over its grown heap `H'`. `S1aRtEnd` is the record (with the kept heap `H1 = H`) together with
`SysL`, `SymL`, `BlkOK` and the two columns over **the same** `H'` and end slots.

* **`S1aRtEnd.ofExec`**: the bundle is determined by the run and provable: from the chain at the start, the decode's entry facts, `hfresh` and this execution `untyped::decode … = ok (_, q, _)`,
  either there is an `S1aRtEnd` ending at `q`, or `q = s`. Every field is proved; none is assumed. A run relation may take it as a premise only so as not to change `S1aRtIn`.
* **`S1aRtEnd.chainD`**: from the bundle, the same entry facts and execution, **and `new_type` an Endpoint or a Notification**, the chain with `DelIn` holds at `q` over `H'`,
  at the old `Vc Uq Ub Pt Pp Tb Te Kt Lv K Ty`; `Hr` becomes `HvRt` of the end state and `Ac` the bundle's `Ac'`.

`new_type` is the type the creation record holds (what was created), not a statement about the registers.

Not covered: a childless RAM Untyped with free index above `0` (the reset then drops objects); other object types than Endpoint / Notification in `chainD`.

Premises beyond the chain at the start: the decode's entry facts (`DecPre`, `SysPlace`, the cap read, `A64FrameMasks`; `PoolNamed` and aligned `Ub` for `ofExec`; `SlotPlaced` for `chainD`) and `hfresh` (per run).
All hold together at the Retype state (`ut_rtEnd`), with `new_type = 2`. [V?] `chainD` at `new_type = 3`: no witness state creates a Notification. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64}
  {OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {s : S} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **A Retype from a childless-or-not RAM or device Untyped under `hfresh` drops nothing.** -/
theorem S1aRtIn.heap1_hfresh {H1 H' : Heap} {OS1 U0 Ac0 : Set U64} {s1 q : S} {lo hi : Nat}
    {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (E : S1aRtIn st H Cs OS U0 Ac0 s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hfresh : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) → fi = 0#u64) : H1 = H := by
  rcases E.reset with same | ⟨ram, ⟨v, childless⟩, -, -⟩
  · exact same
  · cases v
    exact E.heap1_fresh (hfresh ram childless) ram

/-- **The end of a Retype that drops nothing**: the creation record and the chain's facts over the same grown heap (module docstring). -/
structure S1aRtEnd {S : Type _} (st : machine.Store S) [L : LawfulStore st]
    (H : Heap) (Cs OS Vc Ub U0 Ac0 : Set U64) (s : S) (ia ie : Nat)
    (slot p sb fi : U64) (dev : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (H' : Heap) (OS1 Ac' : Set U64) (s1 q : S) (lo hi : Nat)
    (aligned nt us dest off win : U64) : Prop where
  /-- The creation record, with the kept heap equal to the start heap. -/
  rt : S1aRtIn st H Cs OS U0 Ac0 s ia ie slot p sb fi dev extra H H' OS1 s1 q lo hi aligned nt us dest off win
  sys : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q
  sym : SymL st H' Cs q
  blk : BlkOK st H'.tcbs Cs H'.omega H' H'.frame H'.replies H'.scs H'.ntfns H'.scBits Ac' q
  col : S1aArmCol st H' Cs (s1aRtSlots OS1 dev nt us aligned win) Vc Ub q
  kc : S1aCapCol st H' (s1aRtSlots OS1 dev nt us aligned win) Ub q

/-- **The bundle from the start state and this execution** (module docstring). -/
theorem S1aRtEnd.ofExec (hA : P0.ArchTotal ar) (KT : KTab ar Kt KLv)
    {U0 Ac0 : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D0 : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac0 s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (source : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (masks : A64FrameMasks st s)
    (pools : PoolNamed st OS s) (hal : ∀ b ∈ Ub, Aligned b)
    (hfresh : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) → fi = 0#u64)
    {a a' : A} {lbl len buf : U64} {res : core.result.Result Unit error.Exc} {q : S}
    (run : untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra = ok (res, q, a')) :
    (∃ (H' : Heap) (OS1 Ac' : Set U64) (s1 : S) (lo hi : Nat) (aligned nt us dest off win : U64),
        S1aRtEnd st H Cs OS Vc Ub U0 Ac0 s ia ie slot p sb fi dev extra H' OS1 Ac' s1 q lo hi aligned nt us dest off
          win) ∨ q = s := by
  have g := untyped.decode.growRec hA KT D P D0.ch.sys D0.ch.sym source masks D0.ch.del.vr pools D0.ch.col D0.ch.kc
    hal D0.ch.vcc D0.ch.df D0.ch.r2.highHeaders D0.ch.hks D0.ch.r2 D0.ch.sep D0.ch.hik a lbl len buf
  rw [run, WP.spec_ok] at g
  obtain ⟨H', OS', Vn, Vc', ⟨h1, -, -, -, h5, h6⟩, hrec⟩ := g
  rcases hrec with ⟨H1, OS1, s1, lo, hi, aligned, nt, us, dest, off, win, rt, rfl, -⟩ | ⟨-, -, same⟩
  swap
  · exact Or.inr same
  have kept : H1 = H := rt.heap1_hfresh hfresh
  rw [kept] at rt
  obtain ⟨Ac', blk'⟩ := h1.2.2.1
  exact Or.inl ⟨H', OS1, Ac', s1, lo, hi, aligned, nt, us, dest, off, win,
    { rt := rt
      sys := h1.1
      sym := h1.2.1
      blk := blk'
      col := { h5 with vh := fun v hv => rt.creation.grow v _ (D0.ch.col.vh v hv) }
      kc := h6 }⟩

set_option maxHeartbeats 16000000 in
/-- **The chain over the grown heap from the bundle**, for an Endpoint / Notification (module docstring). -/
theorem S1aRtEnd.chainD (hA : P0.ArchTotal ar) (KT : KTab ar Kt KLv)
    {U0 Ac0 Ac' OS1 : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    {H' : Heap} {s1 q : S} {lo hi : Nat} {aligned nt us dest off win : U64}
    (E : S1aRtEnd st H Cs OS Vc Ub U0 Ac0 s ia ie slot p sb fi dev extra H' OS1 Ac' s1 q lo hi aligned nt us dest off
      win)
    (D0 : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (masks : A64FrameMasks st s) (hsp : SlotPlaced H OS)
    (hfresh : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) → fi = 0#u64)
    {a a' : A} {lbl len buf : U64} {res : core.result.Result Unit error.Exc}
    (run : untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra = ok (res, q, a'))
    (hnt : nt.val = 2 ∨ nt.val = 3) :
    S1aChainD st ar H' Cs (s1aRtSlots OS1 dev nt us aligned win) Vc Uq Ub Pt Pp Tb
      (HvRt st (s1aRtSlots OS1 dev nt us aligned win) q) Te Kt Lv Re bits KLv n ia ie Ac' K Ty q := by
  have rt := E.rt
  have D := rt.pre
  have P := rt.place
  have source := rt.source
  have B := D0.ch.sys
  have vr := D0.ch.del.vr
  have h := D0.ch.r2
  have sep := D0.ch.sep
  have U := rt.creation
  have X := rt.kept
  have capSource := rt.sourceCap
  have V := B.sys.stz.1.2.2.1
  have R := UtDecP.of_live D B.sys P source B.ln B.vr B.ly
  have offState : dev = false →
      (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val := fun ram => by
    subst ram
    exact (R.stz.2.2 slot R.src p sb fi R.cap).2
  have hp0 : dev = false → 0 < p.val := fun hd => by
    subst hd
    exact B.ly.ut0 slot P.src p sb fi capSource
  -- what this execution keeps
  have words := untyped.decode.keepOwnedVsWords hA D P B source masks vr sep a lbl len buf
  have writes := untyped.decode.tabK hA D P B source masks vr a lbl len buf
  have active := untyped.decode.keepActivePaths hA D P B source masks vr h sep a lbl len buf
  have fresh := untyped.decode.newHighInit hA KT D P B source masks a lbl len buf
  have keep := untyped.decode.keepOldHi hA D P B source masks vr h.footprint
    (show HvPt st Pt OS s from fun y hy t m asid cap =>
      h.highFootprint ⟨t, h.highRoots ▸ ⟨y, hy, m, asid, cap⟩, Or.inl rfl⟩) a lbl len buf
  have fresh1 := untyped.decode.newHighInit hA (Kt1.ktab KT) D P B source masks a lbl len buf
  have tcbKeep := untyped.decode.keepTcbWords hA D P B source masks hsp D0.ch.hks (T0 := H.tcbs)
    (Set.Subset.refl _) (ut_hresT_fresh V P.src capSource hfresh) a lbl len buf
  have vcpuKeep := untyped.decode.keepVcpuWords hA D P B source masks D0.I.vty D0.ch.del.vc D0.ch.col.vh
    (ut_hresV_fresh V P.src capSource hfresh D0.ch.col.vh) a lbl len buf
  have tableKeep := untyped.decode.vsKeepF hA D P B source masks vr h.footprint hfresh a lbl len buf
  rw [run, WP.spec_ok] at words writes active fresh keep fresh1 tcbKeep vcpuKeep tableKeep
  obtain ⟨roots, paths⟩ := active
  have tab : TabKeep st s q := TabKeep.ofW vr writes fun _ g => g
  obtain ⟨_, _, _, kinds, _, _⟩ := E.sys.sys.stz.1.1.mdbS
  -- no HighVSpace root is created
  have init : WinHi st q aligned nt us win.val := fun g => by omega
  have headers : HiCap511 st (s1aRtSlots OS1 dev nt us aligned win) q :=
    U.hiCap511 X B.ly.ksw init keep h.highHeaders
  have ksOff : HeapKsOff H' (L.ksb s) := U.heapKsOff X offState D0.ch.hks
  have tables := UtEnd.ptCapHG D P B source U X rt.window rt.reset h.pageTables h.footprint
  have r2 := rt.r2 h sep words tab roots paths fresh kinds E.sys.sys.fr headers ksOff tables
  have sep' := U.s1aKtUt X B.ly.ksw capSource sep
  have hik' := rt.hiK h D0.ch.hik words fresh1 (Kt1.sub KT)
  have df' := UtEnd.devFrN D P B source U X rt.window D0.ch.df
  have hole' : ∀ q' k, H q' = some k → q'.val + 2 ^ k.bits ≤ lo ∨ hi ≤ q'.val := fun q' k hq => U.hole q' k hq
  have hoff := PtHG.offHole h.footprint hole'
  have hTeH := h.core.heap
  have hTe1 : ∀ p0 ∈ Te, H' p0 = some (.other (bits p0)) := fun p0 hp => U.grow p0 _ (hTeH p0 hp).1
  have hTe2 : ∀ p0 ∈ Te, p0.val + 2 ^ bits p0 ≤ lo ∨ hi ≤ p0.val := fun p0 hp => by
    have := hole' p0 _ (hTeH p0 hp).1
    simpa [HKind.bits] using this
  rw [s1aRtPt_en hnt hoff, s1aRtTb_en hnt hoff h.place.tables, s1aRtTe_en hTe1 hTe2, s1aRtLv_en hnt] at r2
  exact S1aChainD.ofGrowEn rt hnt rfl D0 hsp offState (rt.osokEnd hp0) (fun t ht => (tcbKeep t ht).1)
    (fun t ht => (tcbKeep t ht).2) vcpuKeep tableKeep E.sys E.sym E.blk E.col E.kc df' r2 sep' hik'

end Fl4ProofsA64.P1.W7.R.ST
