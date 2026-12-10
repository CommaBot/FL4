import Fl4ProofsA64.P1.S1aActUtEnd

/-!
P1 (aarch64, Wave 34 slot 4): **`growChain` under `hfresh`** (`untyped.decode.growChainF`).

The conclusion of `untyped.decode.growChain`, with its `hresT`, `hresV` and `hown` replaced by `hfresh` (a childless RAM Untyped has free index `0`), and without its antecedent `H1 = H` on the chain: under `hfresh` the reset drops nothing (`S1aRtIn.heap1_hfresh`).
It is a sibling, not a weakening: `hfresh` and `hown` do not imply each other (`hfresh` is about the invoked Untyped's free index, `hown` about who names each table word), and `growChain` is unchanged.
It is `growChainOf` at `ut_hresT_fresh`, `ut_hresV_fresh` (through `keepTcbWords`, `keepVcpuWords`) and `vsKeepF`.

Not covered: a childless RAM Untyped with free index above `0` (the reset then drops objects).

Premises: those of `growChain` other than `hresT`, `hresV`, `hown`, and `hfresh` (a per-run condition on the invoked Untyped; witnessed at the Retype state, `ut_fresh`, and together with the entry facts in `ut_rtEnd`). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64}
  {OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {s : S} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The chain over the grown heap after an Endpoint / Notification retype, under `hfresh`** (module docstring). -/
theorem untyped.decode.growChainF (hA : P0.ArchTotal ar) (KT : KTab ar Kt KLv)
    {U : Set U64} {Ac0 : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D0 : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac0 s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (source : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (masks : A64FrameMasks st s)
    (pools : PoolNamed st OS s) (hal : ∀ b ∈ Ub, Aligned b)
    (hsp : SlotPlaced H OS)
    (hfresh : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) → fi = 0#u64)
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ _ q _ =>
      ∃ (H' : Heap) (OS' : Set U64),
        (∃ (H1 : Heap) (OS1 : Set U64) (s1 : S) (lo hi : Nat) (aligned nt us dest off win : U64),
            S1aRtIn st H Cs OS U Ac0 s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win ∧
            OS' = s1aRtSlots OS1 dev nt us aligned win ∧
            ((nt.val = 2 ∨ nt.val = 3) →
              ∃ (Hr' Ac' : Set U64), S1aChainD st ar H' Cs OS' Vc Uq Ub Pt Pp Tb Hr' Te Kt Lv Re bits KLv n ia ie Ac' K Ty q)) ∨
        (H' = H ∧ OS' = OS ∧ q = s) ⦄ := by
  have V := D0.ch.sys.sys.stz.1.2.2.1
  have cap : capA st s slot = .Untyped p sb fi dev := okinj ((capA_eq s slot).symm.trans source)
  refine WP.spec_mono (untyped.decode.growChainOf hA KT D0 D P source masks pools hal hsp a lbl len buf
    (untyped.decode.keepTcbWords hA D P D0.ch.sys source masks hsp D0.ch.hks (T0 := H.tcbs)
      (Set.Subset.refl _) (ut_hresT_fresh V P.src cap hfresh) a lbl len buf)
    (untyped.decode.keepVcpuWords hA D P D0.ch.sys source masks D0.I.vty D0.ch.del.vc D0.ch.col.vh
      (ut_hresV_fresh V P.src cap hfresh D0.ch.col.vh) a lbl len buf)
    (untyped.decode.vsKeepF hA D P D0.ch.sys source masks D0.ch.del.vr D0.ch.r2.footprint hfresh a lbl len buf))
    fun r h => ?_
  obtain ⟨x, q, a'⟩ := r
  obtain ⟨H', OS', g⟩ := h
  refine ⟨H', OS', g.imp ?_ id⟩
  rintro ⟨H1, OS1, s1, lo, hi, aligned, nt, us, dest, off, win, rt, eOS, chain⟩
  exact ⟨H1, OS1, s1, lo, hi, aligned, nt, us, dest, off, win, rt, eOS, fun hnt => chain hnt (rt.heap1_hfresh hfresh)⟩

end Fl4ProofsA64.P1.W7.R.ST
