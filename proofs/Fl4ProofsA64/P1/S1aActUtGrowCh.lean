import Fl4ProofsA64.P1.S1aActUtGrowTy
import Fl4ProofsA64.P1.S1aActUtGrowVt
import Fl4ProofsA64.P1.S1aActUtGrowSet
import Fl4ProofsA64.P1.S1aEntryStagesA

/-!
P1 (aarch64, Wave 32 slot 4, heap growth step 6): **the chain with `DelIn` after an Endpoint / Notification creation without a reset** (`S1aChainD.ofGrowEn`).

It assembles the creation-end lemmas of `S1aActUtGrow`, `…Ty`, `…Vt` and the start chain `D0 : S1aChainD … H … s` into `S1aChainD … H' … q` over the slots `s1aRtSlots OS1 …`,
at the **old** `Vc Uq Pt K Ty` and `Pp Tb Te Lv …`. What it takes beyond the start chain and the creation record `E : S1aRtIn …`:
* the creation's end facts that the decode hands over: `HeapOK H'` (`E.heapOK`), `OSOK`, the decode's `SysL`/`SymL`/`BlkOK` over `H'` (`sys' sym' blk'`), the S1a column facts over `H'`
  and the new slots (`col' kc' df' r2' sep' hik'`: `S1aStepR2K`'s post, with `Vc'`, `Pt'`, … replaced by the old sets via `S1aActUtGrowSet`);
* the kept words (`hbnd hrun hvcw`: `keepTcbWords`, `keepVcpuWords`; `hvk : VsKeep`: `untyped.decode.vsKeep`, which needs the [S] ownership `hown`);
* `hP : SlotPlaced H OS`, the source region off the state block (`hks`).
No new premise of its own: each hypothesis is the conclusion of a lemma of this wave or of the decode (the run theorem will take them from its hooks). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 4000000 in
/-- **The chain with `DelIn` after an Endpoint / Notification creation without a reset** (module docstring). -/
theorem S1aChainD.ofGrowEn {U0 Ac0 Ac' : Set U64} {s q s1 : S} {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {Hr' : Set U64}
    (E : S1aRtIn st H Cs OS U0 Ac0 s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 2 ∨ nt.val = 3) (hr1 : H1 = H)
    (D0 : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hP : SlotPlaced H OS)
    (hks : dev = false → (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val)
    (hos : OSOK H'.tcbs H'.omega H'.frame (s1aRtSlots OS1 dev nt us aligned win))
    (hbnd : ∀ t ∈ H.tcbs, L.mem q (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (hrun : ∀ t ∈ H.tcbs, L.mem q (runVcpuA t) = L.mem s (runVcpuA t))
    (hvcw : ∀ v ∈ Vc, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa v o) = L.mem s (wa v o))
    (hvk : VsKeep st (L.ksb s) Pt s q)
    (sys' : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q) (sym' : SymL st H' Cs q)
    (blk' : BlkOK st H'.tcbs Cs H'.omega H' H'.frame H'.replies H'.scs H'.ntfns H'.scBits Ac' q)
    (col' : S1aArmCol st H' Cs (s1aRtSlots OS1 dev nt us aligned win) Vc Ub q)
    (kc' : S1aCapCol st H' (s1aRtSlots OS1 dev nt us aligned win) Ub q)
    (df' : DevFrAl st (s1aRtSlots OS1 dev nt us aligned win) q)
    (r2' : S1aR2 st H' (s1aRtSlots OS1 dev nt us aligned win) Pt Pp Tb Hr' Te Kt Lv Re bits n q)
    (sep' : S1aKtUt st (s1aRtSlots OS1 dev nt us aligned win) Kt q)
    (hik' : S1aHiK st (s1aRtSlots OS1 dev nt us aligned win) Kt KLv q) :
    S1aChainD st ar H' Cs (s1aRtSlots OS1 dev nt us aligned win) Vc Uq Ub Pt Pp Tb Hr' Te Kt Lv Re bits KLv n ia ie Ac' K Ty q := by
  have U := E.creation
  have X := E.kept
  have hksb : L.ksb q = L.ksb s := U.ksb
  have hkw := E.sys.ly.ksw
  have hdel : DelS ar H' (s1aRtSlots OS1 dev nt us aligned win)
      (OSN (s1aRtSlots OS1 dev nt us aligned win) (L.ksb q)) Vc Uq Pt (L.ksb q) := by
    rw [hksb]
    exact U.delS_en X hnt hr1 hks hkw hP D0.ch.hks E.heapOK hos D0.ch.del
  have hts := U.tcbSlots X D0.ch.ts
  have hfu := E.frUb_en hnt D0.ch.fu
  have hvcc := E.vcCap_en hnt D0.ch.vcc
  have hirq : IrqN st (L.ksb q) q := by
    rw [hksb]
    have hI : ∀ i : U64, i.val < 5376 → irqSlotA (L.ksb s) i ∈ OS1 := fun i hi => by
      rcases U.irqSlots X (Or.inl hr1) hks hkw hP D0.ch.hks D0.ch.del.irq.1 i hi with h | h
      · exact h
      · exact (NewSl.en_false hnt h).elim
    exact E.irqN rfl hI D0.I.irq
  have hvty : VcTy st H'.tcbs Cs H'.omega H' H'.frame H'.scs H'.scBits Vc Uq q :=
    VcTy.grow_en E hnt hr1 D0.I.vty D0.ch.del.vc D0.ch.del.ub hbnd hrun hvcw
  have hty : Ty q := DelIn.ty_of_vsKeep D0.I hvk D0.I.ty
  exact
    { ch := S1aChain.ofParts hdel hfu hvcc sys' sym' blk' D0.ch.hc0 hts
        (by rw [hksb]; exact U.heapKsOff X (hks) D0.ch.hks) col' kc' df' r2' sep' hik'
      I := DelIn.ofGrow D0.I hksb hdel hts hvty hty hirq hvcc hfu }

end Fl4ProofsA64.P1.W7.R.ST
