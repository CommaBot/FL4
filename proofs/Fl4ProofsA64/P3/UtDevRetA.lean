/-
P3 (aarch64, Stage 6 `dev`, D1): **P1's retype-level creation top at a device Untyped, with `J7A`** -- the device sibling
of `utRt_j7RetA` (`P3/UtDecRecA`): the creation end `UtEnd` / `S1aRtIn`, `ArmQIVAt`, `HeapKsOff` and the `J7A` hook of
`utCreate_recDevA`'s premises, at the retype call's own parameters.

* `untyped.retype.sysLDev`: `sysLRam`'s device twin (the retype-level `SysL` post).
* `untyped.retype.keepWordsDev`: a device creation writes only the words of `OS` slots (`utRetype_frameDevA`), so every
  word off the slots and off the restart write is kept.
* **`utRt_j7RetDevA`**: `utRt_j7RetA` at `dev = true`: no new TCB, VCPU or `HighVSpace` (`WinHi` is vacuous).

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtDevTopA
import Fl4ProofsA64.P3.UtDecRecA
import Fl4ProofsA64.P1.S1aRtTopK
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H H' : Heap}
variable {OS Cs Pt Kt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
variable {U Ac Sg Scs Vc' Ub' Vc Ub : Set U64} {Z : U64 → Nat} {s0 s2 : S}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi aligned nt us dest off win : U64}

set_option maxHeartbeats 4000000 in
/-- **The retype-level `SysL` post** (`sysLBH`'s non-reset device branch) at a device Untyped. -/
theorem untyped.retype.sysLDev (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi true) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi true))
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a : A)
    (hU : UtArgs st s0 extra slot p sb fi true false aligned nt us dest off win)
    (hNew : ∀ q k, H' q = some k → H q = some k ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val))
    (hHH' : ∀ q k, H q = some k → H' q = some k)
    (hEx : ∀ q k, H' q = some k → H q = some k ∨
      ((true : Bool) = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k))
    (hHn : (true : Bool) = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k) :
    untyped.retype st ar s2 a slot false aligned nt us dest off win true ⦃ r =>
      SysL st H' Cs OS ia ie r.2.1 ∧ (nt.val = 1 → WinT st r.2.1 aligned (zA nt.val us) win.val) ∧
        WinHi st r.2.1 aligned nt us win.val ⦄ := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  obtain ⟨Ac0, hB0⟩ := R.bxi
  have B0 : BufInv st H OS s0 := BufInv.of B.cn B.bh
  obtain ⟨Ac', hb⟩ := R.blk
  obtain ⟨Q, Rq, q⟩ := hb.1
  obtain ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, -⟩ :
      UtAr H p sb fi true aligned nt us dest off win := R.arith _ _ _ _ _ _ _ hU
  refine WP.spec_mono (WP.spec_and (WP.spec_and (untyped.retype.stZFCA hA R.heap R.os R.win R.ty R.stz R.fr R.cz q
    R.dbg R.run e R.core0 a R.ext R.src R.cap hU hdev hal hfi hA0 hAw hNew hHH' hHn hinj hcan)
    (untyped.retype.urU hA R.heap R.os R.win R.ty R.stz R.ur q R.dbg R.run e R.core0 a R.ext R.src R.cap hU hdev
      hal hfi hA0 hAw hNew hinj hcan))
    (untyped.retype.live0IBH hA R B.ln B.vr B.ly e a hU hHH' hEx hHn
      (fun H' OS1 s' => (BufInv st H' OS1 s' ∧ CapInv st (IdP (L.idleW s') (L.mem s' (scA (L.idleW s')))) OS1 s' ∧
        (CapInv st (ScCapP H'.scs) OS1 s' ∧ CtOff st (L.ksb s') OS1 s' ∧ (FrOff st Cs OS1 (L.ksb s') s' ∧ (EptSlot st H' OS1 s' ∧ IpcAl st H' s')))) ∧
        ((nt.val = 1 → WinT st s' aligned (zA nt.val us) win.val) ∧ WinHi st s' aligned nt us win.val))
      fun s1 s' lo hi U UB WH => ⟨⟨U.buf R.heap B0 R.cap, U.ci R B.ly B.ci (UtArgs.devTS hU),
        ⟨U.sc R B.ly B.sc (UtArgs.devTS hU) (fun _ _ _ h => h)
          (fun j hj h5 => ⟨us.val, hHn (UtArgs.dev5 hU h5) j hj _ (by rw [h5]; simp [newKind])⟩),
          U.ct R B.ly B.ct (UtArgs.us64 hU), ⟨U.fo R B.fo (UtDecP.fo R hal hA0 hAw), ⟨U.ept R.heap B0 B.ep R.cap, U.ipc R.heap R.bxi.choose_spec R.core0 B.ipc⟩⟩⟩⟩,
        ⟨fun n => UB.wt rfl n, WH⟩⟩)) ?_
  rintro ⟨r, s', a'⟩ ⟨⟨⟨-, h1, h2, h3⟩, h4⟩, ⟨h5, h6, h7⟩, h8⟩
  exact ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8.1.1.cn, h8.1.1.bh, h8.1.2.1, h8.1.2.2.1, h8.1.2.2.2.1,
    h8.1.2.2.2.2.1, h8.1.2.2.2.2.2.1, h8.1.2.2.2.2.2.2⟩, h8.2⟩


end Fl4ProofsA64.P1.W7.R.ST
