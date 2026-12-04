/-
P1 (aarch64, A64-P1 completion, stage 1 (a15), part 8): **the Reply cap invocation keeps every capability but two
transfers' slots** (the Reply arm of `decode_invocation`).

* **`syscall.decode_invocation.reply_armS`**: the caller's restart (MdbIrqCQ's `restartQ`, as MdbSendQ's
  `ep_armSAt`), then S1aCReplyM's `do_reply_transfer.rpw`; posting `ArmQIAt ∧ TabKeepOrZero ∧ ArmVsK` and the two
  transfers' slot fact `XferSlots2` from the decode's start.

Named premises: [P] `P0.ArchTotal`. Case facts: none new (`DecPre.rv`'s `RunVcpuInv`, as `ep_armSAt`).
-/
import Fl4ProofsA64.P1.S1aCReplyM

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc U Ac : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **The Reply arm of `decode_invocation`** (module docstring). -/
theorem syscall.decode_invocation.reply_armS (hA : P0.ArchTotal ar) {Ub Pt : Set U64} {K : capability.Cap → Prop}
    {Ty : S → Prop} {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p : U64} {g : Bool}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Reply p g) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (a : A) (lbl len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Reply p g) blk call don fp buf extra
      ⦃ _ s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧
        XferSlots2 st H OS Vc s s' ⦄ := by
  have hSA : ScApart H.scs H.scBits OS := I.del.sca
  have hTS : TcbSlotsOS H.tcbs OS := I.ts
  have hpR : p ∈ H.replies := D.cap.1.2.2 p g rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e' : ct = L.curW s := ect
  subst e'
  try dsimp only
  refine WP.spec_bind (WP.spec_and (sched.set_thread_state.restartQ I D P B Y)
    (sched.set_thread_state.restart_blk (Es := ∅) s _ D.bxi.blk hct (runnable_ok D.run).1
      (runnable_ok D.run).2)) ?_
  rintro s1 ⟨⟨R1, Q1, k1, a1⟩, h1, -, -, kt1⟩
  have kb1 : L.ksb s1 = L.ksb s := R1.jv.ksb
  have hvr1 : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s1) Pt := by rw [kb1]; exact I.del.vr
  have hks1 : HeapKsOff H (L.ksb s1) := by rw [kb1]; exact hks
  refine WP.spec_bind (ipc.do_reply_transfer.rpw (Vc := Vc) hA a (L.curW s) p g (P.keepO k1 kb1) R1.sys R1.sym h1
    hSA hTS hks1 hvr1 hpR hct (D.rv.restart kt1 (D.rv.zero hct D.nvm))) fun r hh => ?_
  obtain ⟨s2, a2⟩ := r
  simp only [WP.uncurry'_pair] at hh
  obtain ⟨S2, Y2, b2, xc, xv, q, x1, v1, x2, v2⟩ := hh
  have A1 := ArmQIAt.ofDelR R1 Q1 a1.toVs
  have A2 := ArmQIAt.ofXC (ia := ia) (ie := ie) ⟨S2, Y2⟩ ⟨Ac, b2⟩ xc xv.1.toVs
  have vk := ArmVsK.trans a1 k1 xv.1
  exact (WP.spec_ok _).2 ⟨A1.1.transV A2.1 vk.toVs, A1.2.trans A2.2, vk, q,
    XferSlots.before (fun z hz => k1.capA hz) x1, (XV.keep a1 k1).trans v1, x2, v2⟩

end Fl4ProofsA64.P1.W7.R.ST
