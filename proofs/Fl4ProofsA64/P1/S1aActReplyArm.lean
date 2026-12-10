import Fl4ProofsA64.P1.S1aActReplyRv
import Fl4ProofsA64.P1.S1aCReplyVC

/-!
P1 (aarch64, W30 slot 2): **the Reply arm of `decode_invocation` keeps `SchedAct` and [J] `RunVcpuInv`**, from the chain's start-state facts.

* **`TlcHook`**: the **[S]** premise (`hTLC` of `ipc.do_reply_transfer.pcrC`) in the form the entries carry: the scheduling tail of `reply_tail`
  (its timeout fault runs `send_fault_ipc`'s own transfer) keeps `BXI` and `PC` / `RunVcpuInv`, for any replied-to thread `t0`.
* **`syscall.decode_invocation.reply.pcr`**: the arm (`restart` of the caller, then `do_reply_transfer`) answers `Ok` and keeps `SchedAct` and
  `RunVcpuInv`: the restart by `sched.set_thread_state.schedAct` / `.restartQ`, the transfer by `ipc.do_reply_transfer.pcrC` with the chain
  start `CcR.start` at the state after the restart (the facts of `syscall.decode_invocation.reply_armV`) and the guard `G := fun _ => True`.

Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (inside `DecPre`); **[S] `TlcHook`**. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Pt U Ac : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st ar) in
/-- **The scheduling-tail premise** (module docstring). -/
def TlcHook (H : Heap) (Cs Ac : Set U64) : Prop :=
  ∀ (t0 : U64) (s1 : S) (a1 : A) (i ft : U64),
    BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 → RTail st H.tcbs Ac s1 i → i = t0 →
    (PC st t0 s1 ∧ RunVcpuInv st H.tcbs s1) →
    replyTailProg ar st s1 a1 i ft ⦃ s' _ => BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
      (PC st t0 s' ∧ RunVcpuInv st H.tcbs s') ⦄

set_option maxHeartbeats 16000000 in
/-- **The Reply arm of `decode_invocation` keeps `SchedAct` and `RunVcpuInv`** (module docstring). -/
theorem syscall.decode_invocation.reply.pcr (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p : U64} {g : Bool}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Reply p g) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64)
    (hs : SchedAct st s) (hTL : TlcHook st ar H Cs Ac) :
    syscall.decode_invocation st ar s a lbl len slot (.Reply p g) blk call don fp buf extra ⦃ r s' _ =>
      r = core.result.Result.Ok () ∧ SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  have hpR : p ∈ H.replies := D.cap.1.2.2 p g rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e' : ct = L.curW s := ect
  subst e'
  try dsimp only
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (sched.set_thread_state.restartQ I D P B Y)
    (sched.set_thread_state.restart_blk (Es := ∅) s _ D.bxi.blk hct (runnable_ok D.run).1
      (runnable_ok D.run).2)) (sched.set_thread_state.dfA s (L.curW s) sched.TS_RESTART D.bxi.blk hct))
    (sched.set_thread_state.schedAct (X := ∅) s (L.curW s) sched.TS_RESTART D.bxi.blk.1.choose_spec.choose_spec hct hs)) ?_
  rintro s1 ⟨⟨⟨⟨R1, Q1, k1, a1⟩, h1, -, -, kt1⟩, f1, -⟩, hs1⟩
  have kb1 : L.ksb s1 = L.ksb s := R1.jv.ksb
  have hks1 : HeapKsOff H (L.ksb s1) := by rw [kb1]; exact hks
  have fd := K8.Foot.d (foot_noSc (Es := EH H) f1)
  have vk1 : VKeep st H.tcbs Vc s s1 :=
    VKeep.of_kwd8 I.del.os I.del.vc I.del.sca D.bxi.blk.1.choose_spec.choose_spec D.bxi.blk.2.2.1.1
      D.bxi.blk.2.2.2.2.sub (fun _ he => he) I.vty fd
  obtain ⟨k0, t0, v0⟩ := FootD.oskTabV (Vc := Vc) P.heap P.os I.del.sca I.del.vr hks B.ly.ksw P.core0
    D.bxi.blk.1.choose_spec.choose_spec D.bxi.blk.2.2.2.2.sub (fun _ he => he) fd
  have xc1 : XC st OS Vc s s1 := XC.keep k0 t0
  have xv1 : XV st H OS Vc s s1 := XV.keep v0 k0
  have I1 := DelIn.ofCarry I xc1 xv1 vk1 (by rw [kb1]; exact R1.irq)
  have W0 : RpWI st H Cs OS Vc ia ie Ac s1 s1 := And.intro (RpWV.start R1.sys R1.sym h1) (by rw [kb1]; exact R1.irq)
  have W1 : CcR st H Cs OS Vc ia ie Ac s1 s1 := CcR.start W0
  have hrv1 : RunVcpuInv st H.tcbs s1 := D.rv.restart kt1 (D.rv.zero hct D.nvm)
  refine WP.spec_bind (ipc.do_reply_transfer.pcrC hA I1 P.core0 hks1 (P.keepO k1 kb1) I.del.sca I.ts W1 a (L.curW s) p g
    (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial)
    (fun s2 a2 i ft hb rt _ hi hp => hTL _ s2 a2 i ft hb rt hi hp) (BlkOK.bxi h1) hpR hct hrv1 trivial hs1) ?_
  rintro ⟨s2, a2⟩ ⟨-, hsa, hrv⟩
  exact (WP.spec_ok _).2 ⟨rfl, hsa, hrv⟩

end Fl4ProofsA64.P1.W7.R.ST
