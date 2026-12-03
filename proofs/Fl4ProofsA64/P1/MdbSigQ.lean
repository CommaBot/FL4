/-
P1 (aarch64, gen 150): **Notification send to `ArmQIAt ∧ TabKeepOrZero`** (Architect ruling for gen 150, item 2).

* The end `BlkOK` of `send_signal` is QueueSignal's **`notification.send_signal.tinv0`** (gen 150: `send_signal.tinv`'s
  body without the IPC-buffer placement `U` / `hU` / `hbuf`, which only the VM-report branch read; that branch is
  dead on AArch64, `vcpu.signal_completes.never_spec`): `BlkOK` (= `TInv`), the signalled notification and [J]
  `RunVcpuInv` at the post-restart state (QueueInvoke's `RunVcpuInv.restart` from `DecPre.rv` / `DecPre.nvm`).
* **`syscall.decode_invocation.ntfn_armQIAt`**: on a Notification cap with the send right, the caller's restart
  (MdbIrqCQ's `sched.set_thread_state.restartQ`: `DelR ∧ PoolR`, then MdbPoolDelR's `ArmQIAt.ofDelR`), then
  `send_signal` as MdbSigL's `DMD n` step (`send_signal.dmd`) beside `tinv0`; `SysL ∧ SymL` at the end by MdbDfM's
  `SysL.dfMD` (the invoked slot names the notification), and the step's `K8.FootD` footprint gives `ArmQIAt ∧ TabKeep`
  from the post-restart state (MdbSspTail's `SspW.ofD`, `ArmQIAt.ofSspW`), composed by `ArmQIAt.transZ`. Without
  the send right the error leaf (`ArmQIAt.ofPR` at the decode's state).

(A64-S1A gen 40, Architect ruling for gen 40, R3) `ntfn_armQIAt` also posts `ArmVsK` (last conjunct: the restart's and
the signal's, `ArmVsK.trans`).

Named premises: none new (QueueSignal's [J] `RunVcpuInv`, taken as `DecPre.rv`). Case facts: none new; `hks :
HeapKsOff H (L.ksb s)` (S1aPlace, ruled gen 136), as the dispatcher's other arms.
-/
import Fl4ProofsA64.P1.MdbIrqCQ
import Fl4ProofsA64.P1.MdbSspTail
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 2000000 in
/-- **`ntfn_armQIAt` exporting the slot fact**: every `OS` word kept (A64-S1A gen 41). -/
theorem syscall.decode_invocation.ntfn_armSAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {n b : U64} {sd rv : Bool}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Notification n b sd rv) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Notification n b sd rv))
    (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Notification n b sd rv) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  obtain ⟨hn, hH⟩ := D.cap.1.2.1 n b sd rv rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  split
  · refine WP.spec_bind (WP.spec_and (sched.set_thread_state.restartQ I D P B Y)
      (sched.set_thread_state.restart_blk (Es := ∅) s _ D.bxi.blk hct (runnable_ok D.run).1
        (runnable_ok D.run).2)) ?_
    rintro s1 ⟨⟨R1, Q1, k1, K1⟩, h1, -, -, kt1⟩
    have hRV1 : RunVcpuInv st H.tcbs s1 := D.rv.restart kt1 (D.rv.zero hct D.nvm)
    have kb1 : L.ksb s1 = L.ksb s := R1.jv.ksb
    have hp : ∀ k, H n = some k → ∃ x ∈ OS, NamesA (capA st s1 x) n k := fun k hk => by
      rw [hH] at hk; cases hk
      exact ⟨slot, P.src, by rw [k1.capA P.src, okinj ((capA_eq s slot).symm.trans hcap)]; exact names_ntfn⟩
    have A1 := ArmQIAt.ofDelR R1 Q1 K1.toVs
    refine WP.spec_bind (WP.spec_and (notification.send_signal.dmd hA a n b h1 hn hH B.ly.h0 R1.sym R1.sys.vr
        fun y hy hb => hRV1.zero hy (blocked_ne_vm hb))
      (notification.send_signal.tinv0 hA s1 a n b h1 hn hH hRV1)) ?_
    rintro ⟨s2, a2⟩ ⟨d, hb2⟩
    simp only [WP.uncurry'_pair] at d hb2
    have hS2 := SysL.dfMD (P.keepO k1 kb1) h1.bxi I.del.sca hp R1.sys d
    have vk := ArmVsK.ofSspW I R1 hks P.core0 h1 (SspW.ofD d.w)
    exact (WP.spec_ok _).2 ((fun h => ⟨h.1, h.2, ArmVsK.trans K1 k1 vk.1, OSKeep.trans' k1 vk.2⟩) (ArmQIAt.transZ A1
      ⟨K1.toZ, fun _ hf => FrUb.keepO hf k1⟩ (ArmQIAt.ofSspW I R1 hks P.core0 h1 (SspW.ofD d.w) hS2 hb2) vk))
  · exact (WP.spec_ok _).2 (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s ∧ ArmVsK st H OS Vc s s ∧
      OSKeep st OS s s from (fun h => ⟨h.1, h.2, ArmVsK.refl s, OSKeep.rfl' s⟩) (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)))

set_option maxHeartbeats 2000000 in
/-- **The Notification arm of `decode_invocation` to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.ntfn_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {n b : U64} {sd rv : Bool}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Notification n b sd rv) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Notification n b sd rv))
    (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Notification n b sd rv) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.ntfn_armSAt hA I D P B Y hks hcap a lbl len blk call don fp buf)
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
