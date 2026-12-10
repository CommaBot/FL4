/-
P1 (aarch64, A64-P1 Wave-15 slot 5, T5): **the non-Reply arms of `decode_invocation` that the `Send` / `NBSend` entry reaches, with `VKeep` and
`IrqN`, part 1** (prefix `snv_`).

* **`ArmNPost`**: an arm's post (S1aCKeep's `ArmQIAt ∧ TabKeepOrZero ∧ ArmVsK ∧ OSKeep`, `BlkOK`, the carry `XC` / `XV`, `VKeep` and `IrqN` at its
  end); **`ArmNPost.refl`**: the unchanged state.
* **`syscall.decode_invocation.ntfn_armV`**: MdbSigQ's `ntfn_armSAt` (the caller's restart, `send_signal.dmd`) with the end `BlkOK`
  (`send_signal.tinv0`), the combined footprint's carry (`FootD.oskTabV`), `VKeep` (`VKeep.of_kwd8`, `VKeep.dmdS`) and `IrqN` (`IrqN.ofK`).
* **`DecNop`** / **`decode_invocation.nop_eq`**: `Null`, `Zombie` and an `Endpoint` without the send right return `InvalidCapability` with the state
  unchanged. **`SnArm`**: the arms covered (a Notification cap, `DecNop`, S1aCRej's `DecArmRej`); **`syscall.decode_invocation.sendArm`**.

Not covered (Wave 16): an `Endpoint` cap with the send right (`endpoint.send_ipc` has no `RpWV` walk: `reply_unlink` / `reply_push` / `donate` /
`possible_switch_to` / `schedule_tcb` / `ep_append`), every real decode arm (CNode, TCB, SchedContext, ... at `first_phase = false`).

Named premises: [P] `P0.ArchTotal`. Case facts: `hks` as `ntfn_armSAt`; [J] `DecPre.rv` (as there). New file only.
-/
import Fl4ProofsA64.P1.S1aCReplyVC
import Fl4ProofsA64.P1.S1aCRej
import Fl4ProofsA64.P1.MdbSigQ

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st) in
/-- **An arm's post with the VCPU frame and `IrqN`** (module docstring). -/
def ArmNPost (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (Ac : Set U64) (s q : S) : Prop :=
  (ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ ArmVsK st H OS Vc s q ∧ OSKeep st OS s q) ∧
    BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q ∧ XC st OS Vc s q ∧ XV st H OS Vc s q ∧
    VKeep st H.tcbs Vc s q ∧ IrqN st (L.ksb q) q

/-- **The unchanged state posts `ArmNPost`**. -/
theorem ArmNPost.refl {s : S} (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (ir : IrqN st (L.ksb s) s) :
    ArmNPost st H Cs OS Vc ia ie Ac s s :=
  ⟨⟨ArmQIAt.refl B Y hb, TabKeepOrZero.refl s, ArmVsK.refl s, OSKeep.rfl' s⟩, hb, XC.refl s, XV.refl s, VKeep.refl s, ir⟩

/-- **An `ArmNPost` keeps the chain with `DelIn`** (`S1aChain.ofKeep`, `DelIn.ofCarry`). -/
theorem S1aChainD.ofArmN {s q : S}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (P : ArmNPost st H Cs OS Vc ia ie Ac s q) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty q :=
  let ⟨Ub', hs, c⟩ := D.ch.ofKeep P.1 P.2.1
  ⟨Ub', hs, ⟨c, DelIn.ofCarry D.I P.2.2.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2⟩⟩

set_option maxHeartbeats 8000000 in
/-- **The Notification arm of `decode_invocation` with the VCPU frame and `IrqN`** (module docstring). -/
theorem syscall.decode_invocation.ntfn_armV (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {nn b : U64} {sd rv : Bool}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Notification nn b sd rv) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Notification nn b sd rv))
    (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Notification nn b sd rv) blk call don fp buf extra
      ⦃ _ s' _ => ArmNPost st H Cs OS Vc ia ie Ac s s' ⦄ := by
  obtain ⟨hn, hH⟩ := D.cap.1.2.1 nn b sd rv rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  split
  · refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.set_thread_state.restartQ I D P B Y)
      (sched.set_thread_state.restart_blk (Es := ∅) s _ D.bxi.blk hct (runnable_ok D.run).1
        (runnable_ok D.run).2)) (sched.set_thread_state.dfA s (L.curW s) sched.TS_RESTART D.bxi.blk hct)) ?_
    rintro s1 ⟨⟨⟨R1, Q1, k1, K1⟩, h1, -, -, kt1⟩, f1, -⟩
    have hRV1 : RunVcpuInv st H.tcbs s1 := D.rv.restart kt1 (D.rv.zero hct D.nvm)
    have kb1 : L.ksb s1 = L.ksb s := R1.jv.ksb
    have hp : ∀ k, H nn = some k → ∃ x ∈ OS, NamesA (capA st s1 x) nn k := fun k hk => by
      rw [hH] at hk; cases hk
      exact ⟨slot, P.src, by rw [k1.capA P.src, okinj ((capA_eq s slot).symm.trans hcap)]; exact names_ntfn⟩
    have A1 := ArmQIAt.ofDelR R1 Q1 K1.toVs
    have fd := K8.Foot.d (foot_noSc (Es := EH H) f1)
    have vk1 : VKeep st H.tcbs Vc s s1 :=
      VKeep.of_kwd8 I.del.os I.del.vc I.del.sca D.bxi.blk.1.choose_spec.choose_spec D.bxi.blk.2.2.1.1
        D.bxi.blk.2.2.2.2.sub (fun _ he => he) I.vty fd
    refine WP.spec_bind (WP.spec_and (notification.send_signal.dmd hA a nn b h1 hn hH B.ly.h0 R1.sym R1.sys.vr
        fun y hy hb => hRV1.zero hy (blocked_ne_vm hb))
      (notification.send_signal.tinv0 hA s1 a nn b h1 hn hH hRV1)) ?_
    rintro ⟨s2, a2⟩ ⟨d, hb2⟩
    simp only [WP.uncurry'_pair] at d hb2
    have hS2 := SysL.dfMD (P.keepO k1 kb1) h1.bxi I.del.sca hp R1.sys d
    have vk := ArmVsK.ofSspW I R1 hks P.core0 h1 (SspW.ofD d.w)
    have A4 := ArmQIAt.transZ A1 ⟨K1.toZ, fun _ hf => FrUb.keepO hf k1⟩
      (ArmQIAt.ofSspW I R1 hks P.core0 h1 (SspW.ofD d.w) hS2 hb2) vk
    have q4 : ArmQIAt st H Cs OS Vc ia ie s s2 ∧ TabKeepOrZero st s s2 ∧ ArmVsK st H OS Vc s s2 ∧ OSKeep st OS s s2 :=
      ⟨A4.1, A4.2, ArmVsK.trans K1 k1 vk.1, OSKeep.trans' k1 vk.2⟩
    have vk2 : VKeep st H.tcbs Vc s s2 := vk1.trans (VKeep.dmdS I vk1 h1 d)
    have fw := K8.FootD.trans fd d.w
    obtain ⟨k, t, v⟩ := FootD.oskTabV (Vc := Vc) P.heap P.os I.del.sca I.del.vr hks B.ly.ksw P.core0
      D.bxi.blk.1.choose_spec.choose_spec D.bxi.blk.2.2.2.2.sub (fun _ he => he) fw
    exact (WP.spec_ok _).2 ⟨q4, hb2, XC.keep k t, XV.keep v k, vk2, IrqN.ofK I rfl fw.1 I.irq k⟩
  · exact (WP.spec_ok _).2 (ArmNPost.refl B Y D.bxi.blk I.irq)

/-- **The arms that return `InvalidCapability` without a write** (`Null`, `Zombie`, an `Endpoint` without the send right). -/
def DecNop (cap : capability.Cap) : Prop :=
  cap = .Null ∨ (∃ x y z, cap = .Zombie x y z) ∨ (∃ p b r g gr, cap = .Endpoint p b false r g gr)

/-- **The `DecNop` arms return the state unchanged.** -/
theorem syscall.decode_invocation.nop_eq {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (hn : DecNop cap) (a : A) (lbl len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ => s' = s ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  rcases hn with rfl | ⟨x, y, z, rfl⟩ | ⟨p, b, r, g, gr, rfl⟩ <;> simp [WP.spec_ok]

/-- **The arms covered by the `Send` / `NBSend` walk** (module docstring). -/
def SnArm (cap : capability.Cap) (lbl : U64) : Prop :=
  (∃ nn b sd rv, cap = .Notification nn b sd rv) ∨ DecNop cap ∨ DecArmRej cap lbl

set_option maxHeartbeats 8000000 in
/-- **`decode_invocation` on the covered arms posts `ArmNPost`** (module docstring). -/
theorem syscall.decode_invocation.sendArm (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A) {lbl : U64}
    (hc : SnArm cap lbl) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra
      ⦃ _ s' _ => ArmNPost st H Cs OS Vc ia ie Ac s s' ⦄ := by
  rcases hc with ⟨nn, b, sd, rv, rfl⟩ | hn | hr
  · exact syscall.decode_invocation.ntfn_armV hA I D P B Y hks hcap a lbl len blk call don fp buf
  · refine WP.spec_mono (syscall.decode_invocation.nop_eq (st := st) (ar := ar) hn a lbl len blk call don fp buf) fun r e => ?_
    obtain ⟨_, s', _⟩ := r
    have e' : s' = s := e
    subst e'
    exact ArmNPost.refl B Y D.bxi.blk I.irq
  · refine WP.spec_mono (syscall.decode_invocation.rejected_eq hA hcap P.src B a hr len blk call don fp buf) fun r e => ?_
    obtain ⟨_, s', _⟩ := r
    have e' : s' = s := e
    subst e'
    exact ArmNPost.refl B Y D.bxi.blk I.irq

end Fl4ProofsA64.P1.W7.R.ST
