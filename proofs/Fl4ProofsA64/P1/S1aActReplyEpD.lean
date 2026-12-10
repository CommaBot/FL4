import Fl4ProofsA64.P1.S1aActReplyEp
import Fl4ProofsA64.P1.S1aKsbGen

/-!
P1 (aarch64, W30 slot 2): **the `.entD` form of the `ReplyRecv`-class entry over any first-phase arm, and on the Endpoint-send arm** (the chain with
`DelIn` at the exit).

* **`syscall.syscall.replyRecvG.entD`**: `replyRecvG.entCA`'s four-fold post and `∃ Ac' Ub', Ub' ⊆ Ub ∧ S1aChainD …` at the exit
  (`syscall.syscall.gen.chainKD`, W30 slot 1's S1aKsbGen, over `dispatch_syscall.replyRecvG.act`).
* **`syscall.syscall.replyRecv.entD`**: the Reply-cap first phase (**[S] `TlcHook`**); **`syscall.syscall.replyRecvEp.entD`**: the instance `Dec := SnDecE`, `Arm := EpArm` (S1aActReplyEp).

Premises: those of `replyRecvG.entCA`. No `[S]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KDc" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp
local notation "ID" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  InvDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp

set_option maxHeartbeats 16000000 in
/-- **The `ReplyRecv`-class entry over any first-phase arm, with the chain at the exit** (module docstring). -/
theorem syscall.syscall.replyRecvG.entD (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {rg : U64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hs : SchedAct st s) {Dec Arm : S → U64 → Prop}
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            RrQG st ar H Cs OS U Ac extra slot Dec Arm rg blk rep s2 a2 ⦄ ⦄ ⦄ ⦄)
    (hKD : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 → Dec s2 cptr →
      ∀ call blk' don fp : Bool, KDc Ub2 s2 a2 cptr call blk' don fp)
    (hInv : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 → SchedAct st s2 → Dec s2 cptr → Arm s2 cptr →
      ID Ub2 s2 a2 cptr false false true true) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
        ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
          S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  have hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    rcases hnum with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp [fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait,
        fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]
  have hP := syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 a2 => RrQG st ar H Cs OS U Ac extra slot Dec Arm rg blk rep s2 a2 ∧ SchedAct st s2)
    (fun _ _ _ _ _ k hq => ⟨hq, SchedAct.ofCurKeep hs k⟩) hpre
  refine WP.spec_mono (WP.spec_and (syscall.syscall.replyRecvG.entCA hA a hnum D Pz hU hs hpre hKD hInv)
    (syscall.syscall.gen.chainKD hA a hmm D Pz hP (fun hQ D2 =>
      WP.spec_mono (syscall.dispatch_syscall.replyRecvG.act hA _ hnum D2 hQ.2 hKD hInv hQ.1) fun r h => h.1))) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨h1, h2, h3, h4⟩, Ac', Ub', hs', c, -⟩ := h
    exact ⟨⟨h1, h2, h3, h4⟩, Ac', Ub', hs', c⟩

set_option maxHeartbeats 16000000 in
/-- **The `ReplyRecv`-class entry on an Endpoint-send first phase, with the chain at the exit** (module docstring). -/
theorem syscall.syscall.replyRecvEp.entD (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {rg : U64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hs : SchedAct st s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            RrQG st ar H Cs OS U Ac extra slot (fun s c => SnDecE st H Cs OS U Ac s c) (fun s c => EpArm st s c)
              rg blk rep s2 a2 ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
        ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
          S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ :=
  syscall.syscall.replyRecvG.entD hA a hnum D Pz hU hs hpre
    (fun D2 h _ _ _ _ => KDec.ofSnE hA D2 h _ _ _ _)
    (fun D2 hsa h harm => InvDec.ofEpRr hA D2 (KDec.ofSnE hA D2 h _ _ _ _)
      (fun r1 cap buf info e x1 x2 x3 x4 x5 => let y := h r1 cap buf info e x1 x2 x3 x4 x5; ⟨y.2.1, y.2.2⟩) hsa harm)

set_option maxHeartbeats 16000000 in
/-- **The `ReplyRecv`-class entry on a Reply-cap first phase, with the chain at the exit** (`replyRecvG.entD` with `Dec := RrDec`,
`Arm := True`). **[S] `TlcHook`**: the scheduling tail of `reply_tail`. -/
theorem syscall.syscall.replyRecv.entD (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {rg : U64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hs : SchedAct st s) (hTL : TlcHook st ar H Cs Ac)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            RrQG st ar H Cs OS U Ac extra slot (fun s c => RrDec st H Cs OS U Ac s c) (fun _ _ => True)
              rg blk rep s2 a2 ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
        ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
          S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ :=
  syscall.syscall.replyRecvG.entD hA a hnum D Pz hU hs hpre
    (fun D2 h _ _ _ _ => KDec.ofRr hA D2 h _ _ _ _)
    (fun D2 hsa h _ => InvDec.ofReply hA D2 (KDec.ofRr hA D2 h _ _ _ _) h hsa hTL)

end Fl4ProofsA64.P1.W7.R.ST
