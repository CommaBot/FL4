import Fl4ProofsA64.P1.S1aActReplyG
import Fl4ProofsA64.P1.S1aActSendEEnt

/-!
P1 (aarch64, W30 slot 2): **the `ReplyRecv`-class entry with an Endpoint-send first phase.**

* **`InvDec.ofEpRr`**: S1aActSendEEnt's `InvDec.ofEp` at the `ReplyRecv` first-phase flags (`call = false`, `blocking = false`, `can_donate = true`,
  `first_phase = true`).
* **`syscall.syscall.replyRecv.entCA`**: the Reply-cap first phase (`Dec := RrDec`; **[S] `TlcHook`**); **`syscall.syscall.replyRecvEp.entCA`**: `replyRecvG.entCA` with `Dec := SnDecE`, `Arm := EpArm`, `hKD` by `KDec.ofSnE` and `hInv` by
  `InvDec.ofEpRr`.

Named premises: [P] `P0.ArchTotal`; the per-run `RrQG`. No `[S]`. New file only.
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

set_option maxHeartbeats 8000000 in
/-- **The decode hook on the Endpoint-send arm, the `ReplyRecv` first-phase shape** (module docstring). -/
theorem InvDec.ofEpRr (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hKD : KDc Ub s a cptr false false true true) (hLk : LkDec st H Cs OS U Ac s cptr) (hs : SchedAct st s)
    (harm : EpArm st s cptr) : ID Ub s a cptr false false true true := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨Dp, Pp'⟩ := hLk r1 cap buf info e er ec ei eb er2
  obtain ⟨r1', e0, b, rv, g, gr, buf', info', e', hlk, hcap, -⟩ := harm
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  refine WP.spec_mono (WP.spec_and (hKD r1 _ buf info e length er ec ei eb er2)
    (syscall.decode_invocation.epSend hA D Dp Pp' ec a info.label length false false true true buf)) fun r h => ?_
  obtain ⟨r, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨hk, rfl, -, hsa⟩ := h
  exact ⟨hk, hsa hs, by simp, fun hc => absurd hc (by simp)⟩

set_option maxHeartbeats 16000000 in
/-- **The `ReplyRecv`-class entry on an Endpoint-send first phase** (module docstring). -/
theorem syscall.syscall.replyRecvEp.entCA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {rg : U64} {blk rep : Bool}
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
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.replyRecvG.entCA hA a hnum D Pz hU hs hpre
    (fun D2 h _ _ _ _ => KDec.ofSnE hA D2 h _ _ _ _)
    (fun D2 hsa h harm => InvDec.ofEpRr hA D2 (KDec.ofSnE hA D2 h _ _ _ _)
      (fun r1 cap buf info e x1 x2 x3 x4 x5 => let y := h r1 cap buf info e x1 x2 x3 x4 x5; ⟨y.2.1, y.2.2⟩) hsa harm)

set_option maxHeartbeats 16000000 in
/-- **The `ReplyRecv`-class entry on a Reply-cap first phase** (`replyRecvG.entCA` with `Dec := RrDec`, `Arm := True`, the decode hooks
`KDec.ofRr`, `InvDec.ofReply`). **[S] `TlcHook`**: the scheduling tail of `reply_tail`. -/
theorem syscall.syscall.replyRecv.entCA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {rg : U64} {blk rep : Bool}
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
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.replyRecvG.entCA hA a hnum D Pz hU hs hpre
    (fun D2 h _ _ _ _ => KDec.ofRr hA D2 h _ _ _ _)
    (fun D2 hsa h _ => InvDec.ofReply hA D2 (KDec.ofRr hA D2 h _ _ _ _) h hsa hTL)

end Fl4ProofsA64.P1.W7.R.ST
