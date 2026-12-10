import Fl4ProofsA64.P1.S1aActReplyEnt
import Fl4ProofsA64.P1.S1aKsbRr
import Fl4ProofsA64.P1.S1aActRecvEnt
import Fl4ProofsA64.P1.S1aActSendRv

/-!
P1 (aarch64, W30 slot 2): **the `ReplyRecv` / `NBSendRecv` / `NBSendWait` entry keeps `SchedAct` and gives `CurRun`, on a Reply cap.**

* **`RrQS`**: `RrSA` (the receive-phase facts) for the register `rg` read at the state after `update_timestamp`.
* **`syscall.dispatch_syscall.replyRecv.schedAct`**: the dispatch of the three arms keeps `SchedAct`, over `syscall.replyRecvBody.schedAct`.
* **`syscall.syscall.replyRecv.entA`**: `replyRecv.entK` (`S1aStepEnt` without `[S] hksb`) with `gen.schedAct` over the dispatch and `finish.schedAct`,
  as `recv.entA`; **`syscall.syscall.replyRecv.entCA`** adds `RunVcpuInv` at the exit from the chain (`replyRecv.chainDK`, `gen.rv`).

Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv`; **[S] `TlcHook`**; the per-run `RrQ` (S1aEntrySysReplyRecvA), `RrQS`. New file only.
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
local notation "KD" Ub:max s:max s':max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s s'
local notation "KDc" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp

variable (st ar) in
/-- **The receive-phase facts for the register `rg`** (module docstring). -/
def RrQS (H : Heap) (U : Set U64) (rg : U64) (s : S) (a : A) : Prop :=
  ∀ cptr, obj.Tcb.reg st (L.curW s) s rg = ok cptr → RrSA st ar (Cs := Cs) H U s a cptr

set_option maxHeartbeats 4000000 in
/-- **The dispatch of the `ReplyRecv`-class arms keeps `SchedAct`** (module docstring). -/
theorem syscall.dispatch_syscall.replyRecv.schedAct (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {rg : U64}
    {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
    (D : CD Ub s) (hs : SchedAct st s) (hTL : TlcHook st ar H Cs Ac)
    (hKD : ∀ cptr, obj.Tcb.reg st (L.curW s) s rg = ok cptr → KDc Ub s a cptr false false true true)
    (hQ : RrQ st ar H Cs OS U Ac extra slot rg blk rep s a) (hS : RrQS st ar (Cs := Cs) H U rg s a) :
    syscall.dispatch_syscall st ar s a number ⦃ s3 _ => SchedAct st s3 ⦄ := by
  unfold syscall.dispatch_syscall
  step with sched.cur_thread.spec as ⟨t2, e2⟩
  have e2' : t2 = L.curW s := e2
  subst e2'
  refine WP.spec_bind (Pₘ := fun _ => True) (P0.obj.Tcb.reg.p0 st _ s layout.reg.CAP L.total) fun c0 _ => ?_
  refine WP.spec_bind (WP.spec_and (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.REPLY L.total)
    (spec_eq' (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.REPLY L.total))) fun reply hr => ?_
  obtain ⟨-, er, -⟩ := hr
  rcases hnum with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := hQ reply er
    simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
      fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv]
    exact syscall.replyRecvBody.schedAct hA a reply true true D hs hTL (hKD reply er) h1 h2 (hS reply er)
  · simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
      fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv,
      fl4_abi.syscall.SysNBSendRecv]
    refine WP.spec_bind (WP.spec_and (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.NBSEND_RECV_DEST L.total)
      (spec_eq' (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.NBSEND_RECV_DEST L.total))) fun g hg => ?_
    obtain ⟨-, eg, -⟩ := hg
    obtain ⟨h1, h2⟩ := hQ g eg
    exact syscall.replyRecvBody.schedAct hA a g true true D hs hTL (hKD g eg) h1 h2 (hS g eg)
  · obtain ⟨h1, h2⟩ := hQ reply er
    simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
      fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv,
      fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait]
    exact syscall.replyRecvBody.schedAct hA a reply true false D hs hTL (hKD reply er) h1 h2 (hS reply er)

set_option maxHeartbeats 16000000 in
/-- **The `ReplyRecv`-class entry keeps `SchedAct` and gives `CurRun` at the exit, on a Reply cap** (module docstring). -/
theorem syscall.syscall.replyRecv.entA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {rg : U64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hs : SchedAct st s) (hTL : TlcHook st ar H Cs Ac)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            (RrQ st ar H Cs OS U Ac extra slot rg blk rep s2 a2 ∧ RrQS st ar (Cs := Cs) H U rg s2 a2) ⦄ ⦄ ⦄ ⦄)
    (hKD : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 →
      obj.Tcb.reg st (L.curW s2) s2 rg = ok cptr → KDc Ub2 s2 a2 cptr false false true true) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ := by
  have hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    rcases hnum with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp [fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait,
        fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]
  have hpre' : RrPre st ar H Cs OS U Ac extra slot rg blk rep s a :=
    WP.spec_mono hpre fun _ hn => WP.spec_mono hn fun _ h1 => WP.spec_mono h1 fun _ hf =>
      ⟨hf.1, WP.spec_mono hf.2 fun r hr => by
        obtain ⟨s2, a2⟩ := r
        simp only [WP.uncurry'_pair] at hr ⊢
        exact ⟨hr.1, hr.2.1⟩⟩
  have hP := syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 a2 => (RrQ st ar H Cs OS U Ac extra slot rg blk rep s2 a2 ∧ RrQS st ar (Cs := Cs) H U rg s2 a2) ∧
      SchedAct st s2)
    (fun _ _ _ _ _ k hq => ⟨hq, SchedAct.ofCurKeep hs k⟩) hpre
  refine WP.spec_mono (WP.spec_and (syscall.syscall.replyRecv.entK hA a hnum D Pz hpre' hU)
    (syscall.syscall.gen.schedAct hA a hmm D Pz hP (fun {Ub2 s2 a2} hQ hsa D2 => ?_)
      (fun D3 hRV3 hsa3 => syscall.finish.schedAct hA _ D3 hRV3 hsa3))) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    exact h
  exact WP.spec_mono (WP.spec_and (syscall.dispatch_syscall.replyRecv.chainDK hA a2 hnum D2 hQ.1)
    (syscall.dispatch_syscall.replyRecv.schedAct hA a2 hnum D2 hsa hTL (fun cptr hc => hKD D2 hc) hQ.1 hQ.2))
    fun r h => ⟨h.1, h.2⟩

set_option maxHeartbeats 16000000 in
/-- **The `ReplyRecv`-class entry also gives `RunVcpuInv` at the exit** (`callGen.entCA`'s twin): `entA`'s post and the chain's `RunVcpuInv`. -/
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
            (RrQ st ar H Cs OS U Ac extra slot rg blk rep s2 a2 ∧ RrQS st ar (Cs := Cs) H U rg s2 a2) ⦄ ⦄ ⦄ ⦄)
    (hKD : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 →
      obj.Tcb.reg st (L.curW s2) s2 rg = ok cptr → KDc Ub2 s2 a2 cptr false false true true) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  have hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    rcases hnum with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp [fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait,
        fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]
  have hpre' : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            RrQ st ar H Cs OS U Ac extra slot rg blk rep s2 a2 ⦄ ⦄ ⦄ ⦄ :=
    WP.spec_mono hpre fun _ hn => WP.spec_mono hn fun _ h1 => WP.spec_mono h1 fun _ hf =>
      ⟨hf.1, WP.spec_mono hf.2 fun r hr => by
        obtain ⟨s2, a2⟩ := r
        simp only [WP.uncurry'_pair] at hr ⊢
        exact ⟨hr.1, hr.2.1⟩⟩
  refine WP.spec_mono (WP.spec_and (syscall.syscall.replyRecv.entA hA a hnum D Pz hU hs hTL hpre hKD)
    (syscall.syscall.gen.rv hA a hmm D Pz hpre' (fun hQ D2 => syscall.dispatch_syscall.replyRecv.chainDK hA _ hnum D2 hQ)))
    fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    exact ⟨h1, h2, h3, h4⟩

end Fl4ProofsA64.P1.W7.R.ST
