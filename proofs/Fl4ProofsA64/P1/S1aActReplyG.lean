import Fl4ProofsA64.P1.S1aActReplyInv
import Fl4ProofsA64.P1.S1aKsbRr
import Fl4ProofsA64.P1.S1aActRecvEnt
import Fl4ProofsA64.P1.S1aActSendRv
import Fl4ProofsA64.P1.S1aActRecvW31

/-!
P1 (aarch64, W30 slot 2): **the `ReplyRecv`-class entry over any first-phase arm** (`replyRecvG`), the twin of S1aActReplyEntA's Reply-cap entry with
the decode hooks of S1aActCallEnt's `callGen`.

* **`RrQG`**: the per-run facts at the state after `update_timestamp`, for the register `rg`: the lookup predicate `Dec`, the arm predicate
  `Arm`, and `RrRun` / `RrSA` (S1aEntrySysReplyRecvA / S1aActReplyEnt).
* **`syscall.replyRecvBodyG.act`**: `handle_invocation` (over the decode hooks `KDec` / `InvDec` at `call = false, blocking = false,
  can_donate = true, first_phase = true`), `after_invocation` (answers `true`), `handle_recv` (`handle_recv.allArms`): the chain with the kernel base
  kept, `RunVcpuInv` and `SchedAct`.
* **`syscall.dispatch_syscall.replyRecvG.act`**: the three arms' dispatch.
* **`syscall.syscall.replyRecvG.entCA`**: `S1aStepEnt`, `SchedAct`, `CurRun` and [J] `RunVcpuInv` at the exit (`gen.entK`, `gen.schedAct`, `gen.rv`).

Named premises: [P] `P0.ArchTotal`; the per-run `RrQG`; the decode hooks `hKD`, `hInv`. No `[S]` (W32: the Reply arm has no scheduling-tail premise any more).
New file only.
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
local notation "ID" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  InvDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp

variable (st ar) in
/-- **The receive-phase facts after the invocation**: at the state after `after_invocation` (`b = true`) the user words (`UserOK`, they depend on the
kernel base only); the receive arms are not constrained (`handle_recv.allArms`). -/
def RrSA (H : Heap) (U : Set U64) (s : S) (a : A) (cptr : U64) : Prop :=
  syscall.handle_invocation st ar s a false false true true cptr ⦃ r s1 a1 =>
    syscall.after_invocation st ar s1 a1 r ⦃ b s2 a2 =>
      b = true → UserOK st H.tcbs Cs H.omega H U s2 ⦄ ⦄

variable (st ar) in
/-- **The per-run facts of a `ReplyRecv`-class entry** (module docstring). -/
def RrQG (H : Heap) (Cs OS U Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (Dec Arm : S → U64 → Prop)
    (rg : U64) (blk rep : Bool) (s : S) (a : A) : Prop :=
  ∀ cptr, obj.Tcb.reg st (L.curW s) s rg = ok cptr → Dec s cptr ∧ Arm s cptr ∧
    RrRun st ar H Cs OS Ac extra slot blk rep s a cptr ∧ RrSA st ar (Cs := Cs) H U s a cptr

set_option maxHeartbeats 16000000 in
/-- **The `ReplyRecv` body over any decode keeps the chain, `RunVcpuInv` and `SchedAct`** (module docstring). -/
theorem syscall.replyRecvBodyG.act (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64) (blk rep : Bool) (D : CD Ub s)
    (hs : SchedAct st s) (hKDc : KDc Ub s a cptr false false true true) (hdec : ID Ub s a cptr false false true true)
    (hpre : RrRun st ar H Cs OS Ac extra slot blk rep s a cptr) (hsa : RrSA st ar (Cs := Cs) H U s a cptr) :
    (do
      let (r, s1, a1) ← syscall.handle_invocation st ar s a false false true true cptr
      let (b, s2, a2) ← syscall.after_invocation st ar s1 a1 r
      if b then syscall.handle_recv st ar s2 a2 blk rep else ok (s2, a2)) ⦃ s' _ =>
        (KD Ub s s' ∧ RunVcpuInv st H.tcbs s') ∧ SchedAct st s' ⦄ := by
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and
    (syscall.handle_invocation.gen.chainDK hA a cptr false false true true D (fun h => absurd h Bool.false_ne_true) hKDc)
    (syscall.handle_invocation.schedAct a cptr false false true true D (fun h => absurd h (by simp)) hs hdec))
    hpre) hsa) ?_
  rintro ⟨r, s1, a1⟩ ⟨⟨⟨⟨Ub1, hs1, D1, k1⟩, hrOk, hsa1⟩, Pz1, hmc, hq⟩, hsq⟩
  obtain rfl := hrOk
  have e : syscall.after_invocation st ar s1 a1 (core.result.Result.Ok ()) = ok (true, s1, a1) := rfl
  simp only [WP.uncurry'_pair] at hq hsq
  rw [e] at hq hsq
  have hq' := (WP.spec_ok _).1 hq
  have hsq' := (WP.spec_ok _).1 hsq
  change (do
      let (b, s2, a2) ← syscall.after_invocation st ar s1 a1 (core.result.Result.Ok ())
      if b then syscall.handle_recv st ar s2 a2 blk rep else ok (s2, a2)) ⦃ s' _ =>
        (KD Ub s s' ∧ RunVcpuInv st H.tcbs s') ∧ SchedAct st s' ⦄
  rw [e]
  simp only [bind_ok, ite_true, if_true, ↓reduceIte, Aeneas.Std.bind_ok]
  obtain ⟨Pz2, hc, hrun, hRV, hvm, hhi⟩ := hq'.1 rfl
  have hU2 := hsq' rfl
  refine WP.spec_mono (WP.spec_and (WP.spec_and (syscall.handle_recv.chainDK hA a1 blk rep D1 Pz2 hc hrun hRV hvm) hhi)
    (syscall.handle_recv.allArms hA a1 blk rep D1 Pz2 hU2 hsa1 hc hrun hRV hvm)) fun r h => ?_
  obtain ⟨s3, a3⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨h3', hR⟩, hsa3, -⟩ := h
  exact ⟨⟨S1aKD.tr hs1 k1 h3', hR⟩, hsa3⟩

set_option maxHeartbeats 4000000 in
/-- **The dispatch of the `ReplyRecv`-class arms over any first-phase decode** (module docstring). -/
theorem syscall.dispatch_syscall.replyRecvG.act (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {rg : U64}
    {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
    (D : CD Ub s) (hs : SchedAct st s) {Dec Arm : S → U64 → Prop}
    (hKD : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 → Dec s2 cptr →
      ∀ call blk' don fp : Bool, KDc Ub2 s2 a2 cptr call blk' don fp)
    (hInv : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 → SchedAct st s2 → Dec s2 cptr → Arm s2 cptr →
      ID Ub2 s2 a2 cptr false false true true)
    (hQ : RrQG st ar H Cs OS U Ac extra slot Dec Arm rg blk rep s a) :
    syscall.dispatch_syscall st ar s a number ⦃ s3 _ => (KD Ub s s3 ∧ RunVcpuInv st H.tcbs s3) ∧ SchedAct st s3 ⦄ := by
  unfold syscall.dispatch_syscall
  step with sched.cur_thread.spec as ⟨t2, e2⟩
  have e2' : t2 = L.curW s := e2
  subst e2'
  refine WP.spec_bind (Pₘ := fun _ => True) (P0.obj.Tcb.reg.p0 st _ s layout.reg.CAP L.total) fun c0 _ => ?_
  refine WP.spec_bind (WP.spec_and (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.REPLY L.total)
    (spec_eq' (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.REPLY L.total))) fun reply hr => ?_
  obtain ⟨-, er, -⟩ := hr
  rcases hnum with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨hd, ha, h1, h2⟩ := hQ reply er
    simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
      fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv]
    exact WP.spec_mono (syscall.replyRecvBodyG.act hA a reply true true D hs (hKD D hd _ _ _ _) (hInv D hs hd ha) h1 h2)
      fun _ ⟨⟨x, y⟩, z⟩ => ⟨x, y, z⟩
  · simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
      fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv,
      fl4_abi.syscall.SysNBSendRecv]
    refine WP.spec_bind (WP.spec_and (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.NBSEND_RECV_DEST L.total)
      (spec_eq' (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.NBSEND_RECV_DEST L.total))) fun g hg => ?_
    obtain ⟨-, eg, -⟩ := hg
    obtain ⟨hd, ha, h1, h2⟩ := hQ g eg
    exact WP.spec_mono (syscall.replyRecvBodyG.act hA a g true true D hs (hKD D hd _ _ _ _) (hInv D hs hd ha) h1 h2)
      fun _ ⟨⟨x, y⟩, z⟩ => ⟨x, y, z⟩
  · obtain ⟨hd, ha, h1, h2⟩ := hQ reply er
    simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
      fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv,
      fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait]
    exact WP.spec_mono (syscall.replyRecvBodyG.act hA a reply true false D hs (hKD D hd _ _ _ _) (hInv D hs hd ha) h1 h2)
      fun _ ⟨⟨x, y⟩, z⟩ => ⟨x, y, z⟩

set_option maxHeartbeats 16000000 in
/-- **The `ReplyRecv`-class entry over any first-phase arm** (module docstring). -/
theorem syscall.syscall.replyRecvG.entCA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {rg : U64} {blk rep : Bool}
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
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  have hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    rcases hnum with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp [fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait,
        fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]
  have hP := syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 a2 => RrQG st ar H Cs OS U Ac extra slot Dec Arm rg blk rep s2 a2 ∧ SchedAct st s2)
    (fun _ _ _ _ _ k hq => ⟨hq, SchedAct.ofCurKeep hs k⟩) hpre
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (syscall.syscall.gen.entK hA a hmm D Pz hP (fun hQ D2 =>
      WP.spec_mono (syscall.dispatch_syscall.replyRecvG.act hA _ hnum D2 hQ.2 hKD hInv hQ.1) fun r h => h.1) hU)
    (syscall.syscall.gen.schedAct hA a hmm D Pz hP (fun {Ub2 s2 a2} hQ hsa D2 =>
      syscall.dispatch_syscall.replyRecvG.act hA a2 hnum D2 hsa hKD hInv hQ)
      (fun D3 hRV3 hsa3 => syscall.finish.schedAct hA _ D3 hRV3 hsa3)))
    (syscall.syscall.gen.rv hA a hmm D Pz hP (fun hQ D2 =>
      WP.spec_mono (syscall.dispatch_syscall.replyRecvG.act hA _ hnum D2 hQ.2 hKD hInv hQ.1) fun r h => h.1))) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    exact ⟨h1, h2, h3, h4⟩

end Fl4ProofsA64.P1.W7.R.ST
