/-
P1 (aarch64, Wave 18 slot 1, stage 1b: `ReplyRecv`): **the `ReplyRecv` / `NBSendRecv` / `NBSendWait` arms and the fast `ReplyRecv` with the kernel base kept**.

* **`KDec.ofRr`**: `decode_invocation.reply_armV` with `S1aChainD.ofArmVK`; **`syscall.replyRecvBody.chainDK`**, **`dispatch_syscall.replyRecv.chainDK`**:
  S1aEntrySysReplyRecvA's with `S1aKD` (`handle_invocation.gen`, `after_invocation.chainDK`, `handle_recv.chainDK`).
* **`syscall.syscall.replyRecv.entK`**, **`.fast.entK`**: the statements of `.ent` / `.fast.ent` with `hksb` dropped.
Named premises: [P] `P0.ArchTotal`; the per-run `RrPre` of the W15 entry. No [S] `hksb`, no new [W]. New file only.
-/
import Fl4ProofsA64.P1.S1aKsbRecv
import Fl4ProofsA64.P1.S1aEntryFastDecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KDc" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp

theorem KDec.ofRr (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s) (hDec : RrDec st H Cs OS U Ac s cptr)
    (call blk don fp : Bool) : KDc Ub s a cptr call blk don fp := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨⟨p, g, rfl⟩, Dp, Pp'⟩ := hDec r1 cap buf info e er ec ei eb er2
  exact WP.spec_mono (syscall.decode_invocation.reply_armV hA D.I Dp Pp' D.ch.sys D.ch.sym D.ch.hks a info.label length
    call blk don fp buf) fun r h => by obtain ⟨_, s1, _⟩ := r; exact D.ofArmVK h

set_option maxHeartbeats 2000000 in
/-- **`handle_invocation`, `after_invocation`, `handle_recv` over the Reply arm, the kernel base kept** (module docstring). -/
theorem syscall.replyRecvBody.chainDK (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64) (blk rep : Bool) (D : CD Ub s)
    (hDec : RrDec st H Cs OS U Ac s cptr) (hpre : RrRun st ar H Cs OS Ac extra slot blk rep s a cptr) :
    (do
      let (r, s1, a1) ← syscall.handle_invocation st ar s a false false true true cptr
      let (b, s2, a2) ← syscall.after_invocation st ar s1 a1 r
      if b then syscall.handle_recv st ar s2 a2 blk rep else ok (s2, a2)) ⦃ s' _ =>
        KD Ub s s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  refine WP.spec_bind (WP.spec_and (syscall.handle_invocation.gen.chainDK hA a cptr false false true true D
    (fun h => absurd h Bool.false_ne_true) (KDec.ofRr hA D hDec _ _ _ _)) hpre) ?_
  rintro ⟨r, s1, a1⟩ h
  obtain ⟨⟨Ub1, hs1, D1, k1⟩, Pz1, hmc, hq⟩ := h
  try dsimp only
  refine WP.spec_bind (WP.spec_and (syscall.after_invocation.chainDK hA a1 r D1 Pz1 hmc) hq) ?_
  rintro ⟨b, s2, a2⟩ ⟨⟨Ub2, hs2, D2, k2⟩, hb⟩
  try dsimp only
  cases b
  · try simp only [Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).2 ⟨⟨Ub2, fun x hx => hs1 (hs2 hx), D2, k2.trans k1⟩, hb.2 rfl⟩
  · try simp only [↓reduceIte]
    obtain ⟨Pz2, hc, hrun, h3, hRV, hvm, hhi⟩ := hb.1 rfl
    refine WP.spec_mono (WP.spec_and (syscall.handle_recv.chainDK hA a2 blk rep D2 Pz2 hc hrun h3 hRV hvm) hhi) fun r h => ?_
    obtain ⟨s3, a3⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨h3', hR⟩ := h
    exact ⟨S1aKD.tr (fun x hx => hs1 (hs2 hx)) (k2.trans k1) h3', hR⟩

set_option maxHeartbeats 1000000 in
theorem syscall.dispatch_syscall.replyRecv.chainDK (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {rg : U64}
    {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
    (D : CD Ub s) (hQ : RrQ st ar H Cs OS U Ac extra slot rg blk rep s a) :
    syscall.dispatch_syscall st ar s a number ⦃ s3 _ => KD Ub s s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ := by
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
    exact syscall.replyRecvBody.chainDK hA a reply true true D h1 h2
  · simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
      fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv,
      fl4_abi.syscall.SysNBSendRecv]
    refine WP.spec_bind (WP.spec_and (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.NBSEND_RECV_DEST L.total)
      (spec_eq' (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.NBSEND_RECV_DEST L.total))) fun g hg => ?_
    obtain ⟨-, eg, -⟩ := hg
    obtain ⟨h1, h2⟩ := hQ g eg
    exact syscall.replyRecvBody.chainDK hA a g true true D h1 h2
  · obtain ⟨h1, h2⟩ := hQ reply er
    simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
      fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv,
      fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait]
    exact syscall.replyRecvBody.chainDK hA a reply true false D h1 h2

set_option maxHeartbeats 2000000 in
/-- **The `ReplyRecv` / `NBSendRecv` / `NBSendWait` arms: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.replyRecv.entK (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {rg : U64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : RrPre st ar H Cs OS U Ac extra slot rg blk rep s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a (by
    rcases hnum with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp [fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait,
        fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]) D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.replyRecv.chainDK hA _ hnum D2 hQ) hU

set_option maxHeartbeats 2000000 in
/-- **The `ReplyRecv`-class `syscall` with `fast = true`: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.replyRecv.fast.entK (hS : P0.StoreTotal st) (hA : P0.ArchTotal ar) (hX : StoreExt st)
    {s : S} (a : A) {number : Std.I64} {rg : U64} {blk rep : Bool} (hF : FastPre (L := L) ar s a number)
    (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : RrPre st ar H Cs OS U Ac extra slot rg blk rep s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number true ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.fast_of_general ar hS hA hX hF (syscall.syscall.replyRecv.entK hA a hnum D Pz hpre hU)

end Fl4ProofsA64.P1.W7.R.ST
