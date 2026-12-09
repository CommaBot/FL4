/-
P1 (aarch64, A64-P1 entry composition, Wave 14 slot 2): **`syscall.syscall` (`fast = false`) on the `ReplyRecv` / `NBSendRecv` /
`NBSendWait` arms**, `.chain` and `.ent` (the sibling of S1aEntrySysRecvA).

* **`syscall.replyRecvBody.chainD`**: `handle_invocation` (the `ReplyRecv` shape, S1aCReplyVC's `handle_invocation.reply.chainD`), `after_invocation`
  (S1aEntryAfterInvA), then `handle_recv` (S1aEntryRpWVF) when `after_invocation` answers `true`.
* **`syscall.syscall.replyRecv.chain`**: `FAULT_IP := NEXT_IP - 4`, the `TRAP_SYSCALLS` clear, `budget_ok.chainD`, the dispatch (`hnum`: `SysReplyRecv`
  / `SysNBSendWait` read the `REPLY` register, `SysNBSendRecv` the `NBSEND_RECV_DEST` register), `finish.chain`; **`.ent`** as `S1aEntryTop`.
Named premises: [P] `P0.ArchTotal`; per-run, nested `⦃ ⦄` facts about the states this very run reaches (`RrPre`, `RrDec`, `RrRun`: the invoked cap is a
Reply cap, `DecPre` / `SysPlace`, `McsPre`, `handle_recv`'s facts); `.ent` additionally [S] the run keeps `ksb`. No new [S] / [J] / [W]; no free `∀ σ` hook.
New file only.
-/
import Fl4ProofsA64.P1.S1aEntrySysRecvA
import Fl4ProofsA64.P1.S1aEntryAfterInvA
import Fl4ProofsA64.P1.S1aCReplyVC

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st) in
/-- **The lookups' facts of the invoked Reply cap** (S1aCReplyVC's `hDec`). -/
def RrDec (H : Heap) (Cs OS U Ac : Set U64) (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      (∃ p g, cap = .Reply p g) ∧
        DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap e ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot

variable (st ar) in
/-- **The per-run facts after the invocation** (module docstring): the placement, `after_invocation`'s `Err` facts, and, where it answers `true`,
`handle_recv`'s. -/
def RrRun (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (blk rep : Bool)
    (s : S) (a : A) (cptr : U64) : Prop :=
  syscall.handle_invocation st ar s a false false true true cptr ⦃ r s1 a1 =>
    SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
    (∀ e, r = core.result.Result.Err e → McsPre st ar H Ac s1 a1 ∧
      syscall.mcs_preemption_point st ar s1 a1 ⦃ s1' a1' => ar.take_pending_irq a1' ⦃ irq a2 =>
        (irq != syscall.NO_IRQ) = true →
          SysPlace st H Cs H.frame H.replies H.ntfns OS s1' extra slot ∧ RunVcpuInv st H.tcbs s1' ⦄ ⦄) ∧
    syscall.after_invocation st ar s1 a1 r ⦃ b s2 a2 =>
      (b = true → SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
        L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧
        RunVcpuInv st H.tcbs s2 ∧ L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧
        syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄) ∧
      (b = false → RunVcpuInv st H.tcbs s2) ⦄ ⦄

variable (st ar) in
/-- **The facts at the state after `update_timestamp`**: for the register `rg` read there, `RrDec` and `RrRun`. -/
def RrQ (H : Heap) (Cs OS U Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot rg : U64) (blk rep : Bool)
    (s : S) (a : A) : Prop :=
  ∀ cptr, obj.Tcb.reg st (L.curW s) s rg = ok cptr →
    RrDec st H Cs OS U Ac s cptr ∧ RrRun st ar H Cs OS Ac extra slot blk rep s a cptr

variable (st ar) in
/-- **The entry's per-run premise** (module docstring): the register read, the `FAULT_IP` write, the flag clear, then at the state after `update_timestamp`
the budget suffices and, for the register `rg` read there, `RrDec` and `RrRun`. -/
def RrPre (H : Heap) (Cs OS U Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot rg : U64) (blk rep : Bool)
    (s : S) (a : A) : Prop :=
  obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
    obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
      obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
        sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
          RrQ st ar H Cs OS U Ac extra slot rg blk rep s2 a2 ⦄ ⦄ ⦄ ⦄

set_option maxHeartbeats 2000000 in
/-- **`handle_invocation`, `after_invocation`, `handle_recv` map a chain state with `DelIn` to one** (module docstring). -/
theorem syscall.replyRecvBody.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (cptr : U64) (blk rep : Bool)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hDec : RrDec st H Cs OS U Ac s cptr) (hpre : RrRun st ar H Cs OS Ac extra slot blk rep s a cptr) :
    (do
      let (r, s1, a1) ← syscall.handle_invocation st ar s a false false true true cptr
      let (b, s2, a2) ← syscall.after_invocation st ar s1 a1 r
      if b then syscall.handle_recv st ar s2 a2 blk rep else ok (s2, a2)) ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  refine WP.spec_bind (WP.spec_and (syscall.handle_invocation.reply.chainD hA a cptr D hDec) hpre) ?_
  rintro ⟨r, s1, a1⟩ h
  obtain ⟨⟨Ub1, hs1, D1⟩, Pz1, hmc, hq⟩ := h
  try dsimp only
  refine WP.spec_bind (WP.spec_and (syscall.after_invocation.chainD hA a1 r D1 Pz1 hmc) hq) ?_
  rintro ⟨b, s2, a2⟩ ⟨⟨Ub2, hs2, D2⟩, hb⟩
  try dsimp only
  cases b
  · try simp only [Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).2 ⟨Ac, Ub2, fun x hx => hs1 (hs2 hx), D2, hb.2 rfl⟩
  · try simp only [↓reduceIte]
    obtain ⟨Pz2, hc, hrun, h3, hRV, hvm, hhi⟩ := hb.1 rfl
    refine WP.spec_mono (WP.spec_and (syscall.handle_recv.chainD hA a2 blk rep D2 Pz2 hc hrun h3 hRV hvm) hhi) fun r h => ?_
    obtain ⟨s3, a3⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac3, Ub3, hs3, D3⟩, hR⟩ := h
    exact ⟨Ac3, Ub3, fun x hx => hs1 (hs2 (hs3 hx)), D3, hR⟩

set_option maxHeartbeats 1000000 in
/-- **The dispatch of the `ReplyRecv`-class arms maps a chain state with `DelIn` to one** (module docstring). -/
theorem syscall.dispatch_syscall.replyRecv.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) {number : Std.I64} {rg : U64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hQ : RrQ st ar H Cs OS U Ac extra slot rg blk rep s a) :
    syscall.dispatch_syscall st ar s a number ⦃ s3 a3 => ∃ Ac3, ∃ Ub3, Ub3 ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub3 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac3 K Ty s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ := by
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
    exact syscall.replyRecvBody.chainD hA a reply true true D h1 h2
  · simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
      fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv,
      fl4_abi.syscall.SysNBSendRecv]
    refine WP.spec_bind (WP.spec_and (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.NBSEND_RECV_DEST L.total)
      (spec_eq' (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.NBSEND_RECV_DEST L.total))) fun g hg => ?_
    obtain ⟨-, eg, -⟩ := hg
    obtain ⟨h1, h2⟩ := hQ g eg
    exact syscall.replyRecvBody.chainD hA a g true true D h1 h2
  · obtain ⟨h1, h2⟩ := hQ reply er
    simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
      fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv,
      fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait]
    exact syscall.replyRecvBody.chainD hA a reply true false D h1 h2

set_option maxHeartbeats 4000000 in
/-- **`syscall` (`fast = false`) on the `ReplyRecv` / `NBSendRecv` / `NBSendWait` arms maps a chain state with `DelIn` to a chain state** (module docstring). -/
theorem syscall.syscall.replyRecv.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64} {rg : U64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : RrPre st ar H Cs OS U Ac extra slot rg blk rep s a) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  have hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    rcases hnum with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp [fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait,
        fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]
  unfold syscall.syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  refine WP.spec_bind hpre ?_
  intro next hn
  simp only [lift, bind_ok]
  refine WP.spec_bind (syscall.fault_ip_set.chainD _ D Pz hn) ?_
  rintro s1 ⟨Ub1, hs1, D1, Pz1, h1⟩
  refine WP.spec_bind h1 ?_
  intro f ⟨hf0, hrest⟩
  simp only [lift, bind_ok, hf0, bne_self_eq_false, if_false, hmm.1, hmm.2]
  refine WP.spec_bind (syscall.budget_ok.chainD (Q := fun s2 a2 => RrQ st ar H Cs OS U Ac extra slot rg blk rep s2 a2) hA a D1 hrest) ?_
  rintro ⟨b, s2, a2⟩ ⟨hb, Ub2, hs2, D2, hQ⟩
  subst hb
  have hd := syscall.dispatch_syscall.replyRecv.chainD hA a2 hnum D2 hQ
  simp only [ite_true, if_true, ↓reduceIte, Bool.false_eq_true, if_false]
  refine WP.spec_bind hd ?_
  rintro ⟨s3, a3⟩ ⟨Ac3, Ub3, hs3, D3, hRV3⟩
  refine WP.spec_bind (syscall.finish.chain hA a3 D3 hRV3) ?_
  rintro ⟨s', a'⟩ hr
  simp only [WP.uncurry'_pair] at hr
  obtain ⟨Ac', Ub', hs, c⟩ := hr
  exact (WP.spec_ok _).2 ⟨Ac', Ub', fun x hx => hs1 (hs2 (hs3 (hs hx))), c⟩

set_option maxHeartbeats 2000000 in
/-- **The `ReplyRecv`-class `syscall`'s `S1aStepEnt`** (`S1aStepEnt.ofChain` on `syscall.syscall.replyRecv.chain`; [S] the run keeps `ksb`). -/
theorem syscall.syscall.replyRecv.ent (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64} {rg : U64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : RrPre st ar H Cs OS U Ac extra slot rg blk rep s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.syscall st ar s a number false ⦃ _ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.syscall.replyRecv.chain hA a hnum D Pz hpre) hksb) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

end Fl4ProofsA64.P1.W7.R.ST
