/-
P1 (aarch64, A64-P1 entry composition, Wave 15 slot 5): **`syscall.syscall` (`fast = false`) on the `Send` / `NBSend` arms**, `.chain` and `.ent`
(the sibling of S1aEntrySysReplyRecvA).

* **`syscall.sendBody.chainD`**: `handle_invocation` (S1aCSendVC's `handle_invocation.send.chainD`, `is_call = false`, `blocking = true` for `SysSend` and
  `false` for `SysNBSend`) then `after_invocation` (S1aEntryAfterInvA); the `Bool` it answers is dropped (no `handle_recv`).
* **`syscall.dispatch_syscall.send.chainD`**, **`syscall.syscall.send.chain`**: `FAULT_IP := NEXT_IP - 4`, the `TRAP_SYSCALLS` clear, `budget_ok.chainD`, the
  dispatch (the `CAP` register is `cptr`), `finish.chain`; **`.ent`** as `S1aEntryTop`.

Scope (Wave 15, honest): the per-run `SnDec` ([S]) covers only a Notification cap, `DecNop` (`Null` / `Zombie` / `Endpoint` without send) and the
rejected `DecArmRej` arms. **`SysCall` (`is_call = true`: `reply_error`, `reply_success_empty`) and the `Endpoint`-send arm (`endpoint.send_ipc`) are not covered
(Wave 16).** The per-run premise `SendPre` has no witness at `BootW1.w1` (not built this wave).
Named premises: [P] `P0.ArchTotal`; per-run, nested `⦃ ⦄` facts about the states this very run reaches (`SnPre`, `SnQ`, `SnRun`); `.ent` additionally [S]
the run keeps `ksb` (`hksb`). No new [W]; no free `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aEntrySysRecvA
import Fl4ProofsA64.P1.S1aEntryAfterInvA
import Fl4ProofsA64.P1.S1aCSendVC

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st ar) in
/-- **The per-run facts after the invocation**: the placement, `after_invocation`'s `Err` facts, and `RunVcpuInv` at its end. -/
def SnRun (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (blk : Bool)
    (s : S) (a : A) (cptr : U64) : Prop :=
  syscall.handle_invocation st ar s a false blk false false cptr ⦃ r s1 a1 =>
    SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
    (∀ e, r = core.result.Result.Err e → McsPre st ar H Ac s1 a1 ∧
      syscall.mcs_preemption_point st ar s1 a1 ⦃ s1' a1' => ar.take_pending_irq a1' ⦃ irq a2 =>
        (irq != syscall.NO_IRQ) = true →
          SysPlace st H Cs H.frame H.replies H.ntfns OS s1' extra slot ∧ RunVcpuInv st H.tcbs s1' ⦄ ⦄) ∧
    syscall.after_invocation st ar s1 a1 r ⦃ _ s2 _ => RunVcpuInv st H.tcbs s2 ⦄ ⦄

variable (st ar) in
/-- **The facts at the state after `update_timestamp`**: for the `CAP` register value, `SnDec`, `SnFlt` and `SnRun`. -/
def SnQ (H : Heap) (Cs OS U Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (blk : Bool)
    (s : S) (a : A) : Prop :=
  ∀ cptr, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr →
    SnDec st H Cs OS U Ac s cptr ∧ (blk = true → SnFlt st H Cs OS Ac s) ∧ SnRun st ar H Cs OS Ac extra slot blk s a cptr

variable (st ar) in
/-- **The entry's per-run premise**: the register read, the `FAULT_IP` write, the flag clear, then at the state after `update_timestamp`
the budget suffices and `SnQ` holds. -/
def SnPre (H : Heap) (Cs OS U Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (blk : Bool)
    (s : S) (a : A) : Prop :=
  obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
    obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
      obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
        sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
          SnQ st ar H Cs OS U Ac extra slot blk s2 a2 ⦄ ⦄ ⦄ ⦄

set_option maxHeartbeats 2000000 in
/-- **`handle_invocation` and `after_invocation` map a chain state with `DelIn` to one** (module docstring). -/
theorem syscall.sendBody.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (cptr : U64) (blk : Bool)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hDec : SnDec st H Cs OS U Ac s cptr) (hFlt : blk = true → SnFlt st H Cs OS Ac s)
    (hpre : SnRun st ar H Cs OS Ac extra slot blk s a cptr) :
    (do
      let (r, s1, a1) ← syscall.handle_invocation st ar s a false blk false false cptr
      let (_, s2, a2) ← syscall.after_invocation st ar s1 a1 r
      ok (s2, a2)) ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  refine WP.spec_bind (WP.spec_and (syscall.handle_invocation.send.chainD hA a cptr blk D hDec hFlt) hpre) ?_
  rintro ⟨r, s1, a1⟩ h
  obtain ⟨⟨Ub1, hs1, D1⟩, Pz1, hmc, hq⟩ := h
  try dsimp only
  refine WP.spec_bind (WP.spec_and (syscall.after_invocation.chainD hA a1 r D1 Pz1 hmc) hq) ?_
  rintro ⟨b, s2, a2⟩ ⟨⟨Ub2, hs2, D2⟩, hr⟩
  exact (WP.spec_ok _).2 ⟨Ub2, fun x hx => hs1 (hs2 hx), D2, hr⟩

set_option maxHeartbeats 1000000 in
/-- **The dispatch of the `Send` / `NBSend` arms maps a chain state with `DelIn` to one** (module docstring). -/
theorem syscall.dispatch_syscall.send.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hQ : SnQ st ar H Cs OS U Ac extra slot blk s a) :
    syscall.dispatch_syscall st ar s a number ⦃ s3 a3 => ∃ Ub3, Ub3 ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub3 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ := by
  unfold syscall.dispatch_syscall
  step with sched.cur_thread.spec as ⟨t2, e2⟩
  have e2' : t2 = L.curW s := e2
  subst e2'
  refine WP.spec_bind (WP.spec_and (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total)
    (spec_eq' (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total))) fun cptr hc => ?_
  obtain ⟨-, ec, -⟩ := hc
  refine WP.spec_bind (Pₘ := fun _ => True) (P0.obj.Tcb.reg.p0 st _ s layout.reg.REPLY L.total) fun reply _ => ?_
  obtain ⟨h1, h2, h3⟩ := hQ cptr ec
  rcases hnum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [ite_true, if_true, ↓reduceIte]
    exact syscall.sendBody.chainD hA a cptr true D h1 h2 h3
  · simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend]
    exact syscall.sendBody.chainD hA a cptr false D h1 h2 h3

set_option maxHeartbeats 4000000 in
/-- **`syscall` (`fast = false`) on the `Send` / `NBSend` arms maps a chain state with `DelIn` to a chain state** (module docstring). -/
theorem syscall.syscall.send.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPre st ar H Cs OS U Ac extra slot blk s a) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  have hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    rcases hnum with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]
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
  refine WP.spec_bind (syscall.budget_ok.chainD (Q := fun s2 a2 => SnQ st ar H Cs OS U Ac extra slot blk s2 a2) hA a D1 hrest) ?_
  rintro ⟨b, s2, a2⟩ ⟨hb, Ub2, hs2, D2, hQ⟩
  subst hb
  have hd := syscall.dispatch_syscall.send.chainD hA a2 hnum D2 hQ
  simp only [ite_true, if_true, ↓reduceIte, Bool.false_eq_true, if_false]
  refine WP.spec_bind hd ?_
  rintro ⟨s3, a3⟩ ⟨Ub3, hs3, D3, hRV3⟩
  refine WP.spec_bind (syscall.finish.chain hA a3 D3 hRV3) ?_
  rintro ⟨s', a'⟩ hr
  simp only [WP.uncurry'_pair] at hr
  obtain ⟨Ac', Ub', hs, c⟩ := hr
  exact (WP.spec_ok _).2 ⟨Ac', Ub', fun x hx => hs1 (hs2 (hs3 (hs hx))), c⟩

set_option maxHeartbeats 2000000 in
/-- **The `Send`-class `syscall`'s `S1aStepEnt`** (`S1aStepEnt.ofChain` on `syscall.syscall.send.chain`; [S] the run keeps `ksb`). -/
theorem syscall.syscall.send.ent (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPre st ar H Cs OS U Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.syscall st ar s a number false ⦃ _ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.syscall.send.chain hA a hnum D Pz hpre) hksb) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

end Fl4ProofsA64.P1.W7.R.ST
