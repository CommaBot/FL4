/-
P1 (aarch64, A64-P1 entry composition, Wave 15 slot 5, T5b): **`handle_invocation` and `syscall.syscall` (`fast = false`) on the `SysCall` arm**, `.chain` and `.ent`
(the sibling of S1aEntrySysSendA; with S1aEntrySysSendA and S1aEntrySysReplyRecvA / SysRecvA / SysYieldA / SysUnkA the last legal call number).

* **`syscall.handle_invocation.call.chainD`**: `handle_invocation st ar s a true true true false cptr`: S1aCSendVC's walk (the covered arms by `decode_invocation.sendArm`,
  a blocking lookup failure by `handle_fault.chainD`) with `reply_error` (S1aCCallV's `.rpwv`) on `Err (Sys _)` and `reply_success_empty` before `running.chainD`.
* **`syscall.callBody.chainD`**, **`syscall.dispatch_syscall.call.chainD`**, **`syscall.syscall.call.chain`** / **`.ent`** as S1aEntrySysSendA.

Scope: as S1aEntrySysSendA: [S] `SnDec` covers a Notification cap, `DecNop` and `DecArmRej` only (the `Endpoint`-send arm and the real decode arms are Wave 16);
per-run `CaPre` (no witness at `BootW1.w1`); `.ent` additionally [S] `hksb`. No new [W]; no free `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aEntrySysRecvA
import Fl4ProofsA64.P1.S1aEntryAfterInvA
import Fl4ProofsA64.P1.S1aCCallV

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 8000000 in
/-- **`handle_invocation` of the `SysCall` shape maps a chain state with `DelIn` to one** (module docstring). -/
theorem syscall.handle_invocation.call.chainD (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hDec : SnDec st H Cs OS U Ac s cptr) (hFlt : SnFlt st H Cs OS Ac s) :
    syscall.handle_invocation st ar s a true true true false cptr ⦃ _ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hct0 : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  have F : ∀ f : error.Fault, (do
        let (s1, a1) ← faults.handle_fault st ar s a (L.curW s) f
        ok (core.result.Result.Ok (), s1, a1) : Result (core.result.Result Unit error.Exc × S × A))
      ⦃ _ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
    intro f
    obtain ⟨ex, sl, Pz, hc, hrun, hRV⟩ := hFlt
    refine WP.spec_bind (faults.handle_fault.chainD hA a (L.curW s) f D Pz hc hrun hRV) ?_
    rintro ⟨s1, a1⟩ h
    simp only [WP.uncurry'_pair] at h
    exact (WP.spec_ok _).2 h
  unfold syscall.handle_invocation
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e' : ct = L.curW s := ect
  subst e'
  refine WP.spec_bind (spec_eq' (P0.msg.msg_info.p0 st s (L.curW s) hS)) fun info hei => ?_
  obtain ⟨ei, -⟩ := hei
  refine WP.spec_bind (spec_eq' (P0.cspace.lookup_slot.p0 st s (L.curW s) cptr hS)) fun r her => ?_
  obtain ⟨er, -⟩ := her
  rcases r with r1 | lf
  · dsimp only
    refine WP.spec_bind (spec_eq' (P0.obj.Slot.cap.p0 st r1.slot s hS)) fun cap hec => ?_
    obtain ⟨ec, -⟩ := hec
    refine WP.spec_bind (spec_eq' (P0.msg.lookup_ipc_buffer.p0 st s false (L.curW s) hS)) fun buf heb => ?_
    obtain ⟨eb, -⟩ := heb
    refine WP.spec_bind (spec_eq' (P0.ipc.lookup_extra_caps.p0 st s (L.curW s) buf info hS)) fun r2 her2 => ?_
    obtain ⟨er2, -⟩ := her2
    rcases r2 with e | f
    · dsimp only
      refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun length _ => ?_
      · split <;> (try split) <;> exact (WP.spec_ok _).2 trivial
      obtain ⟨hsn, Dp, Pp'⟩ := hDec r1 cap buf info e er ec ei eb er2
      refine WP.spec_bind (Pₘ := fun r : core.result.Result Unit error.Exc × S × A => ArmNPost st H Cs OS Vc ia ie Ac s r.2.1)
        (WP.spec_mono (syscall.decode_invocation.sendArm hA D.I Dp Pp' D.ch.sys D.ch.sym ec D.ch.hks a hsn length
          true true true false buf) fun r h => by obtain ⟨_, _, _⟩ := r; exact h) ?_
      rintro ⟨r3, s1, a1⟩ hh
      simp only at hh
      obtain ⟨Ub1, hs1, D1⟩ := D.ofArmN hh
      rcases r3 with u | e1
      · try dsimp only
        step with obj.Tcb.state.spec as ⟨i6, ei6⟩
        by_cases hr : i6 = sched.TS_RESTART
        · rw [if_pos hr]
          simp only [↓reduceIte]
          have hsr : L.mem s1 (stA (L.curW s)) = sched.TS_RESTART := by rw [← ei6]; exact hr
          refine WP.spec_bind (msg.reply_success_empty.rpwv (L.curW s) D1.I D1.ch.sys D1.ch.sym D1.ch.blk D1.ch.hc0 hct0) ?_
          rintro s2 ⟨P2, e2⟩
          obtain ⟨Ub2, hs2, D2⟩ := D1.ofRpPI P2
          refine WP.spec_bind (sched.set_thread_state.running.chainD D2 hct0 (e2.trans hsr)) fun s3 h3 => ?_
          obtain ⟨Ub3, hs3, D3⟩ := h3
          exact (WP.spec_ok _).2 ⟨Ub3, fun x hx => hs1 (hs2 (hs3 hx)), D3⟩
        · rw [if_neg hr]
          exact (WP.spec_ok _).2 ⟨Ub1, hs1, D1⟩
      · cases e1 with
        | Fault f1 => exact (WP.spec_ok _).2 ⟨Ub1, hs1, D1⟩
        | Lookup l1 => exact (WP.spec_ok _).2 ⟨Ub1, hs1, D1⟩
        | Preempted => exact (WP.spec_ok _).2 ⟨Ub1, hs1, D1⟩
        | Sys e2 =>
          simp only [↓reduceIte]
          refine WP.spec_bind (syscall.reply_error.rpwv (L.curW s) e2 D1.I D1.ch.sys D1.ch.sym D1.ch.blk D1.ch.hc0 D1.ch.hks hct0) ?_
          intro s2 P2
          obtain ⟨Ub2, hs2, D2⟩ := D1.ofRpPI P2
          exact (WP.spec_ok _).2 ⟨Ub2, fun x hx => hs1 (hs2 hx), D2⟩
    · simp only [↓reduceIte]; exact F _
  · simp only [↓reduceIte]; exact F _

variable (st ar) in
/-- **The per-run facts after the invocation** (as S1aEntrySysSendA's `SnRun`, for the `SysCall` shape). -/
def CaRun (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64)
    (s : S) (a : A) (cptr : U64) : Prop :=
  syscall.handle_invocation st ar s a true true true false cptr ⦃ r s1 a1 =>
    SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
    (∀ e, r = core.result.Result.Err e → McsPre st ar H Ac s1 a1 ∧
      syscall.mcs_preemption_point st ar s1 a1 ⦃ s1' a1' => ar.take_pending_irq a1' ⦃ irq a2 =>
        (irq != syscall.NO_IRQ) = true →
          SysPlace st H Cs H.frame H.replies H.ntfns OS s1' extra slot ∧ RunVcpuInv st H.tcbs s1' ⦄ ⦄) ∧
    syscall.after_invocation st ar s1 a1 r ⦃ _ s2 _ => RunVcpuInv st H.tcbs s2 ⦄ ⦄

variable (st ar) in
/-- **The facts at the state after `update_timestamp`**: for the `CAP` register value, `SnDec`, `SnFlt` and `CaRun`. -/
def CaQ (H : Heap) (Cs OS U Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (s : S) (a : A) : Prop :=
  ∀ cptr, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr →
    SnDec st H Cs OS U Ac s cptr ∧ SnFlt st H Cs OS Ac s ∧ CaRun st ar H Cs OS Ac extra slot s a cptr

variable (st ar) in
/-- **The entry's per-run premise** (as `SnPre`). -/
def CaPre (H : Heap) (Cs OS U Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (s : S) (a : A) : Prop :=
  obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
    obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
      obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
        sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ CaQ st ar H Cs OS U Ac extra slot s2 a2 ⦄ ⦄ ⦄ ⦄

set_option maxHeartbeats 2000000 in
/-- **`handle_invocation` and `after_invocation` of the `SysCall` shape map a chain state with `DelIn` to one**. -/
theorem syscall.callBody.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (cptr : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hDec : SnDec st H Cs OS U Ac s cptr) (hFlt : SnFlt st H Cs OS Ac s) (hpre : CaRun st ar H Cs OS Ac extra slot s a cptr) :
    (do
      let (r, s1, a1) ← syscall.handle_invocation st ar s a true true true false cptr
      let (_, s2, a2) ← syscall.after_invocation st ar s1 a1 r
      ok (s2, a2)) ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  refine WP.spec_bind (WP.spec_and (syscall.handle_invocation.call.chainD hA a cptr D hDec hFlt) hpre) ?_
  rintro ⟨r, s1, a1⟩ h
  obtain ⟨⟨Ub1, hs1, D1⟩, Pz1, hmc, hq⟩ := h
  try dsimp only
  refine WP.spec_bind (WP.spec_and (syscall.after_invocation.chainD hA a1 r D1 Pz1 hmc) hq) ?_
  rintro ⟨b, s2, a2⟩ ⟨⟨Ub2, hs2, D2⟩, hr⟩
  exact (WP.spec_ok _).2 ⟨Ub2, fun x hx => hs1 (hs2 hx), D2, hr⟩

set_option maxHeartbeats 1000000 in
/-- **The dispatch of `SysCall` maps a chain state with `DelIn` to one**. -/
theorem syscall.dispatch_syscall.call.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hQ : CaQ st ar H Cs OS U Ac extra slot s a) :
    syscall.dispatch_syscall st ar s a fl4_abi.syscall.SysCall ⦃ s3 a3 => ∃ Ub3, Ub3 ⊆ Ub ∧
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
  simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall]
  exact syscall.callBody.chainD hA a cptr D h1 h2 h3

set_option maxHeartbeats 4000000 in
/-- **`syscall` (`fast = false`) on `SysCall` maps a chain state with `DelIn` to a chain state**. -/
theorem syscall.syscall.call.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPre st ar H Cs OS U Ac extra slot s a) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  have hmm : ¬ fl4_abi.syscall.SysCall < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ fl4_abi.syscall.SysCall > fl4_abi.syscall.SYSCALL_MAX := by
    simp [fl4_abi.syscall.SysCall, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]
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
  refine WP.spec_bind (syscall.budget_ok.chainD (Q := fun s2 a2 => CaQ st ar H Cs OS U Ac extra slot s2 a2) hA a D1 hrest) ?_
  rintro ⟨b, s2, a2⟩ ⟨hb, Ub2, hs2, D2, hQ⟩
  subst hb
  have hd := syscall.dispatch_syscall.call.chainD hA a2 D2 hQ
  simp only [ite_true, if_true, ↓reduceIte, Bool.false_eq_true, if_false]
  refine WP.spec_bind hd ?_
  rintro ⟨s3, a3⟩ ⟨Ub3, hs3, D3, hRV3⟩
  refine WP.spec_bind (syscall.finish.chain hA a3 D3 hRV3) ?_
  rintro ⟨s', a'⟩ hr
  simp only [WP.uncurry'_pair] at hr
  obtain ⟨Ac', Ub', hs, c⟩ := hr
  exact (WP.spec_ok _).2 ⟨Ac', Ub', fun x hx => hs1 (hs2 (hs3 (hs hx))), c⟩

set_option maxHeartbeats 2000000 in
/-- **The `SysCall` `syscall`'s `S1aStepEnt`** (`S1aStepEnt.ofChain`; [S] the run keeps `ksb`). -/
theorem syscall.syscall.call.ent (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPre st ar H Cs OS U Ac extra slot s a) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.syscall.call.chain hA a D Pz hpre) hksb) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

end Fl4ProofsA64.P1.W7.R.ST
