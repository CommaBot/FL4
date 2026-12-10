import Fl4ProofsA64.P1.S1aActYield
import Fl4ProofsA64.P1.S1aEntryR

/-!
P1 (aarch64, A64-P1 Wave-28 slot 1): **`SchedAct` through `handle_invocation`** (the glue of the invocation entries).

* **`syscall.handle_invocation.schedAct`**: the walk of `handle_invocation.gen.chainW` carrying `SchedAct`. The lookups only read;
  `decode_invocation` is the per-arm hook `InvDec` (shaped like `gen.chainDK`'s `hdec`); the tail is `reply_success_empty` of a call
  (two register writes) and `set_thread_state RUNNING`. The result is `Ok`.
* **`InvDec`**: the hook: the decode ends in the chain, keeps `SchedAct`, does not return `Preempted`, and, in the call shape, the
  `reply_error` of a returned syscall error keeps `SchedAct` (vacuous for an arm that returns `Ok`).
* **`syscall.dispatch_syscall.sendGen.schedAct`** (`Send` / `NBSend`) and **`.callGen.schedAct`** (`SysCall`).
* A blocking invocation whose lookup fails runs `handle_fault`, which has no `SchedAct` lemma yet: the walk takes `InvLk` (the lookups
  succeed) when `blk = true`. A non-blocking one writes nothing there.

No `[S]`; no premise beyond the hooks. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

variable (st) in
/-- **The lookups of an invocation succeed.** -/
def InvLk (s : S) (cptr : U64) : Prop :=
  ∃ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) ∧
    obj.Slot.cap st r1.slot s = ok cap ∧ msg.msg_info st s (L.curW s) = ok info ∧
    msg.lookup_ipc_buffer st s false (L.curW s) = ok buf ∧
    ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e)

variable (st ar) in
/-- **The per-arm decode hook** (module docstring). -/
def InvDec (H : Heap) (Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt : Set U64) (Lv Re bits KLv : U64 → Nat) (n : U64) (ia ie : Nat)
    (Ac : Set U64) (K : capability.Cap → Prop) (Ty : S → Prop) (s : S) (a : A) (cptr : U64) (call blk don fp : Bool) : Prop :=
  ∀ r1 cap buf info e length, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
    obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
    msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
    ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
    syscall.decode_invocation st ar s a info.label length r1.slot cap blk call don fp buf e ⦃ r s1 _ =>
      S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s s1 ∧ SchedAct st s1 ∧
      r ≠ core.result.Result.Err error.Exc.Preempted ∧
      (call = true → ∀ e2, r = core.result.Result.Err (error.Exc.Sys e2) →
        syscall.reply_error st s1 (L.curW s) e2 ⦃ s2 => SchedAct st s2 ⦄) ⦄

local notation "ID" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  InvDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp

/-- `reply_success_empty` keeps `SchedAct` (two register writes). -/
theorem msg.reply_success_empty.schedAct {s : S} {t : U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (q : SchedQueuesInv st H.tcbs Cs H.omega H s Q R) (ht : t ∈ H.tcbs) (hs : SchedAct st s) :
    msg.reply_success_empty st s t ⦃ s' => SchedAct st s' ⦄ := by
  unfold msg.reply_success_empty
  refine WP.spec_bind (reg_yw (Ω := H.omega) (v := 0#u64) q.tcbs ht (by simp [layout.reg.BADGE, layout.reg.X0]))
    fun s1 w1 => ?_
  refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
  unfold msg.set_msg_info
  refine WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ => ?_
  exact WP.spec_mono (reg_yw (Ω := H.omega) q.tcbs ht (by simp [layout.reg.MSG_INFO, layout.reg.X1])) fun s2 w2 =>
    (SchedAct.yw q hs (yw_trans w1 w2)).1

set_option maxHeartbeats 8000000 in
/-- **`handle_invocation` keeps `SchedAct`** over any decode hook (module docstring). -/
theorem syscall.handle_invocation.schedAct {s : S} (a : A) (cptr : U64) (call blk don fp : Bool) (D : CD Ub s)
    (hLk : blk = true → InvLk st s cptr) (hs : SchedAct st s) (hdec : ID Ub s a cptr call blk don fp) :
    syscall.handle_invocation st ar s a call blk don fp cptr ⦃ r s' _ =>
      r = core.result.Result.Ok () ∧ SchedAct st s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hct0 : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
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
      refine WP.spec_bind (hdec r1 cap buf info e length er ec ei eb er2) ?_
      rintro ⟨r3, s1, a1⟩ hh
      simp only [WP.uncurry'_pair] at hh
      obtain ⟨⟨Ub1, hs1, D1, k1⟩, hsa1, hnp, herr⟩ := hh
      rcases r3 with u | e1
      · try dsimp only
        step with obj.Tcb.state.spec as ⟨i6, ei6⟩
        by_cases hr : i6 = sched.TS_RESTART
        · rw [if_pos hr]
          cases call
          · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
            have q1 := D1.ch.blk.1.choose_spec.choose_spec
            refine WP.spec_bind (sched.set_thread_state.schedAct s1 _ sched.TS_RUNNING q1 hct0 hsa1) fun s3 h3 => ?_
            exact (WP.spec_ok _).2 ⟨rfl, h3⟩
          · simp only [↓reduceIte]
            have q1 := D1.ch.blk.1.choose_spec.choose_spec
            refine WP.spec_bind (WP.spec_and (msg.reply_success_empty.rpwv (L.curW s) D1.I D1.ch.sys D1.ch.sym D1.ch.blk
              D1.ch.hc0 hct0) (msg.reply_success_empty.schedAct q1 hct0 hsa1)) ?_
            rintro s2 ⟨⟨P2, -⟩, hsa2⟩
            obtain ⟨Ub2, -, D2, -⟩ := D1.ofRpPIK P2
            have q2 := D2.ch.blk.1.choose_spec.choose_spec
            refine WP.spec_bind (sched.set_thread_state.schedAct s2 _ sched.TS_RUNNING q2 hct0 hsa2) fun s3 h3 => ?_
            exact (WP.spec_ok _).2 ⟨rfl, h3⟩
        · rw [if_neg hr]
          exact (WP.spec_ok _).2 ⟨rfl, hsa1⟩
      · cases e1 with
        | Fault f1 => exact (WP.spec_ok _).2 ⟨rfl, hsa1⟩
        | Lookup l1 => exact (WP.spec_ok _).2 ⟨rfl, hsa1⟩
        | Preempted => exact absurd rfl hnp
        | Sys e2 =>
          cases call
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact (WP.spec_ok _).2 ⟨rfl, hsa1⟩
          · simp only [↓reduceIte]
            refine WP.spec_bind (herr rfl e2 rfl) fun s2 h2 => ?_
            exact (WP.spec_ok _).2 ⟨rfl, h2⟩
    · try dsimp only
      by_cases hb : blk = true
      · obtain ⟨r1', cap', buf', info', e'', h1, -, h3, h4, h5⟩ := hLk hb
        rw [ei] at h3
        cases ok_inj_ff h3
        rw [eb] at h4
        cases ok_inj_ff h4
        rw [er2] at h5
        cases ok_inj_ff h5
      · rw [if_neg hb]; exact (WP.spec_ok _).2 ⟨rfl, hs⟩
  · try dsimp only
    by_cases hb : blk = true
    · obtain ⟨r1', cap', buf', info', e'', h1, -⟩ := hLk hb
      rw [er] at h1
      cases ok_inj_ff h1
    · rw [if_neg hb]; exact (WP.spec_ok _).2 ⟨rfl, hs⟩

/-- `handle_invocation` then `after_invocation`: the result is `Ok`, so the second does nothing. -/
theorem syscall.invBody.gen.schedAct {s : S} (a : A) (cptr : U64) (call blk don fp : Bool) (D : CD Ub s)
    (hLk : blk = true → InvLk st s cptr) (hs : SchedAct st s) (hdec : ID Ub s a cptr call blk don fp) :
    (do
      let (r, s1, a1) ← syscall.handle_invocation st ar s a call blk don fp cptr
      let (_, s2, a2) ← syscall.after_invocation st ar s1 a1 r
      ok (s2, a2)) ⦃ s' _ => SchedAct st s' ⦄ := by
  refine WP.spec_bind (syscall.handle_invocation.schedAct a cptr call blk don fp D hLk hs hdec) ?_
  rintro ⟨r, s1, a1⟩ h
  simp only [WP.uncurry'_pair] at h
  obtain ⟨rfl, h⟩ := h
  have e : syscall.after_invocation st ar s1 a1 (core.result.Result.Ok ()) = ok (true, s1, a1) := rfl
  show (syscall.after_invocation st ar s1 a1 (core.result.Result.Ok ()) >>= fun x => ok (x.2.1, x.2.2)) ⦃ s' _ =>
    SchedAct st s' ⦄
  rw [e]
  refine WP.spec_bind (Pₘ := fun x => x = (true, s1, a1)) ((WP.spec_ok _).2 rfl) ?_
  rintro x rfl
  exact (WP.spec_ok _).2 h

set_option maxHeartbeats 2000000 in
/-- **`Send` / `NBSend` keep `SchedAct`** over any decode hook. -/
theorem syscall.dispatch_syscall.sendGen.schedAct {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (hs : SchedAct st s)
    (hQ : ∀ cptr, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr →
      (blk = true → InvLk st s cptr) ∧ ID Ub s a cptr false blk false false) :
    syscall.dispatch_syscall st ar s a number ⦃ s3 _ => SchedAct st s3 ⦄ := by
  unfold syscall.dispatch_syscall
  step with sched.cur_thread.spec as ⟨t2, e2⟩
  have e2' : t2 = L.curW s := e2
  subst e2'
  refine WP.spec_bind (spec_eq' (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total)) fun cptr hc => ?_
  obtain ⟨ec, -⟩ := hc
  refine WP.spec_bind (Pₘ := fun _ => True) (P0.obj.Tcb.reg.p0 st _ s layout.reg.REPLY L.total) fun reply _ => ?_
  obtain ⟨h1, h2⟩ := hQ cptr ec
  rcases hnum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [ite_true, if_true, ↓reduceIte]
    exact syscall.invBody.gen.schedAct a cptr false true false false D h1 hs h2
  · simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend]
    exact syscall.invBody.gen.schedAct a cptr false false false false D h1 hs h2

set_option maxHeartbeats 2000000 in
/-- **`SysCall` keeps `SchedAct`** over any decode hook. -/
theorem syscall.dispatch_syscall.callGen.schedAct {s : S} (a : A) (D : CD Ub s) (hs : SchedAct st s)
    (hQ : ∀ cptr, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr →
      InvLk st s cptr ∧ ID Ub s a cptr true true true false) :
    syscall.dispatch_syscall st ar s a fl4_abi.syscall.SysCall ⦃ s3 _ => SchedAct st s3 ⦄ := by
  unfold syscall.dispatch_syscall
  step with sched.cur_thread.spec as ⟨t2, e2⟩
  have e2' : t2 = L.curW s := e2
  subst e2'
  refine WP.spec_bind (spec_eq' (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total)) fun cptr hc => ?_
  obtain ⟨ec, -⟩ := hc
  refine WP.spec_bind (Pₘ := fun _ => True) (P0.obj.Tcb.reg.p0 st _ s layout.reg.REPLY L.total) fun reply _ => ?_
  obtain ⟨h1, h2⟩ := hQ cptr ec
  simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall]
  exact syscall.invBody.gen.schedAct a cptr true true true false D (fun _ => h1) hs h2

end Fl4ProofsA64.P1.W7.R.ST
