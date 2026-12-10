/-
P1 (aarch64, A64-P1 Wave-24 slot 4, part 1): **the per-run facts `SnRun` / `CaRun` of one arm, Notification signal, at any chain state**.

* **`syscall.handle_invocation.err_preempted`** (generic, every arm and shape): `handle_invocation` returns `Err` only with `Preempted`.
* **`NtfnArm`**: the lookups of the invocation succeed and give a Notification cap with the send right.
* **`LkDec`**: what the arm needs of a decode premise: for these lookups, `DecPre` and the looked-up `SysPlace`.
* **`syscall.handle_invocation.ntfn.run`**: on that arm, at a chain state, every shape (`is_call`, `blocking`, …) returns `Ok ()`, posts `SysPlace`
  (any `extra` / `slot` that holds at the start) and `RunVcpuInv`. [J] `RunVcpuInv` and the caller's not being in `TS_RUNNING_VM` are the
  fields `rv` / `nvm` of `DecPre`.
* **`NtfnArm.snRun`**, **`NtfnArm.caRun`**: so `SnRun` / `CaRun` hold on that arm.
Only the Notification signal arm; the other arms keep their per-run facts. Named premises: [P] `P0.ArchTotal`. No new [S]/[J]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aSnDecMin2
import Fl4ProofsA64.P1.S1aReplyEmptyKeep

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

/-! ## `handle_invocation` returns `Err` only when preempted -/

/-- Every successful value of `m` satisfies `P` (no totality claim). -/
private def OkP {α : Type _} (m : Result α) (P : α → Prop) : Prop := ∀ x, m = ok x → P x

private theorem OkP.bind {α β : Type _} {m : Result α} {f : α → Result β} {P : β → Prop} (h : ∀ y, OkP (f y) P) :
    OkP (m >>= f) P := fun x e => by
  obtain ⟨y, -, e2⟩ := bind_eq_ok e
  exact h y x e2

private theorem OkP.pure {α : Type _} {x : α} {P : α → Prop} (h : P x) : OkP (ok x) P := fun y e => by
  cases ok_inj_ff e; exact h

/-- **`handle_invocation` returns `Err` only with `Preempted`** (module docstring). -/
theorem syscall.handle_invocation.err_preempted {S₀ A₀ : Type} {st₀ : machine.Store S₀} {ar₀ : machine.Arch A₀} {s s' : S₀} {a a' : A₀}
    {call blk don fp : Bool} {cptr : U64} {e : error.Exc}
    (h : syscall.handle_invocation st₀ ar₀ s a call blk don fp cptr = ok (core.result.Result.Err e, s', a')) :
    e = error.Exc.Preempted := by
  have key : OkP (syscall.handle_invocation st₀ ar₀ s a call blk don fp cptr)
      (fun x => ∀ e, x.1 = core.result.Result.Err e → e = error.Exc.Preempted) := by
    unfold syscall.handle_invocation
    refine OkP.bind fun t => OkP.bind fun info => OkP.bind fun r => ?_
    cases r with
    | Ok r1 =>
      refine OkP.bind fun cap => OkP.bind fun buf => OkP.bind fun r2 => ?_
      cases r2 with
      | Ok ex =>
        refine OkP.bind fun length => OkP.bind fun ⟨r3, s1, a1⟩ => ?_
        cases r3 with
        | Ok u =>
          refine OkP.bind fun i => ?_
          split
          · refine OkP.bind fun s2 => OkP.bind fun s3 => OkP.pure fun _ h => by cases h
          · exact OkP.pure fun _ h => by cases h
        | Err e1 =>
          cases e1 with
          | Preempted => exact OkP.pure fun _ h => by cases h; rfl
          | Fault _ => exact OkP.pure fun _ h => by cases h
          | Lookup _ => exact OkP.pure fun _ h => by cases h
          | Sys e2 =>
            split
            · exact OkP.bind fun s2 => OkP.pure fun _ h => by cases h
            · exact OkP.pure fun _ h => by cases h
      | Err f =>
        dsimp only
        split
        · exact OkP.bind fun ⟨_, _⟩ => OkP.pure fun _ h => by cases h
        · exact OkP.pure fun _ h => by cases h
    | Err lf =>
      dsimp only
      split
      · exact OkP.bind fun ⟨_, _⟩ => OkP.pure fun _ h => by cases h
      · exact OkP.pure fun _ h => by cases h
  exact key _ h e rfl

/-! ## The Notification signal arm -/

variable (st) in
/-- **The arm**: the invocation's lookups succeed and give a Notification cap with the send right. -/
def NtfnArm (s : S) (cptr : U64) : Prop :=
  ∃ r1 nn b rv buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) ∧
    obj.Slot.cap st r1.slot s = ok (.Notification nn b true rv) ∧ msg.msg_info st s (L.curW s) = ok info ∧
    msg.lookup_ipc_buffer st s false (L.curW s) = ok buf ∧
    ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e)

variable (st) in
/-- **What the arm needs of a decode premise**: for the lookups, `DecPre` and the looked-up `SysPlace`. -/
def LkDec (H : Heap) (Cs OS U Ac : Set U64) (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
    obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
    msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
    ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
    DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap e ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot

/-- `reply_success_empty` keeps every thread's `STATE` and `RUN_VCPU` words. -/
theorem msg.reply_success_empty.rvSt {s : S} {t : U64} (hT : TcbPlaced H.tcbs) (ht : t ∈ H.tcbs) :
    msg.reply_success_empty st s t ⦃ s' => RvSt st H.tcbs s s' ⦄ := by
  have W : ∀ (s : S) (r v : U64), r.val < 384 → obj.Tcb.set_reg st t s r v ⦃ s' => RvSt st H.tcbs s s' ⦄ :=
    fun s r v hr => WP.spec_mono (obj.Tcb.set_reg.wrS s t r v (hT t ht) hr) fun _ ⟨K, hK, e⟩ => by
      subst e; exact RvSt.wr_field hT ht (by omega) (by omega) (by omega) (by omega)
  unfold msg.reply_success_empty
  refine WP.spec_bind (W s _ 0#u64 (by simp [layout.reg.BADGE, layout.reg.X0])) fun s1 h1 => ?_
  refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
  unfold msg.set_msg_info
  refine WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ => ?_
  exact WP.spec_mono (W s1 _ w (by simp [layout.reg.MSG_INFO, layout.reg.X1])) fun _ h2 => h1.trans h2

set_option maxHeartbeats 4000000 in
/-- **`handle_invocation` on the Notification signal arm, any shape** (module docstring). -/
theorem syscall.handle_invocation.ntfn.run (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64) (call blk don fp : Bool)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hDec : LkDec st H Cs OS U Ac s cptr) (harm : NtfnArm st s cptr) :
    syscall.handle_invocation st ar s a call blk don fp cptr ⦃ r s1 _ => r = core.result.Result.Ok () ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄ := by
  obtain ⟨r1, nn, b, rv, buf, info, e, hlk, hcap, hinfo, hbuf, hex⟩ := harm
  obtain ⟨Dp, Pp'⟩ := hDec r1 _ buf info e hlk hcap hinfo hbuf hex
  have hct : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  unfold syscall.handle_invocation
  rw [cur_thread_ok, bind_ok, hinfo, bind_ok, hlk, bind_ok]
  dsimp only
  rw [hcap, bind_ok, hbuf, bind_ok, hex, bind_ok]
  dsimp only
  refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun length _ => ?_
  · split <;> (try split) <;> exact (WP.spec_ok _).2 trivial
  have dec : syscall.decode_invocation st ar s a info.label length r1.slot (.Notification nn b true rv) blk call don fp
      buf e ⦃ r s1 _ => r = core.result.Result.Ok () ∧ RunVcpuInv st H.tcbs s1 ⦄ := by
    obtain ⟨hn, hH⟩ := Dp.cap.1.2.1 nn b true rv rfl
    unfold syscall.decode_invocation
    rw [cur_thread_ok, bind_ok]
    dsimp only
    rw [ite_eq_left rfl]
    refine WP.spec_bind (sched.set_thread_state.restart_blk (Es := ∅) s _ Dp.bxi.blk hct (runnable_ok Dp.run).1
      (runnable_ok Dp.run).2) ?_
    rintro s1 ⟨h1, -, -, kt1⟩
    refine WP.spec_bind (notification.send_signal.rvi hA s1 a nn b h1 hn hH
      (Dp.rv.restart kt1 (Dp.rv.zero hct Dp.nvm))) ?_
    rintro ⟨s2, a2⟩ h2
    simp only [WP.uncurry'_pair] at h2 ⊢
    exact (WP.spec_ok _).2 ⟨rfl, h2⟩
  have arm := syscall.decode_invocation.ntfn_armV hA D.I Dp Pp' D.ch.sys D.ch.sym D.ch.hks hcap a info.label length
    blk call don fp buf
  refine WP.spec_bind (WP.spec_and dec arm) ?_
  rintro ⟨r3, s1, a1⟩ ⟨hd, ha⟩
  simp only [WP.uncurry'_pair] at hd ha ⊢
  obtain ⟨rfl, hRV⟩ := hd
  obtain ⟨⟨-, -, -, hOS⟩, hb, -, -, hvk, -⟩ := ha
  have P1 : SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot := Pz.keepO hOS hvk.ksb
  have hct1 : L.curW s ∈ H.tcbs := hct
  have tail : ∀ s2 : S, BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot → RunVcpuInv st H.tcbs s2 →
      L.mem s2 (stA (L.curW s)) = sched.TS_RESTART →
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING ⦃ s3 =>
        SysPlace st H Cs H.frame H.replies H.ntfns OS s3 extra slot ∧ RunVcpuInv st H.tcbs s3 ⦄ := by
    intro s2 h2 P2 R2 e2
    have hz : L.mem s2 (runVcpuA (L.curW s)) = 0#u64 := R2.zero hct1 (by rw [e2]; simp [sched.TS_RESTART, sched.TS_RUNNING_VM])
    obtain ⟨⟨Q, Rq, q⟩, -, hX, -, hSg⟩ := h2
    exact WP.spec_mono (WP.spec_and (sched.set_thread_state.sysPlace q P2 hct1 sched.TS_RUNNING)
      (sched.set_thread_state.rvi s2 _ _ Q Rq q hct1 hX.1 hSg.sub R2 (Or.inr hz))) fun _ h => ⟨h.1, h.2.2⟩
  try dsimp only
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  by_cases hr : i = sched.TS_RESTART
  · rw [ite_eq_left hr]
    have hsr : L.mem s1 (stA (L.curW s)) = sched.TS_RESTART := by rw [← ei]; exact hr
    refine WP.spec_bind (Pₘ := fun s2 => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ RunVcpuInv st H.tcbs s2 ∧
      L.mem s2 (stA (L.curW s)) = sched.TS_RESTART) ?_ fun s2 h2 => ?_
    · split
      · have hT := hb.1.choose_spec.choose_spec.tcbs
        exact WP.spec_mono (WP.spec_and (msg.reply_success_empty.sysPlace hb P1 hct)
          (msg.reply_success_empty.rvSt hT hct)) fun _ h =>
            ⟨h.1.1, h.1.2.1, hRV.rvSt h.2, h.1.2.2.2.trans hsr⟩
      · exact (WP.spec_ok _).2 ⟨hb, P1, hRV, hsr⟩
    · refine WP.spec_bind (tail s2 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2) fun s3 h3 => ?_
      exact (WP.spec_ok _).2 ⟨rfl, h3⟩
  · rw [ite_eq_right hr]
    exact (WP.spec_ok _).2 ⟨rfl, P1, hRV⟩

/-- **`SnRun` holds on the Notification signal arm**. -/
theorem NtfnArm.snRun (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} {blk : Bool}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hDec : LkDec st H Cs OS U Ac s cptr) (harm : NtfnArm st s cptr) :
    SnRun st ar H Cs OS Ac extra slot blk s a cptr := by
  refine WP.spec_mono (syscall.handle_invocation.ntfn.run hA a cptr false blk false false D Pz hDec harm) ?_
  rintro ⟨r, s1, a1⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨rfl, P, R⟩ := h
  exact ⟨P, fun e he => by simp at he, (WP.spec_ok _).2 R⟩

/-- **`CaRun` holds on the Notification signal arm**. -/
theorem NtfnArm.caRun (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hDec : LkDec st H Cs OS U Ac s cptr) (harm : NtfnArm st s cptr) :
    CaRun st ar H Cs OS Ac extra slot s a cptr := by
  refine WP.spec_mono (syscall.handle_invocation.ntfn.run hA a cptr true true true false D Pz hDec harm) ?_
  rintro ⟨r, s1, a1⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨rfl, P, R⟩ := h
  exact ⟨P, fun e he => by simp at he, (WP.spec_ok _).2 R⟩

end Fl4ProofsA64.P1.W7.R.ST
