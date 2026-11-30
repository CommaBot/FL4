/-
# P2 (localvm, line P2-LVM gen 4): **the work of an accepted VCPU state invocation: frame and guarded steps**

The work after `handle_vcpu_invocation_local`'s prefix is `vcpu.decode` then `vinvPost` (`P2/LvmInvProgSrc.lean`).
At the post-prefix state `X` (invoker `t = L.curW X`, its VCPU `v`):

* `interp_gd_inv`: a successful run on the checked store `gd st R P` keeps every invariant its allowed writes keep
  (the final state of the run satisfies it);
* `sched.schedule_tcb.guard_sch` / `sched.set_thread_state.guard_sch`: with the thread still schedulable after the
  `STATE` write, `schedule_tcb` writes nothing, so on a guarded store it needs only reads (no `SCHED_ACTION` write);
* `vinv_sch`: the invoker stays schedulable after a `RUNNING` / `RESTART` write at any state keeping its SC words;
* `vinvPost.guard`: `vinvPost` on a guarded store (the state read, `reply_success_empty`, `set_thread_state RUNNING`,
  `reply_error`);
* `decWR_err` … `decWMSR_err`, **`vcpu.decode_err`**: a decode that returns an error writes nothing (its state is the
  state after the own-core stall, i.e. `X`);
* `VinvD` / `VinvI`: the work's frame — `v`'s non-binding words (`VEW`), the invoker's registers (`RegW`), the
  receive buffer's words (`Bu`), and the invoker's `STATE`, holding `RUNNING` or `RESTART`;
* **`vinv_dec_frame`** / **`vinv_post_frame`**: the real decode and `vinvPost` stay in that frame (by
  `vcpu.decode.guardS` / `vinvPost.guard` on `gd st (fun _ => True) (VinvP …)`, the generated trees
  `R.vcpu.decode` / `R.vinvPost` and `interp_gd_inv`).
* gen 7: `vinvPost.guard` asks the reply buffer's words only for a `Sys` error (`hbuf`, the one arm that touches
  it); `vinv_postOk_state` (an `Ok` `vinvPost` from a frame state leaves the invoker `RUNNING`), used by
  `vinv_work_state`.

No named premises (hypotheses about the state and the store only).
-/
import Fl4Proofs.P2.AccessLvmDecodeR
import Fl4Proofs.P2.ProgGenLwTop
import Fl4Proofs.P2.FootTimerFireW
import Fl4Proofs.P2.FootTimerSet
import Fl4Proofs.P2.FootTimerIrqRS
import Fl4Proofs.P2.InvCMG
import Fl4Proofs.P2.InvCMBlk
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2.PathObl
open fl4_core Fl4Proofs.P1

section
variable {S A X : Type} {st : machine.Store S} {ar : machine.Arch A} {R : U64 → Prop} {P : S → U64 → U64 → Prop}

open Classical in
/-- **A run on `gd` keeps an invariant its allowed writes keep** (module docstring). -/
theorem interp_gd_inv {I : S → Prop} (hP : ∀ x q v x', I x → P x q v → st.write x q v = ok x' → I x')
    (p : SProg X) : ∀ (s : S) (a : A) (r : X × S × A), I s → interp (gd st R P) ar p s a = ok r → I r.2.1 := by
  induction p with
  | ret x => intro s a r hI h; simp only [interp] at h; obtain rfl := Result.ok_injective h; exact hI
  | err e => intro s a r _ h; exact absurd h fail_not_ok
  | wr q v k ih =>
    intro s a r hI h
    simp only [interp] at h
    obtain ⟨s', hv, hk⟩ := bok.mp h
    have hv' : (if P s q v then st.write s q v else fail .panic) = ok s' := hv
    by_cases hq : P s q v
    · rw [if_pos hq] at hv'; exact ih s' a r (hP s q v s' hI hq hv') hk
    · rw [if_neg hq] at hv'; exact absurd hv' fail_not_ok
  | zero q n k _ =>
    intro s a r _ h
    simp only [interp] at h
    obtain ⟨_, hv, _⟩ := bok.mp h
    exact absurd hv fail_not_ok
  | clr q n k _ =>
    intro s a r _ h
    simp only [interp] at h
    obtain ⟨_, hv, _⟩ := bok.mp h
    exact absurd hv fail_not_ok
  | arch op k ih =>
    intro s a r hI h
    simp only [interp] at h
    obtain ⟨⟨v, a'⟩, -, hk⟩ := bok.mp h
    exact ih v s a' r hI hk
  | rd _ k ih | rdp _ k ih | ksb k ih | cpu k ih | masks k ih =>
    intro s a r hI h
    simp only [interp] at h
    obtain ⟨v, -, hk⟩ := bok.mp h
    exact ih v s a r hI hk

end

end Fl4Proofs.P2.PathObl

namespace Fl4Proofs.P2
open fl4_core Fl4Proofs.P0.Consts Fl4Proofs.P1
open Fl4Proofs.P2.PathObl (Regs BufW bind_guard_congr gd WAll gd_write)

section g
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]

/-- `schedule_tcb` of a schedulable thread, guarded: reads only (module docstring). -/
theorem sched.schedule_tcb.guard_sch (s : S) (t : obj.Tcb) (hc : R (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD))
    (ha : R (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) (h1 : R (stA t)) (h2 : R (scA t))
    (h3 : L.mem s (scA t) ≠ 0#u64 → R (maxA (L.mem s (scA t)))) (h4 : R (inqA t))
    (hs : sched.is_schedulable st s t = ok true) :
    sched.schedule_tcb gS s t = sched.schedule_tcb st s t := by
  unfold sched.schedule_tcb
  rw [PathObl.sched.cur_thread.guard (gS := gS) s hc, PathObl.sched.action.guard (gS := gS) s ha,
    sched.is_schedulable.guardC s t h1 h2 h3 h4, hs]
  simp only [bind_ok, ↓reduceIte]

/-- `set_thread_state` keeping the thread schedulable, guarded (module docstring). -/
theorem sched.set_thread_state.guard_sch (s : S) (t : obj.Tcb) (x : U64)
    (hw : gS.write s (stA t) x = st.write s (stA t) x)
    (hc : R (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD)) (ha : R (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION))
    (h1 : R (stA t)) (h2 : R (scA t))
    (h3 : L.mem (L.wr s (stA t) x) (scA t) ≠ 0#u64 → R (maxA (L.mem (L.wr s (stA t) x) (scA t))))
    (h4 : R (inqA t)) (hs : sched.is_schedulable st (L.wr s (stA t) x) t = ok true) :
    sched.set_thread_state gS s t x = sched.set_thread_state st s t x := by
  unfold sched.set_thread_state
  have e : obj.Tcb.set_state gS t s x = obj.Tcb.set_state st t s x := by
    unfold obj.Tcb.set_state; simp only [lift, bind_ok]; exact hw
  rw [e, PathObl.set_state_ok' s t x]
  simp only [bind_ok]
  exact sched.schedule_tcb.guard_sch _ t (by rw [PathObl.nd_wr]; exact hc) (by rw [PathObl.nd_wr]; exact ha)
    h1 h2 h3 h4 hs

/-- **`vinvPost`, guarded** (module docstring). -/
theorem vinvPost.guard (s2 : S) {A : Type} (a2 : A) (t : obj.Tcb) (number : I64)
    (r1 : core.result.Result Unit error.Exc) (hst : R (stA t)) (hrw : Regs W t)
    (hsl : R (core.num.U64.wrapping_add t 3512#u64)) (hR0 : R (sbWordA t))
    (hR8 : R (core.num.U64.wrapping_add (sbWordA t) 8#u64))
    (hbuf : ∀ e, r1 = .Err (.Sys e) → ∀ buf, msg.lookup_ipc_buffer st s2 true t = ok buf → BufW W buf ∧ BufW R buf)
    (hS : L.mem s2 (stA t) = sched.TS_RESTART → ∀ Y, (Y = s2 ∨ msg.reply_success_empty st s2 t = ok Y) →
      sched.set_thread_state gS Y t sched.TS_RUNNING = sched.set_thread_state st Y t sched.TS_RUNNING) :
    PathObl.vinvPost gS s2 a2 t number r1 = PathObl.vinvPost st s2 a2 t number r1 := by
  unfold PathObl.vinvPost
  rcases r1 with _ | e1
  · simp only
    rw [PathObl.obj.Tcb.state.guard t s2 hst, PathObl.state_ok']
    simp only [bind_ok]
    split
    · rename_i hr
      split
      · rw [PathObl.msg.reply_success_empty.guard s2 t (hrw _ (by simp [layout.reg.BADGE]))
          (hrw _ (by simp [layout.reg.MSG_INFO]))]
        refine bind_guard_congr rfl fun s4 hs4 => ?_
        rw [hS hr s4 (Or.inr hs4)]
      · simp only [bind_ok]
        rw [hS hr s2 (Or.inl rfl)]
    · rfl
  · rcases e1 with _ | _ | e2 | _
    · rfl
    · rfl
    · simp only
      split
      · rw [PathObl.syscall.reply_error.guard s2 t e2 (tcb_slot_buf t) hsl hR0 hR8 hrw (hbuf e2 rfl)]
      · rfl
    · rfl

end g

section st
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `reply_success_empty` writes two registers. -/
theorem reply_wiR {X Y : S} {t : U64} (ht : TcbAddr t) (h : msg.reply_success_empty st X t = ok Y) :
    WritesIn st X Y (RegW t) := by
  unfold msg.reply_success_empty msg.set_msg_info at h
  rw [PathObl.set_reg_ok'] at h
  simp only [bind_ok] at h
  obtain ⟨mi, -, h⟩ := bind_eq_ok h
  obtain ⟨wv, -, h⟩ := bind_eq_ok h
  rw [PathObl.set_reg_ok'] at h
  cases ok_inj_ff h
  exact (wi_reg ht (by simp [layout.reg.BADGE])).trans1 (wi_reg ht (by simp [layout.reg.MSG_INFO]))

/-- **The invoker stays schedulable** (module docstring). -/
theorem vinv_sch {X Y : S} {t x : U64} (hs : sched.is_schedulable st X t = ok true)
    (hr : L.mem X (stA t) = sched.TS_RUNNING) (hx : x = sched.TS_RUNNING ∨ x = sched.TS_RESTART)
    (aS : Aligned (stA t)) (aSc : Aligned (scA t)) (aQ : Aligned (inqA t))
    (aM : Aligned (maxA (L.mem X (scA t))))
    (nSc : scA t ≠ stA t) (nQ : inqA t ≠ stA t) (nM : maxA (L.mem X (scA t)) ≠ stA t)
    (eSc : L.mem Y (scA t) = L.mem X (scA t)) (eQ : L.mem Y (inqA t) = L.mem X (inqA t))
    (eM : L.mem Y (maxA (L.mem X (scA t))) = L.mem X (maxA (L.mem X (scA t)))) :
    sched.is_schedulable st (L.wr Y (stA t) x) t = ok true := by
  have w : ∀ b, Aligned b → b ≠ stA t → L.mem (L.wr Y (stA t) x) b = L.mem Y b := fun b hb hn =>
    mem_wr_ne' aS hb (Ne.symm hn)
  rw [is_schedulable_rel (s := X) ?_ ((w _ aSc nSc).trans eSc) (fun _ => by
      unfold LawfulStore.rmax; rw [w _ aM nM, eM]) (by rw [w _ aQ nQ, eQ])]
  · exact hs
  · rw [L.mem_wr _ _ _ _ aS aS, if_pos rfl, hr]
    unfold Runnable
    rcases hx with rfl | rfl <;> simp

/-- The words a guarded decode writes: `v`'s non-binding words, the invoker's registers, the receive buffer. -/
def VinvD (v t : U64) (Bu : U64 → Prop) (b : U64) : Prop := VEW v b ∨ RegW t b ∨ Bu b

/-- The work's frame from `X` (module docstring). -/
def VinvI (st : machine.Store S) [L : LawfulStore st] (X : S) (v t : U64) (Bu : U64 → Prop) (Y : S) : Prop :=
  WritesIn st X Y (fun b => VinvD v t Bu b ∨ b = stA t) ∧
    (L.mem Y (stA t) = sched.TS_RUNNING ∨ L.mem Y (stA t) = sched.TS_RESTART)

/-- The writes the frame allows (`VinvD` words other than the `STATE`, and `RUNNING` / `RESTART` to the `STATE`). -/
def VinvP (v t : U64) (Bu : U64 → Prop) (_ : S) (q val : U64) : Prop :=
  Aligned q ∧ ((VinvD v t Bu q ∧ q ≠ stA t) ∨ (q = stA t ∧ (val = sched.TS_RUNNING ∨ val = sched.TS_RESTART)))

theorem vinvI_step {X : S} {v t : U64} {Bu : U64 → Prop} (aS : Aligned (stA t)) (x : S) (q val : U64) (x' : S)
    (hI : VinvI st X v t Bu x) (hP : VinvP (S := S) v t Bu x q val) (h : st.write x q val = ok x') :
    VinvI st X v t Bu x' := by
  rw [L.write_eq] at h
  cases ok_inj_ff h
  refine ⟨hI.1.trans1 ((writesIn_wr hP.1).mono fun b e => ?_), ?_⟩
  · subst e
    rcases hP.2 with ⟨hd, -⟩ | ⟨rfl, -⟩
    · exact Or.inl hd
    · exact Or.inr rfl
  · rcases hP.2 with ⟨-, hn⟩ | ⟨rfl, hv⟩
    · rw [mem_wr_ne' hP.1 aS hn]; exact hI.2
    · rw [L.mem_wr _ _ _ _ aS aS, if_pos rfl]; exact hv

end st

section err
variable {S A : Type}

set_option hygiene false in
/-- An arm's error return: the arm's entry state. -/
local macro "eE" : tactic => `(tactic| (obtain ⟨_, -, h⟩ := bind_eq_ok h; cases ok_inj_ff h; exact Or.inr rfl))
set_option hygiene false in
/-- A step of an arm. -/
local macro "eB" : tactic => `(tactic| obtain ⟨_, -, h⟩ := bind_eq_ok h)
set_option hygiene false in
/-- An arm's success. -/
local macro "eO" : tactic => `(tactic| (cases ok_inj_ff h; exact Or.inl rfl))

theorem decWR_err (m : machine.Store S) (s1 : S) (a1 : A) (ct i length v buf : U64) {y : DecR S A} :
    decWR m s1 a1 ct i length v buf = ok y → y.1 = .Ok () ∨ y.2.1 = s1 := by
  unfold decWR
  intro h
  split at h
  · eE
  · eB; eB; eB; eO

theorem decFL_err (m : machine.Store S) (s1 : S) (a1 : A) (ct v : U64) {y : DecR S A} :
    decFL m s1 a1 ct v = ok y → y.1 = .Ok () ∨ y.2.1 = s1 := by
  unfold decFL
  intro h
  eB; eB; eO

theorem decRVMCS_err (m : machine.Store S) (ar : machine.Arch A) (s1 : S) (a1 : A) (i f length v : U64)
    (call : Bool) {y : DecR S A} :
    decRVMCS m ar s1 a1 i f length v call = ok y → y.1 = .Ok () ∨ y.2.1 = s1 := by
  unfold decRVMCS
  intro h
  split at h
  · eE
  split at h
  · eE
  eB; eB
  split at h
  · eB; eB; eB; eB; eO
  · eE

theorem decWVMCS_err (m : machine.Store S) (ar : machine.Arch A) (s1 : S) (a1 : A) (i f value length v : U64)
    (call : Bool) {y : DecR S A} :
    decWVMCS m ar s1 a1 i f value length v call = ok y → y.1 = .Ok () ∨ y.2.1 = s1 := by
  unfold decWVMCS
  intro h
  split at h
  · eE
  split at h
  · eE
  eB; eB
  split at h
  · eB; eB; eB; eB; eO
  · eE

theorem decRVMCB_err (m : machine.Store S) (s1 : S) (a1 : A) (ct i f value length v : U64) (call : Bool)
    {y : DecR S A} :
    decRVMCB m s1 a1 ct i f value length v call = ok y → y.1 = .Ok () ∨ y.2.1 = s1 := by
  unfold decRVMCB
  intro h
  split at h
  · split at h
    · eE
    eB
    split at h
    · eE
    eB
    split at h
    · eE
    split at h
    · eE
    split at h
    · eE
    eB; eB
    split at h
    · eE
    split at h
    · eB
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      eB; eB; eB; eB; eO
    · eB; eO
  · eE

theorem decWVMCB_err (m : machine.Store S) (ar : machine.Arch A) (s1 : S) (a1 : A) (i f value length v : U64)
    (call : Bool) {y : DecR S A} :
    decWVMCB m ar s1 a1 i f value length v call = ok y → y.1 = .Ok () ∨ y.2.1 = s1 := by
  unfold decWVMCB
  intro h
  split at h
  · split at h
    · eE
    eB; eB; eB; eB
    split at h
    · eB; eB; eB; eB; eB; eB; eO
    · eE
  · eE

theorem decRMSR_err (m : machine.Store S) (ar : machine.Arch A) (s1 : S) (a1 : A) (i f length v : U64)
    (call : Bool) {y : DecR S A} :
    decRMSR m ar s1 a1 i f length v call = ok y → y.1 = .Ok () ∨ y.2.1 = s1 := by
  unfold decRMSR
  intro h
  split at h
  · eE
  split at h
  · split at h
    · eB; eO
    · eB; eB; eO
  · eB
    split at h
    · eE
    · eB; eB; eO

theorem msrW_err (m : machine.Store S) (s1 : S) (a1 : A) (x value : U64) (call : Bool) {y : DecR S A} :
    msrW m s1 a1 x value call = ok y → y.1 = .Ok () ∨ y.2.1 = s1 := by
  unfold msrW
  intro h
  eB; eB; eB; eO

theorem msrT_err (m : machine.Store S) (s1 : S) (a1 : A) (x f value : U64) (call : Bool) {y : DecR S A} :
    msrT m s1 a1 x f value call = ok y → y.1 = .Ok () ∨ y.2.1 = s1 := by
  unfold msrT
  intro h
  split at h
  · split at h
    · obtain ⟨r, -, h⟩ := bind_eq_ok h
      cases ok_inj_ff h
      exact Or.inr rfl
    · exact msrW_err _ _ _ _ _ _ h
  · exact msrW_err _ _ _ _ _ _ h

theorem msrX_err (m : machine.Store S) (ar : machine.Arch A) (s1 : S) (a1 : A) (x f value : U64) (call : Bool)
    {y : DecR S A} : msrX m ar s1 a1 x f value call = ok y → y.1 = .Ok () ∨ y.2.1 = s1 := by
  unfold msrX
  intro h
  split at h
  · obtain ⟨i3, -, h⟩ := bind_eq_ok h
    obtain ⟨b1, -, h⟩ := bind_eq_ok h
    split at h
    · exact msrT_err _ _ _ _ _ _ _ h
    · obtain ⟨r, -, h⟩ := bind_eq_ok h
      cases ok_inj_ff h
      exact Or.inr rfl
  · exact msrT_err _ _ _ _ _ _ _ h

theorem msrC_err (m : machine.Store S) (ar : machine.Arch A) (s1 : S) (a1 : A) (x f value : U64) (call : Bool)
    {y : DecR S A} : msrC m ar s1 a1 x f value call = ok y → y.1 = .Ok () ∨ y.2.1 = s1 := by
  unfold msrC
  intro h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · exact msrX_err _ _ _ _ _ _ _ _ h
  · obtain ⟨r, -, h⟩ := bind_eq_ok h
    cases ok_inj_ff h
    exact Or.inr rfl

theorem decWMSR_err (m : machine.Store S) (ar : machine.Arch A) (s1 : S) (a1 : A) (i f value length v : U64)
    (call : Bool) {y : DecR S A} :
    decWMSR m ar s1 a1 i f value length v call = ok y → y.1 = .Ok () ∨ y.2.1 = s1 := by
  unfold decWMSR
  intro h
  split at h
  · obtain ⟨r, -, h⟩ := bind_eq_ok h
    cases ok_inj_ff h
    exact Or.inr rfl
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨r, -, h⟩ := bind_eq_ok h
    cases ok_inj_ff h
    exact Or.inr rfl
  split at h
  · exact msrC_err _ _ _ _ _ _ _ _ h
  split at h
  · exact msrC_err _ _ _ _ _ _ _ _ h
  split at h
  · exact msrC_err _ _ _ _ _ _ _ _ h
  · exact msrX_err _ _ _ _ _ _ _ _ h

end err

section dec
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} (ar : machine.Arch A)

set_option maxHeartbeats 4000000 in
/-- **A decode that fails writes nothing** (module docstring). -/
theorem vcpu.decode_err {X : S} {a : A} {v lbl length buf : U64} {call : Bool}
    {ex : Aeneas.Std.Array obj.Slot 3#usize} {y : DecR S A}
    (et : L.mem X (core.num.U64.wrapping_add v vcpu.TCB) = L.curW X) (hy : L.mem X (affA (L.curW X)) = L.cpu X)
    (hl : localvm.is_vcpu_state_label lbl = ok true)
    (h : vcpu.decode st ar X a lbl length v call buf ex = ok y) : y.1 = .Ok () ∨ y.2.1 = X := by
  rcases state_label_cases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rw [vcpu.decode_wr] at h
    | rw [vcpu.decode_fl] at h
    | rw [vcpu.decode_rvmcs] at h
    | rw [vcpu.decode_wvmcs] at h
    | rw [vcpu.decode_rvmcb] at h
    | rw [vcpu.decode_wvmcb] at h
    | rw [vcpu.decode_rmsr] at h
    | rw [vcpu.decode_wmsr] at h
  all_goals
    rw [vdec_split, vcpu.stall_cur ar X a v et hy] at h
    obtain ⟨p, hp, h⟩ := bind_eq_ok h
    obtain ⟨a1, -, hp⟩ := bind_eq_ok hp
    cases ok_inj_ff hp
    unfold vdecB at h
    obtain ⟨ct, -, h⟩ := bind_eq_ok h
    obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨f, -, h⟩ := bind_eq_ok h
    obtain ⟨value, -, h⟩ := bind_eq_ok h
    first
      | exact decWR_err _ _ _ _ _ _ _ _ h
      | exact decFL_err _ _ _ _ _ h
      | exact decRVMCS_err _ _ _ _ _ _ _ _ _ h
      | exact decWVMCS_err _ _ _ _ _ _ _ _ _ _ h
      | exact decRVMCB_err _ _ _ _ _ _ _ _ _ _ h
      | exact decWVMCB_err _ _ _ _ _ _ _ _ _ _ h
      | exact decRMSR_err _ _ _ _ _ _ _ _ _ h
      | exact decWMSR_err _ _ _ _ _ _ _ _ _ _ h

/-- The words the work keeps (the invoker's SC / queue / IPC-buffer / affinity words, its SC's `REFILL_MAX`,
this core's `CUR_THREAD`). -/
def VinvK (st : machine.Store S) [L : LawfulStore st] (X : S) (t b : U64) : Prop :=
  b = scA t ∨ b = inqA t ∨ b = maxA (L.mem X (scA t)) ∨ b = L.nodeAt X (L.cpu X) layout.node.CUR_THREAD ∨
    b = ibWordA t ∨ b = sbWordA t ∨ b = core.num.U64.wrapping_add (sbWordA t) 8#u64 ∨ b = affA t

variable {X : S} {v t : U64} {Bu : U64 → Prop}

theorem VinvI.keep {Y : S} (hI : VinvI st X v t Bu Y)
    (kW : ∀ b, VinvK st X t b → Aligned b ∧ ¬ (VinvD v t Bu b ∨ b = stA t)) {b : U64} (hb : VinvK st X t b) :
    L.mem Y b = L.mem X b :=
  hI.1.mem_eq (kW b hb).1 (kW b hb).2

theorem vinvP_d (nS : ∀ b, VinvD v t Bu b → b ≠ stA t) {b : U64} (hd : VinvD v t Bu b) (ha : Aligned b) :
    WAll (VinvP (S := S) v t Bu) b :=
  fun _ _ => ⟨ha, Or.inl ⟨hd, nS b hd⟩⟩

theorem regs_vinvP (ht : TcbAddr t) (nS : ∀ b, VinvD v t Bu b → b ≠ stA t) :
    Regs (WAll (VinvP (S := S) v t Bu)) t := fun r hr => by
  obtain ⟨K, hK, e⟩ := regA_eq ht hr
  exact vinvP_d nS (Or.inr (Or.inl ⟨r, hr, rfl⟩)) (by rw [e]; exact field_aligned ht (by omega) (by omega))

/-- The invoker stays schedulable at a state of the frame (`vinv_sch` with the kept words). -/
theorem vinv_schI {Y : S} {x : U64} (aS : Aligned (stA t))
    (kW : ∀ b, VinvK st X t b → Aligned b ∧ ¬ (VinvD v t Bu b ∨ b = stA t))
    (hs : sched.is_schedulable st X t = ok true) (hr : L.mem X (stA t) = sched.TS_RUNNING)
    (hI : VinvI st X v t Bu Y) (hx : x = sched.TS_RUNNING ∨ x = sched.TS_RESTART) :
    sched.is_schedulable st (L.wr Y (stA t) x) t = ok true := by
  have nK : ∀ b, VinvK st X t b → b ≠ stA t := fun b hb e => (kW b hb).2 (Or.inr e)
  exact vinv_sch hs hr hx aS (kW _ (Or.inl rfl)).1 (kW _ (Or.inr (Or.inl rfl))).1
    (kW _ (Or.inr (Or.inr (Or.inl rfl)))).1 (nK _ (Or.inl rfl)) (nK _ (Or.inr (Or.inl rfl)))
    (nK _ (Or.inr (Or.inr (Or.inl rfl)))) (hI.keep kW (Or.inl rfl)) (hI.keep kW (Or.inr (Or.inl rfl)))
    (hI.keep kW (Or.inr (Or.inr (Or.inl rfl))))

/-- `set_thread_state` of the invoker to `RUNNING` / `RESTART` on the frame's checked store. -/
theorem vinv_sts_gd {Y : S} {x : U64} (aS : Aligned (stA t))
    (kW : ∀ b, VinvK st X t b → Aligned b ∧ ¬ (VinvD v t Bu b ∨ b = stA t))
    (hs : sched.is_schedulable st X t = ok true) (hr : L.mem X (stA t) = sched.TS_RUNNING)
    (hI : VinvI st X v t Bu Y) (hx : x = sched.TS_RUNNING ∨ x = sched.TS_RESTART) :
    sched.set_thread_state (gd st (fun _ => True) (VinvP v t Bu)) Y t x = sched.set_thread_state st Y t x :=
  sched.set_thread_state.guard_sch (R := fun _ => True) Y t x (gd_write ⟨aS, Or.inr ⟨rfl, hx⟩⟩)
    trivial trivial trivial trivial (fun _ => trivial) trivial (vinv_schI aS kW hs hr hI hx)

set_option maxHeartbeats 4000000 in
/-- **The real decode stays in the frame** (module docstring). -/
theorem vinv_dec_frame {a : A} {buf lbl length : U64} {call : Bool} {ex : Aeneas.Std.Array obj.Slot 3#usize}
    {r : core.result.Result Unit error.Exc} {s2 : S} {a2 : A}
    (hct : L.curW X = t) (ht : TcbAddr t) (et : L.mem X (core.num.U64.wrapping_add v vcpu.TCB) = L.curW X)
    (hy : L.mem X (affA t) = L.cpu X) (aV : ∀ b, VEW v b → Aligned b) (aS : Aligned (stA t))
    (nS : ∀ b, VinvD v t Bu b → b ≠ stA t)
    (hB : ∀ b, msg.lookup_ipc_buffer st X true t = ok b → BufW (fun w => Bu w ∧ Aligned w) b)
    (kW : ∀ b, VinvK st X t b → Aligned b ∧ ¬ (VinvD v t Bu b ∨ b = stA t))
    (hs : sched.is_schedulable st X t = ok true) (hr : L.mem X (stA t) = sched.TS_RUNNING)
    (hl : localvm.is_vcpu_state_label lbl = ok true)
    (h : vcpu.decode st ar X a lbl length v call buf ex = ok (r, s2, a2)) :
    VinvI st X v t Bu s2 := by
  subst hct
  have kC := kW _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have H : DecH (gd st (fun _ => True) (VinvP v (L.curW X) Bu)) st (fun _ => True)
      (WAll (VinvP (S := S) v (L.curW X) Bu)) X v buf (VinvD v (L.curW X) Bu) :=
    { ht := ht, hc := trivial, rT := trivial, et := et, rA := trivial, hy := hy, rRg := fun _ _ => trivial,
      wRg := regs_vinvP ht nS, gV := fun _ _ _ => trivial,
      gVW := fun b hb => vinvP_d nS (Or.inl hb) (aV b hb), aV := aV,
      rI := trivial, rB0 := trivial, rB8 := trivial, bufR := fun _ _ _ _ => trivial,
      bufW := fun b hb hb0 i hi => by
        obtain ⟨q1, q2⟩ := hB b hb hb0 i hi
        exact ⟨vinvP_d nS (Or.inr (Or.inr q1)) q2, Or.inr (Or.inr q1), q2⟩,
      dV := fun b hb => Or.inl hb, dR := fun b hb => Or.inr (Or.inl hb),
      cur := fun Y w => by
        show L.mem Y (L.nodeAt Y (L.cpu Y) layout.node.CUR_THREAD) = L.curW X
        rw [w.2.1, nodeAt_of_ksb w.1]
        exact w.mem_eq kC.1 (fun hd => kC.2 (Or.inl hd)),
      hST := fun Y x w hx => vinv_sts_gd aS kW hs hr
        ⟨w.mono fun b hb => Or.inl hb, Or.inl (by rw [w.mem_eq aS (fun hd => nS _ hd rfl)]; exact hr)⟩ hx }
  have hg := (vcpu.decode.guardS ar H a hl length call ex).trans h
  have hi : PathObl.interp (gd st (fun _ => True) (VinvP v (L.curW X) Bu)) ar
      (PathObl.R.vcpu.decode lbl length v call buf ex) X a = ok (r, s2, a2) := by
    rw [PathObl.R.vcpu.decode_eq, hg]
    all_goals first | rfl | simp
  exact PathObl.interp_gd_inv (fun x q val x' hI hP hw => vinvI_step aS x q val x' hI hP hw) _ X a _
    ⟨WritesIn.refl X _, Or.inl hr⟩ hi

include ar in
set_option maxHeartbeats 4000000 in
/-- **The real `vinvPost` stays in the frame** (module docstring). -/
theorem vinv_post_frame {s2 s3 : S} {a2 a3 : A} {number : I64} {r : core.result.Result Unit error.Exc}
    (hct : L.curW X = t) (ht : TcbAddr t) (aS : Aligned (stA t))
    (nS : ∀ b, VinvD v t Bu b → b ≠ stA t)
    (hB : ∀ b, msg.lookup_ipc_buffer st X true t = ok b → BufW (fun w => Bu w ∧ Aligned w) b)
    (kW : ∀ b, VinvK st X t b → Aligned b ∧ ¬ (VinvD v t Bu b ∨ b = stA t))
    (hs : sched.is_schedulable st X t = ok true) (hr : L.mem X (stA t) = sched.TS_RUNNING)
    (hI : VinvI st X v t Bu s2)
    (h : PathObl.vinvPost st s2 a2 t number r = ok (s3, a3)) :
    VinvI st X v t Bu s3 := by
  subst hct
  have eB : msg.lookup_ipc_buffer st s2 true (L.curW X) = msg.lookup_ipc_buffer st X true (L.curW X) :=
    PathObl.lookup_ipc_buffer_sameR true ⟨hI.keep kW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      hI.keep kW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
      hI.keep kW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩
  have hg : PathObl.vinvPost (gd st (fun _ => True) (VinvP v (L.curW X) Bu)) s2 a2 (L.curW X) number r =
      ok (s3, a3) := by
    rw [vinvPost.guard (R := fun _ => True) (W := WAll (VinvP (S := S) v (L.curW X) Bu)) s2 a2 (L.curW X) number r
      trivial (regs_vinvP ht nS) trivial trivial trivial (fun _ _ b hb => ⟨fun hb0 i hi => by
        obtain ⟨q1, q2⟩ := hB b (eB ▸ hb) hb0 i hi
        exact vinvP_d nS (Or.inr (Or.inr q1)) q2, fun _ _ _ => trivial⟩) (fun _ Y hY => ?_)]
    · exact h
    refine vinv_sts_gd aS kW hs hr ?_ (Or.inl rfl)
    rcases hY with rfl | hY
    · exact hI
    · have w := reply_wiR ht hY
      refine ⟨hI.1.trans1 (w.mono fun b hb => Or.inl (Or.inr (Or.inl hb))), ?_⟩
      rw [w.mem_eq aS (fun hb => nS _ (Or.inr (Or.inl hb)) rfl)]
      exact hI.2
  have hi : PathObl.interp (gd st (fun _ => True) (VinvP v (L.curW X) Bu)) ar
      (PathObl.R.vinvPost (L.curW X) number r) s2 a2 = ok ((), s3, a3) := by
    rw [PathObl.R.vinvPost_eq, hg]
    all_goals first | rfl | simp
  exact PathObl.interp_gd_inv (fun x q val x' hI hP hw => vinvI_step aS x q val x' hI hP hw) _ s2 a2 _ hI hi

include ar in
set_option maxHeartbeats 4000000 in
/-- `reply_error` writes only `VinvD` words (registers and the receive buffer). -/
theorem vinv_rerr_frame (a : A) {s2 s3 : S} {e : error.SysError} (ht : TcbAddr t)
    (hB2 : ∀ b, msg.lookup_ipc_buffer st s2 true t = ok b → BufW (fun w => Bu w ∧ Aligned w) b)
    (h : syscall.reply_error st s2 t e = ok s3) : WritesIn st s2 s3 (VinvD v t Bu) := by
  have hR : Regs (WAll (fun (_ : S) q (_ : U64) => Aligned q ∧ VinvD v t Bu q)) t := fun r hr => by
    obtain ⟨K, hK, e⟩ := regA_eq ht hr
    exact fun _ _ => ⟨by rw [e]; exact field_aligned ht (by omega) (by omega), Or.inr (Or.inl ⟨r, hr, rfl⟩)⟩
  have hg : syscall.reply_error (gd st (fun _ => True) (fun _ q _ => Aligned q ∧ VinvD v t Bu q)) s2
      t e = ok s3 := by
    rw [PathObl.syscall.reply_error.guard (R := fun _ => True) s2 t e (tcb_slot_buf _) trivial trivial
      trivial hR (fun b hb => ⟨fun hb0 i hi => by
        obtain ⟨q1, q2⟩ := hB2 b hb hb0 i hi
        exact fun _ _ => ⟨q2, Or.inr (Or.inr q1)⟩, fun _ _ _ => trivial⟩)]
    exact h
  have hi : PathObl.interp (gd st (fun _ => True) (fun _ q _ => Aligned q ∧ VinvD v t Bu q)) ar
      (PathObl.R.syscall.reply_error t e) s2 a = ok ((), s3, a) := by
    rw [PathObl.R.syscall.reply_error_eq, hg]
    all_goals first | rfl | simp
  refine PathObl.interp_gd_inv (I := fun y => WritesIn st s2 y (VinvD v t Bu))
    (fun x q val x' hI hP hw => ?_) _ s2 a _ (WritesIn.refl _ _) hi
  rw [L.write_eq] at hw
  cases ok_inj_ff hw
  exact hI.trans1 ((writesIn_wr hP.1).mono fun b e => e ▸ hP.2)

/-- **After an `Ok` `vinvPost` from a state of the frame the invoker is `RUNNING`** (a `RESTART` is answered by
`set_thread_state RUNNING`). -/
theorem vinv_postOk_state {s2 s3 : S} {a2 a3 : A} {number : I64} (hct : L.curW X = t) (ht : TcbAddr t)
    (aS : Aligned (stA t)) (nS : ∀ b, VinvD v t Bu b → b ≠ stA t)
    (kW : ∀ b, VinvK st X t b → Aligned b ∧ ¬ (VinvD v t Bu b ∨ b = stA t))
    (hs : sched.is_schedulable st X t = ok true) (hr : L.mem X (stA t) = sched.TS_RUNNING)
    (I2 : VinvI st X v t Bu s2) (hp : PathObl.vinvPost st s2 a2 t number (.Ok ()) = ok (s3, a3)) :
    L.mem s3 (stA t) = sched.TS_RUNNING := by
  subst hct
  unfold PathObl.vinvPost at hp
  simp only at hp
  rw [PathObl.state_ok'] at hp
  simp only [bind_ok] at hp
  split at hp
  · obtain ⟨s4, e4, hp⟩ := bind_eq_ok hp
    obtain ⟨s5, e5, hp⟩ := bind_eq_ok hp
    have e := ok_inj_ff hp
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    have I4 : VinvI st X v (L.curW X) Bu s4 := by
      split at e4
      · have w := reply_wiR ht e4
        refine ⟨I2.1.trans1 (w.mono fun b hb => Or.inl (Or.inr (Or.inl hb))), ?_⟩
        rw [w.mem_eq aS (fun hb => nS _ (Or.inr (Or.inl hb)) rfl)]
        exact I2.2
      · cases ok_inj_ff e4; exact I2
    rw [sts_sch (vinv_schI aS kW hs hr I4 (Or.inl rfl)) e5, L.mem_wr _ _ _ _ aS aS, if_pos rfl]
  · rename_i hR
    have e := ok_inj_ff hp
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact I2.2.resolve_right hR

set_option maxHeartbeats 4000000 in
/-- **After the work the invoker is `RUNNING`** (an accepted decode's `RESTART` is answered by `vinvPost`'s
`set_thread_state RUNNING`; a failed decode wrote nothing and `reply_error` writes no `STATE`). -/
theorem vinv_work_state {a : A} {buf lbl length : U64} {call : Bool} {ex : Aeneas.Std.Array obj.Slot 3#usize}
    {r : core.result.Result Unit error.Exc} {s2 s3 : S} {a2 a3 : A} {number : I64}
    (hct : L.curW X = t) (ht : TcbAddr t) (et : L.mem X (core.num.U64.wrapping_add v vcpu.TCB) = L.curW X)
    (hy : L.mem X (affA t) = L.cpu X) (aV : ∀ b, VEW v b → Aligned b) (aS : Aligned (stA t))
    (nS : ∀ b, VinvD v t Bu b → b ≠ stA t)
    (hB : ∀ b, msg.lookup_ipc_buffer st X true t = ok b → BufW (fun w => Bu w ∧ Aligned w) b)
    (kW : ∀ b, VinvK st X t b → Aligned b ∧ ¬ (VinvD v t Bu b ∨ b = stA t))
    (hs : sched.is_schedulable st X t = ok true) (hr : L.mem X (stA t) = sched.TS_RUNNING)
    (hl : localvm.is_vcpu_state_label lbl = ok true)
    (hd : vcpu.decode st ar X a lbl length v call buf ex = ok (r, s2, a2))
    (hp : PathObl.vinvPost st s2 a2 t number r = ok (s3, a3)) :
    L.mem s3 (stA t) = sched.TS_RUNNING := by
  subst hct
  have I2 := vinv_dec_frame ar rfl ht et hy aV aS nS hB kW hs hr hl hd
  rcases r with _ | e1
  · exact vinv_postOk_state rfl ht aS nS kW hs hr I2 hp
  · unfold PathObl.vinvPost at hp
    rcases vcpu.decode_err ar et hy hl hd with hc | e2
    · cases hc
    simp only at e2
    subst e2
    rcases e1 with _ | _ | e3 | _
    all_goals simp only at hp
    all_goals first
      | (have e := ok_inj_ff hp; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, -⟩ := e; exact hr)
      | skip
    obtain ⟨t', et', hp⟩ := bind_eq_ok hp
    have e := ok_inj_ff hp
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    split at et'
    · have w := vinv_rerr_frame (v := v) ar a ht hB et'
      rw [w.mem_eq aS (fun hb => nS _ hb rfl)]
      exact hr
    · cases ok_inj_ff et'; exact hr

end dec

end Fl4Proofs.P2
