/-
P1 (aarch64, W36 slot 4): **`handle_invocation` on the SchedControl `ConfigureFlags` arm, ending over the grown active set** (the run of an invocation that makes a
SchedContext active).

`configure_flags` may make the target SC active (`insert target Ac`, `configure_flags.blkV`): the chain at the exit is over some `Ac2`
(`S1aKD` with `Ac2`, as the Untyped Retype's exit heap, `S1aActUtEpi`). The existing chain steps are stated at one `Ac`, so:

* **`S1aChain.ofXfer2A`**, **`S1aChainD.ofArmTA`**, **`S1aChainD.ofArmTKA`**: `ofXfer2` / `ofArmT` / `ofArmTK` with the post's `BlkOK` over another active set `Ac2`
  (the chain's only `Ac` field is `blk`; `S1aChain.ofKeepParts` already takes `Ac'`).
* **`ScArm`**: the per-run arm fact: the invocation's lookups succeed on a `SchedControl cpu` cap, the label is `SchedControlConfigureFlags`;
  [J] `cpu ∈ Cs` and **[S] `hsz`** (every non-null SchedContext cap of the extra slots carries its object's size, `sz.val = H.scBits p`: a cap-legality invariant, kept per run until the chain gives it)
  (S1aCSchedCtlD: neither is a consequence of `SlotTy` / `CapTy`; the producer is the future cap-typing column; closed at the witness state).
  `SnArmSc`, `SnDecL.ofSc`: the label gate over it.
* **`syscall.handle_invocation.schedCtl.runKD2`**: with the lookups and the decode's premises, `Send` / `NBSend` / `Call` shapes: the result is `Ok ()`, `SchedAct`,
  `UserOK`, the chain over some `Ac2` (`S1aKD`), `SysPlace` of the entry's pair, `after_invocation`'s `RunVcpuInv`. The tail of `handle_invocation`
  (the caller's restart completes: `reply_success_empty` for a call, `set_thread_state RUNNING`; `reply_error` for a decode error of a call) is
  S1aKsbHi's `chainW` success branch over the chain at `Ac2`.

Named premises: [P] `P0.ArchTotal`; [J] `hcpu`, [S] `hsz` (in `ScArm`). New file only.
-/
import Fl4ProofsA64.P1.S1aActScArmT
import Fl4ProofsA64.P1.S1aActUtCallEpi
import Fl4ProofsA64.P1.S1aActInv
import Fl4ProofsA64.P1.S1aCCallV
import Fl4ProofsA64.P1.S1aReplyEmptyKeep
import Fl4ProofsA64.P1.RunVcpuFam
import Fl4ProofsA64.P1.S1aActCall

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Ac2 Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

theorem S1aChain.ofXfer2A {s q : S} {Ac2 : Set U64} (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s)
    (d : ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ ArmVsK st H OS Vc s q ∧ XferSlots2 st H OS Vc s q)
    (blk : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac2 q) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac2 q := by
  obtain ⟨arm, tab, mem, m, x1, v1, x2, v2⟩ := d
  have vs : VsKeep st (L.ksb s) Pt s q := mem.2 Uq Pt C.del.vr C.fu
  have Rm : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n m :=
    C.r2.ofImage v1.1.1 (v1.1.2 Uq Pt C.del.vr C.fu) (x1.s1aImage C.r2.capRefs.refs)
  have vr' : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb m) Pt := by rw [v1.1.1]; exact C.del.vr
  have R' : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q :=
    Rm.ofImage v2.1.1 (v2.1.2 Uq Pt vr' (v1.2 Uq C.fu)) (x2.s1aImage Rm.capRefs.refs)
  obtain ⟨Ub', hsub, hC, hK⟩ := (S1aColU.of arm.1 (S1aArmCol.ofTZ tab C.col))
  exact ⟨Ub', hsub, C.ofKeepParts (by rw [mem.1]; exact C.del) (v2.2 Uq (v1.2 Uq C.fu)) (arm.2.2.2.1 C.vcc) arm.1 arm.2.1 blk
    (by rw [mem.1]; exact C.hks) hC hK (arm.devFr C.df) R' (x2.ktUt (x1.ktUt C.sep))
    (C.hik.keep ⟨EdgeKeepOn.ofVsKeep C.r2 vs, arm.hiRoots C.r2.highHeaders⟩)⟩

/-- **An `ArmTPost` over another active set `Ac2` keeps the chain with `DelIn`, over `Ac2`** (`S1aChainD.ofArmT`). -/
theorem S1aChainD.ofArmTA {s q : S}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (P : ArmTPost st H Cs OS Vc Uq ia ie Ac2 s q) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac2 K Ty q :=
  let ⟨Ub', hs, c⟩ := D.ch.ofXfer2A P.1 P.2.1
  ⟨Ub', hs, ⟨c, DelIn.ofCarryTy D.I P.2.2.1 P.2.2.2.1 (P.2.2.2.2.1 D.I.vty) P.2.2.2.2.2⟩⟩

/-- `S1aChainD.ofArmTA` with the kernel base. -/
theorem S1aChainD.ofArmTKA {s q : S}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (P : ArmTPost st H Cs OS Vc Uq ia ie Ac2 s q) :
    S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac2 K Ty s q :=
  S1aKD.mk (D.ofArmTA P) P.2.2.2.1.1.1

variable (st) in
/-- **The arm fact of the SchedControl `ConfigureFlags` entry** (module docstring; [J] `cpu ∈ Cs`, [S] `hsz`). -/
def ScArm (H : Heap) (Cs : Set U64) (s : S) (cptr : U64) : Prop :=
  ∃ r1 cpu buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) ∧
    obj.Slot.cap st r1.slot s = ok (.SchedControl cpu) ∧ msg.msg_info st s (L.curW s) = ok info ∧
    msg.lookup_ipc_buffer st s false (L.curW s) = ok buf ∧
    ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) ∧
    info.label = fl4_abi.label.SchedControlConfigureFlags ∧ cpu ∈ Cs ∧
    (∀ x ∈ e.val, x ≠ 0#u64 → ∀ p sz, capA st s x = .SchedContext p sz → sz.val = H.scBits p)

/-- **The label gate of the SchedControl `ConfigureFlags` arm**. -/
def SnArmSc (cap : capability.Cap) (lbl : U64) : Prop :=
  ∃ cpu, cap = .SchedControl cpu ∧ lbl = fl4_abi.label.SchedControlConfigureFlags

/-- **`ScArm` gives the label gate `SnDecL`.** -/
theorem SnDecL.ofSc {H : Heap} {Cs : Set U64} {s : S} {cptr : U64} (h : ScArm st H Cs s cptr) :
    SnDecL st SnArmSc XnoneG s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨r1', cpu, buf', info', e', hlk, hcap, hi, hb, he, hl, -, -⟩ := h
  rw [er] at hlk
  cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  rw [ei] at hi; cases ok_inj_ff hi
  exact ⟨⟨cpu, rfl, hl⟩, trivial⟩

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 16000000 in
/-- **`handle_invocation` on the SchedControl `ConfigureFlags` arm** (module docstring). -/
theorem syscall.handle_invocation.schedCtl.runKD2 (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64)
    (call blk don : Bool)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hs : SchedAct st s)
    {r1 : cspace.Resolved} {cpu buf : U64} {info : msginfo.MessageInfo} {e : Aeneas.Std.Array obj.Slot 3#usize}
    (hlk : cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1))
    (hcap : obj.Slot.cap st r1.slot s = ok (.SchedControl cpu)) (hinfo : msg.msg_info st s (L.curW s) = ok info)
    (hbuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (hex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e))
    (hlbl : info.label = fl4_abi.label.SchedControlConfigureFlags) (hcpu : cpu ∈ Cs)
    (hsz : ∀ x ∈ e.val, x ≠ 0#u64 → ∀ p sz, capA st s x = .SchedContext p sz → sz.val = H.scBits p)
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedControl cpu) e)
    (Pp' : SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) :
    syscall.handle_invocation st ar s a call blk don false cptr ⦃ r s1 a1 =>
      ∃ (H2 : Heap) (OS2 Hr2 Ac2 U2 : Set U64), (H2 = H ∧ OS2 = OS ∧ Hr2 = Hr ∧ U2 = U) ∧
        r = core.result.Result.Ok () ∧ SchedAct st s1 ∧ UserOK st H2.tcbs Cs H2.omega H2 U2 s1 ∧
        S1aKD st ar H2 Cs OS2 Vc Uq Ub Pt Pp Tb Hr2 Te Kt Lv Re bits KLv n ia ie Ac2 K Ty s s1 ∧
        SysPlace st H2 Cs H2.frame H2.replies H2.ntfns OS2 s1 extra slot ∧
        (∀ e', r = core.result.Result.Err e' → McsPre st ar H2 Ac2 s1 a1 ∧
          syscall.mcs_preemption_point st ar s1 a1 ⦃ s1' a1' => ar.take_pending_irq a1' ⦃ irq a2 =>
            (irq != syscall.NO_IRQ) = true →
              SysPlace st H2 Cs H2.frame H2.replies H2.ntfns OS2 s1' extra slot ∧ RunVcpuInv st H2.tcbs s1' ⦄ ⦄) ∧
        syscall.after_invocation st ar s1 a1 r ⦃ _ s2 _ => RunVcpuInv st H2.tcbs s2 ⦄ ⦄ := by
  have hct : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  unfold syscall.handle_invocation
  rw [cur_thread_ok, bind_ok, hinfo, bind_ok, hlk, bind_ok]
  dsimp only
  rw [hcap, bind_ok, hbuf, bind_ok, hex, bind_ok]
  dsimp only
  refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun length _ => ?_
  · split <;> (try split) <;> exact (WP.spec_ok _).2 trivial
  refine WP.spec_bind (syscall.decode_invocation.schedControl_armT hA D.I Dp Pp' D.ch.sys D.ch.sym D.ch.hks hcpu hsz hs
    a info.label length blk call don false buf) ?_
  rintro ⟨r3, s1, a1⟩ ⟨⟨Ac2, P3⟩, hnp, P1', R1, hs1, hst1⟩
  obtain ⟨Ub1, hsub1, D1, k1⟩ := D.ofArmTKA P3
  have P1 : SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot := Pz.swapTy P1'
  have mk : ∀ (s3 : S), S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac2 K Ty s s3 →
      SchedAct st s3 → SysPlace st H Cs H.frame H.replies H.ntfns OS s3 extra slot → RunVcpuInv st H.tcbs s3 →
      ∃ (H2 : Heap) (OS2 Hr2 Ac2' U2 : Set U64), (H2 = H ∧ OS2 = OS ∧ Hr2 = Hr ∧ U2 = U) ∧
        (core.result.Result.Ok () : core.result.Result Unit error.Exc) = core.result.Result.Ok () ∧ SchedAct st s3 ∧
        UserOK st H2.tcbs Cs H2.omega H2 U2 s3 ∧
        S1aKD st ar H2 Cs OS2 Vc Uq Ub Pt Pp Tb Hr2 Te Kt Lv Re bits KLv n ia ie Ac2' K Ty s s3 ∧
        SysPlace st H2 Cs H2.frame H2.replies H2.ntfns OS2 s3 extra slot ∧
        (∀ e', (core.result.Result.Ok () : core.result.Result Unit error.Exc) = core.result.Result.Err e' →
          McsPre st ar H2 Ac2' s3 a1 ∧
          syscall.mcs_preemption_point st ar s3 a1 ⦃ s1' a1' => ar.take_pending_irq a1' ⦃ irq a2 =>
            (irq != syscall.NO_IRQ) = true →
              SysPlace st H2 Cs H2.frame H2.replies H2.ntfns OS2 s1' extra slot ∧ RunVcpuInv st H2.tcbs s1' ⦄ ⦄) ∧
        syscall.after_invocation st ar s3 a1 (core.result.Result.Ok ()) ⦃ _ s2 _ => RunVcpuInv st H2.tcbs s2 ⦄ :=
    fun s3 hk hsa hP hR => ⟨H, OS, Hr, Ac2, U, ⟨rfl, rfl, rfl, rfl⟩, rfl, hsa,
      hU.ksb (by obtain ⟨_, _, _, k⟩ := hk; exact k), hk, hP, fun e' he => by simp at he, (WP.spec_ok _).2 hR⟩
  -- after `step` the goal's first conjunct is flattened (`and_assoc`)
  have mkf : ∀ (s3 : S), S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac2 K Ty s s3 →
      SchedAct st s3 → SysPlace st H Cs H.frame H.replies H.ntfns OS s3 extra slot → RunVcpuInv st H.tcbs s3 →
      ∃ (H2 : Heap) (OS2 Hr2 Ac2' U2 : Set U64), H2 = H ∧ OS2 = OS ∧ Hr2 = Hr ∧ U2 = U ∧
        (core.result.Result.Ok () : core.result.Result Unit error.Exc) = core.result.Result.Ok () ∧ SchedAct st s3 ∧
        UserOK st H2.tcbs Cs H2.omega H2 U2 s3 ∧
        S1aKD st ar H2 Cs OS2 Vc Uq Ub Pt Pp Tb Hr2 Te Kt Lv Re bits KLv n ia ie Ac2' K Ty s s3 ∧
        SysPlace st H2 Cs H2.frame H2.replies H2.ntfns OS2 s3 extra slot ∧
        (∀ e', (core.result.Result.Ok () : core.result.Result Unit error.Exc) = core.result.Result.Err e' →
          McsPre st ar H2 Ac2' s3 a1 ∧
          syscall.mcs_preemption_point st ar s3 a1 ⦃ s1' a1' => ar.take_pending_irq a1' ⦃ irq a2 =>
            (irq != syscall.NO_IRQ) = true →
              SysPlace st H2 Cs H2.frame H2.replies H2.ntfns OS2 s1' extra slot ∧ RunVcpuInv st H2.tcbs s1' ⦄ ⦄) ∧
        syscall.after_invocation st ar s3 a1 (core.result.Result.Ok ()) ⦃ _ s2 _ => RunVcpuInv st H2.tcbs s2 ⦄ :=
    fun s3 hk hsa hP hR => by
      obtain ⟨H2, OS2, Hr2, Ac2', U2, ⟨h1, h2, h3, h4⟩, rest⟩ := mk s3 hk hsa hP hR
      exact ⟨H2, OS2, Hr2, Ac2', U2, h1, h2, h3, h4, rest⟩
  have hKD : S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac2 K Ty s s1 := ⟨Ub1, hsub1, D1, k1⟩
  have hB1 := D1.ch.blk
  obtain ⟨Q1, Rq1, q1⟩ := D1.ch.blk.1
  rcases r3 with u | e1
  · try dsimp only
    step with obj.Tcb.state.spec as ⟨i, ei⟩
    have hsr : L.mem s1 (stA (L.curW s)) = sched.TS_RESTART := hst1 rfl
    have hr : i = sched.TS_RESTART := by rw [ei]; exact hsr
    rw [ite_eq_left hr]
    have hz : L.mem s1 (runVcpuA (L.curW s)) = 0#u64 :=
      R1.zero hct (by rw [hsr]; simp [sched.TS_RESTART, sched.TS_RUNNING_VM])
    cases call
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and
        (sched.set_thread_state.running.chainDK D1 hct hsr)
        (sched.set_thread_state.schedAct s1 (L.curW s) sched.TS_RUNNING q1 hct hs1))
        (sched.set_thread_state.sysPlace q1 P1 hct sched.TS_RUNNING))
        (sched.set_thread_state.rvi s1 _ _ Q1 Rq1 q1 hct hB1.2.2.1.1 hB1.2.2.2.2.sub R1 (Or.inr hz))) ?_
      rintro s3 ⟨⟨⟨hk3, hsa3⟩, hP3⟩, ⟨-, hR3⟩⟩
      exact (WP.spec_ok _).2 (mkf s3 (S1aKD.tr hsub1 k1 hk3) hsa3 hP3 hR3)
    · simp only [↓reduceIte]
      refine WP.spec_bind (WP.spec_and (msg.reply_success_empty.rpwv (L.curW s) D1.I D1.ch.sys D1.ch.sym D1.ch.blk
        D1.ch.hc0 hct) (WP.spec_and (WP.spec_and (msg.reply_success_empty.schedAct q1 hct hs1)
        (msg.reply_success_empty.sysPlace D1.ch.blk P1 hct)) (msg.reply_success_empty.rvSt q1.tcbs hct))) ?_
      rintro s2 ⟨P2, ⟨hsa2, h2, P2', -, e2'⟩, v2⟩
      obtain ⟨Ub2, hs2, D2, k2⟩ := D1.ofRpPIK P2.1
      have R2 : RunVcpuInv st H.tcbs s2 := R1.rvSt v2
      have hz2 : L.mem s2 (runVcpuA (L.curW s)) = 0#u64 :=
        R2.zero hct (by rw [P2.2, hsr]; simp [sched.TS_RESTART, sched.TS_RUNNING_VM])
      obtain ⟨Q2, Rq2, q2⟩ := D2.ch.blk.1
      refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and
        (sched.set_thread_state.running.chainDK D2 hct (P2.2.trans hsr))
        (sched.set_thread_state.schedAct s2 (L.curW s) sched.TS_RUNNING q2 hct hsa2))
        (sched.set_thread_state.sysPlace q2 P2' hct sched.TS_RUNNING))
        (sched.set_thread_state.rvi s2 _ _ Q2 Rq2 q2 hct D2.ch.blk.2.2.1.1 D2.ch.blk.2.2.2.2.sub R2 (Or.inr hz2))) ?_
      rintro s3 ⟨⟨⟨hk3, hsa3⟩, hP3⟩, ⟨-, hR3⟩⟩
      exact (WP.spec_ok _).2 (mkf s3 (S1aKD.tr (hs2.trans hsub1) (k2.trans k1) hk3) hsa3 hP3 hR3)
  · cases e1 with
    | Preempted => exact absurd rfl (hnp _ rfl)
    | Fault f => exact (WP.spec_ok _).2 (mk s1 hKD hs1 P1 R1)
    | Lookup f => exact (WP.spec_ok _).2 (mk s1 hKD hs1 P1 R1)
    | Sys k =>
      cases call
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (WP.spec_ok _).2 (mk s1 hKD hs1 P1 R1)
      · simp only [↓reduceIte]
        refine WP.spec_bind (WP.spec_and (WP.spec_and
          (syscall.reply_error.rpwv (L.curW s) k D1.I D1.ch.sys D1.ch.sym D1.ch.blk D1.ch.hc0 D1.ch.hks hct)
          (syscall.reply_error.schedActC (L.curW s) k D1 hct hs1))
          (syscall.reply_error.run (L.curW s) k D1 hct P1)) ?_
        rintro s2 ⟨⟨P2, hsa2⟩, h2⟩
        exact (WP.spec_ok _).2 (mk s2 (S1aKD.tr hsub1 k1 (D1.ofRpPIK P2)) hsa2 h2.2.1 (R1.rvSt h2.2.2))

end Fl4ProofsA64.P1.W7.R.ST
