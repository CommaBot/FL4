/-
P1 (aarch64, Wave 36 slot 3): **the `SetSchedParams` decode's D-layer post** (`ssp_post`, the shape `run_of_dec` takes).

`syscall.decode_invocation.ssp_post`: never `Err Preempted`, and `SysPlace`, [J] `RunVcpuInv` and `BlkOK` at the end, on every
return path. The walk is MdbSspArm's `armQIPAtG` with `Φ := SysPlace` (S1aSeamSysPlace's lemmas).

Named premises: those of `S1aChainD.sspKD` ([P] `P0.ArchTotal`, `hPl : ArchPlat ar`; [S] `SnMcp`, and the old fault-handler slot
holds `Null` or an endpoint). No new premise. New file only.
-/
import Fl4ProofsA64.P1.S1aSeamSysPlace
import Fl4ProofsA64.P1.S1aEntryW25S5Np

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "SP" q => SysPlace st H Cs H.frame H.replies H.ntfns OS q extra slot
local notation "BK" q => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q

local macro "lbl_neP" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

/-- The Thread arm of `decode_invocation` is `tcb.decode`, or (in the first phase) an error with the state unchanged; the post
sees the result. -/
theorem syscall.decode_invocation.threadR {Φ : core.result.Result Unit error.Exc → S → Prop} {s : S} {t : U64}
    (first : Φ (.Err (.Sys (.InvalidCapability 0#u64))) s) (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64)
    (hd : tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r => Φ r.1 r.2.1 ⦄) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ => Φ r s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).mpr first
  · exact WP.spec_mono hd fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d

set_option maxHeartbeats 2000000 in
/-- **A TCB slot install over a `Null` / endpoint slot keeps every `RUN_VCPU` word**: the deletion's finalisation writes no such
word (`K8` footprint), and neither does emptying the slot or the insert (cap-slot words). -/
theorem tcb.install_tcb_cap.rvNoe {s0 s : S} (J : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hPI : PoolIdx st OS s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s)
    (hb : BK s) {a : A} {target tslot index src : U64} {nc : capability.Cap} (ht : target ∈ H.tcbs)
    (hi : index.val < 7) (hsrc : src ∈ OS) (hnc : nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc)
    (hold : NullOrEp H (capA st s (slotIdx target index))) :
    tcb.install_tcb_cap st ar s a target tslot index nc src ⦃ r =>
      ∀ z ∈ H.tcbs, L.mem r.2.1 (runVcpuA z) = L.mem s (runVcpuA z) ⦄ := by
  have hx := R.slot J ht hi
  have hO := J.del.os
  refine tcb.install_tcb_cap.phi J hKZ hPI R Q ht hi (fun _ => hsrc) hnc
    (Φ := fun x => ∀ z ∈ H.tcbs, L.mem x (runVcpuA z) = L.mem s (runVcpuA z)) ?_ ?_
  · obtain ⟨Qs, Rs, q⟩ := hb.1
    unfold cdt.delete
    simp only [if_true]
    refine WP.spec_bind (cdt.finalise_slot_immediate.ep8 s a (slotIdx target index) hb
      (by rw [capA_eq]; exact (WP.spec_ok _).2 hold)) ?_
    rintro ⟨r, s1, a1⟩ ⟨h1, f1, -, -, hcl⟩
    have k1 : OSKeep st OS s s1 :=
      OSKeep.of_kw7 hO q hb.2.2.2.2.sub J.del.sca (fun _ he => he) (WritesIn.mono f1 fun _ h => K8.KW.to7 h)
    have v1 : ∀ z ∈ H.tcbs, L.mem s1 (runVcpuA z) = L.mem s (runVcpuA z) := fun z hz =>
      f1.mem_eq (field_aligned (K := 3672#u64) (q.tcbs z hz) (by simp) (by simp))
        (lnk_not_kw8 q hb.2.2.1.1 hb.2.2.2.2.sub (fun _ he => he) hz (Or.inr (by simp))).1
    simp only [uncurry_apply_pair, WP.uncurry'_pair] at hcl ⊢
    cases r with
    | Ok v =>
      have hv := hcl v rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hv]
      refine WP.spec_bind (cdt.empty_slot.cw (ar := ar) hO (R.jv.1.2.keep k1) hx.1) ?_
      rintro ⟨s2, a2⟩ w2
      obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw h1 w2 (fun b hb => hb)
      simp only [uncurry_apply_pair, WP.uncurry'_pair, WP.spec_ok]
      exact fun z hz => (fld z hz 3672#u64 (by simp) (by simp) (by simp)).trans (v1 z hz)
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_ok]
      refine WP.spec_bind (Pₘ := fun _ => True)
        (WP.spec_bind (Pₘ := fun _ => True) ((WP.spec_ok _).2 trivial) fun _ _ => (WP.spec_ok _).2 trivial) ?_
      intro _ _
      exact (WP.spec_ok _).2 v1
  · intro x K3 R1 hsO hxy _ _ _ hw nn
    have next := (R1.sys.sys.stz.1.1.mdbS.lnk hO hsO).2
    obtain ⟨_, bx⟩ := R1.jv.1.parts
    refine WP.spec_mono (cdt.insert_with_cap.lrF hO (LR.self x) hsO hx.1 hxy (J.del.dcan _ hx) rfl nn hw next)
      fun x' h => ?_
    obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw bx.blk h.1 (fun b hb => hb)
    exact fun z hz => (fld z hz 3672#u64 (by simp) (by simp) (by simp)).trans (K3 z hz)

set_option maxHeartbeats 4000000 in
/-- **`SetSchedParams`' decode, every return path** (module docstring), with any further state predicate `E` that holds at the
entry and is kept by each call the arm makes: the stall, the caller's restart, the fault-handler install, `set_mcp`,
`set_priority`, `unbind_tcb`, `bind_tcb`. Each hook gets that call's own run, what the walk knows there, and that the call keeps
every thread's `RUN_VCPU` word. -/
theorem syscall.decode_invocation.ssp_postE (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {t : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SP s) (hcap : obj.Slot.cap st slot s = ok (.Thread t)) (hmcp : SnMcp st H s)
    (hfh : NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER))) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetSchedParams) (len : U64) (blk call don fp : Bool) (buf : U64)
    {E : S → Prop} (e0 : E s)
    (estall : ∀ (s1 : S) (a1 : A), smp.remote_tcb_stall st ar s a t = ok (s1, a1) →
      Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1 →
      (∀ z ∈ H.tcbs, L.mem s1 (runVcpuA z) = L.mem s (runVcpuA z)) → E s → E s1)
    (erestart : ∀ s1 s2 : S, tcb.restart_caller st s1 = ok s2 →
      Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1 →
      (∀ z ∈ H.tcbs, L.mem s2 (runVcpuA z) = L.mem s1 (runVcpuA z)) → E s1 → E s2)
    (einstall : ∀ (Ty' : S → Prop) (s2 s3 : S) (a2 a3 : A) (nc : capability.Cap) (src : U64)
      (r : core.result.Result Unit error.Exc), E s2 → DelR st H Cs OS Vc Uq Ac Ty' ia ie s s2 → (BK s2) →
      NullOrEp H (capA st s2 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) →
      tcb.install_tcb_cap st ar s2 a2 t slot layout.tcb.SLOT_FAULT_HANDLER nc src = ok (r, s3, a3) →
      DelR st H Cs OS Vc Uq Ac Ty' ia ie s s3 → (BK s3) → CaiFr st H.tcbs H.scs 0#u64 s2 s3 →
      (L.actionW s3 = L.actionW s2 ∨ L.actionW s3 = 1#u64) →
      (∀ z ∈ H.tcbs, L.mem s3 (runVcpuA z) = L.mem s2 (runVcpuA z)) → E s3)
    (emcp : ∀ (x y : S) (m : U64), E x → (BK x) → obj.Tcb.set_mcp st t x m = ok y →
      (∀ z ∈ H.tcbs, L.mem y (runVcpuA z) = L.mem x (runVcpuA z)) → E y)
    (eprio : ∀ (x y : S) (p : U64), E x → (BK x) → p.val < 256 →
      (t = L.curW x → (L.mem x (inqA t) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem x (scA t) ≠ 0#u64 ∧ L.mem x (scA t) ∈ Ac) →
      (∀ z ∈ H.tcbs, L.actionW x ≠ z) → sched.set_priority st x t p = ok y →
      (∀ z ∈ H.tcbs, L.mem y (runVcpuA z) = L.mem x (runVcpuA z)) → E y)
    (eunb : ∀ (x y : S) (c : U64), E x → (BK x) → c ∈ H.scs → c ≠ 0#u64 → L.mem x (scTcbA c) = t →
      (∀ z ∈ H.tcbs, L.actionW x ≠ z) → L.idleW x ≠ t → schedcontext.unbind_tcb st x c = ok y →
      (∀ z ∈ H.tcbs, L.mem y (runVcpuA z) = L.mem x (runVcpuA z)) → E y)
    (ebind : ∀ (x y : S) (a2 a3 : A) (c : U64), E x → (BK x) →
      SymL st H Cs x → ValidReplies st H x → (L.mem x (runVcpuA t) ≠ 0#u64 → L.mem x (runVcpuA t) ∈ Vc) → c ∈ H.scs → c ≠ 0#u64 → L.mem x (scA t) = 0#u64 →
      L.mem x (scTcbA c) = 0#u64 → (BlockedR (L.mem x (stA t)) → c ∈ Ac) → (∀ z ∈ H.tcbs, L.actionW x ≠ z) →
      L.idleW x ≠ t → schedcontext.bind_tcb st ar x a2 c t = ok (y, a3) →
      (∀ z ∈ H.tcbs, L.mem y (runVcpuA z) = L.mem x (runVcpuA z)) → E y) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      NPe r ∧ (SP s') ∧ RunVcpuInv st H.tcbs s' ∧ (BK s') ∧ E s' ⦄ := by
  have R := D.ch.r2.relabel D.I.del.heap D.ch.hik
  have W := HiDelTyR.ofR2 R
  have J0 := D.I.forHiDelR hPl W
  have z0 := W.finKZ (hPl := hPl) D.I
  have J := J0.withVsZ z0
  have ht := Dp.cap.2.1 t rfl
  have hi : layout.tcb.SLOT_FAULT_HANDLER.val < 7 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  have hi2 : layout.tcb.SLOT_FAULT_HANDLER.val ≠ 2 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  have hi5 : layout.tcb.SLOT_FAULT_HANDLER.val ≠ 5 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  refine syscall.decode_invocation.threadR (Φ := fun r q => NPe r ∧ (SP q) ∧ RunVcpuInv st H.tcbs q ∧ (BK q) ∧ E q)
    ⟨NPe.sys _, P, Dp.rv, Dp.bxi.blk, e0⟩ a lbl len blk call don fp buf ?_
  unfold tcb.decode
  refine WP.spec_bind (spec_eqv (smp.remote_tcb_stall.delS hA Dp J a t)) ?_
  rintro ⟨s1, a1⟩ ⟨srun, ⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 11
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_neP
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact WP.spec_mono (tcb.decode_set_sched_params.armQIPAtG D.I J z0.withVsZ D.ch.r2.poolCaps.toIdx Dp P D.ch.sys
    D.ch.sym D.ch.hks hcap hmcp (Dp.bxi.2.1.resume Dp.act) hfh h1 d1 ds1 vk1 (Φ := fun q => SP q) P
    (fun _ _ h hq hr _ keep => h.ofKeep (hr.trans hq.symm) keep)
    (fun _ _ _ _ h Rq _ _ _ _ _ hnc _ hsrc _ =>
      SysPlace.ofInstall J Rq h ht hi hi2 P.src (fun _ => hsrc) hnc hi5)
    (E := E) (estall s1 a1 srun h1 (fun z hz => h1.fld z hz 3672#u64 (by simp) (by simp)) e0)
    (fun s2 run f e => erestart s1 s2 run h1 f e)
    (fun s2 s3 a2 a3 nc src r e d bk noe run d3 bk3 cai act Q _ hsrc hnc =>
      einstall _ s2 s3 a2 a3 nc src r e d bk noe run d3 bk3 cai act (by
        have f := tcb.install_tcb_cap.rvNoe J z0.withVsZ D.ch.r2.poolCaps.toIdx d Q bk (a := a2) (tslot := slot) ht hi
          hsrc hnc noe
        rw [run, WP.spec_ok] at f
        exact f))
    emcp eprio eunb ebind)
    fun _ d => ⟨d.2.2.2.2.2.2.2.2.2.1, d.2.2.2.1, d.2.2.2.2.2.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.2.2.2.2.2⟩

set_option maxHeartbeats 4000000 in
/-- **`SetSchedParams`' decode, every return path** (module docstring). -/
theorem syscall.decode_invocation.ssp_post (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {t : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SP s) (hcap : obj.Slot.cap st slot s = ok (.Thread t)) (hmcp : SnMcp st H s)
    (hfh : NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER))) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetSchedParams) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      NPe r ∧ (SP s') ∧ RunVcpuInv st H.tcbs s' ∧ (BK s') ⦄ :=
  WP.spec_mono (syscall.decode_invocation.ssp_postE hA hPl D Dp P hcap hmcp hfh a hl len blk call don fp buf
    (E := fun _ => True) True.intro (fun _ _ _ _ _ _ => True.intro) (fun _ _ _ _ _ _ => True.intro)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True.intro) (fun _ _ _ _ _ _ _ => True.intro)
    (fun _ _ _ _ _ _ _ _ _ _ => True.intro) (fun _ _ _ _ _ _ _ _ _ _ _ _ => True.intro)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True.intro)) fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end Fl4ProofsA64.P1.W7.R.ST
