/-
P1 (aarch64, gen 149): **TCB SetSchedParams to `ArmQIAt ∧ TabKeepOrZero`** (gen-149 ruling, item 1; the route of
handoff §152).

crates/fl4-core/src/tcb.rs `decode_set_sched_params`: extra slots 0 (the authority), 1 (the SC cap or `Null`), 2 (the
fault handler), `check_prio` for the MCP and the priority, `sched_params_sc`, the fault handler valid, the caller's
restart, then `thread_control_sched` with `SCHED_UPDATE_MCP | PRIO | FAULT` (and `SC` when the SC changes): the
fault-handler install into TCB slot 3 (a deletion of the old cap), `set_mcp`, `set_priority`, and `unbind_tcb` /
`bind_tcb`.

* **`tcb.sched_params_sc.capS`**: a nonzero result is the `SchedContext` cap of the SC slot.
* **`tcb.decode_set_sched_params.armQIAt`**: the stall's error leaves by MdbHiVsArm's `ArmQIAt.ofStall`; the restart by
  `tcb.restart_caller.delRP` (with QueueDecTcb's `Stalled.restart` and QueueInvoke's `restart_caller.blk` for the
  scheduling words); the install by MdbSspIns's `install_tcb_cap.delRC` (`hfh`: `ArmDecHyps.fh`), giving
  `ArmQIAt.ofDelR` at the post-install state; QueueCaiFr's `tcs_conds_of_caifr` carries the scheduler conditions
  across it; the tail by MdbSspTail's `tcs_tailQ` (`ArmQIAt.ofSspW`, `ArmQIAt.transZ`), its bind step by MdbSspBind's
  `bind_tcb.dmv` and `SysL.dfMDOV` (the target named by the invoked `Thread` slot, the SC by extra slot 1: both caps
  kept by the install, which changes only slot 3 and the source of the new cap).
* **`tcb.decode.sspQAt`** (label 12 of `tcb.decode`'s chain: `iterate 11`), **`syscall.decode_invocation.ssp_armQIAt`**.

Named premises: none. Case facts: MdbDelIn's `DelIn`, `FinKZ`, `PoolIdx` (as the deletion arms), `HeapKsOff`
(as the `DM` arms); MdbArmQH's **`ArmDecHyps`** (`mcp`, `cs`, `fh`: hypotheses discharged at the entry layer).
-/
import Fl4ProofsA64.P1.MdbSspBind
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {n : U64}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **A nonzero `sched_params_sc` result is the SC slot's `SchedContext` cap** (module docstring). -/
theorem tcb.sched_params_sc.capS {s : S} (t sl : U64) :
    tcb.sched_params_sc st s t sl ⦃ r => ∀ v, r = .Ok v → v ≠ 0#u64 → ∃ b, capA st s sl = .SchedContext v b ⦄ := by
  unfold tcb.sched_params_sc
  rw [capA_eq, bind_ok]
  generalize capA st s sl = c
  cases c
  all_goals first | (simp [error.invalid_cap]; done) | skip
  · step with sched.cur_thread.spec as ⟨ct, ect⟩
    simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
    split
    · simp [error.illegal]
    · exact (WP.spec_ok _).2 fun v e h0 => by cases e; exact absurd rfl h0
  · rename_i ptr b
    dsimp only
    step with obj.Tcb.sc.spec as ⟨i, ei⟩
    split
    · split
      · simp [error.illegal]
      · step with obj.Sc.tcb.spec as ⟨j, ej⟩
        split
        · simp [error.illegal]
        · refine WP.spec_bind (sched.is_blocked.br s t) fun bb _ => ?_
          split
          · refine WP.spec_bind (sporadic.sc_released.act s ptr) fun b1 _ => ?_
            split
            · exact (WP.spec_ok _).2 fun v e _ => by cases e; exact ⟨b, rfl⟩
            · simp [error.illegal]
          · exact (WP.spec_ok _).2 fun v e _ => by cases e; exact ⟨b, rfl⟩
    · refine WP.spec_bind (sched.is_blocked.br s t) fun bb _ => ?_
      split
      · refine WP.spec_bind (sporadic.sc_released.act s ptr) fun b1 _ => ?_
        split
        · exact (WP.spec_ok _).2 fun v e _ => by cases e; exact ⟨b, rfl⟩
        · simp [error.illegal]
      · exact (WP.spec_ok _).2 fun v e _ => by cases e; exact ⟨b, rfl⟩

theorem not_tk_thread {t : U64} : ¬ TcbK (.Thread t) := by
  rintro (⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩) <;> cases h

theorem not_tk_sc {p b : U64} : ¬ TcbK (.SchedContext p b) := by
  rintro (⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩) <;> cases h

theorem not_noe_thread {t : U64} : ¬ NullOrEp H (.Thread t) := by
  rintro (h | ⟨_, _, _, _, _, _, h, -⟩) <;> cases h

theorem not_noe_sc {p b : U64} : ¬ NullOrEp H (.SchedContext p b) := by
  rintro (h | ⟨_, _, _, _, _, _, h, -⟩) <;> cases h

local macro "lbl_neS" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option hygiene false in
/-- An error leaf at the stalled state, with the predicate (MdbTmoArmQ's `qleafT`). -/
local macro "qleafP" : tactic => `(tactic| (
  have unchanged := ArmQIAt.ofStall I h1 d1 ds1 vk1
    (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)
    (ArmVsK.ofDFI I D P B d1)
  have typing := I.tyk s s1 I.ty vk1
  have irq1 : IrqN st (L.ksb s1) s1 := by
    rw [d1.w.1]; exact IrqN.oka I.del.irq I.irq (OKA.of_osk ds1.1)
  first
  | exact (WP.spec_ok _).2 ⟨unchanged.1, unchanged.2, typing, p1, h1.bxi.blk, I.fu.keepO ds1.1, irq1, I.vty.keepZ ds1.2⟩
  | (simp only [error.invalid_cap, error.truncated, error.illegal, error.range, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
     exact (WP.spec_ok _).2 ⟨unchanged.1, unchanged.2, typing, p1, h1.bxi.blk, I.fu.keepO ds1.1, irq1, I.vty.keepZ ds1.2⟩)))

set_option maxHeartbeats 4000000 in
/-- (W23) The SetSchedParams walk of `armQIPAtX` with the end state's `VcTy` appended (the tail's `SspWO` footprint keeps the VCPU typing:
`VKeepO.ofSspWO`; `armQIPAtX` is the projection without it). -/
theorem tcb.decode_set_sched_params.armQIPAtV {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {K0 : capability.Cap → Prop} {Ty0 : S → Prop}
    (I0 : DelIn st ar H Cs OS Vc Ub Pt K0 Ty0 s) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hmcp : ∀ y ∈ H.tcbs, (L.mem s (core.num.U64.wrapping_add y 3440#u64)).val < 256)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (hfh : NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1)
    {Φ : S → Prop} (hΦ : Φ s)
    (keepΦ : ∀ q r : S, Φ q → L.ksb q = L.ksb s → L.ksb r = L.ksb s → VsKeep st (L.ksb s) Pt q r →
      OSKeep st OS q r → Φ r)
    (install : ∀ (q : S) (a : A) (nc : capability.Cap) (src : U64), Φ q → DelR st H Cs OS Vc Ub Ac Ty ia ie s q → DelR st H Cs OS Vc Ub Ac Ty0 ia ie s q →
      PoolR st OS s q → (ArmVsZ st H OS Vc s q ∧ FrC st OS s q) →
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q →
      NullOrEp H (capA st q (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) →
      (nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) → faults.valid_fault_handler nc = ok true → src ∈ OS →
      capA st q src = nc →
      tcb.install_tcb_cap st ar q a t slot layout.tcb.SLOT_FAULT_HANDLER nc src ⦃ r => Φ r.2.1 ⦄) :
    tcb.decode_set_sched_params st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ Ty r.2.1 ∧ Φ r.2.1 ∧ BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ∧ FrUb st Ub OS r.2.1 ∧ IrqN st (L.ksb r.2.1) r.2.1 ∧
      VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub r.2.1 ⦄ := by
  have p1 : Φ s1 := keepΦ s s1 hΦ rfl d1.w.1 vk1 ds1.1
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have hT := D.bxi.1.choose_spec.choose_spec.tcbs
  have hb1 := h1.bxi.blk
  have q1 := h1.bxi.1.choose_spec.choose_spec
  have hct1 : L.curW s1 ∈ H.tcbs := q1.curT
  have k1 : OSKeep st OS s s1 := ds1.1
  have hcs : capA st s slot = .Thread t := okinj ((capA_eq s slot).symm.trans hcap)
  have h0 : H 0#u64 = none := B.ly.h0
  have hi : layout.tcb.SLOT_FAULT_HANDLER.val < 7 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  have hW : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  unfold tcb.decode_set_sched_params
  refine WP.spec_bind (tcb.extra_with_length.memi _ 0#usize _ (by simp)) ?_
  rintro r hx
  rcases r with x0 | e
  swap
  · qleafP
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hxm0, hx00⟩ := hx x0 rfl
  refine WP.spec_bind (tcb.extra_with_length.memi _ 1#usize _ (by simp)) ?_
  rintro r hx
  rcases r with x1 | e
  swap
  · qleafP
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hxm1, hx01⟩ := hx x1 rfl
  refine WP.spec_bind (tcb.extra_with_length.memi _ 2#usize _ (by simp)) ?_
  rintro r hx
  rcases r with x2 | e
  swap
  · qleafP
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hxm2, hx02⟩ := hx x2 rfl
  have hO1 : x1 ∈ OS := P.ext x1 hxm1 hx01
  have hO2 : x2 ∈ OS := P.ext x2 hxm2 hx02
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun mcp _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun prio _ => ?_
  refine WP.spec_bind (tcb.thread_arg.tcb (pos := 1#u64) D h1.node hxm0 hx00) ?_
  rintro r ⟨-, hT2⟩
  rcases r with auth | e
  swap
  · qleafP
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hauth := hT2 auth rfl
  refine WP.spec_bind (tcb.check_prio.le s1 mcp auth) ?_
  rintro r ⟨-, -⟩
  rcases r with u | e
  swap
  · qleafP
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine WP.spec_bind (tcb.check_prio.le s1 prio auth) ?_
  rintro r ⟨-, hle⟩
  rcases r with u | e
  swap
  · qleafP
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hv : prio.val < 256 := lt_of_le_of_lt (hle rfl)
    (by rw [h1.fld auth hauth 3440#u64 (by simp) (by simp)]; exact hmcp auth hauth)
  refine WP.spec_bind (WP.spec_and (tcb.sched_params_sc.ok t x1 (D.extra s1 h1.node x1 hxm1 hx01) hb1.2.2.2.1)
    (tcb.sched_params_sc.capS t x1)) ?_
  rintro r ⟨hsp, hspc⟩
  rcases r with v | e
  swap
  · qleafP
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hsp := hsp v rfl
  have hspc := hspc v rfl
  simp only [lift, bind_ok]
  refine WP.spec_bind (obj.Tcb.sc.spec s1 t) fun i1 ei1 => ?_
  have est : L.mem s1 (stA (L.curW s1)) = L.mem s (stA (L.curW s)) := by
    rw [h1.cur, stA_eq]; exact h1.fld _ hct _ (by simp) (by simp)
  have hr := runnable_ok D.run
  -- the restart, the install and the tail, for the fault handler of slot `x2`
  have run : ∀ (flags : U64), (flags &&& tcb.SCHED_UPDATE_FAULT) ≠ 0#u64 →
      ((flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 → L.mem s1 (scA t) ≠ v) →
      faults.valid_fault_handler (capA st s1 x2) = ok true →
      (do
        let s2 ← tcb.restart_caller st s1
        tcb.thread_control_sched st ar s2 a1 t slot (capA st s1 x2, x2) mcp prio v flags) ⦃ r =>
          ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ Ty r.2.1 ∧ Φ r.2.1 ∧ BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ∧ FrUb st Ub OS r.2.1 ∧ IrqN st (L.ksb r.2.1) r.2.1 ∧
      VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub r.2.1 ⦄ := by
    intro flags hfl hfs hvf
    have hnc : capA st s1 x2 ≠ .Null → TcbK (capA st s1 x2) ∧ CapRt.EncWf (capA st s1 x2) := fun hn =>
      ⟨vfh_tk hvf hn, CapRt.decodeF_encWf _ _⟩
    refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1)
      (h1.restart D)) (WP.spec_and (tcb.restart_caller.sts (q1.nodes _ q1.cur) (q1.tcbs _ hct1))
        (tcb.restart_caller.blk (Es := EH H) s1 hb1 (est ▸ hr.1) (est ▸ hr.2))))
      (tcb.restart_caller.delRP I0 D P B Y h1 d1 ds1 vk1)) ?_
    rintro s2 ⟨⟨⟨⟨⟨RS2, R2⟩, Q2, Z2⟩, -, hna2, ec2, k⟩, w2, -, -, est2, -⟩, ⟨⟨-, R2I⟩, -, -, -⟩⟩
    have k2 : OSKeep st OS s s2 := (ds1.trans (DS.sts I.del.os I.del.vc q1 hW hct1 w2)).1
    have hx3 := R2.slot I ht hi
    have hfh2 : NullOrEp H (capA st s2 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) := by
      rw [k2.capA hx3.1]; exact hfh
    have cs2 : capA st s2 slot = .Thread t := by rw [k2.capA P.src]; exact hcs
    have einq : L.mem s2 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) := by
      rw [k.inqf hct, inqA_eq]; exact h1.fld _ hct _ (by simp) (by simp)
    have esc : L.mem s2 (scA (L.curW s)) = L.mem s (scA (L.curW s)) := by
      rw [k.scf hct, scA_eq]; exact h1.fld _ hct _ (by simp) (by simp)
    have hti2 : t ≠ L.idleW s2 := fun e => (R2.sys.ci slot P.src).1 (by rw [cs2, e])
    have hprio2 : (flags &&& tcb.SCHED_UPDATE_PRIO) ≠ 0#u64 → prio.val < 256 ∧ (t = L.curW s2 →
        (L.mem s2 (inqA t) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s2 (scA t) ≠ 0#u64 ∧ L.mem s2 (scA t) ∈ Ac) :=
      fun _ => ⟨hv, fun e => by rw [e, ec2, einq, esc]; exact ⟨D.cb.nr, hcsc, D.cb.ac hcsc⟩⟩
    have hbind2 : (flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 → v ≠ 0#u64 → v ∈ H.scs ∧ L.mem s2 (scA t) = 0#u64 ∧
        L.mem s2 (scTcbA v) = 0#u64 ∧ (BlockedR (L.mem s2 (stA t)) → v ∈ Ac) := by
      intro hf hv0
      have hne := hfs hf
      rcases hsp with ⟨e0, -⟩ | ⟨hvS, -, hc⟩
      · exact absurd e0 hv0
      obtain ⟨z1, z2, z3⟩ := hc hne
      refine ⟨hvS, by rw [k.scf ht]; exact z1, by rw [(k.fix v hvS).1]; exact z2, fun hb => z3 ?_⟩
      by_cases e : t = L.curW s
      · rw [e, ← h1.cur, est2] at hb
        exact absurd hb nbr_restart
      · rwa [stA_eq, k.fld t ht _ (by simp) (by simp) (by simp) (by simp) (fun e' => absurd e' e), ← stA_eq] at hb
    have hunb2 : (flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 → v = 0#u64 → L.actionW s2 ≠ t ∧ L.idleW s2 ≠ t :=
      fun _ _ => ⟨hna2 t ht, fun e => hti2 e.symm⟩
    have p2 : Φ s2 := keepΦ s s2 hΦ rfl R2.jv.ksb (vk1.trans (vsk_sts I.del.vr q1 hct1 w2)) k2
    have hx2 : capA st s2 x2 = capA st s1 x2 := (k2.capA hO2).trans (k1.capA hO2).symm
    unfold tcb.thread_control_sched
    simp only [lift, Aeneas.Std.bind_ok]
    split
    · refine WP.spec_bind (WP.spec_and
        (tcb.install_tcb_cap.delRC I hKZ hPI R2 Q2 Z2 RS2.blk ht P.src (fun _ => hO2) hnc hfh2)
        (install s2 a1 _ x2 p2 R2 R2I Q2 Z2 RS2.blk hfh2 hnc hvf hO2 hx2)) ?_
      rintro ⟨r, s3, a3⟩ ⟨⟨⟨R3, Q3, V3⟩, h3, F3, ha3, c3⟩, p3⟩
      try simp only [uncurry_apply_pair] at p3
      try simp only [uncurry_apply_pair] at R3 Q3 V3 h3 F3 ha3 c3 ⊢
      have Z3 := ArmQIAt.ofDelR R3 Q3 V3.1.toVs
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
          Aeneas.Std.bind_ok]
        exact WP.spec_bind (Pₘ := fun _ => True) (WP.spec_bind (Pₘ := fun _ => True) ((WP.spec_ok _).2 trivial)
          fun _ _ => (WP.spec_ok _).2 trivial) fun _ _ => (WP.spec_ok _).2 ⟨Z3.1, Z3.2, R3.ty, p3, h3, R3.fu, by rw [R3.jv.ksb]; exact R3.irq, R3.jv.2⟩ -- audit:anon-ok (a post-state conjunction, not a record)
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
        have hT3 := h3.1.choose_spec.choose_spec.tcbs
        obtain ⟨hp3, hb3, -⟩ := tcs_conds_of_caifr hT3 ht F3 ha3 hprio2 hbind2 hunb2
        -- the invoked slot keeps its `Thread t` cap
        have hsl3 : slot ≠ slotIdx t layout.tcb.SLOT_FAULT_HANDLER := fun e => by
          have := hfh2; rw [← e, cs2] at this; exact not_noe_thread this
        have hsl2 : slot ≠ x2 := fun e => by
          have hcx : capA st s1 x2 = .Thread t := by rw [← e, k1.capA P.src]; exact hcs
          rw [hcx] at hvf
          exact not_tk_thread (vfh_tk hvf fun h => by cases h)
        have cs3 : capA st s3 slot = .Thread t := by rw [c3 slot P.src hsl3 hsl2]; exact cs2
        have hnt3 : ∀ k', H t = some k' → ∃ x ∈ OS, NamesA (capA st s3 x) t k' := fun k' hk => by
          have e : k' = .tcb := by rw [show H t = some .tcb from ht] at hk; exact (Option.some.inj hk).symm
          subst e
          exact ⟨slot, P.src, by rw [cs3]; exact names_thread⟩
        have hna3 : ∀ y ∈ H.tcbs, L.actionW s3 ≠ y := fun y hy => by
          rcases ha3 with e | e
          · rw [e]; exact hna2 y hy
          · rw [e]; exact fun e' => notT_small hT3 (by simp) (e' ▸ hy)
        have hti3 : t ≠ L.idleW s3 := fun e => (R3.sys.ci slot P.src).1 (by rw [cs3, e])
        have hq3 := h3.1.choose_spec.choose_spec
        have hbnd : (flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 → v ≠ 0#u64 → ∀ s4 : S,
            BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s4 →
            DMD st H Cs t s3 s4 → PFr st H.tcbs H.frame s3 s4 → (∀ y ∈ H.tcbs, L.actionW s4 ≠ y) →
            schedcontext.bind_tcb st ar s4 a3 v t ⦃ r => SspTO st H Cs OS Vc ia ie Ac s3 r.1 ⦄ := by
          -- the bind step
          intro hf hv0 s4 h4 d4 pf4 na4
          obtain ⟨hvS, ht0, hc0, hbA⟩ := hb3 hf hv0
          obtain ⟨b0, hcv⟩ := hspc hv0
          have hsc1 : x1 ≠ slotIdx t layout.tcb.SLOT_FAULT_HANDLER := fun e => by
            have := hfh2; rw [← e, k2.capA hO1, ← k1.capA hO1, hcv] at this; exact not_noe_sc this
          have hsc2 : x1 ≠ x2 := fun e => by
            rw [← e, hcv] at hvf
            exact not_tk_sc (vfh_tk hvf fun h => by cases h)
          have cv3 : capA st s3 x1 = .SchedContext v b0 := by
            rw [c3 x1 hO1 hsc1 hsc2, k2.capA hO1, ← k1.capA hO1]; exact hcv
          have hnv3 : ∀ k', H v = some k' → ∃ x ∈ OS, NamesA (capA st s3 x) v k' := fun k' hk => by
            obtain ⟨z, hz⟩ := hvS
            rw [hz] at hk
            cases hk
            exact ⟨x1, hO1, by rw [cv3]; exact names_sc⟩
          have hrv4 : L.mem s4 (runVcpuA t) = L.mem s3 (runVcpuA t) :=
            d4.w.mem_eq (field_aligned (K := 3672#u64) (hT3 t ht) (by simp) (by simp)) fun hb =>
              hb.elim (lnk_not_kw8 hq3 h3.2.2.1.1 h3.2.2.2.2.sub (fun _ he => he) ht (Or.inr (by simp))).1
                (lnk_not_kw8 (Es := EH H) hq3 h3.2.2.1.1 h3.2.2.2.2.sub (fun _ he => he) ht (Or.inr (by simp))).2
          refine WP.spec_mono (schedcontext.bind_tcb.dmv (Vc := Vc) I.del.arch a3 v t h4 h0 d4.sym d4.vr ht hvS hv0
            (by rw [pf4.sc t ht]; exact ht0) (by rw [pf4.sig _ (h3.2.2.1.1.fixW v hvS).1]; exact hc0)
            (fun hb => hbA (by rw [← pf4.st t ht]; exact hb)) (by rw [d4.idle]; exact fun e => hti3 e.symm)
            (fun hnz => by
              rw [hrv4] at hnz ⊢
              exact (R3.jv.2.run t ht).resolve_left hnz) (fun w hw => (R3.jv.2.obj w hw).1)) fun r hr => ?_
          have dd : DMV st H Cs Vc t v s3 r.1 := (DMD.toV (q := v) d4).trans hr.2
          exact ⟨hr.1, SysL.dfMDOV I.del.heap I.del.os I.del.vc (fun b hb => (R3.jv.2.w hb).2.1) h3 I.del.sca hnt3 hnv3
            R3.sys dd, dd.wo⟩
        have TQ := tcs_tailQO (Vc := Vc) a3 t mcp prio v flags I.del.heap I.del.os I.del.sca h3 R3.sys R3.sym ht
          hnt3 hna3 hti3 hp3 hbnd
        unfold tcsTailProg at TQ
        simp only [lift, Aeneas.Std.bind_ok] at TQ
        refine WP.spec_mono TQ fun r hr => ?_
        have hw := hr.2.2.mono fun _ h => SspWO.toW h
        have keep := ArmVsK.ofSspW I R3 hks P.core0 h3 hw
        have out := ArmQIAt.transZ Z3 V3 (ArmQIAt.ofSspW I R3 hks P.core0 h3 hw hr.2.1 hr.1) keep
        have vk := keep.1.vsKeep (R3.jv.ksb.symm ▸ I.del.vr) R3.fu
        exact ⟨out.1, out.2, I.tyk s3 r.2.1 R3.ty (R3.jv.ksb ▸ vk),
          keepΦ s3 r.2.1 p3 R3.jv.ksb (hr.2.2.1.trans R3.jv.ksb) (R3.jv.ksb ▸ vk) keep.2, hr.1, R3.fu.keepO keep.2,
          by rw [hr.2.2.1.trans R3.jv.ksb]; exact IrqN.oka I.del.irq R3.irq (OKA.of_osk keep.2),
          R3.jv.2.keepO (VKeepO.ofSspWO h3 I.del.os I.del.vc I.del.sca R3.jv.2 hr.2.2)⟩
    · rename_i hn
      exfalso; simp at hn hfl; exact hfl hn
  split
  · rename_i hne
    rw [capA_eq, bind_ok]
    refine WP.spec_bind (spec_eqv (P0.faults.valid_fault_handler.p0 (capA st s1 x2))) fun b hb => ?_
    split
    swap
    · qleafP
    rename_i hbt
    exact WP.spec_mono (run _ ssp_flags.2.1 (fun _ e => by rw [ei1, e] at hne; simp at hne) (hbt ▸ hb.1))
      fun r hr => by obtain ⟨r1, r2, r3⟩ := r; exact hr
  · rw [capA_eq, bind_ok]
    refine WP.spec_bind (spec_eqv (P0.faults.valid_fault_handler.p0 (capA st s1 x2))) fun b hb => ?_
    split
    swap
    · qleafP
    rename_i hbt
    exact WP.spec_mono (run _ ssp_flags.1 (fun hf => absurd ssp_flags.2.2.1 hf) (hbt ▸ hb.1))
      fun r hr => by obtain ⟨r1, r2, r3⟩ := r; exact hr

/-- The SetSchedParams walk with any state predicate `Φ` kept by the slot-and-table-keeping steps (`keep`) and by
the fault-handler install (`install`), with the end state's `BlkOK Ac`, `FrUb` and `IrqN` appended (`armQIPAt` is the
projection without them). -/
theorem tcb.decode_set_sched_params.armQIPAtX {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (Hy : ArmDecHyps st H Pt n s (.Thread t))
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1)
    {Φ : S → Prop} (hΦ : Φ s)
    (keepΦ : ∀ q r : S, Φ q → L.ksb q = L.ksb s → L.ksb r = L.ksb s → VsKeep st (L.ksb s) Pt q r →
      OSKeep st OS q r → Φ r)
    (install : ∀ (q : S) (a : A) (nc : capability.Cap) (src : U64), Φ q → DelR st H Cs OS Vc Ub Ac Ty ia ie s q →
      PoolR st OS s q → (ArmVsZ st H OS Vc s q ∧ FrC st OS s q) →
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q →
      NullOrEp H (capA st q (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) →
      (nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) → faults.valid_fault_handler nc = ok true → src ∈ OS →
      capA st q src = nc →
      tcb.install_tcb_cap st ar q a t slot layout.tcb.SLOT_FAULT_HANDLER nc src ⦃ r => Φ r.2.1 ⦄) :
    tcb.decode_set_sched_params st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ Ty r.2.1 ∧ Φ r.2.1 ∧ BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ∧ FrUb st Ub OS r.2.1 ∧ IrqN st (L.ksb r.2.1) r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode_set_sched_params.armQIPAtV I I hKZ hPI D P B Y hks hcap Hy.mcp Hy.cs (Hy.fh t rfl) h1 d1 ds1 vk1 hΦ keepΦ
    (fun q a nc src hq R _ => install q a nc src hq R))
    fun _ d => ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1⟩

/-- **The SetSchedParams walk with any state predicate `Φ`** (`armQIPAtX` without the end state's `BlkOK`, `FrUb`, `IrqN`). -/
theorem tcb.decode_set_sched_params.armQIPAt {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (Hy : ArmDecHyps st H Pt n s (.Thread t))
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1)
    {Φ : S → Prop} (hΦ : Φ s)
    (keepΦ : ∀ q r : S, Φ q → L.ksb q = L.ksb s → L.ksb r = L.ksb s → VsKeep st (L.ksb s) Pt q r →
      OSKeep st OS q r → Φ r)
    (install : ∀ (q : S) (a : A) (nc : capability.Cap) (src : U64), Φ q → DelR st H Cs OS Vc Ub Ac Ty ia ie s q →
      PoolR st OS s q → (ArmVsZ st H OS Vc s q ∧ FrC st OS s q) →
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q →
      NullOrEp H (capA st q (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) →
      (nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) → faults.valid_fault_handler nc = ok true → src ∈ OS →
      capA st q src = nc →
      tcb.install_tcb_cap st ar q a t slot layout.tcb.SLOT_FAULT_HANDLER nc src ⦃ r => Φ r.2.1 ⦄) :
    tcb.decode_set_sched_params st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ Ty r.2.1 ∧ Φ r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode_set_sched_params.armQIPAtX I hKZ hPI D P B Y hks hcap Hy h1 d1 ds1 vk1 hΦ keepΦ install)
    fun _ d => ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1⟩

set_option maxHeartbeats 4000000 in
/-- Shared SetSchedParams walk with its deletion typing retained for the S1A sibling post. -/
theorem tcb.decode_set_sched_params.armQITyAt {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (Hy : ArmDecHyps st H Pt n s (.Thread t))
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_sched_params st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ Ty r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode_set_sched_params.armQIPAt I hKZ hPI D P B Y hks hcap Hy h1 d1 ds1 vk1 (Φ := fun _ => True)
    trivial (fun _ _ _ _ _ _ _ => trivial)
    (fun q a nc src _ R Q Z blk hfh hnc _ hsrc _ => WP.spec_mono
      (tcb.install_tcb_cap.delRC I hKZ hPI R Q Z blk (D.cap.2.1 t rfl) P.src (fun _ => hsrc) hnc hfh)
      fun _ _ => trivial)) fun _ d => ⟨d.1, d.2.1, d.2.2.1⟩

/-- **SetSchedParams after the stall to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem tcb.decode_set_sched_params.armQIAt {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (Hy : ArmDecHyps st H Pt n s (.Thread t))
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_sched_params st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode_set_sched_params.armQITyAt I hKZ hPI D P B Y hks hcap Hy h1 d1 ds1 vk1)
    fun _ d => ⟨d.1, d.2.1⟩

set_option maxHeartbeats 2000000 in
/-- **TCB SetSchedParams to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem tcb.decode.sspQAt (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (Hy : ArmDecHyps st H Pt n s (.Thread t)) (hl : lbl = fl4_abi.label.TCBSetSchedParams) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 11
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_neS
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_set_sched_params.armQIAt I hKZ hPI D P B Y hks hcap Hy h1 d1 ds1 vk1

/-- **The Thread arm of `decode_invocation` at SetSchedParams to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.ssp_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (Hy : ArmDecHyps st H Pt n s (.Thread t)) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetSchedParams)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ :=
  syscall.decode_invocation.tcbG (Φ := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x)
    (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)) a len blk call don fp buf
    fun _ _ e => tcb.decode.sspQAt hA I hKZ hPI D P B Y hks hcap Hy (e.trans hl)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
