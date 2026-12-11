/-
P4 (DESIGN.md §9), x86_64 confidentiality **W23 S2 (1/3): the SC-cap `Call` pair with the reprogram flag set** (`ConfEntryScCapFlagX`, over `ConfEntryRegWrRustX` and `ConfEntrySendTX`; prefix `cwr_`).

The W21 `cwr_*` worlds have `reprogramTimer = false`; the finish of a syscall that leaves the root running needs the flag set (`ConfEntrySendTX`). So the Call chain runs on the flag-set worlds:
* spec: `cwr_sf c m` / `cwr_shf c m` = `cwr_s0` / `cwr_sh` with `reprogramTimer := true` (`cwr_sf_kheap`, `cwr_sf_cur`: same heap and current thread; `cwr_Rf`: `cewx2_R`);
* Rust: `cwr_wf c m` / `cwr_whf c m` = `cwr_w` / `cwr_wh` with the current core's `REPROGRAM` word written 1 (`JAtZ.reprogramJ`, as `cewt_reach_s0`); `cwr_reach_sf`, `cwr_reach_hf : JReachU40`, `cwr_wfne`;
* `cwr_inf`: the input conjunction (`PasRefined`, `ReadsEquivX`, `AffectsEquivX`, inequality) of the two flag-set worlds.
Named premises: none. No [J]/[P]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryRegWrRustX
import Fl4Proofs.P4.ConfEntrySendTX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

/-- The root-thread spec world of `cwr_s0` with the reprogram flag set. -/
def cwr_sf (c m : Word) : State Unit := { cwr_s0 c m with reprogramTimer := true }
/-- The hidden spec world of `cwr_sh` with the reprogram flag set. -/
def cwr_shf (c m : Word) : State Unit := { cwr_sh c m with reprogramTimer := true }
/-- `cwr_w` with the current core's `REPROGRAM` word written 1. -/
def cwr_wf (c m : U64) : WSt := wL.wr (cwr_w c m) (wL.nodeAt (cwr_w c m) (wL.cpu (cwr_w c m)) layout.node.REPROGRAM) 1#u64
/-- `cwr_wh` with the current core's `REPROGRAM` word written 1. -/
def cwr_whf (c m : U64) : WSt := wL.wr (cwr_wh c m) (wL.nodeAt (cwr_wh c m) (wL.cpu (cwr_wh c m)) layout.node.REPROGRAM) 1#u64

theorem cwr_sf_kheap (c m : Word) : (cwr_sf c m).kheap = (cwr_s0 c m).kheap := rfl
theorem cwr_shf_kheap (c m : Word) : (cwr_shf c m).kheap = (cwr_sh c m).kheap := rfl
theorem cwr_sf_cur (c m : Word) : (cwr_sf c m).curThread = (cwr_s0 c m).curThread := rfl
theorem cwr_shf_cur (c m : Word) : (cwr_shf c m).curThread = (cwr_sh c m).curThread := rfl

theorem cwr_Rf (c m : Word) : cewx2_R (cwr_sf c m) (cwr_shf c m) := by
  obtain ⟨a, r, h⟩ := cwr_R c m
  exact ⟨a, r, by rw [cwr_shf, cwr_sf, h]; rfl⟩

theorem cwr_cwf (c m : Word) : Cw (liftX (cwr_sf c m) xExt) := by
  have h := cwr_cw c m
  exact { cap := h.cap, st := h.st, bd := h.bd, tsc := h.tsc, sc := h.sc, obj := h.obj, cdt := h.cdt, asid := h.asid, irq := h.irq }

theorem cwr_cwHf (c m : Word) : Cw (liftX (cwr_shf c m) xExt) := by
  have h := cwr_cwH c m
  exact { cap := h.cap, st := h.st, bd := h.bd, tsc := h.tsc, sc := h.sc, obj := h.obj, cdt := h.cdt, asid := h.asid, irq := h.irq }

/-- **The input conjunction** of the two flag-set worlds. -/
def cwr_Inf (c m : Word) : Prop :=
  PasRefined aagWX (liftX (cwr_sf c m) xExt) ∧ PasRefined aagWX (liftX (cwr_shf c m) xExt) ∧
    ReadsEquivX aagWX (liftX (cwr_sf c m) xExt) (liftX (cwr_shf c m) xExt) ∧
    AffectsEquivX aagWX ExL.lo (liftX (cwr_sf c m) xExt) (liftX (cwr_shf c m) xExt) ∧ cwr_shf c m ≠ cwr_sf c m

theorem cwr_inf (c m : Word) : cwr_Inf c m :=
  ⟨cewx1_pasRefined (cwr_cwf c m), cewx1_pasRefined (cwr_cwHf c m), cewxc_reads (cwr_Rf c m) xExt rfl,
    cewxc_affects (cwr_Rf c m) xExt rfl, fun h => cwr_ne c m (by
      have := congrArg (fun σ : State Unit => ({ σ with reprogramTimer := false } : State Unit)) h
      exact this)⟩

theorem cwr_reach_sf (c m : U64) :
    JReachU40 (L := wL) JBoot.warI1 wAR ipiMR (cwr_wf c m) (cwr_sf c.bv m.bv).machineState (cwr_sf c.bv m.bv) := by
  have : VxE Zw1 := Zw1_vx
  have J0 := jAtZ_w1I1 JBootQ.σ1.machineState
  obtain ⟨V1, J1⟩ := rootWrJ J0 (t := rT) rT_mem cwr_hk1 cap_register c
  obtain ⟨V2, J2⟩ := rootWrJ J1 (t := rT) rT_mem (cwr_hk2 c.bv) msg_info_register m
  have J : JAtZ (L := wL) JBoot.warI1 wAR _ Hw1 Csw C1 (fun _ => []) Dw (cwr_wf c m) (cwr_sf c.bv m.bv).machineState (cwr_sf c.bv m.bv) :=
    J2.reprogramJ
  obtain ⟨X, IP, UT, GP, IV, DV, IC⟩ := cwr_start c.bv m.bv
  exact ⟨⟨⟨.start J inferInstance (by xfer X) (by xfer IP) ipiMR_σ1Q (by xfer UT), GP, IV, DV⟩, IC⟩, warI1_ioaRelQ1.frame rfl⟩ -- audit:anon-ok (JReachU40 is a conjunction)

theorem cwr_reach_hf (c m : U64) :
    JReachU40 (L := wL) JBoot.warI1 wAR ipiMR (cwr_whf c m) (cwr_shf c.bv m.bv).machineState (cwr_shf c.bv m.bv) := by
  have : VxE Zw1 := Zw1_vx
  have J0 := jAtZ_w1I1 JBootQ.σ1.machineState
  obtain ⟨V1, J1⟩ := rootWrJ J0 (t := rT) rT_mem cwr_hk1 cap_register c
  obtain ⟨V2, J2⟩ := rootWrJ J1 (t := rT) rT_mem (cwr_hk2 c.bv) msg_info_register m
  obtain ⟨V3, J3⟩ := fipJ J2 (Or.inl rfl) (cwr_hki c.bv m.bv)
  have J : JAtZ (L := wL) JBoot.warI1 wAR _ Hw1 Csw C1 (fun _ => []) Dw (cwr_whf c m) (cwr_shf c.bv m.bv).machineState (cwr_shf c.bv m.bv) :=
    J3.reprogramJ
  obtain ⟨X, IP, UT, GP, IV, DV, IC⟩ := cwr_startH c.bv m.bv
  exact ⟨⟨⟨.start J inferInstance (by xfer X) (by xfer IP) ipiMR_σ1Q (by xfer UT), GP, IV, DV⟩, IC⟩, warI1_ioaRelQ1.frame rfl⟩ -- audit:anon-ok (JReachU40 is a conjunction)

theorem cwr_wfne (c m : U64) : cwr_whf c m ≠ cwr_wf c m := fun h => by
  have : VxE Zw1 := Zw1_vx
  have J0 := jAtZ_w1I1 JBootQ.σ1.machineState
  obtain ⟨V1, J1⟩ := rootWrJ J0 (t := rT) rT_mem cwr_hk1 cap_register c
  obtain ⟨V2, J2⟩ := rootWrJ J1 (t := rT) rT_mem (cwr_hk2 c.bv) msg_info_register m
  obtain ⟨V3, J3⟩ := fipJ J2 (Or.inl rfl) (cwr_hki c.bv m.bv)
  have J2f : JAtZ (L := wL) JBoot.warI1 wAR _ Hw1 Csw C1 (fun _ => []) Dw (cwr_wf c m) (cwr_sf c.bv m.bv).machineState (cwr_sf c.bv m.bv) :=
    J2.reprogramJ
  have J3f : JAtZ (L := wL) JBoot.warI1 wAR _ Hw1 Csw C1 (fun _ => []) Dw (cwr_whf c m) (cwr_shf c.bv m.bv).machineState (cwr_shf c.bv m.bv) :=
    J3.reprogramJ
  have hk0 : (cwr_shf c.bv m.bv).kheap idT.bv = some (.tcb cwr_xi) := by
    rw [cwr_shf_kheap, cwr_sh, rwSt_kheap, Function.update_self]; rfl
  have hctT : idT ∈ (Zw1.mv Zw1.G V2).T := Or.inl rfl
  have hs0 := (J3f.xtop.irelK J3f.ks J3f.buf).1.toE.at_tcb (Or.inl rfl) hk0
  have hs := (J2f.xtop.irelK J2f.ks J2f.buf).1.toE.at_tcb hctT (cwr_hki c.bv m.bv)
  have e0 : (wL.mem (cwr_whf c m) (Endp.regA idT (regIdx Fl4Spec.Register.faultIP))).bv =
      cwr_xi.tcbArch.tcbContext.userRegs .faultIP := hs0.regs .faultIP
  have e1 : (wL.mem (cwr_wf c m) (Endp.regA idT (regIdx Fl4Spec.Register.faultIP))).bv =
      idleTcbV.tcbArch.tcbContext.userRegs .faultIP := hs.regs .faultIP
  rw [h] at e0
  exact idle_fip_ne (e0.symm.trans e1)

end

end Fl4Proofs.P4
