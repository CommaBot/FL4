/-
P4 (DESIGN.md §9), x86_64 confidentiality **single-register-write kit, the two Rust stores** (`ConfEntryRegWrRustX`, over `ConfEntryRegWrWorldX`).

**A witness-store module, not a closed non-interference theorem.** `cwr_w c m` is `JBootQ.w1` with the root TCB's `CAP` word written `c` and its `MSG_INFO` word written `m` (two `wL.wr`);
`cwr_wh c m` is the hidden store: the same with the idle TCB's `FAULT_IP` word written as the FaultIP step does. Their spec states are `cwr_s0 c.bv m.bv` / `cwr_sh c.bv m.bv`.
* `rootWrJ`: one register write of any `t ∈ Z.T` keeps `JAtZ` (`JAtZ.regWrJ` with `reg_wr_irelN`, which also covers `badge_register` = `cap_register` on x86);
  `fipJ`: the FaultIP write of the idle thread keeps `JAtZ` (`w1h_jAtZ`'s proof, for any `JAtZ` whose idle TCB is `idleTcbV`).
* `cwr_reach_s`, `cwr_reach_h : JReachU40` at both stores, for **every** `c m`; `cwr_wne`: the two stores differ.
Named premises: none. No [J]/[P]/[W]/[S].
-/
import Fl4Proofs.P4.ConfEntryRegWrWorldX
import Fl4Proofs.P4.ConfEntryWitPX

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

/-! ## One register write keeps `JAtZ` -/

/-- **A register write of any thread of the ghost set keeps `JAtZ`**. -/
theorem rootWrJ {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : WSt} {a : _}
    {σ : Fl4Spec.State Unit}
    (J : JAtZ (L := wL) JBoot.warI1 wAR Z H Cs Ac Lst D s a σ) {t : U64} (ht : t ∈ Z.T) {x : Fl4Spec.Tcb}
    (hk : σ.kheap t.bv = some (.tcb x)) (r : Fl4Spec.Register) (v : U64) :
    ∃ V, JAtZ (L := wL) JBoot.warI1 wAR (Z.mv Z.G V) H Cs Ac Lst D (wL.wr s (Endp.regA t (regIdx r)) v) a (rwSt σ t.bv x r v.bv) :=
  J.regWrJ ht hk r v (reg_wr_irelN J.ip (J.xtop.irelK J.ks J.buf) ht hk r v)

set_option maxHeartbeats 8000000 in
/-- **The FaultIP write of the idle thread keeps `JAtZ`** (`w1h_jAtZ`'s proof, for any `J` whose idle TCB is `idleTcbV`). -/
theorem fipJ {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : WSt} {a : _}
    {σ : Fl4Spec.State Unit}
    (J : JAtZ (L := wL) JBoot.warI1 wAR Z H Cs Ac Lst D s a σ) (hctT : idT ∈ Z.T)
    (hk : σ.kheap idT.bv = some (.tcb idleTcbV)) :
    ∃ V, JAtZ (L := wL) JBoot.warI1 wAR (Z.mv Z.G V) H Cs Ac Lst D
      (wL.wr s (Endp.regA idT layout.reg.FAULT_IP) (core.num.U64.wrapping_sub (wL.mem s (Endp.regA idT layout.reg.NEXT_IP)) 2#u64)) a
      (rwSt σ idT.bv idleTcbV .faultIP (idleTcbV.tcbArch.tcbContext.userRegs .nextIP - 2)) := by
  have hI := J.xtop.irelK J.ks J.buf
  have hxs := hI.1.toE.at_tcb hctT hk
  generalize hv : core.num.U64.wrapping_sub (wL.mem s (Endp.regA idT layout.reg.NEXT_IP)) 2#u64 = v
  have hvb : v.bv = idleTcbV.tcbArch.tcbContext.userRegs .nextIP - 2 := by
    rw [← hv, core.num.U64.wrapping_sub_bv_eq, ← hxs.regs .nextIP, regIdx_nextIP]; rfl
  have hX2 := reg_wr_irel J.ip hI hctT hk Fl4Spec.Register.faultIP (by decide) v
  rw [regIdx_faultIP] at hX2
  obtain ⟨V0, J0⟩ := J.regWrJ hctT hk Fl4Spec.Register.faultIP v (by rw [regIdx_faultIP]; exact hX2)
  rw [regIdx_faultIP, hvb] at J0
  exact ⟨V0, J0⟩

/-! ## The two stores -/

/-- **The root-thread store** with `CAP = c`, `MSG_INFO = m`. -/
def cwr_w (c m : U64) : WSt :=
  wL.wr (wL.wr JBootQ.w1 (Endp.regA rT (regIdx cap_register)) c) (Endp.regA rT (regIdx msg_info_register)) m

/-- **The hidden store**: `cwr_w` with the idle TCB's `FAULT_IP` word written. -/
def cwr_wh (c m : U64) : WSt :=
  wL.wr (cwr_w c m) (Endp.regA idT layout.reg.FAULT_IP)
    (core.num.U64.wrapping_sub (wL.mem (cwr_w c m) (Endp.regA idT layout.reg.NEXT_IP)) 2#u64)

/-- `JAtZ` at the root-thread store (the ghost sets are `Zw1` after two register writes). -/
theorem cwr_reach_s (c m : U64) :
    JReachU40 (L := wL) JBoot.warI1 wAR ipiMR (cwr_w c m) (cwr_s0 c.bv m.bv).machineState (cwr_s0 c.bv m.bv) := by
  have : VxE Zw1 := Zw1_vx
  have J0 := jAtZ_w1I1 JBootQ.σ1.machineState
  obtain ⟨V1, J1⟩ := rootWrJ J0 (t := rT) rT_mem cwr_hk1 cap_register c
  obtain ⟨V2, J2⟩ := rootWrJ J1 (t := rT) rT_mem (cwr_hk2 c.bv) msg_info_register m
  obtain ⟨X, IP, UT, GP, IV, DV, IC⟩ := cwr_start c.bv m.bv
  exact ⟨⟨⟨.start J2 inferInstance X IP ipiMR_σ1Q UT, GP, IV, DV⟩, IC⟩, warI1_ioaRelQ1.frame rfl⟩

/-- `JAtZ` at the hidden store, and the two stores differ. -/
theorem cwr_reach_h (c m : U64) :
    JReachU40 (L := wL) JBoot.warI1 wAR ipiMR (cwr_wh c m) (cwr_sh c.bv m.bv).machineState (cwr_sh c.bv m.bv) := by
  have : VxE Zw1 := Zw1_vx
  have J0 := jAtZ_w1I1 JBootQ.σ1.machineState
  obtain ⟨V1, J1⟩ := rootWrJ J0 (t := rT) rT_mem cwr_hk1 cap_register c
  obtain ⟨V2, J2⟩ := rootWrJ J1 (t := rT) rT_mem (cwr_hk2 c.bv) msg_info_register m
  obtain ⟨V3, J3⟩ := fipJ J2 (Or.inl rfl) (cwr_hki c.bv m.bv)
  obtain ⟨X, IP, UT, GP, IV, DV, IC⟩ := cwr_startH c.bv m.bv
  exact ⟨⟨⟨.start J3 inferInstance X IP ipiMR_σ1Q UT, GP, IV, DV⟩, IC⟩, warI1_ioaRelQ1.frame rfl⟩

theorem cwr_wne (c m : U64) : cwr_wh c m ≠ cwr_w c m := fun h => by
  have : VxE Zw1 := Zw1_vx
  have J0 := jAtZ_w1I1 JBootQ.σ1.machineState
  obtain ⟨V1, J1⟩ := rootWrJ J0 (t := rT) rT_mem cwr_hk1 cap_register c
  obtain ⟨V2, J2⟩ := rootWrJ J1 (t := rT) rT_mem (cwr_hk2 c.bv) msg_info_register m
  obtain ⟨V3, J3⟩ := fipJ J2 (Or.inl rfl) (cwr_hki c.bv m.bv)
  have hk0 : (cwr_sh c.bv m.bv).kheap idT.bv = some (.tcb cwr_xi) := by
    rw [cwr_sh, rwSt_kheap, Function.update_self]; rfl
  have hctT : idT ∈ (Zw1.mv Zw1.G V2).T := Or.inl rfl
  have hs0 := (J3.xtop.irelK J3.ks J3.buf).1.toE.at_tcb (Or.inl rfl) hk0
  have hs := (J2.xtop.irelK J2.ks J2.buf).1.toE.at_tcb hctT (cwr_hki c.bv m.bv)
  have e0 : (wL.mem (cwr_wh c m) (Endp.regA idT (regIdx Fl4Spec.Register.faultIP))).bv =
      cwr_xi.tcbArch.tcbContext.userRegs .faultIP := hs0.regs .faultIP
  have e1 : (wL.mem (cwr_w c m) (Endp.regA idT (regIdx Fl4Spec.Register.faultIP))).bv =
      idleTcbV.tcbArch.tcbContext.userRegs .faultIP := hs.regs .faultIP
  rw [h] at e0
  exact idle_fip_ne (e0.symm.trans e1)

end

end Fl4Proofs.P4
