/-
P4 (DESIGN.md §9), x86_64 confidentiality **W23 S1 block C (1/2): the SC-cap `Call` world after the entry's `FaultIP` write** (`ConfEntryScCapWorldFX`, over `ConfEntryScCapEvX`; prefix `cwr_`).

**A spec-side world module, not a closed theorem.** The flag worlds `cwr_sf c m` / `cwr_shf c m` (`cwr_s0` / `cwr_sh` with `reprogramTimer := true`) are Slot 2's (`ConfEntryScCapFlagX`).
* `cwr_xF`: the root TCB of the two worlds after the entry's `FaultIP` write. `cwr_J_fip`: `ScbH σ (cwr_xr …) rootScV 0` at any state of the entry shape gives `ScbH w.2 cwr_xF rootScV 0` at every outcome of the `FaultIP` write
  (`cap_register` / `msg_info_register` / buffer / CNode / SC facts are untouched by it). `cwr_J_R`, `cwr_J_ts`: that `ScbH` moves along the lockstep relation `cewx2_R` and the clock read.
* `cwr_sc_hsc`, `cwr_sc_act`: the root TCB's `tcbSchedContext = some rS` and `scActive rootScV` that `sce_E` needs.
* `cwr_E`: the entry invariant `cewu_E` at the flag world (`cewt_E` plus two register writes, `cewk_E_upd`).
Named premises: none. No [J]/[P]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryScCapEvX
import Fl4Proofs.P4.ConfEntryScCapFlagX
import Fl4Proofs.P4.ConfEntryCallX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

/-- **The root TCB of the two worlds after the entry's `FaultIP` write.** -/
def cwr_xF : Tcb :=
  { cwr_xr scl_c scl_m with tcbArch := archTcbContextSet (cewk_fipUc (archTcbContextGet (cwr_xr scl_c scl_m).tcbArch)) (cwr_xr scl_c scl_m).tcbArch }

/-- `ScbH` only reads the heap and the current thread. -/
theorem cwr_J_kc {σ σ' : State Unit} {x : Tcb} {c : SchedContext} {n : Nat} (h : ScbH σ x c n)
    (hk : σ'.kheap = σ.kheap) (hc : σ'.curThread = σ.curThread) : ScbH σ' x c n :=
  { cur := by rw [hc]; exact h.cur
    tcb := by rw [hk]; exact h.tcb
    ctab := h.ctab
    capReg := h.capReg
    msgReg := h.msgReg
    buf0 := h.buf0
    buf1 := h.buf1
    slot := by rw [hk]; exact h.slot
    sc := by rw [hk]; exact h.sc }

/-- **`ScbH` at every outcome of the `FaultIP` write** (the TCB is `cwr_xF`; nothing else changes). -/
theorem cwr_J_fip {s : State Unit} (h : ScbH s (cwr_xr scl_c scl_m) rootScV 0) :
    ∀ w ∈ (fl4SyscallFaultIP s.curThread s).1, ScbH w.2 cwr_xF rootScV 0 := by
  intro w hw
  have hk : s.kheap s.curThread = some (.tcb (cwr_xr scl_c scl_m)) := by rw [h.cur]; exact h.tcb
  have ew := cewk_fip_out hk w hw
  have hn1 : cap_register ≠ faultRegister := by decide
  have hn2 : msg_info_register ≠ faultRegister := by decide
  have hT : Function.update s.kheap s.curThread (some (.tcb cwr_xF)) rT.bv = some (.tcb cwr_xF) := by
    rw [h.cur, Function.update_self]
  rw [ew]
  refine { cur := h.cur, tcb := hT, ctab := h.ctab, capReg := ?_, msgReg := ?_, buf0 := h.buf0, buf1 := h.buf1, slot := ?_, sc := ?_ }
  · simpa [cwr_xF, archTcbContextSet, archTcbContextGet, cewk_fipUc, Function.update_apply, hn1] using h.capReg
  · simpa [cwr_xF, archTcbContextSet, archTcbContextGet, cewk_fipUc, Function.update_apply, hn2] using h.msgReg
  · show capOpt (Function.update s.kheap s.curThread _ rC.bv) [true] = _
    rw [h.cur, Function.update_of_ne (by decide)]; exact h.slot
  · show Function.update s.kheap s.curThread _ rS.bv = _
    rw [h.cur, Function.update_of_ne (by decide)]; exact h.sc

/-- `ScbH` moves along the lockstep relation (the idle TCB is the only thing `cewx2_R` changes). -/
theorem cwr_J_R {s t : State Unit} {x : Tcb} {c : SchedContext} {n : Nat} (hR : cewx2_R s t) (h : ScbH s x c n) : ScbH t x c n :=
  { cur := by obtain ⟨a, r, rfl⟩ := hR; exact h.cur
    tcb := by rw [cewxc_kh_ne hR (by decide)]; exact h.tcb
    ctab := h.ctab
    capReg := h.capReg
    msgReg := h.msgReg
    buf0 := h.buf0
    buf1 := h.buf1
    slot := by rw [cewxc_kh_ne hR (by decide)]; exact h.slot
    sc := by rw [cewxc_kh_ne hR (by decide)]; exact h.sc }

/-- `ScbH` survives the clock read. -/
theorem cwr_J_ts (hnd : numDomains = 1) {s : State Unit} {x : Tcb} {c : SchedContext} {n : Nat} (h : ScbH s x c n) :
    ∀ y ∈ (updateTimeStamp s).1, ScbH y.2 x c n := by
  intro y hy
  obtain ⟨ms, c', k, e⟩ := cewu_ts_out hnd s y hy
  rw [e]
  exact cwr_J_kc h rfl rfl

theorem cwr_sc_hsc : cwr_xF.tcbSchedContext = some rS.bv := rfl

theorem cwr_sc_act : scActive rootScV = true := by decide

/-! ## The entry invariant at the flag world -/

theorem cwr_E_rw {σ : State Unit} (hE : cewu_E σ) {x : Tcb} (hT : σ.kheap rT.bv = some (.tcb x)) (r : Register) (v : Word) :
    cewu_E (rwSt σ rT.bv x r v) := by
  have hk : σ.kheap σ.curThread = some (.tcb x) := by rw [hE.cur]; exact hT
  have e : rwSt σ rT.bv x r v =
      { σ with kheap := Function.update σ.kheap σ.curThread (some (.tcb { x with tcbArch := (Notif.setReg x r v).tcbArch })) } := by
    simp [rwSt, Notif.updK, Notif.setReg, hE.cur]
  rw [e]
  exact cewk_E_upd hE hk _

theorem cwr_E (c m : Word) : cewu_E (cwr_sf c m) := by
  have e : cwr_sf c m = rwSt (rwSt cewt_s0 rT.bv rootTcbV cap_register c) rT.bv (cwr_x1 c) msg_info_register m := rfl
  have h0 : cewt_s0.kheap rT.bv = some (.tcb rootTcbV) := cwr_hk1
  have h1 : (rwSt cewt_s0 rT.bv rootTcbV cap_register c).kheap rT.bv = some (.tcb (cwr_x1 c)) := by
    rw [rwSt_kheap, Function.update_self]; rfl
  rw [e]
  exact cwr_E_rw (cwr_E_rw cewt_E h0 _ _) h1 _ _

/-- `ScbH` at the two flag worlds (before the `FaultIP` write). -/
theorem cwr_H0 : ScbH (cwr_sf scl_c scl_m) (cwr_xr scl_c scl_m) rootScV 0 := cwr_J_kc scb_H0 rfl rfl

end

end Fl4Proofs.P4
