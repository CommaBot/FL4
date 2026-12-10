import Fl4ProofsA64.P1.S1aActEntTcbWrArm
import Fl4ProofsA64.P1.S1aActEntTcbWrAct
import Fl4ProofsA64.P1.S1aActArmEnt

/-!
P1 (aarch64, Wave 36 slot 2, leaf 1e): **`Send` / `NBSend` on the TCB `WriteRegisters` arm from the start-state facts** (`syscall.syscall.sendWr.entBA`).

The same assembly as `sendG2.entBA` with the arm `WriteRegsArm` over the `SnArmG2` gate (`WriteRegisters` is one of its labels):
* **`SnDecL.ofWriteRegs`**, **`InvLk.ofWriteRegs`**: the label gate and the lookups from the arm;
* **`InvDec.ofWriteRegs`**: the decode hook (`KDec.ofSnG2`, `writeRegsAct`, `writeRegsNP`; `call = false`);
* **`syscall.syscall.sendWr.entBA`**: `sendGen.entBA` instantiated (`hRun` = `WriteRegsArm.snRun`).

Premises: [P] `P0.ArchTotal`. No `[S]`/`[W]`/`[V?]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "ID" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  InvDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp

/-- **`WriteRegsArm` gives the label gate `SnDecL` over `SnArmG2`.** -/
theorem SnDecL.ofWriteRegs {s : S} {cptr : U64} (h : WriteRegsArm st s cptr) : SnDecL st SnArmG2 XnoneG s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨r1', t, buf', info', e', hlk, hcap, hi, hb, he, hl⟩ := h
  rw [er] at hlk
  cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  rw [ei] at hi; cases ok_inj_ff hi
  exact ⟨Or.inr ⟨t, rfl, Or.inr hl⟩, trivial⟩

/-- **`WriteRegsArm` gives the lookups.** -/
theorem InvLk.ofWriteRegs {s : S} {cptr : U64} (h : WriteRegsArm st s cptr) : InvLk st s cptr := by
  obtain ⟨r1, t, buf, info, e, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨r1, .Thread t, buf, info, e, h1, h2, h3, h4, h5⟩

set_option maxHeartbeats 8000000 in
/-- **The decode hook on the `WriteRegisters` arm** (`writeRegsAct` with `writeRegsNP`; the `Send` shape). -/
theorem InvDec.ofWriteRegs (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hDec : SnDecG2 st H Cs OS U Ac s cptr) (hs : SchedAct st s) (harm : WriteRegsArm st s cptr) (blk : Bool) :
    ID Ub s a cptr false blk false false := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp'⟩ := hDec r1 cap buf info e er ec ei eb er2
  have KD := KDec.ofSnG2 (a := a) hA D hDec false blk false false r1 cap buf info e length er ec ei eb er2
  obtain ⟨r1', t, buf', info', e', hlk, hcap, hi, hb, he, hl⟩ := harm
  rw [er] at hlk
  cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  rw [ei] at hi; cases ok_inj_ff hi
  refine WP.spec_mono (WP.spec_and (WP.spec_and KD
    (syscall.decode_invocation.writeRegsAct hA Dp hs a hl length r1.slot blk false false false buf))
    (syscall.decode_invocation.writeRegsNP (st := st) (ar := ar) hA s a hl blk false false false buf)) fun r h => ?_
  obtain ⟨r, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨hk, hsa⟩, hnp⟩ := h
  exact ⟨hk, hsa, hnp, fun hc => absurd hc (by simp)⟩

set_option maxHeartbeats 16000000 in
/-- **`Send` / `NBSend` on the `WriteRegisters` arm, from the start-state facts** (module docstring). -/
theorem syscall.syscall.sendWr.entBA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → WriteRegsArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ :=
  syscall.syscall.sendGen.entBA hA a hnum D Pz hU hC ni nvm hRV (G := SnArmG2)
    (Dec := fun s c => SnDecG2 st H Cs OS U Ac s c) (Arm := fun s c => WriteRegsArm st s c) hpre
    (fun h => SnDecL.ofWriteRegs h) (fun h => SnDecFull.toG2' h) (fun h => InvLk.ofWriteRegs h)
    (fun D2 Pz2 hLk2 harm => WriteRegsArm.snRun hA D2 Pz2 hLk2 harm)
    (fun h => syscall.syscall.sendG2.entK hA a hnum D Pz h hU) (fun D2 h _ _ _ _ => KDec.ofSnG2 hA D2 h _ _ _ _)
    (fun D2 hsa h harm => InvDec.ofWriteRegs hA D2 h hsa harm _)

end Fl4ProofsA64.P1.W7.R.ST
