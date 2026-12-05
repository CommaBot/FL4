/-
P3 (aarch64, A64-P3 Stage 4, line tcbregw): **TCB WriteRegisters at the record: the register writes**.

* **`JStage3A.writeRegs_stepA`**: both `write_registers` loops and the `FaultIP -> NextIP` copy, on a thread `dest`
  other than the current one, keep the record: the abstract state is the destination TCB with the exact register prefix
  (`tcbWritePrefixA`) and `NextIP` written. The writes are `PlainRegW` words (register range of a TCB in `Z.T`).

Named premises: [S] `hBuf` (the caller's argument buffer word is 0 or tracked in `Bf` with its spec buffer; same kind as
`readFpuA`'s `hbuf`), [J] `hVcpu` (the concrete bound-VCPU link, read at the entry state). New module.
-/
import Fl4ProofsA64.P3.TcbWriteBridgeA
import Fl4ProofsA64.P3.Stage3TcbRegWriteFrA
import Fl4ProofsA64.P3.TcbWriteViewA
import Fl4ProofsA64.P3.Stage3TcbWordsA
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **WriteRegisters' register writes at the record** (module docstring). -/
theorem JStage3A.writeRegs_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {dest buf count p : U64} {sbo : Option ObjRef} (ht : dest ∈ Z.T) (hne : dest ≠ L.curW s)
    {y src : Tcb} (hy : σ.kheap (specPtr dest) = some (.tcb y))
    (hsrc : σ.kheap (specPtr (L.curW s)) = some (.tcb src))
    (hBuf : match sbo with | none => buf = 0#u64 | some sb => (buf, sb) ∈ Bf ∧ buf ≠ 0#u64)
    (hVcpu : vcpu.bound st s dest = ok p) :
    let args := specArgA src.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory
    let y' := writeRegsTcbA (p != 0#u64) args y count.val
    (do
      let sGp ← (do
        let sFrame ← tcb.write_registers_loop0 st s dest buf (L.curW s) count 0#u64
        tcb.write_registers_loop1 st sFrame dest buf (L.curW s) count 0#u64)
      ok (L.wr sGp (Endp.regA dest layout.reg.NEXT_IP) (L.mem sGp (Endp.regA dest layout.reg.FAULT_IP)))) ⦃ s' =>
      WritesIn st s s' (PlainRegW Z.T) ∧ L.curW s' = L.curW s ∧
      BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
      (SysL st H Z.Cs OS ia ie s' → SymL st H Z.Cs s' → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' →
        J7A st (J7R2A st ar nA) Z H OS s' (updKSc σ (specPtr dest) (.tcb y')) m →
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
          s' a (updKSc σ (specPtr dest) (.tcb y')) m) ⦄ := by
  intro args y'
  have hP := J.iplaced
  have hT : TcbPlaced Z.T := hP.e.tcb
  have hc : L.curW s ∈ Z.T := J.sr.curT
  have V0 : TcbIpcViewsA st Z m κ N E Rp Bf stack s σ :=
    ⟨⟨Z.Q, Z.R, J.sr⟩, J.ntfn, J.ep, J.reply, J.mcp, J.yieldRel⟩
  have hViews := tcbWriteRegisters_viewsLoopA hP J.ipcPlace V0 (dest := dest) (caller := L.curW s) (buf := buf)
    (p := p) (count := count) (sbo := sbo) ht hc (Ne.symm hne) hy hsrc hBuf hVcpu
  have hPlain : (do
        let sFrame ← tcb.write_registers_loop0 st s dest buf (L.curW s) count 0#u64
        tcb.write_registers_loop1 st sFrame dest buf (L.curW s) count 0#u64) ⦃ sGp =>
        WritesIn st s sGp (PlainRegW Z.T) ⦄ :=
    WP.spec_bind (tcb.write_registers_loop0.plainA hT ht (WritesIn.refl _ _)) fun s1 w1 =>
      tcb.write_registers_loop1.plainA hT ht w1
  refine WP.spec_bind (WP.spec_and hViews hPlain) ?_
  rintro sGp ⟨V1, w1⟩
  set gp := tcbWritePrefixA (p != 0#u64) gpRegisters 19 args (tcbWritePrefixA (p != 0#u64) frameRegisters 2 args y
    (min frameRegisters.length count.val)) (min gpRegisters.length (count.val - 17)) with hgp
  have hk1 : (Notif.updK σ (specPtr dest) (.tcb gp)).kheap (specPtr dest) = some (.tcb gp) := by
    simp [Notif.updK]
  have hreg := (V1.ep.at_tcb ht hk1).regs .faultIP
  have hta : TcbAddr dest := hP.e.tcb dest ht
  have eN : layout.reg.NEXT_IP = regIdxA .nextIP := by
    unfold layout.reg.NEXT_IP layout.reg.ELR_EL1
    rfl
  have eF : layout.reg.FAULT_IP = regIdxA .faultIP := by
    unfold layout.reg.FAULT_IP
    rfl
  rw [eN, eF, WP.spec_ok]
  set v : U64 := L.mem sGp (Endp.regA dest (regIdxA .faultIP)) with hv
  have V2 := tcbRegWrite_viewsA hP J.ipcPlace V1 ht hk1 .nextIP v
  have hlt : (regIdxA .nextIP).val < 37 := regIdxA_lt _
  have al : Aligned (Endp.regA dest (regIdxA .nextIP)) := (Endp.regA_tf hta hlt).1
  have vb : (Endp.regA dest (regIdxA .nextIP)).val = dest.val + 256 + 8 * (regIdxA .nextIP).val :=
    Endp.regA_val hta hlt
  have wN : WritesIn st sGp (L.wr sGp (Endp.regA dest (regIdxA .nextIP)) v) (PlainRegW Z.T) :=
    (writesIn_wr al).mono fun b hb => ⟨dest, ht, by rw [hb, vb]; omega, by rw [hb, vb]; omega⟩
  have w := (w1.trans wN).mono fun b hb => hb.elim id id
  have w' : WritesIn st s (L.wr sGp (Endp.regA dest (regIdxA .nextIP)) v) (XferFoot H.tcbs ∅) := by
    rw [J.tcbs]; exact WritesIn.plain_xferA hT w
  have hblk := blk_rf (BXI.blk J.sys.ent.bxi) w'
  have blk' := hblk.1
  refine ⟨w, hblk.2.2.1, blk', fun sysl symL userOK j7 => ?_⟩
  have hy' : ({ y with tcbArch := y'.tcbArch } : Tcb) = y' := (writeRegsTcbA_arch _ _ _ _).symm
  have ey' : Notif.setReg gp .nextIP v.bv = y' := by
    show Notif.setReg gp .nextIP v.bv = Notif.setReg gp .nextIP (gp.tcbArch.tcbContext.userRegs .faultIP)
    rw [hreg]
  have eY : Notif.updK (Notif.updK σ (specPtr dest) (.tcb gp)) (specPtr dest) (.tcb (Notif.setReg gp .nextIP v.bv)) =
      updKSc σ (specPtr dest) (.tcb y') := by
    rw [ey']
    unfold Notif.updK updKSc
    simp only [Function.update_idem]
  have R := J.of_plainTcbA ht hy y'.tcbArch (by rw [← writeRegsTcbA_vcpu (p != 0#u64) args y count.val]) w blk' sysl symL
    userOK (by rw [hy']; exact j7) (by rw [hy', ← eY]; exact V2.ep) (by rw [hy', ← eY]; exact V2.ntfn)
  rw [hy'] at R
  exact R

end

end

end Fl4ProofsA64.P3
