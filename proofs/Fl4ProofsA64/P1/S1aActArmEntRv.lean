import Fl4ProofsA64.P1.S1aActArmEnt
import Fl4ProofsA64.P1.S1aActSendRv
/-!
P1 (aarch64, A64-P1 Wave-28 slot 2): **`RunVcpuInv` at the exit of the arm entries**.

`syscall.syscall.sendC.entCA`, `sendC3.entCA`, `sendG2.entCA`: `sendGen.entCA` (Slot 1's `S1aActSendRv`) over the arm families of
`S1aActArmEnt`; the conclusion of the matching `entBA` (`S1aStepEnt ∧ SchedAct ∧ CurRun`) plus `RunVcpuInv` at the exit. The hooks are
those of the `entBA` instances.

**Premises**: [P] `P0.ArchTotal`; [J] `RunVcpuInv` at the start. No `[S]`. New file only. Not built on its own: it needs Slot 1's
`S1aActRv` (which needs the rebuilt middle graph).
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

set_option maxHeartbeats 16000000 in
/-- **`sendC3.entBA` plus `RunVcpuInv` at the exit.** -/
theorem syscall.syscall.sendC3.entCA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr →
              NtfnArm st s2 cptr ∨ CnCpArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.sendGen.entCA hA a hnum D Pz hU hC ni nvm hRV (G := SnArmC3) (Post := fun s' => S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') 
    (Dec := fun s c => SnDecC3' st H Cs OS U Ac s c) (Arm := fun s c => NtfnArm st s c ∨ CnCpArm st s c) hpre
    (fun h => h.elim (fun hn => SnDecL.ofNtfn hn fun nn b rv l => Or.inl (Or.inl (Or.inl ⟨nn, b, true, rv, rfl⟩)))
      fun hc => SnDecL.ofCnCp hc fun p r g b l hl => Or.inr ⟨p, r, g, b, rfl, hl.elim Or.inl fun h => Or.inr (Or.inl h)⟩)
    (fun h => SnDecFull.toC3' h)
    (fun D2 Pz2 hLk2 harm => harm.elim (fun h => NtfnArm.snRun hA D2 Pz2 hLk2 h)
      fun h => CnCpArm.snRun D2 Pz2 hLk2 h)
    (fun D2 h _ _ _ _ => KDec.ofSnC3' hA D2 h _ _ _ _)
    (syscall.syscall.sendC3.entBA hA a hnum D Pz hU hC ni nvm hRV hpre)

set_option maxHeartbeats 16000000 in
/-- **`sendC.entBA` plus `RunVcpuInv` at the exit.** -/
theorem syscall.syscall.sendC.entCA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr →
              NtfnArm st s2 cptr ∨ CnCpArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.sendGen.entCA hA a hnum D Pz hU hC ni nvm hRV (G := SnArmC) (Post := fun s' => S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') 
    (Dec := fun s c => SnDecC' st H Cs OS U Ac s c) (Arm := fun s c => NtfnArm st s c ∨ CnCpArm st s c) hpre
    (fun h => h.elim (fun hn => SnDecL.ofNtfn hn fun nn b rv l => Or.inl (Or.inl (Or.inl ⟨nn, b, true, rv, rfl⟩)))
      fun hc => SnDecL.ofCnCp hc fun p r g b l hl => Or.inr ⟨p, r, g, b, rfl, hl⟩)
    (fun h => SnDecFull.toC' h)
    (fun D2 Pz2 hLk2 harm => harm.elim (fun h => NtfnArm.snRun hA D2 Pz2 hLk2 h)
      fun h => CnCpArm.snRun D2 Pz2 hLk2 h)
    (fun D2 h _ _ _ _ => KDec.ofSnC' hA D2 h _ _ _ _)
    (syscall.syscall.sendC.entBA hA a hnum D Pz hU hC ni nvm hRV hpre)

set_option maxHeartbeats 16000000 in
/-- **`sendG2.entBA` plus `RunVcpuInv` at the exit.** -/
theorem syscall.syscall.sendG2.entCA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr →
              NtfnArm st s2 cptr ∨ G2Arm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.sendGen.entCA hA a hnum D Pz hU hC ni nvm hRV (G := SnArmG2) (Post := fun s' => S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') 
    (Dec := fun s c => SnDecG2 st H Cs OS U Ac s c) (Arm := fun s c => NtfnArm st s c ∨ G2Arm st s c) hpre
    (fun h => h.elim
      (fun hn => SnDecL.ofNtfn hn fun nn b rv l => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨nn, b, true, rv, rfl⟩)))))
      SnDecL.ofG2)
    (fun h => SnDecFull.toG2' h)
    (fun D2 Pz2 hLk2 harm => harm.elim (fun h => NtfnArm.snRun hA D2 Pz2 hLk2 h)
      fun h => h.elim (fun h => TlsArm.snRun hA D2 Pz2 hLk2 h)
        fun h => h.elim (fun h => FlagsArm.snRun hA D2 Pz2 hLk2 h) fun h => DomainArm.snRun hA D2 Pz2 hLk2 h)
    (fun D2 h _ _ _ _ => KDec.ofSnG2 hA D2 h _ _ _ _)
    (syscall.syscall.sendG2.entBA hA a hnum D Pz hU hC ni nvm hRV hpre)

end Fl4ProofsA64.P1.W7.R.ST
