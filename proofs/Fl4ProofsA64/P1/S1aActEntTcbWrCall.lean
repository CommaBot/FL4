import Fl4ProofsA64.P1.S1aActEntTcbWrEnt
import Fl4ProofsA64.P1.S1aActEntDFam
import Fl4ProofsA64.P1.S1aActCallEnt

/-!
P1 (aarch64, Wave 36 slot 2, leaf 1f): **the `WriteRegisters` arm's `SysCall` shape and both `.entD` entries** (the chain at the exit).

* **`WriteRegsArm.caRun`**, **`InvDec.ofWriteRegsC`**: `CaRun` and the decode hook with `call = true` (`TlsArm.caRun` / `InvDec.ofG2C`'s `SetTLSBase` case with `writeRegs_postRv` / `writeRegsAct` / `writeRegsNP`).
* **`syscall.syscall.callWr.entBA`**: `callGen.entBA` instantiated; **`sendWr.entD`**, **`callWr.entD`**: `S1aStepEnt`, `SchedAct`, `CurRun`, [J] `RunVcpuInv` and the chain at the exit
  (the `sendG2.entD` / `callG2.entD` assembly with `Arm := WriteRegsArm`).

Premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` at the start. No `[S]`/`[W]`/`[V?]`. New file only.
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
local notation "KDc" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp
local notation "ID" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  InvDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp
set_option quotPrecheck false in
local notation "ED" s':max =>
  ((S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
    ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s')
local notation "SendNum" number:max blk:max =>
  ((number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))

/-- **`CaRun` holds on the `WriteRegisters` arm**. -/
theorem WriteRegsArm.caRun (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hDec : LkDec st H Cs OS U Ac s cptr)
    (hK : KDc Ub s a cptr true true true false) (harm : WriteRegsArm st s cptr) :
    CaRun st ar H Cs OS Ac extra slot s a cptr := by
  obtain ⟨r1, t, buf, info, e, hlk, hcap, hinfo, hbuf, hex, hlbl⟩ := harm
  obtain ⟨Dp, Pp'⟩ := hDec r1 _ buf info e hlk hcap hinfo hbuf hex
  refine CaRun.of_run (syscall.handle_invocation.run_of_decC (extra' := e) (slot' := r1.slot) a cptr D Pz hlk hcap hinfo hbuf hex
    fun length => ?_)
  exact WP.spec_mono (KDec.and_post hK hlk hcap hinfo hbuf hex length
    (syscall.decode_invocation.writeRegs_postRv hA D.I Dp Pp' D.ch.sys D.ch.sym D.ch.hks hcap a hlbl length true true true false buf))
    fun r h => by
    obtain ⟨_, _, _⟩ := r; exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩

set_option maxHeartbeats 8000000 in
/-- **The decode hook on the `WriteRegisters` arm, `SysCall` shape** (`InvDec.ofWriteRegs` with `call = true`). -/
theorem InvDec.ofWriteRegsC (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hDec : SnDecG2 st H Cs OS U Ac s cptr) (hs : SchedAct st s) (harm : WriteRegsArm st s cptr) :
    ID Ub s a cptr true true true false := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp'⟩ := hDec r1 cap buf info e er ec ei eb er2
  have KD := KDec.ofSnG2 (a := a) hA D hDec true true true false r1 cap buf info e length er ec ei eb er2
  obtain ⟨r1', t, buf', info', e', hlk, hcap, hi, hb, he, hl⟩ := harm
  rw [er] at hlk
  cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  rw [ei] at hi; cases ok_inj_ff hi
  refine WP.spec_mono (WP.spec_and (WP.spec_and KD
    (syscall.decode_invocation.writeRegsAct hA Dp hs a hl length r1.slot true true true false buf))
    (syscall.decode_invocation.writeRegsNP (st := st) (ar := ar) hA s a hl true true true false buf)) fun r h => ?_
  obtain ⟨r, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨hk, hsa⟩, hnp⟩ := h
  exact ⟨hk, hsa, hnp, fun _ e2 _ => InvDec.replyC D hk hsa e2⟩

set_option maxHeartbeats 16000000 in
/-- **`SysCall` on the `WriteRegisters` arm, from the start-state facts.** -/
theorem syscall.syscall.callWr.entBA (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → WriteRegsArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ :=
  syscall.syscall.callGen.entBA hA a D Pz hU hC ni nvm hRV (G := SnArmG2)
    (Dec := fun s c => SnDecG2 st H Cs OS U Ac s c) (Arm := fun s c => WriteRegsArm st s c) hpre
    (fun h => SnDecL.ofWriteRegs h) (fun h => SnDecFull.toG2' h) (fun h => InvLk.ofWriteRegs h)
    (fun D2 Pz2 hLk2 hd harm => WriteRegsArm.caRun hA D2 Pz2 hLk2 (KDec.ofSnG2 hA D2 hd _ _ _ _) harm)
    (fun h => syscall.syscall.callG2.entK hA a D Pz h hU) (fun D2 h _ _ _ _ => KDec.ofSnG2 hA D2 h _ _ _ _)
    (fun D2 hsa h harm => InvDec.ofWriteRegsC hA D2 h hsa harm)

set_option maxHeartbeats 16000000 in
/-- **`Send` / `NBSend` on the `WriteRegisters` arm with the chain at the exit.** -/
theorem syscall.syscall.sendWr.entD (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : SendNum number blk) (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (S1aCapArm st fun s c => WriteRegsArm st s c)) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ED s' ⦄ :=
  syscall.syscall.sendGen.entD hA a hnum D Pz hU hC ni nvm hRV (G := SnArmG2)
    (Dec := fun s c => SnDecG2 st H Cs OS U Ac s c) (Arm := fun s c => WriteRegsArm st s c) hpre
    (fun h => SnDecL.ofWriteRegs h) (fun h => SnDecFull.toG2' h)
    (fun D2 Pz2 hLk2 harm => WriteRegsArm.snRun hA D2 Pz2 hLk2 harm)
    (fun D2 h _ _ _ _ => KDec.ofSnG2 hA D2 h _ _ _ _)
    (syscall.syscall.sendWr.entBA hA a hnum D Pz hU hC ni nvm hRV hpre)

set_option maxHeartbeats 16000000 in
/-- **`SysCall` on the `WriteRegisters` arm with the chain at the exit.** -/
theorem syscall.syscall.callWr.entD (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (S1aCapArm st fun s c => WriteRegsArm st s c)) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => ED s' ⦄ :=
  syscall.syscall.callGen.entD hA a D Pz hU hC ni nvm hRV (G := SnArmG2)
    (Dec := fun s c => SnDecG2 st H Cs OS U Ac s c) (Arm := fun s c => WriteRegsArm st s c) hpre
    (fun h => SnDecL.ofWriteRegs h) (fun h => SnDecFull.toG2' h)
    (fun D2 Pz2 hLk2 hd harm => WriteRegsArm.caRun hA D2 Pz2 hLk2 (KDec.ofSnG2 hA D2 hd _ _ _ _) harm)
    (fun D2 h _ _ _ _ => KDec.ofSnG2 hA D2 h _ _ _ _)
    (syscall.syscall.callWr.entBA hA a D Pz hU hC ni nvm hRV hpre)

end Fl4ProofsA64.P1.W7.R.ST
