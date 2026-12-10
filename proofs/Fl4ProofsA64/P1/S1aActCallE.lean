import Fl4ProofsA64.P1.S1aActSendEEnt
import Fl4ProofsA64.P1.S1aActCallEnt

/-!
P1 (aarch64, A64-P1 Wave-29 slot 4): **`SysCall` on an Endpoint cap, from the start-state facts.**

* **`EpArm.caRun`**: `CaRun` on the Endpoint-send arm (`handle_invocation.run_of_decC` over `decode_invocation.epSend`).
* **`InvDec.ofEpC`**: the decode hook with `call = true` (the arm returns `Ok`, so the `reply_error` clause is vacuous).
* **`syscall.syscall.callE.entBA`** / **`.entCA`**: `callGen.entBA` / `.entCA` (slot 5) over the arm fact `EpArm`.

No `[S]`; [P] `P0.ArchTotal`, [J] `RunVcpuInv`. New file only.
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

set_option maxHeartbeats 8000000 in
/-- **`CaRun` holds on the Endpoint-send arm**. -/
theorem EpArm.caRun (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hDec : LkDec st H Cs OS U Ac s cptr)
    (hK : KDc Ub s a cptr true true true false) (harm : EpArm st s cptr) :
    CaRun st ar H Cs OS Ac extra slot s a cptr := by
  obtain ⟨r1, e0, b, rv, g, gr, buf, info, e, hlk, hcap, hinfo, hbuf, hex⟩ := harm
  obtain ⟨Dp, Pp'⟩ := hDec r1 _ buf info e hlk hcap hinfo hbuf hex
  refine CaRun.of_run (syscall.handle_invocation.run_of_decC (extra' := e) (slot' := r1.slot) a cptr D Pz hlk hcap hinfo
    hbuf hex fun length => ?_)
  have dec := syscall.decode_invocation.epSend hA D Dp Pp' hcap a info.label length true true true false buf
  have arm := syscall.decode_invocation.ep_armV hA D.I Dp Pp' D.ch.sys D.ch.sym D.ch.hks hcap a info.label length
    true true true false buf
  have armS := syscall.decode_invocation.ep_armSAt hA D.I Dp Pp' D.ch.sys D.ch.sym D.ch.hks hcap a info.label length
    true true true false buf
  refine WP.spec_mono (KDec.and_post hK hlk hcap hinfo hbuf hex length
    (Q := fun r s1 _ => r = core.result.Result.Ok () ∧ RunVcpuInv st H.tcbs s1 ∧ SysL st H Cs OS ia ie s1 ∧
      XferSlots st OS s s1 ∧ L.ksb s1 = L.ksb s) ?_) fun r h => ?_
  · refine WP.spec_mono (WP.spec_and dec (WP.spec_and arm armS)) fun r h => ?_
    obtain ⟨r3, s1, a1⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨hr, hRV, -⟩, ha, hS⟩ := h
    obtain ⟨⟨hSys, -⟩, -, -, -, hvk, -⟩ := ha
    exact ⟨hr, hRV, hSys.1, hS.2.2.2, hvk.ksb⟩
  · obtain ⟨r3, s1, a1⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨hr, hRV, hSys, hX, hkb⟩, hk⟩ := h
    exact ⟨(fun e1 he => by rw [hr] at he; cases he), SysPlace.ofXfer Pp' hSys.sys.stz.1.1.mdbS hX hkb, hRV, hk⟩

set_option maxHeartbeats 8000000 in
/-- **The decode hook on the Endpoint-send arm, `SysCall` shape**. -/
theorem InvDec.ofEpC (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hKD : KDc Ub s a cptr true true true false) (hLk : LkDec st H Cs OS U Ac s cptr) (hs : SchedAct st s)
    (harm : EpArm st s cptr) : ID Ub s a cptr true true true false := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨Dp, Pp'⟩ := hLk r1 cap buf info e er ec ei eb er2
  obtain ⟨r1', e0, b, rv, g, gr, buf', info', e', hlk, hcap, -⟩ := harm
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  refine WP.spec_mono (WP.spec_and (hKD r1 _ buf info e length er ec ei eb er2)
    (syscall.decode_invocation.epSend hA D Dp Pp' ec a info.label length true true true false buf)) fun r h => ?_
  obtain ⟨r, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨hk, rfl, -, hsa⟩ := h
  exact ⟨hk, hsa hs, by simp, fun _ e2 he => by cases he⟩

set_option maxHeartbeats 16000000 in
/-- **`SysCall` on an Endpoint cap keeps `SchedAct` and gives `CurRun`**, from the start-state facts. -/
theorem syscall.syscall.callE.entBA (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → EpArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ :=
  syscall.syscall.callGen.entBA hA a D Pz hU hC ni nvm hRV (G := SnArmE)
    (Dec := fun s c => SnDecE st H Cs OS U Ac s c) (Arm := fun s c => EpArm st s c) hpre
    (fun h => SnDecL.ofEp h) (fun h => SnDecFull.toE h) (fun h => InvLk.ofEp h)
    (fun D2 Pz2 hLk2 hd harm => EpArm.caRun hA D2 Pz2 hLk2 (KDec.ofSnE hA D2 hd _ _ _ _) harm)
    (fun h => syscall.syscall.callE.entK hA a D Pz h hU) (fun D2 h _ _ _ _ => KDec.ofSnE hA D2 h _ _ _ _)
    (fun D2 hsa h harm => InvDec.ofEpC hA D2 (KDec.ofSnE hA D2 h _ _ _ _)
      (fun r1 cap buf info e x1 x2 x3 x4 x5 => let y := h r1 cap buf info e x1 x2 x3 x4 x5; ⟨y.2.1, y.2.2⟩) hsa harm)

set_option maxHeartbeats 16000000 in
/-- **`callE.entBA` plus [J] `RunVcpuInv` at the exit.** -/
theorem syscall.syscall.callE.entCA (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → EpArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.callGen.entCA hA a D Pz hU hC ni nvm hRV (G := SnArmE)
    (Dec := fun s c => SnDecE st H Cs OS U Ac s c) (Arm := fun s c => EpArm st s c) hpre
    (fun h => SnDecL.ofEp h) (fun h => SnDecFull.toE h)
    (fun D2 Pz2 hLk2 hd harm => EpArm.caRun hA D2 Pz2 hLk2 (KDec.ofSnE hA D2 hd _ _ _ _) harm)
    (fun D2 h _ _ _ _ => KDec.ofSnE hA D2 h _ _ _ _)
    (syscall.syscall.callE.entBA hA a D Pz hU hC ni nvm hRV hpre)

end Fl4ProofsA64.P1.W7.R.ST
