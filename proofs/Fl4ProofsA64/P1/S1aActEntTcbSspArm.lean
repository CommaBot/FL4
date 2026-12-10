import Fl4ProofsA64.P1.S1aActEntTcbSspAct
import Fl4ProofsA64.P1.S1aActEntTcbWrCall
import Fl4ProofsA64.P1.S1aSeamSspPost
import Fl4ProofsA64.P1.S1aSeamKDec
import Fl4ProofsA64.P1.S1aSnDecMinIS

/-!
P1 (aarch64, Wave 36 slot 2, leaf 2b): **TCB `SetSchedParams` as a D-layer arm** (`Send` / `NBSend` / `Call`, any budget-sufficient entry state).

* **`SspArm st H s cptr`**: the lookups succeed on a `Thread` cap, the label is `TCBSetSchedParams`, and the per-run tail facts: the target's old fault-handler slot holds `Null` or an endpoint
  (`NullOrEp`), every TCB's `MCP` is below 256 (`SnMcp`) — both **[S]** (P3's joint invariants, `XIS`) — and the target runs no VCPU (`RUN_VCPU t = 0`: `bind_tcb.schedAct`'s premise, which `RunVcpuInv` does not give).
* **`SnDecL.ofSsp`**, **`InvLk.ofSsp`**, **`SspArm.snRun` / `.caRun`** (`ssp_post` through `run_of_dec`), **`InvDec.ofSsp` / `.ofSspC`** (`ssp_postE` with `E := SspE`: `SchedAct` and the target's `RUN_VCPU` word kept by the stall, the restart, the install,
  `set_mcp`, `set_priority`, `unbind_tcb`, `bind_tcb`).
* **`syscall.syscall.sspS.entBA` / `sspC.entBA` / `entD`**: `sendGen`/`callGen` instantiated over the `SnArmIS` gate with the tail `XIS`; the IS chain is at `n = hPl.ipa`, taken as the **[P]** premise `∃ hPl : ArchPlat ar, n = hPl.ipa`.

Premises: [P] `P0.ArchTotal`, `ArchPlat`; [S] `NullOrEp`, `SnMcp` (inside `SspArm`); [J] `RunVcpuInv` at the start; the arm's `RUN_VCPU t = 0`. New file only.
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
set_option quotPrecheck false in
local notation "ED" s':max =>
  ((S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
    ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s')
local notation "SendNum" number:max blk:max =>
  ((number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))

variable (st) in
/-- **The arm**: lookups, a `Thread` cap, label `TCBSetSchedParams`, the `[S]` tail facts and the target's `RUN_VCPU = 0` (module docstring). -/
def SspArm (H : Heap) (s : S) (cptr : U64) : Prop :=
  ∃ r1 t buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) ∧
    obj.Slot.cap st r1.slot s = ok (.Thread t) ∧ msg.msg_info st s (L.curW s) = ok info ∧
    msg.lookup_ipc_buffer st s false (L.curW s) = ok buf ∧
    ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) ∧
    info.label = fl4_abi.label.TCBSetSchedParams ∧
    NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) ∧ SnMcp st H s ∧ L.mem s (runVcpuA t) = 0#u64

/-- **`SspArm` gives the label gate `SnDecL` over `SnArmIS` with the tail `XIS`.** -/
theorem SnDecL.ofSsp {s : S} {cptr : U64} (h : SspArm st H s cptr) : SnDecL st SnArmIS (XIS st H) s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨r1', t, buf', info', e', hlk, hcap, hi, hb, he, hl, hfh, hmcp, -⟩ := h
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  rw [ei] at hi; cases ok_inj_ff hi
  refine ⟨Or.inr ⟨t, rfl, hl⟩, fun t' _ hl' => absurd (hl.symm.trans hl') (lbl_ne_of_val (by
    simp [fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint])), fun t' h' _ => ?_⟩
  cases h'
  exact ⟨hfh, hmcp⟩

/-- **`SspArm` gives the lookups.** -/
theorem InvLk.ofSsp {s : S} {cptr : U64} (h : SspArm st H s cptr) : InvLk st s cptr := by
  obtain ⟨r1, t, buf, info, e, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨r1, .Thread t, buf, info, e, h1, h2, h3, h4, h5⟩

/-- **`handle_invocation` on the `SetSchedParams` arm, `Send` / `NBSend` shape.** -/
theorem syscall.handle_invocation.ssp.run (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A) (cptr : U64) (blk don : Bool)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hDec : LkDec st H Cs OS U Ac s cptr) (harm : SspArm st H s cptr) :
    syscall.handle_invocation st ar s a false blk don false cptr ⦃ r s1 _ => r = core.result.Result.Ok () ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄ := by
  obtain ⟨r1, t, buf, info, e, hlk, hcap, hinfo, hbuf, hex, hlbl, hfh, hmcp, -⟩ := harm
  obtain ⟨Dp, Pp'⟩ := hDec r1 _ buf info e hlk hcap hinfo hbuf hex
  exact syscall.handle_invocation.run_of_dec a cptr blk don D Pz hlk hcap hinfo hbuf hex fun length =>
    syscall.decode_invocation.ssp_post hA hPl D Dp Pp' hcap hmcp hfh a hlbl length blk false don false buf

/-- **`SnRun` holds on the `SetSchedParams` arm** (`Send` / `NBSend` shape). -/
theorem SspArm.snRun (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {a : A} {cptr : U64} {blk : Bool}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hDec : LkDec st H Cs OS U Ac s cptr) (harm : SspArm st H s cptr) :
    SnRun st ar H Cs OS Ac extra slot blk s a cptr := by
  refine WP.spec_mono (syscall.handle_invocation.ssp.run hA hPl a cptr blk false D Pz hDec harm) ?_
  rintro ⟨r, s1, a1⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨rfl, P, R⟩ := h
  exact ⟨P, fun e he => by simp at he, (WP.spec_ok _).2 R⟩

/-- **`CaRun` holds on the `SetSchedParams` arm.** -/
theorem SspArm.caRun (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {a : A} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hDec : LkDec st H Cs OS U Ac s cptr)
    (hK : KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s a cptr true true true false)
    (harm : SspArm st H s cptr) :
    CaRun st ar H Cs OS Ac extra slot s a cptr := by
  obtain ⟨r1, t, buf, info, e, hlk, hcap, hinfo, hbuf, hex, hlbl, hfh, hmcp, -⟩ := harm
  obtain ⟨Dp, Pp'⟩ := hDec r1 _ buf info e hlk hcap hinfo hbuf hex
  refine CaRun.of_run (syscall.handle_invocation.run_of_decC (extra' := e) (slot' := r1.slot) a cptr D Pz hlk hcap hinfo hbuf hex
    fun length => ?_)
  exact WP.spec_mono (KDec.and_post hK hlk hcap hinfo hbuf hex length
    (syscall.decode_invocation.ssp_post hA hPl D Dp Pp' hcap hmcp hfh a hlbl length true true true false buf))
    fun r h => by
    obtain ⟨_, _, _⟩ := r; exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩

set_option maxHeartbeats 8000000 in
/-- **The decode hook on the `SetSchedParams` arm** (any `call` / `blk` / `don`; the IS chain at `hPl.ipa`). -/
theorem InvDec.ofSsp (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {a : A} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (hDec : SnDecIS st H Cs OS U Ac s cptr) (hs : SchedAct st s) (harm : SspArm st H s cptr) (call blk don : Bool) :
    InvDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s a cptr call blk don false := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp', hth, hss⟩ := hDec r1 cap buf info e er ec ei eb er2
  have KD := KDec.ofSnIS (a := a) hA hPl D hDec call blk don false r1 cap buf info e length er ec ei eb er2
  obtain ⟨r1', t, buf', info', e', hlk, hcap, hi, hb, he, hl, hfh, hmcp, hrv0⟩ := harm
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  rw [ei] at hi; cases ok_inj_ff hi
  have ht : t ∈ H.tcbs := Dp.cap.2.1 t rfl
  refine WP.spec_mono (WP.spec_and KD
    (syscall.decode_invocation.ssp_postE hA hPl D Dp Pp' hcap hmcp hfh a hl length blk call don false buf
      (E := SspE st t) ⟨hs, hrv0⟩
      (fun s1 a1 er1 h1 hk e0 => SspE.stall hA Dp er1 hk e0)
      (fun s1 s2 er1 h1 hk e0 => SspE.restart Dp h1 er1 hk e0)
      (fun Ty' s2 s3 a2 a3 nc src r e0 R2 B2 hf2 er3 R3 B3 F ha hk =>
        SspE.install B2.1.choose_spec.choose_spec.tcbs B2 F ha (hk t ht) e0)
      (fun x y m e0 B er4 hk => SspE.mcp B ht er4 hk e0)
      (fun x y p e0 B hv hc hna er5 hk => SspE.prio B ht hv hc er5 hk e0)
      (fun x y c e0 B hc hc0 hct hna hid er6 hk => SspE.unb B ht hc hc0 hct hna hid er6 hk e0)
      (fun x y a2 a3 c e0 B hc hc0 ht0 hct hbA hna hid er7 hk => SspE.bind hA B ht hc hc0 ht0 hct hbA er7 hk e0))) fun r h => ?_
  obtain ⟨r, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨hk, hnp, -, -, -, hE⟩ := h
  exact ⟨hk, hE.1, fun h => hnp _ h rfl, fun hc e2 _ => by cases hc; exact InvDec.replyC D hk hE.1 e2⟩

set_option maxHeartbeats 16000000 in
/-- **`Send` / `NBSend` on the `SetSchedParams` arm, from the start-state facts.** -/
theorem syscall.syscall.sspS.entBA (hA : P0.ArchTotal ar) (hP : ∃ hPl : ArchPlat ar, n = hPl.ipa) {s : S} (a : A)
    {number : Std.I64} {blk : Bool} (hnum : SendNum number blk)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → SspArm st H s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ := by
  obtain ⟨hPl, rfl⟩ := hP
  exact syscall.syscall.sendGen.entBA hA a hnum D Pz hU hC ni nvm hRV (G := SnArmIS) (X := XIS st H)
    (Dec := fun s c => SnDecIS st H Cs OS U Ac s c) (Arm := fun s c => SspArm st H s c) hpre
    (fun h => SnDecL.ofSsp h) (fun h => SnDecFull.toIS h) (fun h => InvLk.ofSsp h)
    (fun D2 Pz2 hLk2 harm => SspArm.snRun hA hPl D2 Pz2 hLk2 harm)
    (fun h => syscall.syscall.sendIS.entX hA hPl a hnum D Pz h hU) (fun D2 h _ _ _ _ => KDec.ofSnIS hA hPl D2 h _ _ _ _)
    (fun D2 hsa h harm => InvDec.ofSsp hA hPl D2 h hsa harm false blk false)

set_option maxHeartbeats 16000000 in
/-- **`SysCall` on the `SetSchedParams` arm, from the start-state facts.** -/
theorem syscall.syscall.sspC.entBA (hA : P0.ArchTotal ar) (hP : ∃ hPl : ArchPlat ar, n = hPl.ipa) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → SspArm st H s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ := by
  obtain ⟨hPl, rfl⟩ := hP
  exact syscall.syscall.callGen.entBA hA a D Pz hU hC ni nvm hRV (G := SnArmIS) (X := XIS st H)
    (Dec := fun s c => SnDecIS st H Cs OS U Ac s c) (Arm := fun s c => SspArm st H s c) hpre
    (fun h => SnDecL.ofSsp h) (fun h => SnDecFull.toIS h) (fun h => InvLk.ofSsp h)
    (fun D2 Pz2 hLk2 hd harm => SspArm.caRun hA hPl D2 Pz2 hLk2 (KDec.ofSnIS hA hPl D2 hd _ _ _ _) harm)
    (fun h => syscall.syscall.callIS.entX hA hPl a D Pz h hU) (fun D2 h _ _ _ _ => KDec.ofSnIS hA hPl D2 h _ _ _ _)
    (fun D2 hsa h harm => InvDec.ofSsp hA hPl D2 h hsa harm true true true)

set_option maxHeartbeats 16000000 in
/-- **`Send` / `NBSend` / `Call` on the `SetSchedParams` arm with the chain at the exit.** -/
theorem syscall.syscall.tcbSsp.entD (hA : P0.ArchTotal ar) (hP : ∃ hPl : ArchPlat ar, n = hPl.ipa) {s : S} (a : A)
    {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false) ∨
      (number = fl4_abi.syscall.SysCall ∧ blk = true))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (S1aCapArm st fun s c => SspArm st H s c)) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ED s' ⦄ := by
  obtain ⟨hPl, rfl⟩ := hP
  rcases hnum with h | h | ⟨rfl, -⟩
  · exact syscall.syscall.sendGen.entD hA a (Or.inl h) D Pz hU hC ni nvm hRV (G := SnArmIS) (X := XIS st H)
      (Dec := fun s c => SnDecIS st H Cs OS U Ac s c) (Arm := fun s c => SspArm st H s c) hpre
      (fun h => SnDecL.ofSsp h) (fun h => SnDecFull.toIS h)
      (fun D2 Pz2 hLk2 harm => SspArm.snRun hA hPl D2 Pz2 hLk2 harm)
      (fun D2 h _ _ _ _ => KDec.ofSnIS hA hPl D2 h _ _ _ _)
      (syscall.syscall.sspS.entBA hA ⟨hPl, rfl⟩ a (Or.inl h) D Pz hU hC ni nvm hRV hpre)
  · exact syscall.syscall.sendGen.entD hA a (Or.inr h) D Pz hU hC ni nvm hRV (G := SnArmIS) (X := XIS st H)
      (Dec := fun s c => SnDecIS st H Cs OS U Ac s c) (Arm := fun s c => SspArm st H s c) hpre
      (fun h => SnDecL.ofSsp h) (fun h => SnDecFull.toIS h)
      (fun D2 Pz2 hLk2 harm => SspArm.snRun hA hPl D2 Pz2 hLk2 harm)
      (fun D2 h _ _ _ _ => KDec.ofSnIS hA hPl D2 h _ _ _ _)
      (syscall.syscall.sspS.entBA hA ⟨hPl, rfl⟩ a (Or.inr h) D Pz hU hC ni nvm hRV hpre)
  · exact syscall.syscall.callGen.entD hA a D Pz hU hC ni nvm hRV (G := SnArmIS) (X := XIS st H)
      (Dec := fun s c => SnDecIS st H Cs OS U Ac s c) (Arm := fun s c => SspArm st H s c) hpre
      (fun h => SnDecL.ofSsp h) (fun h => SnDecFull.toIS h)
      (fun D2 Pz2 hLk2 hd harm => SspArm.caRun hA hPl D2 Pz2 hLk2 (KDec.ofSnIS hA hPl D2 hd _ _ _ _) harm)
      (fun D2 h _ _ _ _ => KDec.ofSnIS hA hPl D2 h _ _ _ _)
      (syscall.syscall.sspC.entBA hA ⟨hPl, rfl⟩ a D Pz hU hC ni nvm hRV hpre)

end Fl4ProofsA64.P1.W7.R.ST
