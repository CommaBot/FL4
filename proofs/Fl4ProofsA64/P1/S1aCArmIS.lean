/-
P1 (aarch64, Wave 23 slot 4): **`SetSchedParams` produces `ArmInPost`, and the `Send` / `NBSend` / `Call` entries over it** (prefix `ksw3_`).

W22's S1aCArmIT / S1aCArmIW wired `SetTimeoutEndpoint` to `ArmInPost`; `SetSchedParams` was open because `VcTy` had to cross its scheduling tail, which
writes the run VCPU's `OWNER_CPU` word. MdbSspTail's `SspWO` (the `OWNER_CPU`-only footprint), `VKeepO.ofSspWO`, `VcTy.keepO` and MdbSspArm's
`armQIPAtV` (the walk with `VcTy` at its end and the chain's own deletion typing `I0` carried through the install) close it.

* **`tcb.decode.sspV`**: label 12 of `tcb.decode`'s chain over `armQIPAtV`.
* **`syscall.decode_invocation.ssp_armIn`**: the Thread arm at `TCBSetSchedParams` posts `ArmInPost` at `hPl.ipa`, with `Φ := Ty ∧ S1aDelKt ∧ VsZ`
  (S1aKtDelArms' `ssp_ktZ` walk, the chain's `Ty` kept by `install_tcb_cap.delR`).
* **`SnArmIS` / `SnDecIS` / `KDecX.ofSnIS`** and **`syscall.syscall.{sendIS,callIS}.entX`**: S1aCArmIW's `SnArmI` / `SnDecI` / `KDecX.ofSnI` /
  `{sendI,callI}.entX` with the `SetSchedParams` arm.

Named premises: [P] `P0.ArchTotal`, `hPl : ArchPlat ar`; [S] `SnDecIS` (the lookups' facts of the invoked cap, incl. `NullOrEp` for the old
timeout-handler slot (`SetTimeoutEndpoint`) and for the old fault-handler slot `fh` plus `SnMcp` (`SetSchedParams`), gated on the labels).
No `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aCArmIW
import Fl4ProofsA64.P1.S1aCTcbRpA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "BK" q => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q
local notation "VT" q => VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub q

local macro "lbl_neT" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 2000000 in
/-- **TCB SetSchedParams (label 12 of `tcb.decode`'s chain) over `armQIPAtV`** (module docstring). -/
theorem tcb.decode.sspV (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {K0 : capability.Cap → Prop} {Ty0 : S → Prop} (I0 : DelIn st ar H Cs OS Vc Ub Pt K0 Ty0 s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hmcp : ∀ y ∈ H.tcbs, (L.mem s (core.num.U64.wrapping_add y 3440#u64)).val < 256)
    (hcs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (hfh : NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (hl : lbl = fl4_abi.label.TCBSetSchedParams) {Φ : S → Prop} (hΦ : Φ s)
    (keepΦ : ∀ q r : S, Φ q → L.ksb q = L.ksb s → L.ksb r = L.ksb s → VsKeep st (L.ksb s) Pt q r →
      OSKeep st OS q r → Φ r)
    (install : ∀ (q : S) (a : A) (nc : capability.Cap) (src : U64), Φ q → DelR st H Cs OS Vc Ub Ac Ty ia ie s q →
      DelR st H Cs OS Vc Ub Ac Ty0 ia ie s q → PoolR st OS s q → (ArmVsZ st H OS Vc s q ∧ FrC st OS s q) →
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q →
      NullOrEp H (capA st q (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) →
      (nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) → faults.valid_fault_handler nc = ok true → src ∈ OS →
      capA st q src = nc →
      tcb.install_tcb_cap st ar q a t slot layout.tcb.SLOT_FAULT_HANDLER nc src ⦃ r => Φ r.2.1 ⦄) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ Ty r.2.1 ∧ Φ r.2.1 ∧ (BK r.2.1) ∧
        FrUb st Ub OS r.2.1 ∧ IrqN st (L.ksb r.2.1) r.2.1 ∧ (VT r.2.1) ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 11
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_neT
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_set_sched_params.armQIPAtV I0 I hKZ hPI D P B Y hks hcap hmcp hcs hfh h1 d1 ds1 vk1 hΦ keepΦ install

set_option maxHeartbeats 4000000 in
/-- **The Thread arm of `decode_invocation` at `TCBSetSchedParams` posts `ArmInPost`**, at `hPl.ipa` (module docstring). -/
theorem syscall.decode_invocation.ssp_armIn (hA : P0.ArchTotal ar) {s : S} {t : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hPl : ArchPlat ar) (W : HiDelTyR st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (sep : S1aKtUt st OS Kt s)
    (hmcp : SnMcp st H s) (hfh : NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER))) (a : A)
    {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetSchedParams) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmInPost st Ty H Cs OS Vc Ub Pt Kt hPl.ipa ia ie Ac s s' ⦄ := by
  have J0 := I.forHiDelR hPl W
  have z0 := W.finKZ (hPl := hPl) I
  have J := J0.withVsZ z0
  have z := z0.withVsZ
  have place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s) :=
    { pools := W.pools, tables := W.tables, granules := W.granules, high := W.high, stage2 := W.stage2 }
  have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
  have ht := D.cap.2.1 t rfl
  have hi : layout.tcb.SLOT_FAULT_HANDLER.val < 7 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  have hi2 : layout.tcb.SLOT_FAULT_HANDLER.val ≠ 2 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  have hi5 : layout.tcb.SLOT_FAULT_HANDLER.val ≠ 5 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  have arm0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s := ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)
  have entry : S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s ∧ VsZ st (L.ksb s) Pt s s :=
    ⟨⟨R.toDelKeep, sep⟩, VsZ.refl s⟩
  refine WP.spec_mono (syscall.decode_invocation.tcbG
    (Φ := fun q => ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧
      (Ty q ∧ (S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa q ∧ VsZ st (L.ksb s) Pt s q)) ∧
      (BK q) ∧ FrUb st Ub OS q ∧ IrqN st (L.ksb q) q ∧ (VT q))
    ⟨arm0.1, arm0.2, ⟨I.ty, entry⟩, D.bxi.blk, I.fu, I.irq, I.vty⟩ a len blk call don fp buf fun _ _ e => ?_) ?_ -- audit:anon-ok (a post-state conjunction, not a record)
  · exact WP.spec_mono (tcb.decode.sspV hA I J z hPI D P B Y hks hcap hmcp (D.bxi.2.1.resume D.act) hfh (e.trans hl)
      (Φ := fun q => Ty q ∧ (S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa q ∧ VsZ st (L.ksb s) Pt s q))
      ⟨I.ty, entry⟩
      (fun q r h hq hr mem keep => ⟨I.tyk q r h.1 (by first | exact mem | (rw [hq]; exact mem) | exact hq ▸ mem), h.2.1.osKeep hq hr mem keep,
        h.2.2.trans mem.vsz⟩)
      (fun q a nc src h Rq RqI Qq Zq blk hfh hnc valid hsrc source => WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and
        (tcb.install_tcb_cap.r2F J (fun _ h => h.vsCap) hPl place ptKs z hPI Rq Qq blk ht P.src hsrc hnc
          hfh (faults.valid_fault_handler.unread valid) source h.2.1.1)
        (tcb.install_tcb_cap.ktUt J z hPI Rq Qq ht hi (fun _ => hsrc) hnc h.2.1.2))
        (tcb.install_tcb_cap.delRP J z hPI Rq Qq Zq ht hi hi2 P.src (fun _ => hsrc) hnc hi5))
        (tcb.install_tcb_cap.delR I RqI ht hi hi2 P.src (fun _ => hsrc) hnc hi5))
        fun _ ⟨⟨a, d⟩, dI⟩ => ⟨dI.ty, a, d.1.ty.2⟩))
      fun _ d => ⟨d.1, d.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2⟩
  · intro r h
    obtain ⟨_, _, _⟩ := r
    obtain ⟨arm, tab, ⟨ty, dk, vz⟩, blkq, fu, irq, vt⟩ := h
    exact ⟨⟨arm, tab, vz⟩, blkq, fu, irq, ty, fun _ => vt, (S1aDelKt.ex dk).1, (S1aDelKt.ex dk).2⟩

/-- **The arms covered by the `Send` / `NBSend` / `Call` walks with the `SetSchedParams` arm added** (module docstring). -/
def SnArmIS (cap : capability.Cap) (lbl : U64) : Prop :=
  SnArmI cap lbl ∨ ∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetSchedParams

variable (st) in
/-- **The lookups' facts of the invoked cap** (`SnDecI` over `SnArmIS`; **[S]**: a `SetSchedParams` target's old fault-handler slot holds `Null` or an
endpoint (`fh`), and every TCB's `MCP` is below 256 (`SnMcp`)). -/
def SnDecIS (H : Heap) (Cs OS U Ac : Set U64) (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      SnArmIS cap info.label ∧
        DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap e ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot ∧
        (∀ t, cap = .Thread t → info.label = fl4_abi.label.TCBSetTimeoutEndpoint →
          NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER))) ∧
        (∀ t, cap = .Thread t → info.label = fl4_abi.label.TCBSetSchedParams →
          NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) ∧ SnMcp st H s)

set_option maxHeartbeats 4000000 in
/-- **The `SnArmIS` arms as a `KDecX`**, at `hPl.ipa` (module docstring). -/
theorem KDecX.ofSnIS (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {a : A} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (hDec : SnDecIS st H Cs OS U Ac s cptr) (call blk don fp : Bool) :
    KDecX st ar H Cs OS Vc Uq Ub Pt Kt KLv hPl.ipa ia ie Ac K Ty s a cptr call blk don fp := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp', hth, hss⟩ := hDec r1 cap buf info e er ec ei eb er2
  rcases hsn with (hK | ⟨t, rfl, hl⟩) | ⟨t, rfl, hl⟩
  · exact WP.spec_mono (syscall.decode_invocation.sendArmK hA D.I Dp Pp' D.ch.sys D.ch.sym ec D.ch.hks a hK length
      blk call don fp buf) fun r h => by obtain ⟨_, s1, _⟩ := r; exact S1aKX.ofKD (D.ofArmTK h)
  · have R := D.ch.r2.relabel D.I.del.heap D.ch.hik
    have W := HiDelTyR.ofR2 R
    replace R := R.activePools
    exact WP.spec_mono (syscall.decode_invocation.tmo_armIn hA D.I hPl W D.ch.r2.poolCaps.toIdx Dp Pp' D.ch.sys
      D.ch.sym D.ch.hks R D.ch.sep (hth t rfl hl) a hl length blk call don fp buf) fun r h => by
      obtain ⟨_, s1, _⟩ := r; exact D.ofArmInX h
  · have R := D.ch.r2.relabel D.I.del.heap D.ch.hik
    have W := HiDelTyR.ofR2 R
    replace R := R.activePools
    obtain ⟨hfh, hmcp⟩ := hss t rfl hl
    exact WP.spec_mono (syscall.decode_invocation.ssp_armIn hA D.I hPl W D.ch.r2.poolCaps.toIdx Dp Pp' D.ch.sys D.ch.sym D.ch.hks ec R D.ch.sep hmcp hfh a hl length blk call don fp buf) fun r h => by
      obtain ⟨_, s1, _⟩ := r; exact D.ofArmInX h

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` arms over the `SnArmIS` arms: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.sendIS.entX (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A) {number : Std.I64}
    {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecIS st H Cs OS U Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entX hA a (syscall.send_range hnum) D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.sendGen.chainX hA _ hnum D2 (Dec := fun s c => SnDecIS st H Cs OS U Ac s c)
      hQ (fun _ h => KDecX.ofSnIS hA hPl D2 h _ _ _ _)) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the `SnArmIS` arms: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.callIS.entX (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecIS st H Cs OS U Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entX hA a syscall.call_range D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.callGen.chainX hA _ D2 (Dec := fun s c => SnDecIS st H Cs OS U Ac s c) hQ
      (fun _ h => KDecX.ofSnIS hA hPl D2 h _ _ _ _)) hU

end Fl4ProofsA64.P1.W7.R.ST
