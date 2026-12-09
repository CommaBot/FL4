/-
P1 (aarch64, Wave 20 slot 5): **the first producer of `ArmInPost`: TCB `SetTimeoutEndpoint`**.

`ArmInPost` (S1aCInV) is the post of an arm that deletes and installs capabilities (`install_tcb_cap`: delete the old cap, insert
the new one), whose R2 only holds at other witnesses. `SetTimeoutEndpoint` is one install into TCB slot 4 after the target's
stall and the caller's restart; nothing follows the install, so every fact `ArmInPost` needs is read off the install's own
`DelR` / `BlkOK`.

* **`tcb.install_tcb_cap.delRT`**: MdbSspIns's `delRC` at `SLOT_TIMEOUT_HANDLER` (`DelR`, `PoolR`, `ArmVsZ`, `FrC` and `BlkOK` at the
  same `Ac`). Its proof body repeats `delRC`'s with the slot index changed (`delRC` is index-specific and frozen): unfreeze and
  generalise over the index.
* **`tcb.decode_set_timeout_endpoint.armInW`**: S1aHiDelTcb's `s1aPhi` text over the same `S1aTcbSteps` with the install's own facts
  added: `Ty`, the carried `Φ`, `BlkOK Ac`, `FrUb`, `IrqN` and `VcTy` at the end (the stall's error leaves read them off `DS` / `DF`).
* **`syscall.decode_invocation.tmo_armIn`**: the `Thread` arm of `decode_invocation` at `TCBSetTimeoutEndpoint` posts `ArmInPost`, at
  `hPl.ipa`, with `Φ := S1aDelKt ∧ VsZ` (the walks of S1aKtDelArms' `tcbInstall_ktZ`) and `ArmQIAt ∧ TabKeepOrZero` from MdbTmoArmQ's
  `setTmo_armQIAt`.

Not covered: `SetSchedParams`. Its tail (`bind_tcb` / `unbind_tcb` / `migrate_tcb`) writes the run VCPU's `OWNER_CPU` word inside `SspW`'s
`VcW Vc`, so `VcTy` needs a footprint-level lemma that does not exist yet.

Named premises: [P] `P0.ArchTotal`; [S] `hth` (the old timeout-handler slot of the invoked thread holds `Null` or an endpoint: `ArmDecHyps.fh`'s
analogue, needed for the finalisation of the deleted cap to keep `BlkOK`); the per-run `ArmDecHyps`-free `hks`. No `∀ σ` hook, no `hksb`. New file only.
-/
import Fl4ProofsA64.P1.S1aCInV
import Fl4ProofsA64.P1.S1aKtDelArms
import Fl4ProofsA64.P1.S1aHiDelTcb
import Fl4ProofsA64.P1.MdbSspIns
import Fl4ProofsA64.P1.MdbTmoArmQ

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {ia ie : Nat} {A : Type _}
  {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "BK" q => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q
local notation "VT" q => VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub q

set_option maxHeartbeats 4000000 in
/-- **The timeout-handler install with the scheduling frame**: `tcb.install_tcb_cap.delRC` at `SLOT_TIMEOUT_HANDLER` (the old
cap `Null` or an endpoint, `hth`). This proof body repeats MdbSspIns's `delRC` with the slot index changed; unfreeze and
generalise over the index. -/
theorem tcb.install_tcb_cap.delRT {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hPI : PoolIdx st OS s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s)
    (Z : ArmVsZ st H OS Vc s0 s ∧ FrC st OS s0 s) {a : A} {target slot src : U64}
    {nc : capability.Cap} (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (ht : target ∈ H.tcbs) (hslot : slot ∈ OS) (hsrc : src ≠ 0#u64 → src ∈ OS)
    (hnc : nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc)
    (hth : NullOrEp H (capA st s (slotIdx target layout.tcb.SLOT_TIMEOUT_HANDLER))) :
    tcb.install_tcb_cap st ar s a target slot layout.tcb.SLOT_TIMEOUT_HANDLER nc src ⦃ r =>
      (DelR st H Cs OS Vc Ub Ac Ty ia ie s0 r.2.1 ∧ PoolR st OS s0 r.2.1 ∧ ArmVsZ st H OS Vc s0 r.2.1 ∧
        FrC st OS s0 r.2.1) ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ∧
      CaiFr st H.tcbs H.scs 0#u64 s r.2.1 ∧ (L.actionW r.2.1 = L.actionW s ∨ L.actionW r.2.1 = 1#u64) ∧
      (∀ z ∈ OS, z ≠ slotIdx target layout.tcb.SLOT_TIMEOUT_HANDLER → z ≠ src → capA st r.2.1 z = capA st s z) ⦄ := by
  have hi : layout.tcb.SLOT_TIMEOUT_HANDLER.val < 7 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
  have hi2 : layout.tcb.SLOT_TIMEOUT_HANDLER.val ≠ 2 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
  have hi5 : layout.tcb.SLOT_TIMEOUT_HANDLER.val ≠ 5 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
  have hx := R.slot I ht hi
  have hO := I.del.os
  have hTp := hb.1.choose_spec.choose_spec.tcbs
  unfold tcb.install_tcb_cap
  rw [tcb_slot_val]
  simp only [bind_ok]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (cdt.delete.delRP I hKZ hPI R Q hx)
    (cdt.delete.armVsZ I hKZ R Z.2 Z.1 hx)) (cdt.delete.nullR I R hx))
    (cdt.delete.ep8 hO I.del.sca s a hx.1 hb R.jv.1.2 R.sys.sys.stz.1.1.mdbS hth)) ?_
  rintro ⟨r, s1, a1⟩ ⟨⟨⟨⟨R1, Q1⟩, Z1⟩, n1⟩, h1, F1, ha1, c1⟩
  try simp only [uncurry_apply_pair] at R1 Q1 Z1 n1 h1 F1 ha1 c1 ⊢
  rcases r with v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨⟨R1, Q1, Z1⟩, h1, F1, ha1, fun z hz h1' _ => c1 z hz h1'⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hy0 : capA st s1 (slotIdx target layout.tcb.SLOT_TIMEOUT_HANDLER) = .Null :=
    okinj ((capA_eq s1 _).symm.trans (n1 v rfl))
  refine WP.spec_bind (spec_eqv (P0.capability.Cap.is_null.p0 nc)) fun bn hbn => ?_
  split
  · exact (WP.spec_ok _).2 ⟨⟨R1, Q1, Z1⟩, h1, F1, ha1, fun z hz h1' _ => c1 z hz h1'⟩
  rename_i hbf
  have hnc0 : nc ≠ .Null := by
    rintro rfl
    apply hbf
    simpa [capability.Cap.is_null] using hbn.symm
  refine WP.spec_bind (tcb.still_valid.soa s1 target slot nc src) fun b hb' => ?_
  split
  swap
  · exact (WP.spec_ok _).2 ⟨⟨R1, Q1, Z1⟩, h1, F1, ha1, fun z hz h1' _ => c1 z hz h1'⟩
  rename_i hbt
  obtain ⟨hs0, hso, hst⟩ := hb' hbt
  obtain ⟨hK, hw⟩ := hnc hnc0
  have C := InsC.of_soa hK hso
  have hxy : src ≠ slotIdx target layout.tcb.SLOT_TIMEOUT_HANDLER := fun e => C.nn (by rw [e]; exact hy0)
  have hsO := hsrc hs0
  have hty := CapTy.of_soa hK hso ((R1.jv.1.2 src hsO).1 _ (by rw [← DPF.slot_cap_dec]; exact capA_eq s1 src))
  have hnsc : NoAp (capA st s1 src) := fun p b e => by
    rw [e] at hso
    obtain ⟨_, e'⟩ := soa_pool_r hso
    exact hK.noAp _ _ e'
  have hm1 : MdbS st OS s1 := R1.sys.sys.stz.1.1.mdbS
  unfold cdt.insert
  rw [capA_eq, bind_ok]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (cdt.insert_with_cap.delR I R1 hsO hx hxy
    (I.del.dcan _ hx) rfl hy0
    (tcb_slot_notBufS I.del.heap ht hi hi2)
    ⟨slot, hslot, by rw [soa_thread hst]; exact CovZ.tcbSlot I.del.heap ht hi⟩ hw hnc0 C hty
    (tcb_slot_notEptS I.del.heap ht hi hi5))
    (cdt.insert_with_cap.poolR I.del.os I.del.vr R1.jv.ksb hm1 hsO hx.1 hxy
      (I.del.dcan _ hx) rfl C.nn hw hnsc hK.noAp
      (CapSrc.al (Or.inl C.al) C.fe (Q1.1 src hsO).2) hy0 Q1))
    (cdt.insert_with_cap.lrF hO (LR.self s1) hsO hx.1 hxy (I.del.dcan _ hx) rfl C.nn hw
      (hm1.lnk hO hsO).2))
    (cdt.insert_with_cap.armVsZ hO hm1 hsO hx.1 hxy (I.del.dcan _ hx) rfl C.nn hw (fun _ => FrUbP.fe C.fe) Z1))
    fun s2 h2 => ?_
  obtain ⟨⟨⟨R2, Q2⟩, w2, -, -, -, -, ek, -⟩, Z2⟩ := h2
  obtain ⟨-, -, -, -, ea2, -, -, -⟩ := W7.blk_of_capw h1 w2 (fun b hb => hb)
  exact (WP.spec_ok _).2 ⟨⟨R2, Q2, Z2⟩, (W7.blk_of_capw h1 w2 (fun b hb => hb)).1,
    F1.trans hTp (CaiFr.of_capw7 h1 w2 fun b hb => hb), by rw [ea2]; exact ha1,
    fun z hz h1' h2' => (ek z hz h2' h1').trans (c1 z hz h1')⟩

set_option hygiene false in
/-- A decode exit with no writes after its stall (`leaf` is the stalled state's facts). -/
local macro "leafQ" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 leaf
  | (simp only [error.invalid_cap, error.truncated, error.illegal, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
     exact (WP.spec_ok _).2 leaf))

set_option maxHeartbeats 4000000 in
/-- **SetTimeoutEndpoint after the stall**: the chain's `Ty`, a carried `Φ`, `BlkOK`, `FrUb`, `IrqN`, `VcTy` at the end (module docstring).
`I` is the chain's deletion typing (its `Ty` is kept by `install_tcb_cap.delR`, no `FinKZ` needed); `J` is the typing the walk `W` of `Φ` is
over (the concrete VSpace class: `FinKZ` there is derived from R2). -/
theorem tcb.decode_set_timeout_endpoint.armInW {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {K2 : capability.Cap → Prop} {Ty2 : S → Prop}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (J : DelIn st ar H Cs OS Vc Ub Pt K2 Ty2 s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty2 K2) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1)
    {Φ : S → Prop} {G : capability.Cap → Prop} {Gb : capability.Cap × obj.Slot → Prop}
    (W : S1aTcbSteps st ar H Cs OS Vc Ub Pt Ac Ty2 ia ie s s1 t slot Φ G Gb) (hΦ : Φ s)
    (hth : NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER))) :
    tcb.decode_set_timeout_endpoint st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      Ty r.2.1 ∧ Φ r.2.1 ∧ (BK r.2.1) ∧ FrUb st Ub OS r.2.1 ∧ IrqN st (L.ksb r.2.1) r.2.1 ∧ (VT r.2.1) ⦄ := by
  have leaf : Ty s1 ∧ Φ s1 ∧ (BK s1) ∧ FrUb st Ub OS s1 ∧ IrqN st (L.ksb s1) s1 ∧ (VT s1) :=
    ⟨I.tyk s s1 I.ty vk1, W.keep s s1 hΦ rfl d1.w.1 vk1 ds1.1, h1.bxi.blk, I.fu.keepO ds1.1,
      IrqN.ofK I rfl d1.w.1 I.irq ds1.1, I.vty.keepZ ds1.2⟩
  have hi : layout.tcb.SLOT_TIMEOUT_HANDLER.val < 7 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
  have hi2 : layout.tcb.SLOT_TIMEOUT_HANDLER.val ≠ 2 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
  have hi5 : layout.tcb.SLOT_TIMEOUT_HANDLER.val ≠ 5 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
  unfold tcb.decode_set_timeout_endpoint
  refine WP.spec_bind (tcb.extra_with_length.memi _ 0#usize _ (by simp)) fun r hr => ?_
  cases r with
  | Err _ => leafQ
  | Ok x =>
    obtain ⟨hx, hx0⟩ := hr x rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [capA_eq, bind_ok]
    refine WP.spec_bind (spec_eqv (P0.faults.valid_fault_handler.p0 (capA st s1 x))) fun _ h => ?_
    split
    swap
    · leafQ
    rename_i valid
    have hw : capA st s1 x ≠ .Null → TcbK (capA st s1 x) ∧ CapRt.EncWf (capA st s1 x) := fun hn =>
      ⟨vfh_tk (valid ▸ h.1) hn, CapRt.decodeF_encWf _ _⟩
    refine WP.spec_bind (WP.spec_and (WP.spec_and (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1)
      (tcb.restart_caller.delRP J D P B Y h1 d1 ds1 vk1)) (tcb.restart_caller.armVsK I D P B h1 d1 ds1))
      fun s2 ⟨⟨dI, d⟩, keep, os⟩ => ?_
    have p2 := W.keep s s2 hΦ rfl d.1.2.jv.ksb (keep.2 Ub Pt I.del.vr I.fu) os
    have hx3 := d.1.2.slot J (D.cap.2.1 t rfl) hi
    have hth2 : NullOrEp H (capA st s2 (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER)) := by
      rw [os.capA hx3.1]; exact hth
    unfold tcb.thread_control_caps
    simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
    simp
    refine qq_bind
      (Q1 := fun q => Ty q ∧ Φ q ∧ (BK q) ∧ FrUb st Ub OS q ∧ IrqN st (L.ksb q) q ∧ (VT q))
      (Q2 := fun q => Ty q ∧ Φ q ∧ (BK q) ∧ FrUb st Ub OS q ∧ IrqN st (L.ksb q) q ∧ (VT q))
      (WP.spec_mono (WP.spec_and (WP.spec_and (tcb.install_tcb_cap.delRT J hKZ hPI d.1.2 d.2.1 d.2.2 d.1.1.blk
        (D.cap.2.1 t rfl) P.src (fun _ => P.ext x hx hx0) hw hth2)
        (W.install s2 _ _ _ _ p2 d.1.2 d.2.1 d.2.2 hi hi2 hi5
          (fun _ => P.ext x hx hx0) hw (W.unread _ (Or.inr (valid ▸ h.1)))))
        (tcb.install_tcb_cap.delR I dI.1.2 (D.cap.2.1 t rfl) hi hi2 P.src (fun _ => P.ext x hx hx0) hw hi5))
        fun _ h => ⟨h.2.ty, h.1.2, h.1.1.2.1, h.1.1.1.1.fu, by rw [h.1.1.1.1.jv.ksb]; exact h.1.1.1.1.irq,
          h.1.1.1.1.jv.2⟩)
      (fun _ _ h => (WP.spec_ok _).2 h) fun _ h => h

local macro "lbl_neQ" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 2000000 in
/-- **TCB SetTimeoutEndpoint (label 14 of `tcb.decode`'s chain) with the install's facts at its end**. -/
theorem tcb.decode.tmoIn (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {K2 : capability.Cap → Prop} {Ty2 : S → Prop}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (J : DelIn st ar H Cs OS Vc Ub Pt K2 Ty2 s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty2 K2) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) {Φ : S → Prop} {G : capability.Cap → Prop} {Gb : capability.Cap × obj.Slot → Prop}
    (walk : ∀ s1, DS st H.tcbs OS Vc s s1 → S1aTcbSteps st ar H Cs OS Vc Ub Pt Ac Ty2 ia ie s s1 t slot Φ G Gb)
    (hΦ : Φ s) (hth : NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER)))
    (hl : lbl = fl4_abi.label.TCBSetTimeoutEndpoint) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      Ty r.2.1 ∧ Φ r.2.1 ∧ (BK r.2.1) ∧ FrUb st Ub OS r.2.1 ∧ IrqN st (L.ksb r.2.1) r.2.1 ∧ (VT r.2.1) ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 14
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_neQ
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_set_timeout_endpoint.armInW I J hKZ hPI D P B Y h1 d1 ds1 vk1 (walk s1 ds1) hΦ hth

set_option maxHeartbeats 3000000 in
/-- **The Thread arm of `decode_invocation` at `TCBSetTimeoutEndpoint` posts `ArmInPost`**, at `hPl.ipa` (module docstring). -/
theorem syscall.decode_invocation.tmo_armIn (hA : P0.ArchTotal ar) {s : S} {t : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hPl : ArchPlat ar) (W : HiDelTyR st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s))
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (sep : S1aKtUt st OS Kt s)
    (hth : NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER))) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetTimeoutEndpoint) (len : U64) (blk call don fp : Bool) (buf : U64) :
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
  have entry : ((S1aTcbKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s s ∧ S1aKtUt st OS Kt s) ∧
      VsZ st (L.ksb s) Pt s s) := ⟨⟨⟨R.toDelKeep, .refl s⟩, sep⟩, VsZ.refl s⟩
  refine WP.spec_mono (WP.spec_and
    (syscall.decode_invocation.setTmo_armQIAt hA J0 z0 hPI D P B Y a hl len blk call don fp buf)
    (syscall.decode_invocation.tcbG
      (Φ := fun q => Ty q ∧
        (((S1aTcbKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s q ∧ S1aKtUt st OS Kt q) ∧
          VsZ st (L.ksb s) Pt s q) ∧ (BK q) ∧ FrUb st Ub OS q ∧ IrqN st (L.ksb q) q ∧ (VT q)))
      ⟨I.ty, entry, D.bxi.blk, I.fu, I.irq, I.vty⟩ a len blk call don fp buf
      fun _ _ e => tcb.decode.tmoIn hA I J z hPI D P B Y
        (fun s1 ds1 => ((S1aTcbSteps.r2 (Re := Re) (Kt := Kt) (Ac := Ac) (ia := ia) (ie := ie) (s1 := s1) (t := t)
          (slot := slot) J (fun _ h => h.vsCap) hPl place ptKs z hPI ht P.src P.core0 R.capRefs.refs ds1.1).and
          (S1aTcbSteps.ktUt J z hPI ht P.src P.core0)).and (S1aTcbSteps.vsZ J0 z0 hPI ht P.src P.core0))
        entry hth (e.trans hl))) ?_
  intro r h
  obtain ⟨_, _, _⟩ := r
  obtain ⟨⟨arm, tab⟩, ty, ⟨⟨⟨kr, ke⟩, kt⟩, vz⟩, blkq, fu, irq, vt⟩ := h
  exact ⟨⟨arm, tab, vz⟩, blkq, fu, irq, ty, fun _ => vt, (S1aDelKt.ex ⟨kr, kt⟩).1, (S1aDelKt.ex ⟨kr, kt⟩).2⟩

end Fl4ProofsA64.P1.W7.R.ST
