/-
P1 (aarch64, Wave 36 slot 3): **the `SetTimeoutEndpoint` / `SetSchedParams` decodes at fixed R2 witnesses** (`KDecX → KDec`).

`KDecX.ofSnI` / `.ofSnIS` pick new R2 witnesses at the exit because their walks carry R2 at relabelled ones. These arms delete a
`Null` or endpoint cap and insert a fault handler, which R2 does not read: every VSpace word and every capability R2 reads is
kept (`S1aVsSame`), so R2 holds after the decode at the entry's own `Pp Tb Hr Te Lv Re bits`.

* `cdt.delete.vsSame`, `tcb.install_tcb_cap.vsSame`: the deletion of a `Null` / endpoint slot and the install over it keep `S1aVsSame`.
* `syscall.decode_invocation.{tmo,ssp}_vsSame`: the two Thread arms keep it.
* `KDec.ofSnI`, `KDec.ofSnIS`: same premises as the `KDecX` forms, conclusion `KDec`.

Named premises: those of `KDecX.ofSnI` / `.ofSnIS` ([P] `P0.ArchTotal`, `hPl : ArchPlat ar`; [S] `SnDecI` / `SnDecIS`). No new premise.
New file only.
-/
import Fl4ProofsA64.P1.S1aCArmIS
import Fl4ProofsA64.P1.S1aKsbD
import Fl4ProofsA64.P1.S1aKsbGen
import Fl4ProofsA64.P1.S1aSeamDelEp

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

/-- The kernel base, every VSpace word of `Pt` and every capability R2 reads are as at `s`. -/
def S1aVsSame (st : machine.Store S) [L : LawfulStore st] (OS Pt : Set U64) (s q : S) : Prop :=
  L.ksb q = L.ksb s ∧ VsKeep st (L.ksb s) Pt s q ∧ ∀ y ∈ OS, S1aCapSame st s q y

theorem S1aVsSame.refl (s : S) : S1aVsSame st OS Pt s s :=
  ⟨rfl, VsKeep.refl s, fun _ _ => Or.inl rfl⟩

theorem S1aVsSame.step {s q r : S} (h : S1aVsSame st OS Pt s q) (base : L.ksb r = L.ksb q)
    (mem : VsKeep st (L.ksb s) Pt q r) (caps : ∀ y ∈ OS, S1aCapSame st q r y) : S1aVsSame st OS Pt s r := by
  refine ⟨base.trans h.1, h.2.1.trans mem, fun y hy => ?_⟩
  rcases h.2.2 y hy with a | ⟨a1, a2⟩ <;> rcases caps y hy with b | ⟨b1, b2⟩
  · exact Or.inl (b.trans a)
  · exact Or.inr ⟨by rw [← a]; exact b1, b2⟩
  · exact Or.inr ⟨a1, by rw [b]; exact a2⟩
  · exact Or.inr ⟨a1, b2⟩

/-- The exposed deletion of a slot holding `Null` or an endpoint keeps every VSpace word. Same walk as `cdt.delete.ep8`
(`P1/MdbSspIns.lean:93`) with the conclusion `VsKeep`; the original cannot be reused because its conclusion keeps the `OS`
slots' capabilities, not the VSpace words. -/
theorem cdt.delete.vsKeepOld {kb : U64} (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub kb Pt) (s : S) (a : A) {x : U64} (hx : x ∈ OS)
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hT : SlotTy st H.tcbs H.omega H.frame H H.replies H.ntfns OS s) (hcap : NullOrEp H (capA st s x)) :
    cdt.delete st ar s a x true ⦃ r => VsKeep st kb Pt s r.2.1 ⦄ := by
  obtain ⟨Q, Rr, q⟩ := hb.1
  unfold cdt.delete
  simp only [if_true]
  refine WP.spec_bind (cdt.finalise_slot_immediate.ep8 s a x hb (by rw [capA_eq]; exact (WP.spec_ok _).2 hcap)) ?_
  rintro ⟨r, s1, a1⟩ ⟨-, f1, -, -, hcl⟩
  have k1 : OSKeep st OS s s1 :=
    OSKeep.of_kw7 hO q hb.2.2.2.2.sub hA (fun _ he => he) (WritesIn.mono f1 fun _ h => K8.KW.to7 h)
  have v1 : VsKeep st kb Pt s s1 :=
    vsk_fwo hb.1.choose_spec.choose_spec hR (WritesIn.mono f1 fun _ h => Or.inl (FW.of8 rfl (Or.inl h)))
  simp only [uncurry_apply_pair, WP.uncurry'_pair] at hcl ⊢
  cases r with
  | Ok v =>
    have hv := hcl v rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hv]
    refine WP.spec_bind (cdt.empty_slot.os (ar := ar) (P := fun _ => False) hO (hT.keep k1) hx fun s2 a2 _ => by
      rw [pcd_null]; exact (WP.spec_ok _).2 (WritesIn.refl _ _)) ?_
    rintro ⟨s2, a2⟩ w2
    simp only [uncurry_apply_pair, WP.uncurry'_pair, WP.spec_ok]
    exact v1.trans (VsKeep.of_w hR.al w2 fun b hb' h => h.elim (vsr_not_cw q hR hb') False.elim)
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_ok]
    refine WP.spec_bind (Pₘ := fun _ => True)
      (WP.spec_bind (Pₘ := fun _ => True) ((WP.spec_ok _).2 trivial) fun _ _ => (WP.spec_ok _).2 trivial) ?_
    intro _ _
    exact (WP.spec_ok _).2 v1

set_option maxHeartbeats 2000000 in
/-- The exposed deletion of a slot holding `Null` or an endpoint keeps `S1aVsSame`. -/
theorem cdt.delete.vsSame (hA : P0.ArchTotal ar) {s0 s : S} (J : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hPI : PoolIdx st OS s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s)
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) {a : A} {x : U64}
    (hx : x ∈ OSN OS (L.ksb s0)) (hold : NullOrEp H (capA st s x)) (h : S1aVsSame st OS Pt s0 s) :
    cdt.delete st ar s a x true ⦃ r => S1aVsSame st OS Pt s0 r.2.1 ⦄ := by
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and (WP.spec_and (cdt.delete.delRP J hKZ hPI R Q hx)
    (cdt.delete.nullR J R hx))
    (cdt.delete.ep8 J.del.os J.del.sca s a hx.1 hb R.jv.1.2 R.sys.sys.stz.1.1.mdbS hold))
    (cdt.delete.noPreempt_nullOrEp hA s a x H (by rw [capA_eq]; exact (WP.spec_ok _).2 hold)))
    (cdt.delete.vsKeepOld J.del.os J.del.sca J.del.vr s a hx.1 hb R.jv.1.2 hold)) ?_
  rintro ⟨r, s1, a1⟩ ⟨⟨⟨⟨⟨R1, -⟩, n1⟩, -, -, -, c1⟩, ok1⟩, v1⟩
  try simp only [uncurry_apply_pair, WP.uncurry'_pair] at R1 n1 c1 ok1 v1 ⊢
  have empty : capA st s1 x = .Null := okinj ((capA_eq s1 _).symm.trans (n1 () ok1))
  refine h.step (by rw [R1.jv.ksb, R.jv.ksb]) v1 fun y hy => ?_
  by_cases e : y = x
  · refine Or.inr ⟨?_, by rw [e, empty]; exact id⟩
    rw [e]
    rcases hold with c | ⟨_, _, _, _, _, _, c, -⟩ <;> rw [c] <;> exact id
  · exact Or.inl (c1 y hy e)

set_option maxHeartbeats 3000000 in
/-- A TCB slot install of an unread capability over a `Null` / endpoint slot keeps `S1aVsSame`. -/
theorem tcb.install_tcb_cap.vsSame (hA : P0.ArchTotal ar) {s0 s : S} (J : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hPI : PoolIdx st OS s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s)
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    {a : A} {target slot index src : U64} {nc : capability.Cap} (ht : target ∈ H.tcbs) (hi : index.val < 7)
    (hsrc : src ≠ 0#u64 → src ∈ OS) (hnc : nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc)
    (hold : NullOrEp H (capA st s (slotIdx target index))) (unread : ¬ S1aR2Reads nc)
    (h : S1aVsSame st OS Pt s0 s) :
    tcb.install_tcb_cap st ar s a target slot index nc src ⦃ r => S1aVsSame st OS Pt s0 r.2.1 ⦄ := by
  have hx := R.slot J ht hi
  refine tcb.install_tcb_cap.phi J hKZ hPI R Q ht hi hsrc hnc (Φ := S1aVsSame st OS Pt s0)
    (cdt.delete.vsSame hA J hKZ hPI R Q hb hx hold h) fun q K3 R1 hsO hxy empty _ _ hw nn => ?_
  have next := (R1.sys.sys.stz.1.1.mdbS.lnk J.del.os hsO).2
  refine WP.spec_mono (WP.spec_and (cdt.insert_with_cap.lrF J.del.os.inOS (LR.self q) hsO hx.1 hxy
    (J.del.dcan _ hx) rfl nn hw next) (cdt.insert_with_cap.srcF J.del.os hsO hx.1 hxy rfl hw next))
    fun q' ⟨⟨writes, _, new, _, _, other, _⟩, turned⟩ => ?_
  refine K3.step writes.1 (vsk_cw0 J.del.vr writes) fun y hy => ?_
  by_cases hd : y = slotIdx target index
  · exact Or.inr ⟨by rw [hd, empty]; exact id, by rw [hd, new]; exact unread⟩
  by_cases hs : y = src
  · rw [hs]
    exact S1aCapSame.insertSource turned
  exact Or.inl (other y hy hs hd)

set_option hygiene false in
/-- A decode exit with no writes after its stall. -/
local macro "leafS" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 p1
  | (simp only [error.invalid_cap, error.truncated, error.illegal, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
     exact (WP.spec_ok _).2 p1))

local macro "lbl_neK" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 4000000 in
/-- **The Thread arm of `decode_invocation` at `TCBSetTimeoutEndpoint` keeps `S1aVsSame`.** Same walk as `tcb.decode.tmoIn`
(`P1/S1aCArmIT.lean:123`) and `tcb.decode_set_timeout_endpoint.s1aPhi` (`P1/S1aHiDelTcb.lean:214`) with the conclusion
`S1aVsSame`; the originals cannot be reused because they take the install through `S1aTcbSteps.install`, which has no
premise on the old cap. -/
theorem syscall.decode_invocation.tmo_vsSame (hA : P0.ArchTotal ar) {s : S} {t : U64}
    (J : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hth : NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER))) (a : A)
    {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetTimeoutEndpoint) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      S1aVsSame st OS Pt s s' ⦄ := by
  refine syscall.decode_invocation.tcbG (Φ := S1aVsSame st OS Pt s) (.refl s) a len blk call don fp buf
    fun _ _ e => ?_
  have hl' := e.trans hl
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D J a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 14
    refine spec_ite (fun hc => absurd (hl'.symm.trans hc) ?_) fun _ => ?_
    · lbl_neK
  refine spec_ite (fun _ => ?_) fun hc => absurd hl' hc
  have p1 : S1aVsSame st OS Pt s s1 := (S1aVsSame.refl s).step d1.w.1 vk1 fun y hy => Or.inl (ds1.1.capA hy)
  unfold tcb.decode_set_timeout_endpoint
  refine WP.spec_bind (tcb.extra_with_length.memi _ 0#usize _ (by simp)) fun r hr => ?_
  cases r with
  | Err _ => leafS
  | Ok x =>
    obtain ⟨hx, hx0⟩ := hr x rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [capA_eq, bind_ok]
    refine WP.spec_bind (spec_eqv (P0.faults.valid_fault_handler.p0 (capA st s1 x))) fun _ h => ?_
    split
    swap
    · leafS
    rename_i valid
    have hw : capA st s1 x ≠ .Null → TcbK (capA st s1 x) ∧ CapRt.EncWf (capA st s1 x) := fun hn =>
      ⟨vfh_tk (valid ▸ h.1) hn, CapRt.decodeF_encWf _ _⟩
    refine WP.spec_bind (WP.spec_and (tcb.restart_caller.delRP J D P B Y h1 d1 ds1 vk1)
      (tcb.restart_caller.armVsK J D P B h1 d1 ds1)) fun s2 ⟨d, keep, os⟩ => ?_
    have p2 : S1aVsSame st OS Pt s s2 :=
      (S1aVsSame.refl s).step d.1.2.jv.ksb (keep.2 Ub Pt J.del.vr J.fu) fun y hy => Or.inl (os.capA hy)
    have ht := D.cap.2.1 t rfl
    have hi : layout.tcb.SLOT_TIMEOUT_HANDLER.val < 7 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
    have hth2 : NullOrEp H (capA st s2 (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER)) := by
      rw [os.capA (d.1.2.slot J ht hi).1]; exact hth
    unfold tcb.thread_control_caps
    simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
    simp
    exact qq_bind (Q1 := fun q => S1aVsSame st OS Pt s q) (Q2 := fun q => S1aVsSame st OS Pt s q)
      (tcb.install_tcb_cap.vsSame hA J hKZ hPI d.1.2 d.2.1 d.1.1.blk ht hi (fun _ => P.ext x hx hx0) hw hth2
        (faults.valid_fault_handler.unread (valid ▸ h.1)) p2)
      (fun _ _ h => (WP.spec_ok _).2 h) fun _ h => h

set_option maxHeartbeats 4000000 in
/-- **The Thread arm of `decode_invocation` at `TCBSetSchedParams` keeps `S1aVsSame`** (`tcb.decode.sspV`'s walk). -/
theorem syscall.decode_invocation.ssp_vsSame (hA : P0.ArchTotal ar) {s : S} {t : U64}
    {K0 : capability.Cap → Prop} {Ty0 : S → Prop} (I : DelIn st ar H Cs OS Vc Ub Pt K0 Ty0 s)
    (J : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hmcp : SnMcp st H s) (hfh : NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER))) (a : A)
    {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetSchedParams) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      S1aVsSame st OS Pt s s' ⦄ := by
  have ht := D.cap.2.1 t rfl
  have hi : layout.tcb.SLOT_FAULT_HANDLER.val < 7 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  refine syscall.decode_invocation.tcbG (Φ := S1aVsSame st OS Pt s) (.refl s) a len blk call don fp buf
    fun _ _ e => ?_
  exact WP.spec_mono (tcb.decode.sspV hA I J hKZ hPI D P B Y hks hcap hmcp (D.bxi.2.1.resume D.act) hfh (e.trans hl)
    (Φ := S1aVsSame st OS Pt s) (.refl s)
    (fun q r h hq hr mem keep => h.step (hr.trans hq.symm) mem fun y hy => Or.inl (keep.capA hy))
    (fun q a nc src h Rq _ Qq _ blk hfh hnc valid hsrc _ =>
      tcb.install_tcb_cap.vsSame hA J hKZ hPI Rq Qq blk ht hi (fun _ => hsrc) hnc hfh
        (faults.valid_fault_handler.unread valid) h))
    fun _ d => d.2.2.2.1

/-- **An `ArmInPost` that kept `S1aVsSame` closes the chain at the entry's own R2 witnesses.** -/
theorem S1aChainD.ofArmInSame {s q : S}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (P : ArmInPost st Ty H Cs OS Vc Uq Pt Kt n ia ie Ac s q) (V : S1aVsSame st OS Pt s q) :
    S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s q := by
  have K2 := D.ch.r2.toDelKeep.same V.1 V.2.1 V.2.2
  have hr : HvRt st OS q = Hr := by
    refine Set.Subset.antisymm K2.2 ?_
    rw [D.ch.r2.highRoots]
    rintro p ⟨y, hy, m, a, eq⟩
    rcases V.2.2 y hy with same | ⟨unread, -⟩
    · exact ⟨y, hy, m, a, same.trans eq⟩
    · exact absurd (by rw [eq]; trivial : S1aR2Reads (capA st s y)) unread
  have R' : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q := by
    have h := K2.1
    unfold S1aDelM at h
    rwa [hr] at h
  have P' := P
  obtain ⟨⟨arm, tab, vz⟩, blk, fu, -, -, -, kt, -⟩ := P'
  obtain ⟨Ub', hsub, hC, hK⟩ := S1aColU.of arm.1 (S1aArmCol.ofTZ tab D.ch.col)
  exact ⟨Ub', hsub, ⟨S1aChain.ofParts (by rw [tab.1]; exact D.ch.del) fu (arm.2.2.2.1 D.ch.vcc) arm.1 arm.2.1 blk
    D.ch.hc0 D.ch.ts (by rw [tab.1]; exact D.ch.hks) hC hK (arm.devFr D.ch.df) R' kt
    (D.ch.hik.keep ⟨EdgeKeepOn.ofVsZ D.ch.r2 vz, arm.hiRoots D.ch.r2.highHeaders⟩), DelIn.ofArmIn D.I P⟩, P.ksb⟩

set_option maxHeartbeats 4000000 in
/-- `SetTimeoutEndpoint` ends in `S1aKD`. -/
theorem S1aChainD.tmoKD (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {t : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hth : NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER))) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetTimeoutEndpoint) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s1 _ =>
      S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s s1 ⦄ := by
  have R := D.ch.r2.relabel D.I.del.heap D.ch.hik
  have W := HiDelTyR.ofR2 R
  replace R := R.activePools
  have J0 := D.I.forHiDelR hPl W
  have z0 := W.finKZ (hPl := hPl) D.I
  refine WP.spec_mono (WP.spec_and
    (syscall.decode_invocation.tmo_armIn hA D.I hPl W D.ch.r2.poolCaps.toIdx Dp P D.ch.sys
      D.ch.sym D.ch.hks R D.ch.sep hth a hl len blk call don fp buf)
    (syscall.decode_invocation.tmo_vsSame hA (J0.withVsZ z0) z0.withVsZ D.ch.r2.poolCaps.toIdx Dp P D.ch.sys
      D.ch.sym hth a hl len blk call don fp buf)) fun r h => ?_
  obtain ⟨_, s1, _⟩ := r
  exact D.ofArmInSame h.1 h.2

set_option maxHeartbeats 4000000 in
/-- `SetSchedParams` ends in `S1aKD`. -/
theorem S1aChainD.sspKD (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {t : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hcap : obj.Slot.cap st slot s = ok (.Thread t)) (hmcp : SnMcp st H s)
    (hfh : NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER))) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetSchedParams) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s1 _ =>
      S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s s1 ⦄ := by
  have R := D.ch.r2.relabel D.I.del.heap D.ch.hik
  have W := HiDelTyR.ofR2 R
  replace R := R.activePools
  have J0 := D.I.forHiDelR hPl W
  have z0 := W.finKZ (hPl := hPl) D.I
  refine WP.spec_mono (WP.spec_and
    (syscall.decode_invocation.ssp_armIn hA D.I hPl W D.ch.r2.poolCaps.toIdx Dp P D.ch.sys D.ch.sym D.ch.hks hcap R
      D.ch.sep hmcp hfh a hl len blk call don fp buf)
    (syscall.decode_invocation.ssp_vsSame hA D.I (J0.withVsZ z0) z0.withVsZ D.ch.r2.poolCaps.toIdx Dp P D.ch.sys
      D.ch.sym D.ch.hks hcap hmcp hfh a hl len blk call don fp buf)) fun r h => ?_
  obtain ⟨_, s1, _⟩ := r
  exact D.ofArmInSame h.1 h.2

set_option maxHeartbeats 4000000 in
/-- **The `SnArmI` arms as a `KDec`**: `KDecX.ofSnI`'s premises, the entry's R2 witnesses kept. -/
theorem KDec.ofSnI (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {a : A} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (hDec : SnDecI st H Cs OS U Ac s cptr) (call blk don fp : Bool) :
    KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s a cptr call blk don fp := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp', hth⟩ := hDec r1 cap buf info e er ec ei eb er2
  rcases hsn with hK | ⟨t, rfl, hl⟩
  · exact WP.spec_mono (syscall.decode_invocation.sendArmK hA D.I Dp Pp' D.ch.sys D.ch.sym ec D.ch.hks a hK length
      blk call don fp buf) fun r h => by obtain ⟨_, s1, _⟩ := r; exact D.ofArmTK h
  · exact D.tmoKD hA hPl Dp Pp' (hth t rfl hl) a hl length blk call don fp buf

set_option maxHeartbeats 4000000 in
/-- **The `SnArmIS` arms as a `KDec`**: `KDecX.ofSnIS`'s premises, the entry's R2 witnesses kept. -/
theorem KDec.ofSnIS (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {a : A} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (hDec : SnDecIS st H Cs OS U Ac s cptr) (call blk don fp : Bool) :
    KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s a cptr call blk don fp := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp', hth, hss⟩ := hDec r1 cap buf info e er ec ei eb er2
  rcases hsn with (hK | ⟨t, rfl, hl⟩) | ⟨t, rfl, hl⟩
  · exact WP.spec_mono (syscall.decode_invocation.sendArmK hA D.I Dp Pp' D.ch.sys D.ch.sym ec D.ch.hks a hK length
      blk call don fp buf) fun r h => by obtain ⟨_, s1, _⟩ := r; exact D.ofArmTK h
  · exact D.tmoKD hA hPl Dp Pp' (hth t rfl hl) a hl length blk call don fp buf
  · obtain ⟨hfh, hmcp⟩ := hss t rfl hl
    exact D.sspKD hA hPl Dp Pp' ec hmcp hfh a hl length blk call don fp buf

end Fl4ProofsA64.P1.W7.R.ST
