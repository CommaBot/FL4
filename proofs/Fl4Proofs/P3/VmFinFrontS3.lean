import Fl4Proofs.P3.SpecInvDom
import Fl4Proofs.P3.SpecInvFoS
import Fl4Proofs.P3.VmFinArmDl
import Fl4Proofs.P3.VmFinArmFoTop
import Fl4Proofs.P3.VmFinArmVgC
import Fl4Proofs.P3.VmFinArmIlVm
import Fl4Proofs.P3.VmFinDecode
import Fl4Proofs.P3.VmHiRvm
import Fl4Proofs.P3.VmRecvFin
import Fl4Proofs.P3.VmKEntry
import Fl4Proofs.P3.VmMidRunQ

/-!
P3 (line mmuAD, Stage 3, step (a)): **the finish facts at every outcome of the extended syscall front** (spec only):
from the entry facts, every outcome `x` of `specFrontVF onCore remoteCur c σ` (budget stop, every arm of
`fl4HandleSyscallVF`, the preemption path) has `DomListOK`, `FpuOwnOK`, `IdleVtS`, and no thread becomes `runningVM`.

* `preemptionPathVF` keeps all of them (`dl`, FPU-owner frame, untyped view, idle thread, `runningVM`);
* `fin_hiVF`: the extended invocation from `JF N ct ∧ VG ∧ DomListOK`; at both outcomes the three facts, and `VG`
  after a first-phase decode (what the following receive reads). SetEPTRoot (not first phase) keeps `IdleVtS` by its
  delete and its insert into slot 5;
* the receive and the yield by `recvFinFrames` / `yieldFinFrames`.

No named premise. [P] `numDomains = 1`. New file.
-/

open Classical

namespace Fl4Proofs.P3.FinFront
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvU Fl4Proofs.P3.SInvF Fl4Proofs.P3.SInvDom
  Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P3.MidRun

noncomputable section

set_option maxHeartbeats 4000000

/-! ## The extended decode -/

theorem rd_decodeSetEptRoot (t : ObjRef) (ex : List (Cap × CslotPtr)) :
    FKE (fun σ : State Unit => σ) (decodeSetEptRoot (Z := Unit) t ex) := by
  unfold decodeSetEptRoot deriveCap archDeriveCap
  repeat' (first | dk_step0 | split)

/-- The extended decode keeps what the native decode keeps (its VM branches only read). -/
theorem ike_decodeV {P : State Unit → Prop} (fp : Bool) (label : Data) (args : List Data) (ci : CapRef)
    (sl : CslotPtr) (cap : Cap) (ex : List (Cap × CslotPtr)) (buf : Option ObjRef)
    (hb : IKE P (fl4DecodeInvocation (Z := Unit) fp label args ci sl cap ex buf)) :
    IKE P (fl4DecodeInvocationV (Z := Unit) fp label args ci sl cap ex buf) := by
  have hr : ∀ {α : Type} {m : NonDetE (State Unit) SyscallError α}, FKE (fun σ : State Unit => σ) m → IKE P m :=
    fun h σ hσ y hy => by rw [show y.2 = σ from h σ y hy]; exact hσ
  have hb' : IKE P (NonDetE.liftME Fl4InvocationV.base
      (fl4DecodeInvocation (Z := Unit) fp label args ci sl cap ex buf)) := ike_liftME _ hb
  unfold fl4DecodeInvocationV
  dsimp only
  split
  · exact hr (dke_liftME _ (rd_decodeVcpuInvocation _ _ _ _))
  · exact hr (dke_liftME _ (rd_decodeEptInvocation _ _ _ _ _))
  · split
    · exact hr (dke_liftME _ (rd_decodePageMapEpt _ _ _ _))
    · split
      · exact ike_throw _
      · split
        · exact ike_returnOk _
        · exact hb'
  · split
    · exact hr (dke_liftME _ (rd_decodeEptAsidPoolAssign _ _ _))
    · exact hb'
  · split
    · exact hr (dke_liftME _ (rd_decodeSetEptRoot _ _))
    · exact hb'
  · split
    · exact ike_throw _
    · exact hb'
  · exact hb'

/-- A first-phase decode gives no SetEPTRoot. -/
theorem okr_noSetEpt (label : Data) (args : List Data) (ci : CapRef) (sl : CslotPtr) (cap : Cap)
    (ex : List (Cap × CslotPtr)) (buf : Option ObjRef) :
    VmFin.OkR (fun b => ∀ i, b ≠ .setEptRoot i)
      (fl4DecodeInvocationV (Z := Unit) true label args ci sl cap ex buf) := by
  have lift : ∀ {α : Type} (f : α → Fl4InvocationV) (m : SEMonad Unit α), (∀ a i, f a ≠ .setEptRoot i) →
      VmFin.OkR (fun b => ∀ i, b ≠ .setEptRoot i) (NonDetE.liftME f m) :=
    fun f m h => VmFin.okr_liftME fun _ a _ _ => h a
  unfold fl4DecodeInvocationV
  dsimp only
  split
  · exact lift _ _ fun _ _ h => by cases h
  · exact lift _ _ fun _ _ h => by cases h
  · split
    · exact lift _ _ fun _ _ h => by cases h
    · split
      · exact VmFin.okr_throw _
      · split
        · exact VmFin.okr_returnOk fun _ h => by cases h
        · exact lift _ _ fun _ _ h => by cases h
  · split
    · exact lift _ _ fun _ _ h => by cases h
    · exact lift _ _ fun _ _ h => by cases h
  · rw [if_neg (fun h => h.1 rfl)]; exact lift _ _ fun _ _ h => by cases h
  · split
    · exact VmFin.okr_throw _
    · exact lift _ _ fun _ _ h => by cases h
  · exact lift _ _ fun _ _ h => by cases h

/-! ## The domain list across the extended dispatcher and the preemption path -/

theorem dpe_performVF (onCore remoteCur : ObjRef → Bool) (blk call don : Bool) (inv : Fl4InvocationV)
    (σ : State Unit) (hs : DomListOK σ) (hi : ∀ b, inv = .base b → DomInvOK σ b) :
    ∀ x ∈ ((fl4PerformInvocationVF (Z := Unit) onCore remoteCur blk call don inv).run σ).1, DomListOK x.2 := by
  intro x hx
  by_cases hd : ∃ d, inv = .base (.invokeDomain d)
  · obtain ⟨d, rfl⟩ := hd
    exact dpe_perform blk call don (.invokeDomain d) σ x hs (hi _ rfl) hx
  · exact dpe_of_dle (dle_fl4PerformVF onCore remoteCur blk call don inv fun d e => hd ⟨d, e⟩) σ x hs hx

theorem dl_preemptionPathVF (onCore remoteCur : ObjRef → Bool) :
    DL (preemptionPathVF (Z := Unit) onCore remoteCur) := by
  unfold preemptionPathVF maybeHandleInterruptVF handleInterruptVF
  dl_auto

/-! ## The three facts -/

/-- The finish facts' spec half. -/
def F3 (σ : State Unit) : Prop := DomListOK σ ∧ FpuOwnOK σ ∧ SInvIV.IdleVtS σ

/-- `F3`, with `VG` after a first phase. -/
def FQ (fp : Bool) (σ : State Unit) : Prop := F3 σ ∧ (fp = true → VmFin.VG σ)

theorem idleVtS_view {σ σ' : State Unit} (eu : uV σ' = uV σ) (ei : σ'.idleThread = σ.idleThread)
    (h : SInvIV.IdleVtS σ) : SInvIV.IdleVtS σ' := by
  unfold SInvIV.IdleVtS at h ⊢
  rw [eu, ei]; exact h

theorem fpu_oi {α : Type} {m : NonDet (State Unit) α} (h : ∀ q, SInvF.OIK q m) : IK FpuOwnOK m := by
  intro σ hσ y hy
  obtain ⟨e, h'⟩ := h _ σ ⟨rfl, hσ⟩ y hy
  exact fun o ho => h' o (e.symm.trans ho)

theorem f3_keep {α : Type} {m : NonDet (State Unit) α} (hd : DL m) (ho : ∀ q, SInvF.OIK q m) (hu : ∀ v, UK v m)
    (hi : ∀ t, SInvG.IdK t m) : IK F3 m := fun σ h y hy =>
  ⟨domListOK_of_dlV (hd σ y hy) h.1, fpu_oi ho σ h.2.1 y hy,
    idleVtS_view (hu _ σ rfl y hy) (hi _ σ rfl y hy) h.2.2⟩

theorem vg_view {α : Type} {m : NonDet (State Unit) α} (hu : ∀ v, UK v m) (hn : ∀ N, SInvU.NK N m)
    (hi : ∀ t, SInvG.IdK t m) : IK VmFin.VG m :=
  VmFin.vg_step (fun _ _ => SInvIV.iw_of_uk hu) (fun _ _ => SInvG.s_of_uk hu) hn hi

theorem fq_keep {fp : Bool} {α : Type} {m : NonDet (State Unit) α} (hd : DL m) (ho : ∀ q, SInvF.OIK q m)
    (hu : ∀ v, UK v m) (hn : ∀ N, SInvU.NK N m) (hi : ∀ t, SInvG.IdK t m) : IK (FQ fp) m := fun σ h y hy =>
  ⟨f3_keep hd ho hu hi σ h.1 y hy, fun e => vg_view hu hn hi σ (h.2 e) y hy⟩

/-! ## The preemption path -/

theorem nk_sendSignalVFF {N : Irq → ObjRef} (onCore remoteCur : ObjRef → Bool) (n : ObjRef) (bd : Badge) :
    SInvU.NK N (sendSignalVF (Z := Unit) onCore remoteCur n bd) := by
  unfold sendSignalVF vmSignalCompletes Fl4Spec.vmFullReply; nk_auto

theorem idk_sendSignalVFF {K : ObjRef} (onCore remoteCur : ObjRef → Bool) (n : ObjRef) (bd : Badge) :
    SInvG.IdK K (sendSignalVF (Z := Unit) onCore remoteCur n bd) := by
  unfold sendSignalVF vmSignalCompletes Fl4Spec.vmFullReply; idk_auto

/-- The extended handler's leaves compose it. -/
theorem ik_hiG3 {P : State Unit → Prop} (sig : ObjRef → Badge → SMonad Unit Unit) (i : Irq)
    (h1 : SInv.IK P (doMachineOp (Z := Unit) (do maskInterrupt true i; ackInterrupt i)))
    (h2 : SInv.IK P (getIrqState (Z := Unit) i)) (h3 : SInv.IK P (getIrqSlot (Z := Unit) i))
    (h4 : ∀ sl, SInv.IK P (getCap (Z := Unit) sl)) (h5 : ∀ n b, SInv.IK P (sig n b))
    (h6 : SInv.IK P (archMaskIrqSignal (Z := Unit) i)) (h7 : SInv.IK P (doMachineOp (Z := Unit) ackDeadlineIRQ))
    (h8 : SInv.IK P (NonDet.modify fun s : State Unit => { s with reprogramTimer := true }))
    (h9 : SInv.IK P (NonDet.fail : NonDet (State Unit) Unit)) (h10 : SInv.IK P (handleReservedIrq (Z := Unit) i))
    (h11 : SInv.IK P (doMachineOp (Z := Unit) (ackInterrupt i))) : SInv.IK P (hiS sig i) := by
  unfold hiS
  repeat' (first
    | with_reducible exact h1 | with_reducible exact h2 | with_reducible exact h3 | with_reducible exact h4 _
    | with_reducible exact h5 _ _ | with_reducible exact h6 | with_reducible exact h7 | with_reducible exact h8
    | with_reducible exact h9 | with_reducible exact h10 | with_reducible exact h11
    | with_reducible exact SInv.ik_pure _ | with_reducible exact SInv.ik_pure' _
    | (with_reducible refine SInv.ik_bind ?_ (fun _ => ?_))
    | (unfold NonDet.when) | split | dsimp only)

/-- The extended preemption path's leaves compose it. -/
theorem ik_preG3 {P : State Unit → Prop} (onCore remoteCur : ObjRef → Bool)
    (g : ∀ (α : Type) (f : State Unit → α), SInv.IK P (NonDet.gets f))
    (h1 : SInv.IK P (checkBudget (Z := Unit))) (h2 : ∀ c b, SInv.IK P (chargeBudget (Z := Unit) c b))
    (h3 : ∀ sc, SInv.IK P (getScActive (Z := Unit) sc))
    (h4 : SInv.IK P (NonDet.modify fun s : State Unit => { s with consumedTime := 0 }))
    (h5 : SInv.IK P (doMachineOp (Z := Unit) (getActiveIRQ true))) (h6 : SInv.IK P (handleSpuriousIrq (Z := Unit)))
    (h7 : ∀ i, SInv.IK P (hiS (sendSignalVF (Z := Unit) onCore remoteCur) i)) :
    SInv.IK P (preemptionPathVF (Z := Unit) onCore remoteCur) := by
  have hm : SInv.IK P (maybeHandleInterruptVF (Z := Unit) onCore remoteCur true) := by
    unfold maybeHandleInterruptVF
    simp only [handleInterruptVF_hiS]
    refine SInv.ik_bind h5 (fun o => ?_)
    cases o
    · exact h6
    · exact h7 _
  rw [preemptionPathVF_ppG]
  generalize maybeHandleInterruptVF (Z := Unit) onCore remoteCur true = tl at hm ⊢
  unfold ppG
  repeat' (first
    | with_reducible exact g _ _ | with_reducible exact h1 | with_reducible exact h2 _ _
    | with_reducible exact h3 _ | with_reducible exact h4 | with_reducible exact hm
    | with_reducible exact SInv.ik_pure _ | with_reducible exact SInv.ik_pure' _
    | (with_reducible refine SInv.ik_bind ?_ (fun _ => ?_))
    | split | dsimp only)

theorem oif_preemptionPathVF {Qo : Option ObjRef} (onCore remoteCur : ObjRef → Bool) :
    SInvF.OIK Qo (preemptionPathVF (Z := Unit) onCore remoteCur) :=
  ik_preG3 onCore remoteCur (fun _ f => (by oi_auto : SInvF.OIK Qo (NonDet.gets f)))
    SInvF.oi_checkBudget
    (fun c b => SInvF.oi_chargeBudget c b)
    (fun sc => SInvF.oi_getScActive sc)
    (by oi_auto : SInvF.OIK Qo (NonDet.modify fun s : State Unit => { s with consumedTime := 0 }))
    (by oi_auto : SInvF.OIK Qo (doMachineOp (Z := Unit) (getActiveIRQ true)))
    (by oi_auto : SInvF.OIK Qo (handleSpuriousIrq (Z := Unit)))
    (fun i => ik_hiG3 _ i
      (by oi_auto : SInvF.OIK Qo (doMachineOp (Z := Unit) (do maskInterrupt true i; ackInterrupt i)))
      (by oi_auto : SInvF.OIK Qo (getIrqState (Z := Unit) i))
      (by oi_auto : SInvF.OIK Qo (getIrqSlot (Z := Unit) i))
      (fun sl => (by oi_auto : SInvF.OIK Qo (getCap (Z := Unit) sl)))
      (fun _ _ => oif_sendSignalVF _ _ _ _)
      (by oi_auto : SInvF.OIK Qo (archMaskIrqSignal (Z := Unit) i))
      (by oi_auto : SInvF.OIK Qo (doMachineOp (Z := Unit) ackDeadlineIRQ))
      (by oi_auto : SInvF.OIK Qo (NonDet.modify fun s : State Unit => { s with reprogramTimer := true }))
      (by oi_auto : SInvF.OIK Qo (NonDet.fail : NonDet (State Unit) Unit))
      (by oi_auto : SInvF.OIK Qo (handleReservedIrq (Z := Unit) i))
      (by oi_auto : SInvF.OIK Qo (doMachineOp (Z := Unit) (ackInterrupt i))))

theorem iw_preemptionPathVF {N : Irq → ObjRef} {t : ObjRef} (onCore remoteCur : ObjRef → Bool) :
    SInv.IK (SInvIV.SI N t) (preemptionPathVF (Z := Unit) onCore remoteCur) :=
  ik_preG3 onCore remoteCur (fun _ f => (by iw_auto : SInv.IK (SInvIV.SI N t) (NonDet.gets f)))
    (by iw_auto : SInv.IK (SInvIV.SI N t) (checkBudget (Z := Unit)))
    (fun c b => (by iw_auto : SInv.IK (SInvIV.SI N t) (chargeBudget (Z := Unit) c b)))
    (fun sc => (by iw_auto : SInv.IK (SInvIV.SI N t) (getScActive (Z := Unit) sc)))
    (by iw_auto : SInv.IK (SInvIV.SI N t) (NonDet.modify fun s : State Unit => { s with consumedTime := 0 }))
    (by iw_auto : SInv.IK (SInvIV.SI N t) (doMachineOp (Z := Unit) (getActiveIRQ true)))
    (by iw_auto : SInv.IK (SInvIV.SI N t) (handleSpuriousIrq (Z := Unit)))
    (fun i => ik_hiG3 _ i
      (by iw_auto : SInv.IK (SInvIV.SI N t) (doMachineOp (Z := Unit) (do maskInterrupt true i; ackInterrupt i)))
      (by iw_auto : SInv.IK (SInvIV.SI N t) (getIrqState (Z := Unit) i))
      (by iw_auto : SInv.IK (SInvIV.SI N t) (getIrqSlot (Z := Unit) i))
      (fun sl => (by iw_auto : SInv.IK (SInvIV.SI N t) (getCap (Z := Unit) sl)))
      (fun _ _ => SInvIV.iw_of_uk (fun _ => uk_sendSignalVF _ _ _ _))
      (by iw_auto : SInv.IK (SInvIV.SI N t) (archMaskIrqSignal (Z := Unit) i))
      (by iw_auto : SInv.IK (SInvIV.SI N t) (doMachineOp (Z := Unit) ackDeadlineIRQ))
      (by iw_auto : SInv.IK (SInvIV.SI N t) (NonDet.modify fun s : State Unit => { s with reprogramTimer := true }))
      (by iw_auto : SInv.IK (SInvIV.SI N t) (NonDet.fail : NonDet (State Unit) Unit))
      (by iw_auto : SInv.IK (SInvIV.SI N t) (handleReservedIrq (Z := Unit) i))
      (by iw_auto : SInv.IK (SInvIV.SI N t) (doMachineOp (Z := Unit) (ackInterrupt i))))

theorem sg_preemptionPathVF {N M : Irq → ObjRef} (onCore remoteCur : ObjRef → Bool) :
    SInv.IK (SInvG.S N M) (preemptionPathVF (Z := Unit) onCore remoteCur) :=
  ik_preG3 onCore remoteCur (fun _ f => (by sg_auto : SInv.IK (SInvG.S N M) (NonDet.gets f)))
    (by sg_auto : SInv.IK (SInvG.S N M) (checkBudget (Z := Unit)))
    (fun c b => (by sg_auto : SInv.IK (SInvG.S N M) (chargeBudget (Z := Unit) c b)))
    (fun sc => (by sg_auto : SInv.IK (SInvG.S N M) (getScActive (Z := Unit) sc)))
    (by sg_auto : SInv.IK (SInvG.S N M) (NonDet.modify fun s : State Unit => { s with consumedTime := 0 }))
    (by sg_auto : SInv.IK (SInvG.S N M) (doMachineOp (Z := Unit) (getActiveIRQ true)))
    (by sg_auto : SInv.IK (SInvG.S N M) (handleSpuriousIrq (Z := Unit)))
    (fun i => ik_hiG3 _ i
      (by sg_auto : SInv.IK (SInvG.S N M) (doMachineOp (Z := Unit) (do maskInterrupt true i; ackInterrupt i)))
      (by sg_auto : SInv.IK (SInvG.S N M) (getIrqState (Z := Unit) i))
      (by sg_auto : SInv.IK (SInvG.S N M) (getIrqSlot (Z := Unit) i))
      (fun sl => (by sg_auto : SInv.IK (SInvG.S N M) (getCap (Z := Unit) sl)))
      (fun _ _ => SInvG.s_of_uk (fun _ => uk_sendSignalVF _ _ _ _))
      (by sg_auto : SInv.IK (SInvG.S N M) (archMaskIrqSignal (Z := Unit) i))
      (by sg_auto : SInv.IK (SInvG.S N M) (doMachineOp (Z := Unit) ackDeadlineIRQ))
      (by sg_auto : SInv.IK (SInvG.S N M) (NonDet.modify fun s : State Unit => { s with reprogramTimer := true }))
      (by sg_auto : SInv.IK (SInvG.S N M) (NonDet.fail : NonDet (State Unit) Unit))
      (by sg_auto : SInv.IK (SInvG.S N M) (handleReservedIrq (Z := Unit) i))
      (by sg_auto : SInv.IK (SInvG.S N M) (doMachineOp (Z := Unit) (ackInterrupt i))))

theorem nk_preemptionPathVF {N : Irq → ObjRef} (onCore remoteCur : ObjRef → Bool) :
    SInvU.NK N (preemptionPathVF (Z := Unit) onCore remoteCur) :=
  ik_preG3 onCore remoteCur (fun _ f => (by nk_auto : SInvU.NK N (NonDet.gets f)))
    (by nk_auto : SInvU.NK N (checkBudget (Z := Unit)))
    (fun c b => (by nk_auto : SInvU.NK N (chargeBudget (Z := Unit) c b)))
    (fun sc => (by nk_auto : SInvU.NK N (getScActive (Z := Unit) sc)))
    (by nk_auto : SInvU.NK N (NonDet.modify fun s : State Unit => { s with consumedTime := 0 }))
    (by nk_auto : SInvU.NK N (doMachineOp (Z := Unit) (getActiveIRQ true)))
    (by nk_auto : SInvU.NK N (handleSpuriousIrq (Z := Unit)))
    (fun i => ik_hiG3 _ i
      (by nk_auto : SInvU.NK N (doMachineOp (Z := Unit) (do maskInterrupt true i; ackInterrupt i)))
      (by nk_auto : SInvU.NK N (getIrqState (Z := Unit) i))
      (by nk_auto : SInvU.NK N (getIrqSlot (Z := Unit) i))
      (fun sl => (by nk_auto : SInvU.NK N (getCap (Z := Unit) sl)))
      (fun _ _ => nk_sendSignalVFF _ _ _ _)
      (by nk_auto : SInvU.NK N (archMaskIrqSignal (Z := Unit) i))
      (by nk_auto : SInvU.NK N (doMachineOp (Z := Unit) ackDeadlineIRQ))
      (by nk_auto : SInvU.NK N (NonDet.modify fun s : State Unit => { s with reprogramTimer := true }))
      (by nk_auto : SInvU.NK N (NonDet.fail : NonDet (State Unit) Unit))
      (by nk_auto : SInvU.NK N (handleReservedIrq (Z := Unit) i))
      (by nk_auto : SInvU.NK N (doMachineOp (Z := Unit) (ackInterrupt i))))

theorem idk_preemptionPathVF {K : ObjRef} (onCore remoteCur : ObjRef → Bool) :
    SInvG.IdK K (preemptionPathVF (Z := Unit) onCore remoteCur) :=
  ik_preG3 onCore remoteCur (fun _ f => (by idk_auto : SInvG.IdK K (NonDet.gets f)))
    (by idk_auto : SInvG.IdK K (checkBudget (Z := Unit)))
    (fun c b => (by idk_auto : SInvG.IdK K (chargeBudget (Z := Unit) c b)))
    (fun sc => (by idk_auto : SInvG.IdK K (getScActive (Z := Unit) sc)))
    (by idk_auto : SInvG.IdK K (NonDet.modify fun s : State Unit => { s with consumedTime := 0 }))
    (by idk_auto : SInvG.IdK K (doMachineOp (Z := Unit) (getActiveIRQ true)))
    (by idk_auto : SInvG.IdK K (handleSpuriousIrq (Z := Unit)))
    (fun i => ik_hiG3 _ i
      (by idk_auto : SInvG.IdK K (doMachineOp (Z := Unit) (do maskInterrupt true i; ackInterrupt i)))
      (by idk_auto : SInvG.IdK K (getIrqState (Z := Unit) i))
      (by idk_auto : SInvG.IdK K (getIrqSlot (Z := Unit) i))
      (fun sl => (by idk_auto : SInvG.IdK K (getCap (Z := Unit) sl)))
      (fun _ _ => idk_sendSignalVFF _ _ _ _)
      (by idk_auto : SInvG.IdK K (archMaskIrqSignal (Z := Unit) i))
      (by idk_auto : SInvG.IdK K (doMachineOp (Z := Unit) ackDeadlineIRQ))
      (by idk_auto : SInvG.IdK K (NonDet.modify fun s : State Unit => { s with reprogramTimer := true }))
      (by idk_auto : SInvG.IdK K (NonDet.fail : NonDet (State Unit) Unit))
      (by idk_auto : SInvG.IdK K (handleReservedIrq (Z := Unit) i))
      (by idk_auto : SInvG.IdK K (doMachineOp (Z := Unit) (ackInterrupt i))))

theorem vg_preemptionPathVF (onCore remoteCur : ObjRef → Bool) :
    IK VmFin.VG (preemptionPathVF (Z := Unit) onCore remoteCur) :=
  VmFin.vg_step (fun _ _ => iw_preemptionPathVF _ _) (fun _ _ => sg_preemptionPathVF _ _)
    (fun _ => nk_preemptionPathVF _ _) (fun _ => idk_preemptionPathVF _ _)

theorem f3_preemptionPathVF (onCore remoteCur : ObjRef → Bool) (σ : State Unit) (h : F3 σ) (hG : VmFin.VG σ)
    (y : Unit × State Unit) (hy : y ∈ (preemptionPathVF (Z := Unit) onCore remoteCur σ).1) : F3 y.2 :=
  ⟨domListOK_of_dlV (dl_preemptionPathVF _ _ σ y hy) h.1,
    fpu_oi (fun _ => oif_preemptionPathVF _ _) σ h.2.1 y hy, (vg_preemptionPathVF _ _ σ hG y hy).2.2.2⟩

/-- A failed (preempted) SetEPTRoot keeps `VG` (it stops inside the delete). -/
theorem vg_setEptRootErr (i : SetEptRootInvocation) (σ : State Unit) (hG : VmFin.VG σ)
    (y : Except Unit Unit × State Unit) (hy : y ∈ ((invokeSetEptRootF (Z := Unit) i).run σ).1)
    (he : y.1 = .error ()) : VmFin.VG y.2 := by
  unfold invokeSetEptRootF at hy
  obtain ⟨z, hz, ⟨a, -, hy⟩ | ⟨e, -, rfl⟩⟩ := fbx_mem_bindE hy
  · obtain ⟨x, -, rfl⟩ := fbx_mem_liftE hy
    cases he
  · exact VmFin.vg_capDeleteVF (i.target, tcbCnodeIndex 5) σ hG z hz

/-- The finish facts' spec half at an outcome, with `VG` at a preempted one (what the preemption path reads). -/
def FR (y : Except Unit Unit × State Unit) : Prop := F3 y.2 ∧ (y.1 = .error () → VmFin.VG y.2)

theorem fr_ok {w : Unit × State Unit} (h : F3 w.2) : FR (.ok w.1, w.2) := ⟨h, fun e => by cases e⟩

/-! ## SetEPTRoot keeps the idle vtable fact -/

theorem idleVtS_setEptRoot {N : Irq → ObjRef} (i : SetEptRootInvocation) (σ : State Unit) (hG : VmFin.VG σ)
    (y : Except Unit Unit × State Unit) (hy : y ∈ ((invokeSetEptRootF (Z := Unit) i).run σ).1) :
    SInvIV.IdleVtS y.2 := by
  obtain ⟨hS, hI, hU, hV⟩ := hG
  have hsi := SInvIV.si_at hS hI hU hV
  have hdel : ∀ z ∈ ((capDeleteVF (Z := Unit) (i.target, tcbCnodeIndex 5)).run σ).1,
      SInvIV.IdleVtS z.2 ∧ z.2.idleThread = σ.idleThread := by
    intro z hz
    have h1 := iw_capDeleteVF (N := σ.interruptIrqNode) (t := σ.idleThread) _ σ hsi z hz
    have h2 : z.2.idleThread = σ.idleThread := idk_capDeleteVF (K := σ.idleThread) _ σ rfl z hz
    refine ⟨?_, h2⟩
    unfold SInvIV.IdleVtS; rw [h2]; exact h1.2.2
  unfold invokeSetEptRootF at hy
  obtain ⟨z, hz, ⟨a, -, hy⟩ | ⟨e, -, rfl⟩⟩ := fbx_mem_bindE hy
  swap
  · exact (hdel z hz).1
  obtain ⟨h1, h2⟩ := hdel z hz
  obtain ⟨x, hx, rfl⟩ := fbx_mem_liftE hy
  have ei : x.2.idleThread = z.2.idleThread := by
    have hk : SInvG.IdK z.2.idleThread (capInsert (Z := Unit) i.newCap i.srcSlot (i.target, tcbCnodeIndex 5)) := by
      idk_auto
    exact hk z.2 rfl x hx
  have hv := SInvIV.iv_capInsert (t := z.2.idleThread) i.newCap i.srcSlot (i.target, tcbCnodeIndex 5) z.2
    ⟨h1, Or.inl (fun e => by
      have h5 : tcbCnodeIndex 5 = tcbCnodeIndex 1 := congrArg Prod.snd e
      exact absurd h5 (by decide))⟩ x hx
  unfold SInvIV.IdleVtS; rw [ei]; exact hv

/-! ## The invocation -/

/-- The post of the extended invocation at an outcome. -/
def FP3 {α : Type} (fp : Bool) (y : Except Unit α × State Unit) : Prop := FQ fp y.2 ∧ (y.1 = .error () → VmFin.VG y.2)

theorem fp3_ok {α : Type} {fp : Bool} {w : α × State Unit} (h : FQ fp w.2) : FP3 fp (.ok w.1, w.2) :=
  ⟨h, fun e => by cases e⟩

/-- SpecInvDom's `syscall_post'` with a post on the outcome. -/
theorem syscall_postR {α β : Type} {mF : FMonad Unit α} {hF : Fault → SMonad Unit Unit}
    {mE : α → SEMonad Unit β} {hE : SyscallError → SMonad Unit Unit} {mFin : β → PMonad Unit Unit}
    {σ : State Unit} {I : State Unit → Prop} {Q : Except Unit Unit × State Unit → Prop}
    (h1 : ∀ w ∈ ((ExceptT.run mF) σ).1, I w.2)
    (h2 : ∀ f s, I s → ∀ v ∈ (hF f s).1, Q (.ok v.1, v.2))
    (h3 : ∀ a s, (.ok a, s) ∈ ((ExceptT.run mF) σ).1 → ∀ w ∈ ((ExceptT.run (mE a)) s).1, I w.2)
    (h4 : ∀ e s, I s → ∀ v ∈ (hE e s).1, Q (.ok v.1, v.2))
    (h5 : ∀ a s b s', (.ok a, s) ∈ ((ExceptT.run mF) σ).1 → (.ok b, s') ∈ ((ExceptT.run (mE a)) s).1 →
      I s' → ∀ y ∈ ((mFin b).run s').1, Q y) :
    ∀ y ∈ ((syscall mF hF mE hE mFin).run σ).1, Q y := by
  intro y hy
  unfold syscall withoutPreemption at hy
  obtain ⟨z, hz, ⟨r, hr, hy⟩ | ⟨e, he, -⟩⟩ := SInvDom.mem_bindE_inv' hy
  · obtain ⟨w, hw, rfl⟩ := SInvDom.mem_liftE_inv' hz
    simp only [Except.ok.injEq] at hr
    subst hr
    obtain ⟨r, s⟩ := w
    cases r with
    | error f =>
      obtain ⟨v, hv, rfl⟩ := SInvDom.mem_liftE_inv' hy
      exact h2 f s (h1 _ hw) v hv
    | ok a =>
      obtain ⟨z, hz, ⟨r, hr, hy⟩ | ⟨e, he, -⟩⟩ := SInvDom.mem_bindE_inv' hy
      · obtain ⟨w, hw', rfl⟩ := SInvDom.mem_liftE_inv' hz
        simp only [Except.ok.injEq] at hr
        subst hr
        obtain ⟨r, s'⟩ := w
        cases r with
        | error e =>
          obtain ⟨v, hv, rfl⟩ := SInvDom.mem_liftE_inv' hy
          exact h4 e s' (h3 a s hw _ hw') v hv
        | ok b => exact h5 a s b s' hw hw' (h3 a s hw _ hw') y hy
      · obtain ⟨w, -, rfl⟩ := SInvDom.mem_liftE_inv' hz
        cases he
  · obtain ⟨w, -, rfl⟩ := SInvDom.mem_liftE_inv' hz
    cases he

theorem ik_tailS3 {P : State Unit → Prop} (t : ObjRef) (calling : Bool) (rp : List Data)
    (h1 : IK P (getThreadState (Z := Unit) t)) (h2 : IK P (replyFromKernel (Z := Unit) t (0, rp)))
    (h3 : IK P (setThreadState (Z := Unit) t .running)) :
    IKE P (withoutPreemption (Z := Unit) do
      let state ← getThreadState t
      match state with
      | .restart => do
        NonDet.when calling <|
          replyFromKernel t (0, rp)
        setThreadState t .running
      | _ => return ()) := by
  refine ike_liftE (SInv.ik_bind h1 fun st => ?_)
  split
  · refine SInv.ik_bind ?_ fun _ => h3
    unfold NonDet.when
    split
    · exact h2
    · exact SInv.ik_pure _
  · exact SInv.ik_pure _

/-- The invariant the front of the extended invocation keeps. -/
def FI (N : Irq → ObjRef) (ct : ObjRef) (s : State Unit) : Prop := JF N ct s ∧ VmFin.VG s ∧ DomListOK s

theorem fq_of_fi {N : Irq → ObjRef} {ct : ObjRef} {fp : Bool} {s : State Unit} (h : FI N ct s) : FQ fp s :=
  ⟨⟨h.2.2, fpuOwnOK_of_ft h.1.2, h.2.1.2.2.2⟩, fun _ => h.2.1⟩

theorem fi_keep {N : Irq → ObjRef} {ct : ObjRef} {ε α : Type} {m : NonDetE (State Unit) ε α}
    (hJ : IKE (JF N ct) m) (hd : DLE m) (hu : ∀ v, UKE v m) (hn : ∀ N, SInvU.NKE N m)
    (hi : ∀ t, SInvG.IdKE t m) : IKE (FI N ct) m := fun σ h y hy =>
  ⟨hJ σ h.1 y hy, vg_view (m := ExceptT.run m) hu hn hi σ h.2.1 y hy, domListOK_of_dlV (hd σ y hy) h.2.2⟩

set_option maxHeartbeats 8000000 in
/-- **The extended invocation** (module docstring). -/
theorem fin_hiVF (hnd : numDomains = 1) (N : Irq → ObjRef) (ct : ObjRef) (onCore remoteCur : ObjRef → Bool)
    (rep calling blocking don fp : Bool) (cptr : CapRef) :
    ∀ σ, FI N ct σ → ∀ y ∈ ((fl4HandleInvocationVF (Z := Unit) onCore remoteCur rep calling blocking don fp cptr).run σ).1,
      FP3 fp y := by
  intro σ hσ y1 hy1
  rw [fl4HandleInvocationVF_hiG] at hy1
  unfold hiG at hy1
  obtain ⟨z1, hz1, ⟨th, hth, hy1⟩ | ⟨e, he, -⟩⟩ := ft_mem_bindE hy1
  swap
  · obtain ⟨w, -, h⟩ := ft_mem_liftE hz1; rw [h] at he; cases he
  obtain ⟨w1, hw1, rfl⟩ := ft_mem_liftE hz1
  simp only [Except.ok.injEq] at hth; subst hth
  rw [mem_gets hw1] at hy1
  have hc : σ.curThread = ct := hσ.1.1.2.2.1
  simp only [hc, withoutPreemption] at hy1
  obtain ⟨z2, hz2, ⟨info0, hinfo, hy0⟩ | ⟨e, he, -⟩⟩ := ft_mem_bindE hy1
  swap
  · obtain ⟨w, -, h⟩ := ft_mem_liftE hz2; rw [h] at he; cases he
  obtain ⟨⟨info, σ'⟩, hw2, rfl⟩ := ft_mem_liftE hz2
  simp only [Except.ok.injEq] at hinfo; subst hinfo
  have hσ' : FI N ct σ' := by
    have hJ : IK (JF N ct) (getMessageInfo (Z := Unit) ct) := by juf_auto
    exact ⟨hJ σ hσ.1 _ hw2, vg_view (fun _ => by uk_auto) (fun _ => by nk_auto) (fun _ => by idk_auto) σ hσ.2.1 _ hw2,
      domListOK_of_dlV (dl_getMessageInfo _ σ _ hw2) hσ.2.2⟩
  have hF : ∀ v, UKE v (do
       let (cap, slot) ← capFaultOnFailure (ofBl cptr) false <| lookupCapAndSlot (Z := Unit) ct cptr
       let buffer ← NonDetE.liftE <| lookupIpcBuffer false ct
       let extracaps ← lookupExtraCaps ct buffer info
       NonDetE.returnOk (slot, cap, extracaps, buffer)) := fun _ => by uk_auto
  have hFI : IKE (FI N ct) (do
       let (cap, slot) ← capFaultOnFailure (ofBl cptr) false <| lookupCapAndSlot (Z := Unit) ct cptr
       let buffer ← NonDetE.liftE <| lookupIpcBuffer false ct
       let extracaps ← lookupExtraCaps ct buffer info
       NonDetE.returnOk (slot, cap, extracaps, buffer)) :=
    fi_keep (by juf_auto) (by dl_auto) hF (fun _ => by nk_auto) (fun _ => by idk_auto)
  have hOk : OkV (uV σ') (fun r : CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef =>
      (uV σ').2.1 r.1 = some r.2.1 ∧ ∀ p ∈ r.2.2.1, (uV σ').2.1 p.2 = some p.1 ∧ DestRefV (uV σ') p.2) (do
       let (cap, slot) ← capFaultOnFailure (ofBl cptr) false <| lookupCapAndSlot (Z := Unit) ct cptr
       let buffer ← NonDetE.liftE <| lookupIpcBuffer false ct
       let extracaps ← lookupExtraCaps ct buffer info
       NonDetE.returnOk (slot, cap, extracaps, buffer)) := by
    refine okv_bind (fun _ => uk_capFaultOnFailure _ _ _ (uk_lookupCapAndSlot _ _))
      (okv_capFaultOnFailure _ _ (okv_lookupCapAndSlot _ _)) fun x hx => ?_
    obtain ⟨cap, slot⟩ := x
    dsimp only
    refine okv_bind_uk (fun _ => ike_liftE (uk_lookupIpcBuffer _ _)) fun buf => ?_
    refine okv_bind (fun _ => uk_lookupExtraCaps _ _ _) (okv_lookupExtraCapsN _ _ _) fun ex hex => okv_returnOk ?_
    exact ⟨hx, hex⟩
  refine syscall_postR (I := FI N ct) (Q := FP3 fp) (fun w hw => hFI σ' hσ' w hw) ?_ ?_ ?_ ?_ y1 hy0
  · intro f s hs v hv
    refine fp3_ok ?_
    unfold NonDet.when at hv
    split at hv
    · refine ⟨⟨domListOK_of_dlV (dl_handleFault ct f s v hv) hs.2.2,
        fpu_oi (fun _ => oi_handleFault _ _) s (fpuOwnOK_of_ft hs.1.2) v hv, ?_⟩, fun _ => ?_⟩
      all_goals
        have hg : VmFin.VG v.2 := VmFin.vg_step (fun _ _ => SInvIV.iw_handleFault _ _)
          (fun _ _ => SInvG.sg_handleFault _ _) (fun _ => SInvU.nk_handleFault _ _)
          (fun _ => SInvG.idk_handleFault _ _) s hs.2.1 v hv
      · exact hg.2.2.2
      · exact hg
    · rw [Set.mem_singleton_iff.1 hv]; exact fq_of_fi hs
  · intro a s has w hw
    have hs : FI N ct s := hFI σ' hσ' _ has
    obtain ⟨sl, cap, ex, buf⟩ := a
    have h : IKE (FI N ct) (do
        let args ← NonDetE.liftE <| getMrs ct buf info
        fl4DecodeInvocationV (Z := Unit) fp info.miLabel args cptr sl cap ex buf) :=
      ike_bind (fi_keep (by juf_auto) (by dl_auto) (fun _ => by uk_auto) (fun _ => by nk_auto) (fun _ => by idk_auto))
        fun args => ike_decodeV _ _ _ _ _ _ _ _
          (fi_keep (by juf_auto) (dle_fl4Decode _ _ _ _ _ _ _ _) (fun _ => by uk_auto) (fun _ => by nk_auto)
            (fun _ => by idk_auto))
    exact h s hs w hw
  · intro e s hs v hv
    refine fp3_ok ?_
    have h : IK (FQ fp) (NonDet.when calling (fl4ReplyFromKernelError (Z := Unit) rep ct (msgFromSyscallError e))) := by
      unfold NonDet.when
      split
      · exact fq_keep (dl_fl4ReplyFromKernelError _ _ _) (fun _ => oi_fl4ReplyFromKernelError _ _ _)
          (fun _ => uk_fl4ReplyFromKernelError _ _ _) (fun _ => nk_fl4ReplyFromKernelError _ _ _)
          (fun _ => SInvG.idk_fl4ReplyFromKernelError _ _ _)
      · exact SInv.ik_pure _
    exact h s (fq_of_fi hs) v hv
  · intro a s b s' has hbs hI y hy
    obtain ⟨sl, cap, ex, buf⟩ := a
    have hvs : uV s = uV σ' := hF _ σ' rfl _ has
    obtain ⟨hcap, hex⟩ := hOk σ' rfl _ s has
    obtain ⟨z0, hz0, ⟨args, ha0, hb0⟩ | ⟨e, -, he⟩⟩ := mem_bindE' hbs
    swap
    · simp at he
    obtain ⟨x0, hx0, e0⟩ := mem_liftE' hz0
    subst e0
    simp only [Except.ok.injEq] at ha0
    subst ha0
    have hvx : uV x0.2 = uV σ' := (uk_getMrs (uvw := uV s) _ _ _ s rfl x0 hx0).trans hvs
    have hv' : uV s' = uV σ' := by
      have hd : IKE (fun t => uV t = uV σ') (fl4DecodeInvocationV (Z := Unit) fp info.miLabel x0.1 cptr sl cap ex buf) :=
        ike_decodeV _ _ _ _ _ _ _ _ (uk_fl4DecodeInvocation _ _ _ _ _ _ _ _)
      exact hd _ hvx _ hb0
    have hbase : ∀ b0, b = .base b0 → (∀ t ∈ invRT b0, HasTC s' t) ∧ (fp = true → NoDelI b0) ∧
        InvOKN (uV σ') b0 ∧ DecodedFrom (uV σ') b0 ∧ DomInvOK s' b0 := by
      intro b0 e0
      subst e0
      have hn := VmFin.fl4DecodeInvocationV_base _ _ _ _ _ _ _ _ _ _ _ hb0
      have hdec : InvOKN (uV σ') b0 :=
        okv_fl4DecodeN fp info.miLabel x0.1 cptr sl cap ex buf hcap hex x0.2 hvx b0 s' hn
      have htg : TgI cap b0 := okv_tgI fp info.miLabel x0.1 cptr sl cap ex buf x0.2 hvx b0 s' hn
      exact ⟨hasTC_of_tg hv' hcap htg,
        okv_fpI fp info.miLabel x0.1 cptr sl cap ex buf x0.2 hvx b0 s' hn,
        hdec, ⟨fp, info.miLabel, x0.1, cptr, sl, cap, ex, buf, x0.2, s', hvx, hcap, hex, hn⟩,
        okd_fl4Decode hnd _ _ _ _ _ _ _ _ x0.2 b0 s' hn⟩
    have hdm : VmFin.VmDec cap sl ex b := VmFin.fl4DecodeInvocationV_vmDec _ _ _ _ _ _ _ _ _ _ _ hb0
    have hno : fp = true → ∀ i, b ≠ .setEptRoot i := by
      intro e; subst e
      exact okr_noSetEpt _ _ _ _ _ _ _ _ _ _ hb0
    obtain ⟨z, hz, ⟨u, hu, hy⟩ | ⟨e, hee, -⟩⟩ := ft_mem_bindE hy
    · obtain ⟨w, hw, rfl⟩ := ft_mem_liftE hz
      have hsts : FI N ct w.2 := ⟨juf_sts hI.1 hw,
        vg_view (fun _ => uk_setThreadState _ _) (fun _ => by nk_auto) (fun _ => by idk_auto) s' hI.2.1 w hw,
        domListOK_of_dlV (dl_setThreadState _ _ s' w hw) hI.2.2⟩
      have hv1 : uV w.2 = uV σ' := (uk_setThreadState (v := uV s') ct .restart s' rfl w hw).trans hv'
      have hdd : ∀ b0, b = .base b0 → DomInvOK w.2 b0 := fun b0 e0 =>
        domInvOK_of_dlV (dl_setThreadState _ _ s' w hw) (hbase b0 e0).2.2.2.2
      obtain ⟨r, s1⟩ := w
      dsimp only at hsts hv1 hdd
      have hcaps : ∀ p ∈ (cap, sl) :: ex, SInvU.capAt s1 p.2 = some p.1 := by
        intro p hp
        show (uV s1).2.1 p.2 = some p.1
        rw [hv1]
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hcap
        · exact (hex p hp).1
      have hT1 : ∀ b0, b = .base b0 → ∀ t ∈ invRT b0, HasTC s1 t := by
        intro b0 e0
        have h := (hbase b0 e0).1
        intro t ht
        have e1 : uV s1 = uV s' := hv1.trans hv'.symm
        subst e0
        have hn := VmFin.fl4DecodeInvocationV_base _ _ _ _ _ _ _ _ _ _ _ hb0
        have htg : TgI cap b0 := okv_tgI fp info.miLabel x0.1 cptr sl cap ex buf x0.2 hvx b0 s' hn
        exact hasTC_of_tg hv1 hcap htg t ht
      have hP : FP N [ct] s1 :=
        ⟨⟨⟨hsts.1.1.1, nq_weak_nil _ hsts.1.1.2.1⟩, hsts.1.2⟩, hsts.1.1.2.2.2.1⟩
      have hct1 : s1.curThread ∈ [ct] := by rw [hsts.1.1.2.2.1]; simp
      have hperf : ∀ z2 ∈ ((fl4PerformInvocationVF (Z := Unit) onCore remoteCur blocking calling don b).run s1).1,
          FP3 fp z2 := by
        intro z2 hz2
        have hD := dpe_performVF onCore remoteCur blocking calling don b s1 hsts.2.2 hdd z2 hz2
        have hFo := (fo_fl4PerformInvocationVF N onCore remoteCur blocking calling don fp b s1 [ct] hP hct1
          (fun b0 e0 => ⟨hT1 b0 e0, (hbase b0 e0).2.1, by rw [hv1]; exact (hbase b0 e0).2.2.1,
            by rw [hv1]; exact (hbase b0 e0).2.2.2.1⟩)
          (fun i e0 => by subst e0; exact VmFin.nt_eptInvSlot hdm hcaps)
          (fun i e0 => by
            subst e0
            obtain ⟨v, -, hd⟩ := hdm
            exact VmFin.nt_vcpuInv hd hcaps)
          hno z2 hz2).1
        have hG : (∀ i, b ≠ .setEptRoot i) → VmFin.VG z2.2 := fun h =>
          vg_fl4PerformInvocationVF onCore remoteCur blocking calling don b s1 hsts.2.1
            (fun b0 e0 => ⟨by rw [hv1]; exact (hbase b0 e0).2.2.1, by rw [hv1]; exact (hbase b0 e0).2.2.2.1⟩)
            (fun i e0 => by subst e0; exact ⟨cap, sl, ex, hdm, hcaps⟩)
            (fun i e0 => by
              subst e0
              obtain ⟨v, -, hd⟩ := hdm
              exact ⟨v, cap, sl, ex, hd, hcaps⟩)
            (fun i e0 => absurd e0 (h i)) z2 hz2
        have hV : SInvIV.IdleVtS z2.2 := by
          by_cases he : ∃ i, b = .setEptRoot i
          · obtain ⟨i, rfl⟩ := he
            simp only [fl4PerformInvocationVF] at hz2
            obtain ⟨q, hq, eq⟩ := mem_ret_bindE hz2
            rw [eq]
            exact idleVtS_setEptRoot (N := N) i s1 hsts.2.1 q hq
          · exact (hG fun i e => he ⟨i, e⟩).2.2.2
        refine ⟨⟨⟨hD, fpuOwnOK_of_ft hFo.2, hV⟩, fun e => hG (hno e)⟩, fun hE => ?_⟩
        by_cases he : ∃ i, b = .setEptRoot i
        · obtain ⟨i, rfl⟩ := he
          simp only [fl4PerformInvocationVF] at hz2
          obtain ⟨q, hq, ⟨u, hu, hr⟩ | ⟨e, he', rfl⟩⟩ := ft_mem_bindE hz2
          · rw [Set.mem_singleton_iff.1 hr] at hE; cases hE
          · exact vg_setEptRootErr i s1 hsts.2.1 q hq he'
        · exact hG fun i e => he ⟨i, e⟩
      obtain ⟨z2, hz2, ⟨rp, hr, hy⟩ | ⟨e, he2, rfl⟩⟩ := ft_mem_bindE hy
      · have hs2 := (hperf z2 hz2).1
        obtain ⟨r2, s2⟩ := z2
        simp only at hr; subst hr
        obtain ⟨q, -, eq⟩ := ft_mem_liftE hy
        refine ⟨?_, fun h => by rw [eq] at h; cases h⟩
        exact ik_tailS3 (P := FQ fp) ct calling rp
          (fq_keep (dl_getThreadState _) (fun _ => oi_getThreadState _) (fun _ => uk_getThreadState _)
            (fun _ => nk_getThreadState _) (fun _ => SInvG.idk_getThreadState _))
          (fq_keep (dl_replyFromKernel _ _) (fun _ => oi_replyFromKernel _ _) (fun _ => uk_replyFromKernel _ _)
            (fun _ => nk_replyFromKernel _ _) (fun _ => SInvG.idk_replyFromKernel _ _))
          (fq_keep (dl_setThreadState _ _) (fun _ => oi_setThreadState _ _) (fun _ => uk_setThreadState _ _)
            (fun _ => by nk_auto) (fun _ => by idk_auto)) s2 hs2 y hy
      · have h := hperf z2 hz2
        exact ⟨h.1, fun _ => h.2 (by rw [he2])⟩
    · obtain ⟨w, -, h⟩ := ft_mem_liftE hz
      rw [h] at hee; cases hee

/-! ## The syscall arms and the front -/

theorem f3_recv {σ : State Unit} (h : DomListOK σ ∧ FpuOwnOK σ ∧ VmFin.VG σ) (b c : Bool)
    (z : Unit × State Unit) (hz : z ∈ (handleRecv (Z := Unit) b c σ).1) : F3 z.2 := by
  obtain ⟨hD, hF, -, hV⟩ := recvFinFrames b c hz h.1 h.2.1 h.2.2
  exact ⟨hD, hF, hV⟩

theorem f3_recvW {P : State Unit → Prop} (hP : ∀ σ, P σ → DomListOK σ ∧ FpuOwnOK σ ∧ VmFin.VG σ) (b c : Bool)
    (σ : State Unit) (hσ : P σ) (y : Except Unit Unit × State Unit)
    (hy : y ∈ ((withoutPreemption (Z := Unit) (handleRecv b c)).run σ).1) : FR y := by
  obtain ⟨w, hw, rfl⟩ := ft_mem_liftE hy
  exact fr_ok (f3_recv (hP σ hσ) b c w hw)

theorem fi_recvPre {N : Irq → ObjRef} {ct : ObjRef} {σ : State Unit} (h : FI N ct σ) :
    DomListOK σ ∧ FpuOwnOK σ ∧ VmFin.VG σ := ⟨h.2.2, fpuOwnOK_of_ft h.1.2, h.2.1⟩

theorem fi_capReg {N : Irq → ObjRef} {ct : ObjRef} (r : Register) :
    IKE (FI N ct) (NonDetE.liftE (ε := Unit) (getCapReg (Z := Unit) r)) :=
  fi_keep (by juf_auto) (by dl_auto) (fun _ => by uk_auto) (fun _ => by nk_auto) (fun _ => by idk_auto)

set_option maxHeartbeats 8000000 in
theorem f3_syscallVF (hnd : numDomains = 1) (N : Irq → ObjRef) (ct : ObjRef) (onCore remoteCur : ObjRef → Bool)
    (rep : Bool) (c : Syscall) (σ : State Unit) (hσ : FI N ct σ) (y : Except Unit Unit × State Unit)
    (hy : y ∈ ((fl4HandleSyscallVF (Z := Unit) onCore remoteCur rep c).run σ).1) : FR y := by
  have hCap : ∀ (r : Register) (z : Except Unit CapRef × State Unit),
      z ∈ ((NonDetE.liftE (ε := Unit) (getCapReg (Z := Unit) r)).run σ).1 → FI N ct z.2 :=
    fun r z hz => fi_capReg r σ hσ z hz
  have hInv : ∀ (cl bl dn : Bool) (r : Register), ∀ y ∈ ((do
      let cptr ← NonDetE.liftE <| getCapReg (Z := Unit) r
      fl4HandleInvocationVF onCore remoteCur rep cl bl dn false cptr : PMonad Unit Unit).run σ).1, FR y := by
    intro cl bl dn r y hy
    obtain ⟨z, hz, ⟨a, -, hy⟩ | ⟨e, he, -⟩⟩ := ft_mem_bindE hy
    · have h := fin_hiVF hnd N ct onCore remoteCur rep cl bl dn false _ _ (hCap r z hz) y hy
      exact ⟨h.1.1, h.2⟩
    · obtain ⟨w, -, h⟩ := ft_mem_liftE hz; rw [h] at he; cases he
  have hSR : ∀ (r : Register) (cl bl dn b c : Bool), ∀ y ∈ ((do
      let cptr ← withoutPreemption (Z := Unit) (getCapReg r)
      fl4HandleInvocationVF onCore remoteCur rep cl bl dn true cptr
      withoutPreemption (handleRecv b c) : PMonad Unit Unit).run σ).1, FR y := by
    intro r cl bl dn b c y hy
    obtain ⟨z, hz, ⟨a, -, hy⟩ | ⟨e, he, -⟩⟩ := ft_mem_bindE hy
    swap
    · obtain ⟨w, -, h⟩ := ft_mem_liftE hz; rw [h] at he; cases he
    have h1 : FI N ct z.2 := hCap r z hz
    obtain ⟨z2, hz2, ⟨a2, -, hy⟩ | ⟨e, he, rfl⟩⟩ := ft_mem_bindE hy
    · have h2 := (fin_hiVF hnd N ct onCore remoteCur rep cl bl dn true _ _ h1 z2 hz2).1
      exact f3_recvW (P := fun s => FQ true s) (fun s h => ⟨h.1.1, h.1.2.1, h.2 rfl⟩) b c _ h2 y hy
    · have h2 := fin_hiVF hnd N ct onCore remoteCur rep cl bl dn true _ _ h1 z2 hz2
      exact ⟨h2.1.1, fun _ => h2.2 (by rw [he])⟩
  cases c
  case sysSend => simp only [fl4HandleSyscallVF] at hy; exact hInv _ _ _ _ y hy
  case sysNBSend => simp only [fl4HandleSyscallVF] at hy; exact hInv _ _ _ _ y hy
  case sysCall => simp only [fl4HandleSyscallVF] at hy; exact hInv _ _ _ _ y hy
  case sysReplyRecv => simp only [fl4HandleSyscallVF] at hy; exact hSR _ _ _ _ _ _ y hy
  case sysNBSendRecv => simp only [fl4HandleSyscallVF] at hy; exact hSR _ _ _ _ _ _ y hy
  case sysNBSendWait => simp only [fl4HandleSyscallVF] at hy; exact hSR _ _ _ _ _ _ y hy
  case sysYield =>
    simp only [fl4HandleSyscallVF] at hy
    obtain ⟨w, hw, rfl⟩ := ft_mem_liftE hy
    have h := fi_recvPre hσ
    obtain ⟨hD, hF, -, hV, -⟩ := yieldFinFrames hw h.1 h.2.1 h.2.2
    exact fr_ok ⟨hD, hF, hV⟩
  all_goals
    simp only [fl4HandleSyscallVF] at hy
    exact f3_recvW (fun _ h => fi_recvPre h) _ _ σ hσ y hy

theorem f3_eventVF (hnd : numDomains = 1) (N : Irq → ObjRef) (ct : ObjRef) (onCore remoteCur : ObjRef → Bool)
    (rep : Bool) (c : Syscall) (σ : State Unit) (hσ : FI N ct σ) (y : Except Unit Unit × State Unit)
    (hy : y ∈ ((fl4HandleEventVF (Z := Unit) onCore remoteCur rep (.syscallEvent c)).run σ).1) : FR y := by
  simp only [fl4HandleEventVF] at hy
  obtain ⟨z, hz, ⟨a, -, hy⟩ | ⟨e, he, -⟩⟩ := ft_mem_bindE hy
  swap
  · obtain ⟨w, -, h⟩ := ft_mem_liftE hz; rw [h] at he; cases he
  have h1 : FI N ct z.2 :=
    fi_keep (N := N) (ct := ct) (m := NonDetE.liftE (ε := Unit) (updateTimeStamp (Z := Unit))) (by juf_auto)
      (by dl_auto) (fun _ => by uk_auto) (fun _ => by nk_auto) (fun _ => by idk_auto) σ hσ z hz
  obtain ⟨z2, hz2, ⟨r, hr, hy⟩ | ⟨e, he, -⟩⟩ := ft_mem_bindE hy
  swap
  · obtain ⟨w, -, h⟩ := ft_mem_liftE hz2; rw [h] at he; cases he
  obtain ⟨w, hw, rfl⟩ := ft_mem_liftE hz2
  simp only [Except.ok.injEq] at hr
  subst hr
  unfold NonDetE.whenE at hy
  split at hy
  · rename_i hr
    rw [SInv.checkBudgetRestart_true hw hr] at hy
    exact f3_syscallVF hnd N ct onCore remoteCur rep c _ h1 y hy
  · rw [Set.mem_singleton_iff.1 hy]
    have hg : VmFin.VG w.2 := VmFin.vg_step (fun _ _ => SInvIV.iw_checkBudgetRestart)
      (fun _ _ => SInvG.sg_checkBudgetRestart) (fun _ => SInvU.nk_checkBudgetRestart)
      (fun _ => SInvG.idk_checkBudgetRestart) _ h1.2.1 w hw
    exact ⟨⟨domListOK_of_dlV (dl_checkBudgetRestart _ w hw) h1.2.2,
      fpu_oi (fun _ => SInvF.oi_checkBudgetRestart) _ (fpuOwnOK_of_ft h1.1.2) w hw, hg.2.2.2⟩, fun e => by cases e⟩

theorem rvmOi_preemptionPathVF {N : SInvAll.OIx} (onCore remoteCur : ObjRef → Bool) :
    SInvAll.OIK N (preemptionPathVF (Z := Unit) onCore remoteCur) :=
  ik_preG3 onCore remoteCur (fun _ f => (by orv_auto : SInvAll.OIK N (NonDet.gets f)))
    (by orv_auto : SInvAll.OIK N (checkBudget (Z := Unit)))
    (fun c b => (by orv_auto : SInvAll.OIK N (chargeBudget (Z := Unit) c b)))
    (fun sc => (by orv_auto : SInvAll.OIK N (getScActive (Z := Unit) sc)))
    (by orv_auto : SInvAll.OIK N (NonDet.modify fun s : State Unit => { s with consumedTime := 0 }))
    (by orv_auto : SInvAll.OIK N (doMachineOp (Z := Unit) (getActiveIRQ true)))
    (by orv_auto : SInvAll.OIK N (handleSpuriousIrq (Z := Unit)))
    (fun i => ik_hiG3 _ i
      (by orv_auto : SInvAll.OIK N (doMachineOp (Z := Unit) (do maskInterrupt true i; ackInterrupt i)))
      (by orv_auto : SInvAll.OIK N (getIrqState (Z := Unit) i))
      (by orv_auto : SInvAll.OIK N (getIrqSlot (Z := Unit) i))
      (fun sl => (by orv_auto : SInvAll.OIK N (getCap (Z := Unit) sl)))
      (fun _ _ => SInvAll.oi_sendSignalVF _ _ _ _)
      (by orv_auto : SInvAll.OIK N (archMaskIrqSignal (Z := Unit) i))
      (by orv_auto : SInvAll.OIK N (doMachineOp (Z := Unit) ackDeadlineIRQ))
      (by orv_auto : SInvAll.OIK N (NonDet.modify fun s : State Unit => { s with reprogramTimer := true }))
      (by orv_auto : SInvAll.OIK N (NonDet.fail : NonDet (State Unit) Unit))
      (by orv_auto : SInvAll.OIK N (handleReservedIrq (Z := Unit) i))
      (by orv_auto : SInvAll.OIK N (doMachineOp (Z := Unit) (ackInterrupt i))))

theorem rvmOi_syscallVF {N : SInvAll.OIx} (onCore remoteCur : ObjRef → Bool) (rep : Bool) (c : Syscall) :
    SInvAll.OIKE N (fl4HandleSyscallVF (Z := Unit) onCore remoteCur rep c) := by
  have hI := fun cl bl dn fp cptr => SInvAll.oi_fl4HandleInvocationVF (N := N) onCore remoteCur rep cl bl dn fp cptr
  have hC : ∀ r, SInvAll.OIKE N (NonDetE.liftE (ε := Unit) (getCapReg (Z := Unit) r)) :=
    fun r => SInv.ike_liftE (SInvAll.oi_getCapReg r)
  have hR : ∀ b c, SInvAll.OIKE N (withoutPreemption (Z := Unit) (handleRecv b c)) :=
    fun b c => SInv.ike_liftE (SInvAll.oi_handleRecv b c)
  have hSR : ∀ r cl bl dn b c, SInvAll.OIKE N (do
      let cptr ← withoutPreemption (Z := Unit) (getCapReg r)
      fl4HandleInvocationVF onCore remoteCur rep cl bl dn true cptr
      withoutPreemption (handleRecv b c)) := fun r cl bl dn b c =>
    SInv.ike_bind (hC r) fun _ => SInv.ike_bind (hI _ _ _ _ _) fun _ => hR b c
  cases c <;> simp only [fl4HandleSyscallVF]
  case sysYield => exact SInv.ike_liftE SInvAll.oi_handleYield
  case sysSend => exact SInv.ike_bind (hC _) fun _ => hI _ _ _ _ _
  case sysNBSend => exact SInv.ike_bind (hC _) fun _ => hI _ _ _ _ _
  case sysCall => exact SInv.ike_bind (hC _) fun _ => hI _ _ _ _ _
  case sysReplyRecv => exact hSR _ _ _ _ _ _
  case sysNBSendRecv => exact hSR _ _ _ _ _ _
  case sysNBSendWait => exact hSR _ _ _ _ _ _
  all_goals exact hR _ _

theorem rvmOi_eventVF {N : SInvAll.OIx} (onCore remoteCur : ObjRef → Bool) (rep : Bool) (c : Syscall) :
    SInvAll.OIKE N (fl4HandleEventVF (Z := Unit) onCore remoteCur rep (.syscallEvent c)) := by
  simp only [fl4HandleEventVF]
  refine SInv.ike_bind (SInv.ike_liftE SInvAll.oi_updateTimeStamp) fun _ =>
    SInv.ike_bind (SInv.ike_liftE SInvAll.oi_checkBudgetRestart) fun r => ?_
  unfold NonDetE.whenE
  split
  · exact rvmOi_syscallVF _ _ _ _
  · first | exact SInv.ike_returnOk _ | exact SInv.ike_pure _

/-- **The finish facts at every outcome of the extended syscall front** (module docstring). The entry facts are the
native carried ones and `IdleVtS`. -/
theorem specFrontVF_f3 (hnd : numDomains = 1) (onCore remoteCur : ObjRef → Bool) (c : Syscall) {σ : State Unit}
    (ha : ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧ activeSt x.tcbState)
    (hN : NtfnQB σ ∧ EpQB σ) (hU : UtInv3 σ) (hL : IfLiveT σ) (hF : FT σ)
    (hS : SInvG.SpecGlobS σ) (hI : SInvG.IdleOutV σ) (hV : SInvIV.IdleVtS σ) (hD : DomListOK σ) :
    ∀ y ∈ (specFrontVF onCore remoteCur c σ).1, F3 y.2 := by
  obtain ⟨x0, hx0, ha0⟩ := ha
  intro y ⟨y2, h2, hy⟩
  have hNQ : NQ [σ.curThread] σ := nq_cons ((nq_nil_iff σ).2 hN) fun x hx => by
    rw [hx0] at hx; cases hx; exact ok_of_active ha0
  have hJ : JF σ.interruptIrqNode σ.curThread σ :=
    ⟨⟨il_consT ((il_nil_iff σ).2 hL) (hL _ x0 hx0 (live_of_active ha0)), hNQ, rfl, hU, rfl⟩, hF⟩
  have h0 : FI σ.interruptIrqNode σ.curThread σ := ⟨hJ, ⟨hS, hI, hU, hV⟩, hD⟩
  have h1 : FI σ.interruptIrqNode σ.curThread y2.2 := by
    have hJF : IK (JF σ.interruptIrqNode σ.curThread) (fl4SyscallFaultIP (Z := Unit) σ.curThread) :=
      jufK_of (ju_ofK (SInv.il_fl4SyscallFaultIP _) (SInv.nq_fl4SyscallFaultIP _) (SInv.ct_fl4SyscallFaultIP _)
        (fun _ => SInvU.uk_fl4SyscallFaultIP _) (SInvU.nk_fl4SyscallFaultIP _))
        (fun _ => SInv.il_fl4SyscallFaultIP _) (fun _ => SInvF.oi_fl4SyscallFaultIP _)
    exact ⟨hJF σ hJ y2 h2,
      vg_view (fun _ => SInvU.uk_fl4SyscallFaultIP _) (fun _ => SInvU.nk_fl4SyscallFaultIP _)
        (fun _ => SInvG.idk_fl4SyscallFaultIP _) σ h0.2.1 y2 h2,
      domListOK_of_dlV (dl_fl4SyscallFaultIP _ σ y2 h2) hD⟩
  unfold NonDetE.handleE at hy
  obtain ⟨z, hz, hy⟩ := hy
  have hz' : FR z := f3_eventVF hnd _ _ onCore remoteCur true c _ h1 z hz
  obtain ⟨r, s⟩ := z
  cases r with
  | ok a => rw [Set.mem_singleton_iff.1 hy]; exact hz'.1
  | error e =>
    obtain ⟨w, hw, rfl⟩ := ft_mem_liftE (m := preemptionPathVF (Z := Unit) onCore remoteCur) hy
    exact f3_preemptionPathVF _ _ s hz'.1 (hz'.2 rfl) w hw

/-- **No thread becomes `runningVM` in the extended syscall front.** -/
theorem specFrontVF_rvm (onCore remoteCur : ObjRef → Bool) (c : Syscall) (σ : State Unit) :
    ∀ y ∈ (specFrontVF onCore remoteCur c σ).1, RvmSub σ y.2 := by
  have h : ∀ N : SInvAll.OIx, SInvAll.OIK N (fl4SyscallFaultIP (Z := Unit) σ.curThread >>= fun _ =>
      ExceptT.run (NonDetE.handleE (fl4HandleEventVF (Z := Unit) onCore remoteCur true (.syscallEvent c))
        (fun _ => withoutPreemption (preemptionPathVF onCore remoteCur)))) := by
    intro N
    refine SInv.ik_bind (SInvAll.oi_fl4SyscallFaultIP _) fun _ => ?_
    intro s hs y hy
    unfold NonDetE.handleE at hy
    obtain ⟨z, hz, hy⟩ := hy
    have hz' := rvmOi_eventVF onCore remoteCur true c s hs z hz
    obtain ⟨r, s1⟩ := z
    cases r with
    | ok a => rw [Set.mem_singleton_iff.1 hy]; exact hz'
    | error e =>
      obtain ⟨w, hw, rfl⟩ := ft_mem_liftE (m := preemptionPathVF (Z := Unit) onCore remoteCur) hy
      exact rvmOi_preemptionPathVF _ _ s1 hz' w hw
  intro y hy
  exact h ⟨.runningVM, fun o => ∃ x, σ.kheap o = some (.tcb x) ∧ x.tcbState = .runningVM, Or.inr rfl⟩ σ
    (fun _ x hp hs => ⟨x, hp, hs⟩) y hy

end

end Fl4Proofs.P3.FinFront
