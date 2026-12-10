/-
P4 (DESIGN.md §9), S2c, AArch64: **FL4 TCB invocations `invokeFl4Tcb` keep `Integrity` and `PasRefined`**
(rows c6 `setFlags` / c7 `fpuTransfer`, `setTimer`, `setPacKeys`; l4v has no analogue, FL4 Ext).

* `setFlags`: a TCB flags write (policy-neutral `threadSet`) and `fpuRelease` (`AcTcbFpu`) of a subject-owned thread.
* `setTimer`: the per-core timer queue is outside the ported state; the step only sets `reprogramTimer`.
* `setPacKeys`: no state change.
* `fpuTransfer`: `fl4FpuFlush` (save the live FPU image into the owned TCB), then either a write of the 520-byte FPU
  image into the user frame (`toFrame`) or a read from it (`fromFrame`, followed by releasing the owner).  The write
  needs **write authority over the frame bytes**: premise `hfr : ∀ n < 520, aag.hasAuthTo {aag.subject} .write (frame + n)`
  (l4v `integrity_mem` `write`; discharged at S3b from the frame cap's write right: `sbta_caps` +
  `vspaceCapRightsToAuth`, so a frame of another label is allowed; ownership is *not* assumed).
Premise otherwise: `aag.objAbs t = aag.subject` (from `ThreadCap`, `PolicyWf.1`).
-/
import Fl4ProofsA64.P4.AcTcbFpu
import Fl4ProofsA64.P4.AcScBase
import Fl4ProofsA64.P4.AcUtReset1

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem mapMx_store_gen {ι : Type} (g : ι → Word) (v : ι → Word) : ∀ (l : List ι) {ms ms' : MachineState} {a : Unit},
    (a, ms') ∈ ((NonDet.mapMx (fun i => storeWord (g i) (v i)) l : NonDet MachineState Unit) ms).1 →
    MemOnly ms ms' ∧ ∀ x, ms'.underlyingMemory x ≠ ms.underlyingMemory x →
      ∃ i ∈ l, ∃ k : Nat, k < 8 ∧ x = g i + BitVec.ofNat 64 k
  | [], ms, ms', a, h => by
    have : (a, ms') = ((), ms) := h
    have e := (Prod.mk.inj this).2
    subst e
    exact ⟨MemOnly.refl _, fun x hx => absurd rfl hx⟩
  | i :: l, ms, ms', a, h => by
    obtain ⟨⟨u1, ms1⟩, hy1, h1⟩ := nbind_mem (m := storeWord (g i) (v i))
      (f := fun _ => NonDet.mapMx (fun i => storeWord (g i) (v i)) l) h
    obtain ⟨-, k1, w1⟩ := storeWord_spec hy1
    obtain ⟨k2, w2⟩ := mapMx_store_gen g v l h1
    refine ⟨k1.trans k2, fun x hx => ?_⟩
    by_cases hx1 : ms1.underlyingMemory x = ms.underlyingMemory x
    · obtain ⟨q, hq, k, hk, e⟩ := w2 x (by rw [hx1]; exact hx)
      exact ⟨q, List.mem_cons_of_mem _ hq, k, hk, e⟩
    · obtain ⟨k, hk, e⟩ := w1 x hx1
      exact ⟨i, List.mem_cons_self .., k, hk, e⟩

theorem ofNat_add_k (frame : Word) (a k : Nat) :
    frame + BitVec.ofNat 64 a + BitVec.ofNat 64 k = frame + BitVec.ofNat 64 (a + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- The 520 bytes `frame .. frame + 519` are the only ones `fl4FpuToFrame` writes. -/
theorem fl4FpuToFrame_spec {frame : Word} {image : FpuState} {ms ms' : MachineState} {a : Unit}
    (h : (a, ms') ∈ (fl4FpuToFrame frame image ms).1) :
    MemOnly ms ms' ∧ ∀ x, ms'.underlyingMemory x ≠ ms.underlyingMemory x →
      ∃ n : Nat, n < 520 ∧ x = frame + BitVec.ofNat 64 n := by
  unfold fl4FpuToFrame at h
  obtain ⟨⟨u1, ms1⟩, hy1, h1⟩ := nbind_mem h
  obtain ⟨k1, w1⟩ := mapMx_store_gen (fun i : Fin fpuRegsLen => frame + BitVec.ofNat 64 (8 * i.val))
    (fun i => image.fpuRegs i) _ hy1
  obtain ⟨-, k2, w2⟩ := storeWord_spec h1
  refine ⟨k1.trans k2, fun x hx => ?_⟩
  by_cases hx1 : ms'.underlyingMemory x = ms1.underlyingMemory x
  · obtain ⟨i, -, k, hk, e⟩ := w1 x (fun h => hx (hx1.trans h))
    have hi : i.val < 64 := i.isLt
    exact ⟨8 * i.val + k, by omega, by rw [e]; exact ofNat_add_k _ _ _⟩
  · obtain ⟨k, hk, e⟩ := w2 x hx1
    refine ⟨512 + k, by omega, ?_⟩
    rw [e, show (512 : Word) = BitVec.ofNat 64 512 from rfl]
    exact ofNat_add_k _ _ _

/-- A machine-memory write with `write` authority over every changed byte (l4v `integrity_mem` `write`). -/
theorem Integrity.of_memWriteT (σ : State Z) (ms' : MachineState) (hm : MemOnly σ.machineState ms')
    (hw : ∀ x, ms'.underlyingMemory x ≠ σ.machineState.underlyingMemory x → aag.hasAuthTo {aag.subject} .write x) :
    Integrity aag σ { σ with machineState := ms' } where
  obj x := IntegrityObj.refl _ _
  cdt q := Or.inl rfl
  irq i := IntegrityIrq.refl _ _ _ _
  rq d p := IntegrityRq.refl _ _ _ _
  relq := IntegrityRelQ.refl _ _ _ _
  mem x := by
    by_cases he : ms'.underlyingMemory x = σ.machineState.underlyingMemory x
    · exact .orefl he.symm
    · exact .write (hw x he)
  dev x := .orefl (by rw [hm.dev])
  asids x a := IntegrityAsids.of_eq rfl rfl x a
  hyp x := by
    refine ⟨rfl, fun _ => ⟨rfl, Or.inl ?_⟩⟩
    show _ = vcpuOfState ms'.vcpuState _ _ _
    rw [hm.vcpu]
    all_goals rfl
  fpu x := fun _ => by
    show _ = fpuOfState ms'.fpuState _ _
    rw [hm.fpu]
    all_goals rfl

theorem fl4FpuToFrame_piv {frame : Word} {image : FpuState}
    (hfr : ∀ n, n < 520 → aag.hasAuthTo {aag.subject} .write (frame + BitVec.ofNat 64 n)) :
    PIV aag (doMachineOp (fl4FpuToFrame frame image) : SMonad Z Unit) := by
  intro s hs x hx
  obtain ⟨ms', e, hm⟩ := doMachineOp_mem hx
  obtain ⟨hmo, hw⟩ := fl4FpuToFrame_spec hm
  rw [e]
  exact ⟨Integrity.of_memWriteT s ms' hmo fun z hz => by
    obtain ⟨n, hn, rfl⟩ := hw z hz
    exact hfr n hn, hs.of_same rfl rfl rfl rfl⟩

theorem MKp.assert (P : Prop) : MKp (NonDet.assert P : NonDet MachineState Unit) := by
  intro ms y hy
  obtain ⟨-, e⟩ := hy
  subst e
  exact MachineKeep.refl _

theorem loadWord_mkp (p : Word) : MKp (loadWord p) := by
  unfold loadWord
  exact MKp.bind (MKp.gets _) fun _ => MKp.bind (MKp.assert _) fun _ => MKp.pure _

theorem MKp.mapM {α β : Type} {f : α → NonDet MachineState β} (h : ∀ a, MKp (f a)) :
    ∀ l : List α, MKp (NonDet.mapM f l)
  | [] => by unfold NonDet.mapM; exact MKp.pure _
  | a :: l => by
    unfold NonDet.mapM
    exact MKp.bind (h a) fun _ => MKp.bind (MKp.mapM h l) fun _ => MKp.pure _

theorem fl4FpuFromFrame_mkp (frame : Word) : MKp (fl4FpuFromFrame frame) := by
  unfold fl4FpuFromFrame
  exact MKp.bind (MKp.mapM (fun _ => loadWord_mkp _) _) fun _ => MKp.bind (loadWord_mkp _) fun _ => MKp.pure _

theorem fl4FpuFlush_piv {t : ObjRef} (ho : aag.objAbs t = aag.subject) : PIV aag (fl4FpuFlush t : SMonad Z Unit) := by
  unfold fl4FpuFlush
  exact PIV.bind (PIV.gets _) fun _ => PIV.when _ fun _ =>
    IV.conseq (saveFpuState_iv ho (fun _ => True)) (fun s hs => ⟨hs, trivial⟩) (fun _ s hs => hs.1)

theorem PIV.select {α : Type} (A : Set α) : PIV aag (NonDet.select A : SMonad Z α) :=
  PIV.ro fun s y hy => hy.2

/-- `TCBFpuTransfer` (`hfr` only for `toFrame`). -/
theorem invokeFl4Tcb_fpuTransfer_pive {t : ObjRef} (ho : aag.objAbs t = aag.subject) (toFrame : Bool)
    (frame : ObjRef)
    (hfr : toFrame = true → ∀ n, n < 520 → aag.hasAuthTo {aag.subject} .write (frame + BitVec.ofNat 64 n)) :
    PIVE aag (invokeFl4Tcb (.fpuTransfer t toFrame frame) : PMonad Z (List Data)) := by
  simp only [invokeFl4Tcb]
  refine PIVE.liftE ?_
  refine PIV.bind (fl4FpuFlush_piv ho) fun _ => ?_
  try dsimp only
  refine PIV.ite (Z := Z) (toFrame = true) (fun hT => ?_) (fun _ => ?_)
  · exact PIV.bind (PIV.asUser ho) fun _ => PIV.bind (fl4FpuToFrame_piv (Z := Z) (aag := aag) (hfr hT)) fun _ => PIV.pure _
  · refine PIV.bind ?_ fun _ => PIV.bind (PIV.asUser ho) fun _ => ?_
    · exact IV.conseq (iv_machine (fl4FpuFromFrame_mkp frame) (fun _ => True)) (fun s hs => ⟨hs, trivial⟩)
        (fun _ s hs => hs.1)
    refine IV.bind (Q' := fun owner s => PasRefined aag s ∧ s.archState.armCurrentFpuOwner = owner)
      (IV.gets _ fun s hs => ⟨hs, rfl⟩) fun owner => ?_
    refine IV.bind (Q' := fun _ s => PasRefined aag s)
      (IV.when (owner = some t) (fun h => ?_) (fun s hs _ => hs.1)) fun _ => PIV.pure _
    exact IV.conseq (setArmCurrentFpuOwner_none_iv (Z := Z) (aag := aag) (some t))
      (fun s hs => ⟨hs.1, hs.2.trans h, fun o h' => by cases h'; exact ho⟩) (fun _ s hs => hs)

/-- `TCBSetFlags`. -/
theorem invokeFl4Tcb_setFlags_pive {t : ObjRef} (ho : aag.objAbs t = aag.subject) (c s : Data) :
    PIVE aag (invokeFl4Tcb (.setFlags t c s) : PMonad Z (List Data)) := by
  simp only [invokeFl4Tcb]
  refine PIVE.liftE ?_
  refine PIV.bind (PIV.threadGet _ _) fun _ => PIV.bind (PIV.select _) fun _ => ?_
  refine PIV.bind ?_ fun _ => PIV.bind (PIV.when _ fun _ => fpuRelease_piv ho) fun _ => PIV.pure _
  exact PIV.threadSet ho fun x => TcbPolEq.flags x _

/-- `TCBSetTimer`. -/
theorem invokeFl4Tcb_setTimer_pive (t : ObjRef) (d b : Data) :
    PIVE aag (invokeFl4Tcb (.setTimer t d b) : PMonad Z (List Data)) := by
  simp only [invokeFl4Tcb]
  refine PIVE.liftE ?_
  refine PIV.bind (PIV.select _) fun queue => ?_
  cases hh : fl4SetTcbTimer queue t d b with
  | mk q e =>
    exact PIV.bind (PIV.modify _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩) fun _ =>
      PIV.pure _

theorem invokeFl4Tcb_setPacKeys_pive (t : ObjRef) (f : Data) (k : List Data) :
    PIVE aag (invokeFl4Tcb (.setPacKeys t f k) : PMonad Z (List Data)) := by
  simp only [invokeFl4Tcb]
  exact PIVE.returnOk _

end

end Fl4ProofsA64.P4
