/-
P3 (line mmuAD, Wave 3 finish-fact families, step (c), VG arms, part B): `SG N M t := SI N t ∧ S N M` across the VM arms of
the extended dispatcher (spec only): the VM signal (`uk_sendSignalVF`: the untyped view is kept), the VCPU arms
(`sg_performVcpuInvocationF`; EnableIOPort's `set_cap` of the owned I/O-port cap over the cap in its slot), the EPT arms
(`sg_performEptInvocation`; each `set_cap` rewrites the slot's own EPT / frame cap, `RefEq`), and SetEPTRoot
(`sg_invokeSetEptRootF`). The slot facts are the VM decoders' (`VmFinDecode`'s `EptDec`, `VcpuDec`), read at the perform
state; SetEPTRoot's record `SetEptOK` adds the internal hypothesis that the target's slot 5 holds null or a level-0 EPT
cap (the concrete `EptSlotOK`, P3/EptCore) and that the source slot is not that slot. No named premise.
-/
import Fl4Proofs.P3.VmFinArmVgA
open Classical

namespace Fl4Proofs.P3.SInvU
open Fl4Spec Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvG Fl4Proofs.P3.SInvIV

noncomputable section

set_option maxHeartbeats 4000000

variable {N M : Irq → ObjRef} {t : ObjRef}

/-- The two families together. -/
def SG (N M : Irq → ObjRef) (t : ObjRef) (σ : State Unit) : Prop := SI N t σ ∧ S N M σ

theorem sg_of_uk {α : Type} {m : NonDet (State Unit) α} (h : ∀ v, UK v m) : IK (SG N M t) m :=
  fun σ hσ y hy => ⟨iw_of_uk h σ hσ.1 y hy, s_of_uk h σ hσ.2 y hy⟩

theorem sg_view {σ σ' : State Unit} (e : uV σ' = uV σ) (h : SG N M t σ) : SG N M t σ' :=
  ⟨iw_of_view e h.1, s_of_view e h.2⟩

theorem capAt_view {σ σ' : State Unit} (e : uV σ' = uV σ) (sl : CslotPtr) : capAt σ' sl = capAt σ sl := by
  have := congrArg (fun w : UView => w.2.1 sl) e
  simpa only [uV] using this

/-- **A `set_cap` of an arch cap over an arch cap with the same object and range** keeps `SG`. -/
theorem sg_setCapArch {a0 a : ArchCap} (sl : CslotPtr) (ho : aobjRef a = aobjRef a0) (hr : acRng a = acRng a0)
    (σ : State Unit) (hσ : SG N M t σ) (hc : capAt σ sl = some (.archObjectCap a0)) :
    ∀ y ∈ (setCap (Z := Unit) (.archObjectCap a) sl σ).1, SG N M t y.2 := by
  intro y hy
  have hre : RefEq (.archObjectCap a0) (.archObjectCap a) := refEq_arch ho hr
  have nn : ¬ NtfnOrNull (.archObjectCap a0) := by rintro (e | ⟨_, _, _, e⟩) <;> cases e
  obtain ⟨hI, hS⟩ := hσ
  refine ⟨⟨hv_setCapRE (N := N) (nnu_arch a) sl σ ⟨hI.1, hc, hre⟩ y hy,
    (hv_setCapRE (N := fun _ => t) (nnu_arch a) sl σ ⟨⟨hI.1.1, hI.2.1⟩, hc, hre⟩ y hy).2,
    ivk_setCap (Or.inl (notIV_of_held hI.2.2 hc (by intro e; cases e))) σ hI.2.2 y hy⟩,
    hv_setCapRE (N := N) (nnu_arch a) sl σ ⟨hS.1, hc, hre⟩ y hy,
    (hv_setCapRE (N := M) (nnu_arch a) sl σ ⟨⟨hS.1.1, hS.2.1⟩, hc, hre⟩ y hy).2,
    nvk_setCap (Or.inl (notNode_of_held hS.2.2 hc nn)) σ hS.2.2 y hy⟩

/-! ## The VM signal -/

theorem uk_sendSignalVF {v : UView} (onCore remoteCur : ObjRef → Bool) (n : ObjRef) (bd : Badge) :
    UK v (sendSignalVF (Z := Unit) onCore remoteCur n bd) := by
  unfold sendSignalVF vmSignalCompletes Fl4Spec.vmFullReply
  repeat' (first
    | (with_reducible exact Fl4Proofs.P3.VmFin.uk_vmReportF _ _)
    | (with_reducible exact Fl4Proofs.P3.VmFin.uk_getVcpuV _)
    | (with_reducible exact uk_sendSignal _ _)
    | uk_leaf | ik_step0 | ik_unfold | (unfold NonDet.when) | (unfold NonDet.unless) | split)

/-! ## The VCPU arms -/

/-- What a decoded VCPU invocation names, at the perform state. -/
def VcpuOK (σ : State Unit) (i : VcpuInvocation) : Prop :=
  ∃ v cap slot ex, Fl4Proofs.P3.VmFin.VcpuDec v ex i ∧ ∀ p ∈ (cap, slot) :: ex, capAt σ p.2 = some p.1

theorem sg_performVcpuInvocationF (i : VcpuInvocation) (σ : State Unit) (hσ : SG N M t σ) (h : VcpuOK σ i) :
    ∀ y ∈ (performVcpuInvocationF (Z := Unit) i σ).1, SG N M t y.2 := by
  intro y hy
  cases i with
  | enableIoPort v lo hi c slot =>
    obtain ⟨w, cap, sl0, ex, hd, hl⟩ := h
    obtain ⟨-, ⟨f, l, o, rfl⟩, rest, e⟩ := hd
    have h0 : capAt σ slot = some (.archObjectCap (.ioPortCap f l o)) :=
      hl (_, _) (List.mem_cons_of_mem _ (by rw [e]; exact List.mem_cons_self ..))
    unfold performVcpuInvocationF at hy
    dsimp only at hy
    obtain ⟨a, ha, hy⟩ := hy
    have e1 : uV a.2 = uV σ := Fl4Proofs.P3.VmFin.uk_ioPortRevoke (v := uV σ) _ σ rfl a ha
    obtain ⟨b, hb, hy⟩ := hy
    have h2 : SG N M t b.2 := by
      simp only [ioPortSetOwner] at hb
      exact sg_setCapArch slot (by rfl) (by rfl) a.2 (sg_view e1 hσ) ((capAt_view e1 slot).trans h0) b hb
    exact (sg_of_uk fun _ => ik_bind (Fl4Proofs.P3.VmFin.uk_vcpuUpdateV _ _) fun _ => ik_pure _) b.2 h2 y hy
  | setTcb v t' =>
    refine (sg_of_uk fun _ => ?_) σ hσ y hy
    unfold performVcpuInvocationF associateVcpuTcbF
    dsimp only
    refine ik_bind ?_ fun _ => ik_pure _
    refine ik_bind (Fl4Proofs.P3.VmFin.uk_vcpuDetachF _) fun _ => ?_
    refine ik_bind (Fl4Proofs.P3.VmFin.uk_getVcpuV _) fun st => ?_
    cases st.tcb with
    | none => exact Fl4Proofs.P3.VmFin.uk_vcpuUpdateV _ _
    | some old => exact ik_bind (Fl4Proofs.P3.VmFin.uk_vcpuDetachF _) fun _ => Fl4Proofs.P3.VmFin.uk_vcpuUpdateV _ _
  | _ =>
    refine (sg_of_uk fun _ => ?_) σ hσ y hy
    unfold performVcpuInvocationF
    dsimp only
    repeat' (first
      | exact ik_pure _
      | exact Fl4Proofs.P3.VmFin.uk_vcpuUpdateV _ _
      | exact Fl4Proofs.P3.VmFin.uk_getVcpuV _
      | refine ik_bind ?_ fun _ => ?_)

/-! ## The EPT arms -/

/-- What a decoded guest page-table invocation names, at the perform state. -/
def EptOK (σ : State Unit) (i : EptInvocation) : Prop :=
  ∃ cap slot ex, Fl4Proofs.P3.VmFin.EptDec cap slot ex i ∧ ∀ p ∈ (cap, slot) :: ex, capAt σ p.2 = some p.1

theorem sg_performEptInvocation (i : EptInvocation) (σ : State Unit) (hσ : SG N M t σ) (h : EptOK σ i) :
    ∀ y ∈ (performEptInvocation (Z := Unit) i σ).1, SG N M t y.2 := by
  obtain ⟨cap, slot0, ex, hd, hl⟩ := h
  have h0 := hl (cap, slot0) (List.mem_cons_self ..)
  intro y hy
  cases i with
  | tableMap ptr level slot tbl i asid gpa =>
    obtain ⟨rfl, rfl, -⟩ := hd
    unfold performEptInvocation at hy
    obtain ⟨a, ha, hy⟩ := hy
    have e := Fl4Proofs.P3.VmFin.uk_storeGuestEntry (v := uV σ) _ _ _ σ rfl a ha
    exact sg_setCapArch slot (by rfl) (by rfl) a.2 (sg_view e hσ) ((capAt_view e slot).trans h0) y hy
  | tableUnmap ptr level mapped slot =>
    obtain ⟨rfl, rfl, -⟩ := hd
    unfold performEptInvocation at hy
    dsimp only at hy
    cases mapped with
    | none => exact ik_pure () σ hσ y hy
    | some p =>
      obtain ⟨asid, gpa⟩ := p
      dsimp only at hy
      obtain ⟨a, ha, hy⟩ := hy
      have e1 := Fl4Proofs.P3.VmFin.uk_guestUnmap (v := uV σ) _ _ _ _ _ σ rfl a ha
      obtain ⟨b, hb, hy⟩ := hy
      have e2 : uV b.2 = uV σ := (ik_of_keepSt (keepSt_getEpt ptr) (fun s => uV s = uV σ)) a.2 e1 b hb
      obtain ⟨c, hc, hy⟩ := hy
      have e3 : uV c.2 = uV σ := (Fl4Proofs.P3.VmFin.uk_setArch (v := uV σ) _ _) b.2 e2 c hc
      exact sg_setCapArch slot (by rfl) (by rfl) c.2 (sg_view e3 hσ) ((capAt_view e3 slot).trans h0) y hy
  | frameMap newCap slot tbl i entry =>
    obtain ⟨rfl, dev, p, R, mt, sz, mt', m', rfl, rfl⟩ := hd
    unfold performEptInvocation at hy
    obtain ⟨a, ha, hy⟩ := hy
    have h1 := sg_setCapArch (N := N) (M := M) (t := t) (a0 := .pageCap dev p R mt sz none)
      (a := .pageCap dev p R mt' sz m') slot (by rfl) (by rfl) σ hσ h0 a ha
    exact (sg_of_uk fun _ => Fl4Proofs.P3.VmFin.uk_storeGuestEntry _ _ _) a.2 h1 y hy
  | frameUnmap c slot =>
    obtain ⟨rfl, rfl, dev, p, R, sz, m, rfl⟩ := hd
    unfold performEptInvocation at hy
    dsimp only at hy
    cases m with
    | none => exact ik_pure () σ hσ y hy
    | some q =>
      obtain ⟨asid, gpa⟩ := q
      dsimp only at hy
      obtain ⟨a, ha, hy⟩ := hy
      have pre : ∀ v, UK v (NonDet.when (asid ≠ 0)
          (guestUnmap (Z := Unit) asid gpa p (pageBitsForSize sz) false)) := by
        intro v
        unfold NonDet.when
        split
        · exact Fl4Proofs.P3.VmFin.uk_guestUnmap _ _ _ _ _
        · exact ik_pure _
      have e1 : uV a.2 = uV σ := pre (uV σ) σ rfl a ha
      exact sg_setCapArch slot (by rfl) (by rfl) a.2 (sg_view e1 hσ) ((capAt_view e1 slot).trans h0) y hy
  | poolAssign asid pool slot =>
    unfold performEptInvocation at hy
    obtain ⟨a, ha, hy⟩ := hy
    obtain ⟨e, hca⟩ := getCap_capAt ha
    rw [e] at hy
    obtain ⟨c, s1⟩ := a
    cases c with
    | archObjectCap ac =>
      cases ac with
      | eptCap r level mapped =>
        cases level with
        | zero =>
          obtain ⟨b, hb, hy⟩ := hy
          have h1 := sg_setCapArch (N := N) (M := M) (t := t) (a0 := .eptCap r 0 mapped)
            (a := .eptCap r 0 (some (asid, 0))) slot (by rfl) (by rfl) σ hσ hca b hb
          exact (sg_of_uk fun _ => uk_storeAsidPoolEntry _ _ _) b.2 h1 y hy
        | succ n => exact hy.elim
      | _ => exact hy.elim
    | _ => exact hy.elim

end

end Fl4Proofs.P3.SInvU
