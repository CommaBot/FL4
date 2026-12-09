/-
P4 (DESIGN.md §9), S4d, AArch64: **the VCPU register writes of FL4's VCPU invocations** keep `Integrity` and `PasRefined`:
`fl4VcpuSet`, `copyRegsFromFrame`, `syncVgicStatus` updates, the vTimer mask write, and `fl4WriteStateFromFrame` (VCPU
registers, and the user registers of the VCPU's bound thread). The VCPU is the subject's; its bound thread is the subject's
by `PasRefined`'s `hrefVcpu` edge (`PasRefined.vcpu_tcb_owned`). The frame is only read (a read needs no authority).
No premises beyond the VCPU being the subject's.
-/
import Fl4ProofsA64.P4.AcFinRun
import Fl4ProofsA64.P4.AcTcbFl4

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem OK.ofPIV {α : Type} {m : SMonad Z α} (h : PIV aag m) : OK aag m := fun σ hp x hx => h σ hp x hx

theorem PIV.ofOK {α : Type} {m : SMonad Z α} (h : OK aag m) : PIV aag m := fun σ hp x hx => h σ hp x hx

theorem OK.mapM {α β : Type} {f : α → SMonad Z β} :
    ∀ l : List α, (∀ a ∈ l, OK aag (f a)) → OK aag (NonDet.mapM f l)
  | [], _ => by unfold NonDet.mapM; exact OK.pure _
  | a :: l, h => by
    unfold NonDet.mapM
    exact OK.bind (h a (List.mem_cons_self ..)) fun _ =>
      OK.bind (OK.mapM l fun b hb => h b (List.mem_cons_of_mem _ hb)) fun _ => OK.pure _

theorem OK.loadWordOffs (frame : ObjRef) (k : Nat) : OK (Z := Z) aag (loadWordOffs frame k) :=
  OK.ofPIV (PIV.doMachineOp (loadWord_mkp _))

/-- An update of the subject's VCPU that keeps its links. -/
theorem OK.vcpuUpdate {vr : ObjRef} {f : Vcpu → Vcpu} (hown : aag.objAbs vr = aag.subject)
    (hf : ∀ v, (f v).vcpuTcb = v.vcpuTcb ∧ (f v).vcpuExt.runCaller = v.vcpuExt.runCaller) :
    OK (Z := Z) aag (vcpuUpdate vr f) := by
  intro σ hp x hx
  unfold Fl4SpecA64.vcpuUpdate at hx
  obtain ⟨⟨v, s⟩, hy, h1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getVcpu_mem hy
  dsimp only at hk es h1
  subst es
  unfold setVcpu at h1
  obtain ⟨_, _, e⟩ := setObject_memC h1
  subst e
  exact ownedWrite_fin (new := .archObj (.vcpu (f v))) hp hown hk ⟨Or.inl (hf v).1, Or.inl (hf v).2⟩

theorem OK.vcpuSetReg {vc : ObjRef} (hv : aag.objAbs vc = aag.subject) (i : Nat) (w : Word) :
    OK (Z := Z) aag (Fl4SpecA64.fl4VcpuSet vc i w) :=
  OK.vcpuUpdate hv fun v => ⟨fl4VcpuRegSet_tcb i w v, fl4VcpuRegSet_rc i w v⟩

theorem OK.syncVgic {vc : ObjRef} (hv : aag.objAbs vc = aag.subject) :
    OK (Z := Z) aag (do let v ← Fl4SpecA64.getVcpu vc; Fl4SpecA64.setVcpu vc (syncVgicStatus v fl4NumLrs fl4GicV3)) :=
  OK.vcpuUpdate (f := fun v => syncVgicStatus v fl4NumLrs fl4GicV3) hv fun v =>
    syncVgicStatus_keep v fl4NumLrs fl4GicV3

/-- A VCPU update (that keeps its links) followed by a step that is itself `OK`. -/
theorem OK.getSet {vr : ObjRef} {f : Vcpu → Vcpu} (hown : aag.objAbs vr = aag.subject)
    (hf : ∀ v, (f v).vcpuTcb = v.vcpuTcb ∧ (f v).vcpuExt.runCaller = v.vcpuExt.runCaller) {β : Type}
    {k : SMonad Z β} (hk : OK aag k) :
    OK (Z := Z) aag (do let v ← Fl4SpecA64.getVcpu vr; Fl4SpecA64.setVcpu vr (f v); k) := by
  intro σ hp x hx
  obtain ⟨⟨v, s⟩, hy, g⟩ := bind_mem hx
  obtain ⟨hkv, es⟩ := getVcpu_mem hy
  dsimp only at hkv es g
  subst es
  obtain ⟨⟨u, s2⟩, h2, g2⟩ := bind_mem g
  unfold Fl4SpecA64.setVcpu at h2
  obtain ⟨_, _, e⟩ := setObject_memC h2
  obtain ⟨-, rfl⟩ := Prod.mk.inj e
  obtain ⟨I1, P1⟩ := ownedWrite_fin (new := .archObj (.vcpu (f v))) hp hown hkv ⟨Or.inl (hf v).1, Or.inl (hf v).2⟩
  obtain ⟨I2, P2⟩ := hk _ P1 x g2
  exact ⟨Integrity.trans I1 I2, P2⟩

theorem OK.copyFromFrame {vc frame : ObjRef} (hv : aag.objAbs vc = aag.subject) (rs : List Nat) :
    OK (Z := Z) aag (Fl4SpecA64.copyRegsFromFrame vc frame rs) := by
  unfold Fl4SpecA64.copyRegsFromFrame
  exact OK.mapMx _ fun r _ => OK.bind (OK.loadWordOffs _ _) fun _ => OK.vcpuSetReg hv _ _

theorem OK.readVgic (frame : ObjRef) : OK (Z := Z) aag (Fl4SpecA64.readVgicFrame frame) := by
  unfold Fl4SpecA64.readVgicFrame
  refine OK.bind (OK.mapM _ fun i _ => OK.loadWordOffs _ _) fun _ => OK.bind (OK.loadWordOffs _ _) fun _ => ?_
  dsimp only
  split
  · exact OK.pure _
  · exact OK.pure _

theorem OK.setLrs {vc frame : ObjRef} (hv : aag.objAbs vc = aag.subject) (vgic : Word × List Word) :
    OK (Z := Z) aag (do
      Fl4SpecA64.fl4VcpuSet vc vrVgicHcr vgic.1
      NonDet.mapMx (fun (i, w) => Fl4SpecA64.fl4VcpuSet vc (vrVgicLr0 + i) w) ((List.range fl4NumLrs).zip vgic.2)) :=
  OK.bind (OK.vcpuSetReg hv _ _) fun _ => OK.mapMx _ fun p _ => OK.vcpuSetReg hv _ _

/-- **`fl4WriteStateFromFrame`** of the subject's VCPU. -/
theorem fl4WriteStateFromFrame_ok {vc frame : ObjRef} (hv : aag.objAbs vc = aag.subject) (m : Word)
    (vgic : Word × List Word) : OK (Z := Z) aag (fl4WriteStateFromFrame vc frame m vgic) := by
  have cp : ∀ rs : List Nat, OK (Z := Z) aag (Fl4SpecA64.copyRegsFromFrame vc frame rs) := fun rs => OK.copyFromFrame hv rs
  have mask : OK (Z := Z) aag (do
      let w ← loadWordOffs frame vppiWord
      let v ← getVcpu vc
      let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer (decide (w &&& 1 ≠ 0))
      setVcpu vc { v with vcpuVppiMasked := mk }) := by
    refine OK.bind (OK.loadWordOffs _ _) fun w => ?_
    exact OK.vcpuUpdate (f := fun v => { v with vcpuVppiMasked := (Function.update v.vcpuVppiMasked
      .vppiEventIRQ_VTimer (decide (w &&& 1 ≠ 0))) }) hv fun v => ⟨rfl, rfl⟩
  have gprs : OK (Z := Z) aag (do
      let v ← getVcpu vc
      match v.vcpuTcb with
      | some t => do
        NonDet.mapMx (fun (i, r) => do
          let w ← loadWordOffs frame (64 + i)
          asUser t (setRegister r (if r = .spsrEl1 then sanitiseVcpuSpsr w else w)))
          (List.range fl4UserRegs.length |>.zip fl4UserRegs)
        asUser t do
          let pc ← getRegister nextInstructionRegister
          setRegister faultRegister pc
      | none => pure ()) := by
    intro σ hp x hx
    obtain ⟨⟨v, s⟩, hy, g⟩ := bind_mem hx
    obtain ⟨hk, es⟩ := getVcpu_mem hy
    dsimp only at hk es g
    subst es
    cases ht : v.vcpuTcb with
    | none =>
      rw [ht] at g
      exact OK.pure _ s hp x g
    | some t =>
      rw [ht] at g
      have hown := hp.vcpu_tcb_owned hv hk ht
      refine (OK.bind (OK.mapMx _ fun p _ => OK.bind (OK.loadWordOffs _ _) fun w =>
        fun σ' hp' y hy' => asUser_owned hp' hown hy') fun _ => fun σ' hp' y hy' => asUser_owned hp' hown hy') s hp x g
  have hset := OK.setLrs (Z := Z) (frame := frame) hv vgic
  unfold fl4WriteStateFromFrame
  refine OK.bind (OK.when (OK.bind (cp _) fun _ => cp _)) fun _ => ?_
  refine OK.bind (OK.when (OK.bind (OK.when (cp _)) fun _ => OK.bind (cp _) fun _ =>
    OK.bind (OK.loadWordOffs _ _) fun _ => OK.bind (OK.vcpuSetReg hv _ _) fun _ => cp _)) fun _ => ?_
  refine OK.bind (OK.when (OK.bind (cp _) fun _ => mask)) fun _ => ?_
  dsimp only
  by_cases hc : m &&& smVgic ≠ 0
  · rw [if_pos hc]
    exact OK.bind hset fun _ => OK.bind (cp _) fun _ => OK.bind (cp _) fun _ =>
      OK.bind (OK.when (cp _)) fun _ => OK.getSet hv (fun v => syncVgicStatus_keep v _ _) (OK.when gprs)
  · rw [if_neg hc]
    exact OK.bind (OK.when (OK.bind hset fun _ => OK.syncVgic hv)) fun _ => OK.when gprs

end

end Fl4ProofsA64.P4
