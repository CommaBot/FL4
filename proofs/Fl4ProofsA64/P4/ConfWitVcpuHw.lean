/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, `ConfWitVcpuHw`**: witnesses of the **current active VCPU** (hardware register) paths of `performVcpuInvocation_rr` (`ConfVcpuArms`) and of `vcpuSave_rr` (`ConfVcpuOps`).

`hSvh o` is `wvcS o` (`ConfWitVcpuArms`) with `armCurrentVcpu = some (6, true)` and two list registers. The runs differ only in the hidden notification `3`.
The machine operations under these arms end in opaque `machineOpLift xxxImpl`; their outcome is not computable, only non-empty (`ignoreFailure`). `Lv P m` says: from every state with `P`, `m` has an outcome with `P`. It is proved from the
definitions of `doMachineOp`, `machineOpLift`, `ignoreFailure`, `vcpuUpdate`, no hypothesis on a machine operation. `Pn o` holds `PasRefined`, the hidden notification and a VCPU object at `6` without run-caller.
Each witness gives `PolicyWfNI`, `PasRefined` of both entry states and both outcomes, `s ≠ t`, equal values, related and different outcomes. No [J]/[P]/[W], no hook.
-/
import Fl4ProofsA64.P4.ConfWitVcpuArms
import Fl4ProofsA64.P4.ConfVcpuOps

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

/-- From every state with `P`, `m` has an outcome with `P`. -/
def Lv {σ α : Type} (P : σ → Prop) (m : NonDet σ α) : Prop := ∀ s, P s → ∃ x ∈ (m s).1, P x.2

section Lv
variable {σ α β : Type} {P : σ → Prop}

theorem Lv.bind {m : NonDet σ α} {f : α → NonDet σ β} (hm : Lv P m) (hf : ∀ a, Lv P (f a)) : Lv P (m >>= f) := fun s hs => by
  obtain ⟨x, hx, hp⟩ := hm s hs
  obtain ⟨y, hy, hq⟩ := hf x.1 x.2 hp
  exact ⟨y, ⟨x, hx, hy⟩, hq⟩

theorem Lv.pure (a : α) : Lv P (Pure.pure a : NonDet σ α) := fun s hs => ⟨(a, s), rfl, hs⟩
theorem Lv.gets (g : σ → α) : Lv P (NonDet.gets g) := fun s hs => ⟨(g s, s), rfl, hs⟩
theorem Lv.modify (f : σ → σ) (h : ∀ s, P s → P (f s)) : Lv P (NonDet.modify f) := fun s hs => ⟨((), f s), rfl, h s hs⟩
theorem Lv.sel (S : Set α × Prop) (h : ∃ a, a ∈ S.1) : Lv P (NonDet.selectF S : NonDet σ α) := fun s hs => by
  obtain ⟨a, ha⟩ := h
  exact ⟨(a, s), ⟨ha, rfl⟩, hs⟩
theorem Lv.ite {c : Prop} [Decidable c] {m n : NonDet σ α} (h1 : c → Lv P m) (h2 : ¬c → Lv P n) : Lv P (if c then m else n) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 hc
theorem Lv.when {c : Prop} [Decidable c] {m : NonDet σ Unit} (h : c → Lv P m) : Lv P (NonDet.when c m) :=
  Lv.ite h (fun _ => Lv.pure _)
theorem Lv.mapMx {f : α → NonDet σ β} (h : ∀ a, Lv P (f a)) : ∀ l : List α, Lv P (NonDet.mapMx f l)
  | [] => Lv.pure _
  | a :: r => Lv.bind (h a) (fun _ => Lv.mapMx h r)
theorem Lv.mapM {f : α → NonDet σ β} (h : ∀ a, Lv P (f a)) : ∀ l : List α, Lv P (NonDet.mapM f l)
  | [] => Lv.pure _
  | a :: r => Lv.bind (h a) (fun _ => Lv.bind (Lv.mapM h r) (fun _ => Lv.pure _))
end Lv

/-- A machine operation lifted from the opaque rest: `ignoreFailure` makes its outcome set non-empty. -/
theorem Lv.lift (f : MachineRestMonad Unit) : Lv (fun _ : MachineState => True) (machineOpLift f) := by
  have ne : ∀ mr, ∃ a, a ∈ (ignoreFailure f mr).1 := fun mr => by
    unfold ignoreFailure
    by_cases h : (f mr).1 = ∅
    · exact ⟨((), mr), by simp [h]⟩
    · rw [if_neg h]; exact Set.nonempty_iff_ne_empty.2 h
  unfold machineOpLift machineRestLift
  exact Lv.bind (Lv.gets _) (fun mr => Lv.bind (Lv.sel _ (ne mr)) (fun p => Lv.bind (Lv.modify _ (fun _ _ => trivial)) (fun _ => Lv.pure _)))

/-- `doMachineOp` of an operation with an outcome from every machine state, when `P` ignores the machine state. -/
theorem Lv.dmo {α : Type} {P : State DetExt → Prop} {m : MachineMonad α} (hM : ∀ s ms, P s → P { s with machineState := ms })
    (h : Lv (fun _ : MachineState => True) m) : Lv P (doMachineOp m : SMonad DetExt α) := by
  unfold doMachineOp
  refine Lv.bind (Lv.gets _) (fun ms => Lv.bind ?_ (fun p => Lv.bind (Lv.modify _ (fun s hs => hM s _ hs)) (fun _ => Lv.pure _)))
  exact Lv.sel _ (by obtain ⟨x, hx, -⟩ := h ms trivial; exact ⟨x, hx⟩)

def Pn (o : Notification) (s : State DetExt) : Prop :=
  PasRefined wAagS s ∧ s.kheap 3 = some (.notification o) ∧ ∃ g, s.kheap 6 = some (.archObj (.vcpu g)) ∧ g.vcpuExt.runCaller = none

theorem Pn.mach {o : Notification} {s : State DetExt} (h : Pn o s) (ms : MachineState) : Pn o { s with machineState := ms } :=
  ⟨PasRefined.of_noEdgeHeap h.1 (fun x hx => absurd rfl hx) (fun x t hx _ => absurd rfl hx) rfl rfl rfl, h.2⟩

theorem getV_eq {s : State DetExt} {g : Vcpu} (hk : s.kheap 6 = some (.archObj (.vcpu g))) :
    getVcpu (Z := DetExt) 6 s = ({(g, s)}, False) := by
  have h : vcpusOf s 6 = some g := by
    unfold vcpusOf aobjsOf aobjOf vcpuOf optMap
    first | (simp only [optMap, hk]; done) | (simp only [optMap, hk]; rfl) | simp [optMap, hk]
  unfold getVcpu NonDet.getsMap
  rw [nd_bind_one' (show NonDet.gets vcpusOf s = ({(vcpusOf s, s)}, False) from rfl), h]
  rfl

theorem lv_getV (o : Notification) : Lv (Pn o) (getVcpu (Z := DetExt) 6) := fun s hs => by
  obtain ⟨g, hk, -⟩ := hs.2.2
  exact ⟨(g, s), by rw [getV_eq hk]; exact Set.mem_singleton _, hs⟩

theorem lv_vupd (o : Notification) (f : Vcpu → Vcpu) (hf : ∀ v, (f v).vcpuTcb = v.vcpuTcb ∧ (f v).vcpuExt = v.vcpuExt) :
    Lv (Pn o) (vcpuUpdate (Z := DetExt) 6 f) := fun s hs => by
  obtain ⟨hp, k3, g, hk, hr⟩ := hs
  have e : vcpuUpdate (Z := DetExt) 6 f s = ({((), updKScD s 6 (.archObj (.vcpu (f g))))}, False) := by
    unfold vcpuUpdate setVcpu
    rw [nd_bind_one (getV_eq hk)]
    exact setObject_eqScD hk rfl
  refine ⟨_, by rw [e]; exact Set.mem_singleton _, ?_, ?_, f g, ?_, ?_⟩
  · refine PasRefined.of_noEdgeHeap hp (fun x hx => Or.inr ?_) (fun x t hx ht => ?_) rfl rfl rfl
    · have : x = 6 := by
        by_contra hn
        exact hx (Function.update_of_ne hn _ _)
      subst this
      exact ⟨g, f g, hk, by simp [updKScD], (hf g).1, by rw [(hf g).2]; exact hr⟩
    · have : x = 6 := by
        by_contra hn
        exact hx (Function.update_of_ne hn _ _)
      subst this
      simp [updKScD] at ht
  · show Function.update s.kheap 6 (some (.archObj (.vcpu (f g)))) 3 = _
    rw [Function.update_of_ne (by decide)]; exact k3
  · simp [updKScD]
  · rw [(hf g).2]; exact hr

macro "lvt" : tactic => `(tactic| repeat' (first
  | exact Lv.pure _ | exact Lv.gets _ | exact lv_getV _ | refine lv_vupd _ _ (fun _ => ⟨rfl, rfl⟩)
  | exact Lv.lift _ | (refine Lv.modify _ ?_; intros; trivial)
  | refine Lv.dmo (fun s ms h => Pn.mach h ms) ?_
  | (refine Lv.bind ?_ (fun _ => ?_); on_goal 2 => try (rename_i p; rcases (p : _ × _) with ⟨_, _⟩))
  | refine Lv.when (fun _ => ?_) | refine Lv.ite (fun _ => ?_) (fun _ => ?_)
  | refine Lv.mapMx (fun _ => ?_) _ | refine Lv.mapM (fun _ => ?_) _))

/-! ### The two runs -/

def hA (s : State DetExt) : State DetExt :=
  { s with archState := { s.archState with armCurrentVcpu := some (6, true), armGicvcpuNumlistregs := 2 } }
def hSvh (o : Notification) : State DetExt := hA (wvcS o)

theorem StatesEquivFor.hA {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) (hm : s.machineState = t.machineState) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.hA s) (Fl4ProofsA64.P4.hA t) :=
  { h with
    kheap := h.kheap
    machine := h.machine
    asids := h.asids
    hyp := fun x hx => by
      have ev : vcpuAt t x = vcpuAt s x := by
        have e : s.kheap x = t.kheap x := h.kheap x hx
        simp only [vcpuAt, e]
      refine ⟨rfl, rfl, ?_⟩
      show vcpuOfState s.machineState.vcpuState (curVcpuOf (some (6, true)) x) 2 (vcpuAt s x) =
        vcpuOfState t.machineState.vcpuState (curVcpuOf (some (6, true)) x) 2 (vcpuAt t x)
      rw [ev, hm] }

theorem hS_pair (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv wAagS (hSvh o) (hSvh o') ∧ AffectsEquiv wAagS ExL.lo (hSvh o) (hSvh o') ∧ hSvh o ≠ hSvh o' := by
  have P := wvc_pair o o' hne
  have hm : (wvcS o).machineState = (wvcS o').machineState := rfl
  refine ⟨{ P.1 with states := fun d hd => StatesEquivFor.hA (P.1.states d hd) hm }, fun hc => StatesEquivFor.hA (P.2.1 hc) hm, fun h => hne ?_⟩
  have e := (wvc_k3 o).symm.trans ((congrArg (fun s : State DetExt => s.kheap 3) h).trans (wvc_k3 o'))
  cases e; rfl

theorem hSvh_ref (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (hSvh o) :=
  PasRefined.of_noEdgeHeap (wvc_refined o ho) (fun x hx => absurd rfl hx) (fun x t hx _ => absurd rfl hx) rfl rfl rfl

theorem hSvh_pn (o : Notification) (ho : o.ntfnSc = none) : Pn o (hSvh o) := ⟨hSvh_ref o ho, wvc_k3 o, wvcV, wvc_k6 o, rfl⟩

/-- The witness statement for one run. -/
def HwW {α : Type} (m : SMonad DetExt α) (o o' : Notification) : Prop :=
  PolicyWfNI wAagS ∧ PasRefined wAagS (hSvh o) ∧ PasRefined wAagS (hSvh o') ∧ hSvh o ≠ hSvh o' ∧
  ∃ x y : α × State DetExt, x ∈ (m (hSvh o)).1 ∧ y ∈ (m (hSvh o')).1 ∧ x.1 = y.1 ∧ ReadsEquiv wAagS x.2 y.2 ∧
    AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ PasRefined wAagS x.2 ∧ PasRefined wAagS y.2 ∧ x.2 ≠ y.2

theorem hw_pack {α : Type} {Q : State DetExt → Prop} {m : SMonad DetExt α} (hm : ∀ o, Lv (Pn o) m)
    (rr : ReadsRespects wAagS ExL.lo Q m) (hQ : ∀ o, Q (hSvh o)) {o o' : Notification} (ho : o.ntfnSc = none)
    (ho' : o'.ntfnSc = none) (hne : o ≠ o') : HwW m o o' := by
  have P := hS_pair o o' hne
  obtain ⟨x, hx, px⟩ := hm o _ (hSvh_pn o ho)
  obtain ⟨y, hy, py⟩ := hm o' _ (hSvh_pn o' ho')
  have r := rr _ _ P.1 P.2.1 (hQ o) (hQ o') x hx y hy
  refine ⟨wAagS_wfNI, hSvh_ref o ho, hSvh_ref o' ho', P.2.2, x, y, hx, hy, r.1, r.2.1, r.2.2, px.1, py.1, fun h => hne ?_⟩
  have e := px.2.1.symm.trans ((congrArg (fun s : State DetExt => s.kheap 3) h).trans py.2.1)
  cases e; rfl

variable {o o' : Notification} (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o')
include ho ho' hne

theorem hw_arm (iv : VcpuInvocation)
    (hiv : (∃ r, iv = .vcpuReadRegister 6 r) ∨ (∃ r v, iv = .vcpuWriteRegister 6 r v) ∨ (∃ i v, iv = .vcpuInjectIRQ 6 i v) ∨ ∃ p, iv = .vcpuAckVPPI 6 p)
    (hm : ∀ o, Lv (Pn o) (performVcpuInvocation iv : SMonad DetExt (List Data))) : HwW (performVcpuInvocation iv : SMonad DetExt (List Data)) o o' :=
  hw_pack hm (performVcpuInvocation_rr wAagS ExL.lo 6 iv hiv) (fun o => ⟨wvc_read, _, wvc_at o⟩) ho ho' hne

theorem hwRead_witness (reg : VCPUReg) : HwW (performVcpuInvocation (.vcpuReadRegister 6 reg) : SMonad DetExt (List Data)) o o' :=
  hw_arm ho ho' hne _ (Or.inl ⟨_, rfl⟩) (fun o => by lvt)

theorem hwWrite_witness (reg : VCPUReg) (val : Word) : HwW (performVcpuInvocation (.vcpuWriteRegister 6 reg val) : SMonad DetExt (List Data)) o o' :=
  hw_arm ho ho' hne _ (Or.inr (Or.inl ⟨_, _, rfl⟩)) (fun o => by lvt)

theorem hwInject_witness (i : Nat) (v : Virq) : HwW (performVcpuInvocation (.vcpuInjectIRQ 6 i v) : SMonad DetExt (List Data)) o o' :=
  hw_arm ho ho' hne _ (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))) (fun o => by lvt)

theorem vcpuSave_witness : HwW (vcpuSave (some (6, true)) : SMonad DetExt Unit) o o' :=
  hw_pack (fun o => by lvt) (vcpuSave_rr wAagS ExL.lo 6 true) (fun o => ⟨wvc_read, rfl, _, wvc_at o⟩) ho ho' hne


end
end Fl4ProofsA64.P4
