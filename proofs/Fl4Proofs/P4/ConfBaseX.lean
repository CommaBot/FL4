/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C0: frame lemmas and `doMachineOp`** (l4v `proof/infoflow`: `equiv_valid` of
`set_object`, `do_machine_op`; X64 `ArchArch_IF`, FPU operations).

Object writes are for non-architecture objects (`NonArchObj`); architecture-object writes are a later stage. The FPU facts
(read after write, the other operations keep the image) come from the existing class `X86HwP`. Named premise: [P] `X86HwP`.
-/
import Fl4Proofs.P4.ConfEquivRelX
import Fl4Proofs.P4.AcSwitch
import Fl4Proofs.P4.AcSetObj
import Fl4Proofs.P4.AcX86Hw

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xcb_asidPool_ne {σ : State DetExt} {p x : ObjRef} {ko : KernelObject} (h : x ≠ p) :
    asidPoolOfX (updK σ p ko) x = asidPoolOfX σ x := by
  simp [asidPoolOfX, updK, Function.update_of_ne h]

theorem xcb_asidPool_self {σ : State DetExt} {p : ObjRef} {ko : KernelObject} (h : NonArchObj ko) :
    asidPoolOfX (updK σ p ko) p = none := by
  cases ko <;> simp_all [asidPoolOfX, updK, NonArchObj]

/-- Both runs write a non-architecture object at `p`: equal ones, or any two when `p` is not observed. -/
theorem xcb_states_write {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) {p : ObjRef} {ko ko' : KernelObject}
    (hko : NonArchObj ko) (hko' : NonArchObj ko') (hp : P p → ko = ko') :
    StatesEquivForX P Q R S T (updK s p ko) (updK t p ko') :=
  { h with
    kheap := fun x hx => by
      by_cases e : x = p
      · subst e; simp [updK, hp hx]
      · simp [updK, Function.update_of_ne e, h.kheap x hx]
    asids := fun a ha hr => by
      obtain ⟨h1, h2⟩ := h.asids a ha hr
      refine ⟨h1, fun q hq => ?_⟩
      obtain ⟨h3, h4⟩ := h2 q hq
      by_cases e : q = p
      · subst e
        rw [xcb_asidPool_self hko, xcb_asidPool_self hko']
        exact ⟨Iff.rfl, fun x y hx _ => by simp at hx⟩
      · rw [xcb_asidPool_ne e, xcb_asidPool_ne e]; exact ⟨h3, h4⟩ }

theorem xcb_reads_write {aag : PASX L} {s t : State DetExt} (h : ReadsEquivX aag s t) {p : ObjRef} {ko ko' : KernelObject}
    (hko : NonArchObj ko) (hko' : NonArchObj ko') (hp : aag.canRead p → ko = ko') :
    ReadsEquivX aag (updK s p ko) (updK t p ko') :=
  { h with states := fun d hd => xcb_states_write (h.states d hd) hko hko' fun e => hp (by
      have e' : aag.objAbs p = d := e
      show SubjectReads aag.policy aag.subject (aag.objAbs p)
      rw [e']; exact hd) }

theorem xcb_affects_write {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) {p : ObjRef}
    {ko ko' : KernelObject} (hko : NonArchObj ko) (hko' : NonArchObj ko') (hp : aag.canAffect l p → ko = ko') :
    AffectsEquivX aag l (updK s p ko) (updK t p ko') :=
  fun hc => xcb_states_write (h hc) hko hko' fun e => hp ⟨hc, e⟩

/-! ### Machine-state updates -/

/-- The machine fields the equivalences compare, apart from the FPU image and enable bit. -/
structure XcbMKeep (m m' : MachineState) : Prop where
  mem : m'.underlyingMemory = m.underlyingMemory
  dev : m'.deviceState = m.deviceState
  masks : m'.irqMasks = m.irqMasks
  irqState : m'.irqState = m.irqState
  timeState : m'.timeState = m.timeState
  lastTime : m'.lastMachineTime = m.lastMachineTime

/-- Equal FPU image and enable bit before give equal ones after. -/
def XcbFpuStep (m n m' n' : MachineState) : Prop :=
  readFpuStateVal m.machineStateRest = readFpuStateVal n.machineStateRest → m.fpuEnabled = n.fpuEnabled →
    readFpuStateVal m'.machineStateRest = readFpuStateVal n'.machineStateRest ∧ m'.fpuEnabled = n'.fpuEnabled

theorem xcb_states_machine {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) {m n : MachineState} (k : XcbMKeep s.machineState m)
    (k' : XcbMKeep t.machineState n) (hF : XcbFpuStep s.machineState t.machineState m n) :
    StatesEquivForX P Q R S T { s with machineState := m } { t with machineState := n } :=
  { h with
    machine := ⟨fun x hx => by simpa [k.mem, k'.mem] using h.machine.1 x hx,
      fun x hx => by simpa [k.dev, k'.dev] using h.machine.2 x hx⟩
    irqMasks := by simpa [k.masks, k'.masks] using h.irqMasks
    fpu := fun x hx => by
      have e := h.fpu x hx
      unfold hwFpuOfX at e ⊢
      by_cases a : s.archState.x64CurrentFpuOwner = some x
      · by_cases b : t.archState.x64CurrentFpuOwner = some x
        · simp only [a, b, ite_true, Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨f1, f2⟩ := hF e.1 e.2
          simp [a, b, f1, f2]
        · simp [a, b] at e
      · by_cases b : t.archState.x64CurrentFpuOwner = some x
        · simp [a, b] at e
        · simp [a, b] }

theorem xcb_reads_machine {aag : PASX L} {s t : State DetExt} (h : ReadsEquivX aag s t) {m n : MachineState}
    (k : XcbMKeep s.machineState m) (k' : XcbMKeep t.machineState n) (hF : XcbFpuStep s.machineState t.machineState m n) :
    ReadsEquivX aag { s with machineState := m } { t with machineState := n } :=
  { h with
    states := fun d hd => xcb_states_machine (h.states d hd) k k' hF
    irqState := by simpa [k.irqState, k'.irqState] using h.irqState
    timeState := by simpa [k.timeState, k'.timeState] using h.timeState
    lastMachineTime := by simpa [k.lastTime, k'.lastTime] using h.lastMachineTime }

theorem xcb_mop_mem {α : Type} {mop : NonDet MachineState α} {s : State DetExt} {x : α × State DetExt}
    (hx : x ∈ (doMachineOp mop s).1) :
    ∃ m, (x.1, m) ∈ (mop s.machineState).1 ∧ x.2 = { s with machineState := m } := by
  obtain ⟨y, hy, hx1⟩ := hx
  have hy' : y = (s.machineState, s) := hy
  subst hy'
  obtain ⟨z, hz, hx2⟩ := hx1
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨w, hw, hx3⟩ := hx2
  have hw' : w = ((), { s with machineState := z.1.2 }) := by
    have : z.2 = s := hz2
    simpa [NonDet.modify, this] using hw
  subst hw'
  have hx3' : x = (z.1.1, { s with machineState := z.1.2 }) := hx3
  subst hx3'
  exact ⟨z.1.2, hz1, rfl⟩

/-- l4v `do_machine_op_reads_respects`: related outcomes of the two machine runs. -/
theorem xcb_rr_doMachineOp {α : Type} {aag : PASX L} {l : L} {P : State DetExt → Prop} {mop : NonDet MachineState α}
    (h : ∀ s t, ReadsEquivX aag s t → AffectsEquivX aag l s t → P s → P t →
      ∀ x ∈ (mop s.machineState).1, ∀ y ∈ (mop t.machineState).1,
        x.1 = y.1 ∧ XcbMKeep s.machineState x.2 ∧ XcbMKeep t.machineState y.2 ∧
          XcbFpuStep s.machineState t.machineState x.2 y.2) :
    ReadsRespectsX aag l P (doMachineOp mop) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨m, hm, ex⟩ := xcb_mop_mem hx
  obtain ⟨n, hn, ey⟩ := xcb_mop_mem hy
  obtain ⟨r, k, k', hF⟩ := h s t hI hA hs ht _ hm _ hn
  rw [ex, ey]
  exact ⟨r, xcb_reads_machine hI k k' hF, fun hc => xcb_states_machine (hA hc) k k' hF⟩

/-! ### The hardware operations -/

theorem xcb_ignore_keeps {f : MachineRestMonad Unit} (hf : KeepsRd readFpuStateVal f) :
    KeepsRd readFpuStateVal (ignoreFailure f) := by
  intro mr a mr' h
  unfold ignoreFailure at h
  split at h
  · have : (a, mr') = ((), mr) := h
    rw [(Prod.mk.inj this).2]
  · exact hf _ _ _ h

/-- `machineOpLift` of an operation that keeps the FPU image changes nothing the equivalences compare. -/
theorem xcb_lift {f : MachineRestMonad Unit} (hf : KeepsRd readFpuStateVal f) {ms : MachineState} {y : Unit × MachineState}
    (h : y ∈ (machineOpLift f ms).1) :
    XcbMKeep ms y.2 ∧ readFpuStateVal y.2.machineStateRest = readFpuStateVal ms.machineStateRest ∧
      y.2.fpuEnabled = ms.fpuEnabled := by
  obtain ⟨mr, hm, e⟩ := machineRestLift_mem (b := y.1) (ms' := y.2) h
  rw [e]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, xcb_ignore_keeps hf _ _ _ hm, rfl⟩

theorem xcb_rr_machineOpLift {aag : PASX L} {l : L} {f : MachineRestMonad Unit} (hf : KeepsRd readFpuStateVal f) :
    ReadsRespectsX aag l (fun _ => True) (doMachineOp (machineOpLift f)) :=
  xcb_rr_doMachineOp fun s t _ _ _ _ x hx y hy => by
    obtain ⟨k, r, e⟩ := xcb_lift hf hx
    obtain ⟨k', r', e'⟩ := xcb_lift hf hy
    exact ⟨rfl, k, k', fun h1 h2 => by rw [r, r', e, e']; exact ⟨h1, h2⟩⟩

theorem xcb_write [X86HwP] {v : FpuState} {ms : MachineState} {y : Unit × MachineState} (h : y ∈ (writeFpuState v ms).1) :
    XcbMKeep ms y.2 ∧ readFpuStateVal y.2.machineStateRest = v ∧ y.2.fpuEnabled = ms.fpuEnabled := by
  have r := (writeFpuState_spec v h).2.2
  unfold writeFpuState at h
  obtain ⟨z, hz, hy⟩ := nbind_mem h
  obtain ⟨-, e⟩ := hz
  have e' : z = ((), ms) := e
  subst e'
  obtain ⟨mr, -, em⟩ := machineRestLift_mem (b := y.1) (ms' := y.2) hy
  refine ⟨?_, r, by rw [em]⟩
  rw [em]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem xcb_rr_writeFpuState [X86HwP] {aag : PASX L} {l : L} (v : FpuState) :
    ReadsRespectsX aag l (fun _ => True) (doMachineOp (writeFpuState v)) :=
  xcb_rr_doMachineOp fun s t _ _ _ _ x hx y hy => by
    obtain ⟨k, r, e⟩ := xcb_write hx
    obtain ⟨k', r', e'⟩ := xcb_write hy
    exact ⟨rfl, k, k', fun _ h2 => by rw [r, r', e, e']; exact ⟨rfl, h2⟩⟩

theorem xcb_enable [X86HwP] {ms : MachineState} {y : Unit × MachineState} (h : y ∈ (enableFpu ms).1) :
    XcbMKeep ms y.2 ∧ readFpuStateVal y.2.machineStateRest = readFpuStateVal ms.machineStateRest ∧ y.2.fpuEnabled = true := by
  obtain ⟨z, hz, hy⟩ := nbind_mem h
  obtain ⟨k, r, -⟩ := xcb_lift X86HwP.laws.enable hz
  have e : y = ((), { z.2 with fpuEnabled := true }) := hy
  rw [e]
  exact ⟨⟨k.mem, k.dev, k.masks, k.irqState, k.timeState, k.lastTime⟩, r, rfl⟩

theorem xcb_disable [X86HwP] {ms : MachineState} {y : Unit × MachineState} (h : y ∈ (disableFpu ms).1) :
    XcbMKeep ms y.2 ∧ readFpuStateVal y.2.machineStateRest = readFpuStateVal ms.machineStateRest ∧ y.2.fpuEnabled = false := by
  obtain ⟨z, hz, hy⟩ := nbind_mem h
  obtain ⟨k, r, -⟩ := xcb_lift X86HwP.laws.disable hz
  have e : y = ((), { z.2 with fpuEnabled := false }) := hy
  rw [e]
  exact ⟨⟨k.mem, k.dev, k.masks, k.irqState, k.timeState, k.lastTime⟩, r, rfl⟩

theorem xcb_rr_enableFpu [X86HwP] {aag : PASX L} {l : L} : ReadsRespectsX aag l (fun _ => True) (doMachineOp enableFpu) :=
  xcb_rr_doMachineOp fun s t _ _ _ _ x hx y hy => by
    obtain ⟨k, r, e⟩ := xcb_enable hx
    obtain ⟨k', r', e'⟩ := xcb_enable hy
    exact ⟨rfl, k, k', fun h1 _ => by rw [r, r', e, e']; exact ⟨h1, rfl⟩⟩

theorem xcb_rr_disableFpu [X86HwP] {aag : PASX L} {l : L} : ReadsRespectsX aag l (fun _ => True) (doMachineOp disableFpu) :=
  xcb_rr_doMachineOp fun s t _ _ _ _ x hx y hy => by
    obtain ⟨k, r, e⟩ := xcb_disable hx
    obtain ⟨k', r', e'⟩ := xcb_disable hy
    exact ⟨rfl, k, k', fun h1 _ => by rw [r, r', e, e']; exact ⟨h1, rfl⟩⟩

theorem xcb_read_state {ms : MachineState} {y : FpuState × MachineState} (h : y ∈ (readFpuState ms).1) : y.2 = ms := by
  unfold readFpuState at h
  obtain ⟨z, hz, hy⟩ := nbind_mem h
  obtain ⟨-, e⟩ := hz
  have e' : z = ((), ms) := e
  subst e'
  obtain ⟨mr, hm, em⟩ := machineRestLift_mem (b := y.1) (ms' := y.2) hy
  have : (y.1, mr) = (readFpuStateVal ms.machineStateRest, ms.machineStateRest) := hm
  rw [em, (Prod.mk.inj this).2]

/-- Reading the FPU registers is respected when the owner is a readable thread. -/
theorem xcb_rr_readFpuState {aag : PASX L} {l : L} :
    ReadsRespectsX aag l (fun s => ∃ t, s.archState.x64CurrentFpuOwner = some t ∧ aag.canRead t) (doMachineOp readFpuState) :=
  xcb_rr_doMachineOp fun s t hI _ hs _ x hx y hy => by
    obtain ⟨o, ho, hr⟩ := hs
    have h := (hI.states _ hr).fpu o rfl
    have ex := xcb_read_state hx
    have ey := xcb_read_state hy
    have eq : x.1 = y.1 := by
      rw [readFpuState_val hx, readFpuState_val hy]
      unfold hwFpuOfX at h
      by_cases b : t.archState.x64CurrentFpuOwner = some o
      · simp [ho, b] at h; exact h.1
      · simp [ho, b] at h
    rw [ex, ey]
    exact ⟨eq, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun h1 h2 => ⟨h1, h2⟩⟩

/-! ### `x64CurrentCr3` is not compared -/

/-- The state with another current CR3. -/
abbrev xcb_setCr3 (s : State DetExt) (c : Cr3) : State DetExt :=
  { s with archState := { s.archState with x64CurrentCr3 := c } }

theorem xcb_states_cr3 {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) (c d : Cr3) :
    StatesEquivForX P Q R S T (xcb_setCr3 s c) (xcb_setCr3 t d) :=
  { kheap := h.kheap, machine := h.machine, cdt := h.cdt, cdtList := h.cdtList, isOriginal := h.isOriginal,
    irqStates := h.irqStates, irqNode := h.irqNode, x64Irq := h.x64Irq, irqMasks := h.irqMasks, ioPorts := h.ioPorts,
    readyQueues := h.readyQueues, asids := h.asids, fpu := h.fpu, releaseQueue := h.releaseQueue }

theorem xcb_reads_cr3 {aag : PASX L} {s t : State DetExt} (h : ReadsEquivX aag s t) (c d : Cr3) :
    ReadsEquivX aag (xcb_setCr3 s c) (xcb_setCr3 t d) :=
  { h with states := fun e he => xcb_states_cr3 (h.states e he) c d }

theorem xcb_affects_cr3 {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) (c d : Cr3) :
    AffectsEquivX aag l (xcb_setCr3 s c) (xcb_setCr3 t d) :=
  fun hc => xcb_states_cr3 (h hc) c d

end

end Fl4Proofs.P4
