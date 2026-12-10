/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b: `chooseThread` in a silent domain, one run** (`ChIn`, `PickDom`, `choose_unary`).
A silent candidate makes `archSwitchToThread` a silent step (`xas_silent_lazy`); the current thread is not compared by `SchedEqX`,
so `curThread := c` is free. Named premise: [P] `X86HwP`.
-/
import Fl4Proofs.P4.ConfSchedEvalX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem StatesEquivForX.ctR {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) (c : ObjRef) : StatesEquivForX P Q R S T s { t with curThread := c } :=
  { kheap := h.kheap, machine := h.machine, cdt := h.cdt, cdtList := h.cdtList, isOriginal := h.isOriginal,
    irqStates := h.irqStates, irqNode := h.irqNode, x64Irq := h.x64Irq, irqMasks := h.irqMasks, ioPorts := h.ioPorts,
    readyQueues := h.readyQueues, asids := h.asids, fpu := h.fpu, releaseQueue := h.releaseQueue }

theorem SchedEqX.ctR {aag : PASX L} {s t : State DetExt} (h : SchedEqX aag s t) (c : ObjRef) : SchedEqX aag s { t with curThread := c } :=
  fun c0 a0 => h c0 a0

theorem AffectsEquivX.ctR {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) (c : ObjRef) :
    AffectsEquivX aag l s { t with curThread := c } := fun hc => StatesEquivForX.ctR (h hc) c

theorem SchedEqX.ctBoth {aag : PASX L} {s t : State DetExt} (h : SchedEqX aag s t) (c c' : ObjRef) :
    SchedEqX aag { s with curThread := c } { t with curThread := c' } := ((h.ctR c').symm.ctR c).symm

theorem AffectsEquivX.ctBoth {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) (c c' : ObjRef) :
    AffectsEquivX aag l { s with curThread := c } { t with curThread := c' } := ((h.ctR c').symm.ctR c).symm

/-- A thread of a silent domain is silent. -/
theorem silent_of_domX {aag : PASX L} {l : L} {σ : State DetExt} {d : Domain}
    (hdm : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) (hd : DomSilX aag l d) {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) (hx : x.tcbDomain = d) : SilentX aag l p :=
  ⟨fun hr => hd.1 ⟨_, hx ▸ hdm p x hk, hr⟩, fun ⟨hc, hr⟩ => hd.2 ⟨hc, _, hx ▸ hdm p x hk, hr⟩⟩

/-- The thread `chooseThread` picks (when a queue of the domain is not empty) is a TCB of that domain. -/
def PickDom (σ : State DetExt) (d : Domain) : Prop :=
  ¬ (∀ prio, σ.readyQueues d prio = []) →
    ∃ x, σ.kheap (the (maxNonEmptyQueue (σ.readyQueues d)).head?) = some (.tcb x) ∧ x.tcbDomain = d

/-- Single-state facts of the `chooseThread` step: the domain map, the picked thread's domain, the FPU owner's domain and a silent
idle thread. -/
structure ChInX (aag : PASX L) (l : L) (σ : State DetExt) : Prop where
  dom : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain
  pick : ∀ d, PickDom σ d
  fpu : XasFpuDom σ
  idle : SilentX aag l σ.idleThread

theorem cr3_selfX (aag : PASX L) (l : L) (σ : State DetExt) (c : Cr3) :
    ReadsEquivX aag σ (xcb_setCr3 σ c) ∧ AffectsEquivX aag l σ (xcb_setCr3 σ c) :=
  ⟨xcb_reads_cr3 (ReadsEquivX.refl aag σ) σ.archState.x64CurrentCr3 c, xcb_affects_cr3 (AffectsEquivX.refl aag l σ) σ.archState.x64CurrentCr3 c⟩

/-- A silent candidate: `archSwitchToThread` is a silent step. -/
theorem arch_silentX [X86HwP] (aag : PASX L) (l : L) {σ : State DetExt} (hI : ChInX aag l σ) (hd : DomSilX aag l σ.curDomain) {t : ObjRef}
    {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (hs : SilentX aag l t) {z : Unit × State DetExt}
    (hz : z ∈ ((archSwitchToThread t : SMonad DetExt Unit) σ).1) : ReadsEquivX aag σ z.2 ∧ AffectsEquivX aag l σ z.2 := by
  have hQ : ¬ xfr_obs aag l t := fun h => h.elim hs.1 hs.2
  have hown : ∀ o, σ.archState.x64CurrentFpuOwner = some o → ¬ xfr_obs aag l o := fun o ho h => by
    obtain ⟨tcb, hk', hd'⟩ := hI.fpu o ho
    have so := silent_of_domX hI.dom hd hk' hd'
    exact h.elim so.1 so.2
  unfold archSwitchToThread at hz
  obtain ⟨⟨_, s1⟩, h1, h2⟩ := bind_mem hz
  obtain ⟨c, es⟩ := xas_setVmRoot t σ _ h1
  rw [show s1 = _ from es] at h2
  obtain ⟨r1, r2⟩ := cr3_selfX aag l σ c
  have S := xas_silent_lazy (σ := xcb_setCr3 σ c) hQ (fun o ho h => hown o ho h) h2
  exact ⟨r1.trans S.1, r2.trans S.2⟩

/-- **`chooseThread` in a silent domain, one run**: its own start up to `SchedEqX`, and the new current thread is silent. -/
theorem choose_unaryX [X86HwP] (aag : PASX L) (l : L) {σ : State DetExt} (hI : ChInX aag l σ) (hd : DomSilX aag l σ.curDomain)
    {r : Unit × State DetExt} (hr : r ∈ ((chooseThread : SMonad DetExt Unit) σ).1) :
    SchedEqX aag σ r.2 ∧ AffectsEquivX aag l σ r.2 ∧ SilentX aag l r.2.curThread ∧ r.2.curDomain = σ.curDomain ∧ r.2.curSc = σ.curSc ∧
      r.2.consumedTime = σ.consumedTime ∧ r.2.schedulerAction = σ.schedulerAction ∧ r.2.reprogramTimer = σ.reprogramTimer := by
  rcases chooseThread_casesX hr with ⟨-, h⟩ | ⟨hne, h⟩
  · obtain ⟨c, e⟩ := idle_evalX h
    rw [e]
    obtain ⟨a, b⟩ := cr3_selfX aag l σ c
    exact ⟨a.sched.ctR _, b.ctR _, hI.idle, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨x, hk, hdx⟩ := hI.pick _ hne
    obtain ⟨-, z, hz, e⟩ := guardedSwitchTo_evalX hk h
    rw [e]
    have hs := silent_of_domX hI.dom hd hk hdx
    obtain ⟨a1, b1⟩ := arch_silentX aag l hI hd hk hs hz
    obtain ⟨a2, b2⟩ := rqMap_silent (aag := aag) (l := l) (σ := z.2) (d := x.tcbDomain) (by rw [hdx]; exact hd.1)
      (by rw [hdx]; exact hd.2) x.tcbPriority (tcbSchedDequeue (the (maxNonEmptyQueue (σ.readyQueues σ.curDomain)).head?))
    exact ⟨(a1.sched.trans a2).ctR _, (b1.trans b2).ctR _, hs, (arch_factsX hk hz).2.1, (arch_factsX hk hz).2.2.1,
      (arch_factsX hk hz).2.2.2.1, (arch_factsX hk hz).2.2.2.2.1, (arch_factsX hk hz).2.2.2.2.2.1⟩

end

end Fl4Proofs.P4
