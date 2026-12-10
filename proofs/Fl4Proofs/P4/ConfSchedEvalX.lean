/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2a: `schedule` explicit one-run forms** (`guardedSwitchTo`, `switchToIdleThread`,
`chooseThread`). Each arm becomes "unobserved arch plumbing + one ready-queue change + `curThread := p`". The arch plumbing
(`setVmRoot`, `lazyFpuRestore`) changes only the heap's TCB arch/FPU fields, the machine state, `archState`, never the
scheduler fields. Named premise: [P] `X86HwP`.
-/
import Fl4Proofs.P4.ConfSchedSwX
import Fl4Proofs.P4.ConfArchSwX
import Fl4Proofs.P4.ConfSchedOpsX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- A run leaves every scheduler field of the start state alone (it may change the heap, machine state and arch state). -/
def ArchFrX (σ ρ : State DetExt) : Prop :=
  ρ.curDomain = σ.curDomain ∧ ρ.curSc = σ.curSc ∧ ρ.consumedTime = σ.consumedTime ∧ ρ.schedulerAction = σ.schedulerAction ∧
    ρ.reprogramTimer = σ.reprogramTimer ∧ ρ.readyQueues = σ.readyQueues ∧ ρ.curThread = σ.curThread ∧ ρ.idleThread = σ.idleThread

theorem ArchFrX.refl (σ : State DetExt) : ArchFrX σ σ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ArchFrX.trans {a b c : State DetExt} (h : ArchFrX a b) (h' : ArchFrX b c) : ArchFrX a c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h'
  exact ⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6, g7.trans h7, g8.trans h8⟩

theorem xfe_upd_tcb {f : Tcb → Tcb} (hf : ∀ t, (f t).tcbDomain = t.tcbDomain ∧ (f t).tcbPriority = t.tcbPriority) {p : Option ObjRef}
    {K : ObjRef → Option KernelObject} {t : ObjRef} {x : Tcb} (h : K t = some (.tcb x)) :
    ∃ x', xfe_upd f p K t = some (.tcb x') ∧ x'.tcbDomain = x.tcbDomain ∧ x'.tcbPriority = x.tcbPriority := by
  unfold xfe_upd
  split_ifs
  · exact ⟨f x, by simp [h, xfe_obj], (hf x).1, (hf x).2⟩
  · exact ⟨x, h, rfl, rfl⟩

theorem xfe_heap_tcb {σ : State DetExt} {new : Option ObjRef} {t : ObjRef} {x : Tcb} (h : σ.kheap t = some (.tcb x)) :
    ∃ x', xfe_heap σ new t = some (.tcb x') ∧ x'.tcbDomain = x.tcbDomain ∧ x'.tcbPriority = x.tcbPriority := by
  have fl : ∀ b, ∀ t : Tcb, ((xfe_flag b) t).tcbDomain = t.tcbDomain ∧ ((xfe_flag b) t).tcbPriority = t.tcbPriority :=
    fun _ _ => ⟨rfl, rfl⟩
  have sv : ∀ v, ∀ t : Tcb, ((xfe_save v) t).tcbDomain = t.tcbDomain ∧ ((xfe_save v) t).tcbPriority = t.tcbPriority :=
    fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨x1, h1, d1, p1⟩ := xfe_upd_tcb (sv (readFpuStateVal σ.machineState.machineStateRest)) (p := σ.archState.x64CurrentFpuOwner) h
  obtain ⟨x2, h2, d2, p2⟩ := xfe_upd_tcb (fl false) (p := σ.archState.x64CurrentFpuOwner) h1
  obtain ⟨x3, h3, d3, p3⟩ := xfe_upd_tcb (fl true) (p := new) h2
  exact ⟨x3, h3, d3.trans (d2.trans d1), p3.trans (p2.trans p1)⟩

/-- `archSwitchToThread t`: the candidate's TCB keeps its domain and priority and the scheduler fields are unchanged. -/
theorem arch_factsX [X86HwP] {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) {z : Unit × State DetExt}
    (hz : z ∈ ((archSwitchToThread t : SMonad DetExt Unit) σ).1) :
    (∃ x', z.2.kheap t = some (.tcb x') ∧ x'.tcbDomain = x.tcbDomain ∧ x'.tcbPriority = x.tcbPriority) ∧ ArchFrX σ z.2 := by
  unfold archSwitchToThread at hz
  obtain ⟨y1, hy1, h1⟩ := bind_mem hz
  obtain ⟨c, e1⟩ := xas_setVmRoot t σ y1 hy1
  have hk1 : (xcb_setCr3 σ c).kheap t = some (.tcb x) := hk
  have hk1' : y1.2.kheap t = some (.tcb x) := by rw [e1]; exact hk1
  obtain ⟨u, hu, hl⟩ := xfe_lazy h1
  rw [e1] at hl
  rcases hl with ⟨_, M, e, _⟩ | ⟨_, _, M, e, _⟩ | ⟨_, _, M, e, _⟩
  · rw [e]; exact ⟨⟨x, hk, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [e]; exact ⟨⟨x, hk, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [e]
    exact ⟨xfe_heap_tcb hk1, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem guardedSwitchTo_evalX [X86HwP] {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    {r : Unit × State DetExt} (hr : r ∈ ((guardedSwitchTo t : SMonad DetExt Unit) σ).1) :
    x.tcbDomain = σ.curDomain ∧ ∃ z ∈ ((archSwitchToThread t : SMonad DetExt Unit) σ).1,
      r.2 = { rqMap z.2 x.tcbDomain x.tcbPriority (tcbSchedDequeue t) with curThread := t } := by
  unfold guardedSwitchTo at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  obtain ⟨x1, hk1, e1⟩ := threadGet_memZ hy1
  have hx1 : x1 = x := KernelObject.tcb.inj (Option.some.inj (hk1.symm.trans hk))
  subst hx1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨-, hs2⟩ := assertOpt_memZ hy2
  have e2 : y2 = (y2.1, σ) := Prod.ext rfl hs2
  rw [e2] at h2
  dsimp only at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 : y3 = (schedulable t σ, σ) := hy3
  rw [e3] at h3
  dsimp only at h3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 : y4 = ((), σ) := hy4.2
  rw [e4] at h4
  dsimp only at h4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  have e5 : y5 = (σ.curDomain, σ) := hy5
  rw [e5] at h5
  dsimp only at h5
  obtain ⟨y6, hy6, h6⟩ := bind_mem h5
  obtain ⟨x6, hk6, e6⟩ := threadGet_memZ hy6
  have hx6 : x6 = x1 := KernelObject.tcb.inj (Option.some.inj (hk6.symm.trans hk))
  subst hx6
  rw [e6] at h6
  dsimp only at h6
  obtain ⟨y7, hy7, h7⟩ := bind_mem h6
  have hd : x6.tcbDomain = σ.curDomain := hy7.1
  have e7 : y7 = ((), σ) := hy7.2
  rw [e7] at h7
  dsimp only at h7
  refine ⟨hd, ?_⟩
  unfold switchToThread at h7
  obtain ⟨z1, hz1, g1⟩ := bind_mem h7
  have f1 : z1 = (σ, σ) := hz1
  rw [f1] at g1
  dsimp only at g1
  obtain ⟨z2, hz2, g2⟩ := bind_mem g1
  have f2 : z2 = ((), σ) := hz2.2
  rw [f2] at g2
  dsimp only at g2
  obtain ⟨z3, hz3, g3⟩ := bind_mem g2
  obtain ⟨z4, hz4, g4⟩ := bind_mem g3
  obtain ⟨⟨x', hk', hdx', hpx'⟩, -⟩ := arch_factsX hk hz3
  rw [tcbSchedAction_eqZ _ hk'] at hz4
  have ez4 : z4 = ((), rqMap z3.2 x'.tcbDomain x'.tcbPriority (tcbSchedDequeue t)) := Set.mem_singleton_iff.mp hz4
  have er : r = ((), { z4.2 with curThread := t }) := g4
  refine ⟨z3, hz3, ?_⟩
  rw [er, ez4, hdx', hpx']

/-- `switchToIdleThread`: only `x64CurrentCr3` changes, and `curThread := idleThread`. -/
theorem idle_evalX {σ : State DetExt} {r : Unit × State DetExt} (hr : r ∈ ((switchToIdleThread : SMonad DetExt Unit) σ).1) :
    ∃ c, r.2 = { xcb_setCr3 σ c with curThread := σ.idleThread } := by
  unfold switchToIdleThread at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  have e1 : y1 = (σ.idleThread, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨c, e2⟩ := xas_idle σ y2 hy2
  have er : r = ((), { y2.2 with curThread := σ.idleThread }) := h2
  exact ⟨c, by rw [er, e2]⟩

/-- `chooseThread`: the idle thread when the current domain's queues are empty, else `guardedSwitchTo` of the head of the highest
non-empty queue. -/
theorem chooseThread_casesX {σ : State DetExt} {r : Unit × State DetExt} (hr : r ∈ ((chooseThread : SMonad DetExt Unit) σ).1) :
    ((∀ prio, σ.readyQueues σ.curDomain prio = []) ∧ r ∈ ((switchToIdleThread : SMonad DetExt Unit) σ).1) ∨
    ((¬ ∀ prio, σ.readyQueues σ.curDomain prio = []) ∧
      r ∈ ((guardedSwitchTo (the (maxNonEmptyQueue (σ.readyQueues σ.curDomain)).head?) : SMonad DetExt Unit) σ).1) := by
  unfold chooseThread at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  have e1 : y1 = (σ.curDomain, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (σ.readyQueues σ.curDomain, σ) := hy2
  rw [e2] at h2
  dsimp only at h2
  by_cases hq : ∀ prio, σ.readyQueues σ.curDomain prio = []
  · rw [if_pos hq] at h2
    exact Or.inl ⟨hq, h2⟩
  · rw [if_neg hq] at h2
    exact Or.inr ⟨hq, h2⟩

end

end Fl4Proofs.P4
