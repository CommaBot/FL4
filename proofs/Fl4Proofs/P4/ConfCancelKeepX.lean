/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, the heap frame of one restart** (for the cancel-all loop invariants).

`XckF u s s'`: every object other than `u` that is not a scheduling context is unchanged, and `u` stays a TCB with the same scheduling
context. `possibleSwitchTo` keeps the heap; the refill test writes only a scheduling context. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfCancelAllX
import Fl4Proofs.P4.ConfSchedOpsX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

/-- `possibleSwitchTo` keeps the heap. -/
theorem xck_psw_kheap {σ : State DetExt} {h : ObjRef} {z : Unit × State DetExt}
    (hz : z ∈ ((possibleSwitchTo h : SMonad DetExt Unit) σ).1) : z.2.kheap = σ.kheap := by
  have enq : ∀ (ρ : State DetExt) (x : Tcb) (w : Unit × State DetExt), ρ.kheap h = some (.tcb x) →
      w ∈ ((tcbSchedAction tcbSchedEnqueue h : SMonad DetExt Unit) ρ).1 → w.2.kheap = ρ.kheap := fun ρ x w hk hw => by
    rw [tcbSchedAction_eqZ _ hk] at hw
    rw [Set.mem_singleton_iff.mp hw]; rfl
  unfold possibleSwitchTo at hz
  obtain ⟨a1, h1, k1⟩ := bind_mem hz
  have e1 : a1.2 = σ := by
    unfold getTcbObjRef at h1
    obtain ⟨x0, -, e⟩ := threadGet_memZ h1
    rw [e]
  obtain ⟨a2, h2, k2⟩ := bind_mem k1
  have e2 : a2.2 = σ := by rw [show a2 = _ from h2]; exact e1
  rcases when_memS k2 with ⟨-, k3⟩ | ⟨-, ez⟩
  swap
  · rw [ez, e2]
  rw [e2] at k3
  obtain ⟨a3, h3, k4⟩ := bind_mem k3
  have e3 : a3.2 = σ := by rw [show a3 = _ from h3]
  obtain ⟨a4, h4, k5⟩ := bind_mem k4
  obtain ⟨x, hx, e4⟩ := threadGet_memZ h4
  rw [e3] at hx
  have e4' : a4.2 = σ := by rw [e4]; exact e3
  obtain ⟨a5, h5, k6⟩ := bind_mem k5
  have e5 : a5.2 = σ := by rw [show a5 = _ from h5]; exact e4'
  rw [e5] at k6
  split_ifs at k6
  · exact enq σ x z hx k6
  · obtain ⟨a6, h6, k7⟩ := bind_mem k6
    have e6 : a6.2.kheap = σ.kheap := by
      rcases resched_out h6 with e | ⟨p, y, -, -, -, e⟩ <;> rw [e] <;> rfl
    exact (enq a6.2 x z (by rw [e6]; exact hx) k7).trans e6
  · unfold setSchedulerAction at k6
    rw [show z = _ from k6]

/-- Objects other than `u` and the scheduling contexts are unchanged, and `u` stays a TCB with the same scheduling context. -/
def XckF (u : ObjRef) (s s' : State DetExt) : Prop :=
  (∀ p o, p ≠ u → (∀ c n, o ≠ .schedContext c n) → (s'.kheap p = some o ↔ s.kheap p = some o)) ∧
  (∀ x', s'.kheap u = some (.tcb x') → ∃ x, s.kheap u = some (.tcb x) ∧ x.tcbSchedContext = x'.tcbSchedContext)

theorem XckF.of_kheap {u : ObjRef} {s s' : State DetExt} (e : s'.kheap = s.kheap) : XckF u s s' :=
  ⟨fun p o _ _ => by rw [e], fun x h => ⟨x, by rw [← e]; exact h, rfl⟩⟩

theorem XckF.trans {u : ObjRef} {a b c : State DetExt} (h : XckF u a b) (k : XckF u b c) : XckF u a c :=
  ⟨fun p o hp ho => (k.1 p o hp ho).trans (h.1 p o hp ho), fun x hx => by
    obtain ⟨y, hy, e1⟩ := k.2 x hx
    obtain ⟨z, hz, e2⟩ := h.2 y hy
    exact ⟨z, hz, e2.trans e1⟩⟩

/-- A write of `u`'s TCB that keeps its scheduling context. -/
theorem XckF.tcb {u : ObjRef} {s s' : State DetExt} {x x' : Tcb} (hk : s.kheap u = some (.tcb x))
    (hs : x'.tcbSchedContext = x.tcbSchedContext) (e : s'.kheap = Function.update s.kheap u (some (.tcb x'))) : XckF u s s' :=
  ⟨fun p o hp _ => by rw [e, Function.update_of_ne hp], fun y hy => by
    rw [e, Function.update_self] at hy
    have : x' = y := KernelObject.tcb.inj (Option.some.inj hy)
    exact ⟨x, hk, by rw [← this]; exact hs.symm⟩⟩

/-- The refill test writes only a scheduling context. -/
theorem xck_refill {u : ObjRef} {ρ : State DetExt} {scOpt : Option ObjRef} {active asst : Option Bool}
    {z : Unit × State DetExt} (hu : ∀ c n, ρ.kheap u ≠ some (.schedContext c n))
    (hz : z ∈ ((ifCondRefillUnblockCheck scOpt active asst : SMonad DetExt Unit) ρ).1) : XckF u ρ z.2 := by
  have same : z.2 = ρ → XckF u ρ z.2 := fun e => XckF.of_kheap (by rw [e])
  cases scOpt with
  | none => exact same (by rw [show z = ((), ρ) from hz])
  | some q =>
    unfold ifCondRefillUnblockCheck NonDet.maybeM at hz
    obtain ⟨a1, ha1, h1⟩ := bind_mem hz
    obtain ⟨n, hs⟩ := getSC_mem ha1
    have e1 : a1.2 = ρ := by rw [xsc_getSc hs] at ha1; rw [Set.mem_singleton_iff.mp ha1]
    obtain ⟨a2, ha2, h2⟩ := bind_mem h1
    have e2 : a2.2 = ρ := by rw [show a2 = _ from ha2]; exact e1
    obtain ⟨a3, ha3, h3⟩ := bind_mem h2
    have e3 : a3.2 = ρ := by rw [pure_mem ha3]; exact e2
    rcases when_memS h3 with ⟨-, h4⟩ | ⟨-, ez⟩
    swap
    · exact same (by rw [ez]; exact e3)
    rcases when_memS h4 with ⟨-, h5⟩ | ⟨-, ez⟩
    swap
    · exact same (by rw [ez]; exact e3)
    rw [e3] at h5
    obtain ⟨sc, m, hk⟩ := xru_sc_of_mem h5
    obtain ⟨R, -, run⟩ := xru_run q ρ.curTime
    obtain ⟨sc', f, -, ex⟩ := run ρ sc m hk rfl z h5
    have ek : z.2.kheap = Function.update ρ.kheap q (some (.schedContext sc' m)) := by rw [ex]; rfl
    have huq : u ≠ q := fun c => hu sc m (by rw [c]; exact hk)
    refine ⟨fun p o _ ho => ?_, fun x hx => ⟨x, by rwa [ek, Function.update_of_ne huq] at hx, rfl⟩⟩
    rw [ek]
    by_cases hp : p = q
    · rw [hp, Function.update_self, hk]
      exact ⟨fun h => absurd (Option.some.inj h).symm (ho _ _), fun h => absurd (Option.some.inj h).symm (ho _ _)⟩
    · rw [Function.update_of_ne hp]

/-- The restart of a thread (the fault-free arm). -/
theorem xck_core {u : ObjRef} {σ : State DetExt} {xs : Tcb} (hk : σ.kheap u = some (.tcb xs)) {z : Unit × State DetExt}
    (hz : z ∈ ((xrsCore u : SMonad DetExt Unit) σ).1) : XckF u σ z.2 := by
  unfold xrsCore at hz
  obtain ⟨a1, h1, k1⟩ := bind_mem hz
  rw [setThreadState_eq (Z := DetExt) .restart hk] at h1
  rw [Set.mem_singleton_iff.mp h1] at k1
  have f1 : XckF u σ (stsAct (updK σ u (.tcb { xs with tcbState := .restart })) u) :=
    XckF.tcb (x' := { xs with tcbState := .restart }) hk rfl (by rw [stsAct_kheap]; rfl)
  have k1u : (stsAct (updK σ u (.tcb { xs with tcbState := .restart })) u).kheap u =
      some (.tcb { xs with tcbState := .restart }) := by rw [stsAct_kheap]; simp [updK]
  obtain ⟨a2, h2, k2⟩ := bind_mem k1
  rw [getTcbObjRef_eq _ k1u] at h2
  rw [Set.mem_singleton_iff.mp h2] at k2
  obtain ⟨a3, h3, k3⟩ := bind_mem k2
  have f3 := xck_refill (u := u) (fun c n h => by rw [k1u] at h; cases h) h3
  exact (f1.trans f3).trans (XckF.of_kheap (xck_psw_kheap k3))

/-- `restartThreadIfNoFault`. -/
theorem xck_restart {u : ObjRef} {σ : State DetExt} {xs : Tcb} (hk : σ.kheap u = some (.tcb xs)) {z : Unit × State DetExt}
    (hz : z ∈ ((restartThreadIfNoFault u : SMonad DetExt Unit) σ).1) : XckF u σ z.2 := by
  unfold restartThreadIfNoFault at hz
  obtain ⟨a1, h1, k1⟩ := bind_mem hz
  obtain ⟨x1, -, e1⟩ := threadGet_memZ h1
  have e1' : a1.2 = σ := by rw [e1]
  rw [e1'] at k1
  split_ifs at k1
  · exact xck_core hk k1
  · rw [xbl_setThreadState_block_eq hk rfl] at k1
    rw [Set.mem_singleton_iff.mp k1]
    exact XckF.tcb (x' := { xs with tcbState := .inactive }) hk rfl (xbl_blockStep_kheap _ _ _ _)

end

end Fl4Proofs.P4
