/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2 polish: `resetUntypedCap` leaves the globals alone** (the frame behind
l4v `reset_untyped_cap_globals_equiv`, one run).

If the Untyped region and its slot's object avoid the global PML4 and the idle thread (`XugFar`, a scope premise `[S]`; in
seL4 this is `valid_global_refs`), a reset keeps the architecture state, the idle and current threads, the device memory
and the heap at those two addresses, so `GlobalsEquivX` of two start states survives it. No [J]/[W].
-/
import Fl4Proofs.P4.ConfUtResetX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- What a reset keeps, relative to its start state `σ0`. -/
def XugK (σ0 σ : State DetExt) : Prop :=
  σ.archState = σ0.archState ∧ σ.idleThread = σ0.idleThread ∧ σ.curThread = σ0.curThread ∧
  σ.machineState.deviceState = σ0.machineState.deviceState ∧
  σ.kheap σ0.archState.x64GlobalPml4 = σ0.kheap σ0.archState.x64GlobalPml4 ∧
  σ.kheap σ0.idleThread = σ0.kheap σ0.idleThread

/-- The Untyped slot's object and its region avoid the global PML4 and the idle thread. -/
def XugFar (σ : State DetExt) (slot : CslotPtr) : Prop :=
  slot.1 ≠ σ.archState.x64GlobalPml4 ∧ slot.1 ≠ σ.idleThread ∧
  ∀ c ∈ ((getCap slot : SMonad DetExt Cap) σ).1,
    σ.archState.x64GlobalPml4 ∉ {a | objRefOf c.1 ≤ a ∧ a ≤ objRefOf c.1 + 2 ^ bitsOf c.1 - 1} ∧
    σ.idleThread ∉ {a | objRefOf c.1 ≤ a ∧ a ≤ objRefOf c.1 + 2 ^ bitsOf c.1 - 1}

def XugDev {α : Type} (m : NonDet MachineState α) : Prop := ∀ ms, ∀ y ∈ (m ms).1, y.2.deviceState = ms.deviceState

theorem xug_stores (is : List Word) : XugDev (NonDet.mapMx (fun p => storeWord p 0) is : NonDet MachineState Unit) := by
  induction is with
  | nil =>
    intro ms y hy
    have e : y = ((), ms) := hy
    rw [e]
  | cons p is ih =>
    intro ms y hy
    obtain ⟨y1, hy1, h1⟩ := hy
    refine (ih _ _ h1).trans ?_
    obtain ⟨y2, hy2, h2⟩ := hy1
    have e2 : y2.2 = ms := by
      have e : y2 = ((), ms) := hy2.2
      rw [e]
    obtain rfl := Set.mem_singleton_iff.mp h2
    change y2.2.deviceState = ms.deviceState
    rw [e2]

theorem xug_time : XugDev getCurrentTime := by
  intro ms y hy
  unfold getCurrentTime at hy
  simp [Bind.bind, Pure.pure, NonDet.bind, NonDet.pure, NonDet.gets, NonDet.modify, NonDet.get, NonDet.put] at hy
  rw [hy]

theorem xug_irq (k : Bool) : XugDev (getActiveIRQ k) := by
  intro ms y hy
  unfold getActiveIRQ at hy
  simp [Bind.bind, Pure.pure, NonDet.bind, NonDet.pure, NonDet.gets, NonDet.modify, NonDet.get, NonDet.put] at hy
  split at hy <;> simp [NonDet.pure] at hy <;> rw [hy]

theorem xug_mop {α : Type} {m : NonDet MachineState α} (h : XugDev m) (σ0 : State DetExt) :
    KV (XugK σ0) (doMachineOp m : SMonad DetExt α) := fun s hs x hx => by
  obtain ⟨ms, e, hm⟩ := doMachineOp_mem hx
  rw [e]
  obtain ⟨a, b, c, d, f, g⟩ := hs
  exact ⟨a, b, c, (h _ _ hm).trans d, f, g⟩

theorem xug_ext (eop : DetExtMonad Unit) (σ0 : State DetExt) : KV (XugK σ0) (doExtendedOp eop : SMonad DetExt Unit) :=
  fun s hs x hx => by
    obtain ⟨e, rfl⟩ := doExtendedOp_mem hx
    exact hs

theorem xug_preempt (σ0 : State DetExt) : KVE (XugK σ0) (preemptionPoint : PMonad DetExt Unit) := by
  have uts : KV (XugK σ0) (updateTimeStamp : SMonad DetExt Unit) := by
    have md : ∀ f : State DetExt → State DetExt, (∀ s, XugK σ0 s → XugK σ0 (f s)) →
        KV (XugK σ0) (NonDet.modify f : SMonad DetExt Unit) := fun f h s hs y hy => by
      have e : y = ((), f s) := hy
      rw [e]; exact h s hs
    unfold updateTimeStamp
    refine KV.bind (KV.gets' _) fun _ => KV.bind (xug_mop xug_time σ0) fun _ => KV.bind (KV.pure _) fun _ =>
      KV.bind (md _ fun _ h => h) fun _ => KV.bind (md _ fun _ h => h) fun _ => KV.bind (KV.gets' _) fun _ =>
      KV.when _ fun _ => KV.ite _ (fun _ => md _ fun _ h => h) (fun _ => md _ fun _ h => h)
  unfold preemptionPoint
  refine KVE.bind (KVE.liftE (xug_ext _ σ0)) fun _ => ?_
  unfold Fl4Spec.orChoiceE
  refine KVE.bind (KVE.liftE (KV.gets' id)) fun _ => KVE.bind (KVE.liftE (KV.selectF' _)) fun p => ?_
  obtain ⟨rv, _⟩ := p
  refine KVE.ite rv (fun _ => ?_) (fun _ => KVE.returnOk _)
  exact KVE.bind (KVE.liftE (xug_ext _ σ0)) fun _ => KVE.bind (KVE.liftE uts) fun _ =>
    KVE.bind (KVE.liftE (xug_mop (xug_irq _) σ0)) fun _ => KVE.bind (KVE.liftE (KV.gets' _)) fun _ =>
    KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.bind (KVE.liftE (KV.gets' _)) fun _ =>
    KVE.bind (KVE.liftE (KV.getsThe' _)) fun _ => KVE.bind (KVE.liftE (KV.gets' _)) fun _ =>
    KVE.whenE _ fun _ => KVE.throwError _

theorem xug_setCap {σ0 : State DetExt} {p : ObjRef} {cref : CnodeIndex} (hg : p ≠ σ0.archState.x64GlobalPml4)
    (hi : p ≠ σ0.idleThread) (cap : Cap) : KV (XugK σ0) (setCap cap (p, cref) : SMonad DetExt Unit) := fun s hs x hx => by
  obtain ⟨ko, ko', -, -, e⟩ := setCap_mem hx
  rw [e]
  obtain ⟨a, b, c, d, f, g⟩ := hs
  refine ⟨a, b, c, d, Eq.trans ?_ f, Eq.trans ?_ g⟩
  · simp [updHeap, Ne.symm hg]
  · simp [updHeap, Ne.symm hi]

/-- **A successful or preempted reset keeps `XugK`.** -/
theorem xug_reset {s : State DetExt} {p : ObjRef} {cref : CnodeIndex} (hf : XugFar s (p, cref))
    {x : Except Unit Unit × State DetExt} (hx : x ∈ ((resetUntypedCap (p, cref) : PMonad DetExt Unit) s).1) : XugK s x.2 := by
  obtain ⟨hg, hi, hr⟩ := hf
  have k0 : XugK s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [resetUntypedCap_eq] at hx
  rcases bindE_mem hx with ⟨cap, s1, h1, h2⟩ | ⟨e, s1, h1, g⟩
  swap
  · obtain ⟨_, _, -, f⟩ := liftE_mem h1
    cases (Prod.mk.inj f).1
  have hc := liftE_okD h1
  have es : s1 = s := (getCap_memC hc).2
  obtain ⟨far1, far2⟩ := hr _ hc
  rw [es] at h2
  have rest : KVE (XugK s) (resetCont (p, cref) cap : PMonad DetExt Unit) := by
    have sc : ∀ c, KV (XugK s) (setCap c (p, cref) : SMonad DetExt Unit) := fun c => xug_setCap hg hi c
    have del : KV (XugK s) (deleteObjects (objRefOf cap) (bitsOf cap) : SMonad DetExt Unit) := fun u hu y hy => by
      unfold deleteObjects at hy
      obtain ⟨y1, hy1, h3⟩ := bind_mem hy
      have k1 : XugK s y1.2 := xug_mop (m := freeMemory _ _) (by unfold freeMemory; exact xug_stores _) s u hu y1 hy1
      have e : y = ((), detype {a | objRefOf cap ≤ a ∧ a ≤ objRefOf cap + 2 ^ bitsOf cap - 1} y1.2) := h3
      rw [e]
      obtain ⟨a, b, c, d, f, g⟩ := k1
      exact ⟨a, b, c, d, (if_neg far1).trans f, (if_neg far2).trans g⟩
    have clr : ∀ a n, KV (XugK s) (doMachineOp (clearMemory a n) : SMonad DetExt Unit) := fun a n =>
      xug_mop (by unfold clearMemory; exact xug_stores _) s
    have post : ∀ dev sz, KV (XugK s) (archPostResetUntyped dev sz : SMonad DetExt Unit) := fun dev sz u hu y hy => by
      unfold archPostResetUntyped at hy
      obtain rfl := pure_mem hy
      exact hu
    unfold resetCont
    refine KVE.bind_ret (KVE.bind_ret ?_)
    refine KVE.ite _ (fun _ => KVE.returnOk _) fun _ => ?_
    refine KVE.bind (KVE.liftE del) fun _ => KVE.bind_ret ?_
    by_cases hb : isDeviceUntypedCap cap = true ∨ bitsOf cap < resetChunkBits
    · simp only [if_pos hb]
      exact KVE.bind (KVE.liftE (KV.bind (KV.unless _ fun _ => clr _ _) fun _ => sc _)) fun _ => KVE.liftE (post _ _)
    · simp only [if_neg hb]
      refine KVE.bind (KVE.mapMEx _ fun i _ => ?_) fun _ => KVE.liftE (post _ _)
      exact KVE.bind (KVE.liftE (clr _ _)) fun _ => KVE.bind (KVE.liftE (sc _)) fun _ => xug_preempt s
  exact rest s k0 x h2

/-- **`GlobalsEquivX` survives a reset in two runs.** -/
theorem xug_globals {s t x y : State DetExt} (h : GlobalsEquivX s t) (a : XugK s x) (b : XugK t y) : GlobalsEquivX x y := by
  obtain ⟨g1, g2, ⟨i1, i2, i3⟩, c, dv⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
  have ti : ∀ {u v : State DetExt} {o : ObjRef}, u.kheap o = v.kheap o → tcbOf u o = tcbOf v o := fun e => by
    unfold tcbOf; rw [e]
  have xi : tcbOf x x.idleThread = tcbOf s s.idleThread := by rw [a2]; exact ti a6
  have yi : tcbOf y x.idleThread = tcbOf t s.idleThread := by rw [a2, i1]; exact ti b6
  refine ⟨by rw [a1, b1]; exact g1, ?_, ⟨by rw [a2, b2]; exact i1, ?_, ?_⟩, by rw [a3, b3]; exact c, fun w => by rw [a4, b4]; exact dv w⟩
  · rw [a1, a5, g1, b5, ← g1]; exact g2
  · intro u v hu hv
    rw [xi] at hu; rw [yi] at hv
    exact i2 u v hu hv
  · rw [xi, yi]; exact i3

end

end Fl4Proofs.P4
