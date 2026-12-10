/-
P3x (aarch64, a64p8 W4-p3x V1): **`NE` across the finalisation callees** of `finalise_cap` — the unbind / cancel
functions, the ASID and page-table unmap path (`deleteAsid`, `deleteAsidPool`, `unmapPage`, `unmapPageTable`),
`prepareThreadDelete` (a TCB without a VCPU: `NE`'s `tcbVcpu = none`), `archFinaliseCap` of a non-VCPU cap.
No premise; new module.
-/
import Fl4ProofsA64.P3.ExtPresEA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

theorem archObj_ok {a : ArchKernelObj} (h1 : ∀ o, a ≠ .ext o) (h2 : ∀ v, a ≠ .vcpu v) : ObjOk (.archObj a) :=
  ⟨fun c hc => (by obtain ⟨i, hi⟩ := hc; simp [capOf] at hi), fun o e => h1 o (KernelObject.archObj.inj e),
    fun v e => h2 v (KernelObject.archObj.inj e), fun t e => (by cases e)⟩

instance (p : AsidPool) : NeObj (.archObj (.asidPool p)) := ⟨archObj_ok (fun _ h => by cases h) (fun _ h => by cases h)⟩
instance (p : PT) : NeObj (.archObj (.pageTable p)) := ⟨archObj_ok (fun _ h => by cases h) (fun _ h => by cases h)⟩

/-! ## Arch-TCB writers -/

/-- An `ArchTcb` function that keeps `tcbVcpu = none`. -/
class ArchNeFn (f : ArchTcb → ArchTcb) : Prop where
  keep : ∀ a, a.tcbVcpu = none → (f a).tcbVcpu = none

instance : ArchNeFn (fun a : ArchTcb => { a with tcbVcpu := none }) := ⟨fun _ _ => rfl⟩
instance (b : Bool) : ArchNeFn (fun a : ArchTcb => { a with tcbCurFpu := b }) := ⟨fun _ h => h⟩
instance : ArchNeFn (fun a : ArchTcb => { tcbContext := a.tcbContext, tcbVcpu := a.tcbVcpu, tcbCurFpu := false }) :=
  ⟨fun _ h => h⟩

instance (f : ArchTcb → ArchTcb) [h : ArchNeFn f] : TcbNeFn (fun tcb : Tcb => { tcb with tcbArch := f tcb.tcbArch }) :=
  ⟨fun x hx => by
    obtain ⟨hc, -, -, ht⟩ := hx
    refine ⟨hc, fun o e => (by cases e), fun v e => (by cases e), fun t e => ?_⟩
    have e' := KernelObject.tcb.inj e
    subst e'
    obtain ⟨a, b, s⟩ := ht x rfl
    exact ⟨h.keep _ a, b, s⟩⟩

instance (f : ArchTcb → ArchTcb) [ArchNeFn f] (t : ObjRef) : PI NeR (archThreadSet (Z := Unit) f t) :=
  ⟨(inferInstance : PI NeR (threadSet (Z := Unit) (fun tcb : Tcb => { tcb with tcbArch := f tcb.tcbArch }) t)).pres⟩

instance (g : Option ObjRef → Option ObjRef) : TcbNeFn (tcbBoundNotificationUpdate g) :=
  ⟨fun _ h => tcb_ok_keep h ⟨rfl, rfl, rfl⟩ rfl⟩

instance {α β γ : Type} {R : State Unit → State Unit → Prop} [PreO R] {f : α → β → SMonad Unit γ}
    [hf : ∀ a b, PI R (f a b)] (l1 : List α) (l2 : List β) : PI R (NonDet.zipWithMx f l1 l2) := by
  induction l1 generalizing l2 with
  | nil => exact ⟨PresR.pure _⟩
  | cons a tl ih =>
    cases l2 with
    | nil => exact ⟨PresR.pure _⟩
    | cons b bs => exact ⟨PresR.bind (hf a b).pres (fun _ => (ih bs).pres)⟩

instance (p : ObjRef) (o : Nat) (v : Word) : PI NeR (storeWordOffs (Z := Unit) p o v) :=
  ⟨by unfold storeWordOffs; pie⟩

theorem setMrs_ne (t : ObjRef) (buf : Option ObjRef) (msgs : List Message) :
    PresR NeR (setMrs (Z := Unit) t buf msgs) := by
  intro σ r hr hN
  obtain ⟨y1, hy1, hr⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1'
    have e1 : y1 = (x, σ) := hy1'
    subst e1
    obtain ⟨y2, hy2, hr⟩ := hr
    have e2 := Set.mem_singleton_iff.1 hy2
    subst e2
    obtain ⟨y3, hy3, hr⟩ := hr
    have e3 := Set.mem_singleton_iff.1 hy3
    subst e3
    obtain ⟨y4, hy4, hr⟩ := hr
    obtain ⟨ko, -, h4⟩ := setObject_memA hy4
    have hN' : NE y4.2 := by
      rw [h4]; exact hN.update (tcb_ok_keep (hN.1 t _ (getTcb_kheapA hg)) ⟨rfl, rfl, rfl⟩ rfl)
    refine (?_ : PresR NeR _) y4.2 r hr hN'
    pie

instance (t : ObjRef) (buf : Option ObjRef) (msgs : List Message) : PI NeR (setMrs (Z := Unit) t buf msgs) :=
  ⟨setMrs_ne t buf msgs⟩
instance (t : ObjRef) (x : Data × List Data) : PI NeR (replyFromKernel (Z := Unit) t x) :=
  ⟨by unfold replyFromKernel; pie⟩
instance (b : Bool) (t : ObjRef) : PI NeR (lookupIpcBuffer (Z := Unit) b t) := ⟨by unfold lookupIpcBuffer; pie⟩
instance (p : ObjRef) : PI NeR (schedContextUpdateConsumed (Z := Unit) p) :=
  ⟨by unfold schedContextUpdateConsumed; pie⟩
instance (p t : ObjRef) : PI NeR (setConsumed (Z := Unit) p t) := ⟨by unfold setConsumed; pie⟩

instance (t : ObjRef) : PI NeR (saveFpuState (Z := Unit) t) := ⟨by unfold saveFpuState; pie⟩
instance (t : ObjRef) : PI NeR (loadFpuState (Z := Unit) t) := ⟨by unfold loadFpuState; pie⟩
instance (o : Option ObjRef) : PI NeR (switchLocalFpuOwner (Z := Unit) o) := ⟨by unfold switchLocalFpuOwner; pie⟩
instance (c : Cap) : PI NeR (isFinalCap (Z := Unit) c) := ⟨by unfold isFinalCap; pie⟩

/-! ## Unbind / cancel / ASID callees -/

instance (p : ObjRef) : PI NeR (schedContextUnbindTcb (Z := Unit) p) := ⟨by unfold schedContextUnbindTcb; pie⟩
instance (n t : ObjRef) : PI NeR (doUnbindNotification (Z := Unit) n t) := ⟨by unfold doUnbindNotification; pie⟩
instance (n t : ObjRef) : PI NeR (doUnbindNtfnSc (Z := Unit) n t) := ⟨by unfold doUnbindNtfnSc; pie⟩
instance (t : ObjRef) : PI NeR (completeYieldTo (Z := Unit) t) := ⟨by unfold completeYieldTo; pie⟩
instance (t n : ObjRef) : PI NeR (removeAndRestartNtfnQueuedThread (Z := Unit) t n) :=
  ⟨by unfold removeAndRestartNtfnQueuedThread; pie⟩
instance (t : ObjRef) : PI NeR (unbindNotification (Z := Unit) t) := ⟨by unfold unbindNotification; pie⟩
instance (t : ObjRef) : PI NeR (unbindFromSc (Z := Unit) t) := ⟨by unfold unbindFromSc; pie⟩
instance (p : ObjRef) : PI NeR (schedContextUnbindAllTcbs (Z := Unit) p) := ⟨by unfold schedContextUnbindAllTcbs; pie⟩
instance (p : ObjRef) : PI NeR (schedContextUnbindNtfn (Z := Unit) p) := ⟨by unfold schedContextUnbindNtfn; pie⟩
instance (p : ObjRef) : PI NeR (schedContextUnbindReply (Z := Unit) p) := ⟨by unfold schedContextUnbindReply; pie⟩
instance (p : ObjRef) : PI NeR (schedContextUnbindYieldFrom (Z := Unit) p) := ⟨by unfold schedContextUnbindYieldFrom; pie⟩
instance (p : ObjRef) : PI NeR (schedContextSetInactive (Z := Unit) p) := ⟨by unfold schedContextSetInactive; pie⟩
instance (p : ObjRef) : PI NeR (schedContextMaybeUnbindNtfn (Z := Unit) p) := ⟨by unfold schedContextMaybeUnbindNtfn; pie⟩
instance (p : ObjRef) : PI NeR (unbindMaybeNotification (Z := Unit) p) := ⟨by unfold unbindMaybeNotification; pie⟩
instance (p : ObjRef) : PI NeR (cancelAllSignals (Z := Unit) p) := ⟨by unfold cancelAllSignals; pie⟩
instance (a : Asid) : PI NeR (loadVmid (Z := Unit) a) := ⟨by unfold loadVmid; pie⟩
instance (a : Asid) (v : Option Vmid) : PI NeR (updateAsidMap (Z := Unit) a v) := ⟨by unfold updateAsidMap; pie⟩
instance (a : Asid) : PI NeR (invalidateTlbByAsid (Z := Unit) a) := ⟨by unfold invalidateTlbByAsid; pie⟩
instance (a : Asid) (v : VSpaceRef) : PI NeR (invalidateTlbByAsidVa (Z := Unit) a v) := ⟨by unfold invalidateTlbByAsidVa; pie⟩
instance (a : Asid) : PI NeR (invalidateAsidEntry (Z := Unit) a) := ⟨by unfold invalidateAsidEntry; pie⟩
instance (a : Asid) : PI NeR (getVmid (Z := Unit) a) := ⟨by unfold getVmid; pie⟩
instance (p : ObjRef) (pt : PT) : PI NeR (setPt (Z := Unit) p pt) := ⟨by unfold setPt; pie⟩
instance (p : ObjRef) (pool : AsidPool) : PI NeR (setAsidPool (Z := Unit) p pool) := ⟨by unfold setAsidPool; pie⟩
instance (t : PtType) (p : ObjRef) (pte : PTE) : PI NeR (storePte (Z := Unit) t p pte) := ⟨by unfold storePte; pie⟩
instance (t : ObjRef) : PI NeR (fpuRelease (Z := Unit) t) := ⟨by unfold fpuRelease; pie⟩
instance (v : ObjRef) (a : Asid) : PI NeR (armContextSwitch (Z := Unit) v a) := ⟨by unfold armContextSwitch; pie⟩
instance : PI NeR (setGlobalUserVspace (Z := Unit)) := ⟨by unfold setGlobalUserVspace; pie⟩

instance (c : Cap) (f : Bool) : PI NeR (fastFinalise (Z := Unit) c f) := ⟨by cases c <;> unfold fastFinalise <;> pie⟩
instance (irq : Irq) : PI NeR (deletingIrqHandler (Z := Unit) irq) := ⟨by unfold deletingIrqHandler; pie⟩

/-! ## The ASID / page-table unmap path -/

instance (a : Asid) : PIE NeR (findVspaceForAsid (Z := Unit) a) := ⟨by unfold findVspaceForAsid; pie⟩

theorem ptLookupFromLevelN_pres (n : Nat) : ∀ (l : VmLevel) (p : ObjRef) (v : VSpaceRef) (tp : ObjRef),
    PresE NeR (ptLookupFromLevelN (Z := Unit) n l p v tp) := by
  induction n with
  | zero => intro l p v tp; unfold ptLookupFromLevelN; pie
  | succ n ih =>
    intro l p v tp
    haveI : ∀ l p v tp, PIE NeR (ptLookupFromLevelN (Z := Unit) n l p v tp) := fun l p v tp => ⟨ih l p v tp⟩
    unfold ptLookupFromLevelN; pie

instance (l : VmLevel) (p : ObjRef) (v : VSpaceRef) (tp : ObjRef) :
    PIE NeR (ptLookupFromLevel (Z := Unit) l p v tp) := ⟨ptLookupFromLevelN_pres _ _ _ _ _⟩

instance (t : ObjRef) : PI NeR (setVmRoot (Z := Unit) t) := ⟨by unfold setVmRoot; pie⟩
instance (b : Asid) (p : ObjRef) : PI NeR (deleteAsidPool (Z := Unit) b p) := ⟨by unfold deleteAsidPool; pie⟩
instance (a : Asid) (p : ObjRef) : PI NeR (deleteAsid (Z := Unit) a p) := ⟨by unfold deleteAsid; pie⟩
instance (a : Asid) (v : VSpaceRef) (p : ObjRef) : PI NeR (unmapPageTable (Z := Unit) a v p) :=
  ⟨by unfold unmapPageTable; pie⟩
instance (sz : VMPageSize) (a : Asid) (v : VSpaceRef) (p : ObjRef) : PI NeR (unmapPage (Z := Unit) sz a v p) :=
  ⟨by unfold unmapPage; pie⟩

/-! ## `prepare_thread_delete`: a TCB without a VCPU -/

theorem archThreadGet_vcpu_none (t : ObjRef) {σ : State Unit} (hN : NE σ) :
    ∀ x ∈ (archThreadGet (Z := Unit) ArchTcb.tcbVcpu t σ).1, x = (none, σ) := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := hx
  have hy' : y ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy'; exact absurd hy' (Set.notMem_empty _)
  | some tcb =>
    rw [hg] at hy'
    have e1 : y = (tcb, σ) := hy'
    subst e1
    have e2 := Set.mem_singleton_iff.1 hx
    rw [e2]
    have := ((hN.1 t _ (getTcb_kheapA hg)).2.2.2 tcb rfl).1
    simp only [this]

theorem prepareThreadDelete_ne (t : ObjRef) : PresR NeR (prepareThreadDelete (Z := Unit) t) := by
  intro σ r hr hN
  unfold prepareThreadDelete at hr
  obtain ⟨y, hy, hr⟩ := hr
  have e := archThreadGet_vcpu_none t hN y hy
  subst e
  refine (?_ : PresR NeR _) σ r hr hN
  pie

instance (t : ObjRef) : PI NeR (prepareThreadDelete (Z := Unit) t) := ⟨prepareThreadDelete_ne t⟩

/-! ## Value-tracking: `finalise_cap` returns no extension cap -/

/-- Preservation with a post-condition on the returned value. -/
def PresV {α : Type} (Q : α → Prop) (m : SMonad Unit α) : Prop :=
  ∀ σ, NE σ → ∀ x ∈ (m σ).1, NE x.2 ∧ Q x.1

theorem PresV.pure {α : Type} {Q : α → Prop} (a : α) (h : Q a) : PresV Q (NonDet.pure a : SMonad Unit α) :=
  fun σ hN x hx => by
    have e : x = (a, σ) := hx
    subst e; exact ⟨hN, h⟩

theorem PresV.bindP {α β : Type} {Q : β → Prop} {m : SMonad Unit α} {f : α → SMonad Unit β}
    (hm : PresR NeR m) (hf : ∀ a, PresV Q (f a)) : PresV Q (m >>= f) :=
  fun σ hN x hx => by
    obtain ⟨y, hy, hx⟩ := hx
    exact hf y.1 y.2 (hm σ y hy hN) x hx

/-- A pair of caps without extension caps. -/
def NoExtPair (r : Cap × Cap) : Prop := ¬ IsExtCap r.1 ∧ ¬ IsExtCap r.2

macro "pv" : tactic => `(tactic|
  repeat' (first
    | contradiction
    | exact PresV.pure _ ⟨fun h => h, fun h => h⟩
    | exact PresV.pure _ (by refine ⟨?_, fun h => h⟩; split <;> exact fun h => h)
    | refine PresV.bindP (by pie) (fun _ => ?_)
    | dsimp only
    | split))

set_option maxHeartbeats 1000000 in
theorem archFinaliseCap_ne (a : ArchCap) (x : Bool) (hc : ¬ IsExtCap (.archObjectCap a)) :
    PresV NoExtPair (archFinaliseCap (Z := Unit) a x) := by
  cases a <;> cases x <;> unfold archFinaliseCap <;> first | exact absurd trivial hc | pv

set_option maxHeartbeats 1000000 in
theorem finaliseCap_ne (cap : Cap) (final : Bool) (hc : ¬ IsExtCap cap) :
    PresV NoExtPair (finaliseCap (Z := Unit) cap final) := by
  cases cap <;> unfold finaliseCap <;> first | exact archFinaliseCap_ne _ _ hc | pv

end

end Fl4ProofsA64.P3.Sched
