/-
P4 (DESIGN.md §9), S2f-follow (`TcbScL`), x86: **the instance tower of `IsKT` for finalisation** (`AcTcbScL`): every step
`finaliseCap` is built from keeps `TL`. `IsKS` (the link fields are kept, `SK`): charge frames, `threadSet` of a context-keeping
update, writes of non-TCB / non-context objects, `updateSchedContext` of a thread-keeping update; the composites are `unfold; infer_instance`.
New module.
-/
import Fl4Proofs.P4.AcTcbScL

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

theorem setObject_aType {σ : State Unit} {p : ObjRef} {ko : KernelObject} {x : Unit × State Unit}
    (h : x ∈ ((setObject p ko : SMonad Unit Unit) σ).1) :
    ∃ old, σ.kheap p = some old ∧ aType old = aType ko ∧ x = ((), updHeap σ p ko) := by
  unfold setObject at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  obtain ⟨old, hk, rfl⟩ := getObject_memC hy
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have hP := hy2.1
  have hy2' : y2 = ((), σ) := hy2.2
  subst hy2'
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have hy3' : y3 = (σ, σ) := hy3
  subst hy3'
  exact ⟨old, hk, hP, h3⟩

theorem aType_tcb_inv {tc : Tcb} {ko : KernelObject} (h : aType (.tcb tc) = aType ko) : ∃ tc', ko = .tcb tc' := by
  cases ko with
  | tcb t => exact ⟨t, rfl⟩
  | cnode sz cs =>
    unfold aType at h
    by_cases hw : wellFormedCnodeN sz cs <;> simp [hw] at h
  | schedContext sc n =>
    unfold aType at h
    by_cases hw : validSchedContextSize n <;> simp [hw] at h
  | _ => simp [aType] at h

instance ktMapM {α β : Type} (f : α → SMonad Unit β) (l : List α) [h : ∀ c, IsKT (f c)] : IsKT (NonDet.mapM f l) := by
  induction l with
  | nil => unfold NonDet.mapM; infer_instance
  | cons a tl ih =>
    unfold NonDet.mapM
    haveI := ih
    show IsKT ((f a) >>= fun b => (NonDet.mapM f tl) >>= fun bs => (NonDet.pure (b :: bs) : SMonad Unit (List β)))
    infer_instance

macro "kts" : tactic => `(tactic|
  repeat' (first
    | infer_instance
    | refine ktBind _ _ (h2 := fun _ => ?_)
    | refine @ktBind _ _ _ _ ?_ (fun _ => ?_)
    | refine @ktWhen _ _ _ ?_
    | refine @ktUnless _ _ _ ?_
    | refine @ktIte _ _ _ _ _ ?_ ?_
    | refine @ktMaybeM _ _ _ ?_
    | refine @ktMapMx _ _ _ ?_
    | refine @ktMapM _ _ _ _ ?_
    | simp only [letFun]
    | split))

instance ktLiftM {α β : Type} (f : α → β) (m : SMonad Unit α) [IsKT m] : IsKT (NonDet.liftM f m) := by
  unfold NonDet.liftM
  exact (inferInstance : IsKT (m >>= fun x => (Pure.pure (f x) : SMonad Unit β)))

/-- Every outcome of `m` keeps the link fields. -/
class IsKS {α : Type} (m : SMonad Unit α) : Prop where
  ks : ∀ τ : State Unit, ∀ x ∈ (m τ).1, SK τ x.2

instance (priority := low) ksOfFC {α : Type} (m : SMonad Unit α) [h : IsFC m] : IsKS m :=
  ⟨fun τ x hx => SK.of_frameC (h.fc τ x hx)⟩

instance (priority := low) ktOfKS {α : Type} (m : SMonad Unit α) [h : IsKS m] : IsKT m :=
  ⟨fun τ x hx hl => hl.of_SK (h.ks τ x hx)⟩

/-- A TCB update that keeps the context. -/
class TK (f : Tcb → Tcb) : Prop where
  k : ∀ t, (f t).tcbSchedContext = t.tcbSchedContext

/-- A context update that keeps the thread. -/
class SCK (f : SchedContext → SchedContext) : Prop where
  k : ∀ s, (f s).scTcb = s.scTcb

theorem SK.updTcb {p : ObjRef} {x : Tcb} (hk : σ.kheap p = some (.tcb x)) (g : Tcb → Tcb)
    (hg : (g x).tcbSchedContext = x.tcbSchedContext) : SK σ (updHeap σ p (.tcb (g x))) where
  tb u x' h := by
    by_cases hu : u = p
    · subst hu
      simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at h
      exact ⟨x, hk, by rw [← h]; exact hg⟩
    · exact ⟨x', by simpa [updHeap, Function.update_of_ne hu] using h, rfl⟩
  tf u x0 h := by
    by_cases hu : u = p
    · subst hu
      rw [hk] at h
      have e : x = x0 := KernelObject.tcb.inj (Option.some.inj h)
      subst e
      exact ⟨g x, by simp [updHeap], hg⟩
    · exact ⟨x0, by simpa [updHeap, Function.update_of_ne hu] using h, rfl⟩
  sb s y k h := by
    have hs : s ≠ p := fun e => by subst e; simp [updHeap] at h
    exact ⟨y, k, by simpa [updHeap, Function.update_of_ne hs] using h, rfl⟩
  sf s y k h := by
    have hs : s ≠ p := fun e => by subst e; rw [hk] at h; cases h
    exact ⟨y, k, by simpa [updHeap, Function.update_of_ne hs] using h, rfl⟩

theorem SK.updSc {p : ObjRef} {s : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext s n))
    (f : SchedContext → SchedContext) (hf : (f s).scTcb = s.scTcb) : SK σ (updHeap σ p (.schedContext (f s) n)) where
  tb u x' h := by
    have hu : u ≠ p := fun e => by subst e; simp [updHeap] at h
    exact ⟨x', by simpa [updHeap, Function.update_of_ne hu] using h, rfl⟩
  tf u x h := by
    have hu : u ≠ p := fun e => by subst e; rw [hk] at h; cases h
    exact ⟨x, by simpa [updHeap, Function.update_of_ne hu] using h, rfl⟩
  sb s0 y k h := by
    by_cases hs : s0 = p
    · subst hs
      simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨s, n, hk, hf⟩
    · exact ⟨y, k, by simpa [updHeap, Function.update_of_ne hs] using h, rfl⟩
  sf s0 y k h := by
    by_cases hs : s0 = p
    · subst hs
      rw [hk] at h
      obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj h)
      exact ⟨f s, n, by simp [updHeap], hf⟩
    · exact ⟨y, k, by simpa [updHeap, Function.update_of_ne hs] using h, rfl⟩

instance ksThreadSet (f : Tcb → Tcb) (t : ObjRef) [B : TK f] : IsKS (threadSet f t : SMonad Unit Unit) :=
  ⟨fun s x hx => by
    obtain ⟨x0, hk, e⟩ := threadSet_memT hx
    rw [e]; exact SK.updTcb hk f (B.k x0)⟩

instance ksUpdateSc (p : ObjRef) (f : SchedContext → SchedContext) [B : SCK f] :
    IsKS (updateSchedContext p f : SMonad Unit Unit) :=
  ⟨fun s x hx => by
    obtain ⟨s0, n, hk, e⟩ := updateSchedContext_mem hx
    rw [e]; exact SK.updSc hk f (B.k s0)⟩

instance ksAsUser {γ : Type} (t : ObjRef) (f : UserMonad γ) : IsKS (asUser t f : SMonad Unit γ) :=
  ⟨fun s x hx => by
    obtain ⟨x0, uc', hk, e⟩ := asUser_mem hx
    rw [e]; exact SK.updTcb hk (fun x => { x with tcbArch := archTcbContextSet uc' x.tcbArch }) rfl⟩

/-- A kernel object whose type is neither a TCB, a scheduling context nor garbage. -/
class NTS (ko : KernelObject) : Prop where
  nt : aType ko ≠ .aTCB
  ns : ∀ n, aType ko ≠ .aSchedContext n
  ng : ∀ n, aType ko ≠ .aGarbage n

/-- A write of such an object keeps the link fields. -/
instance ksSetObject (p : ObjRef) (ko : KernelObject) [N : NTS ko] : IsKS (setObject p ko : SMonad Unit Unit) :=
  ⟨fun s x hx => by
    obtain ⟨old, hk, ha, e⟩ := setObject_aType hx
    rw [e]
    have hn : ∀ tc, old ≠ .tcb tc := fun tc h => by subst h; exact N.nt ha.symm
    have hs : ∀ s' n, old ≠ .schedContext s' n := fun s' n h => by
      subst h
      by_cases hv : validSchedContextSize n
      · exact N.ns n (ha.symm.trans (by simp [aType, hv]))
      · exact N.ng (minSchedContextBits + n) (ha.symm.trans (by simp [aType, hv]))
    refine ⟨fun u x' h => ?_, fun u x0 h => ?_, fun u y' k' h => ?_, fun u y k h => ?_⟩
    · have hu : u ≠ p := fun e => by
        subst e; simp only [updHeap, Function.update_self, Option.some.injEq] at h; subst h; exact N.nt rfl
      exact ⟨x', by simpa [updHeap, Function.update_of_ne hu] using h, rfl⟩
    · have hu : u ≠ p := fun e => by subst e; rw [hk] at h; exact hn _ (Option.some.inj h)
      exact ⟨x0, by simpa [updHeap, Function.update_of_ne hu] using h, rfl⟩
    · have hu : u ≠ p := fun e => by
        subst e; simp only [updHeap, Function.update_self, Option.some.injEq] at h
        subst h
        by_cases hv : validSchedContextSize k'
        · exact N.ns k' (by simp [aType, hv])
        · exact N.ng (minSchedContextBits + k') (by simp [aType, hv])
      exact ⟨y', k', by simpa [updHeap, Function.update_of_ne hu] using h, rfl⟩
    · have hu : u ≠ p := fun e => by subst e; rw [hk] at h; exact hs _ _ (Option.some.inj h)
      exact ⟨y, k, by simpa [updHeap, Function.update_of_ne hu] using h, rfl⟩⟩

instance : NTS (.endpoint e) := ⟨fun h => (by simp [aType] at h), fun _ h => (by simp [aType] at h), fun _ h => (by simp [aType] at h)⟩
instance : NTS (.notification n) := ⟨fun h => (by simp [aType] at h), fun _ h => (by simp [aType] at h), fun _ h => (by simp [aType] at h)⟩
instance : NTS (.reply r) := ⟨fun h => (by simp [aType] at h), fun _ h => (by simp [aType] at h), fun _ h => (by simp [aType] at h)⟩
instance : NTS (.archObj ao) := ⟨fun h => (by simp [aType] at h), fun _ h => (by simp [aType] at h), fun _ h => (by simp [aType] at h)⟩

instance ifcGetSimpleKo {α : Type} [Nonempty α] (C : α → KernelObject) (p : ObjRef) :
    IsFC (getSimpleKo C p : SMonad Unit α) := by
  unfold getSimpleKo
  refine ⟨FCOp.bind (inferInstance : IsFC _).fc fun ko => FCOp.bind (FCOp.assert _) fun _ => ?_⟩
  split
  · exact FCOp.pure _
  · exact FCOp.fail

theorem SK.of_kheap (h : σ'.kheap = σ.kheap) : SK σ σ' where
  tb _ x h' := ⟨x, by rw [← h]; exact h', rfl⟩
  tf _ x h' := ⟨x, by rw [h]; exact h', rfl⟩
  sb _ y k h' := ⟨y, k, by rw [← h]; exact h', rfl⟩
  sf _ y k h' := ⟨y, k, by rw [h]; exact h', rfl⟩

instance ksDoMachineOp {α : Type} (mop : NonDet MachineState α) : IsKS (doMachineOp mop : SMonad Unit α) :=
  ⟨fun s x hx => by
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
    exact SK.of_kheap rfl⟩

instance ktGetSimpleKo {α : Type} [Nonempty α] (C : α → KernelObject) (p : ObjRef) : IsKT (getSimpleKo C p : SMonad Unit α) :=
  ⟨fun τ x hx hl => hl.of_SK (SK.of_frameC ((ifcGetSimpleKo C p).fc τ x hx))⟩

instance ktGetSkObjRef {α : Type} [Nonempty α] (C : α → KernelObject) (f : α → Option ObjRef) (p : ObjRef) :
    IsKT (getSkObjRef C f p : SMonad Unit (Option ObjRef)) := by unfold getSkObjRef; infer_instance

instance (ptr : ObjRef) (offs : Nat) (v : Word) : IsKT (storeWordOffs ptr offs v : SMonad Unit Unit) := by
  unfold storeWordOffs; kts

instance ktZipWithMx {α β γ : Type} (f : α → β → SMonad Unit γ) [h : ∀ a b, IsKT (f a b)] (l : List α) (l' : List β) :
    IsKT (NonDet.zipWithMx f l l' : SMonad Unit Unit) := by
  induction l generalizing l' with
  | nil => unfold NonDet.zipWithMx; infer_instance
  | cons a xs ih =>
    cases l' with
    | nil => unfold NonDet.zipWithMx; infer_instance
    | cons b bs =>
      haveI := ih bs
      show IsKT ((f a b) >>= fun _ => (NonDet.zipWithMx f xs bs : SMonad Unit Unit))
      infer_instance

instance ktZipStore (ptr : ObjRef) (l : List Nat) (l' : List Word) :
    IsKT (NonDet.zipWithMx (fun x => storeWordOffs ptr x) l l' : SMonad Unit Unit) := ktZipWithMx _ l l'

/-- `setMrs`: the write of the message registers is a `tcbArch` update of the thread; the buffer words are memory. -/
instance ktSetMrs (thread : ObjRef) (buf : Option ObjRef) (msgs : List Message) :
    IsKT (setMrs thread buf msgs : SMonad Unit LengthType) :=
  ⟨fun τ x hx hl => by
    cases buf <;> (
      unfold setMrs at hx
      obtain ⟨⟨tc, s1⟩, h1, h2⟩ := bind_mem hx
      obtain ⟨hg, e1⟩ := getsThe_mem' h1
      have e1' : s1 = τ := e1
      rw [e1'] at h2
      obtain ⟨⟨ctx, s2⟩, h3, h4⟩ := bind_mem h2
      have e2 : s2 = τ := (Prod.mk.inj h3).2
      rw [e2] at h4
      obtain ⟨⟨nr, s3⟩, h5, h6⟩ := bind_mem h4
      have e3 : s3 = τ := (Prod.mk.inj h5).2
      rw [e3] at h6
      obtain ⟨⟨u4, s4⟩, h7, h8⟩ := bind_mem h6
      obtain ⟨old, hk, ha, e4⟩ := setObject_aType h7
      have hS : SK τ s4 := by
        rw [(Prod.mk.inj e4).2]
        exact SK.updTcb (getTcb_some hg) (fun t => { t with tcbArch := archTcbSetRegisters nr t.tcbArch }) rfl
      exact (IsKT.kt (self := by dsimp only; infer_instance) s4 x h8 (hl.of_SK hS)))⟩


instance (g) : TK (tcbYieldToUpdate g) := ⟨fun _ => rfl⟩
instance (g) : TK (tcbBoundNotificationUpdate g) := ⟨fun _ => rfl⟩
instance (v : ThreadState) : TK (fun tcb : Tcb => { tcb with tcbState := v }) := ⟨fun _ => rfl⟩
instance : TK (fun tcb : Tcb => { tcb with tcbFault := none }) := ⟨fun _ => rfl⟩
instance (g) : SCK (scRefillsUpdate g) := ⟨fun _ => rfl⟩
instance (g) : SCK (scRefillMaxUpdate g) := ⟨fun _ => rfl⟩
instance (g) : SCK (scBudgetUpdate g) := ⟨fun _ => rfl⟩
instance (g) : SCK (scSporadicUpdate g) := ⟨fun _ => rfl⟩
instance (g) : SCK (scRepliesUpdate g) := ⟨fun _ => rfl⟩
instance (g) : SCK (scNtfnUpdate g) := ⟨fun _ => rfl⟩
instance (g) : SCK (scYieldFromUpdate g) := ⟨fun _ => rfl⟩
instance (g) : SCK (scConsumedUpdate g) := ⟨fun _ => rfl⟩
instance (g) : SCK (scBadgeUpdate g) := ⟨fun _ => rfl⟩

instance ktSetSimpleKo {α : Type} [Nonempty α] (C : α → KernelObject) (p : ObjRef) (a : α) [NTS (C a)] :
    IsKT (setSimpleKo C p a : SMonad Unit Unit) := by unfold setSimpleKo; kts

instance ktUpdateSkObjRef {α : Type} [Nonempty α] (C : α → KernelObject) (f : (Option ObjRef → Option ObjRef) → α → α)
    (p : ObjRef) (v : Option ObjRef) [∀ a, NTS (C a)] : IsKT (updateSkObjRef C f p v : SMonad Unit Unit) := by
  unfold updateSkObjRef; infer_instance

instance (st : ThreadState) : IsKT (getBlockingObject st : SMonad Unit ObjRef) := by unfold getBlockingObject; kts

instance (t : ObjRef) (info : MessageInfo) : IsKT (setMessageInfo t info : SMonad Unit Unit) := by
  unfold setMessageInfo; kts
instance (slot : CslotPtr) : IsKT (getCap slot : SMonad Unit Cap) := by unfold getCap; kts
instance (b : Bool) (t : ObjRef) : IsKT (lookupIpcBuffer b t : SMonad Unit (Option ObjRef)) := by
  unfold lookupIpcBuffer; kts
instance (t : ObjRef) (x : Data × List Data) : IsKT (replyFromKernel t x : SMonad Unit Unit) := by
  unfold replyFromKernel; kts
instance (p : ObjRef) : IsKT (schedContextUpdateConsumed p : SMonad Unit Time) := by
  unfold schedContextUpdateConsumed; kts
instance (p t : ObjRef) : IsKT (setConsumed p t : SMonad Unit Unit) := by unfold setConsumed; kts
instance (thread : ObjRef) : IsKT (schedContextCancelYieldTo thread : SMonad Unit Unit) := by unfold schedContextCancelYieldTo; kts
instance (t : ObjRef) : IsKT (completeYieldTo t : SMonad Unit Unit) := by unfold completeYieldTo; kts
instance (ref : ObjRef) (ts : ThreadState) : IsKT (setThreadState ref ts : SMonad Unit Unit) := by unfold setThreadState; kts
instance (tptr epPtr : ObjRef) : IsKT (tcbEpDequeue tptr epPtr : SMonad Unit Unit) := by unfold tcbEpDequeue; kts
instance (tptr ntfnPtr : ObjRef) : IsKT (tcbNtfnDequeue tptr ntfnPtr : SMonad Unit Unit) := by unfold tcbNtfnDequeue; kts
instance (t r : ObjRef) : IsKT (replyUnlinkTcb t r : SMonad Unit Unit) := by unfold replyUnlinkTcb; kts
instance (scPtr replyPtr : ObjRef) : IsKT (replyUnlinkSc scPtr replyPtr : SMonad Unit Unit) := by unfold replyUnlinkSc; kts
instance (state : ThreadState) (tptr : ObjRef) (replyOpt : Option ObjRef) : IsKT (blockedCancelIpc state tptr replyOpt : SMonad Unit Unit) := by unfold blockedCancelIpc; kts
instance (threadptr ntfnptr : ObjRef) : IsKT (cancelSignal threadptr ntfnptr : SMonad Unit Unit) := by unfold cancelSignal; kts
instance (tptr rptr : ObjRef) : IsKT (replyRemoveTcb tptr rptr : SMonad Unit Unit) := by unfold replyRemoveTcb; kts
instance (caller r : ObjRef) : IsKT (replyRemove caller r : SMonad Unit Unit) := by unfold replyRemove; kts
instance (tptr : ObjRef) : IsKT (cancelIpc tptr : SMonad Unit Unit) := by unfold cancelIpc; kts
instance (t : ObjRef) : IsKT (restartThreadIfNoFault t : SMonad Unit Unit) := by unfold restartThreadIfNoFault; kts
instance (t epptr : ObjRef) : IsKT (removeAndRestartEpQueuedThread t epptr : SMonad Unit Unit) := by unfold removeAndRestartEpQueuedThread; kts
instance (epptr : ObjRef) : IsKT (cancelAllIpc epptr : SMonad Unit Unit) := by unfold cancelAllIpc; kts
instance (t ntfnptr : ObjRef) : IsKT (removeAndRestartNtfnQueuedThread t ntfnptr : SMonad Unit Unit) := by unfold removeAndRestartNtfnQueuedThread; kts
instance (ntfnptr : ObjRef) : IsKT (cancelAllSignals ntfnptr : SMonad Unit Unit) := by unfold cancelAllSignals; kts
instance (tcb : ObjRef) : IsKT (unbindNotification tcb : SMonad Unit Unit) := by unfold unbindNotification; kts
instance (ntfnptr : ObjRef) : IsKT (unbindMaybeNotification ntfnptr : SMonad Unit Unit) := by unfold unbindMaybeNotification; kts
instance (ntfnPtr : ObjRef) : IsKT (schedContextMaybeUnbindNtfn ntfnPtr : SMonad Unit Unit) := by unfold schedContextMaybeUnbindNtfn; kts
instance (scPtr : ObjRef) : IsKT (schedContextUnbindNtfn scPtr : SMonad Unit Unit) := by unfold schedContextUnbindNtfn; kts
instance (scPtr : ObjRef) : IsKT (schedContextUnbindReply scPtr : SMonad Unit Unit) := by unfold schedContextUnbindReply; kts
instance (scPtr : ObjRef) : IsKT (schedContextUnbindYieldFrom scPtr : SMonad Unit Unit) := by unfold schedContextUnbindYieldFrom; kts
instance (scPtr : ObjRef) : IsKT (schedContextSetInactive scPtr : SMonad Unit Unit) := by unfold schedContextSetInactive; kts
instance (scPtr : ObjRef) : IsKT (schedContextUnbindAllTcbs scPtr : SMonad Unit Unit) := by unfold schedContextUnbindAllTcbs; kts
instance (tcbPtr : ObjRef) : IsKT (unbindFromSc tcbPtr : SMonad Unit Unit) := by unfold unbindFromSc; kts
instance (threadPtr : ObjRef) : IsKT (updateRestartPc threadPtr : SMonad Unit Unit) := by unfold updateRestartPc; kts
instance (thread : ObjRef) : IsKT (suspend thread : SMonad Unit Unit) := by unfold suspend; kts

end

end Fl4Proofs.P4
