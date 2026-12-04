/-
P3 (AArch64, delete hooks, contract §88): **the Reply and IrqHandler hooks at `DelWTopA` / `DelWxTopA`**.

Reply: the record leaves the caller blocked on reply (`replyRemove_schedValid`, with `RqDomPrio` from the scheduler
relation) or on receive (`cancelIpcRecv_fia`). IrqHandler: `capDeleteOne` of the IRQ-node slot, whose cap is `Null` or
a notification cap (the notification argument of `finHookNtfnSvA`, then `empty_slot` keeps `TKeepA`).

* **`rqDomPrio_of_schedA`** (copy of `par/a64-p3-lift2b` `Stage3RqDomPrioA`), **`finHookReplyKA`**,
  **`finHookReplySvA`**, **`ntfnFin_schedValidA`**, **`emptySlot_tkeepA`**, **`finHookIrqSvA`**.

Named premises: the hooks' own, and [P] `DelArchA`'s `clockFr` / `clockK`. New module.
-/
import Fl4ProofsA64.P3.Stage3DelSvIpcA
import Fl4ProofsA64.P3.Stage3RqDomPrioA
import Fl4ProofsA64.P3.Stage3SigSchedValidA
import Fl4ProofsA64.P3.ReplyHookA
import Fl4ProofsA64.P3.DelIrqHookA
import Fl4ProofsA64.P3.Stage3VsZeroA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section


/-! ## Time facts of the Reply arm (integration round 2)

`TmA` carries entry's `CurKeepA`, whose `tcb` field (a release-queue TCB bound to the current SC was bound to it) is
not stateless for `reply_remove`: its donation binds the caller anew. The caller is `BlockedOnReply`, hence not in the
release queue (`RlsRunA`), and the release queue only shrinks (`CurKeepA.rls`), so the arm keeps `TmA` from any state
with `RlsRunA` (`NdTmRA`). -/

/-- `NdTmA` from the states where `t` is not in the release queue. -/
def NdTmXA {α : Type} (t : ObjRef) (m : NonDet (State Unit) α) : Prop :=
  ∀ σ r, t ∉ σ.releaseQueue → r ∈ (m σ).1 → TmA σ r.2

/-- `NdTmA` from the states with `RlsRunA`. -/
def NdTmRA {α : Type} (m : NonDet (State Unit) α) : Prop := ∀ σ r, RlsRunA σ → r ∈ (m σ).1 → TmA σ r.2

section
variable {α β : Type} {t : ObjRef} {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β}

theorem NdTmA.toX (h : NdTmA m) : NdTmXA t m := fun σ r _ hr => h σ r hr

theorem NdTmA.toR (h : NdTmA m) : NdTmRA m := fun σ r _ hr => h σ r hr

theorem NdTmXA.bind (hm : NdTmXA t m) (hf : ∀ a, NdTmXA t (f a)) : NdTmXA t (m >>= f) := fun σ r ht hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have T1 := hm σ x ht hx
  exact tmA_trans T1 (hf x.1 x.2 r (fun h => ht (T1.2.2.2.rls t h)) hr)

theorem NdTmXA.when {P : Prop} {inst : Decidable P} {m : NonDet (State Unit) Unit} (h : NdTmXA t m) :
    NdTmXA t (NonDet.when P m) := by
  unfold NonDet.when; split
  · exact h
  · exact (NdTmA.npure _).toX

theorem NdTmRA.bindEq (hm : PresR (@Eq (State Unit)) m) (hf : ∀ a, NdTmRA (f a)) : NdTmRA (m >>= f) :=
  fun σ r hR hr => by
    obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
    have e : σ = x.2 := hm σ x hx
    have T := hf x.1 x.2 r (e ▸ hR) hr
    rw [← e] at T
    exact T

theorem NdTmRA.bindT (hm : NdTmRA m) (hf : ∀ a, NdTmA (f a)) : NdTmRA (m >>= f) := fun σ r hR hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  exact tmA_trans (hm σ x hR hx) (hf x.1 x.2 r hr)

theorem NdTmRA.when {P : Prop} {inst : Decidable P} {m : NonDet (State Unit) Unit} (h : NdTmRA m) :
    NdTmRA (NonDet.when P m) := by
  unfold NonDet.when; split
  · exact h
  · exact (NdTmA.npure _).toR

theorem NdTmRA.unless {P : Prop} {inst : Decidable P} {m : NonDet (State Unit) Unit} (h : NdTmRA m) :
    NdTmRA (NonDet.unless P m) := by
  unfold NonDet.unless; split
  · exact (NdTmA.npure _).toR
  · exact h

end

/-- The SC binding write of `t` itself, from a state where `t` is not in the release queue. -/
theorem threadSetSc_tmXA (t : ObjRef) (v : Option ObjRef) :
    NdTmXA t (setTcbObjRef (Z := Unit) tcbSchedContextUpdate t v) := fun σ r ht hr => by
  obtain ⟨x, hx, e⟩ := threadSet_memA _ t hr
  rw [e]
  refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, fun _ h => h, fun y k h a => ?_, fun p x1 h e' hp => ?_⟩⟩
  · dsimp only at h
    by_cases e : σ.curSc = t
    · rw [e, Function.update_self] at h; cases h
    · rw [Function.update_of_ne e] at h; exact ⟨y, k, h, a, rfl⟩
  · dsimp only at h hp
    by_cases ep : p = t
    · subst ep; exact absurd hp ht
    · rw [Function.update_of_ne ep] at h; exact ⟨x1, h, e'⟩

set_option maxHeartbeats 1600000 in
theorem replyRemove_tmXA (t r : ObjRef) : NdTmXA t (replyRemove (Z := Unit) t r) := by
  unfold replyRemove schedContextDonate replyUnlinkSc getScObjRef testReschedule
  repeat' first
    | exact threadSetSc_tmXA _ _
    | with_reducible refine NdTmXA.bind ?_ (fun _ => ?_)
    | with_reducible refine NdTmXA.when ?_
    | split
    | exact NdTmA.toX (by repeat' tmstep)

set_option maxHeartbeats 1600000 in
theorem cancelIpc_tmA (t : ObjRef) : NdTmA (cancelIpc (Z := Unit) t) := by
  repeat' first | exact ifCondRefillUnblockCheck_tmA _ _ _ (by simp) | tmstep

private theorem getThreadState_memLA {σ σ1 : State Unit} {t : ObjRef} {s0 : ThreadState}
    (h : (s0, σ1) ∈ (getThreadState (Z := Unit) t σ).1) :
    σ1 = σ ∧ ∃ y, σ.kheap t = some (.tcb y) ∧ y.tcbState = s0 := by
  unfold getThreadState threadGet at h
  obtain ⟨x, hx, h2⟩ := mem_bindA.1 h
  change x ∈ (NonDet.assertOpt (getTcb t σ) σ).1 at hx
  cases hg : getTcb t σ with
  | none => rw [hg] at hx; exact absurd hx (Set.notMem_empty _)
  | some tcb =>
    rw [hg] at hx
    obtain rfl : x = (tcb, σ) := hx
    have e : (s0, σ1) = (tcb.tcbState, σ) := h2
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact ⟨e2, tcb, getTcb_kheapA hg, e1.symm⟩

theorem replyArm_tmRA (r : ObjRef) (final : Bool) : NdTmRA (NonDet.when final (do
    let tptr ← getReplyTcb (Z := Unit) r
    match tptr with
    | none => return ()
    | some tp => do
      let state ← getThreadState tp
      match state with
      | .blockedOnReply r => replyRemove tp r
      | _ => cancelIpc tp)) := by
  refine NdTmRA.when (NdTmRA.bindEq (by unfold getReplyTcb NonDet.liftM; exact PresR.bind (getReply_eqPres r) fun _ => PresR.pure _)
    fun tptr => ?_)
  cases tptr with
  | none => exact (NdTmA.pure _).toR
  | some tp =>
    intro σ x hR hx
    obtain ⟨⟨st0, σ2⟩, h2, hx⟩ := mem_bindA.1 hx
    obtain ⟨e2, y, hy, hys⟩ := getThreadState_memLA h2
    subst e2
    cases st0 with
    | blockedOnReply r' =>
      exact replyRemove_tmXA tp r' _ x (fun hm => by
        obtain ⟨z, hz, hrun⟩ := hR tp hm
        rw [hy] at hz; cases hz; rw [hys] at hrun; cases hrun) hx
    | _ => exact cancelIpc_tmA tp _ x hx

theorem fl4FinaliseCap_reply_tmRA (r : ObjRef) (rt : CapRights) (d : Bool) (cap : Cap)
    (h : cap = .replyCap r rt) : NdTmRA (fl4FinaliseCap (Z := Unit) cap d) := by
  subst h
  rw [fl4FinaliseCap_plainA (by intro h; exact h)]
  unfold finaliseCap
  exact NdTmRA.bindT (replyArm_tmRA r d) fun _ => NdTmA.npure _

set_option maxHeartbeats 1600000 in
theorem fastFinalise_tmA (c : Cap) (d : Bool) (hc : ∀ r rt, c ≠ .replyCap r rt) :
    NdTmA (fastFinalise (Z := Unit) c d) := by
  cases c <;> unfold fastFinalise <;> try exact NdTmA.fail
  case nullCap => exact NdTmA.npure _
  case replyCap r rt => exact absurd rfl (hc r rt)
  case endpointCap r b rt =>
    refine NdTmA.when ?_
    unfold cancelAllIpc removeAndRestartEpQueuedThread restartThreadIfNoFault possibleSwitchTo
    repeat' first | exact ifCondRefillUnblockCheck_tmA _ _ _ (by simp) | tmstep
  case notificationCap r b rt =>
    refine NdTmA.when ?_
    unfold schedContextMaybeUnbindNtfn unbindMaybeNotification doUnbindNtfnSc cancelAllSignals
      removeAndRestartNtfnQueuedThread possibleSwitchTo getNtfnObjRef
    repeat' first | exact ifCondRefillUnblockCheck_tmA _ _ _ (by simp) | tmstep

/-- (Task 0 merge) A heap write of a non-TCB, non-SC object keeps the time facts. -/
theorem nsW_tmA {σ : State Unit} {p : ObjRef} {o : KernelObject} (ht : ∀ x, o ≠ .tcb x)
    (hs : ∀ y n, o ≠ .schedContext y n) :
    TmA σ { σ with kheap := Function.update σ.kheap p (some o) } := by
  refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, fun _ h => h, fun y k h a => ?_, fun t x1 h e _ => ?_⟩⟩
  · dsimp only at h
    by_cases e : σ.curSc = p
    · rw [e, Function.update_self] at h; exact absurd (Option.some.inj h) (hs y k)
    · rw [Function.update_of_ne e] at h; exact ⟨y, k, h, a, rfl⟩
  · dsimp only at h
    by_cases e' : t = p
    · subst e'; rw [Function.update_self] at h; exact absurd (Option.some.inj h) (ht x1)
    · rw [Function.update_of_ne e'] at h; exact ⟨x1, h, e⟩

theorem setCap_tmA (c : Cap) (sl : CslotPtr) : NdTmA (setCap (Z := Unit) c sl) := fun σ r hr => by
  obtain ⟨p, cref⟩ := sl
  obtain ⟨o, o', h1, h2, e⟩ := setCap_objA hr
  rw [e]
  cases o with
  | cnode sz cn =>
    simp only [setCapObjA] at h2
    split_ifs at h2
    cases h2
    exact nsW_tmA (fun x h => by cases h) (fun y n h => by cases h)
  | tcb t =>
    simp only [setCapObjA] at h2
    (repeat' split at h2) <;> cases h2 <;> exact tcbW_tmA h1 (fun _ h => h)
  | _ => cases h2

theorem setCdt_tmA (c : Cdt) : NdTmA (setCdt (Z := Unit) c) := fun σ r hr => by
  unfold setCdt at hr
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  obtain rfl : y = (σ, σ) := hy
  obtain rfl : r = ((), _) := hr
  exact tmA_eqA rfl rfl rfl rfl rfl rfl rfl

theorem emptySlot_tmA (sl : CslotPtr) : NdTmA (emptySlot (Z := Unit) sl .nullCap) := by
  unfold emptySlot doExtendedOp setOriginal postCapDeletion
  tm
  all_goals first | exact setCap_tmA _ _ | exact setCdt_tmA _

private theorem getCap_eqPresLA (sl : CslotPtr) : PresR (@Eq (State Unit)) (getCap (Z := Unit) sl) := by
  obtain ⟨oref, cref⟩ := sl
  unfold getCap
  dsimp only
  refine PresR.bind (getObject_eqPres oref) (fun obj => ?_)
  eqpres

/-- (integration round 2) `deleting_irq_handler` from a state with `RlsRunA` (the IRQ slot's cap may, as far as the
spec knows, be a Reply cap). -/
theorem deletingIrqHandler_tmRA (irq : Irq) : NdTmRA (deletingIrqHandler (Z := Unit) irq) := by
  unfold deletingIrqHandler capDeleteOne
  refine NdTmRA.bindEq (by unfold getIrqSlot; exact PresR.gets _) fun slot => ?_
  refine NdTmRA.bindEq (getCap_eqPresLA slot) fun cap => NdTmRA.unless ?_
  refine NdTmRA.bindEq (by unfold isFinalCap; exact PresR.gets _) fun final => ?_
  by_cases hc : ∃ r rt, cap = .replyCap r rt
  · obtain ⟨r, rt, rfl⟩ := hc
    exact NdTmRA.bindT (by unfold fastFinalise; exact replyArm_tmRA r final) fun _ => emptySlot_tmA slot
  · exact NdTmA.toR (NdTmA.bind (fastFinalise_tmA cap final fun r rt h => hc ⟨r, rt, h⟩)
      fun _ => emptySlot_tmA _)

/-! ## `empty_slot` keeps `TKeepA` -/

theorem tcbRepl_tkeepA {σ : State Unit} {p : ObjRef} {x x' : Tcb} (hx : σ.kheap p = some (.tcb x))
    (hs : x'.tcbSchedContext = x.tcbSchedContext) (ht : x'.tcbState = x.tcbState) :
    TKeepA σ { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun q y' hq => ?_, fun q y hq => ?_, ⟨fun q y k hq => ?_, rfl⟩⟩
  · by_cases h : q = p
    · subst h
      dsimp only at hq
      rw [Function.update_self] at hq
      cases hq
      exact ⟨x, hx, hs, ht⟩
    · dsimp only at hq
      rw [Function.update_of_ne h] at hq
      exact ⟨y', hq, rfl, rfl⟩
  · by_cases h : q = p
    · subst h
      rw [hx] at hq
      cases hq
      exact ⟨x', Function.update_self .., hs⟩
    · exact ⟨y, by dsimp only; rw [Function.update_of_ne h]; exact hq, rfl⟩
  · have h : q ≠ p := fun h => by rw [h, hx] at hq; cases hq
    exact ⟨y, by dsimp only; rw [Function.update_of_ne h]; exact hq, rfl⟩

theorem setCap_tkeepA (cap : Cap) (sl : CslotPtr) : PresR TKeepA (setCap (Z := Unit) cap sl) := by
  intro σ r hr
  obtain ⟨p, cref⟩ := sl
  obtain ⟨o, o', h1, h2, e⟩ := setCap_objA hr
  rw [e]
  cases o with
  | cnode sz cn =>
    simp only [setCapObjA] at h2
    split_ifs at h2
    cases h2
    exact setNS_tkeep h1 ⟨(by intro x h; cases h), (by intro y n h; cases h)⟩
      ⟨(by intro x h; cases h), (by intro y n h; cases h)⟩
  | tcb t =>
    simp only [setCapObjA] at h2
    (repeat' split at h2) <;> cases h2 <;> exact tcbRepl_tkeepA h1 rfl rfl
  | _ => cases h2

theorem emptySlot_tkeepA (sl : CslotPtr) : PresR TKeepA (emptySlot (Z := Unit) sl .nullCap) := by
  intro σ r hr
  unfold emptySlot at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have ex : x.2 = σ := getCap_stateA sl σ x hx
  rw [ex] at hr
  have rest : PresR TKeepA (if x.1 = .nullCap then (pure () : SMonad Unit Unit) else do
      let slotP ← NonDet.gets fun s : State Unit => s.cdt sl
      let cdt ← NonDet.gets fun s : State Unit => s.cdt
      let parent ← pure (cdt sl)
      setCdt (Function.update (fun p => if cdt p = some sl then parent else cdt p) sl none)
      doExtendedOp (emptySlotExt sl slotP)
      setOriginal sl false
      setCap .nullCap sl
      postCapDeletion .nullCap) := by
    split
    · exact PresR.pure _
    refine PresR.bind (PresR.gets _) fun _ => PresR.bind (PresR.gets _) fun _ => PresR.bind (PresR.pure _) fun _ => ?_
    refine PresR.bind (fun σ r hr => ?_) fun _ => PresR.bind (fun σ r hr => ?_) fun _ =>
      PresR.bind (fun σ r hr => ?_) fun _ => PresR.bind (setCap_tkeepA _ _) fun _ => ?_
    · unfold setCdt at hr
      obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
      obtain rfl : y = (σ, σ) := hy
      obtain rfl : r = ((), _) := hr
      exact PreO.refl (R := TKeepA) σ
    · unfold doExtendedOp at hr
      refine (?_ : PresR TKeepA (_ : SMonad Unit Unit)) σ r hr
      refine PresR.bind (fun σ r hr => ?_) fun _ => PresR.bind (fun σ r hr => ?_) fun x => ?_
      · obtain rfl : r = (σ, σ) := hr
        exact PreO.refl (R := TKeepA) σ
      · have e : r.2 = σ := (PresR.selectF (R := @Eq (State Unit)) _ σ r hr).symm
        rw [e]
        exact PreO.refl (R := TKeepA) σ
      · obtain ⟨u, es⟩ := x
        intro σ r hr
        obtain rfl : r = ((), _) := hr
        exact PreO.refl (R := TKeepA) σ
    · unfold setOriginal at hr
      obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
      obtain rfl : y = (σ.isOriginalCap, σ) := hy
      obtain rfl : r = ((), _) := hr
      exact PreO.refl (R := TKeepA) σ
    · exact PresR.pure _
  exact rest σ r hr

/-! ## The notification argument -/

theorem ntfnFin_schedValidA {S : Type} {st : machine.Store S} [L : LawfulStore st] {N T : Set U64} {s : S}
    {σ : State Unit} {p : U64} (Rn : NtfnStateRel N T (L.mem s) σ) (hp : p ∈ N) (sv : SchedValidA σ) :
    ∀ y ∈ ((do schedContextMaybeUnbindNtfn (Z := Unit) (specPtr p)
               unbindMaybeNotification (specPtr p)
               cancelAllSignals (specPtr p) : SMonad Unit Unit) σ).1, SchedValidA y.2 := by
  intro y hy
  have hy' : y ∈ (((schedContextMaybeUnbindNtfn (Z := Unit) (specPtr p) >>= fun _ =>
      unbindMaybeNotification (specPtr p)) >>= fun _ => cancelAllSignals (specPtr p)) σ).1 := by
    obtain ⟨u, hu, hy⟩ := mem_bindA.1 hy
    obtain ⟨v, hv, hy⟩ := mem_bindA.1 hy
    exact mem_bindA.2 ⟨v, mem_bindA.2 ⟨u, hu, hv⟩, hy⟩
  obtain ⟨u, hu, hc3⟩ := mem_bindA.1 hy'
  obtain ⟨tk, ko⟩ := unbinds_nkA (specPtr p) σ u hu
  have sv2 : SchedValidA u.2 := ((FIA.ofValid sv).ofTKeep tk).toValid
  refine cancelAllSignals_schedValid (specPtr p) u.2 ⟨sv2, fun z q hz hq => ?_⟩ y hc3
  obtain ⟨z0, hz0, hobj⟩ := ko z hz
  obtain ⟨z', hz', rel⟩ := Rn.ntfn p hp
  have ez : z' = z0 := KernelObject.notification.inj (Option.some.inj (hz'.symm.trans hz0))
  rw [ez] at rel
  have ro := rel.obj
  rw [← hobj, hq] at ro
  obtain ⟨-, xs, -, rfl, hq', hall⟩ := ro
  refine BAs.ofTKeep (bas_of_codeA sv fun t ht x hx => ?_) tk
  obtain ⟨x', hx', R'⟩ := Rn.tcb t (hq'.mem t ht)
  obtain rfl : x' = x := KernelObject.tcb.inj (Option.some.inj (hx'.symm.trans hx))
  exact blocked_of_codeA R'.st (Or.inr (Or.inr (hall t ht).1))

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {κ : U64 → U64} {n : Nat} {ipa : U64} {Clock : A → MachineState → Prop} {s0 : S}

/-- **The Reply finaliser hook** in `FinHookKA` form. -/
theorem finHookReplyKA (s0 : S) (hA : P0.ArchTotal ar) (h1 : fl4A64Platform.numNodes = 1)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    FinHookKA st .reply ar Z.th OS fl4FinaliseCap
      (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa))))
      (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st J7R2tA)))
      (DelRdXA st ar Z H OS ipa Rv) (DelRzA st) := by
  intro s a σ G sl c ac f D W hsl hc hk hg hac hf
  obtain ⟨p, g, rfl⟩ : ∃ p g, c = .Reply p g := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, rfl⟩
  exact finHookReplyA s0 Rv hA h1 hCs hmb hmax htu D W hsl hc hg hac (hf trivial)

/-- **The Reply hook at `DelWTopA`**. -/
theorem finHookReplySvA (Da : DelArchA st ar AR Clock) (s0 : S) (hA : P0.ArchTotal ar)
    (h1 : fl4A64Platform.numNodes = 1)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    FinHookKA st .reply ar Z.th OS fl4FinaliseCap
      (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
      (DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0) (DelRdXA st ar Z H OS ipa Rv) (DelRzA st) := by
  have cap : ∀ (c : capability.Cap) (ac : Cap), finKindA c = some .reply → CapEqA c ac →
      ∃ p g, c = .Reply p g ∧ ac = absCapA c := by
    intro c ac hk hac
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, rfl, hac.symm⟩
  refine FinHookKA.topA (FinHookKA.timePA (finHookReplyKA s0 hA h1 Rv hCs hmb hmax htu) RlsRunA
    (fun s a σ G hW => by obtain ⟨-, ⟨Q, R, hw, Ac, Bf, stack, J, -⟩, -⟩ := hW; exact J.sinv.rlsRun) ?_ Da.clockFr ?_) ?_
  · intro c ac d σ x σ' hR hck hac hmem
    obtain ⟨p, g, rfl, rfl⟩ := cap c ac hck hac
    exact fl4FinaliseCap_reply_tmRA _ _ d _ rfl σ (x, σ') hR hmem
  · intro s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl
    exact FinHookKA.clockOfA (C := fun a => Clock a σ.machineState)
      (finHookReplyKA s0 hA h1 Rv hCs hmb hmax htu) s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl
  · intro s a σ G sl c ac D hW hsl hc hk hac d x σ' hd hmem
    obtain ⟨p, g, rfl, rfl⟩ := cap c ac hk hac
    obtain ⟨⟨-, ⟨⟨Q, R, hw, Ac, Bf, stack, J, -⟩, -⟩, sv⟩, -⟩ := hW
    have hH : H p = some .reply := (J.capTy _ (D.mem_slot hsl)).2.2.1 p g hc
    have hp : p ∈ Rp := J.ipcHeapCov.reply p hH
    simp only [absCapA] at hmem
    rw [fl4FinaliseCap_plainA (by intro h; exact h)] at hmem
    obtain ⟨y, hy, hr⟩ := mem_bindA.1 hmem
    have e : σ' = y.2 := congrArg Prod.snd (show (x, σ') = (_, y.2) from hr)
    rw [e]
    cases d
    · have ey : y = ((), σ) := hy
      rw [ey]; exact sv
    obtain ⟨t, ht, hy⟩ := mem_bindA.1 hy
    obtain ⟨xr, hkr, hrb⟩ := J.ep.reply p hp
    rw [getReplyTcb_eq hkr] at ht
    obtain rfl : t = (xr.replyTcb, σ) := ht
    dsimp only at hy
    by_cases h0 : L.mem s (Endp.rTcbA p) = 0#u64
    · rw [hrb, h0, optRef_zero] at hy
      have ey : y = ((), σ) := hy
      rw [ey]; exact sv
    rw [hrb, optRef_ne h0] at hy
    dsimp only at hy
    obtain ⟨ht', two⟩ := J.replyCallerA hH h0
    obtain ⟨xt, hkt, hxt⟩ := J.ep.tcb _ ht'
    obtain ⟨u, hu, hy⟩ := mem_bindA.1 hy
    rw [getThreadState_eq hkt] at hu
    obtain rfl : u = (xt.tcbState, σ) := hu
    dsimp only at hy
    have rq : RqDomPrio σ := rqDomPrio_of_schedA J.sr
    rcases two with hs | hs
    · obtain ⟨ro, es⟩ := tsCode_five (ts := xt.tcbState) (by
        rw [← hxt.st, hs]; unfold sched.TS_BLOCKED_ON_REPLY; rfl)
      rw [es] at hy
      exact replyRemove_schedValid _ _ σ ⟨sv, rq⟩ y hy
    · obtain ⟨e', ro, dd, es⟩ := tsCode_three (ts := xt.tcbState) (by
        rw [← hxt.st, hs]; unfold sched.TS_BLOCKED_ON_RECV; rfl)
      rw [es] at hy
      dsimp only at hy
      have uniq : ∀ z, σ.kheap (specPtr (L.mem s (Endp.rTcbA p))) = some (.tcb z) → z = xt := fun z hz =>
        KernelObject.tcb.inj (Option.some.inj (hz.symm.trans hkt))
      have blk : BAs ([L.mem s (Endp.rTcbA p)].map specPtr) σ := by
        refine bas_of_codeA sv fun t ht z hz => ?_
        obtain rfl := List.mem_singleton.1 ht
        rw [uniq z hz, es]
        rfl
      refine (cancelIpcRecv_fia (specPtr (L.mem s (Endp.rTcbA p))) σ σ
        ⟨FIA.ofValid sv, rq, ⟨KI.refl _ σ, blk⟩, fun z hz => ?_⟩ y hy).1.toValid
      exact ⟨e', ro, dd, by rw [uniq z hz, es]⟩

/-- **The IrqHandler hook at `DelWTopA`**. -/
theorem finHookIrqSvA (Da : DelArchA st ar AR Clock) (s0 : S)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop)
    (F : DelFootA st Z H.tcbs H.omega H.frame OS s0)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (h1 : fl4A64Platform.numNodes = 1) :
    FinHookKA st .irqHandler ar Z.th OS fl4FinaliseCap
      (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
      (DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0)
      (DelRdXA st ar Z H OS ipa (RvVcA st OS Rv)) (DelRzA st) := by
  have cap : ∀ (c : capability.Cap) (ac : Cap), finKindA c = some .irqHandler → CapEqA c ac →
      ∃ irq, c = .IrqHandler irq ∧ ac = absCapA c := by
    intro c ac hk hac
    cases c <;> simp [finKindA] at hk
    exact ⟨_, rfl, hac.symm⟩
  refine FinHookKA.topA (FinHookKA.timePA (finHookIrqA s0 Rv F hCs hmb hmax htu h1) RlsRunA
    (fun s a σ G hW => by obtain ⟨-, ⟨Q, R, hw, Ac, Bf, stack, J, -⟩, -⟩ := hW; exact J.sinv.rlsRun) ?_ Da.clockFr ?_) ?_
  · intro c ac d σ x σ' hR hck hac hmem
    obtain ⟨irq, rfl, rfl⟩ := cap c ac hck hac
    simp only [absCapA] at hmem
    rw [fl4FinaliseCap_plainA (by intro h; exact h)] at hmem
    have t : NdTmRA (finaliseCap (Z := Unit) (absCapA (.IrqHandler irq)) d) := by
      simp only [absCapA]
      unfold finaliseCap
      cases d <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (NdTmA.pure _).toR
      · exact NdTmRA.bindT (deletingIrqHandler_tmRA _) fun _ => NdTmA.pure _
    simp only [absCapA] at t
    exact t σ (x, σ') hR hmem
  · intro s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl
    exact FinHookKA.clockOfA (C := fun a => Clock a σ.machineState)
      (finHookIrqA s0 Rv F hCs hmb hmax htu h1) s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl
  · intro s a σ G sl c ac D hW hsl hc hk hac d x σ' hd hmem
    obtain ⟨irq, rfl, rfl⟩ := cap c ac hk hac
    obtain ⟨⟨-, ⟨⟨Q, R, hw, Ac, Bf, stack, J, -⟩, -⟩, sv⟩, -⟩ := hW
    simp only [absCapA] at hmem
    rw [fl4FinaliseCap_plainA (by intro h; exact h)] at hmem
    unfold finaliseCap at hmem
    dsimp only at hmem
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte] at hmem
      have ey : (x, σ') = ((Cap.nullCap, Cap.nullCap), σ) := hmem
      have e2 : σ' = σ := congrArg Prod.snd ey
      rw [e2]; exact sv
    simp only [↓reduceIte] at hmem
    obtain ⟨y, hy, hr⟩ := mem_bindA.1 hmem
    have e : σ' = y.2 := congrArg Prod.snd (show (x, σ') = (_, y.2) from hr)
    rw [e]
    have hOSx : cslotAddrA sl ∈ OS := D.mem_slot hsl
    have hwf : CapWfA (.IrqHandler irq) := hc ▸ D.wf hOSx
    have hi : irq.val < 5376 := hwf
    have irqRel : IrqRelA (L.mem s) (L.ksb s) σ := J.j.1.irq
    have place : PlaceA Z.th (L.ksb s) := J.j.1.place
    obtain ⟨hA, he, -⟩ := irqSlot_relatedA (st := st) irqRel place hi
    unfold deletingIrqHandler at hy
    obtain ⟨q, hq, hy⟩ := mem_bindA.1 hy
    obtain rfl : q = ((σ.interruptIrqNode (BitVec.ofNat 13 irq.val), []), σ) := hq
    dsimp only at hy
    generalize esl : ((σ.interruptIrqNode (BitVec.ofNat 13 irq.val), []) : CslotPtr) = isl at hA he hy
    obtain ⟨ac0, hg, hace⟩ := getCapOne_eqA (st := st) D.rel hA
    have hxO := D.mem_slot hA
    unfold capDeleteOne at hy
    obtain ⟨c0, hc0, hy⟩ := mem_bindA.1 hy
    rw [hg] at hc0
    obtain rfl : c0 = (ac0, σ) := hc0
    dsimp only at hy
    by_cases hnull : ac0 = .nullCap
    · have ey : y = ((), σ) := by
        simp only [NonDet.unless, hnull, not_true_eq_false, ↓reduceIte] at hy
        exact hy
      rw [ey]; exact sv
    have hy2 : y ∈ ((isFinalCap (Z := Unit) ac0 >>= fun final => fastFinalise ac0 final >>= fun _ =>
        emptySlot isl .nullCap) σ).1 := by
      simpa only [NonDet.unless, hnull, not_false_eq_true, ↓reduceIte] using hy
    obtain ⟨fin, hfin, hy3⟩ := mem_bindA.1 hy2
    have efin : fin.2 = σ := (PresR.gets (R := @Eq (State Unit)) _ σ fin hfin).symm
    rw [efin] at hy3
    obtain ⟨w, hw', hy4⟩ := mem_bindA.1 hy3
    have svw : SchedValidA w.2 := by
      have hirqc : IrqCapA ac0 := irqSlot_capA D.rel irqRel place J.sinv.irqN hi (by rw [esl]; exact hg)
      rcases hirqc with h | ⟨r, bd, rs, h⟩
      · exact absurd h hnull
      have eabs : absCapA (capA st s (cslotAddrA isl)) = .notificationCap r bd rs := by
        rcases hace.eq_or_pt with e | ⟨_, _, _, e⟩
        · rw [← e]; exact h
        · rw [h] at e; cases e
      obtain ⟨p, b0, b1, b2, hcp, er⟩ : ∃ p b0 b1 b2, capA st s (cslotAddrA isl) = .Notification p b0 b1 b2 ∧
          r = specPtr p := by
        generalize capA st s (cslotAddrA isl) = c at eabs ⊢
        cases c <;> simp [absCapA] at eabs
        exact ⟨_, _, _, _, rfl, eabs.1.symm⟩
      have hp : p ∈ N := J.ipcHeapCov.ntfn p ((J.capTy _ hxO).2.1 p b0 b1 b2 hcp)
      rw [h, er] at hw'
      unfold fastFinalise at hw'
      cases hf : fin.1
      · rw [hf] at hw'
        have ew : w = ((), σ) := hw'
        rw [ew]; exact sv
      · rw [hf] at hw'
        exact ntfnFin_schedValidA J.ntfn hp sv w hw'
    exact ((FIA.ofValid svw).ofTKeep (emptySlot_tkeepA _ _ _ hy4)).toValid

end

end

end Fl4ProofsA64.P3
