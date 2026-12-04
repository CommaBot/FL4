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
import Fl4ProofsA64.P3.Stage3SigSchedValidA
import Fl4ProofsA64.P3.ReplyHookA
import Fl4ProofsA64.P3.DelIrqHookA
import Fl4ProofsA64.P3.Stage3VsZeroA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section


/-- **`RqDomPrio` from the scheduler relation.** -/
theorem rqDomPrio_of_schedA {S : Type} {st : machine.Store S} [L : LawfulStore st] {Z : XSetsA} {m : McState}
    {κ : U64 → U64} {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) : RqDomPrio σ := by
  intro f d p x hx hm
  by_cases hd : d = 0
  swap
  · rw [H.rest.rqDom d p hd] at hm
    simp at hm
  subst hd
  have hp8 : p.toNat < 256 := p.isLt
  obtain ⟨pw, hpw⟩ : ∃ pw : U64, pw.val = p.toNat :=
    ⟨⟨BitVec.ofNat 64 p.toNat⟩, by
      show (BitVec.ofNat 64 p.toNat).toNat = p.toNat
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)⟩
  have hlt : pw.val < 256 := by omega
  have e8 : BitVec.ofNat 8 pw.val = p := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hpw]
    exact Nat.mod_eq_of_lt hp8
  have hq := H.rest.rq pw hlt
  rw [e8] at hq
  rw [hq] at hm
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm
  have htT : t ∈ Z.T := ((H.core.ready (L.cpu s) H.sch.cpuCs).1.rel pw hlt).mem t ht
  have hinq : L.mem s (prioA t) = pw := (H.core.inQ (L.cpu s) H.sch.cpuCs pw hlt t ht).2
  obtain ⟨y, hy, hd0, -, hpr⟩ := H.rest.prio t htT
  rw [hy] at hx
  obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
  refine ⟨hd0.symm, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [← hpw, ← hinq]
  exact hpr

/-! ## The time facts -/

theorem replyArm_tmA (r : ObjRef) (final : Bool) : NdTmA (NonDet.when final (do
    let tptr ← getReplyTcb (Z := Unit) r
    match tptr with
    | none => return ()
    | some tp => do
      let state ← getThreadState tp
      match state with
      | .blockedOnReply r => replyRemove tp r
      | _ => cancelIpc tp)) := by
  unfold getReplyTcb replyRemove schedContextDonate replyUnlinkSc getScObjRef testReschedule
  tm
  all_goals first | exact refillHeadOverlappingLoop_tmA _ | skip

theorem fl4FinaliseCap_reply_tmA (r : ObjRef) (rt : CapRights) (d : Bool) (cap : Cap)
    (h : cap = .replyCap r rt) : NdTmA (fl4FinaliseCap (Z := Unit) cap d) := by
  subst h
  rw [fl4FinaliseCap_plainA (by intro h; exact h)]
  unfold finaliseCap
  exact NdTmA.bind (replyArm_tmA r d) fun _ => NdTmA.npure _

theorem fastFinalise_tmA (c : Cap) (d : Bool) : NdTmA (fastFinalise (Z := Unit) c d) := by
  cases c <;> unfold fastFinalise <;> try exact NdTmA.fail
  case nullCap => exact NdTmA.npure _
  case replyCap r rt => exact replyArm_tmA r d
  case endpointCap r b rt =>
    refine NdTmA.when ?_
    unfold cancelAllIpc removeAndRestartEpQueuedThread restartThreadIfNoFault possibleSwitchTo
      ifSporadicCurScAssertRefillUnblockCheck ifCondRefillUnblockCheck refillUnblockCheck updateRefillHd isRoundRobin
    tm
    all_goals first | exact refillHeadOverlappingLoop_tmA _ | skip
  case notificationCap r b rt =>
    refine NdTmA.when ?_
    unfold schedContextMaybeUnbindNtfn unbindMaybeNotification doUnbindNtfnSc cancelAllSignals
      removeAndRestartNtfnQueuedThread possibleSwitchTo ifSporadicCurScAssertRefillUnblockCheck
      ifCondRefillUnblockCheck refillUnblockCheck updateRefillHd getNtfnObjRef isRoundRobin
    tm
    all_goals first | exact refillHeadOverlappingLoop_tmA _ | skip

theorem setCap_tmA (c : Cap) (sl : CslotPtr) : NdTmA (setCap (Z := Unit) c sl) := fun σ r hr => by
  obtain ⟨p, cref⟩ := sl
  obtain ⟨o, o', -, -, e⟩ := setCap_objA hr
  rw [e]; exact ⟨rfl, rfl, rfl⟩

theorem setCdt_tmA (c : Cdt) : NdTmA (setCdt (Z := Unit) c) := fun σ r hr => by
  unfold setCdt at hr
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  obtain rfl : y = (σ, σ) := hy
  obtain rfl : r = ((), _) := hr
  exact ⟨rfl, rfl, rfl⟩

theorem deletingIrqHandler_tmA (irq : Irq) : NdTmA (deletingIrqHandler (Z := Unit) irq) := by
  unfold deletingIrqHandler getIrqSlot capDeleteOne NonDet.unless emptySlot isFinalCap doExtendedOp setOriginal
    postCapDeletion
  tm
  all_goals first | exact fastFinalise_tmA _ _ | exact setCap_tmA _ _ | exact setCdt_tmA _ | skip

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
      (DelJWQA st s0 (DelXA6 st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa))))
      (DelJWQA st s0 (DelXA6 st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st J7R2tA)))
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
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
      (DelWxTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0) (DelRdXA st ar Z H OS ipa Rv) (DelRzA st) := by
  have cap : ∀ (c : capability.Cap) (ac : Cap), finKindA c = some .reply → CapEqA c ac →
      ∃ p g, c = .Reply p g ∧ ac = absCapA c := by
    intro c ac hk hac
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, rfl, hac.symm⟩
  refine FinHookKA.topA (FinHookKA.timeA (finHookReplyKA s0 hA h1 Rv hCs hmb hmax htu) ?_ Da.clockFr ?_) ?_
  · intro c ac d σ x σ' hck hac hmem
    obtain ⟨p, g, rfl, rfl⟩ := cap c ac hck hac
    exact fl4FinaliseCap_reply_tmA _ _ d _ rfl σ (x, σ') hmem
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
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
      (DelWxTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0)
      (DelRdXA st ar Z H OS ipa (RvVcA st OS Rv)) (DelRzA st) := by
  have cap : ∀ (c : capability.Cap) (ac : Cap), finKindA c = some .irqHandler → CapEqA c ac →
      ∃ irq, c = .IrqHandler irq ∧ ac = absCapA c := by
    intro c ac hk hac
    cases c <;> simp [finKindA] at hk
    exact ⟨_, rfl, hac.symm⟩
  refine FinHookKA.topA (FinHookKA.timeA (finHookIrqA s0 Rv F hCs hmb hmax htu h1) ?_ Da.clockFr ?_) ?_
  · intro c ac d σ x σ' hck hac hmem
    obtain ⟨irq, rfl, rfl⟩ := cap c ac hck hac
    simp only [absCapA] at hmem
    rw [fl4FinaliseCap_plainA (by intro h; exact h)] at hmem
    have t : NdTmA (finaliseCap (Z := Unit) (absCapA (.IrqHandler irq)) d) := by
      simp only [absCapA]
      unfold finaliseCap
      cases d <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact NdTmA.pure _
      · exact NdTmA.bind (deletingIrqHandler_tmA _) fun _ => NdTmA.pure _
    simp only [absCapA] at t
    exact t σ (x, σ') hmem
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
