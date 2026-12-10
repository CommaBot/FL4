/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: the system-call witness, the worlds and the single steps**. The current thread does `NBSend` on a send cap to its
notification, held in a one-bit CNode: the time stamp, the budget, and the cap lookup. The two worlds differ only at the hidden thread `xwp_t2`. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitTopWorldX
import Fl4Proofs.P4.ConfWitSigX
import Fl4Proofs.P4.ConfTopBudgetX1
import Fl4Proofs.P3.EpXferSpec

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

/-! ### The worlds -/

def xwsy_cap : Cap := .notificationCap xwp_n1 0 {AllowSend}
def xwsy_cs : CnodeContents := fun ix => if ix.length = 1 then some (if ix = [false] then xwsy_cap else .nullCap) else none
def xwsy_sc : SchedContext := { xtw_sc with scRefillMax := 1 }
def xwsy_tcb : Tcb := { xww_tcb xwp_loD xwp_n1 xwp_s1 0 with tcbCtable := .cnodeCap xws_cn 1 [] }
def xwsy_objs (b : Bool) : List (ObjRef × KernelObject) :=
  (xwp_t1, .tcb xwsy_tcb) :: (xws_cn, .cnode 1 xwsy_cs) :: (xwp_s1, .schedContext xwsy_sc 0) :: xaw_objs 0 b
def xwsy_st (b : Bool) : State DetExt :=
  let σ : State DetExt := xww_state (xwsy_objs b)
  { σ with machineState := { σ.machineState with irqMasks := fun _ => true },
           curTime := gctCur σ.machineState.timeState σ.machineState.lastMachineTime, domainTime := -1 }

theorem xwsy_ok (b : Bool) {p : ObjRef} {ko : KernelObject} (h : (xwsy_st b).kheap p = some ko) : xws_Ok p ko := by
  have m := xww_mem (show (xwsy_objs b).lookup p = some ko from h)
  have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwp_lo (by decide)
  have a2 : wAagSX.objAbs xwp_s1 = ExL.lo := xwp_lo (by decide)
  have a3 : wAagSX.objAbs xwp_n1 = ExL.lo := xwp_lo (by decide)
  have a4 : wAagSX.objAbs xws_cn = ExL.lo := xwp_lo (by decide)
  rcases List.mem_cons.mp m with e | m
  · cases e
    exact ⟨xws_t1Ok.1, fun i c e => xws_t1Ok.2 i c e⟩
  rcases List.mem_cons.mp m with e | m
  · cases e
    refine ⟨trivial, fun i c e => ?_⟩
    have : c = xwsy_cap ∨ c = .nullCap := by
      simp only [capOf, xwsy_cs] at e
      split_ifs at e <;> simp_all
    rcases this with rfl | rfl
    · constructor <;> simp [xwsy_cap, objRefsAc, objRefs, untypedRange, capIrqsControlled, a3, a4]
    · exact xws_null _
  rcases List.mem_cons.mp m with e | m
  · cases e
    exact xws_cleanOk (by simp [xww_ObjL, xww_Clean, xwsy_sc, xtw_sc, xww_sc, defaultSchedContext, a1, a2])
  exact xws_cleanOk (xaw_ok 0 b _ m)

theorem xwsy_refined (b : Bool) : PasRefined wAagSX (xwsy_st b) := xws_refined (fun _ _ h => xwsy_ok b h) rfl rfl rfl

theorem xwsy_ne2 (p : ObjRef) (h : p ≠ xwp_t2) : (xwsy_st false).kheap p = (xwsy_st true).kheap p := by
  show (xwsy_objs false).lookup p = (xwsy_objs true).lookup p
  unfold xwsy_objs
  simp only [List.lookup_cons, xaw_lookup 0 0 false true p h]

theorem xwsy_k1 (b : Bool) : (xwsy_st b).kheap xwp_t1 = some (.tcb xwsy_tcb) := by
  show (xwsy_objs b).lookup xwp_t1 = _
  simp [xwsy_objs]
theorem xwsy_kc (b : Bool) : (xwsy_st b).kheap xws_cn = some (.cnode 1 xwsy_cs) := by
  have e : (xws_cn == xwp_t1) = false := by decide
  show (xwsy_objs b).lookup xws_cn = _
  simp [xwsy_objs, List.lookup_cons, e]
theorem xwsy_ks (b : Bool) : (xwsy_st b).kheap xwp_s1 = some (.schedContext xwsy_sc 0) := by
  have e : (xwp_s1 == xwp_t1) = false ∧ (xwp_s1 == xws_cn) = false := by decide
  show (xwsy_objs b).lookup xwp_s1 = _
  simp [xwsy_objs, List.lookup_cons, e.1, e.2]
theorem xwsy_kn (b : Bool) : (xwsy_st b).kheap xwp_n1 = some (.notification (xww_ntfn xwp_t1)) := by
  have e : (xwp_n1 == xwp_t1) = false ∧ (xwp_n1 == xws_cn) = false ∧ (xwp_n1 == xwp_s1) = false := by decide
  show (xwsy_objs b).lookup xwp_n1 = _
  simp [xwsy_objs, xaw_objs, List.lookup_cons, e.1, e.2.1, e.2.2]
theorem xwsy_k2 (b : Bool) : (xwsy_st b).kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) := by
  have e : (xwp_t2 == xwp_t1) = false ∧ (xwp_t2 == xws_cn) = false ∧ (xwp_t2 == xwp_s1) = false := by decide
  have f : (xaw_objs 0 b).lookup xwp_t2 = some (.tcb (xaw_t2 0 b)) := by
    have := xaw_k2 0 b xwp_loD none
    simpa [xaw_st, xww_state] using this
  show (xwsy_objs b).lookup xwp_t2 = _
  simp only [xwsy_objs, List.lookup_cons, e.1, e.2.1, e.2.2, f]

theorem xwsy_states (P : ExL → Prop) (hP : ∀ l, P l → l = ExL.lo) : StatesEquivForLabelsX wAagSX P (xwsy_st false) (xwsy_st true) := by
  have ne : ∀ p, P (wAagSX.objAbs p) → p ≠ xwp_t2 := fun p hp e => by
    subst e
    have := hP _ hp
    rw [xwp_hi (p := xwp_t2) (by decide)] at this
    cases this
  exact
    { kheap := fun p hp => xwsy_ne2 p (ne p hp), machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩, cdt := fun _ _ => rfl,
      cdtList := fun _ _ => rfl, isOriginal := fun _ _ => rfl, irqStates := fun _ _ => rfl, irqNode := fun _ _ => rfl,
      x64Irq := fun _ _ => rfl, irqMasks := rfl, ioPorts := fun _ _ => rfl, readyQueues := fun _ _ => rfl,
      asids := fun _ _ _ => ⟨rfl, fun _ hp => (by cases hp)⟩, releaseQueue := rfl,
      fpu := fun x _ => by
        have e : ∀ b, ¬(xwsy_st b).archState.x64CurrentFpuOwner = some x := fun b h => by cases h
        unfold hwFpuOfX
        rw [if_neg (e false), if_neg (e true)] }

theorem xwsy_reads : ReadsEquivX wAagSX (xwsy_st false) (xwsy_st true) :=
  { states := fun d hd => xwsy_states _ (fun l e => by subst e; exact xwp_reads_lo hd), curThread := rfl, curDomain := rfl,
    schedulerAction := rfl, irqState := rfl, curTime := rfl, consumedTime := rfl, domainTime := rfl, domSched := rfl,
    curSc := fun _ => rfl, workUnits := rfl, timeState := rfl, lastMachineTime := rfl, releaseQueue := rfl,
    idleSc := rfl, x64Plat := rfl, x64NumIoapics := rfl, x64IoapicNirqs := rfl }
theorem xwsy_affects : AffectsEquivX wAagSX ExL.lo (xwsy_st false) (xwsy_st true) :=
  fun _ => xwsy_states _ (fun _ x => xwp_reads_lo x)

/-! ### Time and budget -/

def xwsy_e0 (b : Bool) : State DetExt := tsF (xwsy_st b)

theorem xwsy_ts (b : Bool) : (xwsy_e0 b).consumedTime = 0 ∧ (xwsy_e0 b).domainTime = -1 := by
  have c : gctCur (xwsy_st b).machineState.timeState (xwsy_st b).machineState.lastMachineTime - (xwsy_st b).curTime = 0 :=
    BitVec.sub_self _
  have c0 : (xwsy_st b).consumedTime = 0 := rfl
  have d : (xwsy_st b).domainTime = -1 := rfl
  refine ⟨?_, ?_⟩
  · show (xwsy_st b).consumedTime + (gctCur _ _ - (xwsy_st b).curTime) = 0
    rw [c, c0]; exact BitVec.add_zero _
  · show (if numDomains > 1 then (if _ + MIN_BUDGET ≥ (xwsy_st b).domainTime then 0 else (xwsy_st b).domainTime - _)
      else (xwsy_st b).domainTime) = -1
    rw [c, d]
    split_ifs with h1 h2
    · exact absurd h2 xtw_minb
    · exact BitVec.sub_zero _
    · rfl

theorem xwsy_suff (b : Bool) : readScRefillSufficient (xwsy_e0 b).curSc (xwsy_e0 b).consumedTime (xwsy_e0 b) = some true := by
  have e : (xwsy_e0 b).curSc = xwp_s1 := rfl
  have k : (xwsy_e0 b).kheap xwp_s1 = some (.schedContext xwsy_sc 0) := xwsy_ks b
  have m : MIN_BUDGET ≤ refillCapacity 0 { rTime := 0, rAmount := -1 } := by
    have h : ∀ k : BitVec 64, k ≤ (if (-1 : BitVec 64) < 0 then 0 else -1 - 0) := fun k => by
      rw [if_neg (by bv_omega)]; bv_omega
    exact h MIN_BUDGET
  rw [e, (xwsy_ts b).1]
  have r : xwsy_sc.scRefills = [{ rTime := 0, rAmount := -1 }] := rfl
  unfold readScRefillSufficient readRefillHead readSchedContext readObject
  simp [bind, ReaderT.bind, k, r, refillSufficient, refillHd, m, Lookup.oreturn, Lookup.ofail, Lookup.oassert]
  exact m

theorem xwsy_nexp (b : Bool) : isCurDomainExpired (xwsy_e0 b) = false := by
  unfold isCurDomainExpired
  rw [(xwsy_ts b).2]
  exact decide_eq_false (fun h => absurd h.2 (by show (-1 : BitVec 64) ≠ 0; decide))

/-! ### The invocation -/

theorem xwsy_okE {S ε α β : Type} {m : NonDetE S ε α} {s s' : S} {a : α} (h : m s = ({(Except.ok a, s')}, False))
    (f : α → NonDetE S ε β) : (m >>= f) s = f a s' := nd_bind_one h (ExceptT.bindCont f)

theorem xwsy_lift {S ε α : Type} {n : NonDet S α} {s s' : S} {a : α} (h : n s = ({(a, s')}, False)) :
    (NonDetE.liftE n : NonDetE S ε α) s = ({(Except.ok a, s')}, False) := by
  show (n >>= fun x => (pure (Except.ok x) : NonDet S (Except ε α))) s = _
  rw [nd_bind_one h]; rfl

def xwsy_tcbR : Tcb := { xwsy_tcb with tcbState := .restart }
def xwsy_nt : Notification := sigPend 0 (xww_ntfn xwp_t1)
def xwsy_s1 (b : Bool) : State DetExt := updK (xwsy_e0 b) xwp_t1 (.tcb xwsy_tcbR)
def xwsy_s2 (b : Bool) : State DetExt := updK (xwsy_s1 b) xwp_n1 (.notification xwsy_nt)
def xwsy_fin (b : Bool) : State DetExt := updK (xwsy_s2 b) xwp_t1 (.tcb xwsy_tcb)

theorem xwsy_sched {σ : State DetExt} {x : Tcb} (hk : σ.kheap xwp_t1 = some (.tcb x)) (hs : σ.kheap xwp_s1 = some (.schedContext xwsy_sc 0))
    (hr : runnable x.tcbState = true) (hsc : x.tcbSchedContext = some xwp_s1) (hq : σ.releaseQueue = []) : stsAct σ xwp_t1 = σ := by
  have h : schedulable xwp_t1 σ = true := by
    have a : tcbsOf σ xwp_t1 = some x := by
      show optMap σ.kheap Fl4Spec.tcbOf xwp_t1 = _
      unfold optMap; rw [hk]; rfl
    have st : optMapSome (tcbsOf σ) Tcb.tcbState xwp_t1 = some x.tcbState := by unfold optMapSome optMap; rw [a]
    have c : optMap (optMap (tcbsOf σ) Tcb.tcbSchedContext) (scsOf σ) xwp_t1 = some xwsy_sc := by
      have d : optMap (tcbsOf σ) Tcb.tcbSchedContext xwp_t1 = some xwp_s1 := by unfold optMap; rw [a]; exact hsc
      have e : scsOf σ xwp_s1 = some xwsy_sc := by
        show optMap σ.kheap Fl4Spec.scOf xwp_s1 = _
        unfold optMap; rw [hs]; rfl
      have om : ∀ (f : ObjRef → Option ObjRef) (g : ObjRef → Option SchedContext) (x y : ObjRef), f x = some y →
          optMap f g x = g y := fun f g x y h => by unfold optMap; rw [h]
      exact (om _ _ _ _ d).trans e
    unfold schedulable
    refine decide_eq_true ⟨?_, ?_, ?_⟩
    · unfold optPred; rw [st]; exact hr
    · unfold optPred; rw [c]; decide
    · rw [hq]; exact List.not_mem_nil
  unfold stsAct
  exact if_neg (fun c => c.2.2 h)

theorem xwsy_ne1 : xwp_s1 ≠ xwp_t1 ∧ xwp_n1 ≠ xwp_t1 ∧ xwp_t1 ≠ xwp_n1 ∧ xwp_s1 ≠ xwp_n1 := by decide

def xwsy_cref : CapRef := dataToCptr (0 : Data)
def xwsy_mi : MessageInfo := dataToMessageInfo (0 : Data)
def xwsy_slot : CslotPtr := (xws_cn, [false])

theorem xwsy_look (b : Bool) : (lookupCapAndSlot xwp_t1 xwsy_cref : LFMonad DetExt (Cap × CslotPtr)) (xwsy_e0 b)
    = ({(Except.ok (xwsy_cap, xwsy_slot), xwsy_e0 b)}, False) := by
  have ht : getTcb xwp_t1 (xwsy_e0 b) = some xwsy_tcb := by
    unfold getTcb readObject
    rw [show (xwsy_e0 b).kheap xwp_t1 = some (.tcb xwsy_tcb) from xwsy_k1 b]
  have cr : xwsy_cref = false :: List.replicate 63 false := by decide
  have wf : wellFormedCnodeN 1 xwsy_cs := by
    ext x
    simp only [dom, xwsy_cs, Set.mem_setOf_eq]
    split_ifs <;> simp_all
  have gc : (getCap xwsy_slot : SMonad DetExt Cap) (xwsy_e0 b) = ({(xwsy_cap, xwsy_e0 b)}, False) := by
    have hk : (xwsy_e0 b).kheap xws_cn = some (.cnode 1 xwsy_cs) := xwsy_kc b
    unfold getCap xwsy_slot
    dsimp only
    rw [nd_bind_one (getObject_eq hk)]
    dsimp only
    rw [nd_bind_one (show (NonDet.assert (wellFormedCnodeN 1 xwsy_cs) : SMonad DetExt Unit) (xwsy_e0 b) = ({((), xwsy_e0 b)}, False) by
      unfold NonDet.assert; simp [wf])]
    rw [nd_pure_bind']; rfl
  have slot : (lookupSlotForThread xwp_t1 xwsy_cref : LFMonad DetExt (CslotPtr × CapRef)) (xwsy_e0 b)
      = ({(Except.ok (xwsy_slot, List.replicate 63 false), xwsy_e0 b)}, False) := by
    unfold lookupSlotForThread
    rw [xwsy_okE (a := xwsy_tcb) (s' := xwsy_e0 b) (xwsy_lift (by
      show (NonDet.assertOpt (getTcb xwp_t1 (xwsy_e0 b)) : SMonad DetExt Tcb) (xwsy_e0 b) = _
      rw [ht]; rfl))]
    show (resolveAddressBits (.cnodeCap xws_cn 1 [], xwsy_cref) : LFMonad DetExt (CslotPtr × CapRef)) (xwsy_e0 b) = _
    rw [cr]
    unfold resolveAddressBits resolveAddressBits'
    simp [NonDetE.whenE, NonDetE.returnOk, List.replicate]
    rw [xwsy_okE (xwsy_lift (show (getCap (xws_cn, [false]) : SMonad DetExt Cap) (xwsy_e0 b) = ({(xwsy_cap, xwsy_e0 b)}, False) from gc)),
      if_neg (show ¬ isCnodeCap xwsy_cap = true by decide)]
    rfl
  unfold lookupCapAndSlot
  rw [xwsy_okE slot]
  dsimp only
  rw [xwsy_okE (xwsy_lift gc)]
  rfl

end

end Fl4Proofs.P4
