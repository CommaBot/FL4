/-
P4 (DESIGN.md §9), confidentiality **C4 decode, scheduling contexts** (`decodeSchedContextInvocation`, `decodeSchedControlInvocationFlags`): `NdSimE`.

`decodeSchedControlInvocationFlags` reads no state (arguments and the extra caps). The scheduling-context decoders read the context
(`getSchedContext`, `scTcb`, `scNtfn`, its refill head and the clock: `readScReleased`), the TCB or notification of the cap passed (thread state,
`tcbSchedContext`, the notification's context), and for `yieldTo` the TCB bound to the context and the current thread's priority / `yieldTo`.
All are equal in two `ReadsEquiv` states when the object is readable: **named premises** (`ScDecRd`, [P]; the caller derives them from `PasRefined`):

* `sc`: the context named by the invoked cap is readable (a context cap confers `control`, `controlRead`);
* `cap`: the thread / notification objects of the extra caps are readable (a thread cap confers `control`; a **notification cap with only the
  `Send` right does not confer read**: the decoder does read the notification's context, so this clause is a real premise for that arm);
* `bound`: the thread bound to a readable context is readable (`R4` schedBind covers the other direction; this one is not in the policy);
* `cur`: the current thread is readable (it is the invoker, owned).

No other premises. No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfDecodeBase

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

/-! ### Leaves: heap reads of readable objects -/

theorem threadGet_sim {α : Type} {f : Tcb → α} {s s' : State Unit} {t : ObjRef} (h : s.kheap t = s'.kheap t) :
    NdSim (threadGet f t : SMonad Unit α) s s' := by
  unfold threadGet
  refine NdSim.bind (NdSim.getsThe (f := getTcb t) ?_) (fun tcb _ => NdSim.pure _ s s')
  unfold getTcb readObject; rw [h]

theorem getSchedContext_sim {s s' : State Unit} {p : ObjRef} (h : s.kheap p = s'.kheap p) :
    NdSim (getSchedContext p : SMonad Unit SchedContext) s s' := by
  unfold getSchedContext
  refine NdSim.bind (NdSim.ofGetObject p h) (fun kobj _ => ?_)
  cases kobj <;> first | exact NdSim.pure _ s s' | exact NdSim.fail s s'

theorem getScObjRef_sim {f : SchedContext → Option ObjRef} {s s' : State Unit} {p : ObjRef} (h : s.kheap p = s'.kheap p) :
    NdSim (getScObjRef f p : SMonad Unit (Option ObjRef)) s s' :=
  NdSim.bind (getSchedContext_sim h) (fun _ _ => NdSim.pure _ s s')

theorem getNtfnObjRef_sim {f : Notification → Option ObjRef} {s s' : State Unit} {p : ObjRef} (h : s.kheap p = s'.kheap p) :
    NdSim (getNtfnObjRef f p : SMonad Unit (Option ObjRef)) s s' := by
  unfold getNtfnObjRef getSkObjRef getSimpleKo
  refine NdSim.bind (NdSim.bind (NdSim.ofGetObject p h) (fun kobj _ => NdSim.bind (NdSim.assert _ s s') (fun _ _ => ?_)))
    (fun _ _ => NdSim.pure _ s s')
  split <;> first | exact NdSim.pure _ s s' | exact NdSim.fail s s'

/-- `readScReleased` is a function of the context's object and the clock (`relF`). -/
def relF : Option KernelObject → Time → Option Bool
  | some (.schedContext sc _), ct => if scActive sc then (if sc.scRefills = [] then none else some (refillReady ct (refillHd sc))) else some false
  | _, _ => none

theorem readScReleased_eq (p : ObjRef) (t : State Unit) : readScReleased p t = relF (t.kheap p) t.curTime := by
  unfold readScReleased readScActive readScRefillReady readRefillHead readSchedContext readObject
  cases hk : t.kheap p with
  | none => simp [relF, hk, bind, ReaderT.bind, Option.bind, Lookup.ofail, Lookup.oreturn, Lookup.oassert, Lookup.asks, pure, ReaderT.pure]
  | some ko =>
    cases ko <;> simp [relF, hk, bind, ReaderT.bind, Option.bind, Lookup.ofail, Lookup.oreturn, Lookup.oassert, Lookup.asks, pure, ReaderT.pure]
    rename_i sc n
    by_cases h : scActive sc = true <;> by_cases h2 : sc.scRefills = [] <;>
      simp [h, h2, hk, ReaderT.bind, bind, Option.bind, Lookup.oreturn, Lookup.ofail, Lookup.asks, pure, ReaderT.pure]

theorem getScReleased_sim {s s' : State Unit} {p : ObjRef} (hk : s.kheap p = s'.kheap p) (hct : s.curTime = s'.curTime) :
    NdSim (getScReleased p : SMonad Unit Bool) s s' := by
  unfold getScReleased
  refine NdSim.getsThe ?_
  rw [readScReleased_eq, readScReleased_eq, hk, hct]

/-- The readable objects a scheduling-context decoder reads (module docstring). -/
structure ScDecRd (aag : PASA L) (s : State Unit) (scPtr : ObjRef) (excaps : List Cap) : Prop where
  sc : aag.canRead scPtr
  cap : ∀ c ∈ excaps, (∀ t, c = .threadCap t → aag.canRead t) ∧ (∀ n b r, c = .notificationCap n b r → aag.canRead n)
  bound : ∀ sc' n t, s.kheap scPtr = some (.schedContext sc' n) → sc'.scTcb = some t → aag.canRead t
  cur : aag.canRead s.curThread

theorem ScDecRd.eq {aag : PASA L} {l : L} {s s' : State Unit} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    {scPtr : ObjRef} {ex : List Cap} (h : ScDecRd aag s scPtr ex) {x : ObjRef} (hx : aag.canRead x) : s.kheap x = s'.kheap x :=
  kheap_eq_of_obs hI hA (Or.inl hx)

theorem decodeSchedControlInvocationFlags_sim {s s' : State Unit} (label : Data) (args : List Data) (excaps : List Cap) :
    NdSimE (decodeSchedControlInvocationFlags label args excaps : SEMonad Unit SchedControlInvocation) s s' := by
  unfold decodeSchedControlInvocationFlags
  repeat' (first
    | exact NdSimE.returnOk _ s s'
    | exact NdSimE.throwError _ s s'
    | refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    | refine NdSimE.bind (NdSimE.whenE fun _ => ?_) (fun _ _ => ?_)
    | refine NdSimE.bind (NdSimE.unlessE fun _ => ?_) (fun _ _ => ?_)
    | refine NdSimE.bind (NdSimE.liftE (NdSim.assert _ s s')) (fun _ _ => ?_))

theorem the_head_mem {α : Type} [Nonempty α] {l : List α} (h : ¬ l.length = 0) : the l.head? ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => exact List.mem_cons_self

/-- The thread a context is bound to is readable (`ScDecRd.bound`), read off the result of `getScObjRef scTcb`. -/
theorem ScDecRd.scTcb {aag : PASA L} {s : State Unit} {scPtr : ObjRef} {ex : List Cap} (h : ScDecRd aag s scPtr ex)
    {a : Option ObjRef} (hm : (Except.ok a, s) ∈ ((NonDetE.liftE (getScObjRef SchedContext.scTcb scPtr) : SEMonad Unit (Option ObjRef)) s).1)
    (hne : ¬ a = none) : aag.canRead (the a) := by
  obtain ⟨a', s2, ha, e2⟩ := liftE_mem hm
  obtain ⟨sc', n, hk, e⟩ := getScObjRef_memC ha
  have e3 : a = a' := Except.ok.inj (Prod.mk.inj e2).1
  have e4 : a' = sc'.scTcb := (Prod.mk.inj e).1
  subst e3
  cases hb : a with
  | none => exact absurd hb hne
  | some t => rw [e4] at hb; exact h.bound sc' n t hk hb

theorem liftE_gets_mem {α : Type} {f : State Unit → α} {a : α} {s : State Unit}
    (h : (Except.ok a, s) ∈ ((NonDetE.liftE (NonDet.gets f : SMonad Unit α) : SEMonad Unit α) s).1) : a = f s := by
  obtain ⟨a', s2, ha, e2⟩ := liftE_mem h
  have e3 : a = a' := Except.ok.inj (Prod.mk.inj e2).1
  have e4 : (a', s2) = (f s, s) := ha
  rw [e3]; exact (Prod.mk.inj e4).1

theorem decodeSchedContextBind_sim (aag : PASA L) (l : L) {s s' : State Unit} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    {scPtr : ObjRef} {excaps : List Cap} (hr : ScDecRd aag s scPtr excaps) :
    NdSimE (decodeSchedContextBind scPtr excaps : SEMonad Unit SchedContextInvocation) s s' := by
  unfold decodeSchedContextBind
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm => ?_)
  have hl := (whenE_throw_ok hm).1
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun cap hcap => ?_)
  have hce : cap = the excaps.head? := Except.ok.inj (Prod.mk.inj (returnOkE_mem hcap)).1
  have hcm : cap ∈ excaps := hce ▸ the_head_mem hl
  obtain ⟨hth, hnt⟩ := hr.cap cap hcm
  refine NdSimE.bind (NdSimE.liftE (getSchedContext_sim (hr.eq hI hA hr.sc))) (fun sc _ => ?_)
  dsimp only
  cases cap
  case threadCap tcbPtr =>
    have ht := hr.eq hI hA (hth tcbPtr rfl)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.liftE (threadGet_sim ht)) (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.liftE (threadGet_sim ht)) (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.liftE (getScReleased_sim (hr.eq hI hA hr.sc) hI.curTime)) (fun _ _ => ?_)
    exact NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => NdSimE.returnOk _ s s')
  case notificationCap ntfnPtr b r =>
    have hn := hr.eq hI hA (hnt ntfnPtr b r rfl)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.liftE (getNtfnObjRef_sim hn)) (fun _ _ => ?_)
    exact NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => NdSimE.returnOk _ s s')
  all_goals exact NdSimE.bind (NdSimE.throwError _ s s') (fun _ _ => NdSimE.returnOk _ s s')

theorem decodeSchedContextUnbindObject_sim (aag : PASA L) (l : L) {s s' : State Unit} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    {scPtr : ObjRef} {excaps : List Cap} (hr : ScDecRd aag s scPtr excaps) :
    NdSimE (decodeSchedContextUnbindObject scPtr excaps : SEMonad Unit SchedContextInvocation) s s' := by
  unfold decodeSchedContextUnbindObject
  have hsc := hr.eq hI hA hr.sc
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun cap _ => ?_)
  dsimp only
  cases cap
  case threadCap tcbPtr =>
    refine NdSimE.bind (NdSimE.liftE (getScObjRef_sim hsc)) (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.liftE (NdSim.gets hI.curThread)) (fun _ _ => ?_)
    exact NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => NdSimE.returnOk _ s s')
  case notificationCap ntfnPtr b r =>
    refine NdSimE.bind (NdSimE.liftE (getScObjRef_sim hsc)) (fun _ _ => ?_)
    exact NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => NdSimE.returnOk _ s s')
  all_goals exact NdSimE.bind (NdSimE.throwError _ s s') (fun _ _ => NdSimE.returnOk _ s s')

theorem decodeSchedContextYieldTo_sim (aag : PASA L) (l : L) {s s' : State Unit} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    {scPtr : ObjRef} {excaps : List Cap} (hr : ScDecRd aag s scPtr excaps) :
    NdSimE (decodeSchedContextYieldTo scPtr : SEMonad Unit SchedContextInvocation) s s' := by
  unfold decodeSchedContextYieldTo
  have hsc := hr.eq hI hA hr.sc
  refine NdSimE.bind (NdSimE.liftE (getScObjRef_sim hsc)) (fun scTcbOpt hm1 => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm2 => ?_)
  have hne := (whenE_throw_ok hm2).1
  have hrt := hr.eq hI hA (hr.scTcb hm1 hne)
  refine NdSimE.bind (NdSimE.liftE (NdSim.gets hI.curThread)) (fun ct hct => ?_)
  have hca : ct = s.curThread := liftE_gets_mem hct
  have hcur := hr.eq hI hA hr.cur
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.liftE (threadGet_sim hrt)) (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.liftE (threadGet_sim (hca ▸ hcur))) (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.liftE (threadGet_sim (hca ▸ hcur))) (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  exact NdSimE.returnOk _ s s'

theorem decodeSchedContextInvocation_sim (aag : PASA L) (l : L) {s s' : State Unit} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    {scPtr : ObjRef} {excaps : List Cap} (hr : ScDecRd aag s scPtr excaps) (label : Data) :
    NdSimE (decodeSchedContextInvocation label scPtr excaps : SEMonad Unit SchedContextInvocation) s s' := by
  unfold decodeSchedContextInvocation
  split
  · exact NdSimE.returnOk _ s s'
  · exact decodeSchedContextBind_sim aag l hI hA hr
  · exact decodeSchedContextUnbindObject_sim aag l hI hA hr
  · refine NdSimE.bind (NdSimE.liftE (getSchedContext_sim (hr.eq hI hA hr.sc))) (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.liftE (NdSim.gets hI.curThread)) (fun _ _ => ?_)
    exact NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => NdSimE.returnOk _ s s')
  · exact decodeSchedContextYieldTo_sim aag l hI hA hr
  · exact NdSimE.throwError _ s s'

end

end Fl4ProofsA64.P4
