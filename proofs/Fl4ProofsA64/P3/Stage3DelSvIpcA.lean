/-
P3 (AArch64, delete hooks, contract §87): **the Endpoint and Notification hooks at `DelWTopA` / `DelWxTopA`**.

The waiting queue's threads are blocked in the spec by the record (`EpStateRel` / `NtfnStateRel`: queued TCBs carry
the blocked state words), so G1's `cancelAll{Ipc,Signals}_schedValid` apply through `BAs.ofBlockedV`. The
notification finaliser's two unbinds keep `TKeepA` and the notification's queue (`NKeepA`).

* **`bas_of_codeA`**, **`finSv_epA`**, **`finSv_ntfnA`**.
* **`fl4FinaliseCap_ep_tmA`**, **`fl4FinaliseCap_ntfn_tmA`** (the time facts).
* **`finHookEpSvA`**, **`finHookNtfnSvA`**.

Named premises: the hooks' own, and [P] `DelArchA`'s `clockFr`. New module.
-/
import Fl4ProofsA64.P3.Stage3DelSvLiftA
import Fl4ProofsA64.P3.DelThrTimeA
import Fl4ProofsA64.P3.DelEpHookA
import Fl4ProofsA64.P3.DelNtfnHookA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- Queued TCBs whose state word is a blocked code have active bound SCs. -/
theorem bas_of_codeA {σ : State Unit} (sv : SchedValidA σ) {xs : List U64}
    (h : ∀ t ∈ xs, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → BlockedTsA x.tcbState = true) :
    BAs (xs.map specPtr) σ := by
  refine BAs.ofBlockedV sv fun u hu x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
  exact h t ht x hx

theorem blocked_of_codeA {ts : ThreadState} {k : Nat} (h : k = tsCode ts) (hk : k = 3 ∨ k = 4 ∨ k = 6) :
    BlockedTsA ts = true := by
  subst h
  cases ts <;> simp [tsCode, BlockedTsA] at hk ⊢

/-- `TKeepA` with the notification at `n` keeping its queue. -/
def NKeepA (n : ObjRef) (σ σ' : State Unit) : Prop :=
  TKeepA σ σ' ∧ ∀ x', σ'.kheap n = some (.notification x') →
    ∃ x, σ.kheap n = some (.notification x) ∧ x'.ntfnObj = x.ntfnObj

instance (n : ObjRef) : PreO (NKeepA n) where
  refl σ := ⟨PreO.refl σ, fun x h => ⟨x, h, rfl⟩⟩
  trans h1 h2 := ⟨PreO.trans h1.1 h2.1, fun x'' h => by
    obtain ⟨x', e', a⟩ := h2.2 x'' h
    obtain ⟨x, e, b⟩ := h1.2 x' e'
    exact ⟨x, e, a.trans b⟩⟩

theorem setNtfnRef_nkA (n p : ObjRef) (f : Notification → Notification) (hf : ∀ x, (f x).ntfnObj = x.ntfnObj)
    {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ ((getSimpleKo (Z := Unit) KernelObject.notification p >>= fun x =>
      setSimpleKo KernelObject.notification p (f x)) σ).1) : NKeepA n σ r.2 := by
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  have t1 := getSimpleKo_tpres KernelObject.notification p σ y hy
  have t2 := setSimpleKo_tpres KernelObject.notification nsko_ntfn p (f y.1) y.2 r hr
  have g : y.2 = σ ∧ σ.kheap p = some (.notification y.1) := (getNotification_mem hy).symm
  refine ⟨PreO.trans t1 t2, fun x' h' => ?_⟩
  unfold setSimpleKo at hr
  obtain ⟨o, ho, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, -⟩ := getObject_mem ho
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  obtain ⟨-, hu⟩ := hu
  rw [hu] at hr
  obtain ⟨v, hv, hr⟩ := mem_bindA.1 hr
  obtain ⟨-, hv⟩ := hv
  rw [hv] at hr
  obtain ⟨ko, -, e⟩ := setObject_memA hr
  rw [e, e1, g.1] at h'
  by_cases hn : n = p
  · subst hn
    dsimp only at h'
    rw [Function.update_self] at h'
    cases h'
    exact ⟨y.1, g.2, hf _⟩
  · dsimp only at h'
    rw [Function.update_of_ne hn] at h'
    exact ⟨x', h', rfl⟩

theorem setBound_nkA (n t : ObjRef) : PresR (NKeepA n) (setTcbObjRef (Z := Unit) tcbBoundNotificationUpdate t none) := by
  intro σ r hr
  obtain ⟨x, hx, e⟩ := threadSet_memA _ t hr
  refine ⟨?_, fun x' h' => ?_⟩
  · rw [e]
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun q y' hq => ?_, fun q y hq => ?_, ⟨fun q y k hq => ?_, rfl⟩⟩
    · by_cases h : q = t
      · subst h
        dsimp only at hq
        rw [Function.update_self] at hq
        cases hq
        exact ⟨x, hx, rfl, rfl⟩
      · dsimp only at hq
        rw [Function.update_of_ne h] at hq
        exact ⟨y', hq, rfl, rfl⟩
    · by_cases h : q = t
      · subst h
        rw [hx] at hq
        cases hq
        exact ⟨_, Function.update_self .., rfl⟩
      · exact ⟨y, by dsimp only; rw [Function.update_of_ne h]; exact hq, rfl⟩
    · have h : q ≠ t := fun h => by rw [h, hx] at hq; cases hq
      exact ⟨y, by dsimp only; rw [Function.update_of_ne h]; exact hq, rfl⟩
  · rw [e] at h'
    have h : n ≠ t := fun h => by
      dsimp only at h'
      rw [h, Function.update_self] at h'
      cases h'
    dsimp only at h'
    rw [Function.update_of_ne h] at h'
    exact ⟨x', h', rfl⟩

theorem setScNtfn_nkA (n p : ObjRef) : PresR (NKeepA n) (setScObjRef (Z := Unit) scNtfnUpdate p none) := by
  intro σ r hr
  obtain ⟨o, ho, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, e2⟩ := getObject_mem ho
  obtain ⟨ob, os⟩ := o
  cases ob with
  | schedContext sc k =>
    obtain ⟨ko, -, e⟩ := setObject_memA hr
    dsimp only at e1 e2
    rw [e1] at e
    refine ⟨?_, fun x' h' => ?_⟩
    · rw [e]
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun q y' hq => ?_, fun q y hq => ?_, ⟨fun q y j hq => ?_, rfl⟩⟩
      · have h : q ≠ p := fun h => by
          dsimp only at hq
          rw [h, Function.update_self] at hq
          cases hq
        dsimp only at hq
        rw [Function.update_of_ne h] at hq
        exact ⟨y', hq, rfl, rfl⟩
      · have h : q ≠ p := fun h => by rw [h, e2] at hq; cases hq
        exact ⟨y, by dsimp only; rw [Function.update_of_ne h]; exact hq, rfl⟩
      · by_cases h : q = p
        · subst h
          rw [e2] at hq
          cases hq
          exact ⟨_, Function.update_self .., rfl⟩
        · exact ⟨y, by dsimp only; rw [Function.update_of_ne h]; exact hq, rfl⟩
    · rw [e] at h'
      have h : n ≠ p := fun h => by
        dsimp only at h'
        rw [h, Function.update_self] at h'
        cases h'
      dsimp only at h'
      rw [Function.update_of_ne h] at h'
      exact ⟨x', h', rfl⟩
  | _ => exact absurd hr (Set.notMem_empty _)

theorem unbinds_nkA (n : ObjRef) : PresR (NKeepA n) (schedContextMaybeUnbindNtfn (Z := Unit) n >>= fun _ =>
    unbindMaybeNotification n) := by
  have ro : ∀ (g : Notification → Option ObjRef),
      PresR (NKeepA n) (getNtfnObjRef (Z := Unit) g n) := fun g σ r hr => by
    obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
    have e : y.2 = σ := (getNotification_mem hy).2
    have er : r = (g y.1, y.2) := hr
    rw [er]
    dsimp only
    rw [e]
    exact PreO.refl σ
  refine PresR.bind ?_ fun _ => ?_
  · unfold schedContextMaybeUnbindNtfn
    refine PresR.bind (ro _) fun o => ?_
    cases o with
    | none => exact PresR.pure _
    | some sc =>
      exact PresR.bind (fun σ r hr => setNtfnRef_nkA n n (ntfnScUpdate fun _ => none) (fun _ => rfl) hr) fun _ => setScNtfn_nkA n sc
  · unfold unbindMaybeNotification
    refine PresR.bind (ro _) fun o => ?_
    cases o with
    | none => exact PresR.pure _
    | some t =>
      exact PresR.bind (fun σ r hr => setNtfnRef_nkA n n (ntfnBoundTcbUpdate fun _ => none) (fun _ => rfl) hr) fun _ => setBound_nkA n t

/-! ## The time facts -/

instance : PreO TmA := ⟨tmA_refl, tmA_trans⟩

/-- (Task 0 merge) **A step writing only the SC `p`** and keeping the time, the current SC, the consumed time and the
release queue; a TCB at `p` afterwards was one before. -/
def WpK (p : ObjRef) (σ σ' : State Unit) : Prop :=
  σ'.curTime = σ.curTime ∧ σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
    σ'.machineState.timeState = σ.machineState.timeState ∧ σ'.curSc = σ.curSc ∧
    σ'.consumedTime = σ.consumedTime ∧ σ'.releaseQueue = σ.releaseQueue ∧
    (∀ q, q ≠ p → σ'.kheap q = σ.kheap q) ∧ (∀ x, σ'.kheap p = some (.tcb x) → σ.kheap p = some (.tcb x))

instance (p : ObjRef) : PreO (WpK p) :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => h⟩, fun a b =>
    ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1,
      b.2.2.2.2.1.trans a.2.2.2.2.1, b.2.2.2.2.2.1.trans a.2.2.2.2.2.1,
      fun q hq => (b.2.2.2.2.2.2.1 q hq).trans (a.2.2.2.2.2.2.1 q hq),
      fun x h => a.2.2.2.2.2.2.2 x (b.2.2.2.2.2.2.2 x h)⟩⟩

theorem updateSchedContext_wpA (p : ObjRef) (f : SchedContext → SchedContext) :
    PresR (WpK p) (updateSchedContext (Z := Unit) p f) := by
  intro σ r hr
  obtain ⟨y, n, -, e⟩ := updateSchedContext_memA p f hr
  rw [e]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q hq => Function.update_of_ne hq _ _, fun x h => ?_⟩
  change Function.update σ.kheap p _ p = _ at h
  rw [Function.update_self] at h
  cases h

macro "wpk" : tactic => `(tactic|
  repeat' (first
    | exact PresR.pure _
    | exact PresR.gets _
    | exact PresR.getsThe _
    | exact PresR.assertOpt _
    | exact PresR.assert _
    | exact PresR.fail
    | exact updateSchedContext_wpA _ _
    | exact PresR.modify _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => h⟩)
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.whileLoop (fun _ => ?_) _
    | unfold refillUnblockCheck
    | unfold refillHeadOverlappingLoop
    | unfold mergeOverlappingRefills
    | unfold getScRefillReady
    | unfold updateRefillHd
    | unfold updateRefillTl
    | unfold refillAddTail
    | unfold refillPopHead
    | unfold getRefills
    | unfold getRefillHead
    | unfold getRefillTail
    | unfold refillSingle
    | unfold refillFull
    | unfold isRoundRobin
    | unfold getSchedContext
    | unfold getObject
    | dsimp only
    | split))

theorem refillUnblockCheck_wpA (p : ObjRef) : PresR (WpK p) (refillUnblockCheck (Z := Unit) p) := by
  wpk

/-- A `WpK p` step from a state whose current SC is not `p` keeps the time facts. -/
theorem WpK.tmA {p : ObjRef} {σ σ' : State Unit} (h : WpK p σ σ') (hp : p ≠ σ.curSc) : TmA σ σ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, ⟨h4, h5, fun t ht => h6 ▸ ht, fun y k hy a => ⟨y, k, ?_, a, rfl⟩, fun t x ht e _ => ?_⟩⟩
  · rw [← h7 σ.curSc (Ne.symm hp)]; exact hy
  · by_cases e' : t = p
    · subst e'; exact ⟨x, h8 x ht, by rw [← h4]; exact e⟩
    · exact ⟨x, by rw [← h7 t e']; exact ht, by rw [← h4]; exact e⟩

/-- (Task 0 merge) **The conditional refill-unblock check keeps the time facts when it is guarded by a current-SC
test** (`asst` is `some _`): it only writes an SC other than the current one. -/
theorem ifCondRefillUnblockCheck_tmA (o : Option ObjRef) (a b : Option Bool) (hb : b ≠ none) :
    NdTmA (ifCondRefillUnblockCheck (Z := Unit) o a b) := by
  cases o with
  | none => exact NdTmA.pure _
  | some scp =>
    intro σ r hr
    obtain ⟨sc, -, hr⟩ := eqPres_mem (getSchedContext_eqPres scp) hr
    obtain ⟨cp, hcp, hr⟩ := eqPres_mem (PresR.gets (fun s : State Unit => s.curSc)) hr
    have ecp : cp = σ.curSc := congrArg Prod.fst (show (cp, σ) = (σ.curSc, σ) from hcp)
    obtain ⟨g, -, hr⟩ := eqPres_mem (PresR.pure _ : PresR (@Eq (State Unit)) (pure _)) hr
    unfold NonDet.when at hr
    split_ifs at hr with h1 h2
    · have hne : scp ≠ cp := by
        cases b with
        | none => exact absurd rfl hb
        | some bb =>
          cases bb
          · exact h1.2 rfl
          · exact h2 rfl
      exact (refillUnblockCheck_wpA scp σ r hr).tmA (ecp ▸ hne)
    all_goals
      have e : r = ((), σ) := hr
      rw [e]; exact tmA_refl σ

theorem fl4FinaliseCap_ep_tmA (r : ObjRef) (b : Badge) (rt : CapRights) (d : Bool) (cap : Cap)
    (h : cap = .endpointCap r b rt) : NdTmA (fl4FinaliseCap (Z := Unit) cap d) := by
  subst h
  rw [fl4FinaliseCap_plainA (by intro h; exact h)]
  unfold finaliseCap
  refine NdTmA.bind (NdTmA.when ?_) fun _ => NdTmA.npure _
  unfold cancelAllIpc removeAndRestartEpQueuedThread restartThreadIfNoFault possibleSwitchTo
  repeat' first | exact ifCondRefillUnblockCheck_tmA _ _ _ (by simp) | tmstep

theorem fl4FinaliseCap_ntfn_tmA (r : ObjRef) (b : Badge) (rt : CapRights) (d : Bool) (cap : Cap)
    (h : cap = .notificationCap r b rt) : NdTmA (fl4FinaliseCap (Z := Unit) cap d) := by
  subst h
  rw [fl4FinaliseCap_plainA (by intro h; exact h)]
  unfold finaliseCap
  refine NdTmA.bind (NdTmA.when ?_) fun _ => NdTmA.npure _
  unfold schedContextMaybeUnbindNtfn unbindMaybeNotification doUnbindNtfnSc cancelAllSignals
    removeAndRestartNtfnQueuedThread possibleSwitchTo getNtfnObjRef
  repeat' first | exact ifCondRefillUnblockCheck_tmA _ _ _ (by simp) | tmstep

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {κ : U64 → U64} {n : Nat} {ipa : U64} {Clock : A → MachineState → Prop} {s0 : S}

/-- **The Endpoint hook at `DelWTopA`**. -/
theorem finHookEpSvA (Da : DelArchA st ar AR Clock) (s0 : S)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (h1 : fl4A64Platform.numNodes = 1) :
    FinHookKA st .endpoint ar Z.th OS fl4FinaliseCap
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
      (DelWxTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0) (DelRdXA st ar Z H OS ipa Rv) (DelRzA st) := by
  have cap : ∀ (c : capability.Cap) (ac : Cap), finKindA c = some .endpoint → CapEqA c ac →
      ∃ p b0 b1 b2 b3 b4, c = .Endpoint p b0 b1 b2 b3 b4 ∧ ac = absCapA c := by
    intro c ac hk hac
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, _, _, _, _, rfl, hac.symm⟩
  refine FinHookKA.topA (FinHookKA.timeA (finHookEpA s0 Rv hCs hmb hmax htu h1) ?_ Da.clockFr ?_) ?_
  · intro c ac d σ x σ' hck hac hmem
    obtain ⟨p, b0, b1, b2, b3, b4, rfl, rfl⟩ := cap c ac hck hac
    exact fl4FinaliseCap_ep_tmA _ _ _ d _ rfl σ (x, σ') hmem
  · intro s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl
    obtain ⟨p, b0, b1, b2, b3, b4, rfl, rfl⟩ := cap c ac hk hac
    obtain ⟨-, ⟨Q, R, hw, Ac, Bf, stack, J, -⟩, -⟩ := hW
    have hH : H p = some .ep := (J.capTy _ (D.mem_slot hsl)).1 p b0 b1 b2 b3 b4 hc
    rw [fin_cap_eq_obj (by simp)]
    cases f
    · have e : objects.finalise_cap_object st ar s a (.Endpoint p b0 b1 b2 b3 b4) false =
          ok ((capability.Cap.Null, capability.Cap.Null), s, a) := rfl
      rw [e, WP.spec_ok]
      exact hCl
    · refine WP.spec_mono (J.epFin_recA (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4) hH hCs hmb hmax htu
        (fun _ _ t ht _ => J.onCore_single hCs h1 ht)) ?_
      rintro r ⟨-, ha, -⟩
      rw [ha]
      exact hCl
  · intro s a σ G sl c ac D hW hsl hc hk hac d x σ' hd hmem
    obtain ⟨p, b0, b1, b2, b3, b4, rfl, rfl⟩ := cap c ac hk hac
    obtain ⟨⟨-, ⟨⟨Q, R, hw, Ac, Bf, stack, J, -⟩, -⟩, sv⟩, -⟩ := hW
    have hp : p ∈ E := J.ipcHeapCov.ep p ((J.capTy _ (D.mem_slot hsl)).1 p b0 b1 b2 b3 b4 hc)
    simp only [absCapA] at hmem
    rw [fl4FinaliseCap_plainA (by intro h; exact h)] at hmem
    obtain ⟨y, hy, hr⟩ := mem_bindA.1 hmem
    have e : σ' = y.2 := congrArg Prod.snd (show (x, σ') = (_, y.2) from hr)
    rw [e]
    cases d
    · have ey : y = ((), σ) := hy
      rw [ey]; exact sv
    · refine cancelAllIpc_schedValid (specPtr p) σ ⟨sv, fun z hz => ?_⟩ y hy
      obtain ⟨z', hz', rel⟩ := J.ep.ep p hp
      have ez : z' = z := KernelObject.endpoint.inj (Option.some.inj (hz'.symm.trans hz))
      rw [ez] at rel
      have blk : ∀ (xs : List U64) (k : Nat), (k = 3 ∨ k = 4) → (∀ t ∈ xs, t ∈ Z.T) →
          (∀ t ∈ xs, QueuedOn (L.mem s) p k t) → BAs (xs.map specPtr) σ := by
        intro xs k hk' hT hq
        refine bas_of_codeA sv fun t ht x hx => ?_
        obtain ⟨x', hx', R'⟩ := J.ep.tcb t (hT t ht)
        obtain rfl : x' = x := KernelObject.tcb.inj (Option.some.inj (hx'.symm.trans hx))
        refine blocked_of_codeA R'.st ?_
        rw [(hq t ht).1]
        omega
      cases z with
      | idleEP => exact fun u hu => by cases hu
      | sendEP q =>
        obtain ⟨-, xs, -, rfl, hq, hall⟩ := rel
        exact blk xs 4 (Or.inr rfl) hq.mem hall
      | recvEP q =>
        obtain ⟨-, xs, -, rfl, hq, hall⟩ := rel
        exact blk xs 3 (Or.inl rfl) hq.mem hall

/-- **The Notification hook at `DelWTopA`**. -/
theorem finHookNtfnSvA (Da : DelArchA st ar AR Clock) (s0 : S)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (h1 : fl4A64Platform.numNodes = 1) :
    FinHookKA st .notification ar Z.th OS fl4FinaliseCap
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
      (DelWxTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0) (DelRdXA st ar Z H OS ipa Rv) (DelRzA st) := by
  have cap : ∀ (c : capability.Cap) (ac : Cap), finKindA c = some .notification → CapEqA c ac →
      ∃ p b0 b1 b2, c = .Notification p b0 b1 b2 ∧ ac = absCapA c := by
    intro c ac hk hac
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, _, _, rfl, hac.symm⟩
  refine FinHookKA.topA (FinHookKA.timeA (finHookNtfnA s0 Rv hCs hmb hmax htu h1) ?_ Da.clockFr ?_) ?_
  · intro c ac d σ x σ' hck hac hmem
    obtain ⟨p, b0, b1, b2, rfl, rfl⟩ := cap c ac hck hac
    exact fl4FinaliseCap_ntfn_tmA _ _ _ d _ rfl σ (x, σ') hmem
  · intro s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl
    obtain ⟨p, b0, b1, b2, rfl, rfl⟩ := cap c ac hk hac
    obtain ⟨-, ⟨Q, R, hw, Ac, Bf, stack, J, -⟩, -⟩ := hW
    have hH : H p = some .ntfn := (J.capTy _ (D.mem_slot hsl)).2.1 p b0 b1 b2 hc
    rw [fin_cap_eq_obj (by simp)]
    cases f
    · have e : objects.finalise_cap_object st ar s a (.Notification p b0 b1 b2) false =
          ok ((capability.Cap.Null, capability.Cap.Null), s, a) := rfl
      rw [e, WP.spec_ok]
      exact hCl
    · refine WP.spec_mono (J.ntfnFin_recA (b0 := b0) (b1 := b1) (b2 := b2) hH hCs hmb hmax htu
        (fun _ _ t ht _ => J.onCore_single hCs h1 ht)) ?_
      rintro r ⟨-, ha, -⟩
      rw [ha]
      exact hCl
  · intro s a σ G sl c ac D hW hsl hc hk hac d x σ' hd hmem
    obtain ⟨p, b0, b1, b2, rfl, rfl⟩ := cap c ac hk hac
    obtain ⟨⟨-, ⟨⟨Q, R, hw, Ac, Bf, stack, J, -⟩, -⟩, sv⟩, -⟩ := hW
    have hp : p ∈ N := J.ipcHeapCov.ntfn p ((J.capTy _ (D.mem_slot hsl)).2.1 p b0 b1 b2 hc)
    simp only [absCapA] at hmem
    rw [fl4FinaliseCap_plainA (by intro h; exact h)] at hmem
    obtain ⟨y, hy, hr⟩ := mem_bindA.1 hmem
    have e : σ' = y.2 := congrArg Prod.snd (show (x, σ') = (_, y.2) from hr)
    rw [e]
    cases d
    · have ey : y = ((), σ) := hy
      rw [ey]; exact sv
    · have hy' : y ∈ (((schedContextMaybeUnbindNtfn (Z := Unit) (specPtr p) >>= fun _ =>
          unbindMaybeNotification (specPtr p)) >>= fun _ => cancelAllSignals (specPtr p)) σ).1 := by
        obtain ⟨u, hu, hy⟩ := mem_bindA.1 hy
        obtain ⟨v, hv, hy⟩ := mem_bindA.1 hy
        exact mem_bindA.2 ⟨v, mem_bindA.2 ⟨u, hu, hv⟩, hy⟩
      obtain ⟨u, hu, hc3⟩ := mem_bindA.1 hy'
      obtain ⟨tk, ko⟩ := unbinds_nkA (specPtr p) σ u hu
      have sv2 : SchedValidA u.2 := ((FIA.ofValid sv).ofTKeep tk).toValid
      refine cancelAllSignals_schedValid (specPtr p) u.2 ⟨sv2, fun z q hz hq => ?_⟩ y hc3
      obtain ⟨z0, hz0, hobj⟩ := ko z hz
      obtain ⟨z', hz', rel⟩ := J.ntfn.ntfn p hp
      have ez : z' = z0 := KernelObject.notification.inj (Option.some.inj (hz'.symm.trans hz0))
      rw [ez] at rel
      have ro := rel.obj
      rw [← hobj, hq] at ro
      obtain ⟨-, xs, -, rfl, hq', hall⟩ := ro
      refine BAs.ofTKeep (bas_of_codeA sv fun t ht x hx => ?_) tk
      obtain ⟨x', hx', R'⟩ := J.ntfn.tcb t (hq'.mem t ht)
      obtain rfl : x' = x := KernelObject.tcb.inj (Option.some.inj (hx'.symm.trans hx))
      exact blocked_of_codeA R'.st (Or.inr (Or.inr (hall t ht).1))

end

end

end Fl4ProofsA64.P3
