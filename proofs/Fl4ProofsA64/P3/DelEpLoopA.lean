/-
P3 (AArch64, delete hooks W3): **the footprint-and-keep sibling of `cancel_all_ipc`'s loop** (`P3/EpCancelAllA`'s
`all_tail` / `all_reply` / `all_deq` / `all_loop` / `cancel_all_rel`, whose statements are unchanged).
`cancel_all_rel` exports only `EpStateRel ∧ SR`; the sibling also exports

* `EpSpecKeepA σ σ'` (`P3/DelEpKeepA`), `SSzA σ σ'`,
* `FpEA`: the exact write set `EpSigWA` of the loop (the endpoint's two words, the reply objects' `TCB` words, and the
  state word and `Ep` links of the TCBs of a set `Q` holding the queued threads) plus the scheduler words `Wr σ s` of
  `SchedFootEA`, and
* `SInvXA ∧ SIdleA ∧ SActA` (`LoopInvA`) carried across the spec steps.

No named premise (the interfaces are `SchedOpsEA` / `SchedFootEA`); new module.
-/
import Fl4ProofsA64.P3.EpCancelAllA
import Fl4ProofsA64.P3.EpFootHelpA
import Fl4ProofsA64.P3.DelEpKeepA
import Fl4ProofsA64.P3.DelSinvLoopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Sched

noncomputable section

/-! ## The spec invariants -/

/-- `SInvXA` across one thread-state write to a TCB that is not idle, to a runnable state or of a TCB in no ready
queue (`SInvXA.restartA`'s sibling). -/
theorem SInvXA.stateA {σ : State Unit} {m : McState} {n : Nat} (h : SInvXA σ m n) {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hti : t ≠ σ.idleThread) {ts : ThreadState}
    (hr : runnable ts = true ∨ ∀ d p, t ∉ σ.readyQueues d p) (hrl : runnable ts = true ∨ t ∉ σ.releaseQueue)
    (hni : ts ≠ .idleThreadState) (hf : x.tcbFault ≠ none → FaultStA ts) : SInvXA (stUpdA σ t x ts) m n := by
  have hkt : (stUpdA σ t x ts).kheap t = some (.tcb { x with tcbState := ts }) := by simp [setObjA]
  have hkn : ∀ p, p ≠ t → (stUpdA σ t x ts).kheap p = σ.kheap p := fun p hp => by
    simp [setObjA, Function.update_of_ne hp]
  have tcbK : ∀ p y, σ.kheap p = some (.tcb y) → ∃ y', (stUpdA σ t x ts).kheap p = some (.tcb y') ∧
      y'.tcbSchedContext = y.tcbSchedContext ∧ (p ≠ t → y' = y) ∧ (p = t → y'.tcbState = ts) := fun p y e => by
    by_cases ep : p = t
    · subst ep; rw [hk] at e; cases e; exact ⟨_, hkt, rfl, fun h => absurd rfl h, fun _ => rfl⟩
    · exact ⟨y, by rw [hkn p ep]; exact e, rfl, fun _ => rfl, fun h => absurd h ep⟩
  have scK : ∀ p y k, (stUpdA σ t x ts).kheap p = some (.schedContext y k) ↔ σ.kheap p = some (.schedContext y k) :=
    fun p y k => ⟨fun e => stUpd_back e (fun _ h => by cases h), fun e => stUpd_keep hk e (fun _ h => by cases h)⟩
  have CF := CurFactsA.back (σ := σ) (σ' := stUpdA σ t x ts) ⟨h.zc, h.rlsRun, h.curScReady⟩ (fun _ hq => hq) rfl rfl rfl
    (fun p x' e => by
      by_cases ep : p = t
      · subst ep; rw [hkt] at e; cases e; exact ⟨x, hk, rfl⟩
      · rw [hkn p ep] at e; exact ⟨x', e, rfl⟩)
    (fun p y e hm => by
      obtain ⟨y', e', -, f, g⟩ := tcbK p y e
      refine ⟨y', e', fun hy => ?_⟩
      by_cases ep : p = t
      · rcases hrl with hh | hh
        · rw [g ep]; exact hh
        · exact absurd (ep ▸ hm) hh
      · rw [f ep]; exact hy)
    (fun y k e => ⟨y, (scK _ y k).1 (by exact e), fun a => ⟨a, id⟩⟩)
  refine
    { mc := h.mc
      view := h.view
      curTcb := ?_
      idleTcb := ?_
      onlyIdle := fun p y e e2 => ?_
      idleSc := ?_
      curSc := by obtain ⟨y, k, e⟩ := h.curSc; exact ⟨y, k, (scK _ y k).2 e⟩
      ctQ := h.ctQ
      idleQ := h.idleQ
      rq := fun d p y hy => ?_
      rls := fun y hy => ?_
      rpos := fun p y k e a => h.rpos p y k ((scK p y k).1 e) a
      zc := CF.1
      rlsRun := CF.2.1
      curScReady := CF.2.2
      faultSt := fun p y e f => by
        by_cases ep : p = t
        · subst ep; rw [hkt] at e; cases e; exact hf f
        · rw [hkn p ep] at e; exact h.faultSt p y e f
      irqN := h.irqN.updTcbA hk rfl }
  · obtain ⟨y, e⟩ := h.curTcb
    obtain ⟨y', e', -⟩ := tcbK _ y e
    exact ⟨y', e'⟩
  · obtain ⟨y, e, e2⟩ := h.idleTcb
    obtain ⟨y', e', -, f, -⟩ := tcbK _ y e
    exact ⟨y', e', by rw [f hti.symm]; exact e2⟩
  · by_cases ep : p = t
    · subst ep; rw [hkt] at e; cases e; exact absurd e2 hni
    · rw [hkn p ep] at e; exact h.onlyIdle p y e e2
  · obtain ⟨y, z, k, e1, e2, e3, e4⟩ := h.idleSc
    obtain ⟨y', e1', f1, -⟩ := tcbK _ y e1
    exact ⟨y', z, k, e1', by rw [f1]; exact e2, (scK _ z k).2 e3, e4⟩
  · obtain ⟨z, e, e2⟩ := h.rq d p y hy
    obtain ⟨y', e', -, f, g⟩ := tcbK y z e
    by_cases ep : y = t
    · rcases hr with hr | hr
      swap
      · exact absurd (ep ▸ hy) (hr d p)
      exact ⟨y', e', by rw [g ep]; exact hr⟩
    · exact ⟨y', e', by rw [f ep]; exact e2⟩
  · obtain ⟨z, e⟩ := h.rls y hy
    obtain ⟨y', e', -⟩ := tcbK y z e
    exact ⟨y', e'⟩

/-- What the endpoint loop knows of a waiter: neither current nor any core's idle thread. -/
structure OffCurA (σ : State Unit) (m : McState) (n : Nat) (t : ObjRef) : Prop where
  cur : t ≠ σ.curThread
  idle : t ≠ σ.idleThread
  idles : ∀ c < n, m.idleThreadOf c ≠ t

/-- A thread blocked on an endpoint is neither current nor idle. -/
theorem LoopInvA.offCur {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hc : Notif.tsCode x.tcbState = 3 ∨ Notif.tsCode x.tcbState = 4) :
    OffCurA σ m n t := by
  have hs : (∃ e r d, x.tcbState = .blockedOnReceive e r d) ∨ ∃ e d, x.tcbState = .blockedOnSend e d := by
    rcases hc with h | h
    · exact Or.inl (Endp.tsCode_three h)
    · exact Or.inr (Endp.tsCode_four h)
  refine ⟨fun e => ?_, fun e => ?_, fun c hc e => ?_⟩
  · obtain ⟨z, hz, hz'⟩ := h.sact.f2
    rw [← e, hk] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    rcases hs with ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ <;> (rw [hs] at hz'; simp at hz')
  · obtain ⟨z, hz, hz'⟩ := h.sinv.idleTcb
    rw [← e, hk] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    rcases hs with ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ <;> (rw [hs] at hz'; cases hz')
  · obtain ⟨z, hz, hz'⟩ := h.sidle.f3 c hc
    rw [e, hk] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    rcases hs with ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ <;> (rw [hs] at hz'; cases hz')

/-- **Restarting or deactivating a blocked thread that is neither current nor idle** keeps the invariants. -/
theorem LoopInvA.setBlk {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hb : runnable x.tcbState = false) (o : OffCurA σ m n t)
    {ts : ThreadState} (hts : ts = .restart ∨ ts = .inactive) (hfn : ts = .restart → x.tcbFault = none) :
    LoopInvA (Notif.stsAct (Notif.updK σ t (.tcb { x with tcbState := ts })) t) m n := by
  have eact : Notif.stsAct (Notif.updK σ t (.tcb { x with tcbState := ts })) t = stUpdA σ t x ts := by
    unfold Notif.stsAct
    rw [if_neg (fun h => o.cur h.1)]
    rfl
  rw [eact]
  have nq : ∀ d p, t ∉ σ.readyQueues d p := fun d p ht => by
    obtain ⟨z, hz, hr⟩ := h.sinv.rq d p t ht
    rw [hk] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    rw [hb] at hr
    cases hr
  exact
    { sinv := h.sinv.stateA hk o.idle (Or.inr nq)
        (Or.inr fun hq => by
          obtain ⟨z, hz, hr⟩ := h.sinv.rlsRun t hq
          rw [hk] at hz
          have := KernelObject.tcb.inj (Option.some.inj hz)
          subst this
          rw [hb] at hr
          cases hr) (by rcases hts with rfl | rfl <;> (intro e; cases e))
        (fun f => by rcases hts with rfl | rfl <;> first | exact absurd (hfn rfl) f | exact Or.inr (Or.inr rfl))
      sidle := h.sidle.stUpdA hk o.idles
      sact :=
        { f1 := fun u e => h.sact.f1 u e
          f2 := by
            obtain ⟨z, hz, hz'⟩ := h.sact.f2
            exact ⟨z, (Function.update_of_ne o.cur.symm _ _).trans hz, hz'⟩ } }

/-- The spec's restart tail of a thread just set `Restart` keeps the invariants. -/
theorem LoopInvA.restartTailA {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hr : x.tcbState = .restart) (o : OffCurA σ m n t)
    {r : Unit × State Unit} (hm : r ∈ (Endp.specRestartTail t σ).1) : LoopInvA r.2 m n := by
  unfold Endp.specRestartTail at hm
  obtain ⟨scOpt, -, hm⟩ := eqPres_mem (threadGet_eqPres _ t) hm
  obtain ⟨c, hc, hm⟩ := mem_bindA.1 hm
  have R3 : RefK σ c.2 := ifCondRefillUnblockCheck_refK _ _ _ _ c hc
  have h3 := h.refK R3
  obtain ⟨x3, hx3, ex3⟩ := (R3.2.1 t).tcbF hk
  have cur3 : c.2.curThread = σ.curThread := by rw [R3.1]
  have idle3 : c.2.idleThread = σ.idleThread := by rw [R3.1]
  have ok3 : EnqOkA c.2 m n t := ⟨by rw [cur3]; exact o.cur, o.idles, x3, hx3, by rw [ex3.1, hr]; rfl⟩
  exact (h3.possibleSwitch ok3 (by rw [idle3]; exact o.idle) hm).1

/-- Replacing an endpoint keeps the invariants. -/
theorem LoopInvA.updEp {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) {p : ObjRef} {y y' : Endpoint}
    (hk : σ.kheap p = some (.endpoint y)) : LoopInvA (Notif.updK σ p (.endpoint y')) m n := by
  refine h.refK ⟨rfl, fun q => ?_, fun g => g.updNs p _ fun _ _ e => by cases e⟩
  show RefObjA (σ.kheap q) (Function.update σ.kheap p (some (.endpoint y')) q)
  by_cases e : q = p
  · subst e; rw [Function.update_self, hk]; exact .ep _ _
  · rw [Function.update_of_ne e]; exact .same _

/-- Replacing a reply object keeps the invariants. -/
theorem LoopInvA.updReply {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) {p : ObjRef} {y y' : Reply}
    (hk : σ.kheap p = some (.reply y)) : LoopInvA (Notif.updK σ p (.reply y')) m n := by
  refine h.refK ⟨rfl, fun q => ?_, fun g => g.updNs p _ fun _ _ e => by cases e⟩
  show RefObjA (σ.kheap q) (Function.update σ.kheap p (some (.reply y')) q)
  by_cases e : q = p
  · subst e; rw [Function.update_self, hk]; exact .reply _ _
  · rw [Function.update_of_ne e]; exact .same _

end

end Fl4ProofsA64.P3

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

theorem _root_.Fl4ProofsA64.P3.OffCurA.updKA {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat}
    {t : Fl4SpecA64.ObjRef} (o : OffCurA σ m n t) (p : Fl4SpecA64.ObjRef) (k : Fl4SpecA64.KernelObject) :
    OffCurA (updK σ p k) m n t := ⟨o.cur, o.idle, o.idles⟩

theorem _root_.Fl4ProofsA64.P3.OffCurA.stsA {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat}
    {t : Fl4SpecA64.ObjRef} (o : OffCurA σ m n t) (u : Fl4SpecA64.ObjRef) : OffCurA (stsAct σ u) m n t := by
  unfold stsAct
  split
  · exact ⟨o.cur, o.idle, o.idles⟩
  · exact o

/-! ## The footprint -/

/-- The words the loop writes (without the scheduler words). -/
def EpSigWA (R Q : Set U64) (e b : U64) : Prop :=
  EW e b ∨ (∃ r ∈ R, b = rTcbA r) ∨ ∃ t ∈ Q, b = stA t ∨ TL t b

section Fl4
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

variable (st R Wr) in
/-- The footprint shape of the loop's posts. -/
def FpEA (Q : Set U64) (e : U64) (σ : Fl4SpecA64.State Unit) (s s' : S) : Prop :=
  WritesIn st s s' (fun b => EpSigWA R Q e b ∨ Wr σ s b)

theorem FpEA.refl {Q : Set U64} {e : U64} (σ : Fl4SpecA64.State Unit) (s : S) : FpEA st R Wr Q e σ s s :=
  WritesIn.refl _ _

theorem FpEA.of_sw {Q : Set U64} {e : U64} {σ : Fl4SpecA64.State Unit} {s s' : S}
    (h : WritesIn st s s' (EpSigWA R Q e)) : FpEA st R Wr Q e σ s s' := h.mono fun _ hb => Or.inl hb

theorem FpEA.of_wr {Q : Set U64} {e : U64} {σ : Fl4SpecA64.State Unit} {s s' : S} (h : WritesIn st s s' (Wr σ s)) :
    FpEA st R Wr Q e σ s s' := h.mono fun _ hb => Or.inr hb

theorem FpEA.trans (F : SchedFootE0A st T E R Bf SR Wr) {Q : Set U64} {e : U64} {σ σ1 : Fl4SpecA64.State Unit}
    {s s1 s2 : S} (h1 : FpEA st R Wr Q e σ s s1) (hz : SSzA σ σ1) (h2 : FpEA st R Wr Q e σ1 s1 s2) :
    FpEA st R Wr Q e σ s s2 :=
  (WritesIn.trans (st := st) h1 h2).mono fun _ h => by
    rcases h with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr (F.back hz h1.1 h)

/-- `ep_dequeue` of a queue whose threads are in `Q` writes only the endpoint's words and their `Ep` links. -/
theorem ep_dequeue_sigE (hP : EPlaced T E R Bf) (s : S) {e : U64} (he : e ∈ E) (t : U64) (xs : List U64)
    (h : QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs) (ht : t ∈ xs) {Q : Set U64} (hQ : ∀ w ∈ xs, w ∈ Q) :
    endpoint.ep_dequeue st s e t ⦃ s' => WritesIn st s s' (EpSigWA R Q e) ⦄ := by
  refine WP.spec_mono (ep_dequeue_full hP s he t xs h ht) ?_
  rintro s' ⟨-, -, hA, hW, -, -⟩
  refine ⟨hW.1, hW.2.1, fun b hb hn => hA b hb ⟨fun w => hn (Or.inl w), fun ⟨w, hw, hl⟩ => ?_⟩⟩
  exact hn (Or.inr (Or.inr ⟨w, hQ w hw, Or.inr hl⟩))

/-- `set_thread_state` after writes from `(s0, σ0)`, with the loop's footprint. -/
theorem set_thread_state_sigE (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootE0A st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} (hSR0 : SR s0 σ0) (s : S) (σ : Fl4SpecA64.State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hW0 : WritesIn st s0 s (EWrite T E R Bf)) (hS0 : EpStep σ0 σ)
    {t : U64} (ht : t ∈ T) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (ts : Fl4SpecA64.ThreadState) (hts : tsCode ts < 3) (code : U64) (hcode : code.val = tsCode ts)
    (hNB : NoBlockE σ0 (updK σ (specPtr t) (.tcb { x with tcbState := ts })))
    {Q : Set U64} {e : U64} (htQ : t ∈ Q) :
    sched.set_thread_state st s t code ⦃ s' =>
      EpStateRel T E R Bf (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ∧
      SR s' (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ∧
      FpEA st R Wr Q e σ s s' ⦄ := by
  unfold sched.set_thread_state
  step with obj.Tcb.set_state.spec as ⟨s1, hs1⟩
  subst hs1
  obtain ⟨hR1, hW1, hS1⟩ := write_state_rel hP s σ hR ht hk hq ts hts code hcode
  have hSR1 := hO.stable _ _ _ _ hSR0 (WritesIn.ew hW0 hW1) (hS0.trans hS1) hNB
  have hw1 : WritesIn st s (L.wr s (stA t) code) (EpSigWA R Q e) :=
    (writesIn_wr (a_st (hP.tcb t ht)).1).mono fun b hb => Or.inr (Or.inr ⟨t, htQ, Or.inl hb⟩)
  refine WP.spec_mono (WP.spec_and (hO.scheduleTcb _ _ t hR1 hSR1 ht) (hF.scheduleTcb _ _ t hR1 hSR1 ht)) ?_
  rintro s2 ⟨⟨hf, hS⟩, hw⟩
  exact ⟨hR1.frame hP hf (KView.stsAct' _ _), hS,
    FpEA.trans hF (FpEA.of_sw hw1) (ssz_updK_tcb σ _ _) (FpEA.of_wr hw)⟩

/-- `reply_unlink` of a receiver (`reply_unlink_rel`) with the loop's footprint. -/
theorem reply_unlink_sigE (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootE0A st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} (hSR0 : SR s0 σ0) {s2 : S} {σ2 : Fl4SpecA64.State Unit}
    (hR2 : EpStateRel T E R Bf (L.mem s2) σ2) (hW02 : WritesIn st s0 s2 (EWrite T E R Bf)) (hS02 : EpStep σ0 σ2)
    {t : U64} (ht : t ∈ T) {x0 x1 : Fl4SpecA64.Tcb} (hk0 : σ0.kheap (specPtr t) = some (.tcb x0))
    (hk2 : σ2.kheap (specPtr t) = some (.tcb x1)) (hO2 : OnlyT σ0 σ2 (specPtr t))
    (hblk : Fl4SpecA64.runnable x0.tcbState = false ∧ x0.tcbState ≠ .idleThreadState)
    (hq2 : ∀ e ∈ E, ∀ z, σ2.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    {i : U64} (hiR : i ∈ R) {xr : Fl4SpecA64.Reply} (hkr2 : σ2.kheap (specPtr i) = some (.reply xr))
    {Q : Set U64} {e : U64} (htQ : t ∈ Q) :
    ipc.reply_unlink st s2 i t ⦃ s3 =>
      EpStateRel T E R Bf (L.mem s3) (stsAct (updK (updK σ2 (specPtr i) (.reply { xr with replyTcb := none }))
        (specPtr t) (.tcb { x1 with tcbState := .inactive })) (specPtr t)) ∧
      SR s3 (stsAct (updK (updK σ2 (specPtr i) (.reply { xr with replyTcb := none }))
        (specPtr t) (.tcb { x1 with tcbState := .inactive })) (specPtr t)) ∧
      FpEA st R Wr Q e σ2 s2 s3 ⦄ := by
  have hit : specPtr i ≠ specPtr t := by intro h; rw [h, hk2] at hkr2; cases hkr2
  have hal := (a_rtcb hP hiR).1
  have hag := agree_wr (L := L) (s := s2) (v := 0#u64) hal
  have hR3 : EpStateRel T E R Bf (L.mem (L.wr s2 (rTcbA i) 0#u64))
      (updK σ2 (specPtr i) (.reply { xr with replyTcb := none })) :=
    hR2.upd_reply hP hiR _ (hag.mono fun b hb => by rw [rTcbA_val]; exact hb.2) (by rw [rd_wr_eq hal, optRef_zero])
  have hW3 : WritesIn st s2 (L.wr s2 (rTcbA i) 0#u64) (EWrite T E R Bf) :=
    (writesIn_wr hal).mono fun b hb => by subst hb; exact Or.inr (Or.inl ⟨i, hiR, rTcbA_val i⟩)
  have hw3 : WritesIn st s2 (L.wr s2 (rTcbA i) 0#u64) (EpSigWA R Q e) :=
    (writesIn_wr hal).mono fun b hb => Or.inr (Or.inl ⟨i, hiR, hb⟩)
  have hk3 : (updK σ2 (specPtr i) (.reply { xr with replyTcb := none })).kheap (specPtr t) = some (.tcb x1) := by
    rw [updK_kheap, Function.update_of_ne hit.symm, hk2]
  have hq3 := notq_updR (E := E) hq2 i { xr with replyTcb := none }
  unfold ipc.reply_unlink
  step with obj.Reply.set_tcb.spec as ⟨s3, hs3⟩
  subst hs3
  refine WP.spec_mono (set_thread_state_sigE hO hF hP hSR0 _ _ hR3 (WritesIn.ew hW02 hW3)
    (hS02.trans (EpStep.reply hkr2 none)) ht hk3 hq3 .inactive (by decide) sched.TS_INACTIVE
    (by unfold sched.TS_INACTIVE; rfl)
    (NoBlockE.only hk0 (by rw [updK_kheap, Function.update_self]) ((hO2.updO _ fun _ h => by cases h).updP _)
      (Or.inr (Or.inr ⟨rfl, hblk⟩))) (Q := Q) (e := e) htQ) ?_
  rintro s4 ⟨h1, h1', h2⟩
  exact ⟨h1, h1', FpEA.trans hF (FpEA.of_sw hw3) (ssz_updK_reply σ2 _ _) h2⟩

/-- A TCB state write keeps, from a state that is not `blockedOnNotification`. -/
theorem epk_sts {σ : Fl4SpecA64.State Unit} {t : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap t = some (.tcb x))
    (hn : ((∀ n, x.tcbState ≠ .blockedOnNotification n) ∧ ∀ r, x.tcbState ≠ .blockedOnReply r))
    {ts : Fl4SpecA64.ThreadState} (hts : ts = .restart ∨ ts = .inactive) :
    EpSpecKeepA σ (stsAct (updK σ t (.tcb { x with tcbState := ts })) t) :=
  (EpSpecKeepA.of_upd hk (o' := .tcb { x with tcbState := ts })
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨hn, hts⟩⟩).trans
    (EpSpecKeepA.of_kheap (stsAct_kheap _ _))

/-- **`restart_thread_if_no_fault`** (`restart_relO`) with the footprint, the keep and the invariants. -/
theorem restart_sigE (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr) (hP : EPlaced T E R Bf)
    (s : S) (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64}
    (ht : t ∈ T) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hblk : RestartOK σ (specPtr t) x) (hon : L.mem s (affA t) = L.cpu s)
    (hn : ((∀ n, x.tcbState ≠ .blockedOnNotification n) ∧ ∀ r, x.tcbState ≠ .blockedOnReply r)) {Q : Set U64} {e : U64} (htQ : t ∈ Q) :
    endpoint.restart_thread_if_no_fault st s t ⦃ s' =>
      ¬ (Fl4SpecA64.restartThreadIfNoFault (Z := Unit) (specPtr t) σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.restartThreadIfNoFault (Z := Unit) (specPtr t) σ).1 ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧
      (∀ p y, σ.kheap p = some (.endpoint y) → σ'.kheap p = some (.endpoint y)) ∧ KeepO σ σ' (specPtr t) ∧
      EpSpecKeepA σ σ' ∧ SSzA σ σ' ∧ FpEA st R Wr Q e σ s s' ∧
      (∀ m n, LoopInvA σ m n → OffCurA σ m n (specPtr t) → LoopInvA σ' m n) ⦄ := by
  have hx := hR.at_tcb ht hk
  unfold endpoint.restart_thread_if_no_fault
  step with obj.Tcb.fault_type.spec as ⟨i, hi⟩
  by_cases h0 : i = fl4_abi.consts.fault.NullFault
  · rw [if_pos h0]
    have hf : x.tcbFault = none := hx.fault0.1 (by rw [← hi, h0]; unfold fl4_abi.consts.fault.NullFault; rfl)
    have hcode : sched.TS_RESTART.val = tsCode .restart := by unfold sched.TS_RESTART; rfl
    refine WP.spec_bind (set_thread_state_sigE hO hF.to0 hP hSR s σ hR (WritesIn.refl _ _) (EpStep.refl _) ht hk hq
      .restart (by decide) sched.TS_RESTART hcode (NoBlockE.updT hk _ (Or.inr (Or.inl ⟨rfl, hblk.2.1, hblk.2.2 hf⟩)))
      (Q := Q) (e := e) htQ) ?_
    rintro s1 ⟨hR1, hS1, hw1⟩
    obtain ⟨hk1, hq1, hkeep, hkT⟩ := sts_facts hk hq .restart
    have hon1 := (hO.coreKeep _ _ _ _ hSR hS1).onCore ht hon
    have hNQ := (hO.notQueued s σ t x hSR hk hblk.1).sts (specPtr t) (.tcb { x with tcbState := .restart }) (specPtr t)
    have z1 : SSzA σ (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .restart })) (specPtr t)) :=
      (ssz_updK_tcb σ _ _).trans (ssz_stsAct _ _)
    refine WP.spec_mono (WP.spec_and
      (hO.restartTail s1 _ t _ hR1 hS1 ht hk1 (Or.inr rfl) hq1 hon1 hNQ)
      (hF.restartTail s1 _ t _ hR1 hS1 ht hk1 (Or.inr rfl) hq1 hon1 hNQ)) ?_
    rintro s2 ⟨⟨hnf, σ', hm, hf2, hv, hS2⟩, hw2⟩
    rw [restartThreadIfNoFault_eq hk hf]
    refine ⟨hnf, σ', hm, hR1.frame hP hf2 hv, hS2, fun p y hy => hv.1 _ _ (hkeep p y hy),
      hkT.trans (KeepO.of_kview hv _), (epk_sts hk hn (Or.inl rfl)).trans (specRestartTail_epkA hm),
      z1.trans (specRestartTail_ssz _ hm), FpEA.trans hF.to0 hw1 z1 (FpEA.of_wr hw2), fun m n h o => ?_⟩
    have h1 := h.setBlk hk hblk.1 o (Or.inl rfl) (fun _ => hf)
    have o1 : OffCurA (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .restart })) (specPtr t)) m n (specPtr t) :=
      (o.updKA _ _).stsA _
    exact h1.restartTailA hk1 rfl o1 hm
  · rw [if_neg h0]
    have hf : x.tcbFault ≠ none := fun e => h0 (by rw [hi, hx.fault0.2 e]; unfold fl4_abi.consts.fault.NullFault; rfl)
    have hcode : sched.TS_INACTIVE.val = tsCode .inactive := by unfold sched.TS_INACTIVE; rfl
    refine WP.spec_mono (set_thread_state_sigE hO hF.to0 hP hSR s σ hR (WritesIn.refl _ _) (EpStep.refl _) ht hk hq
      .inactive (by decide) sched.TS_INACTIVE hcode (NoBlockE.updT hk _ (Or.inr (Or.inr ⟨rfl, hblk.1, hblk.2.1⟩)))
      (Q := Q) (e := e) htQ) ?_
    rintro s1 ⟨hR1, hS1, hw1⟩
    obtain ⟨-, -, hkeep, hkT⟩ := sts_facts hk hq .inactive
    rw [restartThreadIfNoFault_fault hk hf]
    exact ⟨fun h => h, _, rfl, hR1, hS1, hkeep, hkT, epk_sts hk hn (Or.inr rfl),
      (ssz_updK_tcb σ _ _).trans (ssz_stsAct _ _), hw1, fun m n h o => h.setBlk hk hblk.1 o (Or.inr rfl) (fun e => by cases e)⟩

end Fl4

end

end Fl4ProofsA64.P3.Endp

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

/-! ## The loop -/

section LoopF
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

/-- What the loop carries from its entry `(σ0, s0)` to `(σ', s)`. -/
structure LKeepA (st : machine.Store S) [L : LawfulStore st] (R : Set U64)
    (Wr : Fl4SpecA64.State Unit → S → U64 → Prop) (Q : Set U64) (e : U64) (σ0 : Fl4SpecA64.State Unit) (s0 : S)
    (σ' : Fl4SpecA64.State Unit) (s : S) : Prop where
  keep : EpSpecKeepA σ0 σ'
  sz : SSzA σ0 σ'
  fp : FpEA st R Wr Q e σ0 s0 s
  inv : ∀ m n, LoopInvA σ0 m n → LoopInvA σ' m n

theorem LKeepA.refl {Q : Set U64} {e : U64} (σ : Fl4SpecA64.State Unit) (s : S) : LKeepA st R Wr Q e σ s σ s :=
  ⟨EpSpecKeepA.refl σ, SSzA.refl σ, FpEA.refl σ s, fun _ _ h => h⟩

variable (st T E R Bf SR Wr) in
/-- `AInv` with the keep from the loop's entry and the remaining queue inside `Q`. -/
def AInvF (Q : Set U64) (e : U64) (σ0 : Fl4SpecA64.State Unit) (s0 : S) (q0 : List Fl4SpecA64.ObjRef)
    (x : S × U64 × U64) : Prop :=
  ∃ σ' y, ∃ rest : List U64, EpStateRel T E R Bf (L.mem x.1) σ' ∧ SR x.1 σ' ∧
    σ'.kheap (specPtr e) = some (.endpoint y) ∧ y.epQueue = rest.map specPtr ∧ x.2.1 = rest.headD 0#u64 ∧
    rest.length ≤ x.2.2.val ∧ (∀ t ∈ rest, RepOKA σ' (specPtr t)) ∧
    (∀ t ∈ rest, t ∈ T → L.mem x.1 (affA t) = L.cpu x.1) ∧
    (∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rra e) (rest.map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).1) ∧
    ((Fl4Spec.NonDet.mapMx (rra e) q0 σ0).2 → (Fl4Spec.NonDet.mapMx (rra e) (rest.map specPtr) σ').2) ∧
    LKeepA st R Wr Q e σ0 s0 σ' x.1 ∧ (∀ t ∈ rest, t ∈ Q)

/-- The restart of the dequeued head from the state `σr` the dequeue (and the reply unlink) left, re-establishing the
invariant (a separate declaration, see `restart_spine`; gen 6: from any such `σr` with `RestartOK`). -/
theorem all_tailF (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr) (hP : EPlaced T E R Bf)
    {Q : Set U64} {e : U64} (he : e ∈ E) (σ0 : Fl4SpecA64.State Unit) (s0 : S) (q0 : List Fl4SpecA64.ObjRef) {s s1 : S} {σ' σr : Fl4SpecA64.State Unit}
    {y : Fl4SpecA64.Endpoint} {rest' : List U64} {t0 nx fuel1 : U64}
    (hR : EpStateRel T E R Bf (L.mem s) σ') (hky : σ'.kheap (specPtr e) = some (.endpoint y))
    (hq : y.epQueue = (t0 :: rest').map specPtr) (hnd : (t0 :: rest').Nodup) (ht0T : t0 ∈ T)
    (hRr : EpStateRel T E R Bf (L.mem s1) σr) (hSr : SR s1 σr) {xr : Fl4SpecA64.Tcb}
    (hktr : σr.kheap (specPtr t0) = some (.tcb xr)) (hok : RestartOK σr (specPtr t0) xr)
    (hqr : ∀ e' ∈ E, ∀ z, σr.kheap (specPtr e') = some (.endpoint z) → specPtr t0 ∉ z.epQueue)
    (hkyr : σr.kheap (specPtr e) = some (.endpoint (epDeq y (specPtr t0)))) (hkTr : KeepO σ' σr (specPtr t0))
    (hrr : Fl4SpecA64.removeAndRestartEpQueuedThread (Z := Unit) (specPtr t0) (specPtr e) σ' =
      Fl4SpecA64.restartThreadIfNoFault (specPtr t0) σr)
    (hrep : ∀ t ∈ t0 :: rest', RepOKA σ' (specPtr t))
    (hnx : nx = rest'.headD 0#u64) (hlen : rest'.length ≤ fuel1.val)
    (hon : ∀ t ∈ t0 :: rest', t ∈ T → L.mem s1 (affA t) = L.cpu s1)
    (hinc : ∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rra e) ((t0 :: rest').map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).1)
    (hfail : (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).2 →
      (Fl4Spec.NonDet.mapMx (rra e) ((t0 :: rest').map specPtr) σ').2)
    (K : LKeepA st R Wr Q e σ0 s0 σr s1) (hoc : ∀ m n, LoopInvA σ0 m n → OffCurA σr m n (specPtr t0))
    (hn : ((∀ n, xr.tcbState ≠ .blockedOnNotification n) ∧ ∀ r, xr.tcbState ≠ .blockedOnReply r)) (hqs : ∀ t ∈ t0 :: rest', t ∈ Q) :
    (do
      let s3 ← endpoint.restart_thread_if_no_fault st s1 t0
      ok (ControlFlow.cont (s3, nx, fuel1) : ControlFlow (S × U64 × U64) S)) ⦃ r =>
      ∃ x' : S × U64 × U64, r = (ControlFlow.cont x' : ControlFlow (S × U64 × U64) S) ∧
        AInvF st T E R Bf SR Wr Q e σ0 s0 q0 x' ∧ x'.2.2 = fuel1 ⦄ := by
  have hrq : (epDeq y (specPtr t0)).epQueue = rest'.map specPtr := by
    rw [epDeq_queue, hq, removeAll_map hnd, List.erase_cons_head]
  refine WP.spec_bind (restart_sigE hO hF hP s1 σr hRr hSr ht0T hktr hqr hok (hon t0 List.mem_cons_self ht0T) hn
    (Q := Q) (e := e) (hqs t0 List.mem_cons_self)) ?_
  rintro s2 ⟨hnf, σ'', hres, hR2, hS2, hkeep, hkT, hK, hZ, hW, hI⟩
  rw [WP.spec_ok]
  refine ⟨_, rfl, ⟨σ'', epDeq y (specPtr t0), rest', hR2, hS2, hkeep _ _ hkyr, hrq, hnx, hlen, ?_,
    fun t ht hT => (hO.coreKeep _ _ _ _ hSr hS2).onCore hT (hon t (List.mem_cons_of_mem _ ht) hT),
    fun z hz => hinc z (mapMx_cons_mem (g := rra e) (l := rest'.map specPtr)
      (by simp only [rra]; rw [hrr]; exact hres) z hz),
    fun hw => Det.detAt_bind_fail ((Det.det_removeAndRestartEp _ _).at σ')
      (by rw [hrr]; exact hnf)
      (by rw [hrr]; exact hres) (hfail hw),
    ⟨K.keep.trans hK, K.sz.trans hZ, FpEA.trans hF.to0 K.fp K.sz hW,
      fun m n h => hI m n (K.inv m n h) (hoc m n h)⟩,
    fun t ht => hqs t (List.mem_cons_of_mem _ ht)⟩, rfl⟩
  intro t ht
  have htt : t ≠ t0 := fun e' => (List.nodup_cons.1 hnd).1 (e' ▸ ht)
  have htT : t ∈ T := (hR.at_ep he hky).blocked (by rw [hq]; exact List.mem_map_of_mem (List.mem_cons_of_mem _ ht)) |>.1
  obtain ⟨z, hz, -⟩ := hR.tcb t htT
  exact (hrep t (List.mem_cons_of_mem _ ht)).of_keepO (hkTr.trans hkT) (fun h => htt (specPtr_inj h)) hz

/-- (gen 6, ruling (a)) **The restart of a receiver after `reply_unlink`**, from the `stsAct` state the unlink leaves
(a separate declaration): `SchedOpsEA.rd` before the unlink (the receiver in `inClassR`) gives `RelIfBound`, carried
across the reply word and the state word (`RelIfBound.keep`), so `Inactive → Restart` is `NoBlockE`'s branch 2. -/
theorem all_replyF (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr) (hP : EPlaced T E R Bf)
    {Q : Set U64} {e : U64} (he : e ∈ E) (σ0 : Fl4SpecA64.State Unit) (s0 : S) (q0 : List Fl4SpecA64.ObjRef) {s s3 : S} {σ' : Fl4SpecA64.State Unit}
    {y : Fl4SpecA64.Endpoint} {rest' : List U64} {t0 nx fuel1 : U64}
    (hR : EpStateRel T E R Bf (L.mem s) σ') (hky : σ'.kheap (specPtr e) = some (.endpoint y))
    (hq : y.epQueue = (t0 :: rest').map specPtr) (hnd : (t0 :: rest').Nodup) (ht0T : t0 ∈ T)
    {xt : Fl4SpecA64.Tcb} (hkt : σ'.kheap (specPtr t0) = some (.tcb xt)) {ep : Fl4SpecA64.ObjRef}
    {d : Fl4SpecA64.ReceiverPayload} {i : U64} (hst : xt.tcbState = .blockedOnReceive ep (some (specPtr i)) d)
    {xr : Fl4SpecA64.Reply} (hkr : σ'.kheap (specPtr i) = some (.reply xr)) (hback : xr.replyTcb = some (specPtr t0))
    (hdq : Fl4SpecA64.tcbEpDequeue (Z := Unit) (specPtr t0) (specPtr e) σ' =
      ({((), updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0))))}, False))
    (hrel : RelIfBound (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))) (specPtr t0))
    (hq1 : ∀ e' ∈ E, ∀ z, (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr e') =
      some (.endpoint z) → specPtr t0 ∉ z.epQueue)
    (hR3 : EpStateRel T E R Bf (L.mem s3) (stsAct (updK (updK (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0))))
      (specPtr i) (.reply { xr with replyTcb := none })) (specPtr t0) (.tcb { xt with tcbState := .inactive })) (specPtr t0)))
    (hS3 : SR s3 (stsAct (updK (updK (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0))))
      (specPtr i) (.reply { xr with replyTcb := none })) (specPtr t0) (.tcb { xt with tcbState := .inactive })) (specPtr t0)))
    (hrep : ∀ t ∈ t0 :: rest', RepOKA σ' (specPtr t))
    (hnx : nx = rest'.headD 0#u64) (hlen : rest'.length ≤ fuel1.val)
    (hon : ∀ t ∈ t0 :: rest', t ∈ T → L.mem s3 (affA t) = L.cpu s3)
    (hinc : ∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rra e) ((t0 :: rest').map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).1)
    (hfail : (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).2 →
      (Fl4Spec.NonDet.mapMx (rra e) ((t0 :: rest').map specPtr) σ').2)
    (K : LKeepA st R Wr Q e σ0 s0 (stsAct (updK (updK (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0))))
      (specPtr i) (.reply { xr with replyTcb := none })) (specPtr t0) (.tcb { xt with tcbState := .inactive }))
      (specPtr t0)) s3)
    (hoc : ∀ m n, LoopInvA σ0 m n → OffCurA (stsAct (updK (updK (updK σ' (specPtr e)
      (.endpoint (epDeq y (specPtr t0)))) (specPtr i) (.reply { xr with replyTcb := none })) (specPtr t0)
      (.tcb { xt with tcbState := .inactive })) (specPtr t0)) m n (specPtr t0))
    (hqs : ∀ t ∈ t0 :: rest', t ∈ Q) :
    (do
      let s4 ← endpoint.restart_thread_if_no_fault st s3 t0
      ok (ControlFlow.cont (s4, nx, fuel1) : ControlFlow (S × U64 × U64) S)) ⦃ r =>
      ∃ x' : S × U64 × U64, r = (ControlFlow.cont x' : ControlFlow (S × U64 × U64) S) ∧
        AInvF st T E R Bf SR Wr Q e σ0 s0 q0 x' ∧ x'.2.2 = fuel1 ⦄ := by
  have hte : specPtr t0 ≠ specPtr e := by intro h; rw [h, hky] at hkt; cases hkt
  have hie : specPtr i ≠ specPtr e := by intro h; rw [h, hky] at hkr; cases hkr
  have hit : specPtr i ≠ specPtr t0 := by intro h; rw [h, hkt] at hkr; cases hkr
  have hktd : (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr t0) = some (.tcb xt) := by
    rw [updK_kheap, Function.update_of_ne hte, hkt]
  have hkrd : (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr i) = some (.reply xr) := by
    rw [updK_kheap, Function.update_of_ne hie, hkr]
  have hk3 : (updK (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))) (specPtr i)
      (.reply { xr with replyTcb := none })).kheap (specPtr t0) = some (.tcb xt) := by
    rw [updK_kheap, Function.update_of_ne hit.symm, hktd]
  obtain ⟨hk4, hq4, hkeep4, hkT4⟩ := sts_facts hk3 (notq_updR (E := E) hq1 i { xr with replyTcb := none }) .inactive
  exact all_tailF hO hF hP he σ0 s0 q0 hR hky hq hnd ht0T hR3 hS3 hk4 (unlink_ok (i := i) (xr := xr) hktd hrel) hq4
    (hkeep4 _ _ (by rw [updK_kheap, Function.update_of_ne hie.symm, updK_kheap, Function.update_self]))
    (((KeepO.updE hky _ _).trans (KeepO.updR hkrd hback _)).trans hkT4)
    (rra_reply hdq hktd hst (replyUnlinkTcb_eq hkrd hback hktd hst)) hrep hnx hlen hon hinc hfail
    K hoc ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩ hqs

/-- **One dequeue-and-restart step of the loop** (FL4's step after the successor read; gen 6: a receiver holding a
reply object too, `RepOKA`). -/
theorem all_deqF (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr) (hP : EPlaced T E R Bf)
    {Q : Set U64} {e : U64} (he : e ∈ E) (σ0 : Fl4SpecA64.State Unit) (s0 : S) (q0 : List Fl4SpecA64.ObjRef) {s : S} {σ' : Fl4SpecA64.State Unit}
    {y : Fl4SpecA64.Endpoint} {rest' : List U64} {t0 nx fuel1 : U64}
    (hR : EpStateRel T E R Bf (L.mem s) σ') (hSR : SR s σ') (hky : σ'.kheap (specPtr e) = some (.endpoint y))
    (hq : y.epQueue = (t0 :: rest').map specPtr)
    (hQ : QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) (t0 :: rest')) (ht0T : t0 ∈ T) {xt : Fl4SpecA64.Tcb}
    (hkt : σ'.kheap (specPtr t0) = some (.tcb xt)) (hbe : L.mem s (tBlockA t0) = e)
    (hc : tsCode xt.tcbState = 3 ∨ tsCode xt.tcbState = 4)
    (hrep : ∀ t ∈ t0 :: rest', RepOKA σ' (specPtr t))
    (hnx : nx = rest'.headD 0#u64) (hlen : rest'.length ≤ fuel1.val)
    (hon : ∀ t ∈ t0 :: rest', t ∈ T → L.mem s (affA t) = L.cpu s)
    (hinc : ∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rra e) ((t0 :: rest').map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).1)
    (hfail : (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).2 →
      (Fl4Spec.NonDet.mapMx (rra e) ((t0 :: rest').map specPtr) σ').2)
    (K : LKeepA st R Wr Q e σ0 s0 σ' s) (hqs : ∀ t ∈ t0 :: rest', t ∈ Q) :
    (do
      let s1 ← endpoint.ep_dequeue st s e t0
      let i ← obj.Tcb.state st t0 s1
      let s2 ←
        if i = sched.TS_BLOCKED_ON_RECV
        then
          do
          let i1 ← obj.Tcb.reply_obj st t0 s1
          if i1 != 0#u64
          then ipc.reply_unlink st s1 i1 t0
          else ok s1
        else ok s1
      let s3 ← endpoint.restart_thread_if_no_fault st s2 t0
      ok (ControlFlow.cont (s3, nx, fuel1) : ControlFlow (S × U64 × U64) S)) ⦃ r =>
      ∃ x' : S × U64 × U64, r = (ControlFlow.cont x' : ControlFlow (S × U64 × U64) S) ∧
        AInvF st T E R Bf SR Wr Q e σ0 s0 q0 x' ∧ x'.2.2 = fuel1 ⦄ := by
  have hd : specPtr t0 ∈ y.epQueue := by rw [hq]; simp
  refine WP.spec_bind (WP.spec_and (ep_dequeue_rel hO hP s σ' hR hSR he hky hd)
    (ep_dequeue_sigE hP s he t0 (t0 :: rest') hQ List.mem_cons_self (Q := Q) hqs)) ?_
  rintro s1 ⟨⟨hdq, hR1, hS1, hA1⟩, hw1⟩
  have hte : specPtr t0 ≠ specPtr e := by intro h; rw [h, hky] at hkt; cases hkt
  have hktd : (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr t0) = some (.tcb xt) := by
    rw [updK_kheap, Function.update_of_ne hte, hkt]
  have hkyd : (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr e) =
      some (.endpoint (epDeq y (specPtr t0))) := by rw [updK_kheap, Function.update_self]
  have hta := hP.tcb t0 ht0T
  have hb1 : L.mem s1 (tBlockA t0) = e := (hA1 _ (a_blk hta).1 ⟨t0, ht0T, (a_blk hta).2⟩).trans hbe
  have hx1 := hR1.at_tcb ht0T hktd
  have hq1 := dequeued_not_queued hR1 he hb1 hkyd (epDeq_not_mem hq hQ.nodup t0)
  have hblk := blk_of_code hc
  have K1 : LKeepA st R Wr Q e σ0 s0 (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))) s1 :=
    ⟨K.keep.trans (EpSpecKeepA.of_upd hky ⟨_, rfl⟩), K.sz.trans (ssz_of_epStep (EpStep.ep hky)),
      FpEA.trans hF.to0 K.fp K.sz (FpEA.of_sw hw1), fun m n h => (K.inv m n h).updEp hky⟩
  have oc1 : ∀ m n, LoopInvA σ0 m n → OffCurA (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))) m n
      (specPtr t0) := fun m n h => (K1.inv m n h).offCur hktd hc
  have hnn : (∀ n, xt.tcbState ≠ .blockedOnNotification n) ∧ ∀ r, xt.tcbState ≠ .blockedOnReply r :=
    ⟨(fun n h => by rw [h] at hc; simp [tsCode] at hc), (fun r h => by rw [h] at hc; simp [tsCode] at hc)⟩
  have hcont := fun (hro : Fl4SpecA64.replyObject xt.tcbState = none) =>
    all_tailF hO hF hP he σ0 s0 q0 hR hky hq hQ.nodup ht0T hR1 hS1 hktd (RestartOK.of_blk hblk) hq1 hkyd
      (KeepO.updE hky _ _) (rra_eq hdq hktd hro) hrep hnx hlen
      (fun t ht hT => (hO.coreKeep _ _ _ _ hSR hS1).onCore hT (hon t ht hT)) hinc hfail K1 oc1 hnn hqs
  step with obj.Tcb.state.spec as ⟨i, hi⟩
  by_cases hr : i = sched.TS_BLOCKED_ON_RECV
  · simp only [hr, ↓reduceIte]
    have h3 : tsCode xt.tcbState = 3 := by
      rw [← hx1.st, ← hi, hr]; unfold sched.TS_BLOCKED_ON_RECV; rfl
    obtain ⟨e', r', d, hst⟩ := tsCode_three h3
    have hrec := hx1.recv e' r' d hst
    step with obj.Tcb.reply_obj.spec as ⟨i1, hi1⟩
    have hi1' : i1 = L.mem s1 (tReplyA t0) := hi1
    by_cases hi0 : i1 = 0#u64
    · have hro : r' = none := by rw [← hrec.1, ← hi1', hi0, optRef_zero]
      simp only [hi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
      exact hcont (by rw [hst, hro]; rfl)
    · have hro : r' = some (specPtr i1) := by rw [← hrec.1, ← hi1', optRef_ne hi0]
      subst hro
      have hiR : i1 ∈ R := by rw [hi1']; exact hrec.2 (by simp)
      obtain ⟨xr, hkr, hback⟩ := hrep t0 (by simp) xt hkt _ _ d hst
      have hie : specPtr i1 ≠ specPtr e := by intro h; rw [h, hky] at hkr; cases hkr
      have hkr1 : (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr i1) = some (.reply xr) := by
        rw [updK_kheap, Function.update_of_ne hie, hkr]
      have hrel := hO.rd _ _ _ _ hS1 hktd (Or.inr (Or.inr (Or.inr ⟨_, _, _, hst⟩)))
      have hnz : (i1 != 0#u64) = true := by simpa using hi0
      simp only [hnz, ↓reduceIte]
      refine WP.spec_bind (reply_unlink_sigE hO hF.to0 hP hS1 hR1 (WritesIn.refl _ _) (EpStep.refl _) ht0T hktd hktd
        (OnlyT.refl _ _) ⟨hblk.2, hblk.1.ne_idle hblk.2⟩ hq1 hiR hkr1 (Q := Q) (e := e)
        (hqs t0 List.mem_cons_self)) ?_
      rintro s3 ⟨hR3, hS3, hw3⟩
      have hit : specPtr i1 ≠ specPtr t0 := by intro h; rw [h, hktd] at hkr1; cases hkr1
      have hk3 : (updK (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))) (specPtr i1)
          (.reply { xr with replyTcb := none })).kheap (specPtr t0) = some (.tcb xt) := by
        rw [updK_kheap, Function.update_of_ne hit.symm, hktd]
      have o3 : ∀ m n, LoopInvA σ0 m n → OffCurA (updK (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0))))
          (specPtr i1) (.reply { xr with replyTcb := none })) m n (specPtr t0) := fun m n h =>
        (oc1 m n h).updKA _ _
      have K3 : LKeepA st R Wr Q e σ0 s0 (stsAct (updK (updK (updK σ' (specPtr e)
          (.endpoint (epDeq y (specPtr t0)))) (specPtr i1) (.reply { xr with replyTcb := none })) (specPtr t0)
          (.tcb { xt with tcbState := .inactive })) (specPtr t0)) s3 :=
        ⟨K1.keep.trans ((EpSpecKeepA.of_upd hkr1 (o' := .reply { xr with replyTcb := none }) ⟨_, rfl, rfl⟩).trans
            (epk_sts hk3 hnn (Or.inr rfl))),
          K1.sz.trans ((ssz_updK_reply _ _ _).trans ((ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _))),
          FpEA.trans hF.to0 K1.fp K1.sz hw3,
          fun m n h => ((K1.inv m n h).updReply hkr1).setBlk hk3 hblk.2 (o3 m n h) (Or.inr rfl) (fun e => by cases e)⟩
      refine all_replyF hO hF hP he σ0 s0 q0 hR hky hq hQ.nodup ht0T hkt hst hkr hback hdq hrel hq1 hR3 hS3 hrep hnx
        hlen (fun t ht hT => (hO.coreKeep _ _ _ _ hSR hS3).onCore hT (hon t ht hT)) hinc hfail K3
        (fun m n h => ((o3 m n h).updKA _ _).stsA _) hqs
  · simp only [hr, ↓reduceIte, bind_ok]
    refine hcont ?_
    rcases hc with h3 | h4
    · exact absurd (UScalar.eq_of_val_eq (by rw [hi, hx1.st, h3]; unfold sched.TS_BLOCKED_ON_RECV; rfl)) hr
    · obtain ⟨e', d, hst⟩ := tsCode_four h4; rw [hst]; rfl

set_option maxHeartbeats 4000000 in
/-- **The loop of `cancel_all_ipc`** on `EpStateRel ∧ SR`. -/
theorem all_loopF (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr) (hP : EPlaced T E R Bf)
    {Q : Set U64} {e : U64} (he : e ∈ E) (σ0 : Fl4SpecA64.State Unit) (s0 : S) (q0 : List Fl4SpecA64.ObjRef)
    (x0 : S × U64 × U64) (h0 : AInvF st T E R Bf SR Wr Q e σ0 s0 q0 x0) :
    endpoint.cancel_all_ipc_loop st x0.1 e x0.2.1 x0.2.2 ⦃ s' => ¬ (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).2 ∧
      ∃ σf, ((), σf) ∈ (Fl4Spec.NonDet.mapMx (rra e) q0 σ0).1 ∧ EpStateRel T E R Bf (L.mem s') σf ∧ SR s' σf ∧
        LKeepA st R Wr Q e σ0 s0 σf s' ⦄ := by
  unfold endpoint.cancel_all_ipc_loop
  apply loop.spec_decr_nat (measure := fun x : S × U64 × U64 => x.2.2.val)
    (inv := AInvF st T E R Bf SR Wr Q e σ0 s0 q0) _ _ x0 ?_ h0
  rintro ⟨s, t, fuel⟩ ⟨σ', y, rest, hR, hSR, hky, hq, ht, hlen, hrep, hon, hinc, hfail, K, hqs⟩
  simp only at hR hSR hky hq ht hlen hrep hon hinc hfail K hqs ⊢
  have hEP := hR.at_ep he hky
  obtain ⟨xs, hQ, hxs, hB⟩ := hEP.queue
  have hxs' : xs = rest := by
    rw [hq] at hxs
    exact (List.map_injective_iff.2 (fun a b h => specPtr_inj h) hxs).symm
  subst hxs'
  unfold endpoint.cancel_all_ipc_loop.body
  step with obj.Tcb.is_null.spec as ⟨bn, hbn⟩
  cases xs with
  | nil =>
    simp only [List.headD_nil] at ht
    subst ht
    simp only [hbn, decide_true, ↓reduceIte, WP.spec_ok]
    exact ⟨fun h => hfail h, σ', hinc _ rfl, hR, hSR, K⟩
  | cons t0 rest' =>
    simp only [List.headD_cons] at ht
    subst t
    obtain ⟨ht0T, ht00, hf0⟩ := cursor_facts hP hQ hlen
    simp only [hbn, ht00, decide_false, Bool.false_eq_true, ↓reduceIte, hf0]
    step as ⟨fuel1, hfuel1⟩
    have hseg := hQ.seg
    rw [show t0 :: rest' = [] ++ t0 :: rest' from rfl, Seg_mid] at hseg
    obtain ⟨-, -, hnext, -⟩ := hseg
    unfold tcbqueue.next_of
    step with tcbqueue.next.spec as ⟨nx, hnx⟩
    try simp only [bind_ok]
    obtain ⟨hbe, hc⟩ := hB t0 (by simp)
    obtain ⟨xt, hkt, hxt⟩ := hR.tcb t0 ht0T
    refine WP.spec_mono (all_deqF hO hF hP he σ0 s0 q0 hR hSR hky hq hQ ht0T hkt hbe (by rw [← hxt.st]; exact hc) hrep (by rw [hnx, hnext])
      (by rw [hfuel1]; simp only [List.length_cons] at hlen; scalar_tac) hon hinc hfail K hqs) ?_
    rintro r ⟨x', rfl, hI, hf⟩
    exact ⟨hI, by rw [hf, hfuel1]; scalar_tac⟩

set_option maxHeartbeats 4000000 in
/-- **`cancel_all_ipc` refines `cancel_all_ipc`** on `EpStateRel ∧ SR`, the spec not failing, for an endpoint each of
whose queued threads has `RepOKA` (`hrep`; gen 6: receivers holding a reply object included). -/
theorem cancel_all_relF (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf)
    (s : S) (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {e : U64} (he : e ∈ E)
    (hrep : ∀ y, σ.kheap (specPtr e) = some (.endpoint y) → ∀ t ∈ y.epQueue, RepOKA σ t)
    (hon : ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → ∀ t ∈ T, specPtr t ∈ z.epQueue →
      L.mem s (affA t) = L.cpu s)
    {Q : Set U64} (hQs : ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → ∀ t ∈ T, specPtr t ∈ z.epQueue → t ∈ Q) :
    endpoint.cancel_all_ipc st s e ⦃ s' => ¬ (Fl4SpecA64.cancelAllIpc (Z := Unit) (specPtr e) σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.cancelAllIpc (Z := Unit) (specPtr e) σ).1 ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧ LKeepA st R Wr Q e σ s σ' s' ⦄ := by
  obtain ⟨y, hky, hEP⟩ := hR.ep e he
  unfold endpoint.cancel_all_ipc
  step with obj.Ep.state.spec as ⟨i, hi⟩
  rw [epState_eq] at hi
  by_cases hid : y = .idleEP
  · subst hid
    have h0 : i = obj.EP_IDLE := by rw [hi, hEP.1, ep_state_vals.1]
    have hsp : Fl4SpecA64.cancelAllIpc (Z := Unit) (specPtr e) σ = ({((), σ)}, False) := by
      unfold Fl4SpecA64.cancelAllIpc
      rw [nd_bind_one (getEndpoint_eq hky)]
      rfl
    simp only [h0, ↓reduceIte, WP.spec_ok]
    exact ⟨by rw [hsp]; exact fun h => h, σ, by rw [hsp]; rfl, hR, hSR, LKeepA.refl σ s⟩
  have hsp : Fl4SpecA64.cancelAllIpc (Z := Unit) (specPtr e) σ =
      (Fl4Spec.NonDet.mapMx (rra e) y.epQueue >>= fun _ => Fl4SpecA64.rescheduleRequired) σ := by
    unfold Fl4SpecA64.cancelAllIpc
    rw [nd_bind_one (getEndpoint_eq hky)]
    cases y with
    | idleEP => exact absurd rfl hid
    | sendEP q => exact nd_pure_bind' _ _ _
    | recvEP q => exact nd_pure_bind' _ _ _
  have h0 : i ≠ obj.EP_IDLE := by
    rw [hi]
    cases y with
    | idleEP => exact absurd rfl hid
    | sendEP q => rw [hEP.1, ep_state_vals.1]; decide
    | recvEP q => rw [hEP.1, ep_state_vals.1]; decide
  simp only [h0, ↓reduceIte]
  obtain ⟨xs, hQ, hqx, -⟩ := hEP.queue
  step with endpoint.get_queue.spec as ⟨qq, hqq⟩
  have hfuel : layout.WALK_FUEL.val = 2 ^ 64 - 1 := by simp [layout.WALK_FUEL, U64.rMax]
  have hI0 : AInvF st T E R Bf SR Wr Q e σ s y.epQueue (s, qq.head, layout.WALK_FUEL) :=
    ⟨σ, y, xs, hR, hSR, hky, hqx, by rw [hqq, epQ_eq, hQ.head], by rw [hfuel]; exact len_le_max xs hQ.nodup (hQ.ne0 hP.tcb),
      fun t ht => hrep y hky _ (by rw [hqx]; exact List.mem_map_of_mem ht),
      fun t ht hT => hon y hky t hT (by rw [hqx]; exact List.mem_map_of_mem ht),
      fun z hz => by rw [hqx]; exact hz, fun h => by rw [← hqx]; exact h, LKeepA.refl σ s,
      fun t ht => hQs y hky t (hQ.mem t ht) (by rw [hqx]; exact List.mem_map_of_mem ht)⟩
  refine WP.spec_bind (all_loopF hO hF hP he σ s y.epQueue _ hI0) ?_
  rintro s1 ⟨hnf, σf, hmf, hRf, hSf, Kf⟩
  refine WP.spec_mono (WP.spec_and (hO.reschedule s1 σf hRf hSf) (hF.reschedule s1 σf hRf hSf)) ?_
  rintro s2 ⟨⟨hnr2, σr, hrs, hf2, hv2, hS2⟩, hw2⟩
  refine ⟨?_, σr, ?_, hRf.frame hP hf2 hv2, hS2, Kf.keep.trans (rescheduleRequired_epkA hrs),
    Kf.sz.trans (rescheduleRequired_ssz hrs), FpEA.trans hF.to0 Kf.fp Kf.sz (FpEA.of_wr hw2),
    fun m n h => (Kf.inv m n h).reschedule hrs⟩
  · rw [hsp]
    exact fun h => hnr2 (Det.detAt_bind_fail
      ((Det.det_mapMx (fun a => Det.det_removeAndRestartEp a _) y.epQueue).at σ) hnf hmf h)
  rw [hsp]
  exact ⟨((), σf), hmf, hrs⟩

end LoopF

end

end Fl4ProofsA64.P3.Endp
