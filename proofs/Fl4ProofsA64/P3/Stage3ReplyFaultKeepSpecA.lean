/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **the spec keeps of a Reply to a faulted caller**, the sibling of
`replyLive_specKeepA` (spec only).

The fault tail of l4v's `do_reply_transfer` writes the caller's registers (`handle_fault_reply`), clears its fault,
sets it `Restart` or `Inactive` and runs the SC tail. Clearing the fault is not a keep (`SIKA`, `IpcKeepA` keep every
TCB's fault), so the keeps are stated from the pre-state with the caller's fault cleared (`faultClrA`): `SIKA.clrA`
carries the steps before the clear over to that state.

* `faultClrA`, `SIKA.clrA`, `SInvXA.ofFaultClr`, `SIdleA.ofFaultClr`, `SIKA.sinvQA`.
* **`replyFault_specKeepA`**: `IpcKeepA (faultClrA σ t x) σ5`, `SInvXA`, `SIdleA`, `SchedValidA`, `QSendA`, `RepSubA`,
  the user-memory frame (no user byte written), and the tail's `kheap` / memory.

Case selector (no named premise): the caller's timeout handler is no endpoint cap. Facts the arm takes from its
scheduler relation: `hD3` (ready queues match the domains and priorities), `hidle4` (an `Inactive` caller is in no
ready queue and is not the switch target). New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyKeepSpecA
import Fl4ProofsA64.P3.EpFaultReplyA

namespace Fl4ProofsA64.P3.Sched
open Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4SpecA64

noncomputable section

/-- The state with the fault of the TCB `x` at `t` cleared. -/
def faultClrA (σ : State Unit) (t : ObjRef) (x : Tcb) : State Unit :=
  { σ with kheap := Function.update σ.kheap t (some (.tcb { x with tcbFault := none })) }

section Clr
variable {σ : State Unit} {t : ObjRef} {x : Tcb}

theorem faultClrA_at : (faultClrA σ t x).kheap t = some (.tcb { x with tcbFault := none }) :=
  Function.update_self ..

theorem faultClrA_ne {p : ObjRef} (h : p ≠ t) : (faultClrA σ t x).kheap p = σ.kheap p :=
  Function.update_of_ne h ..

theorem faultClrA_tcb (hk : σ.kheap t = some (.tcb x)) {p : ObjRef} {y : Tcb} (e : σ.kheap p = some (.tcb y)) :
    ∃ y', (faultClrA σ t x).kheap p = some (.tcb y') ∧ y'.tcbState = y.tcbState ∧
      y'.tcbSchedContext = y.tcbSchedContext ∧ y'.tcbArch = y.tcbArch ∧ y'.tcbVtable = y.tcbVtable := by
  by_cases h : p = t
  · subst h
    rw [hk] at e
    cases e
    exact ⟨_, faultClrA_at, rfl, rfl, rfl, rfl⟩
  · exact ⟨y, by rw [faultClrA_ne h]; exact e, rfl, rfl, rfl, rfl⟩

theorem faultClrA_tcbB (hk : σ.kheap t = some (.tcb x)) {p : ObjRef} {y' : Tcb}
    (e : (faultClrA σ t x).kheap p = some (.tcb y')) :
    ∃ y, σ.kheap p = some (.tcb y) ∧ y'.tcbState = y.tcbState := by
  by_cases h : p = t
  · subst h
    rw [faultClrA_at] at e
    cases e
    exact ⟨x, hk, rfl⟩
  · exact ⟨y', by rwa [faultClrA_ne h] at e, rfl⟩

theorem faultClrA_sc (hk : σ.kheap t = some (.tcb x)) {p : ObjRef} {y : SchedContext} {k : Nat} :
    (faultClrA σ t x).kheap p = some (.schedContext y k) ↔ σ.kheap p = some (.schedContext y k) := by
  by_cases h : p = t
  · subst h
    rw [faultClrA_at, hk]
    simp
  · rw [faultClrA_ne h]

theorem SInvXA.ofFaultClr {m : McState} {n : Nat} (h : SInvXA σ m n) (hk : σ.kheap t = some (.tcb x)) :
    SInvXA (faultClrA σ t x) m n := by
  have tcbK := fun p y (e : σ.kheap p = some (.tcb y)) => faultClrA_tcb hk e
  refine
    { mc := h.mc
      view := h.view
      curTcb := by
        obtain ⟨y, e⟩ := h.curTcb
        obtain ⟨y', e', -⟩ := tcbK _ y e
        exact ⟨y', e'⟩
      idleTcb := by
        obtain ⟨y, e, e2⟩ := h.idleTcb
        obtain ⟨y', e', f, -⟩ := tcbK _ y e
        exact ⟨y', e', f.trans e2⟩
      onlyIdle := fun p y e e2 => by
        obtain ⟨z, ez, f⟩ := faultClrA_tcbB hk e
        exact h.onlyIdle p z ez (f.symm.trans e2)
      idleSc := by
        obtain ⟨y, z, k, e1, e2, e3, e4⟩ := h.idleSc
        obtain ⟨y', e1', -, f, -⟩ := tcbK _ y e1
        exact ⟨y', z, k, e1', f.trans e2, (faultClrA_sc hk).2 e3, e4⟩
      curSc := by
        obtain ⟨y, k, e⟩ := h.curSc
        exact ⟨y, k, (faultClrA_sc hk).2 e⟩
      ctQ := h.ctQ
      idleQ := h.idleQ
      rq := fun d p y hy => by
        obtain ⟨z, e, e2⟩ := h.rq d p y hy
        obtain ⟨z', e', f, -⟩ := tcbK _ z e
        exact ⟨z', e', by rw [f]; exact e2⟩
      rls := fun y hy => by
        obtain ⟨z, e⟩ := h.rls y hy
        obtain ⟨z', e', -⟩ := tcbK _ z e
        exact ⟨z', e'⟩
      rpos := fun p y k e a => h.rpos p y k ((faultClrA_sc hk).1 e) a
      irqN := h.irqN.updTcbA hk rfl
      zc := fun u y e hs hr => by
        by_cases hu : u = t
        · subst hu; rw [faultClrA_at] at e; cases e; exact h.zc u x hk hs hr
        · rw [faultClrA_ne hu] at e; exact h.zc u y e hs hr
      rlsRun := fun u hr => by
        obtain ⟨z, e, r⟩ := h.rlsRun u hr
        obtain ⟨z', e', f, -⟩ := tcbK _ z e
        exact ⟨z', e', by rw [f]; exact r⟩
      curScReady := fun hc y k e ha => h.curScReady hc y k ((faultClrA_sc hk).1 e) ha
      faultSt := fun p y e hf => by
        by_cases hp : p = t
        · subst hp; rw [faultClrA_at] at e; cases e; exact absurd rfl hf
        · rw [faultClrA_ne hp] at e; exact h.faultSt p y e hf }

theorem SIdleA.ofFaultClr {m : McState} {n : Nat} (h : SIdleA σ m n) (hk : σ.kheap t = some (.tcb x)) :
    SIdleA (faultClrA σ t x) m n := by
  have vt : ∀ c < n, vtCapA (faultClrA σ t x) (m.idleThreadOf c) = some .nullCap ∧
      vcpuOfA (faultClrA σ t x) (m.idleThreadOf c) = none := by
    intro c hc
    obtain ⟨y, hy, -⟩ := h.f3 c hc
    obtain ⟨y', hy', -, -, fa, fv⟩ := faultClrA_tcb hk hy
    exact idleVtKeepA hy hy' fv (by rw [fa]) (h.idleSlot c hc) (h.idleBound c hc)
  have cap : ∀ sl, specCapAtA (faultClrA σ t x) sl = specCapAtA σ sl := by
    intro sl
    unfold specCapAtA
    by_cases e : sl.1 = t
    · rw [e, faultClrA_at, hk]
      rfl
    · rw [faultClrA_ne e]
  refine ⟨fun c hc => ?_, fun y k hy => h.f4 y k ((faultClrA_sc hk).1 hy),
    fun p y k hy ht => h.f5 p y k ((faultClrA_sc hk).1 hy) ht, h.f6.of_eq cap,
    fun y k hy => h.f7 y k ((faultClrA_sc hk).1 hy), fun c hc => (vt c hc).1, fun c hc => (vt c hc).2⟩
  obtain ⟨y, hy, hs⟩ := h.f3 c hc
  obtain ⟨y', hy', f, -⟩ := faultClrA_tcb hk hy
  exact ⟨y', hy', f.trans hs⟩

end Clr

/-- A step that keeps what `SIKA` keeps still does with the same thread's fault cleared on both sides. -/
theorem SIKA.clrA {i : ObjRef} {M N : ObjRef → Prop} {don : Bool} {σ σ' : State Unit} (R : SIKA i M N don σ σ')
    {t : ObjRef} {x y : Tcb} (hx : σ.kheap t = some (.tcb x)) (hy : σ'.kheap t = some (.tcb y)) :
    SIKA i M N don (faultClrA σ t x) (faultClrA σ' t y) := by
  refine ⟨?_, fun p => ?_, R.rq, R.rls, R.act, fun g => ?_⟩
  · have e := R.frame
    unfold faultClrA
    conv_lhs => rw [e]
  · by_cases h : p = t
    · subst h
      rw [faultClrA_at, faultClrA_at]
      have o := R.obj p
      rw [hx, hy] at o
      have key : TcbIpcA i M don p x y → TcbIpcA i M don p { x with tcbFault := none } { y with tcbFault := none } :=
        fun g => ⟨rfl, g.frame, g.buf, g.mcp, g.yt, g.caps, g.st, g.sc, g.vcpu, g.flags⟩
      cases o with
      | same => exact .same _
      | tcb _ _ g => exact .tcb _ _ (key g)
    · rw [faultClrA_ne h, faultClrA_ne h]
      exact R.obj p
  · obtain ⟨g0, g0c⟩ := g
    have g1 := R.rdy ⟨fun z k hz => g0 z k ((faultClrA_sc hx).2 hz),
      fun hc z k hz ha => g0c hc z k ((faultClrA_sc hx).2 hz) ha⟩
    exact ⟨fun z k hz => g1.1 z k ((faultClrA_sc hy).1 hz), fun hc z k hz ha => g1.2 hc z k ((faultClrA_sc hy).1 hz) ha⟩

/-- `SInvXA` across an `SIKA` step whose new queue members or switch targets, if any, are runnable. -/
theorem SIKA.sinvQA {σ σ' : State Unit} {M N : ObjRef → Prop} {don : Bool} {m : McState} {n : Nat}
    (R : SIKA σ.idleThread M N don σ σ')
    (h : SInvXA σ m n) (hMi : ∀ c < n, ¬ M (m.idleThreadOf c)) (hMI : ¬ M σ.idleThread)
    (hMq : ∀ y, M y → ∀ d p, y ∉ σ.readyQueues d p)
    (hN : ∀ y, N y → y ≠ σ.curThread ∧ y ≠ σ.idleThread ∧ (∀ c < n, m.idleThreadOf c ≠ y) ∧
      (((∃ d p, y ∈ σ'.readyQueues d p) ∨ σ'.schedulerAction = .switchThread y) →
        ∀ z, σ'.kheap y = some (.tcb z) → runnable z.tcbState = true))
    (hN' : ∀ y, N y → ∃ z, σ.kheap y = some (.tcb z))
    (hsw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hMrls : ∀ y, M y → y ∉ σ.releaseQueue)
    (hbind : don = true → ∀ t ∈ σ.releaseQueue, ∀ x x', σ.kheap t = some (.tcb x) → σ'.kheap t = some (.tcb x') →
      x.tcbSchedContext = x'.tcbSchedContext ∨ x'.tcbSchedContext = none)
    (hRdy : RdyA σ)
    (hMf : ∀ p, M p → ∀ x y, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb y) → y.tcbFault ≠ none →
      FaultStA y.tcbState) : SInvXA σ' m n := by
  let N' : ObjRef → Prop := fun y => N y ∧ ((∃ d p, y ∈ σ'.readyQueues d p) ∨ σ'.schedulerAction = .switchThread y)
  have R' : SIKA σ.idleThread M N' don σ σ' := by
    refine ⟨R.frame, R.obj, fun d p y hy => ?_, R.rls, ?_, R.rdy⟩
    · rcases R.rq d p y hy with a | a | a
      · exact Or.inl a
      · exact Or.inr (Or.inl ⟨a, Or.inl ⟨d, p, hy⟩⟩)
      · exact Or.inr (Or.inr a)
    · rcases R.act with a | a | ⟨y, ny, a⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr ⟨y, ⟨ny, Or.inr a⟩, a⟩)
  exact R'.sinv h hMi hMI hMq (fun y e => ⟨(hN y e.1).1, (hN y e.1).2.1, (hN y e.1).2.2.1, (hN y e.1).2.2.2 e.2⟩)
    (fun y e => hN' y e.1) hsw hMrls hbind hRdy hMf

/-- **The spec keeps of a Reply to a faulted caller** (module docstring). `σ1 .. σ4`: after `reply_remove`, the
refill test, the register writes, the fault clear (`σ3c`) and the state write; `σ5`: after the tail. -/
theorem replyFault_specKeepA {σ σ1 σ2 σ3 σ3c σ4 σ5 : State Unit} {m : McState} {n : Nat} {t r : ObjRef}
    {xt : Tcb} (hkt : σ.kheap t = some (.tcb xt)) (hst : xt.tcbState = .blockedOnReply r)
    (hback : ∀ sc, xt.tcbSchedContext = some sc → ∀ y k, σ.kheap sc = some (.schedContext y k) → y.scTcb = some t)
    (hinv : SInvXA σ m n) (hI : SIdleA σ m n) (hV : SchedValidA σ) (hD : RqDomPrio σ) (hA : ActRepA σ)
    (hsw : ∀ u, σ.schedulerAction ≠ .switchThread u) (hnq : ∀ d p, t ∉ σ.readyQueues d p)
    (hcur : t ≠ σ.curThread)
    (h1 : ((), σ1) ∈ (replyRemove (Z := Unit) t r σ).1)
    (h2 : ((), σ2) ∈ ((getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t >>=
      ifSporadicCurScTestRefillUnblockCheck) σ1).1)
    {uc : UserContext}
    (h3 : ((), σ3) ∈ (asUser (Z := Unit) t (fun _ => ({((), uc)}, False)) σ2).1)
    (h3c : ((), σ3c) ∈ (threadSet (Z := Unit) (fun tcb => { tcb with tcbFault := none }) t σ3).1)
    (hD3 : RqDomPrio σ3c) {ts : ThreadState} (hts : ts = .restart ∨ ts = .inactive)
    (h4 : ((), σ4) ∈ (setThreadState (Z := Unit) t ts σ3c).1)
    (hstate : ∀ z, σ4.kheap t = some (.tcb z) → z.tcbState = ts)
    (hidle4 : ts = .inactive → (∀ d p, t ∉ σ4.readyQueues d p) ∧ σ4.schedulerAction ≠ .switchThread t)
    (hsuf4 : ∀ x p y k, σ4.kheap t = some (.tcb x) → x.tcbSchedContext = some p →
      σ4.kheap p = some (.schedContext y k) → scActive y = true → fl4RefillSufficient 0 (refillHd y) = true)
    {fault : Option Fault} (h5 : ((), σ5) ∈ (replyTailSpecA t fault σ4).1)
    (hto : ¬ ReplyTmoCondA σ4 t fault) :
    IpcKeepA (faultClrA σ t xt) σ5 ∧ SInvXA σ5 m n ∧ SIdleA σ5 m n ∧ SchedValidA σ5 ∧ QSendA σ σ5 ∧ RepSubA σ σ5 ∧
      UFrA (fun _ => False) σ σ5 ∧ σ5.kheap = σ4.kheap ∧
      σ5.machineState.underlyingMemory = σ4.machineState.underlyingMemory := by
  have htsB : BlockedTsA ts = false := by rcases hts with rfl | rfl <;> rfl
  have htsI : ts ≠ .idleThreadState := by rcases hts with rfl | rfl <;> intro c <;> cases c
  -- the idle thread
  have hidl : ∀ c < n, m.idleThreadOf c ≠ t := fun c hc e => by
    obtain ⟨x, hx, hs⟩ := hI.f3 c hc
    rw [e, hkt] at hx
    cases hx
    rw [hst] at hs
    cases hs
  have hti : t ≠ σ.idleThread := fun e => by
    obtain ⟨x, hx, hs⟩ := hinv.idleTcb
    rw [← e, hkt] at hx
    cases hx
    rw [hst] at hs
    cases hs
  -- `reply_remove`, the refill test and the register writes
  obtain ⟨S1, P1, hsc1, BK1⟩ := replyRemove_keepA (i := σ.idleThread) (t := t) rfl hI hti hkt h1
  have F1 : FIA σ1 := replyRemove_fia t r σ ⟨SchedValidA.toFIA hV, hD⟩ _ h1
  have B1 : BAs [t] σ1 := fun u hu x1 sc hx1 hs => by
    obtain rfl := List.mem_singleton.1 hu
    have act : ScActiveAtA σ sc := by
      rcases hsc1 x1 sc hx1 hs with ⟨a, -⟩ | ⟨⟨y, k, hy, ne⟩, -⟩
      · exact (SchedValidA.toFIA hV).1.blk _ xt sc hkt (by rw [hst]; rfl) a
      · exact ⟨y, k, hy, hA sc y k hy ne⟩
    obtain ⟨y, k, hy, a⟩ := act
    obtain ⟨y', hy', g⟩ := S1.scF hy
    exact ⟨x1, sc, hx1, hs, y', k, hy', by unfold scActive at a ⊢; rw [g.rm]; exact a⟩
  have S2 : SIKA σ.idleThread (· = t) (· = t) false σ1 σ2 :=
    PresR.bind (eqPres_sikA (by unfold getTcbObjRef; exact threadGet_eqPres _ _))
      (fun o => refillCheck_sikA o) σ1 _ h2
  have F2 : FIA σ2 ∧ BAs [t] σ2 := by
    obtain ⟨⟨o, s⟩, hg, hr⟩ := mem_bindA.1 h2
    have es : σ1 = s := (show PresR (@Eq (State Unit)) (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t) by
      unfold getTcbObjRef; exact threadGet_eqPres _ _) σ1 _ hg
    subst es
    exact refillCheckT_fia o (BAs [t]) (fun _ _ k h => h.ofTKeep k) σ1 ⟨F1, B1⟩ _ hr
  have S3 : SIKA σ.idleThread (· = t) (· = t) false σ2 σ3 := asUser_sikA t _ σ2 _ h3
  obtain ⟨y3, uc3, hy3, e3a⟩ := asUser_memA t _ h3
  have e3a' : σ3 = { σ2 with kheap := Function.update σ2.kheap t (some (.tcb { y3 with tcbArch := archTcbContextSet uc3 y3.tcbArch })) } := e3a
  have F3 : FIA σ3 := by
    rw [e3a']
    exact F2.1.ofTcbUpd hy3 rfl (fun _ => rfl)
  have B3 : BAs [t] σ3 := by
    rw [e3a']
    exact F2.2.tcbUpd hy3 rfl
  have S13 : SIKA σ.idleThread (· = t) (· = t) false σ1 σ3 := S2.trans S3
  have S03 : SIKA σ.idleThread (· = t) (· = t) true σ σ3 := S1.trans S13.up
  -- the fault clear
  obtain ⟨x1, hx1, -⟩ := S1.tcbF hkt
  obtain ⟨x3, hx3, g3⟩ := S03.tcbF hkt
  obtain ⟨x3', hx3', e3c⟩ := threadSet_memA _ t h3c
  have ex : x3' = x3 := by
    rw [hx3] at hx3'
    exact (KernelObject.tcb.inj (Option.some.inj hx3')).symm
  have e3 : σ3c = faultClrA σ3 t x3 := by
    rw [ex] at e3c
    exact e3c
  have F3c : FIA σ3c := by
    rw [e3]
    exact F3.ofTcbUpd hx3 rfl (fun _ => rfl)
  have B3c : BAs [t] σ3c := by
    rw [e3]
    exact B3.tcbUpd hx3 rfl
  -- the state write
  have F4 : FIA σ4 ∧ BAs [t] σ4 :=
    setThreadState_fia t ts htsB (BAs [t]) (fun σ p x x' hx h1 h => h.tcbUpd hx h1)
      (fun σ a h => h.act a) σ3c ⟨F3c, B3c⟩ _ h4
  have S4 : SIKA σ.idleThread (· = t) (· = t) false σ3c σ4 :=
    setThreadState_sikA (i := σ.idleThread) (M := (· = t)) (N := (· = t)) (don := false) t rfl ts htsI σ3c _ h4
  have S14c : SIKA σ.idleThread (· = t) (· = t) false (faultClrA σ1 t x1) σ4 :=
    (S13.clrA hx1 hx3).trans (e3 ▸ S4)
  have S04c : SIKA σ.idleThread (· = t) (· = t) true (faultClrA σ t xt) σ4 :=
    (S03.clrA hkt hx3).trans (e3 ▸ S4).up
  have inv0 : SInvXA (faultClrA σ t xt) m n := Sched.SInvXA.ofFaultClr hinv hkt
  have idl0 : SIdleA (faultClrA σ t xt) m n := Sched.SIdleA.ofFaultClr hI hkt
  have hqs : ∀ y, y = t → ∀ d p, y ∉ σ.readyQueues d p := fun y e => e ▸ hnq
  have hMrls : ∀ y, y = t → y ∉ (faultClrA σ t xt).releaseQueue := fun y e hr => by
    obtain ⟨x, hx, hrn⟩ := hinv.rlsRun y hr
    rw [e, hkt] at hx; cases hx
    rw [hst] at hrn; cases hrn
  have BK4 : BindKA t (faultClrA σ t xt) σ4 :=
    PreO.trans (BindKA.ofEqOff (fun p hp => (faultClrA_ne hp).symm) (fun _ _ => ⟨xt, hkt⟩))
      (PreO.trans BK1 (PreO.trans (BindKA.ofSik S13) (PreO.trans
        (BindKA.ofEqOff (fun p hp => by rw [e3]; exact faultClrA_ne hp) (fun _ _ => ⟨x3, hx3⟩)) (BindKA.ofSik S4))))
  have sinv : ∀ σ', SIKA σ.idleThread (· = t) (· = t) true (faultClrA σ t xt) σ' → σ'.kheap = σ4.kheap →
      (ts = .inactive → (∀ d p, t ∉ σ'.readyQueues d p) ∧ σ'.schedulerAction ≠ .switchThread t) →
      SInvXA σ' m n := fun σ' R hk hin => by
    refine Sched.SIKA.sinvQA (σ := faultClrA σ t xt) R inv0 (fun c hc e => hidl c hc e) (fun e => hti e.symm) hqs
      (fun y e => ⟨e ▸ hcur, e ▸ hti, fun c hc a => hidl c hc (a.trans e), fun q z hz => ?_⟩)
      (fun y e => e ▸ ⟨_, faultClrA_at⟩) hsw hMrls
      (fun _ u hu x x' hx hx' => by
        rw [hk] at hx'
        obtain ⟨x0, hx0, g⟩ := BK4 u x' hx'
        rw [hx] at hx0; cases hx0
        rcases g with g | g | g
        · exact absurd hu (hMrls u g)
        · exact Or.inl g.symm
        · exact Or.inr g)
      (idl0.rdyA inv0)
      (fun p e x y hx hy hf => by
        obtain ⟨x0, hx0, g⟩ := R.tcbB hy
        rw [e, faultClrA_at] at hx0; cases hx0
        exact absurd g.fault hf)
    rcases hts with h | h
    · rw [e, hk] at hz
      rw [hstate z hz, h]
      rfl
    · obtain ⟨a, b⟩ := hin h
      rcases q with ⟨d, p, q⟩ | q
      · exact absurd (e ▸ q) (a d p)
      · exact absurd (e ▸ q) b
  have sidle4 : SIdleA σ4 m n := S04c.sidle idl0 (fun c hc e => hidl c hc e) (idl0.rdyA inv0)
  -- the caller's SC and handler at the tail
  obtain ⟨x4, hx4, g4⟩ := S04c.tcbF (faultClrA_at (σ := σ) (t := t) (x := xt))
  have link : ∀ p y k, x4.tcbSchedContext = some p → σ4.kheap p = some (.schedContext y k) →
      y.scTcb = some t := by
    intro p y4 k4 hp hy4
    have e4 : x4.tcbSchedContext = x1.tcbSchedContext := by
      obtain ⟨z, hz, e⟩ := S14c.tcbScA (faultClrA_at (σ := σ1) (t := t) (x := x1))
      rw [hx4] at hz
      cases hz
      exact e
    obtain ⟨y1, hy1c, g⟩ := S14c.scB hy4
    have hy1 := (faultClrA_sc hx1).1 hy1c
    have th : y4.scTcb = y1.scTcb := g.th.resolve_right fun a => by cases a.1
    rw [th]
    rcases hsc1 x1 p hx1 (e4 ▸ hp) with ⟨a, b⟩ | ⟨-, b⟩
    · obtain ⟨y0, k0, hy0, e0⟩ := b y1 k4 hy1
      rw [e0]
      exact hback p a y0 k0 hy0
    · exact b y1 k4 hy1
  have hcur4 : σ4.curThread = σ.curThread := by rw [S04c.frame]; rfl
  -- the tail
  have tail : σ5.kheap = σ4.kheap ∧ σ5.idleThread = σ4.idleThread ∧ σ5.curTime = σ4.curTime ∧
      SInvXA σ5 m n ∧ SchedValidA σ5 ∧ QKeepA σ4 σ5 ∧ SchedFrameA σ4 σ5 := by
    have refl : σ5 = σ4 → _ := fun e => (show σ5.kheap = σ4.kheap ∧ σ5.idleThread = σ4.idleThread ∧
        σ5.curTime = σ4.curTime ∧ SInvXA σ5 m n ∧ SchedValidA σ5 ∧ QKeepA σ4 σ5 ∧ SchedFrameA σ4 σ5 by
      rw [e]
      exact ⟨rfl, rfl, rfl, sinv σ4 S04c rfl hidle4, F4.1.1.toA F4.1.2, QKeepA.refl _, PreO.refl _⟩)
    rcases hts with hr | hin
    swap
    · rw [replyTailSpec_skipA hx4 (Or.inr (by rw [hstate x4 hx4, hin]; rfl))] at h5
      exact refl (Prod.mk.inj (show ((), σ5) = ((), σ4) from h5)).2
    have notIn : ∀ σ' : State Unit, ts = .inactive →
        (∀ d p, t ∉ σ'.readyQueues d p) ∧ σ'.schedulerAction ≠ .switchThread t :=
      fun _ c => by rw [hr] at c; cases c
    unfold replyTailSpecA at h5
    obtain ⟨⟨o, s1⟩, a1, h5⟩ := mem_bindA.1 h5
    unfold getTcbObjRef at a1
    obtain ⟨eo, es1⟩ := Prod.mk.inj (threadGet_valA Tcb.tcbSchedContext hx4 a1)
    rw [es1] at h5
    simp only at h5
    obtain ⟨⟨tst, s2⟩, a2, h5⟩ := mem_bindA.1 h5
    unfold getThreadState at a2
    obtain ⟨etst, es2⟩ := Prod.mk.inj (threadGet_valA Tcb.tcbState hx4 a2)
    rw [es2] at h5
    simp only at h5
    unfold Fl4Spec.NonDet.when at h5
    split_ifs at h5 with hg
    swap
    · exact refl (Prod.mk.inj (show ((), σ5) = ((), σ4) from h5)).2
    cases o with
    | none => exact absurd rfl hg.1
    | some p0 =>
      obtain ⟨⟨p, s3⟩, a3, h6⟩ := mem_bindA.1 h5
      have e3' : (p, s3) = (p0, σ4) := a3
      obtain ⟨e3a, e3b⟩ := Prod.mk.inj e3'
      rw [e3a, e3b] at h6
      simp only at h6
      obtain ⟨⟨y, s4⟩, a4, h7⟩ := mem_bindA.1 h6
      have e4 : s4 = σ4 := (getSchedContext_eqPres p0 σ4 _ a4).symm
      obtain ⟨-, k, hk⟩ := getSchedContext_mem a4
      rw [e4] at h7
      simp only at h7
      obtain ⟨⟨now, s5⟩, a5, h8⟩ := mem_bindA.1 h7
      have e5 : s5 = σ4 := ((PresR.gets (R := @Eq (State Unit)) _) σ4 _ a5).symm
      have enow : now = σ4.curTime := (Prod.mk.inj (show (now, s5) = (σ4.curTime, σ4) from a5)).1
      rw [e5] at h8
      simp only at h8
      split_ifs at h8 with hrf
      · have S5 : SIKA σ.idleThread (· = t) (· = t) false σ4 σ5 :=
          possibleSwitchTo_sikA (i := σ.idleThread) (M := (· = t)) (N := (· = t)) (don := false) t rfl σ4 _ h8
        have Q5 : QKeepA σ4 σ5 := (inferInstance : QInst (possibleSwitchTo (Z := Unit) t)).pres σ4 _ h8
        have M5 : SchedFrameA σ4 σ5 := SPresInst.pres σ4 _ h8
        have hk5 : σ5.kheap = σ4.kheap := by
          obtain ⟨q, -⟩ := possibleSwitchTo_memA t h8
          have e : σ5 = _ := q.1
          rw [e]
        have fr := S5.frame
        refine ⟨hk5, by rw [fr], by rw [fr], sinv σ5 (S04c.trans S5.up) hk5 (notIn _), ?_, Q5, M5⟩
        have F5 := possibleSwitchTo_fia' t (fun _ => True) (fun _ _ h => h) (fun _ _ h => h) σ4
          ⟨F4.1, F4.2 _ (List.mem_singleton_self _), trivial⟩ _ h8
        exact F5.1.1.toA F5.1.2
      · unfold replyLateSpecA at h8
        obtain ⟨⟨tc, s6⟩, a6, h9⟩ := mem_bindA.1 h8
        have e6 : (tc, s6) = (x4, σ4) := by
          have hg4 : getTcb t σ4 = some x4 := by simp [getTcb, readObject, hx4]
          have := a6
          unfold Fl4Spec.NonDet.getsThe at this
          rw [hg4] at this
          exact this
        obtain ⟨e6a, e6b⟩ := Prod.mk.inj e6
        rw [e6a, e6b] at h9
        simp only at h9
        rw [if_neg (fun hc => hto ⟨x4, p0, y, k, hx4, eo.symm, etst ▸ hg.2, hk, enow ▸ hrf, hc.1, hc.2⟩)] at h9
        have hlink : y.scTcb = some t := link p0 y k eo.symm hk
        have PQ : PostQA t σ4 σ5 := postpone_postqA hk hlink h9
        have fr := PQ.frame
        have hk5 : σ5.kheap = σ4.kheap := by rw [fr]
        refine ⟨hk5, by rw [fr], by rw [fr], (sinv σ4 S04c rfl (notIn _)).postq PQ ⟨x4, hx4, etst ▸ hg.2⟩
          (postq_zcA (sinv σ4 S04c rfl (notIn _)) hx4 eo.symm hk (F4.2 _ (List.mem_singleton_self _) x4 p0 hx4 eo.symm)
            hsuf4 (by rw [← enow]; exact hrf)), ?_,
          (inferInstance : QInst (postpone (Z := Unit) p0)).pres σ4 _ h9, SPresInst.pres σ4 _ h9⟩
        have hD4 : RqDomPrio σ4 := by
          intro f d q z hz hm
          rw [setThreadState_rqA h4] at hm
          obtain ⟨z0, hz0, ed, ep⟩ := setThreadState_domA h4 hz
          have := hD3 f d q z0 hz0 hm
          exact ⟨this.1.trans ed, this.2.trans ep⟩
        have act : ActTcbA σ4 t := F4.2 _ (List.mem_singleton_self _) x4 p0 hx4 eo.symm
        have P5 := postpone_fia p0 (fun _ => True) (fun _ _ _ _ _ => trivial) σ4
          ⟨F4.1, hD4, trivial, fun z kz u hz hu => by
            rw [hk] at hz
            cases hz
            rw [hlink] at hu
            cases hu
            exact act, fun z kz u hz hu => by
            rw [hk] at hz
            cases hz
            rw [hlink] at hu
            cases hu
            exact Or.inl (by rw [hcur4]; exact Ne.symm hcur)⟩ _ h9
        exact P5.1.1.toA P5.1.2
  obtain ⟨hk5, hi5, ht5, sinv5, valid5, Q5, M5⟩ := tail
  have K : IpcKeepA (faultClrA σ t xt) σ5 := by
    have K4 := S04c.ipcKeep
    exact ⟨fun p x h => by rw [hk5]; exact K4.tcb p x h, fun p y k h => by rw [hk5]; exact K4.scF p y k h,
      fun p y k h => K4.scB p y k (by rw [← hk5]; exact h)⟩
  refine ⟨K, sinv5, sidle4.congr hk5 hi5 (by rw [ht5]; exact BitVec.le_refl _), valid5, ?_, ?_, ?_, hk5, M5.2.2 ▸ rfl⟩
  · have Q1 : QKeepA σ σ1 := (inferInstance : QInst (replyRemove (Z := Unit) t r)).pres σ _ h1
    have Q2 : QKeepA σ1 σ2 := by
      refine (show PresR QKeepA (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t >>=
        ifSporadicCurScTestRefillUnblockCheck) from ?_) σ1 _ h2
      unfold ifSporadicCurScTestRefillUnblockCheck; qpres
    have Q3 : QKeepA σ2 σ3 := asUser_qA t _ σ2 _ h3
    have Q3c : QKeepA σ3 σ3c :=
      (show PresR QKeepA (threadSet (Z := Unit) (fun tcb => { tcb with tcbFault := none }) t) by qpres) σ3 _ h3c
    have Q4 : QKeepA σ3c σ4 := (inferInstance : QInst (setThreadState (Z := Unit) t ts)).pres σ3c _ h4
    exact (Q1.trans (Q2.trans (Q3.trans (Q3c.trans (Q4.trans Q5))))).toSend
  · have R3c : RepSubA σ3 σ3c := by
      rw [e3]
      exact repSub_upd (fun _ _ c => by cases c)
    exact PreO.trans P1 (PreO.trans (RepSubA.of_sik S13) (PreO.trans R3c (PreO.trans (RepSubA.of_sik S4)
      (RepSubA.of_kheap hk5))))
  · have U1 : UFrA (fun _ => False) σ σ1 := UFrA.of_fr (SPresInst.pres σ _ h1)
    have U2 : UFrA (fun _ => False) σ1 σ2 := by
      refine UFrA.of_fr ((show SPresA (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t >>=
        ifSporadicCurScTestRefillUnblockCheck) from ?_) σ1 _ h2)
      exact SPresInst.pres
    have U3 : UFrA (fun _ => False) σ2 σ3 := UFrA.of_fr (asUser_presA t _ σ2 _ h3)
    have U3c : UFrA (fun _ => False) σ3 σ3c :=
      UFrA.of_fr ((show SPresA (threadSet (Z := Unit) (fun tcb => { tcb with tcbFault := none }) t) from
        SPresInst.pres) σ3 _ h3c)
    exact PreO.trans U1 (PreO.trans U2 (PreO.trans U3 (PreO.trans U3c (PreO.trans
      (UFrA.of_fr (SPresInst.pres σ3c _ h4)) (UFrA.of_fr M5)))))

end

end Fl4ProofsA64.P3.Sched
