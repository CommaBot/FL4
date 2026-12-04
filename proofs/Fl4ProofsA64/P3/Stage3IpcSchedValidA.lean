/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-2): **`SchedValidA` across `send_ipc` to a waiting receiver.**

* **`sendIpc_recv_schedValidA`**: a non-call send without donation; a call without grant or without a reply object;
  a call with a reply push that donates the sender's SC to a receiver without one.

Over G1's `replyUnlinkTcbD`, `setThreadStateD`, `donateR_fia` (`P3/Stage3SigSchedValidA`, `P3/Stage3DelReplyRemoveA`).
No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3IpcKeepSA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-- A TCB replaced by one with the same SC, that SC active (a thread may become blocked). -/
theorem FIA.ofTcbBlk {σ : State Unit} (h : FIA σ) {p : ObjRef} {x x' : Tcb} (hx : σ.kheap p = some (.tcb x))
    (h1 : x'.tcbSchedContext = x.tcbSchedContext) (ha : ∀ sc, x.tcbSchedContext = some sc → ScActiveAtA σ sc) :
    FIA { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } := by
  have scK : ∀ q y k, σ.kheap q = some (.schedContext y k) →
      Function.update σ.kheap p (some (.tcb x')) q = some (.schedContext y k) := fun q y k e => by
    by_cases hq : q = p
    · subst hq; rw [hx] at e; cases e
    · simpa [Function.update_of_ne hq] using e
  have act : ∀ q, ScActiveAtA σ q → ScActiveAtA { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } q :=
    fun q ⟨y, k, e, a⟩ => ⟨y, k, scK q y k e, a⟩
  have actT : ∀ t, ActTcbA σ t → ActTcbA { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } t :=
    fun t ⟨z, sc, e, es, a⟩ => by
      by_cases hq : t = p
      · subst hq
        rw [hx] at e
        have hz : x = z := KernelObject.tcb.inj (Option.some.inj e)
        subst hz
        exact ⟨x', sc, by simp, h1.trans es, act sc a⟩
      · exact ⟨z, sc, by simpa [Function.update_of_ne hq] using e, es, act sc a⟩
  refine ⟨⟨fun d p' t hm => ?_, fun e1 e2 => ?_, fun t z sc e1 e2 e3 => ?_⟩, fun t ht => actT t (h.2 t ht)⟩
  · obtain ⟨a, n⟩ := h.1.rq d p' t hm
    exact ⟨actT t a, n⟩
  · obtain ⟨a, n⟩ := h.1.act e1 e2
    exact ⟨actT _ a, n⟩
  · by_cases hq : t = p
    · subst hq
      have hz : x' = z := by simpa using e1
      subst hz
      exact act sc (ha sc (h1.symm.trans e3))
    · exact act sc (h.1.blk t z sc (by simpa [Function.update_of_ne hq] using e1) e2 e3)

/-- `set_thread_state t ts` of a thread whose SC is active. -/
theorem setThreadStateB (t : ObjRef) (ts : ThreadState) (R : State Unit → Prop)
    (hT : ∀ σ x, σ.kheap t = some (.tcb x) → R σ →
      R { σ with kheap := Function.update σ.kheap t (some (.tcb { x with tcbState := ts })) })
    (hA : ∀ σ a, R σ → R { σ with schedulerAction := a }) :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ ActTcbA σ t ∧ R σ) (setThreadState (Z := Unit) t ts)
      (fun _ σ => FIA σ ∧ RqDomPrio σ ∧ R σ) := by
  unfold Fl4SpecA64.setThreadState Fl4SpecA64.setThreadStateAct
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ R σ) ?_ fun _ => ?_
  · intro σ hσ r hr
    obtain ⟨x, hx, hr2⟩ := threadSet_spec hr
    rw [hr2]
    obtain ⟨hI, hD, ⟨z, sc, e, es, a⟩, hR⟩ := hσ
    have ez : x = z := KernelObject.tcb.inj (Option.some.inj (hx.symm.trans e))
    subst ez
    refine ⟨hI.ofTcbBlk hx (x' := { x with tcbState := ts }) rfl (fun sc' h => ?_),
      hD.ofTcbRepl hx rfl rfl, hT σ x hx hR⟩
    rw [es] at h; cases h; exact a
  · refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ R σ) (HT.gets _ fun σ hσ => hσ) fun cur => ?_
    refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ R σ) (HT.gets _ fun σ hσ => hσ) fun act => ?_
    refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ R σ) (HT.gets _ fun σ hσ => hσ) fun sched => ?_
    exact HT.when (fun _ => HT.mono (HT.setAct .chooseNewThread (by intro e; cases e)
      (fun σ => RqDomPrio σ ∧ R σ) (fun σ a h => ⟨h.1, hA σ a h.2⟩))
      (fun σ h => ⟨h.1, h.2.1, h.2.2⟩) (fun _ _ h => ⟨h.1, h.2.1, h.2.2⟩)) (fun _ σ hσ => hσ)

/-- Every outcome of `m` from `s` satisfies `Q`, from a triple at a precondition holding at `s`. -/
theorem HT.atA {α : Type} {m : SMonad Unit α} {s : State Unit} {P Q : State Unit → Prop}
    (h : HT P m (fun _ => Q)) (hP : P s) : ∀ x ∈ (m s).1, Q x.2 := fun x hx => h s hP x hx

/-- The thread's TCB (if any) has no fault. -/
def NoFaultA (t : ObjRef) (σ : State Unit) : Prop := ∀ x, σ.kheap t = some (.tcb x) → x.tcbFault = none

theorem NoFaultA.sik {t i : ObjRef} {M N : ObjRef → Prop} {don : Bool} {σ σ' : State Unit} (h : NoFaultA t σ)
    (R : SIKA i M N don σ σ') : NoFaultA t σ' := fun y hy => by
  obtain ⟨x, hx, g⟩ := R.tcbB hy
  rw [g.fault]; exact h x hx

/-- The tail of `send_ipc` after the receiver's wait ends. -/
theorem sendTail_fia (d : ObjRef) :
    HT (fun σ => FIA σ ∧ BAs [d] σ)
      (do setThreadState (Z := Unit) d .running
          let destSc ← getTcbObjRef Tcb.tcbSchedContext d
          ifSporadicCurScTestRefillUnblockCheck destSc
          possibleSwitchTo d)
      (fun _ σ => FIA σ) := by
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs [d] σ)
    (setThreadState_fia d .running rfl (BAs [d]) (fun σ p x x' hx h1 h => h.tcbUpd hx h1) (fun σ a h => h.act a))
    fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs [d] σ)
    (HT.ofTPres (by unfold getTcbObjRef; tpres) (BAs [d]) fun _ _ k h => h.ofTKeep k) fun sc => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs [d] σ) (refillCheckT_fia sc (BAs [d]) fun _ _ k h => h.ofTKeep k)
    fun _ => ?_
  exact HT.mono (possibleSwitchTo_fia' d (fun _ => True) (fun _ _ h => h) (fun _ _ h => h))
    (fun _ h => ⟨h.1, h.2 d (List.mem_singleton_self d), trivial⟩) (fun _ _ h => h.1)

/-- The SC at `p` stays active along the donation's frame. -/
theorem scActive_frameA (c : ObjRef) (ts : ThreadState) (p : ObjRef) :
    TFrame (fun σ => StIs c ts σ ∧ ScActiveAtA σ p) :=
  ⟨fun σ σ' k h => ⟨(StIs.frame c ts).keep σ σ' k h.1, by
      obtain ⟨y, n, e, a⟩ := h.2
      obtain ⟨y', e', a'⟩ := k.2.2.2.2.2.2.2.1 p y n e
      exact ⟨y', n, e', a'.trans a⟩⟩,
   fun σ σ' hk hi h => ⟨(StIs.frame c ts).kh σ σ' hk hi h.1, by
      obtain ⟨y, n, e, a⟩ := h.2
      exact ⟨y, n, by rw [hk]; exact e, a⟩⟩,
   fun σ q x x' hx hst h => ⟨(StIs.frame c ts).repl σ q x x' hx hst h.1, by
      obtain ⟨y, n, e, a⟩ := h.2
      have ne : p ≠ q := fun h => by rw [h, hx] at e; cases e
      exact ⟨y, n, by simpa [Function.update_of_ne ne] using e, a⟩⟩⟩

/-- `sched_context_donate` leaves the SC bound to its new thread. -/
theorem donate_bindsA (sc d : ObjRef) :
    HT (fun _ => True) (schedContextDonate (Z := Unit) sc d)
      (fun _ σ => ∀ y, σ.kheap d = some (.tcb y) → y.tcbSchedContext = some sc) := by
  unfold schedContextDonate
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  intro σ _ r hr y hy
  obtain ⟨x, -, e⟩ := threadSet_memA _ d hr
  rw [e] at hy
  have : tcbSchedContextUpdate (fun _ => some sc) x = y := by simpa using hy
  rw [← this]; rfl

/-- `reply_unlink_tcb` leaves the thread `Inactive`. -/
theorem replyUnlinkTcb_stA (t r : ObjRef) :
    HT (fun _ => True) (replyUnlinkTcb (Z := Unit) t r) (fun _ σ => StIs t .inactive σ) := by
  unfold replyUnlinkTcb
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  unfold Fl4SpecA64.setThreadState
  refine HT.bind (Q := fun _ σ => StIs t .inactive σ) (fun σ _ r hr y hy => ?_) fun _ σ h r hr => ?_
  · obtain ⟨x, -, e⟩ := threadSet_memA _ t hr
    rw [e] at hy
    have : ({ x with tcbState := .inactive } : Tcb) = y := by simpa using hy
    rw [← this]
  · rw [setThreadStateAct_eq] at hr
    have e : r = ((), stsAct σ t) := hr
    rw [e]
    exact fun y hy => h y (by rwa [stsAct_kheap] at hy)

/-- **The donating reply push** of a blocked-on-reply caller to a receiver without SC keeps `FIA` and leaves the
receiver's bound SC active. -/
theorem replyPushDon_fia {t d r sc : ObjRef} (htd : d ≠ t) :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ ActTcbA σ t ∧ ScIs t (some sc) σ ∧ ScIs d none σ ∧ StIs d .inactive σ)
      (replyPush (Z := Unit) t d r true) (fun _ σ => FIA σ ∧ BAs [d] σ) := by
  unfold replyPush
  let P : State Unit → Prop := fun σ =>
    FIA σ ∧ RqDomPrio σ ∧ ActTcbA σ t ∧ ScIs t (some sc) σ ∧ ScIs d none σ ∧ StIs d .inactive σ
  refine HT.bind (Q := fun a σ => P σ ∧ a = some sc) (fun σ h z hz => ?_) fun a => ?_
  · unfold getTcbObjRef at hz
    obtain ⟨x, sc', e, es, -⟩ := h.2.2.1
    have ez := threadGet_valA Tcb.tcbSchedContext e hz
    rw [ez]
    exact ⟨h, h.2.2.2.1 x e⟩
  refine HT.bind (Q := fun b σ => (P σ ∧ a = some sc) ∧ b = none) (fun σ h z hz => ?_) fun b => ?_
  · unfold getTcbObjRef Fl4SpecA64.threadGet at hz
    obtain ⟨y, hy, hz⟩ := mem_bindA.1 hz
    have hy' : y ∈ (NonDet.assertOpt (getTcb (Z := Unit) d σ) σ).1 := hy
    cases hg : getTcb (Z := Unit) d σ with
    | none => rw [hg] at hy'; exact absurd hy' (Set.notMem_empty _)
    | some x =>
      rw [hg] at hy'
      have e1 : y = (x, σ) := hy'
      subst e1
      have e2 : z = (x.tcbSchedContext, σ) := hz
      rw [e2]
      exact ⟨h, h.1.2.2.2.2.1 x (getTcb_kheapA hg)⟩
  have keep : ∀ σ σ', TKeepA σ σ' → CellsEq σ σ' → P σ → P σ' := fun σ σ' k c h => by
    obtain ⟨h1, h2, ⟨x, sc', e, es, y, n, ey, ea⟩, h4, h5, h6⟩ := h
    obtain ⟨y', ey', ea'⟩ := k.2.2.2.2.2.2.2.1 sc' y n ey
    exact ⟨h1.ofTKeep k, h2.ofCells c, ⟨x, sc', (c.2 _ _).1 e, es, y', n, ey', ea'.trans ea⟩, h4.ofTKeep k,
      h5.ofTKeep k, (StIs.frame d .inactive).keep σ σ' k h6⟩
  have T : ∀ {β : Type} {m : SMonad Unit β}, TPres m → CPres m →
      HT (fun σ => (P σ ∧ a = some sc) ∧ b = none) m (fun _ σ => (P σ ∧ a = some sc) ∧ b = none) :=
    fun h1 h2 σ h z hz => ⟨⟨keep σ _ (h1 σ z hz) (h2 σ z hz) h.1.1, h.1.2⟩, h.2⟩
  refine HT.bind (T (by tpres) (by cpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => (FIA σ ∧ RqDomPrio σ ∧
      (ScIs d none σ ∧ StIs d .inactive σ ∧ ScActiveAtA σ sc)) ∧ a = some sc ∧ b = none) (fun σ h z hz => ?_)
    fun _ => ?_
  · obtain ⟨⟨⟨h1, h2, h3, h4, h5, h6⟩, ha⟩, hb⟩ := h
    have act : ScActiveAtA σ sc := by
      obtain ⟨x, sc', e, es, a⟩ := h3
      rw [h4 x e] at es; cases es; exact a
    have := setThreadStateB t (.blockedOnReply r) (fun σ => ScIs d none σ ∧ StIs d .inactive σ ∧ ScActiveAtA σ sc)
      (fun σ x hx h => by
        refine ⟨fun y hy => h.1 y (by simpa [Function.update_of_ne htd] using hy),
          fun y hy => h.2.1 y (by simpa [Function.update_of_ne htd] using hy), ?_⟩
        obtain ⟨y, n, e, a⟩ := h.2.2
        have ne : sc ≠ t := fun h => by rw [h, hx] at e; cases e
        exact ⟨y, n, by simpa [Function.update_of_ne ne] using e, a⟩)
      (fun _ _ h => h) σ ⟨h1, h2, h3, h5, h6, act⟩ z hz
    exact ⟨this, ha, hb⟩
  intro σ ⟨h, ha, hb⟩ z hz
  subst ha hb
  unfold NonDet.when at hz
  rw [if_pos (by simp)] at hz
  revert z hz
  refine HT.atA (P := fun s => FIA s ∧ RqDomPrio s ∧ (ScIs d none s ∧ StIs d .inactive s ∧ ScActiveAtA s sc))
    (Q := fun s => FIA s ∧ BAs [d] s) ?_ h
  refine HT.bind (Q := fun _ s => FIA s ∧ RqDomPrio s ∧ (ScIs d none s ∧ StIs d .inactive s ∧ ScActiveAtA s sc))
    (HT.ofTC' (by unfold bindScReply; tpres) (by unfold bindScReply; cpres) _ fun σ σ' k h =>
      ⟨h.1.ofTKeep k, (scActive_frameA d .inactive sc).keep σ σ' k h.2⟩) fun _ => ?_
  intro s h z hz
  have a1 := donateR_fia sc d _ (scActive_frameA d .inactive sc) s
    ⟨h.1, h.2.2.1, Or.inl h.2.1, h.2.2.2⟩ z hz
  have a2 := donate_bindsA sc d s trivial z hz
  refine ⟨FIX.ofSt a1.1 a1.2.1 rfl, fun u hu x sc' e es => ?_⟩
  obtain rfl := List.mem_singleton.1 hu
  rw [a2 x e] at es; cases es
  exact ⟨x, sc, e, a2 x e, a1.2.2⟩

/-- **The reply push of a blocked-on-reply caller to a receiver that has its own SC** (`canDonate` set, nothing
donated) keeps `FIA` and the receiver's bound SC active. -/
theorem replyPushCalleeSc_fia {t d r c : ObjRef} (htd : d ≠ t) :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ ActTcbA σ t ∧ ScIs d (some c) σ ∧ BAs [d] σ)
      (replyPush (Z := Unit) t d r true) (fun _ σ => FIA σ ∧ BAs [d] σ) := by
  unfold replyPush
  let P : State Unit → Prop := fun σ => FIA σ ∧ RqDomPrio σ ∧ ActTcbA σ t ∧ ScIs d (some c) σ ∧ BAs [d] σ
  refine HT.bind (Q := fun _ σ => P σ) (fun σ h z hz => ?_) fun a => ?_
  · unfold getTcbObjRef at hz
    obtain ⟨x, sc', e, es, -⟩ := h.2.2.1
    have ez := threadGet_valA Tcb.tcbSchedContext e hz
    rw [ez]
    exact h
  refine HT.bind (Q := fun b σ => P σ ∧ b = some c) (fun σ h z hz => ?_) fun b => ?_
  · unfold getTcbObjRef Fl4SpecA64.threadGet at hz
    obtain ⟨y, hy, hz⟩ := mem_bindA.1 hz
    have hy' : y ∈ (NonDet.assertOpt (getTcb (Z := Unit) d σ) σ).1 := hy
    cases hg : getTcb (Z := Unit) d σ with
    | none => rw [hg] at hy'; exact absurd hy' (Set.notMem_empty _)
    | some x =>
      rw [hg] at hy'
      have e1 : y = (x, σ) := hy'
      subst e1
      have e2 : z = (x.tcbSchedContext, σ) := hz
      rw [e2]
      exact ⟨h, h.2.2.2.1 x (getTcb_kheapA hg)⟩
  have keep : ∀ σ σ', TKeepA σ σ' → CellsEq σ σ' → P σ → P σ' := fun σ σ' k c' h => by
    obtain ⟨h1, h2, ⟨x, sc', e, es, y, n, ey, ea⟩, h4, h5⟩ := h
    obtain ⟨y', ey', ea'⟩ := k.2.2.2.2.2.2.2.1 sc' y n ey
    exact ⟨h1.ofTKeep k, h2.ofCells c', ⟨x, sc', (c'.2 _ _).1 e, es, y', n, ey', ea'.trans ea⟩, h4.ofTKeep k,
      h5.ofTKeep k⟩
  have T : ∀ {β : Type} {m : SMonad Unit β}, TPres m → CPres m →
      HT (fun σ => P σ ∧ b = some c) m (fun _ σ => P σ ∧ b = some c) :=
    fun h1 h2 σ h z hz => ⟨keep σ _ (h1 σ z hz) (h2 σ z hz) h.1, h.2⟩
  refine HT.bind (T (by tpres) (by cpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => (FIA σ ∧ RqDomPrio σ ∧ (ScIs d (some c) σ ∧ BAs [d] σ)) ∧ b = some c)
    (fun σ h z hz => ?_) fun _ => ?_
  · obtain ⟨⟨h1, h2, h3, h4, h5⟩, hb⟩ := h
    have := setThreadStateB t (.blockedOnReply r) (fun σ => ScIs d (some c) σ ∧ BAs [d] σ)
      (fun σ x hx h => ⟨fun y hy => h.1 y (by simpa [Function.update_of_ne htd] using hy), h.2.tcbUpd hx rfl⟩)
      (fun _ _ h => ⟨h.1, h.2.act _⟩) σ ⟨h1, h2, h3, h4, h5⟩ z hz
    exact ⟨this, hb⟩
  intro σ ⟨h, hb⟩ z hz
  subst hb
  unfold NonDet.when at hz
  rw [if_neg (by simp)] at hz
  have e : z = ((), σ) := hz
  subst e
  exact ⟨h.1, h.2.2.2⟩

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `do_ipc_transfer` (no fault, no extra caps) keeps the scheduler's data and `RqDomPrio`. -/
theorem doIpcTransfer_tkA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {snd rcv : U64}
    (htr : th rcv = some .tcb) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) (hf : xs.tcbFault = none)
    (hal : ∀ rb, ipcBufOfA true xr = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) :
    ∀ x ∈ (doIpcTransfer (Z := Unit) (specPtr snd) ep badge grant (specPtr rcv) σ).1,
      TKeepA σ x.2 ∧ (RqDomPrio σ → RqDomPrio x.2) := by
  let B := BufBytesA (ipcBufOfA true xr)
  let R : State Unit → State Unit → Prop := fun a b => UFrA B a b ∧ TKeepA a b ∧ (RqDomPrio a → RqDomPrio b)
  haveI : PreO R := ⟨fun s => ⟨PreO.refl s, PreO.refl s, id⟩,
    fun h1 h2 => ⟨PreO.trans h1.1 h2.1, PreO.trans h1.2.1 h2.2.1, fun h => h2.2.2 (h1.2.2 h)⟩⟩
  have hM : ∀ {α : Type} (m : NonDet MachineState α),
      (∀ s, ∀ y ∈ (doMachineOp (Z := Unit) m s).1, RqDomPrio s → RqDomPrio y.2) := fun m s y hy h => by
    have e := doMachineOp_sikA (i := s.idleThread) (M := fun _ => False) (N := fun _ => False) (don := false) m s y hy
    have q : y.2.readyQueues = s.readyQueues ∧ y.2.kheap = s.kheap := by
      obtain ⟨y1, hy1, hy⟩ := hy
      have e1 : y1 = (s.machineState, s) := hy1
      subst e1
      obtain ⟨⟨⟨a, ms'⟩, s2⟩, hy2, hy⟩ := hy
      have e2 : s2 = s := hy2.2
      subst e2
      obtain ⟨y3, hy3, hy⟩ := hy
      have e3 : y3 = ((), { s2 with machineState := ms' }) := hy3
      subst e3
      have e4 : y = (a, { s2 with machineState := ms' }) := hy
      rw [e4]; exact ⟨rfl, rfl⟩
    intro f d p x hx hm
    rw [q.2] at hx; rw [q.1] at hm
    exact h f d p x hx hm
  have key := doIpcTransfer_genA (R := R) (B := B) (fun _ _ h => h.1)
    (fun t f s y hy => ⟨UFrA.of_fr (asUser_presA t f s y hy), asUser_tpres t f s y hy, fun h => by
      obtain ⟨x, uc, hx, e⟩ := asUser_spec hy
      rw [e]; exact h.ofTcbRepl hx rfl rfl⟩)
    (fun a s y hy => ⟨UFrA.of_fr (doMachineOp_presA _ (loadWord_keepA a) s y hy), doMachineOp_tpres _ s y hy,
      hM _ s y hy⟩)
    (rbo := ipcBufOfA true xr) (fun rb e k hk v s y hy => by
      refine ⟨by show UFrA (BufBytesA (ipcBufOfA true xr)) _ _; rw [e]; exact storeWordOffs_ufrA rb hk v s y hy, ?_⟩
      have : PresR (fun a b : State Unit => TKeepA a b ∧ (RqDomPrio a → RqDomPrio b))
          (storeWordOffs (Z := Unit) rb k v) := by
        haveI : PreO (fun a b : State Unit => TKeepA a b ∧ (RqDomPrio a → RqDomPrio b)) :=
          ⟨fun s => ⟨PreO.refl s, id⟩, fun h1 h2 => ⟨PreO.trans h1.1 h2.1, fun h => h2.2 (h1.2 h)⟩⟩
        unfold storeWordOffs
        exact PresR.bind PresR.get fun _ => PresR.bind (PresR.assert _) fun _ s y hy =>
          ⟨doMachineOp_tpres _ s y hy, hM _ s y hy⟩
      exact this s y hy)
    hPl sf hR hV htr hks hkr rfl hf hal ep badge grant hcaps
  exact fun x hx => (key σ rfl x hx).2

/-- **`SchedValidA` across `send_ipc` to a waiting receiver** (module docstring): no donation, an inactive sender, or
the donating reply push. -/
theorem sendIpc_recv_schedValidA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64} {e : ObjRef} {q : List ObjRef}
    (htr : th d = some .tcb) (hk : σ.kheap e = some (.endpoint (.recvEP (specPtr d :: q))))
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hf : xt.tcbFault = none) (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (blk call : Bool) (badge : Badge) (g gr cd : Bool)
    (hcaps : g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    {e' : ObjRef} {rep : Option ObjRef} {dd : ReceiverPayload} (hst : xd.tcbState = .blockedOnReceive e' rep dd)
    (hbr : (call = false ∧ cd = false) ∨ (call = true ∧ ((g = false ∧ gr = false) ∨ rep = none)) ∨
      (call = true ∧ (g = true ∨ gr = true) ∧ rep ≠ none ∧ cd = true ∧ specPtr t ≠ specPtr d ∧
        xd.tcbSchedContext = none ∧ ActTcbA σ (specPtr t)) ∨
      (call = true ∧ (g = true ∨ gr = true) ∧ rep ≠ none ∧ cd = true ∧ specPtr t ≠ specPtr d ∧
        xd.tcbSchedContext ≠ none ∧ ActTcbA σ (specPtr t)))
    (hI : SchedValidA σ) (hD : RqDomPrio σ) :
    ∀ x ∈ (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e σ).1, SchedValidA x.2 := by
  suffices H : HT (fun s => s = σ) (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e) (fun _ s => FIA s) from
    fun x hx => SchedValidB.toA (H σ rfl x hx).1 (H σ rfl x hx).2
  have hFI : FIA σ := SchedValidA.toFIA hI
  have hBA : BAs [specPtr d] σ := fun u hu x sc ex hs => by
    obtain rfl := List.mem_singleton.1 hu
    have : x = xd := KernelObject.tcb.inj (Option.some.inj (ex.symm.trans hkd))
    subst this
    exact ⟨x, sc, ex, hs, hFI.1.blk _ x sc ex (by rw [hst]; rfl) hs⟩
  unfold sendIpc
  intro s hs x hx
  subst hs
  obtain ⟨y, hy, hx'⟩ := mem_bindA.1 hx
  clear hx
  rw [getEndpoint_eq hk] at hy
  have ey : y = (.recvEP (specPtr d :: q), s) := hy
  subst ey
  revert x hx'
  cases blk <;> dsimp only
  all_goals
    refine HT.atA (P := fun σ' => σ' = s) ?_ rfl
    refine HT.bind (Q := fun _ s1 => FIA s1 ∧ RqDomPrio s1 ∧ BAs [specPtr d] s1 ∧ TcbKeepA s s1 ∧ SchedFrameA s s1 ∧
        SIKA s.idleThread (fun _ => True) (fun _ => False) false s s1) (fun σ' h z hz => ?_) fun _ => ?_
    · subst h
      have h1 := (HT.ofTC' (by unfold tcbEpDequeue; tpres) (by unfold tcbEpDequeue; cpres) (BAs [specPtr d])
        (fun _ _ k h => h.ofTKeep k) :
        HT _ (tcbEpDequeue (Z := Unit) (specPtr d) e) _) σ' ⟨hFI, hD, hBA⟩ z hz
      exact ⟨h1.1, h1.2.1, h1.2.2, TKInst.pres σ' z hz, SPresInst.pres σ' z hz, tcbEpDequeue_sikA _ _ trivial σ' z hz⟩
    refine HT.bind (Q := fun rs s1 => (FIA s1 ∧ RqDomPrio s1 ∧ BAs [specPtr d] s1 ∧ TcbKeepA s s1 ∧
        SchedFrameA s s1 ∧ SIKA s.idleThread (fun _ => True) (fun _ => False) false s s1) ∧
        rs = .blockedOnReceive e' rep dd) (fun σ' h z hz => ?_) fun rs => ?_
    · have hz' : z = (xd.tcbState, σ') := by
        unfold getThreadState at hz
        exact threadGet_valA _ (h.2.2.2.1 _ _ hkd) hz
      subst hz'
      exact ⟨h, hst⟩
    intro σ' ⟨h, ers⟩ z hz
    subst ers
    dsimp only at hz
    obtain ⟨w, hw, hz1⟩ := mem_bindA.1 hz
    clear hz
    have ew : w = (rep, σ') := hw
    subst ew
    obtain ⟨u, hu, hz2⟩ := mem_bindA.1 hz1
    clear hz1
    have hT := doIpcTransfer_tkA hPl sf (hR.specSchedA h.2.2.2.2.1.1) hV htr (h.2.2.2.1 _ _ hkt)
      (h.2.2.2.1 _ _ hkd) hf hal _ _ _ hcaps u hu
    have hS : SIKA s.idleThread (fun _ => True) (fun _ => False) false σ' u.2 :=
      doIpcTransfer_sikA hPl sf (hR.specSchedA h.2.2.2.2.1.1) hV htr (h.2.2.2.1 _ _ hkt)
        (h.2.2.2.1 _ _ hkd) hf hal _ _ _ hcaps σ' rfl u hu
    have hNF : NoFaultA (specPtr t) u.2 := NoFaultA.sik (fun x hx => by
      rw [h.2.2.2.1 _ _ hkt] at hx
      have : xt = x := KernelObject.tcb.inj (Option.some.inj hx)
      rw [← this]; exact hf) hS
    revert z hz2
    let K : State Unit → Prop := fun s1 => (FIA s1 ∧ RqDomPrio s1 ∧ BAs [specPtr d] s1) ∧
      SIKA s.idleThread (fun _ => True) (fun _ => False) false s s1
    refine HT.atA (P := fun s1 => K s1 ∧ NoFaultA (specPtr t) s1) ?_
      ⟨⟨⟨h.1.ofTKeep hT.1, hT.2 h.2.1, h.2.2.1.ofTKeep hT.1⟩, h.2.2.2.2.2.trans hS⟩, hNF⟩
    refine HT.bind (Q := fun _ s1 => (K s1 ∧ NoFaultA (specPtr t) s1) ∧
      (rep ≠ none → StIs (specPtr d) .inactive s1)) ?_ fun _ => ?_
    · cases rep with
      | none => exact HT.pure () (fun _ h => ⟨h, fun c => absurd rfl c⟩)
      | some r =>
        intro s1 h z hz
        have a := replyUnlinkTcbD (specPtr d) r s1 s1 ⟨h.1.1.1, h.1.1.2.1, KI.refl _ s1, h.1.1.2.2⟩ z hz
        have b := replyUnlinkTcb_sikA (i := s.idleThread) (M := fun _ => True) (N := fun _ => False) (don := false)
          (specPtr d) r trivial s1 z hz
        exact ⟨⟨⟨⟨a.1, a.2.1, a.2.2.2⟩, h.1.2.trans b⟩, h.2.sik b⟩,
          fun _ => replyUnlinkTcb_stA (specPtr d) r s1 trivial z hz⟩
    refine HT.bind (Q := fun _ s1 => (K s1 ∧ NoFaultA (specPtr t) s1) ∧
        (rep ≠ none → StIs (specPtr d) .inactive s1))
      (fun s1 h z hz => by
        have e : z.2 = s1 := ((threadGet_eqPres _ _) s1 z hz).symm
        rw [e]; exact h) fun scOpt => ?_
    refine HT.bind (Q := fun fault s1 => (K s1 ∧ (rep ≠ none → StIs (specPtr d) .inactive s1)) ∧ fault = none)
      (HT.threadGet _ (specPtr t) fun s1 h x hx => ⟨⟨h.1.1, h.2⟩, h.1.2 x hx⟩) fun fault => ?_
    intro s1 ⟨⟨⟨h1, hk⟩, hin⟩, ef⟩ z hz
    subst ef
    revert z hz
    refine HT.atA (P := fun s2 => s2 = s1) ?_ rfl
    refine HT.mono (P := fun s2 => (FIA s2 ∧ RqDomPrio s2 ∧ BAs [specPtr d] s2) ∧ s2 = s1) ?_
      (fun s2 e => ⟨e ▸ h1, e⟩) (fun _ _ h => h)
    have inact : HT (fun s2 => (FIA s2 ∧ RqDomPrio s2 ∧ BAs [specPtr d] s2) ∧ s2 = s1)
        (setThreadState (Z := Unit) (specPtr t) .inactive) (fun _ s2 => FIA s2 ∧ BAs [specPtr d] s2) :=
      HT.mono (setThreadStateD (specPtr t) .inactive rfl (BAs [specPtr d]) (fun σ x hx h => h.tcbUpd hx rfl)
        (fun σ a h => h.act a)) (fun _ h => h.1) (fun _ _ h => ⟨h.1, h.2.2.1⟩)
    split_ifs with c1 c2
    · refine HT.bind (Q := fun _ s2 => FIA s2 ∧ BAs [specPtr d] s2) ?_ fun _ => sendTail_fia _
      rcases hbr with ⟨rfl, -⟩ | ⟨-, hn⟩ | ⟨-, -, hr, rfl, htd, hd0, hact⟩ | ⟨-, -, -, rfl, htd, hdc, hact⟩
      · simp at c1
      · refine absurd c2 (fun c => ?_)
        rcases hn with ⟨rfl, rfl⟩ | rfl
        · simp at c
        · exact c.2 rfl
      · obtain ⟨x, sc, ex, es, y, n, ey, ea⟩ := hact
        have hx : x = xt := KernelObject.tcb.inj (Option.some.inj (ex.symm.trans hkt))
        subst hx
        refine HT.mono (replyPushDon_fia (sc := sc) (Ne.symm htd)) (fun s2 h => ?_) (fun _ _ h => h)
        obtain ⟨⟨f, rq, -⟩, e⟩ := h
        subst e
        obtain ⟨xt', hxt', exs⟩ := hk.tcbScA ex
        obtain ⟨xd', hxd', exd⟩ := hk.tcbScA hkd
        obtain ⟨y', ey', gy⟩ := hk.scF ey
        refine ⟨f, rq, ⟨xt', sc, hxt', exs.trans es, y', n, ey', by unfold scActive at ea ⊢; rw [gy.rm]; exact ea⟩,
          fun w hw => ?_, fun w hw => ?_, hin hr⟩
        · rw [hxt'] at hw
          obtain rfl : xt' = w := KernelObject.tcb.inj (Option.some.inj hw)
          exact exs.trans es
        · rw [hxd'] at hw
          obtain rfl : xd' = w := KernelObject.tcb.inj (Option.some.inj hw)
          exact exd.trans hd0
      · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hdc
        obtain ⟨x, sc, ex, es, y, n, ey, ea⟩ := hact
        have hx : x = xt := KernelObject.tcb.inj (Option.some.inj (ex.symm.trans hkt))
        subst hx
        refine HT.mono (replyPushCalleeSc_fia (c := c) (Ne.symm htd)) (fun s2 h => ?_) (fun _ _ h => h)
        obtain ⟨⟨f, rq, hba⟩, e⟩ := h
        subst e
        obtain ⟨xt', hxt', exs⟩ := hk.tcbScA ex
        obtain ⟨xd', hxd', exd⟩ := hk.tcbScA hkd
        obtain ⟨y', ey', gy⟩ := hk.scF ey
        refine ⟨f, rq, ⟨xt', sc, hxt', exs.trans es, y', n, ey', by unfold scActive at ea ⊢; rw [gy.rm]; exact ea⟩,
          fun w hw => ?_, hba⟩
        rw [hxd'] at hw
        obtain rfl : xd' = w := KernelObject.tcb.inj (Option.some.inj hw)
        exact exd.trans hc
    · exact HT.bind inact fun _ => sendTail_fia _
    · refine HT.bind (Q := fun _ s2 => FIA s2 ∧ BAs [specPtr d] s2)
        (HT.when (fun hg => ?_) (fun _ _ h => ⟨h.1.1, h.1.2.2⟩)) fun _ => sendTail_fia _
      rcases hbr with ⟨-, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd hg.1 (by simp)
      · exact absurd (Or.inl rfl) c1
      · exact absurd (Or.inl rfl) c1
      · exact absurd (Or.inl rfl) c1

end

end

end Fl4ProofsA64.P3.Sched
