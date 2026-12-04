/-
P3 (aarch64, A64-P3 Stage 3, dispatch restore): **what a send to a waiting receiver leaves for the body end.**

* **`WakeEndA σ σ'`**: the budget frame (`BLA`), `SwA`, and the current thread's state when the action resumes.
* **`JStage3A.scBoundA`**: at the record, the thread of an SC is bound to it (FL4's `TSc`, the forward link).
* **`BodyEndA.ofWakeA`**: `BodyEndA` from `WakeEndA` and the end record: the current SC's thread is bound to it
  (`scBoundA`), so `ZeroConsA` keeps it out of the release queue while time is consumed. No release-queue fact and no
  donation case split.
* **`sendIpc_recv_endA`**: `send_ipc` to a waiting receiver, faulted senders included, from a state with no pending
  switch: `SwA`; a current sender that calls or is faulted leaves the action not resuming.
* **`sendIpc_recv_blFA`**: the budget frame across the same, faulted senders included.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SendFaultValidA
import Fl4ProofsA64.P3.Stage3RecvSendSwA
import Fl4ProofsA64.P3.Stage3SendBudgetA
import Fl4ProofsA64.P3.Stage3BodyCurA
import Fl4ProofsA64.P3.Stage3RecvSendCscA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Classical

noncomputable section

/-! ## The body end -/

/-- **What a waking send leaves** (module docstring). -/
structure WakeEndA (σ σ' : State Unit) : Prop where
  bl : BLA σ σ'
  sw : SwA σ'
  run : σ'.schedulerAction = .resumeCurThread → ∀ x, σ'.kheap σ.curThread = some (.tcb x) →
    x.tcbState = .running ∨ x.tcbState = .restart

/-- The budget frame across a TCB write. -/
theorem BLA.tcbW {σ : State Unit} {p : ObjRef} {x y : Tcb} (hk : σ.kheap p = some (.tcb x)) :
    BLA σ { σ with kheap := Function.update σ.kheap p (some (.tcb y)) } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, id, fun z n h => ?_⟩
  have ne : σ.curSc ≠ p := fun e => by
    have h' : Function.update σ.kheap p (some (.tcb y)) σ.curSc = some (.schedContext z n) := h
    rw [e, Function.update_self] at h'
    cases h'
  have h' : σ.kheap σ.curSc = some (.schedContext z n) := by simpa [Function.update_of_ne ne] using h
  exact ⟨z, h', rfl, rfl⟩

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ' : State Unit} {m : McState}

/-- **The SC's thread is bound to it** at the record (module docstring). -/
theorem _root_.Fl4ProofsA64.P3.JStage3A.scBoundA {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {c : U64} (hc : c ∈ Z.C) {y : SchedContext} {k : Nat} {o : ObjRef}
    (hk : σ.kheap (scRenA m c) = some (.schedContext y k)) (ho : y.scTcb = some o) :
    ∃ x, σ.kheap o = some (.tcb x) ∧ x.tcbSchedContext = some (scRenA m c) := by
  obtain ⟨y', k', hy', ht⟩ := J.sr.sch.sc c hc
  rw [hk] at hy'
  obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hy')
  obtain ⟨hz0, e0⟩ := optRef_some (ht.symm.trans ho)
  have hz : L.mem s (scTcbA c) ≠ 0#u64 := by simpa [scTcbA, layout.sc.TCB] using hz0
  have e : specPtr (L.mem s (scTcbA c)) = o := by simpa [scTcbA, layout.sc.TCB] using e0
  have hscH : c ∈ H.scs := J.scs.symm ▸ hc
  have hX := J.blkA.2.2.1.2.2
  have hT : L.mem s (scTcbA c) ∈ Z.T := J.tcbs ▸ hX.yt.1 c hscH hz
  have hb := hX.tsc c hscH (J.scNZ c hc) hz
  obtain ⟨x, hx, hxs⟩ := J.sr.sch.tcb _ hT
  refine ⟨x, e ▸ hx, ?_⟩
  rw [hxs, hb, optScA, if_neg (J.scNZ c hc)]

/-- **`BodyEndA` from `WakeEndA`** (module docstring). -/
theorem _root_.Fl4ProofsA64.P3.Sched.BodyEndA.ofWakeA {nA : U64} {Q : U64 → U64 → List U64}
    {Rl : U64 → List U64} {stack' : U64 → List U64} {s' : S} {a' : A}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (J2 : JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s' a' σ' m)
    (E : WakeEndA σ σ') : BodyEndA σ σ' m := by
  have hd : ∀ y' y : SchedContext, y'.scRefills = y.scRefills → refillHd y' = refillHd y := fun y' y e => by
    unfold refillHd; rw [e]
  have ha : ∀ y' y : SchedContext, y'.scRefillMax = y.scRefillMax → scActive y' = scActive y := fun y' y e => by
    unfold scActive; rw [e]
  have htime := E.bl.time
  have hlast := E.bl.lmt
  have hcsc := E.bl.csc
  have hcon := E.bl.used
  have hcur := E.bl.ct
  have hobj := E.bl.sc
  refine ⟨⟨⟨?_, fun y' k hk _ _ => ?_, fun h x hx => ?_⟩, E.sw, fun h => ?_, fun y' k hk _ _ hc0 o ho => ?_⟩, hcur⟩
  · have := J.validTime
    unfold ValidMachineTimeA at this ⊢
    rw [htime, hlast]; exact this
  · rw [hcsc] at hk
    obtain ⟨y, hy, e1, e2⟩ := hobj y' k hk
    constructor
    · intro z j hz
      rw [hcsc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hd _ _ e1, hcon, htime]
      exact J.offReady y k hy
    · intro hpos z j hz hactive
      rw [hcsc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hd _ _ e1, hcon, htime]
      rw [hcon] at hpos
      refine J.offOK hpos y k hy fun h => ?_
      rw [← ha _ _ e2]; exact hactive (hcsc ▸ h)
  · rw [hcur] at hx
    rcases E.run h x hx with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rw [hcsc] at h ⊢; exact J.curScNotIdle h
  · rw [hcsc] at hk
    have htZ := J.sr.curT
    have h0 := J.cur.2
    obtain ⟨xc, hxc, hxcs, -⟩ := J.curInv.tcb
    obtain ⟨z, hz, hzs⟩ := J.sr.sch.tcb _ htZ
    rw [J.j.1.sch.curThread] at hxc
    rw [hz] at hxc
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hxc)
    have es : σ.curSc = scRenA m (L.mem s (scA (L.curW s))) := by
      rw [hzs, optScA, if_neg h0] at hxcs
      exact (Option.some.inj hxcs).symm
    have hc : L.mem s (scA (L.curW s)) ∈ Z.C := J.sr.rest.scMem _ htZ h0
    rw [es] at hk
    obtain ⟨x, hx, hxs⟩ := J2.scBoundA hc hk ho
    exact fun hm => hc0 (J2.sinv.zc _ _ hx (hxs.trans (by rw [hcsc, es])) hm)

end

/-! ## The send -/

theorem SIKA.noSwA {i : ObjRef} {M : ObjRef → Prop} {don : Bool} {σ σ' : State Unit}
    (h : SIKA i M (fun _ => False) don σ σ') (n : NoSwA σ) : NoSwA σ' := fun u e => by
  rcases h.act with a | a | ⟨y, hy, -⟩
  · rw [a] at e; exact n u e
  · rw [a] at e; cases e
  · exact hy

/-- A thread made not runnable while current: the action is not `resumeCurThread` after. -/
theorem setThreadState_noResA (t : ObjRef) (ts : ThreadState) (hts : runnable ts = false) :
    HT (fun σ => σ.curThread = t) (setThreadState (Z := Unit) t ts)
      (fun _ σ => σ.schedulerAction ≠ .resumeCurThread) := by
  unfold Fl4SpecA64.setThreadState
  refine HT.bind (Q := fun _ σ => σ.curThread = t ∧ StIs t ts σ) (fun σ h r hr => ?_) fun _ σ h r hr => ?_
  · obtain ⟨x, -, e⟩ := threadSet_memA _ t hr
    rw [e]
    refine ⟨h, fun y hy => ?_⟩
    have : ({ x with tcbState := ts } : Tcb) = y := by simpa using hy
    rw [← this]
  · rw [setThreadStateAct_eq] at hr
    have e : r = ((), stsAct σ t) := hr
    rw [e]
    unfold stsAct
    split_ifs with c
    · intro h'; cases h'
    · intro hres
      refine c ⟨h.1.symm, hres, fun hs => ?_⟩
      obtain ⟨-, -, x, hx, hr'⟩ := schedulable_actA hs
      rw [h.2 x hx, hts] at hr'
      cases hr'

/-- A budget-keeping step keeps "the action does not resume". -/
theorem noRes_kb {α : Type} {m : SMonad Unit α} (h : KPresB m) :
    HT (fun σ => σ.schedulerAction ≠ .resumeCurThread) m (fun _ σ => σ.schedulerAction ≠ .resumeCurThread) :=
  fun σ hσ r hr e => hσ ((h σ r hr).act e)

theorem replyPush_noResA (t d r : ObjRef) (cd : Bool) :
    HT (fun σ => σ.curThread = t) (replyPush (Z := Unit) t d r cd)
      (fun _ σ => σ.schedulerAction ≠ .resumeCurThread) := by
  unfold replyPush
  have ct : ∀ {β : Type} {m : SMonad Unit β}, KPresB m →
      HT (fun σ => σ.curThread = t) m (fun _ σ => σ.curThread = t) :=
    fun h σ hσ r hr => (h σ r hr).ct.trans hσ
  refine HT.bind (ct (by kbres)) fun a => ?_
  refine HT.bind (ct (by kbres)) fun b => ?_
  refine HT.bind (ct (by kbres)) fun _ => ?_
  refine HT.bind (setThreadState_noResA t _ rfl) fun _ => ?_
  exact noRes_kb (by kbres)

/-- **The tail of `send_ipc` from a state with no pending switch** keeps "the action does not
resume" and leaves `SwA`. -/
theorem sendTail_endA (d : ObjRef) (Nr : Prop) :
    HT (fun σ => (FIA σ ∧ BAs [d] σ) ∧ (NoSwA σ ∧ (Nr → σ.schedulerAction ≠ .resumeCurThread)))
      (do setThreadState (Z := Unit) d .running
          let destSc ← getTcbObjRef Tcb.tcbSchedContext d
          ifSporadicCurScTestRefillUnblockCheck destSc
          possibleSwitchTo d)
      (fun _ σ => SwA σ ∧ (Nr → σ.schedulerAction ≠ .resumeCurThread)) := by
  have refill : ∀ sc : Option ObjRef, TPres (ifSporadicCurScTestRefillUnblockCheck (Z := Unit) sc) := fun sc => by
    unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck; tpres
  have sw : HT (fun σ => (FIA σ ∧ BAs [d] σ) ∧ NoSwA σ)
      (do setThreadState (Z := Unit) d .running
          let destSc ← getTcbObjRef Tcb.tcbSchedContext d
          ifSporadicCurScTestRefillUnblockCheck destSc
          possibleSwitchTo d) (fun _ σ => SwA σ) := by
    let P : State Unit → Prop := fun σ => (FIA σ ∧ BAs [d] σ) ∧ (NoSwA σ ∧ StIs d .running σ)
    refine HT.bind (Q := fun _ σ => P σ) (htAnd (HT.mono (setThreadState_fia d .running rfl (BAs [d])
          (fun σ p x x' hx h1 h => h.tcbUpd hx h1) (fun σ a h => h.act a)) (fun _ h => h.1) (fun _ _ h => h)) ?_)
      fun _ => ?_
    · unfold Fl4SpecA64.setThreadState
      refine HT.bind (Q := fun _ σ => NoSwA σ ∧ StIs d .running σ) (fun σ h r hr => ?_) fun _ σ h r hr => ?_
      · obtain ⟨x, -, e⟩ := threadSet_memA _ d hr
        rw [e]
        refine ⟨fun u => h.2 u, fun y hy => ?_⟩
        have : ({ x with tcbState := .running } : Tcb) = y := by simpa using hy
        rw [← this]
      · rw [setThreadStateAct_eq] at hr
        have e : r = ((), stsAct σ d) := hr
        rw [e]
        exact ⟨stsAct_noSwA σ d h.1, fun y hy => h.2 y (by rwa [stsAct_kheap] at hy)⟩
    refine HT.bind (Q := fun _ σ => P σ) (fun σ h z hz => by
      have e : z.2 = σ := by
        unfold getTcbObjRef at hz
        exact ((threadGet_eqPres _ _) σ z hz).symm
      rw [e]; exact h) fun sc => ?_
    refine HT.bind (Q := fun _ σ => P σ) (fun σ h z hz => by
      have k := refill sc σ z hz
      refine ⟨⟨h.1.1.ofTKeep k, h.1.2.ofTKeep k⟩, fun u e => h.2.1 u ?_, (StIs.frame d .running).keep σ _ k h.2.2⟩
      rw [← k.2.2.2.2.1]; exact e) fun _ => ?_
    exact HT.mono (possibleSwitchTo_swRunA d)
      (fun σ h => ⟨fun u e => absurd e (h.2.1 u), fun x hx => by rw [h.2.2 x hx]; rfl,
        h.1.2 d (List.mem_singleton_self d)⟩) (fun _ _ h => h)
  intro σ h r hr
  refine ⟨sw σ ⟨h.1, h.2.1⟩ r hr, fun c => ?_⟩
  have nr : HT (fun σ => σ.schedulerAction ≠ .resumeCurThread)
      (do setThreadState (Z := Unit) d .running
          let destSc ← getTcbObjRef Tcb.tcbSchedContext d
          ifSporadicCurScTestRefillUnblockCheck destSc
          possibleSwitchTo d) (fun _ σ => σ.schedulerAction ≠ .resumeCurThread) := by
    refine HT.bind (noRes_kb KPresBInst.pres) fun _ => ?_
    refine HT.bind (noRes_kb KPresBInst.pres) fun sc => ?_
    refine HT.bind (noRes_kb (show KPresB (ifCondRefillUnblockCheck (Z := Unit) sc (some false) (some false)) from KPresBInst.pres)) fun _ => ?_
    exact noRes_kb KPresBInst.pres
  exact nr σ (h.2.2 c) r hr

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`send_ipc` to a waiting receiver from a state with no pending switch** (module docstring). -/
theorem sendIpc_recv_endA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64} {e : ObjRef} {q : List ObjRef}
    (htr : th d = some .tcb) (hk : σ.kheap e = some (.endpoint (.recvEP (specPtr d :: q))))
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (blk call : Bool) (badge : Badge) (g gr cd : Bool)
    (hcase : XferCaseA xt g)
    {e' : ObjRef} {rep : Option ObjRef} {dd : ReceiverPayload} (hst : xd.tcbState = .blockedOnReceive e' rep dd)
    (hbr : (call = false ∧ cd = false ∧ xt.tcbFault = none) ∨
      ((call = true ∨ xt.tcbFault ≠ none) ∧ ((g = false ∧ gr = false) ∨ rep = none)) ∨
      ((call = true ∨ xt.tcbFault ≠ none) ∧ (g = true ∨ gr = true) ∧ rep ≠ none ∧ specPtr t ≠ specPtr d ∧
        ActTcbA σ (specPtr t) ∧ (cd = true → xd.tcbSchedContext = none)) ∨
      ((call = true ∨ xt.tcbFault ≠ none) ∧ (g = true ∨ gr = true) ∧ rep ≠ none ∧ cd = true ∧
        specPtr t ≠ specPtr d ∧ xd.tcbSchedContext ≠ none ∧ ActTcbA σ (specPtr t)) ∨
      (call = false ∧ cd = true ∧ xt.tcbFault = none ∧ rep ≠ none ∧ xd.tcbSchedContext = none ∧
        ActTcbA σ (specPtr t)))
    (hI : SchedValidA σ) (hD : RqDomPrio σ)
    (hnsw : NoSwA σ) (hDon : DonA σ (specPtr t) xt)
    (hti : specPtr t ≠ σ.idleThread) (hdi : specPtr d ≠ σ.idleThread) :
    ∀ x ∈ (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e σ).1,
      SwA x.2 ∧ (σ.curThread = specPtr t ∧ (call = true ∨ xt.tcbFault ≠ none) →
        x.2.schedulerAction ≠ .resumeCurThread) := by
  exact sendIpc_recv_gFA hPl sf hR hV htr hk hkt hkd hal blk call badge g gr cd hcase hst hbr hI hD
    (Mid := fun s => NoSwA s ∧ (σ.curThread = specPtr t ∧ (call = true ∨ xt.tcbFault ≠ none) →
      s.schedulerAction ≠ .resumeCurThread))
    (Post := fun s => SwA s ∧ (σ.curThread = specPtr t ∧ (call = true ∨ xt.tcbFault ≠ none) →
      s.schedulerAction ≠ .resumeCurThread))
    (sendTail_endA (specPtr d) _)
    (fun s1 hs _ _ x hx => by
      have k := setThreadState_sikA (i := σ.idleThread) (M := fun _ => True) (N := fun _ => False) (don := false)
        (specPtr t) trivial .inactive (by intro h; cases h) s1 x hx
      exact ⟨k.noSwA (hs.noSwA hnsw), fun h => setThreadState_noResA (specPtr t) .inactive rfl s1
        (by rw [hs.frame]; exact h.1) x hx⟩)
    (fun s1 hs _ _ _ x hx => by
      have k := replyPush_sikA (i := σ.idleThread) (M := fun _ => True) (N := fun _ => False) (d := specPtr d)
        (r := the rep) hkt hDon trivial trivial hti hdi cd s1 hs x hx
      exact ⟨k.noSwA (hs.noSwA hnsw), fun h => replyPush_noResA _ _ _ _ s1
        (by rw [hs.frame]; exact h.1) x hx⟩)
    (fun s1 hs c1 => ⟨hs.noSwA hnsw, fun c => absurd c.2 c1⟩)
    (fun s1 hs h x hx => by
      obtain ⟨hcl, -, hf, -, -, ⟨x0, sc, ex, es, -⟩⟩ := h
      have hx0 : x0 = xt := KernelObject.tcb.inj (Option.some.inj (ex.symm.trans hkt))
      subst hx0
      have k := donPlain_sikA (i := σ.idleThread) (M := fun _ => True) (N := fun _ => False) (d := specPtr d)
        hkt hDon trivial hti hdi (by rw [es]; simp) s1 hs x hx
      refine ⟨k.noSwA (hs.noSwA hnsw), fun c => ?_⟩
      rcases c.2 with h | h
      · rw [hcl] at h; cases h
      · exact absurd hf h)

end

/-! ## The budget frame from a faulted sender -/

theorem doFaultTransfer_blA (badge : Data) (snd rcv : ObjRef) (buf : Option ObjRef) :
    PresR BLA (doFaultTransfer (Z := Unit) badge snd rcv buf) := by
  refine doFaultTransfer_genA (R := BLA) (fun a b e => e ▸ PreO.refl a) (fun t f => PresR.blA (asUser_bkA t f))
    (fun p => ?_) _ _ _ _ (fun s x regs hx => BLA.tcbW hx) (fun rb _ k _ v => storeWordOffs_blA rb k v)
  have w : ∀ c, PresR BLA (setScObjRef (Z := Unit) scConsumedUpdate p c) := fun c s r hr => by
    obtain ⟨z, n, hk, e⟩ := updateSchedContext_memA p _ hr
    rw [e]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, id, fun y' k h => ?_⟩
    by_cases c' : s.curSc = p
    · rw [c'] at h ⊢
      have h' := KernelObject.schedContext.inj (Option.some.inj ((Function.update_self p _ s.kheap).symm.trans h))
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨z, hk, rfl, rfl⟩
    · exact ⟨y', by simpa [Function.update_of_ne c'] using h, rfl, rfl⟩
  unfold schedContextUpdateConsumed
  refine PresR.bind (fun s x hx => by rw [← getSchedContext_eqPres p s x hx]; exact PreO.refl s) fun _ =>
    PresR.bind (PresR.pure _) fun _ => ?_
  exact PresR.ite' (PresR.bind (w _) fun _ => PresR.pure _) (PresR.bind (w _) fun _ => PresR.pure _)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`send_ipc` to a waiting receiver keeps the budget frame**, faulted senders included (module docstring). -/
theorem sendIpc_recv_blFA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64} {e : ObjRef} {q : List ObjRef}
    (htr : th d = some .tcb) (hk : σ.kheap e = some (.endpoint (.recvEP (specPtr d :: q))))
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (blk call : Bool) (badge : Badge) (g gr cd : Bool) (hcase : XferCaseA xt g) :
    ∀ x ∈ (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e σ).1, BLA σ x.2 := by
  rcases hcase with ⟨hf, hcaps⟩ | ⟨f, hf⟩
  · exact sendIpc_recv_blA hPl sf hR hV htr hk hkt hkd hf hal blk call badge g gr cd hcaps
  suffices H : PresRC (UBA (BufBytesA (ipcBufOfA true xd))) (· = σ)
      (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e) from fun x hx => (H σ rfl x hx).2
  unfold sendIpc
  refine PresRC.bind_oneA (getEndpoint_eq hk) ?_
  refine PresRC.monoPA (P' := fun s => TcbKeepA σ s ∧ UBA (BufBytesA (ipcBufOfA true xd)) σ s)
    (fun s h => h ▸ ⟨fun _ _ h => h, PreO.refl s⟩) ?_
  cases blk <;> dsimp only
  all_goals
    refine PresRC.bind_inv (stepKBA _) fun _ => ?_
    refine PresRC.bind_inv (stepKBA _) fun recvState => ?_
    cases recvState
    case blockedOnReceive a r dd =>
      dsimp only
      refine PresRC.bind_pureA r ?_
      refine PresRC.bind_last (fun s hs x hx => ?_) (fun _ => PresR.andA (PresR.ufrA (by spres)) (PresR.blA (by kbres)))
      have hR' := hR.specSchedA hs.2.1.1
      have h1 := doIpcTransfer_any_ufrA hPl sf hR' hV htr (hs.1 _ _ hkt) (hs.1 _ _ hkd) hal _ _ _
        (Or.inr ⟨f, hf⟩) s rfl x hx
      have h2 : PresRC BLA (· = s) (doIpcTransfer (Z := Unit) (specPtr t) (some e) badge g (specPtr d)) :=
        doIpcTransfer_fault_genA (hs.1 _ _ hkt) (hs.1 _ _ hkd) hf _ _ _ (doFaultTransfer_blA _ _ _ _)
      exact ⟨h1, h2 s rfl x hx⟩
    all_goals (dsimp only; exact PresRC.bind_fail)

end

end

end Fl4ProofsA64.P3.Sched
