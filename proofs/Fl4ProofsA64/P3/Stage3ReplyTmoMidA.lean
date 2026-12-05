/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **the mid-Reply state where the SC tail takes the timeout send**, shared by
the live and the faulted Reply.

* **`ReplyTmoMidA`**: the facts at the state reached after the reply removal, the transfer (or the fault reply) and
  the state write (`s4` / `σ4`), from the Reply's pre-state (`s1` / `σ1`): the caller `t` runnable and unqueued, its
  SC tail's relation `SchedSRB … t`, the endpoint and reply-stack relations, the write sets, the donating `SIKA`
  (from `σ0`: `σ1`, or `σ1` with `t`'s fault cleared), `FIA`, `BoundActive`, `RqDomPrio`, `QSendA`, `RepSubA` and the
  user-memory frame (`t`'s IPC buffer). `do_reply_transfer_keepTA` / `_keepFTA` hand it to the timeout continuation.
* `replyLive_midXA`, `replyFault_midXA`: the spec facts (and, live, no pending switch to the caller) of the bundle not given by `replyLive_midA` /
  `replyFault_midA`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyFaultMidA
import Fl4ProofsA64.P3.Stage3ReplyRemQA
import Fl4ProofsA64.P3.Stage3ReplyWakeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4SpecA64

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **The mid-Reply state of the timeout send** (module docstring). -/
structure ReplyTmoMidA (Z : XSetsA) (m : McState) (κ : U64 → U64) (E Rp : Set U64) (Bf : Set (U64 × Word))
    (s1 : S) (σ1 σ0 : State Unit) (t : U64) (Wn : U64 → Prop) (s4 : S) (σ4 : State Unit)
    (Q : U64 → U64 → List U64) (R' : U64 → List U64) (stack' : U64 → List U64) (x : Tcb) : Prop where
  sr : SchedSRB st { Z with Q := Q, R := R' } m κ s4 σ4 (specPtr t)
  stq : StEqA Z.T (L.mem s4) σ4
  kx : σ4.kheap (specPtr t) = some (.tcb x)
  run : runnable x.tcbState = true
  nq : ∀ d p, specPtr t ∉ σ4.readyQueues d p
  nrel : specPtr t ∉ σ4.releaseQueue
  ep : EpStateRel Z.T E Rp Bf (L.mem s4) σ4
  rs : ReplyStackRelA (L.mem s4) Rp Z.C σ4 (scNameA m) stack'
  w : WritesIn st s1 s4 (ReplyFootW (st := st) Z m σ1 s1 E Rp Bf)
  wn : WritesIn st s1 s4 Wn
  sz : SSzA σ1 σ4
  clr : σ0 = σ1 ∨ ∃ y, σ1.kheap (specPtr t) = some (.tcb y) ∧ σ0 = faultClrA σ1 (specPtr t) y
  keep : SIKA σ1.idleThread (· = specPtr t) (· = specPtr t) true σ0 σ4
  fia : FIA σ4
  bnd : BoundActive (specPtr t) σ4
  dom : RqDomPrio σ4
  qs : QSendA σ1 σ4
  rsub : RepSubA σ1 σ4
  nsw : SwN (specPtr t) σ4
  /-- The budget frame from the Reply's pre-state. -/
  bl : BLA σ1 σ4
  ufr : ∃ z, σ1.kheap (specPtr t) = some (.tcb z) ∧ UFrA (BufBytesA (ipcBufOfA true z)) σ1 σ4

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `RqDomPrio` across the state write. -/
theorem rqDomPrio_stsA {σ3 σ4 : State Unit} {t : ObjRef} {ts : ThreadState} (hD3 : RqDomPrio σ3)
    (h4 : ((), σ4) ∈ (setThreadState (Z := Unit) t ts σ3).1) : RqDomPrio σ4 := by
  intro f d q z hz hm
  rw [setThreadState_rqA h4] at hm
  obtain ⟨z0, hz0, ed, ep⟩ := setThreadState_domA h4 hz
  have := hD3 f d q z0 hz0 hm
  exact ⟨this.1.trans ed, this.2.trans ep⟩

/-- **The live Reply's bundle facts at the mid state** (module docstring). -/
theorem replyLive_midXA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S)
    {σ σ1 σ2 σ3 σ4 : State Unit} {m : McState} {n : Nat} {sender t r : U64} {grant : Bool}
    {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hst : xt.tcbState = .blockedOnReply (specPtr r))
    (hI : SIdleA σ m n) (hinv : SInvXA σ m n) (hL : LoopInvA σ m n) (hsw : NoSwA σ)
    (h1 : ((), σ1) ∈ (replyRemove (Z := Unit) (specPtr t) (specPtr r) σ).1)
    (h2 : ((), σ2) ∈ ((getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
      ifSporadicCurScTestRefillUnblockCheck) σ1).1)
    (hSt : StateRelA th (L.mem sf) σ2) (hSV : SlotsValidA th (L.mem sf)) (htr : th t = some .tcb)
    {xs y2 : Tcb} (hks : σ2.kheap (specPtr sender) = some (.tcb xs))
    (hky : σ2.kheap (specPtr t) = some (.tcb y2)) (hfs : xs.tcbFault = none)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    (hal : ∀ rb, ipcBufOfA true y2 = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (h3 : ((), σ3) ∈ (doIpcTransfer (Z := Unit) (specPtr sender) none (0 : Badge) grant (specPtr t) σ2).1)
    (hD3 : RqDomPrio σ3)
    (h4 : ((), σ4) ∈ (setThreadState (Z := Unit) (specPtr t) .running σ3).1) :
    RepSubA σ σ4 ∧ QSendA σ σ4 ∧ RqDomPrio σ4 ∧ UFrA (BufBytesA (ipcBufOfA true y2)) σ σ4 ∧
      SwN (specPtr t) σ4 := by
  have hti : specPtr t ≠ σ.idleThread := fun e => by
    obtain ⟨x, hx, hs⟩ := hinv.idleTcb
    rw [← e, hkt] at hx
    cases hx
    rw [hst] at hs
    cases hs
  obtain ⟨-, P1, -⟩ := replyRemove_keepA (i := σ.idleThread) (t := specPtr t) rfl hI hti hkt h1
  have S2 : SIKA σ.idleThread (· = specPtr t) (· = specPtr t) false σ1 σ2 :=
    PresR.bind (eqPres_sikA (by unfold getTcbObjRef; exact threadGet_eqPres _ _))
      (fun o => refillCheck_sikA o) σ1 _ h2
  have S3 : SIKA σ.idleThread (· = specPtr t) (· = specPtr t) false σ2 σ3 :=
    doIpcTransfer_sikA hPl sf hSt hSV htr hks hky hfs hal none 0 grant hcaps σ2 rfl _ h3
  have S4 : SIKA σ.idleThread (· = specPtr t) (· = specPtr t) false σ3 σ4 :=
    setThreadState_sikA (i := σ.idleThread) (M := (· = specPtr t)) (N := (· = specPtr t)) (don := false) (specPtr t) rfl .running (fun c => by cases c) σ3 _ h4
  have S24 : SIKA σ.idleThread (· = specPtr t) (· = specPtr t) false σ1 σ4 := S2.trans (S3.trans S4)
  have Q1 : QKeepA σ σ1 := (inferInstance : QInst (replyRemove (Z := Unit) (specPtr t) (specPtr r))).pres σ _ h1
  have Q2 : QKeepA σ1 σ2 := by
    refine (show PresR QKeepA (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
      ifSporadicCurScTestRefillUnblockCheck) from ?_) σ1 _ h2
    unfold ifSporadicCurScTestRefillUnblockCheck; qpres
  have Q3 : QKeepA σ2 σ3 :=
    doIpcTransfer_any_qA hPl sf hSt hSV htr hks hky hal none 0 grant (Or.inl ⟨hfs, hcaps⟩) σ2 rfl _ h3
  have Q4 : QKeepA σ3 σ4 := (inferInstance : QInst (setThreadState (Z := Unit) (specPtr t) .running)).pres σ3 _ h4
  have SW : SwN (specPtr t) σ4 := by
    obtain ⟨-, -, -, -, -, ns1⟩ := replyRemove_stepA hL hkt (Or.inl hst) h1
    have s1 : SwN (specPtr t) σ1 := fun u e => absurd e (ns1 hsw u)
    have s2 : SwN (specPtr t) σ2 := (HT.bind (Q := fun _ => SwN (specPtr t))
      (HT.swn (by unfold getTcbObjRef; tpres) (specPtr t)) fun _ =>
      HT.swn (by unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck; tpres) (specPtr t)) σ1 s1 _ h2
    have s3 : SwN (specPtr t) σ3 :=
      s2.tkeep (doIpcTransfer_tkA hPl sf hSt hSV htr hks hky hfs hal none 0 grant hcaps _ h3).1
    exact setThreadState_swn (specPtr t) .running σ3 s3 _ h4
  refine ⟨PreO.trans P1 (RepSubA.of_sik S24), (Q1.trans (Q2.trans (Q3.trans Q4))).toSend, rqDomPrio_stsA hD3 h4, ?_,
    SW⟩
  have U1 : UFrA (BufBytesA (ipcBufOfA true y2)) σ σ1 := UFrA.of_fr (SPresInst.pres σ _ h1)
  have U2 : UFrA (BufBytesA (ipcBufOfA true y2)) σ1 σ2 := by
    refine UFrA.of_fr ((show SPresA (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
      ifSporadicCurScTestRefillUnblockCheck) from ?_) σ1 _ h2)
    exact SPresInst.pres
  have U3 : UFrA (BufBytesA (ipcBufOfA true y2)) σ2 σ3 :=
    doIpcTransfer_ufrA hPl sf hSt hSV htr hks hky hfs hal none 0 grant hcaps σ2 rfl _ h3
  exact PreO.trans U1 (PreO.trans U2 (PreO.trans U3 (UFrA.of_fr (SPresInst.pres σ3 _ h4))))

/-- **The faulted Reply's bundle facts at the mid state** (module docstring). -/
theorem replyFault_midXA {σ σ1 σ2 σ3 σ3c σ4 : State Unit} {m : McState} {n : Nat} {t r : ObjRef}
    {xt : Tcb} (hkt : σ.kheap t = some (.tcb xt)) (hst : xt.tcbState = .blockedOnReply r)
    (hI : SIdleA σ m n) (hinv : SInvXA σ m n)
    (h1 : ((), σ1) ∈ (replyRemove (Z := Unit) t r σ).1)
    (h2 : ((), σ2) ∈ ((getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t >>=
      ifSporadicCurScTestRefillUnblockCheck) σ1).1)
    {uc : UserContext}
    (h3 : ((), σ3) ∈ (asUser (Z := Unit) t (fun _ => ({((), uc)}, False)) σ2).1)
    (h3c : ((), σ3c) ∈ (threadSet (Z := Unit) (fun tcb => { tcb with tcbFault := none }) t σ3).1)
    (hD3 : RqDomPrio σ3c) {ts : ThreadState} (hts : ts = .restart ∨ ts = .inactive)
    (h4 : ((), σ4) ∈ (setThreadState (Z := Unit) t ts σ3c).1) :
    RepSubA σ σ4 ∧ QSendA σ σ4 ∧ RqDomPrio σ4 ∧ UFrA (fun _ => False) σ σ4 := by
  have hti : t ≠ σ.idleThread := fun e => by
    obtain ⟨x, hx, hs⟩ := hinv.idleTcb
    rw [← e, hkt] at hx
    cases hx
    rw [hst] at hs
    cases hs
  obtain ⟨S1, P1, -⟩ := replyRemove_keepA (i := σ.idleThread) (t := t) rfl hI hti hkt h1
  have S2 : SIKA σ.idleThread (· = t) (· = t) false σ1 σ2 :=
    PresR.bind (eqPres_sikA (by unfold getTcbObjRef; exact threadGet_eqPres _ _))
      (fun o => refillCheck_sikA o) σ1 _ h2
  have S3 : SIKA σ.idleThread (· = t) (· = t) false σ2 σ3 := asUser_sikA t _ σ2 _ h3
  have S13 : SIKA σ.idleThread (· = t) (· = t) false σ1 σ3 := S2.trans S3
  have S03 : SIKA σ.idleThread (· = t) (· = t) true σ σ3 := S1.trans S13.up
  obtain ⟨x3, hx3, -⟩ := S03.tcbF hkt
  obtain ⟨x3', hx3', e3c⟩ := threadSet_memA _ t h3c
  have ex : x3' = x3 := by
    rw [hx3] at hx3'
    exact (KernelObject.tcb.inj (Option.some.inj hx3')).symm
  have e3 : σ3c = faultClrA σ3 t x3 := by
    rw [ex] at e3c
    exact e3c
  have htsI : ts ≠ .idleThreadState := by rcases hts with rfl | rfl <;> intro c <;> cases c
  have S4 : SIKA σ.idleThread (· = t) (· = t) false σ3c σ4 :=
    setThreadState_sikA (i := σ.idleThread) (M := (· = t)) (N := (· = t)) (don := false) t rfl ts htsI σ3c _ h4
  have R3c : RepSubA σ3 σ3c := by
    rw [e3]
    exact repSub_upd (fun _ _ c => by cases c)
  have Q1 : QKeepA σ σ1 := (inferInstance : QInst (replyRemove (Z := Unit) t r)).pres σ _ h1
  have Q2 : QKeepA σ1 σ2 := by
    refine (show PresR QKeepA (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t >>=
      ifSporadicCurScTestRefillUnblockCheck) from ?_) σ1 _ h2
    unfold ifSporadicCurScTestRefillUnblockCheck; qpres
  have Q3 : QKeepA σ2 σ3 := asUser_qA t _ σ2 _ h3
  have Q3c : QKeepA σ3 σ3c :=
    (show PresR QKeepA (threadSet (Z := Unit) (fun tcb => { tcb with tcbFault := none }) t) by qpres) σ3 _ h3c
  have Q4 : QKeepA σ3c σ4 := (inferInstance : QInst (setThreadState (Z := Unit) t ts)).pres σ3c _ h4
  refine ⟨PreO.trans P1 (PreO.trans (RepSubA.of_sik S13) (PreO.trans R3c (RepSubA.of_sik S4))),
    (Q1.trans (Q2.trans (Q3.trans (Q3c.trans Q4)))).toSend, rqDomPrio_stsA hD3 h4, ?_⟩
  have U1 : UFrA (fun _ => False) σ σ1 := UFrA.of_fr (SPresInst.pres σ _ h1)
  have U2 : UFrA (fun _ => False) σ1 σ2 := by
    refine UFrA.of_fr ((show SPresA (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t >>=
      ifSporadicCurScTestRefillUnblockCheck) from ?_) σ1 _ h2)
    exact SPresInst.pres
  have U3 : UFrA (fun _ => False) σ2 σ3 := UFrA.of_fr (asUser_presA t _ σ2 _ h3)
  have U3c : UFrA (fun _ => False) σ3 σ3c :=
    UFrA.of_fr ((show SPresA (threadSet (Z := Unit) (fun tcb => { tcb with tcbFault := none }) t) from
      SPresInst.pres) σ3 _ h3c)
  exact PreO.trans U1 (PreO.trans U2 (PreO.trans U3 (PreO.trans U3c (UFrA.of_fr (SPresInst.pres σ3c _ h4)))))

end

end

end Fl4ProofsA64.P3.Sched
