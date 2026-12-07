/-
P4 (DESIGN.md §9), S3a, AArch64: **`fl4SendIpc` to a waiting receiver keeps `Integrity` and `PasRefined`** (l4v
`send_ipc_integrity_autarch`, `send_ipc_pas_refined`), for a send without grant: whatever the receiver's label, its TCB
ends one `tcbSend` / `tcbCallDonate` rule from the entry TCB, and its buffer is written under `ipcBuf` / `write`.

`SendHyp` lists the hypotheses on the entry state: authority edges of the sender, and link facts of the sender's
context and reply stack. `ReplyLinkOk` is **G15** (discharged by S0 delta 3's closure once it lands); the buffer
alignment and no-wrap facts come from `IpcBufAlignA` / `FrameNoWrapA`. No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcSend
import Fl4ProofsA64.P4.AcIpcBuf
import Fl4ProofsA64.P4.AcTcbNtfn

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ0 σ σ' : State Z} {p : ObjRef} {B : Set ObjRef}

/-- What `fl4SendIpc` does after the message transfer to a waiting receiver (its text, verbatim). -/
def sendTail (call canGrant canGrantReply canDonate : Bool) (thread dest : ObjRef) (reply : Option ObjRef) :
    SMonad Z Unit := do
  NonDet.maybeM (replyUnlinkTcb dest) reply
  let scOpt ← getTcbObjRef Tcb.tcbSchedContext dest
  let fault ← threadGet Tcb.tcbFault thread
  if call ∨ fault ≠ none then
    if (canGrant ∨ canGrantReply) ∧ reply ≠ none then
      Fl4SpecA64.replyPush thread dest (the reply) canDonate
    else
      setThreadState thread .inactive
  else NonDet.when (canDonate ∧ scOpt = none) <| do
    let threadSc ← getTcbObjRef Tcb.tcbSchedContext thread
    schedContextDonate (the threadSc) dest
  setThreadState dest .running
  let destSc ← getTcbObjRef Tcb.tcbSchedContext dest
  ifSporadicCurScTestRefillUnblockCheck destSc
  possibleSwitchTo dest

/-- Hypotheses of a send by `thread` on `ep` to the receiver `dest` (entry TCB `td`), over the entry state `σ`. -/
structure SendHyp (aag : PASA L) (call cg cgr donate : Bool) (thread ep dest : ObjRef) (reply : Option ObjRef)
    (tc td : Tcb) (σ : State Z) : Prop where
  own : aag.objAbs thread = aag.subject
  ne : thread ≠ dest
  send : (aag.subject, .syncSend, aag.objAbs ep) ∈ aag.policy
  thr : σ.kheap thread = some (.tcb tc)
  link : ∀ r, reply = some r → (call ∨ tc.tcbFault ≠ none) → (cg ∨ cgr) →
    (aag.subject, .call, aag.objAbs ep) ∈ aag.policy ∧ ReplyLinkOk aag r thread (capsOfState σ)
  don : ∀ sc, tc.tcbSchedContext = some sc → td.tcbSchedContext = none → donate = true →
    DonOk σ thread sc
  bound : donate = true → td.tcbSchedContext = none → ¬(call ∨ tc.tcbFault ≠ none) → tc.tcbSchedContext ≠ none

/-- The edges a donation from `thread` over `ep` has: the context to the subject, the receiver and its Reply object. -/
theorem donEdges (hp : PasRefined aag σ) {thread ep dest sc : ObjRef} {reply : Option ObjRef} {tc td : Tcb} {pl}
    (hown : aag.objAbs thread = aag.subject) (hsend : (aag.subject, .syncSend, aag.objAbs ep) ∈ aag.policy)
    (htc : σ.kheap thread = some (.tcb tc)) (hsc : tc.tcbSchedContext = some sc)
    (hd : σ.kheap dest = some (.tcb td)) (hst : td.tcbState = .blockedOnReceive ep reply pl) :
    (aag.objAbs sc, .schedBind, aag.subject) ∈ aag.policy ∧
      (aag.objAbs sc, .schedBind, aag.objAbs dest) ∈ aag.policy ∧
      (aag.objAbs dest, .receive, aag.objAbs ep) ∈ aag.policy := by
  have h1 : (aag.objAbs sc, .schedBind, aag.objAbs thread) ∈ aag.policy :=
    hp.objs _ _ _ (.tcbSc thread sc ⟨tc, by unfold tcbOf; rw [htc], hsc⟩)
  rw [hown] at h1
  have h2 : (aag.objAbs dest, .receive, aag.objAbs ep) ∈ aag.policy :=
    hp.objs _ _ _ (.threadSt dest ep td.tcbState .receive (by unfold tcbStates tcbOf; rw [hd]; rfl)
      (by rw [hst]; exact Or.inl rfl))
  exact ⟨h1, hp.wf.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ hsend h2 h1, h2⟩

/-- **The tail of the send**: `SendK` is kept, and the receiver ends running, with possibly the donated context. -/
theorem SendK.tail (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {thread ep : ObjRef}
    {reply : Option ObjRef} {call cg cgr donate : Bool} {tc td : Tcb} {pl}
    (hd : σ.kheap p = some (.tcb td)) (hst : td.tcbState = .blockedOnReceive ep reply pl)
    (H : SendHyp aag call cg cgr donate thread ep p reply tc td σ)
    (hcaps : ∀ r, ReplyLinkOk aag r thread (capsOfState σ) → ReplyLinkOk aag r thread (capsOfState σ0))
    {x : Unit × State Z} (h : x ∈ ((sendTail call cg cgr donate thread p reply : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧ ∃ osc,
      x.2.kheap p = some (.tcb { td with tcbState := .running, tcbSchedContext := osc }) ∧
      DonRes aag td.tcbSchedContext osc := by
  have hrecv : (aag.objAbs p, .receive, aag.objAbs ep) ∈ aag.policy :=
    k.pas.objs _ _ _ (.threadSt p ep td.tcbState .receive (by unfold tcbStates tcbOf; rw [hd]; rfl)
      (by rw [hst]; exact Or.inl rfl))
  have hlab : ∀ r, reply = some r → aag.objAbs r = aag.objAbs p := fun r e =>
    (k.pas.recvReplyLabel p td ep r pl hd (e ▸ hst)).symm
  unfold sendTail at h
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem h
  -- unlink the reserved Reply object
  have unl : SendK aag σ0 p B s1 ∧
      (∃ st, s1.kheap p = some (.tcb { td with tcbState := st })) ∧
      s1.kheap thread = some (.tcb tc) ∧
      (∀ sc, tc.tcbSchedContext = some sc → td.tcbSchedContext = none → donate = true →
        DonOk s1 thread sc) := by
    cases hrep : reply with
    | none =>
      rw [hrep] at h1
      have e : s1 = σ := (Prod.mk.inj (h1 : (u1, s1) = ((), σ))).2
      rw [e]
      exact ⟨k, ⟨td.tcbState, hd⟩, H.thr, fun sc a b c => H.don sc a b c⟩
    | some r =>
      rw [hrep] at h1
      change (u1, s1) ∈ ((replyUnlinkTcb p r : SMonad Z Unit) σ).1 at h1
      obtain ⟨ro, tp, hr, htp, k1, f⟩ := k.replyUnlink hm
        (fun y => IntegrityAtomic.replyUnlinkRecv y (aag.objAbs ep) aag.subject rfl (Or.inl H.send)
          (by rw [hlab r hrep]; exact hrecv)) h1
      have etp : tp = td := by rw [hd] at htp; cases htp; rfl
      rw [etp] at f
      have hpr : p ≠ r := by intro e; rw [e, hr] at hd; cases hd
      have htr : thread ≠ r := by intro e; have := H.thr; rw [e, hr] at this; cases this
      have keep : ∀ q ko, (∀ a b, ko ≠ KernelObject.schedContext a b) → q ≠ r → q ≠ p → σ.kheap q = some ko →
          s1.kheap q = some ko := by
        intro q ko hn hqr hqp hq
        exact f.keep_obj (by rw [updHeap_ne hqp, updHeap_ne hqr]; exact hq) hn
      refine ⟨k1, ⟨.inactive, f.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)⟩,
        keep thread _ (fun _ _ e => by cases e) htr H.ne H.thr, fun sc a b c => ?_⟩
      have D := H.don sc a b c
      obtain ⟨s, n, hsc, hh, hhd⟩ := D.sc
      have hscr : sc ≠ r := by intro e; rw [e, hr] at hsc; cases hsc
      have hscp : sc ≠ p := by intro e; rw [e, hd] at hsc; cases hsc
      obtain ⟨s', hsc', ce⟩ := f.keep_sc (q := sc) (s := s) (n := n)
        (by rw [updHeap_ne hscp, updHeap_ne hscr]; exact hsc)
      refine ⟨⟨tc, keep thread _ (fun _ _ e => by cases e) htr H.ne H.thr, a⟩,
        s', n, hsc', ce.2.2.1.trans hh, fun r0 rs e => ?_⟩
      rw [ce.2.2.2.2.2.2.1] at e
      obtain ⟨ro0, hr0, h0⟩ := hhd r0 rs e
      have h0p : r0 ≠ p := by intro e'; rw [e', hd] at hr0; cases hr0
      by_cases h0r : r0 = r
      · rw [h0r, hr] at hr0
        have e : ro = ro0 := by injection hr0 with h; injection h
        have h0' : ro.replySc = some sc := by rw [e]; exact h0
        refine ⟨{ ro with replyTcb := none }, ?_, h0'⟩
        rw [h0r]
        exact f.keep_obj (by rw [updHeap_ne (Ne.symm hpr), updHeap_eq]) (fun _ _ e => by cases e)
      exact ⟨ro0, keep r0 _ (fun _ _ e => by cases e) h0r h0p hr0, h0⟩
  obtain ⟨k1, ⟨st1, hd1⟩, htc1, hdon1⟩ := unl
  obtain ⟨⟨scOpt, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨t3, ht3, e3⟩ := getTcbObjRef_mem h3
  rw [hd1] at ht3
  cases ht3
  have escOpt : scOpt = td.tcbSchedContext := (Prod.mk.inj e3).1
  have es2 : s2 = s1 := (Prod.mk.inj e3).2
  rw [es2] at h4
  obtain ⟨⟨fault, s3⟩, h5, h6⟩ := bind_mem h4
  obtain ⟨t5, ht5, e5⟩ := threadGet_mem h5
  rw [htc1] at ht5
  cases ht5
  have efault : fault = tc.tcbFault := (Prod.mk.inj e5).1
  have es3 : s3 = s1 := (Prod.mk.inj e5).2
  rw [es3] at h6
  -- the receiver ends running
  have fin : ∀ (s4 : State Z) (osc : Option ObjRef) (st : ThreadState), SendK aag σ0 p B s4 →
      s4.kheap p = some (.tcb { td with tcbState := st, tcbSchedContext := osc }) →
      DonRes aag td.tcbSchedContext osc → ∀ (y : Unit × State Z),
      y ∈ ((setThreadState p .running >>= fun _ => getTcbObjRef Tcb.tcbSchedContext p >>= fun destSc =>
        ifSporadicCurScTestRefillUnblockCheck destSc >>= fun _ => possibleSwitchTo p : SMonad Z Unit) s4).1 →
      SendK aag σ0 p B y.2 ∧ ∃ osc,
        y.2.kheap p = some (.tcb { td with tcbState := .running, tcbSchedContext := osc }) ∧
        DonRes aag td.tcbSchedContext osc := by
    intro s4 osc st k4 hp4 hres y hy
    obtain ⟨⟨u7, s5⟩, a1, a2⟩ := bind_mem hy
    obtain ⟨t6, ht6, k5, f5⟩ := k4.setState hm (st := .running) rfl a1 (fun hq => absurd rfl hq)
    rw [hp4] at ht6
    cases ht6
    have hp5 : s5.kheap p = some (.tcb { td with tcbState := .running, tcbSchedContext := osc }) :=
      f5.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)
    obtain ⟨⟨destSc, s6⟩, a3, a4⟩ := bind_mem a2
    have es6 : s6 = s5 := (inferInstance : IsRO (getTcbObjRef (Z := Z) Tcb.tcbSchedContext p)).ro s5 _ a3
    rw [es6] at a4
    obtain ⟨⟨u8, s7⟩, a5, a6⟩ := bind_mem a4
    have f7 := (inferInstance : IsFC (ifSporadicCurScTestRefillUnblockCheck (Z := Z) destSc)).fc _ _ a5
    have f8 := (inferInstance : IsFC (possibleSwitchTo (Z := Z) p)).fc _ _ a6
    exact ⟨(k5.fc hm f7).fc hm f8, osc, f8.keep_obj (f7.keep_obj hp5 (fun _ _ e => by cases e))
      (fun _ _ e => by cases e), hres⟩
  have htd : ({ td with tcbState := st1 } : Tcb) =
      { td with tcbState := st1, tcbSchedContext := td.tcbSchedContext } := rfl
  simp only [letFun] at h6
  by_cases hc : (call : Prop) ∨ fault ≠ none
  · rw [if_pos hc] at h6
    rw [efault] at hc
    by_cases hc2 : ((cg : Prop) ∨ (cgr : Prop)) ∧ reply ≠ none
    · rw [if_pos hc2] at h6
      obtain ⟨⟨u9, s4⟩, a1, a2⟩ := bind_mem h6
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hc2.2
      rw [hr] at a1
      change (u9, s4) ∈ ((Fl4SpecA64.replyPush thread p r donate : SMonad Z Unit) s1).1 at a1
      obtain ⟨hcall, hlk⟩ := H.link r hr hc hc2.1
      have hrr : (aag.objAbs r, .receive, aag.objAbs ep) ∈ aag.policy := by rw [hlab r hr]; exact hrecv
      have hownl : aag.objAbs thread ∈ ({aag.subject} : Set L) := by rw [H.own]; rfl
      obtain ⟨k4, hres4⟩ := k1.replyPush hm (c := thread) (d := p) (fun _ => H.own) (fun e => absurd rfl e) H.ne
        (hcaps r hlk) (fun _ _ _ => IntegrityAtomic.lrefl _ _ hownl)
        (fun z => IntegrityAtomic.replyLink z thread z.replySc (aag.objAbs ep) aag.subject rfl hcall hrr hownl
          (Or.inl rfl))
        (fun sc z hz hbs => by
          have := IntegrityAtomic.replyLink (aag := aag) (activate := aag.mayActivate) (subjects := {aag.subject})
            (l := aag.objAbs r) z thread (some sc) (aag.objAbs ep) aag.subject rfl hcall hrr hownl
            (Or.inr ⟨sc, rfl, aag.subject, rfl, hbs⟩)
          rw [← hz] at this
          exact this)
        htc1 hd1
        (fun sc hsc' hnone hdonate => by
          have E := donEdges k.pas H.own H.send H.thr hsc' hd hst
          exact ⟨hdon1 sc hsc' hnone hdonate, E.1, E.2.1, by rw [hlab r hr]; exact E.2.1⟩) a1
      have res : ∃ osc, s4.kheap p = some (.tcb { td with tcbState := st1, tcbSchedContext := osc }) ∧
          DonRes aag td.tcbSchedContext osc := by
        rcases hres4 with ⟨_, h4d⟩ | ⟨sc, hnone, _, hbs, _, h4d⟩
        · exact ⟨td.tcbSchedContext, h4d, Or.inl rfl⟩
        · exact ⟨some sc, h4d, Or.inr ⟨hnone, sc, rfl, hbs⟩⟩
      obtain ⟨osc, hp4, hres⟩ := res
      exact fin s4 osc st1 k4 hp4 hres x a2
    · rw [if_neg hc2] at h6
      obtain ⟨⟨u9, s4⟩, a1, a2⟩ := bind_mem h6
      obtain ⟨t7, ht7, k4, f4⟩ := k1.setState hm (st := .inactive) rfl a1
        (fun _ _ _ => IntegrityAtomic.lrefl _ _ (by rw [H.own]; rfl))
      have hp4 : s4.kheap p = some (.tcb { td with tcbState := st1 }) :=
        f4.keep_obj (by rw [updHeap_ne (Ne.symm H.ne)]; exact hd1) (fun _ _ e => by cases e)
      exact fin s4 td.tcbSchedContext st1 k4 hp4 (Or.inl rfl) x a2
  · rw [if_neg hc] at h6
    rw [efault] at hc
    obtain ⟨⟨u9, s4⟩, a1, a2⟩ := bind_mem h6
    rcases when_memS a1 with ⟨⟨hdonate, hnone⟩, a1⟩ | ⟨_, a1⟩
    swap
    · have e : s4 = s1 := (Prod.mk.inj a1).2
      rw [e] at a2
      exact fin s1 td.tcbSchedContext st1 k1 hd1 (Or.inl rfl) x a2
    have hnone' : td.tcbSchedContext = none := escOpt.symm.trans hnone
    obtain ⟨sc, hsc⟩ := Option.ne_none_iff_exists'.1 (H.bound hdonate hnone' hc)
    obtain ⟨⟨threadSc, s5⟩, b1, b2⟩ := bind_mem a1
    obtain ⟨t8, ht8, e8⟩ := getTcbObjRef_mem b1
    rw [htc1] at ht8
    cases ht8
    have eth : threadSc = some sc := (Prod.mk.inj e8).1.trans hsc
    have es5 : s5 = s1 := (Prod.mk.inj e8).2
    rw [eth, es5] at b2
    change (u9, s4) ∈ ((schedContextDonate sc p : SMonad Z Unit) s1).1 at b2
    have E := donEdges k.pas H.own H.send H.thr hsc hd hst
    obtain ⟨s, n, hsck, hh, _⟩ := (hdon1 sc hsc hnone' hdonate).sc
    obtain ⟨k4, hp4, _⟩ := k1.donate hm hsck hh
      (fun _ _ _ => IntegrityAtomic.lrefl _ _ (by rw [H.own]; rfl)) (fun e => absurd rfl e) E.1 E.2.1 htc1 hd1 H.ne b2
    exact fin s4 (some sc) st1 k4 hp4 (Or.inr ⟨hnone', sc, rfl, E.1⟩) x a2

theorem getSimpleKo_val {α : Type} [Nonempty α] (C : α → KernelObject) {q : ObjRef} {y : α × State Z}
    (h : y ∈ ((getSimpleKo C q : SMonad Z α) σ).1) : σ.kheap q = some (C y.1) ∧ y.2 = σ := by
  unfold getSimpleKo at h
  obtain ⟨⟨ko, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨ko', hk, e⟩ := getObject_memC hy1
  have e' : ko = ko' ∧ s1 = σ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := e'
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have hy2' : y2 = ((), s1) := hy2.2
  subst hy2'
  cases hpi : partialInv C ko with
  | none => simp [hpi, NonDet.fail] at h2
  | some e =>
    simp only [hpi] at h2
    have : y = (e, s1) := h2
    subst this
    refine ⟨?_, rfl⟩
    rw [hk]
    exact congrArg some (partialInv_spec hpi).symm

theorem setSimpleKo_val {α : Type} [Nonempty α] (C : α → KernelObject) {q : ObjRef} {v : α} {y : Unit × State Z}
    (h : y ∈ ((setSimpleKo C q v : SMonad Z Unit) σ).1) :
    ∃ old, σ.kheap q = some (C old) ∧ y = ((), updHeap σ q (C v)) := by
  unfold setSimpleKo at h
  obtain ⟨⟨ko, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨ko', hk, e⟩ := getObject_memC hy1
  have e' : ko = ko' ∧ s1 = σ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := e'
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have hy2' : y2 = ((), s1) := hy2.2
  subst hy2'
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have hy3' : y3 = ((), s1) := hy3.2
  have hne := hy3.1
  subst hy3'
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨old, hold, e4⟩ := setObject_memC h3
  refine ⟨a, ?_, e4⟩
  rw [hk]
  exact congrArg some (partialInv_spec ha).symm

/-- Dequeuing the receiver writes only the endpoint. -/
theorem SendK.epDequeue (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {t ep : ObjRef}
    (hsend : (aag.subject, .syncSend, aag.objAbs ep) ∈ aag.policy)
    {x : Unit × State Z} (h : x ∈ ((tcbEpDequeue t ep : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧ ∀ q ko, (∀ e, ko ≠ .endpoint e) → σ.kheap q = some ko → x.2.kheap q = some ko := by
  unfold tcbEpDequeue at h
  obtain ⟨⟨e0, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getSimpleKo_val KernelObject.endpoint h1
  simp only at hk es
  rw [es] at h2
  obtain ⟨⟨q0, s2⟩, h3, h4⟩ := bind_mem h2
  have e3 : s2 = σ := (Prod.mk.inj (pure_mem h3)).2
  rw [e3] at h4
  obtain ⟨⟨u, s3⟩, h5, h6⟩ := bind_mem h4
  have e5 : s3 = σ := (Prod.mk.inj (assert_memS h5).2).2
  rw [e5] at h6
  obtain ⟨⟨q1, s4⟩, h7, h8⟩ := bind_mem h6
  have e7 : s4 = σ := (Prod.mk.inj (pure_mem h7)).2
  rw [e7] at h8
  obtain ⟨⟨new, s5⟩, h9, h10⟩ := bind_mem h8
  have e9 : s5 = σ := (Prod.mk.inj (pure_mem h9)).2
  rw [e9] at h10
  change x ∈ ((setSimpleKo KernelObject.endpoint ep new : SMonad Z Unit) σ).1 at h10
  have hp := (IV.setEndpoint_auth (Z := Z) hm ep new (a := .syncSend) (by simp)
    ⟨aag.subject, rfl, hsend⟩ σ k.pas x h10).2
  obtain ⟨old, hold, ex⟩ := setSimpleKo_val KernelObject.endpoint h10
  have ex2 : x.2 = updHeap σ ep (.endpoint new) := by rw [ex]
  have hep : ep ≠ p := by
    intro e
    obtain ⟨t', ht'⟩ := k.tcbp
    rw [← e, hold] at ht'
    cases ht'
  refine ⟨?_, fun q ko hn hq => ?_⟩
  · rw [ex2] at hp ⊢
    exact k.write hm hold trivial trivial (fun _ => rfl) rfl hp (fun e => absurd e hep)
      (fun _ => IntegrityAtomic.ep old new .syncSend aag.subject (by simp) rfl hsend)
  · have hne : q ≠ ep := by
      intro e
      rw [e, hold] at hq
      cases hq
      exact hn _ rfl
    rw [ex2, updHeap_ne hne]
    exact hq

/-- The hypotheses survive writes that leave other threads and Reply objects, and contexts' links, alone. -/
theorem SendHyp.transport {call cg cgr donate : Bool} {thread ep dest : ObjRef} {reply : Option ObjRef} {tc td td' : Tcb}
    (H : SendHyp aag call cg cgr donate thread ep dest reply tc td σ)
    (htd : td'.tcbSchedContext = td.tcbSchedContext) (hd : ∃ t, σ.kheap dest = some (.tcb t))
    (hcaps : capsOfState σ' = capsOfState σ)
    (keep : ∀ q ko, (∀ a b, ko ≠ KernelObject.schedContext a b) → (∀ e, ko ≠ KernelObject.endpoint e) → q ≠ dest →
      σ.kheap q = some ko → σ'.kheap q = some ko)
    (keepSc : ∀ q s n, σ.kheap q = some (.schedContext s n) →
      ∃ s', σ'.kheap q = some (.schedContext s' n) ∧ ChargeEq s s') :
    SendHyp aag call cg cgr donate thread ep dest reply tc td' σ' where
  own := H.own
  ne := H.ne
  send := H.send
  thr := keep thread _ (fun _ _ e => by cases e) (fun _ e => by cases e) H.ne H.thr
  link r a b c := by rw [hcaps]; exact H.link r a b c
  don sc a b c := by
    have D := H.don sc a (htd.symm.trans b) c
    obtain ⟨s, n, hsc, hh, hhd⟩ := D.sc
    obtain ⟨s', hsc', ce⟩ := keepSc sc s n hsc
    refine ⟨⟨tc, keep thread _ (fun _ _ e => by cases e) (fun _ e => by cases e) H.ne H.thr, a⟩,
      s', n, hsc', ce.2.2.1.trans hh, fun r0 rs e => ?_⟩
    rw [ce.2.2.2.2.2.2.1] at e
    obtain ⟨ro0, hr0, h0⟩ := hhd r0 rs e
    have h0d : r0 ≠ dest := by
      intro e'
      obtain ⟨t, ht⟩ := hd
      rw [e', ht] at hr0
      cases hr0
    exact ⟨ro0, keep r0 _ (fun _ _ e => by cases e) (fun _ e => by cases e) h0d hr0, h0⟩
  bound a b c := H.bound a (htd.symm.trans b) c

/-- The buffer a transfer into `dest` may write. -/
def recvB (aag : PASA L) (dest : ObjRef) (σ : State Z) : Set ObjRef :=
  {a | a ∈ authIpcBuffers σ dest ∧ (aag.objAbs dest, .write, aag.objAbs a) ∈ aag.policy}

/-- The message transfer of a send without grant, with FL4's fault message or l4v's. -/
theorem ipcXfer_noGrant {s1 : State Z} {thread dest : ObjRef} {ep : Option ObjRef} {badge : Badge} {td : Tcb}
    (hd : σ.kheap dest = some (.tcb td)) (hd1 : s1.kheap dest = some (.tcb td)) (hp1 : PasRefined aag s1)
    (hal : td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0)
    (hnw : ∀ p R sz dev md, td.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
      p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)
    (F : ObjRef → ObjRef → Option ObjRef → SMonad Z Unit)
    (hF : ∀ (B : Set ObjRef) (s : State Z) (buf : Option ObjRef) (y : Unit × State Z),
      (∀ b, buf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B) →
      y ∈ (F thread dest buf s).1 → ∃ s', FrameC s s' ∧ XferA dest B s' y.2)
    {y : Unit × State Z}
    (h : y ∈ ((lookupIpcBuffer true dest >>= fun recvBuffer => threadGet Tcb.tcbFault thread >>= fun fault =>
      match fault with
      | none => lookupIpcBuffer false thread >>= fun sendBuffer =>
          doNormalTransfer thread sendBuffer ep badge false dest recvBuffer
      | some _ => F thread dest recvBuffer : SMonad Z Unit) s1).1) :
    ∃ σ1, FrameC s1 σ1 ∧ XferA dest (recvB aag dest σ) σ1 y.2 := by
  obtain ⟨⟨rbuf, a1⟩, b1, c1⟩ := bind_mem h
  obtain ⟨ea, hbuf⟩ := lookupIpcBuffer_recv hp1 b1 hd1 hal hnw
  simp only at ea hbuf
  rw [ea] at c1
  have hauth : authIpcBuffers s1 dest = authIpcBuffers σ dest := by
    unfold authIpcBuffers tcbOf
    rw [hd1, hd]
  have hB : ∀ b, rbuf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ recvB aag dest σ := by
    intro b hb
    obtain ⟨w, sub, wr⟩ := hbuf b hb
    exact ⟨w, fun a ha => ⟨hauth ▸ sub ha, wr a ha⟩⟩
  obtain ⟨⟨fault, a2⟩, b2, c2⟩ := bind_mem c1
  have ea2 : a2 = s1 := (inferInstance : IsRO (threadGet (Z := Z) Tcb.tcbFault thread)).ro s1 _ b2
  rw [ea2] at c2
  cases fault with
  | none =>
    obtain ⟨⟨sbuf, a3⟩, b3, c3⟩ := bind_mem c2
    have ea3 : a3 = s1 := (lookupIpcBuffer_ro (Z := Z) false thread).ro s1 _ b3
    rw [ea3] at c3
    exact ⟨s1, FrameC.refl _, doNormalTransfer_noGrant hB c3⟩
  | some f => exact hF _ _ _ _ hB c2

/-- The send arm from the transfer on: any transfer that writes only the receiver's registers and buffer (after a
charge frame). -/
theorem sendArm (hm : aag.mayEditReadyQueues) {call cgr donate : Bool} {thread ep dest : ObjRef}
    {reply : Option ObjRef} {tc td : Tcb} {pl} {s1 sT : State Z}
    (hd : σ.kheap dest = some (.tcb td)) (hst : td.tcbState = .blockedOnReceive ep reply pl)
    (H : SendHyp aag call false cgr donate thread ep dest reply tc td σ)
    (k1 : SendK aag σ dest (recvB aag dest σ) s1)
    (keep1 : ∀ q ko, (∀ e, ko ≠ .endpoint e) → σ.kheap q = some ko → s1.kheap q = some ko)
    (xf : ∃ σ1, FrameC s1 σ1 ∧ XferA dest (recvB aag dest σ) σ1 sT)
    {x : Unit × State Z} (h8 : x ∈ ((sendTail call false cgr donate thread dest reply : SMonad Z Unit) sT).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have hd1 : s1.kheap dest = some (.tcb td) := keep1 dest _ (fun _ e => by cases e) hd
  obtain ⟨σ1, f1, X⟩ := xf
  have kT : SendK aag σ dest (recvB aag dest σ) sT := (k1.fc hm f1).xfer hm X
  have hd2 : σ1.kheap dest = some (.tcb td) := f1.keep_obj hd1 (fun _ _ e => by cases e)
  have dT : ∃ regs, sT.kheap dest = some (.tcb { td with tcbArch := setRegs td.tcbArch regs }) := by
    rcases X.heap with e | ⟨t, regs, ht, e⟩
    · exact ⟨td.tcbArch.tcbContext.userRegs, by rw [e]; exact hd2⟩
    · rw [hd2] at ht
      cases ht
      exact ⟨regs, by rw [e, Function.update_self]⟩
  obtain ⟨regs, hdT⟩ := dT
  have xkeep : ∀ q ko, q ≠ dest → σ1.kheap q = some ko → sT.kheap q = some ko := by
    intro q ko hq hk
    rcases X.heap with e | ⟨t, r', _, e⟩
    · rw [e]; exact hk
    · rw [e, Function.update_of_ne hq]; exact hk
  have HT : SendHyp aag call false cgr donate thread ep dest reply tc
      { td with tcbArch := setRegs td.tcbArch regs } sT := by
    refine H.transport rfl ⟨td, hd⟩ (kT.caps) (fun qq ko hn he hq hk => ?_) (fun qq s n hk => ?_)
    · exact xkeep qq ko hq (f1.keep_obj (keep1 qq ko he hk) hn)
    · have hk1 := keep1 qq _ (fun _ e => by cases e) hk
      obtain ⟨s', hk2, ce⟩ := f1.keep_sc hk1
      have hqd : qq ≠ dest := by intro e; rw [e, hd] at hk; cases hk
      exact ⟨s', xkeep qq _ hqd hk2, ce⟩
  obtain ⟨kf, osc, hdf, hres⟩ := kT.tail hm (td := { td with tcbArch := setRegs td.tcbArch regs }) hdT hst HT
    (fun r hl => by rw [kT.caps] at hl; exact hl) h8
  refine ⟨?_, kf.pas⟩
  have hsync : aag.hasAuthTo {aag.subject} .syncSend ep := ⟨aag.subject, rfl, H.send⟩
  have hrb : receiveBlockedOn ep td.tcbState := by rw [hst]; exact rfl
  refine kf.hold.close hm hd hdf (fun _ => rfl) (Relation.ReflTransGen.single ?_) (fun a => ?_)
  · rcases hres with e | ⟨e, sc, esc, hbs⟩
    · have e' : osc = td.tcbSchedContext := e
      rw [e']
      exact IntegrityAtomic.tcbSend td regs ep (Or.inl ⟨hrb, Or.inl hsync⟩)
    · rw [esc]
      exact IntegrityAtomic.tcbCallDonate td regs ep sc (Or.inl ⟨hrb, Or.inl hsync⟩) e ⟨aag.subject, rfl, hbs⟩
  · by_cases ha : a ∈ recvB aag dest σ
    swap
    · exact .orefl (kf.mem a ha).symm
    by_cases hl : aag.objAbs dest ∈ ({aag.subject} : Set L)
    · refine .write ⟨aag.subject, rfl, ?_⟩
      have es : aag.objAbs dest = aag.subject := hl
      rw [← es]
      exact ha.2
    · exact .ipcBuf dest ⟨td.tcbState, by unfold tcbStates tcbOf; rw [hd]; rfl, by rw [hst]; trivial⟩
        ⟨.running, by unfold tcbStates tcbOf; rw [hdf]; rfl, rfl⟩ ha.1 hl

/-- **`fl4SendIpc` to a waiting receiver, without grant.** -/
theorem fl4SendIpc_recv_noGrant (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {block call cgr donate : Bool}
    {badge : Badge} {thread ep dest : ObjRef} {q : List ObjRef} {reply : Option ObjRef} {tc td : Tcb} {pl}
    (hep : σ.kheap ep = some (.endpoint (.recvEP (dest :: q))))
    (hd : σ.kheap dest = some (.tcb td)) (hst : td.tcbState = .blockedOnReceive ep reply pl)
    (H : SendHyp aag call false cgr donate thread ep dest reply tc td σ)
    (hal : td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0)
    (hnw : ∀ p R sz dev md, td.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
      p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)
    {x : Unit × State Z}
    (h : x ∈ ((fl4SendIpc block call badge false cgr donate thread ep : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have k0 : SendK aag σ dest (recvB aag dest σ) σ := SendK.start hp hd
  unfold fl4SendIpc at h
  obtain ⟨⟨e0, s0⟩, g1, g2⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getSimpleKo_val KernelObject.endpoint g1
  simp only at hk es
  rw [es] at g2
  rw [hep] at hk
  have ee : e0 = .recvEP (dest :: q) := by injection hk with a; injection a with b; exact b.symm
  rw [ee] at g2
  cases block <;> dsimp only at g2
  all_goals
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem g2
  obtain ⟨k1, keep1⟩ := k0.epDequeue hm H.send h1
  have hd1 : s1.kheap dest = some (.tcb td) := keep1 dest _ (fun _ e => by cases e) hd
  obtain ⟨⟨rs, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨t3, ht3, e3⟩ := threadGet_mem h3
  rw [hd1] at ht3
  cases ht3
  have ers : rs = .blockedOnReceive ep reply pl := (Prod.mk.inj e3).1.trans hst
  have es2 : s2 = s1 := (Prod.mk.inj e3).2
  rw [ers, es2] at h4
  dsimp only at h4
  have h6 : x ∈ ((fl4DoIpcTransfer thread (some ep) badge false dest >>= fun _ =>
      sendTail call false cgr donate thread dest reply : SMonad Z Unit) s1).1 := by
    first
      | exact h4
      | (obtain ⟨⟨rp, s3⟩, h5, h6⟩ := bind_mem h4
         have e5 : (rp, s3) = (reply, s1) := pure_mem h5
         rw [(Prod.mk.inj e5).1, (Prod.mk.inj e5).2] at h6
         exact h6)
  obtain ⟨⟨u2, sT⟩, h7, h8⟩ := bind_mem h6
  have xf : ∃ σ1, FrameC s1 σ1 ∧ XferA dest (recvB aag dest σ) σ1 sT := by
    refine ipcXfer_noGrant (thread := thread) (ep := some ep) (badge := badge) (y := (u2, sT)) hd hd1 k1.pas hal hnw
      (fun s d buf => fl4DoFaultTransfer badge s d buf) (fun B s buf y hb hy => fl4DoFaultTransfer_xfer hb hy) ?_
    unfold fl4DoIpcTransfer at h7
    exact h7
  exact sendArm hm hd hst H k1 keep1 xf h8

end

end Fl4ProofsA64.P4
