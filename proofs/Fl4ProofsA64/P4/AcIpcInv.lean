/-
P4 (DESIGN.md §9), S3a, AArch64: **the IPC tops from the entry invariants.** `IpcInvA` bundles what the tops use of the
`AcInv*` records, all derived from `JStage3EntryA` (`IpcInvA.ofEntry`, `w1_ipcInv`; no premise added): the queue and
link facts, the reply stacks, IPC-buffer alignment and frame bounds, and the current thread's facts. The `_inv` forms
discharge the link and buffer hypotheses of the tops with it.

What stays a hypothesis: authority edges of the invoked caps, `ReplyLinkOk` (**G15**, S0 delta 3), no grant, and for the
reply no timeout fault. No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcFault
import Fl4ProofsA64.P4.AcIpcCn
import Fl4ProofsA64.P4.AcInvBufA
import Fl4ProofsA64.P4.AcInvCurA
import Fl4ProofsA64.P4.AcFinInv
import Fl4ProofsA64.P4.AcIrqSignal

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ : State Unit}

structure IpcInvA (σ : State Unit) : Prop where
  q : AcInvQA σ
  qr : AcInvQrA σ
  k : FinK σ
  al : IpcBufAlignA σ
  cur : AcInvCurA σ
  cn : CnWfA σ

theorem IpcInvA.donOk (I : IpcInvA σ) {c sc : ObjRef} {t : Tcb} (htc : σ.kheap c = some (.tcb t))
    (hsc : t.tcbSchedContext = some sc) : DonOk σ c sc := by
  obtain ⟨y, n, hk, hh⟩ := I.q.tcbSc c t sc htc hsc
  refine ⟨⟨t, htc, hsc⟩, y, n, hk, hh, fun r0 rs e => ?_⟩
  obtain ⟨_, hall⟩ := I.qr.scStack sc y n hk
  obtain ⟨z, hz, hzs⟩ := hall r0 (by rw [e]; simp)
  refine ⟨z, hz, ?_⟩
  rw [hzs, e]
  simp

theorem IpcInvA.removeHyp (I : IpcInvA σ) (r sc : ObjRef) : RemoveHyp σ r sc where
  next y n hk r' rs e := by
    obtain ⟨hnd, hall⟩ := I.qr.scStack sc y n hk
    rw [e] at hnd
    refine ⟨fun h => ?_, ?_⟩
    · rw [h] at hnd
      exact (List.nodup_cons.1 hnd).1 (by simp)
    · obtain ⟨z, hz, _⟩ := hall r' (by rw [e]; simp)
      exact ⟨z, hz⟩
  holder y n hk f hf := I.q.scTcb sc y n f hk hf

/-- The IPC buffer facts of a thread. -/
theorem IpcInvA.buf (I : IpcInvA σ) {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    x.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0 ∧
      ∀ p R sz dev md, x.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
        p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64 := by
  refine ⟨I.al t x hk, fun p R sz dev md e => ?_⟩
  refine I.k.frame (t, tcbCnodeIndex 2) p R sz dev md (Or.inl ⟨x, hk⟩) ?_
  unfold capsOfState
  simp only [hk]
  show tcbCnodeMap x (tcbCnodeIndex 2) = _
  rw [tcbCnodeMap_ipcframe, e]

/-- The head of a receive queue named by a cap is blocked receiving on it. -/
theorem IpcInvA.recvHead (I : IpcInvA σ) {sl : CslotPtr} {ep : ObjRef} {b : Badge} {R : CapRights}
    (hh : HolderOkA σ sl.1) (hc : capsOfState σ sl = some (.endpointCap ep b R)) {dest : ObjRef} {q : List ObjRef}
    (hep : σ.kheap ep = some (.endpoint (.recvEP (dest :: q)))) :
    ∃ td reply pl, σ.kheap dest = some (.tcb td) ∧ td.tcbState = .blockedOnReceive ep reply pl := by
  obtain ⟨y, hy, hq⟩ := I.k.epCap sl ep b R hh hc
  rw [hep] at hy
  cases hy
  obtain ⟨x, hx, r, d, hst⟩ := hq dest (by simp [Endpoint.epQueue])
  exact ⟨x, r, d, hx, hst⟩

theorem IpcInvA.sendHead (I : IpcInvA σ) {sl : CslotPtr} {ep : ObjRef} {b : Badge} {R : CapRights}
    (hh : HolderOkA σ sl.1) (hc : capsOfState σ sl = some (.endpointCap ep b R)) {s : ObjRef} {q : List ObjRef}
    (hep : σ.kheap ep = some (.endpoint (.sendEP (s :: q)))) :
    ∃ ts data, σ.kheap s = some (.tcb ts) ∧ ts.tcbState = .blockedOnSend ep data := by
  obtain ⟨y, hy, hq⟩ := I.k.epCap sl ep b R hh hc
  rw [hep] at hy
  cases hy
  obtain ⟨x, hx, d, hst⟩ := hq s (by simp [Endpoint.epQueue])
  exact ⟨x, d, hx, hst⟩

/-- `SendHyp` of the current thread to a thread blocked receiving, from the invariants. -/
theorem IpcInvA.sendHyp (I : IpcInvA σ) {call cgr donate : Bool} {ep dest : ObjRef} {reply : Option ObjRef}
    {tc td : Tcb} {pl} (hown : aag.objAbs σ.curThread = aag.subject)
    (hsend : (aag.subject, .syncSend, aag.objAbs ep) ∈ aag.policy)
    (htc : σ.kheap σ.curThread = some (.tcb tc)) (hd : σ.kheap dest = some (.tcb td))
    (hst : td.tcbState = .blockedOnReceive ep reply pl)
    (hlink : ∀ r, reply = some r → (call ∨ tc.tcbFault ≠ none) → (false ∨ cgr) →
      (aag.subject, .call, aag.objAbs ep) ∈ aag.policy ∧ ReplyLinkOk aag r σ.curThread (capsOfState σ)) :
    SendHyp aag call false cgr donate σ.curThread ep dest reply tc td σ where
  own := hown
  ne := I.cur.ne_queued hd (by rw [hst]; rfl)
  send := hsend
  thr := htc
  link r a b c := hlink r a b (by simpa using c)
  don _ a _ _ := I.donOk htc a
  bound _ _ _ := I.cur.hasSc htc

/-- **`fl4SendIpc` by the current thread to a waiting receiver, without grant.** -/
theorem fl4SendIpc_recv_inv (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ)
    {block call cgr donate : Bool} {badge b : Badge} {ep dest : ObjRef} {q : List ObjRef} {sl : CslotPtr}
    {R : CapRights} (hh : HolderOkA σ sl.1) (hc : capsOfState σ sl = some (.endpointCap ep b R))
    (hown : aag.objAbs σ.curThread = aag.subject)
    (hsend : (aag.subject, .syncSend, aag.objAbs ep) ∈ aag.policy)
    (hlink : ∀ td r pl, σ.kheap dest = some (.tcb td) → td.tcbState = .blockedOnReceive ep (some r) pl →
      cgr = true → (aag.subject, .call, aag.objAbs ep) ∈ aag.policy ∧
        ReplyLinkOk aag r σ.curThread (capsOfState σ))
    (hep : σ.kheap ep = some (.endpoint (.recvEP (dest :: q)))) {x : Unit × State Unit}
    (h : x ∈ ((fl4SendIpc block call badge false cgr donate σ.curThread ep : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨td, reply, pl, hd, hst⟩ := I.recvHead hh hc hep
  obtain ⟨tc, _, htc, _, _⟩ := I.cur.cur
  obtain ⟨hal, hnw⟩ := I.buf hd
  refine fl4SendIpc_recv_noGrant hm hp hep hd hst (I.sendHyp hown hsend htc hd hst (fun r e _ hg => ?_)) hal hnw h
  exact hlink td r pl hd (e ▸ hst) (by simpa using hg)

/-- **`handleFault`** of the current thread: the hypotheses are on the entry state; recording the fault writes only
`tcbFault`. -/
theorem handleFault_inv (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ) {ex : Fault}
    (hown : aag.objAbs σ.curThread = aag.subject)
    (hcap : ∀ ref badge rights,
      capsOfState σ (getTcbFaultHandlerPtr σ.curThread) = some (.endpointCap ref badge rights) →
      Rights.allowGrant ∉ rights ∧ (aag.subject, .syncSend, aag.objAbs ref) ∈ aag.policy ∧
      (∀ y ∈ tcbStToAuth (.blockedOnSend ref
          { senderBadge := badge, senderCanGrant := false,
            senderCanGrantReply := decide (Rights.allowGrantReply ∈ rights), senderIsCall := false }),
        (aag.objAbs σ.curThread, y.2, aag.objAbs y.1) ∈ aag.policy) ∧
      (∀ dest td r pl, σ.kheap dest = some (.tcb td) → td.tcbState = .blockedOnReceive ref (some r) pl →
        Rights.allowGrantReply ∈ rights → (aag.subject, .call, aag.objAbs ref) ∈ aag.policy ∧
          ReplyLinkOk aag r σ.curThread (capsOfState σ)))
    {x : Unit × State Unit} (h : x ∈ ((handleFault σ.curThread ex : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨tc, _, htc, _, hnq⟩ := I.cur.cur
  refine handleFault_noGrant hm hp hown htc (fun c y hy e ref badge rights ec => ?_) h
  obtain ⟨_, hcs⟩ := getCap_mem hy
  rw [e, ec] at hcs
  obtain ⟨hng, hsend, hblk, hlink⟩ := hcap ref badge rights hcs
  refine ⟨hng, ?_⟩
  rw [ec]
  show SendDisp aag false (decide (Rights.allowGrantReply ∈ rights)) (decide (tc.tcbSchedContext ≠ none)) badge
    σ.curThread ref { tc with tcbFault := some ex } (updHeap σ σ.curThread (.tcb { tc with tcbFault := some ex }))
  have hh : HolderOkA σ σ.curThread := Or.inl ⟨tc, htc⟩
  refine { own := hown, send := hsend, blockEdges := hblk, waiting := fun dest q hep => ?_ }
  have hepne : ref ≠ σ.curThread := by
    intro e'
    rw [e', updHeap_eq] at hep
    cases hep
  rw [updHeap_ne hepne] at hep
  obtain ⟨td, reply, pl, hd, hst⟩ := I.recvHead (sl := getTcbFaultHandlerPtr σ.curThread) hh hcs hep
  have hne : σ.curThread ≠ dest := I.cur.ne_queued hd (by rw [hst]; rfl)
  have keep : ∀ q ko, (∀ t, ko ≠ KernelObject.tcb t) → σ.kheap q = some ko →
      (updHeap σ σ.curThread (.tcb { tc with tcbFault := some ex })).kheap q = some ko := by
    intro q ko hk hq
    have : q ≠ σ.curThread := by
      intro e'
      rw [e', htc] at hq
      cases hq
      exact hk _ rfl
    rw [updHeap_ne this]
    exact hq
  have hcaps : capsOfState (updHeap σ σ.curThread (.tcb { tc with tcbFault := some ex })) = capsOfState σ :=
    capsOfState_update_same (σ' := updHeap σ σ.curThread (.tcb { tc with tcbFault := some ex })) htc rfl rfl
  have hbound : tc.tcbSchedContext ≠ none := I.cur.hasSc htc
  obtain ⟨hal, hnw⟩ := I.buf hd
  refine ⟨reply, td, pl, by rw [updHeap_ne (Ne.symm hne)]; exact hd, hst, ?_, hal, hnw⟩
  exact
  { own := hown
    ne := hne
    send := hsend
    thr := updHeap_eq _ _
    link := fun r er _ hg => by
      rw [hcaps]
      exact hlink dest td r pl hd (er ▸ hst) (by simpa using hg)
    don := fun sc a _ _ => by
      have D := I.donOk htc a
      obtain ⟨s, n, hsc, hhold, hhd⟩ := D.sc
      refine ⟨⟨_, updHeap_eq _ _, a⟩, s, n, keep _ _ (fun _ e => by cases e) hsc, hhold, fun r0 rs e => ?_⟩
      obtain ⟨ro, hro, h0⟩ := hhd r0 rs e
      exact ⟨ro, keep _ _ (fun _ e => by cases e) hro, h0⟩
    bound := fun _ _ _ => hbound }

/-- **Receive by the current thread from a waiting sender, without grant** (from the dequeue on). -/
theorem recvTail_inv (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ) {ep sender : ObjRef}
    {q : List ObjRef} {reply : Option ObjRef} {sl : CslotPtr} {b : Badge} {R : CapRights}
    (hh : HolderOkA σ sl.1) (hc : capsOfState σ sl = some (.endpointCap ep b R))
    (hown : aag.objAbs σ.curThread = aag.subject)
    (hrecv : (aag.subject, .receive, aag.objAbs ep) ∈ aag.policy)
    (hep : σ.kheap ep = some (.endpoint (.sendEP (sender :: q))))
    (hreply : ∀ r, reply = some r → ∃ rsl rr, capsOfState σ rsl = some (.replyCap r rr) ∧
      aag.objAbs rsl.1 = aag.subject)
    (hsender : ∀ ts data, σ.kheap sender = some (.tcb ts) → ts.tcbState = .blockedOnSend ep data →
      data.senderCanGrant = false ∧ (∀ r, reply = some r → data.senderCanGrantReply = true →
        ReplyLinkOk aag r sender (capsOfState σ)))
    {x : Unit × State Unit} (h : x ∈ ((recvTail σ.curThread sender ep reply : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨ts, data, hs, hst⟩ := I.sendHead hh hc hep
  obtain ⟨tc, _, htc, _, _⟩ := I.cur.cur
  obtain ⟨hng, hlink⟩ := hsender ts data hs hst
  obtain ⟨hal, hnw⟩ := I.buf htc
  refine recvTail_integrity hm hp (data := data) (ts := ts) (tr := tc) ?_ h
  exact
  { own := hown
    ne := I.cur.ne_queued hs (by rw [hst]; rfl)
    recv := hrecv
    snd := hs
    st := hst
    noGrant := hng
    rcv := htc
    replyOwn := fun r e => by
      obtain ⟨rsl, rr, hcap, ho⟩ := hreply r e
      exact (hp.replyCapLabel rsl r rr hcap).symm.trans ho
    link := fun r e _ hg => hlink r e hg
    don := fun sc a _ => I.donOk hs a
    al := hal
    nw := hnw }

/-- **Reply by the current thread through a Reply cap it holds**, without grant or timeout fault. -/
theorem fl4DoReplyTransfer_inv (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ)
    {r c : ObjRef} {rsl : CslotPtr} {rr : CapRights} (hcap : capsOfState σ rsl = some (.replyCap r rr))
    (hholder : aag.objAbs rsl.1 = aag.subject) (hown : aag.objAbs σ.curThread = aag.subject)
    {ro : Reply} (hr : σ.kheap r = some (.reply ro)) (hrt : ro.replyTcb = some c)
    {tc : Tcb} (htc : σ.kheap c = some (.tcb tc))
    (hnt : ¬(isEpCap tc.tcbTimeoutHandler = true) ∨ tc.tcbFault.elim false isTimeoutFault = true)
    {x : Unit × State Unit} (h : x ∈ ((fl4DoReplyTransfer σ.curThread r false : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨hal, hnw⟩ := I.buf htc
  have hrep : (aag.subject, .reply, aag.objAbs c) ∈ aag.policy := by
    rw [← hholder]
    exact hp.objs _ _ _ (.replyCapTcb rsl r c .reply ⟨rr, hcap, Or.inl rfl, ro, hr, hrt⟩)
  refine fl4DoReplyTransfer_noGrant hm hp (c := c) (tc := tc) ?_ h
  exact
  { own := hown
    rOwn := (hp.replyCapLabel rsl r rr hcap).symm.trans hholder
    reply := hrep
    rcv := htc
    link := ⟨ro, hr, hrt⟩
    remove := fun sc _ => I.removeHyp r sc
    al := hal
    nw := hnw
    noTimeout := hnt }

end

end Fl4ProofsA64.P4

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4SpecA64

/-- **`JStage3EntryA ⇒ IpcInvA`**, 0 new premises. -/
theorem IpcInvA.ofEntry {S : Type} {st : machine.Store S} [LawfulStore st] {A : Type} {AR : A → HwRootA → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S} {s : S}
    {a : A} {σ : State Unit} {m : McState}
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) : IpcInvA σ :=
  { q := AcInvQA.ofEntry X
    qr := AcInvQrA.ofEntry X
    k := FinK.ofEntry X
    al := IpcBufAlignA.ofEntry X
    cur := AcInvCurA.ofEntry X
    cn := CnWfA.ofEntry X }

open Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit in
/-- **`IpcInvA` at the `w1` boot state on a one-node platform**. -/
theorem w1_ipcInv {A : Type} (AR : A → HwRootA → Prop) (ar : machine.Arch A) {a : A}
    (r now mt sl : U64) (uw : U64 → U64) (n : U64) (hAR : AR a bootHwA)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    IpcInvA (w1SUA KB IB 1 now mt sl uw) :=
  IpcInvA.ofEntry (w1_stage3_one AR ar r now mt sl uw n hAR h1 hsl hr)

end Fl4ProofsA64.P4
