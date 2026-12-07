/-
P4 (DESIGN.md §9), S3a, AArch64: **a send with grant to a waiting receiver.** Under the sender's `grant` the receiver is
the subject too (`PolicyWf`), so the transfer is the subject's own (`doNormalTransfer_own`) and the Reply link needs no
G15 edge. `CapFrame`: what a capability transfer leaves alone (everything but capability slots and registers).

No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcSignal
import Fl4ProofsA64.P4.AcCsPol

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ σ' σ'' : State Z}

/-- Objects other than TCBs, CNodes and scheduling contexts are unchanged; contexts keep their links, TCBs their state,
context and fault. -/
structure CapFrame (σ σ' : State Z) : Prop where
  other : ∀ q ko, (∀ t, ko ≠ KernelObject.tcb t) → (∀ r cs, ko ≠ KernelObject.cnode r cs) →
    (∀ s n, ko ≠ KernelObject.schedContext s n) → σ.kheap q = some ko → σ'.kheap q = some ko
  sc : ∀ q s n, σ.kheap q = some (.schedContext s n) → ∃ s', σ'.kheap q = some (.schedContext s' n) ∧ ChargeEq s s'
  tcb : ∀ q t, σ.kheap q = some (.tcb t) → ∃ t', σ'.kheap q = some (.tcb t') ∧ t'.tcbState = t.tcbState ∧
    t'.tcbSchedContext = t.tcbSchedContext ∧ t'.tcbFault = t.tcbFault

theorem CapFrame.of_kheap (h : σ'.kheap = σ.kheap) : CapFrame σ σ' where
  other _ _ _ _ _ hq := by rw [h]; exact hq
  sc _ s _ hq := ⟨s, by rw [h]; exact hq, ChargeEq.refl _⟩
  tcb _ t hq := ⟨t, by rw [h]; exact hq, rfl, rfl, rfl⟩

theorem CapFrame.refl (σ : State Z) : CapFrame σ σ := CapFrame.of_kheap rfl

theorem CapFrame.trans (h1 : CapFrame σ σ') (h2 : CapFrame σ' σ'') : CapFrame σ σ'' where
  other q ko a b c hq := h2.other q ko a b c (h1.other q ko a b c hq)
  sc q s n hq := by
    obtain ⟨s1, h1q, a1⟩ := h1.sc q s n hq
    obtain ⟨s2, h2q, a2⟩ := h2.sc q s1 n h1q
    exact ⟨s2, h2q, a1.trans a2⟩
  tcb q t hq := by
    obtain ⟨t1, h1q, a1, b1, c1⟩ := h1.tcb q t hq
    obtain ⟨t2, h2q, a2, b2, c2⟩ := h2.tcb q t1 h1q
    exact ⟨t2, h2q, a2.trans a1, b2.trans b1, c2.trans c1⟩

theorem CapFrame.of_xfer {recv : ObjRef} {B : Set ObjRef} (x : XferA recv B σ σ') : CapFrame σ σ' := by
  rcases x.heap with e | ⟨t0, regs, ht0, e⟩
  · exact CapFrame.of_kheap e
  refine ⟨fun q ko a _ _ hq => ?_, fun q s n hq => ⟨s, ?_, ChargeEq.refl _⟩, fun q t hq => ?_⟩
  · have : q ≠ recv := by
      intro h
      rw [h, ht0] at hq
      cases hq
      exact a _ rfl
    rw [e, Function.update_of_ne this]
    exact hq
  · have : q ≠ recv := by
      intro h
      rw [h, ht0] at hq
      cases hq
    rw [e, Function.update_of_ne this]
    exact hq
  · by_cases h : q = recv
    · rw [h, ht0] at hq
      have et : t0 = t := by injection hq with a; injection a
      subst et
      exact ⟨{ t0 with tcbArch := setRegs t0.tcbArch regs }, by rw [e, h, Function.update_self], rfl, rfl, rfl⟩
    · exact ⟨t, by rw [e, Function.update_of_ne h]; exact hq, rfl, rfl, rfl⟩

theorem CapFrame.of_frameC (f : FrameC σ σ') : CapFrame σ σ' where
  other _ _ _ _ c hq := f.keep_obj hq c
  sc _ _ _ hq := f.keep_sc hq
  tcb _ t hq := ⟨t, f.keep_obj hq (fun _ _ e => by cases e), rfl, rfl, rfl⟩

theorem setCap_cf {c : Cap} {slot : CslotPtr} {x : Unit × State Z}
    (h : x ∈ ((setCap c slot : SMonad Z Unit) σ).1) : CapFrame σ x.2 := by
  obtain ⟨p, cref⟩ := slot
  obtain ⟨ko, ko', hk, hu, e⟩ := setCap_mem h
  have ex : x.2 = updHeap σ p ko' := by rw [e]
  rw [ex]
  refine ⟨fun q ko0 a b _ hq => ?_, fun q s n hq => ⟨s, ?_, ChargeEq.refl _⟩, fun q t hq => ?_⟩
  · have : q ≠ p := by
      intro h'
      rw [h', hk] at hq
      cases hq
      cases ko <;> cases ko' <;> simp only [CapSlotUpd] at hu
      · exact b _ _ rfl
      · exact a _ rfl
    rw [updHeap_ne this]
    exact hq
  · have : q ≠ p := by
      intro h'
      rw [h', hk] at hq
      cases hq
      cases ko' <;> simp only [CapSlotUpd] at hu
    rw [updHeap_ne this]
    exact hq
  · by_cases h' : q = p
    · rw [h', hk] at hq
      cases hq
      cases ko' <;> simp only [CapSlotUpd] at hu
      obtain ⟨i, hi, _, e'⟩ := hu
      refine ⟨_, by rw [h', updHeap_eq], ?_⟩
      rw [e']
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨t, by rw [updHeap_ne h']; exact hq, rfl, rfl, rfl⟩

theorem capInsert_cf {newCap : Cap} {src dest : CslotPtr} {x : Unit × State Z}
    (h : x ∈ ((capInsert newCap src dest : SMonad Z Unit) σ).1) : CapFrame σ x.2 := by
  unfold capInsert at h
  obtain ⟨⟨srcCap, s1⟩, hy1, h1⟩ := bind_mem h
  have e1 : s1 = σ := (roGetCap (Z := Z) src).ro σ _ hy1
  rw [e1] at h1
  obtain ⟨⟨d0, s2⟩, hy2, h2⟩ := bind_mem h1
  have e2 : s2 = σ := (Prod.mk.inj (pure_mem hy2)).2
  rw [e2] at h2
  obtain ⟨⟨oldCap, s3⟩, hy3, h3⟩ := bind_mem h2
  have e3 : s3 = σ := (roGetCap (Z := Z) dest).ro σ _ hy3
  rw [e3] at h3
  obtain ⟨⟨u4, s4⟩, hy4, h4⟩ := bind_mem h3
  have e4 : s4 = σ := (Prod.mk.inj (show (u4, s4) = ((), σ) from hy4.2)).2
  rw [e4] at h4
  obtain ⟨⟨u5, s5⟩, hy5, h5⟩ := bind_mem h4
  have F5 : CapFrame σ s5 := by
    unfold setUntypedCapAsFull at hy5
    split at hy5
    · exact setCap_cf hy5
    · exact CapFrame.of_kheap (by rw [(Prod.mk.inj (pure_mem hy5)).2])
  obtain ⟨⟨u6, s6⟩, hy6, h6⟩ := bind_mem h5
  have F6 : CapFrame s5 s6 := setCap_cf hy6
  obtain ⟨⟨o, s7⟩, hy7, h7⟩ := bind_mem h6
  have e7 : s7 = s6 := (Prod.mk.inj (show (o, s7) = (s6.isOriginalCap, s6) from hy7)).2
  rw [e7] at h7
  obtain ⟨⟨b8, s8⟩, hy8, h8⟩ := bind_mem h7
  have e8 : s8 = s6 := (Prod.mk.inj (pure_mem hy8)).2
  rw [e8] at h8
  obtain ⟨⟨c9, s9⟩, hy9, h9⟩ := bind_mem h8
  have e9 : s9 = s6 := (Prod.mk.inj (show (c9, s9) = (s6.cdt src, s6) from hy9)).2
  rw [e9] at h9
  obtain ⟨⟨c10, s10⟩, hy10, h10⟩ := bind_mem h9
  have e10 : s10 = s6 := (Prod.mk.inj (show (c10, s10) = (s6.cdt dest, s6) from hy10)).2
  rw [e10] at h10
  obtain ⟨⟨u11, s11⟩, hy11, h11⟩ := bind_mem h10
  have F11 : CapFrame s6 s11 := CapFrame.of_kheap (by rw [show s11 = _ from (Prod.mk.inj (updateCdt_mem hy11)).2])
  obtain ⟨⟨u12, s12⟩, hy12, h12⟩ := bind_mem h11
  have F12 : CapFrame s11 s12 := CapFrame.of_kheap (doExtendedOp_kheap hy12)
  have F13 : CapFrame s12 x.2 := CapFrame.of_kheap (setOriginal_kheap h12)
  exact F5.trans (F6.trans (F11.trans (F12.trans F13)))

theorem setExtraBadge_cf {b : ObjRef} {v : Word} {n : Nat} {x : Unit × State Z}
    (h : x ∈ ((setExtraBadge b v n : SMonad Z Unit) σ).1) : CapFrame σ x.2 := by
  unfold setExtraBadge storeWordOffs at h
  obtain ⟨⟨s0, s3⟩, g1, g2⟩ := bind_mem h
  have g1' : (s0, s3) = (σ, σ) := g1
  obtain ⟨-, g1'⟩ := Prod.mk.inj g1'
  subst s3
  obtain ⟨y2, hy2, g3⟩ := bind_mem g2
  have g4 : y2 = ((), σ) := hy2.2
  subst g4
  obtain ⟨ms', g5, _⟩ := doMachineOp_mem g3
  have g6 : x.2 = { σ with machineState := ms' } := g5
  exact CapFrame.of_kheap (by rw [g6])

theorem transferCapsLoop_cf (ep : Option ObjRef) (b : ObjRef) :
    ∀ (caps : List (Cap × CslotPtr)) (n : Nat) (slots : List CslotPtr) (mi : MessageInfo) (σ : State Z)
      (x : MessageInfo × State Z), x ∈ ((transferCapsLoop ep b n caps slots mi : SMonad Z MessageInfo) σ).1 →
      CapFrame σ x.2 := by
  intro caps
  induction caps with
  | nil =>
    intro n slots mi σ x h
    simp only [transferCapsLoop] at h
    have e := pure_mem h
    rw [e]; exact CapFrame.refl _
  | cons hd tl ih =>
    intro n slots mi σ x h
    obtain ⟨cap, slot⟩ := hd
    have ret : ∀ {τ : State Z} {a : MessageInfo} {y : Except SyscallError MessageInfo × State Z},
        y ∈ ((NonDetE.returnOk a : SEMonad Z MessageInfo) τ).1 → y.2 = τ := fun hy => by rw [returnOkE_mem hy]
    simp only [transferCapsLoop] at h
    unfold constOnFailure NonDetE.catch at h
    obtain ⟨⟨r, s1⟩, hb, hx⟩ := bind_mem h
    have ex : x.2 = s1 := by
      cases r with
      | ok a => rw [pure_mem hx]
      | error e => rw [pure_mem hx]
    rw [ex]
    clear hx h ex x
    rcases bindE_mem hb with ⟨rest, s2, h1, hb1⟩ | ⟨e, s2, h1, _⟩
    swap
    · have := returnOkE_mem h1; simp at this
    have e1 := returnOkE_mem h1
    simp only [Prod.mk.injEq, Except.ok.injEq] at e1
    obtain ⟨erest, e1⟩ := e1
    subst s2 rest
    split at hb1
    · have step : ∀ {y : Except SyscallError Unit × State Z},
          y ∈ ((NonDetE.liftE (setExtraBadge b (capEpBadge cap) n) : SEMonad Z Unit) σ).1 → CapFrame σ y.2 := by
        intro y hy
        obtain ⟨a, s', ha, e⟩ := liftE_mem hy
        rw [e]
        exact setExtraBadge_cf (x := (a, s')) ha
      rcases bindE_mem hb1 with ⟨u, s2, h2, hb2⟩ | ⟨e, s2, h2, e'⟩
      swap
      · have es : s1 = s2 := (Prod.mk.inj e').2
        rw [es]; exact step h2
      obtain ⟨a, s', ha, e⟩ := liftE_mem hb2
      have es : s1 = s' := (Prod.mk.inj e).2
      rw [es]
      exact (step h2).trans (ih (n + 1) slots _ s2 (a, s') ha)
    · split at hb1
      swap
      · have er := ret hb1
        simp only at er
        rw [er]; exact CapFrame.refl _
      rcases bindE_mem hb1 with ⟨cap', s2, h2, hb2⟩ | ⟨e, s2, h2, e'⟩
      swap
      · have es : s1 = s2 := (Prod.mk.inj e').2
        have e2 : s2 = σ := (roDeriveCap (Z := Z) slot cap).ro σ _ h2
        rw [es, e2]; exact CapFrame.refl _
      have e2 : s2 = σ := (roDeriveCap (Z := Z) slot cap).ro σ _ h2
      rw [e2] at hb2
      rcases bindE_mem hb2 with ⟨u, s3, h3', hb3⟩ | ⟨e, s3, h3', e'⟩
      swap
      · have es : s1 = s3 := (Prod.mk.inj e').2
        have e3 : s3 = σ := (roWhenE (Z := Z) _ (roThrow _)).ro σ _ h3'
        rw [es, e3]; exact CapFrame.refl _
      have e3 : s3 = σ := (roWhenE (Z := Z) _ (roThrow _)).ro σ _ h3'
      rw [e3] at hb3
      have ins : ∀ {c' : Cap} {d : CslotPtr} {y : Except SyscallError Unit × State Z},
          y ∈ ((NonDetE.liftE (capInsert c' slot d) : SEMonad Z Unit) σ).1 → CapFrame σ y.2 := by
        intro c' d y hy
        obtain ⟨a, s', ha, e⟩ := liftE_mem hy
        rw [e]
        exact capInsert_cf (x := (a, s')) ha
      rcases bindE_mem hb3 with ⟨u', s4, h4, hb4⟩ | ⟨e, s4, h4, e'⟩
      swap
      · have es : s1 = s4 := (Prod.mk.inj e').2
        rw [es]; exact ins h4
      obtain ⟨a, s', ha, e⟩ := liftE_mem hb4
      have es : s1 = s' := (Prod.mk.inj e).2
      rw [es]
      exact (ins h4).trans (ih (n + 1) _ _ s4 (a, s') ha)

theorem transferCaps_cf {info : MessageInfo} {caps : List (Cap × CslotPtr)} {ep : Option ObjRef} {recv : ObjRef}
    {rbuf : Option ObjRef} {x : MessageInfo × State Z}
    (h : x ∈ ((transferCaps info caps ep recv rbuf : SMonad Z MessageInfo) σ).1) : CapFrame σ x.2 := by
  unfold transferCaps at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := (roReceiveSlots (Z := Z) recv rbuf).ro σ y1 hy1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  cases rbuf with
  | none =>
    have e := pure_mem h2
    rw [e]
    show CapFrame σ y1.2
    rw [e1]; exact CapFrame.refl _
  | some b =>
    have h3 : x ∈ ((transferCapsLoop ep b 0 caps y1.1 ⟨info.miLength, 0, 0, info.miLabel⟩ :
        SMonad Z MessageInfo) y1.2).1 := h2
    rw [e1] at h3
    exact transferCapsLoop_cf ep b _ _ _ _ _ _ h3

/-- The subject's own transfer with grant leaves everything but capability slots and registers alone. -/
theorem doNormalTransfer_cf {σ : State Z} (hp : PasRefined aag σ) {sender recv : ObjRef}
    (hs : aag.objAbs sender = aag.subject) {sbuf ep rbuf : Option ObjRef} {badge : Data} {B : Set ObjRef}
    (hbuf : ∀ b, rbuf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B)
    {x : Unit × State Z} (h : x ∈ ((doNormalTransfer sender sbuf ep badge true recv rbuf : SMonad Z Unit) σ).1) :
    CapFrame σ x.2 := by
  unfold doNormalTransfer at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := (roGetMessageInfo (Z := Z) sender).ro σ y1 hy1
  obtain ⟨hlen, hextra⟩ := getMessageInfo_length hy1
  rw [e1] at h1
  dsimp only [letFun] at h1
  simp only [if_true] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2.2 = σ := (extraCaps_own hp hs hextra hy2).1
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have X1 := copyMrs_xfer hbuf hlen hy3
  rw [e2] at X1
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have T := transferCaps_cf hy4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  have X2 := (setMessageInfo_xfer recv B hy5).trans (asUser_setRegister_xfer recv B h5)
  exact (CapFrame.of_xfer X1).trans (T.trans (CapFrame.of_xfer X2))

/-- **`fl4SendIpc` with grant to a waiting receiver.** -/
theorem fl4SendIpc_recv_grant (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {block call cgr donate : Bool}
    {badge : Badge} {thread ep dest : ObjRef} {q : List ObjRef} {reply : Option ObjRef} {tc td : Tcb} {pl}
    (hep : σ.kheap ep = some (.endpoint (.recvEP (dest :: q))))
    (hd : σ.kheap dest = some (.tcb td)) (hst : td.tcbState = .blockedOnReceive ep reply pl)
    (hown : aag.objAbs thread = aag.subject) (hne : thread ≠ dest)
    (hsend : (aag.subject, .syncSend, aag.objAbs ep) ∈ aag.policy)
    (hgrant : (aag.subject, .grant, aag.objAbs ep) ∈ aag.policy)
    (hcall : (call ∨ tc.tcbFault ≠ none) → reply ≠ none → (aag.subject, .call, aag.objAbs ep) ∈ aag.policy)
    (htc : σ.kheap thread = some (.tcb tc))
    (hdon : ∀ sc, tc.tcbSchedContext = some sc → DonOk σ thread sc)
    (hbound : tc.tcbSchedContext ≠ none)
    (hal : td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0)
    (hnw : ∀ p R sz dev md, td.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
      p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)
    {x : Unit × State Z}
    (h : x ∈ ((fl4SendIpc block call badge true cgr donate thread ep : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have hrecv : (aag.objAbs dest, .receive, aag.objAbs ep) ∈ aag.policy :=
    hp.objs _ _ _ (.threadSt dest ep td.tcbState .receive (by unfold tcbStates tcbOf; rw [hd]; rfl)
      (by rw [hst]; exact Or.inl rfl))
  have hdo : aag.objAbs dest = aag.subject :=
    PolicyWf.grant_receiver_subject hp.wf ⟨aag.subject, rfl, hgrant⟩ hrecv
  have k0 : SendK aag σ dest ∅ σ := SendK.start hp hd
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
  obtain ⟨k1, keep1⟩ := k0.epDequeue hm hsend h1
  have hd1 : s1.kheap dest = some (.tcb td) := keep1 dest _ (fun _ e => by cases e) hd
  have i1 : Integrity aag σ s1 := k1.close_own hm hdo hd hd1 (fun _ => rfl)
  obtain ⟨⟨rs, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨t3, ht3, e3⟩ := threadGet_mem h3
  rw [hd1] at ht3
  cases ht3
  have ers : rs = .blockedOnReceive ep reply pl := (Prod.mk.inj e3).1.trans hst
  have es2 : s2 = s1 := (Prod.mk.inj e3).2
  rw [ers, es2] at h4
  dsimp only at h4
  have h6 : x ∈ ((fl4DoIpcTransfer thread (some ep) badge true dest >>= fun _ =>
      sendTail call true cgr donate thread dest reply : SMonad Z Unit) s1).1 := by
    first
      | exact h4
      | (obtain ⟨⟨rp, s3⟩, h5, h6⟩ := bind_mem h4
         have e5 : (rp, s3) = (reply, s1) := pure_mem h5
         rw [(Prod.mk.inj e5).1, (Prod.mk.inj e5).2] at h6
         exact h6)
  obtain ⟨⟨u2, sT⟩, h7, h8⟩ := bind_mem h6
  have xf : Integrity aag s1 sT ∧ PasRefined aag sT ∧ CapFrame s1 sT := by
    unfold fl4DoIpcTransfer at h7
    obtain ⟨⟨rbuf, a1⟩, b1, c1⟩ := bind_mem h7
    obtain ⟨ea, hbuf⟩ := lookupIpcBuffer_recv k1.pas b1 hd1 hal hnw
    simp only at ea hbuf
    rw [ea] at c1
    let B : Set ObjRef := {a | aag.hasAuthTo {aag.subject} .write a}
    have hB : ∀ b, rbuf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B := by
      intro b hb
      obtain ⟨w, _, wr⟩ := hbuf b hb
      exact ⟨w, fun a ha => ⟨aag.subject, rfl, by rw [← hdo]; exact wr a ha⟩⟩
    obtain ⟨⟨fault, a2⟩, b2, c2⟩ := bind_mem c1
    have ea2 : a2 = s1 := (inferInstance : IsRO (threadGet (Z := Z) Tcb.tcbFault thread)).ro s1 _ b2
    rw [ea2] at c2
    cases fault with
    | none =>
      obtain ⟨⟨sbuf, a3⟩, b3, c3⟩ := bind_mem c2
      have ea3 : a3 = s1 := (lookupIpcBuffer_ro (Z := Z) false thread).ro s1 _ b3
      rw [ea3] at c3
      have R := doNormalTransfer_own k1.pas hown hdo
        (fun b hb => ⟨(hB b hb).1, fun a ha => Or.inr ((hB b hb).2 ha)⟩) c3
      exact ⟨R.1, R.2, doNormalTransfer_cf k1.pas hown hB c3⟩
    | some f =>
      obtain ⟨σ1, f1, X⟩ := fl4DoFaultTransfer_xfer hB c2
      have i0 : Integrity aag s1 σ1 := Integrity.of_frameC f1 hm
      have p1 : PasRefined aag σ1 := PasRefined.of_frameC k1.pas f1
      exact ⟨Integrity.trans i0 (X.integrity_own hdo (fun a ha => Or.inr ha)), X.pas p1,
        (CapFrame.of_frameC f1).trans (CapFrame.of_xfer X)⟩
  obtain ⟨iT, pT, F⟩ := xf
  obtain ⟨td', hdT, est, esc, _⟩ := F.tcb dest td hd1
  obtain ⟨tc', htT, _, esc', ef'⟩ := F.tcb thread tc (keep1 thread _ (fun _ e => by cases e) htc)
  have kT : SendK aag sT dest ∅ sT := SendK.start pT hdT
  have keepR : ∀ q ro, σ.kheap q = some (.reply ro) → sT.kheap q = some (.reply ro) := fun q ro hq =>
    F.other q _ (fun _ e => by cases e) (fun _ _ e => by cases e) (fun _ _ e => by cases e)
      (keep1 q _ (fun _ e => by cases e) hq)
  have HT : SendHyp aag call true cgr donate thread ep dest reply tc' td' sT :=
  { own := hown
    ne := hne
    send := hsend
    thr := htT
    link := fun r er hc _ => by
      refine ⟨hcall (by rw [← ef']; exact hc) (by rw [er]; simp), ReplyLinkOk.own pT ?_ hown⟩
      have hlab : aag.objAbs dest = aag.objAbs r :=
        pT.recvReplyLabel dest td' ep r pl hdT (est.trans (er ▸ hst))
      rw [← hlab]
      exact hdo
    don := fun sc a _ _ => by
      have D := hdon sc (esc'.symm.trans a)
      obtain ⟨s, n, hsc, hh, hhd⟩ := D.sc
      obtain ⟨s', hsc', ce⟩ := F.sc sc s n (keep1 sc _ (fun _ e => by cases e) hsc)
      refine ⟨⟨tc', htT, a⟩, s', n, hsc', ce.2.2.1.trans hh, fun r0 rs e => ?_⟩
      rw [ce.2.2.2.2.2.2.1] at e
      obtain ⟨ro, hro, h0⟩ := hhd r0 rs e
      exact ⟨ro, keepR _ _ hro, h0⟩
    bound := fun _ _ _ => by rw [esc']; exact hbound }
  obtain ⟨kf, osc, hdf, _⟩ := kT.tail hm hdT (est.trans hst) HT (fun _ h => h) h8
  refine ⟨Integrity.trans i1 (Integrity.trans iT ?_), kf.pas⟩
  exact kf.close_own hm hdo hdT hdf (fun _ => rfl)

end

end Fl4ProofsA64.P4
