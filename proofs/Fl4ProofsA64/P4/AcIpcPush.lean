/-
P4 (DESIGN.md §9), S3a, AArch64: **the writes of a send to a waiting receiver**: `replyUnlinkTcb`, `replyPush`
(`bindScReply`, `schedContextDonate`), and the state writes. `SendK` is what every step of the send keeps: `PasRefined`,
integrity with the receiver `p` deferred (`HoldBut`), memory unchanged outside the receiver's buffer `B`, and the
capability map of the entry state.

The reply link `r.replyTcb := caller` takes the edges `StateObjsToPolicy.replyCapTcb` will ask for as the hypothesis
`ReplyLinkOk` (**G15**; callers discharge it with `ReplyLinkOk.of_edges` or `.own`). The other hypotheses are authority
edges of the entry state and link facts of the objects written. No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcHold
import Fl4ProofsA64.P4.AcIpcBlock
import Fl4ProofsA64.P4.AcScInv
import Fl4ProofsA64.P4.AcTcbBase
import Fl4ProofsA64.P4.AcSched4

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

instance (t : ObjRef) : IsFC (testReschedule t : SMonad Z Unit) := by fcInst testReschedule

/-- The edges linking Reply object `r` to the thread `t` asks for: every holder of a cap to `r` gets what its rights
confer over `t`. -/
structure ReplyLinkOk (aag : PASA L) (r t : ObjRef) (c : CslotPtr → Option Cap) : Prop where
  /-- The Reply object's own label may reply to the thread (S0 delta 4's `StateObjsToPolicy.replyTcb`). -/
  edge : (aag.objAbs r, Auth.reply, aag.objAbs t) ∈ aag.policy
  caps : ∀ ptr rr a, c ptr = some (.replyCap r rr) → a ∈ replyCapRightsToAuth rr →
    (aag.objAbs ptr.1, a, aag.objAbs t) ∈ aag.policy

instance {aag : PASA L} {r t : ObjRef} {c : CslotPtr → Option Cap} : CoeFun (ReplyLinkOk aag r t c)
    (fun _ => ∀ ptr rr a, c ptr = some (.replyCap r rr) → a ∈ replyCapRightsToAuth rr →
      (aag.objAbs ptr.1, a, aag.objAbs t) ∈ aag.policy) := ⟨ReplyLinkOk.caps⟩

/-- A same-label link needs nothing: the holders have `r`'s label (G2) and the policy is reflexive at the subject. -/
theorem ReplyLinkOk.own {σ : State Z} (hp : PasRefined aag σ) {r t : ObjRef} (hr : aag.objAbs r = aag.subject)
    (ht : aag.objAbs t = aag.subject) : ReplyLinkOk aag r t (capsOfState σ) := by
  refine ⟨by rw [hr, ht]; exact hp.wf.2.1 _, ?_⟩
  intro ptr rr a hc _
  rw [hp.replyCapLabel ptr r rr hc, hr, ht]
  exact hp.wf.2.1 a

/-- **G15** (S0 delta 3): a caller that may `call` an endpoint on which the Reply's label receives may be linked: the
reply authority from `PolicyWf`, and every authority when that label may hold a Grant reply cap. -/
theorem ReplyLinkOk.of_edges {σ : State Z} (hp : PasRefined aag σ) {r t ep : ObjRef}
    (hcall : (aag.objAbs t, .call, aag.objAbs ep) ∈ aag.policy)
    (hrecv : (aag.objAbs r, .receive, aag.objAbs ep) ∈ aag.policy) : ReplyLinkOk aag r t (capsOfState σ) := by
  refine ⟨hp.wf.2.2.2.2.2.1 _ _ _ hcall hrecv, ?_⟩
  intro ptr rr a hc ha
  have hl := hp.replyCapLabel ptr r rr hc
  rcases ha with e | g
  · rw [hl, e]
    exact hp.wf.2.2.2.2.2.1 _ _ _ hcall hrecv
  · have hg := hp.replyGrantLabel ptr r rr hc g
    rw [hl] at hg ⊢
    exact (hp.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ hcall hrecv hg).2 a

structure SendK (aag : PASA L) (σ0 : State Z) (p : ObjRef) (B : Set ObjRef) (σ : State Z) : Prop where
  pas : PasRefined aag σ
  hold : HoldBut aag σ0 p σ
  mem : ∀ a, a ∉ B → σ.machineState.underlyingMemory a = σ0.machineState.underlyingMemory a
  caps : capsOfState σ = capsOfState σ0
  tcbp : ∃ t, σ.kheap p = some (.tcb t)
  cn : ∀ q r cs, σ0.kheap q = some (.cnode r cs) ↔ σ.kheap q = some (.cnode r cs)

variable {σ0 σ σ' : State Z} {p : ObjRef} {B : Set ObjRef}

theorem SendK.start (hp : PasRefined aag σ0) {t : Tcb} (h : σ0.kheap p = some (.tcb t)) : SendK aag σ0 p B σ0 :=
  { pas := hp, hold := HoldBut.start σ0 p, mem := fun _ _ => rfl, caps := rfl, tcbp := ⟨t, h⟩, cn := fun _ _ _ => Iff.rfl }

/-- A scheduler / queue / refill step leaves non-scheduling-context objects alone. -/
theorem FrameC.keep_obj (f : FrameC σ σ') {q : ObjRef} {ko : KernelObject} (h : σ.kheap q = some ko)
    (hn : ∀ s n, ko ≠ .schedContext s n) : σ'.kheap q = some ko := by
  rcases f.kheap q with e | ⟨sc, n, sc', a, _, _⟩
  · rw [e]; exact h
  · rw [h] at a; cases a; exact absurd rfl (hn sc n)

/-- ... and a scheduling context keeps its links. -/
theorem FrameC.keep_sc (f : FrameC σ σ') {q : ObjRef} {s : SchedContext} {n : Nat}
    (h : σ.kheap q = some (.schedContext s n)) : ∃ s', σ'.kheap q = some (.schedContext s' n) ∧ ChargeEq s s' := by
  rcases f.kheap q with e | ⟨sc, m, sc', a, b, c⟩
  · exact ⟨s, by rw [e]; exact h, ChargeEq.refl _⟩
  · rw [h] at a; cases a; exact ⟨sc', b, c⟩

theorem when_memS {c : Prop} {d : Decidable c} {m : SMonad Z Unit} {x : Unit × State Z}
    (h : x ∈ ((@NonDet.when _ c d m : SMonad Z Unit) σ).1) : (c ∧ x ∈ (m σ).1) ∨ (¬c ∧ x = ((), σ)) := by
  unfold NonDet.when at h
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl ⟨hc, h⟩
  · rw [if_neg hc] at h; exact Or.inr ⟨hc, h⟩

theorem XferA.cnode {recv : ObjRef} (x : XferA recv B σ σ') (q : ObjRef) (r : Nat) (cs : CnodeContents) :
    σ.kheap q = some (.cnode r cs) ↔ σ'.kheap q = some (.cnode r cs) := by
  rcases x.heap with e | ⟨t, regs, k, e⟩
  · rw [e]
  · by_cases h : q = recv
    · rw [e, h, Function.update_self, k]
      simp
    · rw [e, Function.update_of_ne h]

theorem FrameC.cnode (f : FrameC σ σ') (q : ObjRef) (r : Nat) (cs : CnodeContents) :
    σ.kheap q = some (.cnode r cs) ↔ σ'.kheap q = some (.cnode r cs) := by
  refine ⟨fun h => f.keep_obj h (fun _ _ e => by cases e), fun h => ?_⟩
  rcases f.kheap q with e | ⟨sc, n, sc', _, b, _⟩
  · rw [← e]; exact h
  · rw [h] at b; cases b

theorem SendK.fc (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) (f : FrameC σ σ') : SendK aag σ0 p B σ' where
  pas := PasRefined.of_frameC k.pas f
  hold := k.hold.frameC hm f
  mem a ha := by rw [f.machine.mem]; exact k.mem a ha
  caps := (capsOfState_frameC f).trans k.caps
  tcbp := by
    obtain ⟨t, h⟩ := k.tcbp
    exact ⟨t, f.keep_obj h (fun _ _ e => by cases e)⟩
  cn q r cs := (k.cn q r cs).trans (f.cnode q r cs)

/-- One non-arch object write: the receiver's (deferred), or another object with a rule from its current value. -/
theorem SendK.write (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {q : ObjRef} {old new : KernelObject}
    (hold : σ.kheap q = some old) (ho : NonArchObj old) (hn : NonArchObj new)
    (hfpu : ∀ hw, objFpu hw old = objFpu hw new) (hc : capOf new = capOf old)
    (hpas : PasRefined aag (updHeap σ q new)) (hp : q = p → ∃ t, new = .tcb t)
    (hat : q ≠ p → IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs q) (some old) (some new))
    (hcn : (∀ r cs, old ≠ .cnode r cs) ∧ (∀ r cs, new ≠ .cnode r cs) := by
      exact ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩) :
    SendK aag σ0 p B (updHeap σ q new) where
  pas := hpas
  hold := by
    by_cases h : q = p
    · subst h; exact k.hold.self new
    · exact k.hold.other hm h hold ho hn hfpu (k.hold.chain h hold (hat h))
  mem := k.mem
  caps := (capsOfState_update_same (σ' := updHeap σ q new) hold rfl hc).trans k.caps
  tcbp := by
    by_cases h : q = p
    · obtain ⟨t, e⟩ := hp h
      exact ⟨t, by rw [h]; simp [updHeap, e]⟩
    · obtain ⟨t, ht⟩ := k.tcbp
      exact ⟨t, by simp only [updHeap, Function.update_of_ne (Ne.symm h)]; exact ht⟩
  cn r n cs := by
    refine (k.cn r n cs).trans ?_
    by_cases h : r = q
    · rw [h, hold]
      simp only [updHeap, Function.update_self, Option.some.injEq]
      exact ⟨fun e => absurd e (hcn.1 _ _), fun e => absurd e (hcn.2 _ _)⟩
    · simp only [updHeap, Function.update_of_ne h]

/-! ### The primitive writes -/

/-- `setThreadState` to a state that confers no authority. -/
theorem SendK.setState (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {q : ObjRef} {st : ThreadState}
    (hst : tcbStToAuth st = ∅) {x : Unit × State Z} (h : x ∈ ((setThreadState q st : SMonad Z Unit) σ).1)
    (hat : q ≠ p → ∀ t, σ.kheap q = some (.tcb t) → IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs q)
      (some (.tcb t)) (some (.tcb { t with tcbState := st }))) :
    ∃ t, σ.kheap q = some (.tcb t) ∧ SendK aag σ0 p B x.2 ∧
      FrameC (updHeap σ q (.tcb { t with tcbState := st })) x.2 := by
  unfold setThreadState at h
  obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨t, hk, e⟩ := threadSet_memT h1
  have es : s1 = updHeap σ q (.tcb { t with tcbState := st }) := (Prod.mk.inj e).2
  subst es
  have f := (inferInstance : IsFC (setThreadStateAct (Z := Z) q)).fc _ x h2
  refine ⟨t, hk, SendK.fc hm ?_ f, f⟩
  refine k.write hm hk trivial trivial (fun _ => rfl) rfl ?_ (fun _ => ⟨_, rfl⟩) (fun hq => hat hq t hk)
  exact PasRefined.of_tcbLink (p := q) (t := t) (t' := { t with tcbState := st }) k.pas hk rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (fun sc h => Or.inl h) (fun y hy => by simp [hst] at hy)
    (fun ep r pl e => by
      have : (ep, Auth.receive) ∈ tcbStToAuth st := by
        have e' : st = .blockedOnReceive ep (some r) pl := e
        rw [e']; exact Or.inl rfl
      simp [hst] at this)

/-- A thread's scheduling-context link write. -/
theorem SendK.setSc (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {q : ObjRef} {osc : Option ObjRef}
    {x : Unit × State Z} (h : x ∈ ((setTcbObjRef tcbSchedContextUpdate q osc : SMonad Z Unit) σ).1)
    (hedge : ∀ sc, osc = some sc → (aag.objAbs sc, .schedBind, aag.objAbs q) ∈ aag.policy)
    (hat : q ≠ p → ∀ t, σ.kheap q = some (.tcb t) → IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs q)
      (some (.tcb t)) (some (.tcb { t with tcbSchedContext := osc }))) :
    ∃ t, σ.kheap q = some (.tcb t) ∧ SendK aag σ0 p B x.2 ∧ x.2 = updHeap σ q (.tcb { t with tcbSchedContext := osc }) := by
  obtain ⟨t, hk, e⟩ := threadSet_memT h
  have ex : x.2 = updHeap σ q (.tcb { t with tcbSchedContext := osc }) := by rw [e]; rfl
  refine ⟨t, hk, ?_, ex⟩
  rw [ex]
  refine k.write hm hk trivial trivial (fun _ => rfl) rfl ?_ (fun _ => ⟨_, rfl⟩) (fun hq => hat hq t hk)
  exact PasRefined.of_tcbLink (p := q) (t := t) (t' := { t with tcbSchedContext := osc }) k.pas hk rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (fun sc h => Or.inr (hedge sc h)) (fun y hy => Or.inl hy) (fun _ _ _ _ => Or.inl rfl)

theorem setReplyRef_mem (u : (Option ObjRef → Option ObjRef) → Reply → Reply) {r : ObjRef} {new : Option ObjRef}
    {y : Unit × State Z} (h : y ∈ ((setReplyObjRef u r new : SMonad Z Unit) σ).1) :
    ∃ n, σ.kheap r = some (.reply n) ∧ y = ((), updHeap σ r (.reply (u (fun _ => new) n))) := by
  unfold setReplyObjRef updateSkObjRef at h
  obtain ⟨⟨n, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hk, e⟩ := getSimpleKo_reply hy1
  simp only at hk e
  subst e
  obtain ⟨n0, hk0, e0⟩ := setSimpleKo_reply h1
  exact ⟨n, hk, by rw [e0]⟩

/-- A Reply-object write: the new thread link is kept, cleared, or has its edges. -/
theorem SendK.reply (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ)
    (u : (Option ObjRef → Option ObjRef) → Reply → Reply) {r : ObjRef} {new : Option ObjRef} {x : Unit × State Z}
    (h : x ∈ ((setReplyObjRef u r new : SMonad Z Unit) σ).1)
    (hlink : ∀ ro, σ.kheap r = some (.reply ro) → ∀ t, (u (fun _ => new) ro).replyTcb = some t →
      ro.replyTcb = some t ∨ ReplyLinkOk aag r t (capsOfState σ0))
    (hat : ∀ ro, σ.kheap r = some (.reply ro) → IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs r)
      (some (.reply ro)) (some (.reply (u (fun _ => new) ro)))) :
    ∃ ro, σ.kheap r = some (.reply ro) ∧ SendK aag σ0 p B x.2 ∧
      x.2 = updHeap σ r (.reply (u (fun _ => new) ro)) := by
  obtain ⟨ro, hk, e⟩ := setReplyRef_mem u h
  have ex : x.2 = updHeap σ r (.reply (u (fun _ => new) ro)) := by rw [e]
  refine ⟨ro, hk, ?_, ex⟩
  rw [ex]
  have hrp : r ≠ p := by
    intro e'
    obtain ⟨t, ht⟩ := k.tcbp
    rw [← e', hk] at ht
    cases ht
  refine k.write hm hk trivial trivial (fun _ => rfl) rfl ?_ (fun e' => absurd e' hrp) (fun _ => hat ro hk)
  refine PasRefined.of_replyUpdate (p := r) (ro := ro) k.pas hk rfl rfl rfl rfl (fun t ht => ?_)
  rcases hlink ro hk t ht with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1.edge, fun ptr rr a hc ha => h1 ptr rr a (by rwa [k.caps] at hc) ha⟩

/-- A scheduling-context write: new thread and reply-stack links have their edges. -/
theorem SendK.sc (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {q : ObjRef} {f : SchedContext → SchedContext}
    {x : Unit × State Z} (h : x ∈ ((updateSchedContext q f : SMonad Z Unit) σ).1)
    (htcb : ∀ s n, σ.kheap q = some (.schedContext s n) → ∀ t, (f s).scTcb = some t → s.scTcb = some t ∨
      (aag.objAbs q, Auth.schedBind, aag.objAbs t) ∈ aag.policy)
    (hrep : ∀ s n, σ.kheap q = some (.schedContext s n) → ∀ r ∈ (f s).scReplies, r ∈ s.scReplies ∨
      (aag.objAbs q, Auth.schedBind, aag.objAbs r) ∈ aag.policy)
    (hat : ∀ s n, σ.kheap q = some (.schedContext s n) → IntegrityAtomic aag aag.mayActivate {aag.subject}
      (aag.objAbs q) (some (.schedContext s n)) (some (.schedContext (f s) n)))
    (hyf : ∀ s n, σ.kheap q = some (.schedContext s n) → ∀ t, (f s).scYieldFrom = some t → s.scYieldFrom = some t ∨
      (aag.objAbs q, Auth.schedBind, aag.objAbs t) ∈ aag.policy := by
      intro s n _ t h; exact Or.inl (by first | exact h | simp_all)) :
    ∃ s n, σ.kheap q = some (.schedContext s n) ∧ SendK aag σ0 p B x.2 ∧
      x.2 = updHeap σ q (.schedContext (f s) n) := by
  obtain ⟨s, n, hk, e⟩ := updateSchedContext_mem h
  have ex : x.2 = updHeap σ q (.schedContext (f s) n) := by rw [e]
  refine ⟨s, n, hk, ?_, ex⟩
  rw [ex]
  have hqp : q ≠ p := by
    intro e'
    obtain ⟨t, ht⟩ := k.tcbp
    rw [← e', hk] at ht
    cases ht
  exact k.write hm hk trivial trivial (fun _ => rfl) rfl (k.pas.of_scLink hk (htcb s n hk) (hrep s n hk) (hyf s n hk))
    (fun e' => absurd e' hqp) (fun _ => hat s n hk)

theorem updHeap_ne {q q' : ObjRef} {ko : KernelObject} (h : q' ≠ q) : (updHeap σ q ko).kheap q' = σ.kheap q' := by
  simp only [updHeap, Function.update_of_ne h]

theorem updHeap_eq (q : ObjRef) (ko : KernelObject) : (updHeap σ q ko).kheap q = some ko := by
  simp [updHeap]

/-! ### Donation -/

/-- **`schedContextDonate`** of a held context from its holder `from_` to the thread `dst`; each of the two is the
deferred thread or the subject's. -/
theorem SendK.donate (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {sc from_ dst : ObjRef} {s : SchedContext}
    {n : Nat} (hsc : σ.kheap sc = some (.schedContext s n)) (hfrom : s.scTcb = some from_)
    (hatf : from_ ≠ p → ∀ t : Tcb, σ.kheap from_ = some (.tcb t) → IntegrityAtomic aag aag.mayActivate {aag.subject}
      (aag.objAbs from_) (some (.tcb t)) (some (.tcb { t with tcbSchedContext := none })))
    (hownt : dst ≠ p → aag.objAbs dst = aag.subject)
    (hbs : (aag.objAbs sc, .schedBind, aag.subject) ∈ aag.policy)
    (hbt : (aag.objAbs sc, .schedBind, aag.objAbs dst) ∈ aag.policy)
    {tf tt : Tcb} (htf0 : σ.kheap from_ = some (.tcb tf)) (htt : σ.kheap dst = some (.tcb tt)) (hne : from_ ≠ dst)
    {x : Unit × State Z} (h : x ∈ ((schedContextDonate sc dst : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧ x.2.kheap dst = some (.tcb { tt with tcbSchedContext := some sc }) ∧
      x.2.kheap from_ = some (.tcb { tf with tcbSchedContext := none }) := by
  unfold schedContextDonate at h
  obtain ⟨⟨fo, s0⟩, h1, h2⟩ := bind_mem h
  obtain ⟨s', n', hk', e⟩ := getScObjRef_mem h1
  have e1 : fo = s'.scTcb := (Prod.mk.inj e).1
  have e2 : s0 = σ := (Prod.mk.inj e).2
  rw [e2] at h2
  rw [hsc] at hk'
  cases hk'
  rw [hfrom] at e1
  obtain ⟨⟨u, s1⟩, h3, h4⟩ := bind_mem h2
  have hfs : from_ ≠ sc := by intro e; rw [e, hsc] at htf0; cases htf0
  have hts : dst ≠ sc := by intro e; rw [e, hsc] at htt; cases htt
  have mid : SendK aag σ0 p B s1 ∧ s1.kheap dst = some (.tcb tt) ∧
      s1.kheap from_ = some (.tcb { tf with tcbSchedContext := none }) ∧
      ∃ s2, s1.kheap sc = some (.schedContext s2 n) := by
    rcases when_memS h3 with ⟨_, h3⟩ | ⟨c, _⟩
    swap
    · exact absurd (by rw [e1]; simp) c
    obtain ⟨⟨f0, s3⟩, a1, b1⟩ := bind_mem h3
    rw [e1] at a1
    have a1' : (f0, s3) = (from_, σ) := a1
    have ef : f0 = from_ := (Prod.mk.inj a1').1
    have es3 : s3 = σ := (Prod.mk.inj a1').2
    rw [ef, es3] at b1
    obtain ⟨⟨u2, s4⟩, a2, b2⟩ := bind_mem b1
    have f4 := (inferInstance : IsFC (tcbSchedAction (Z := Z) tcbSchedDequeue from_)).fc _ _ a2
    obtain ⟨⟨u3, s5⟩, a3, b3⟩ := bind_mem b2
    have f5 := (inferInstance : IsFC (tcbReleaseRemove (Z := Z) from_)).fc _ _ a3
    obtain ⟨⟨u4, s6⟩, a4, b4⟩ := bind_mem b3
    have k5 := (k.fc hm f4).fc hm f5
    have kt : ∀ q t, σ.kheap q = some (.tcb t) → s5.kheap q = some (.tcb t) := fun q t hq =>
      f5.keep_obj (f4.keep_obj hq (fun _ _ e => by cases e)) (fun _ _ e => by cases e)
    obtain ⟨tf', htf', k6, e6⟩ := k5.setSc hm a4 (fun _ e => by cases e)
      (fun hq t ht => by
        rw [kt _ _ htf0] at ht
        cases ht
        exact hatf hq tf htf0)
    rw [kt _ _ htf0] at htf'
    cases htf'
    have f7 := (inferInstance : IsFC (testReschedule (Z := Z) from_)).fc _ _ b4
    refine ⟨k6.fc hm f7, ?_, ?_, ?_⟩
    · refine f7.keep_obj ?_ (fun _ _ e => by cases e)
      rw [show s6 = _ from e6, updHeap_ne (Ne.symm hne)]
      exact kt _ _ htt
    · refine f7.keep_obj ?_ (fun _ _ e => by cases e)
      rw [show s6 = _ from e6, updHeap_eq]
    · obtain ⟨y4, hy4, _⟩ := f4.keep_sc hsc
      obtain ⟨y5, hy5, _⟩ := f5.keep_sc hy4
      have : s6.kheap sc = some (.schedContext y5 n) := by
        rw [show s6 = _ from e6, updHeap_ne (Ne.symm hfs)]
        exact hy5
      exact (f7.keep_sc this).imp fun _ h => h.1
  obtain ⟨k1, htt1, htf1, s2, hsc1⟩ := mid
  obtain ⟨⟨u5, s7⟩, h5, h6⟩ := bind_mem h4
  obtain ⟨s3, n3, hk3, k7, e7⟩ := k1.sc hm h5
    (fun _ _ _ t ht => by
      have : dst = t := Option.some.inj ht
      exact Or.inr (this ▸ hbt))
    (fun _ _ _ r hr => Or.inl hr)
    (fun y m _ => IntegrityAtomic.scSubjectBound y m (some dst) y.scYieldFrom y.scReplies aag.subject rfl hbs (Or.inl rfl))
  have htt7 : s7.kheap dst = some (.tcb tt) := by
    rw [show s7 = _ from e7, updHeap_ne hts]
    exact htt1
  have htf7 : s7.kheap from_ = some (.tcb { tf with tcbSchedContext := none }) := by
    rw [show s7 = _ from e7, updHeap_ne hfs]
    exact htf1
  obtain ⟨tq, htq, k8, e8⟩ := k7.setSc hm h6 (fun c e => by cases e; exact hbt)
    (fun hq _ _ => IntegrityAtomic.lrefl _ _ (by rw [hownt hq]; rfl))
  rw [htt7] at htq
  cases htq
  refine ⟨k8, ?_, ?_⟩
  · rw [e8, updHeap_eq]
  · rw [e8, updHeap_ne hne]
    exact htf7

end

end Fl4ProofsA64.P4
