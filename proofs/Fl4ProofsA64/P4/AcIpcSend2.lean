/-
P4 (DESIGN.md §9), S3a-β2, AArch64: **`SendK2`, the send state with two deferred threads** (`p` against the entry state `σ0`, `q`
against the state `σb` at the start of the delivery), as `SendK` with one. The primitive writes of the delivery:
the deferred threads' own TCB writes, an endpoint write on behalf of a thread the subject may reply to (`epVia`), a
Reply-object write, the charge frames and the message transfer into `q`'s registers and buffer.

No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcHold2
import Fl4ProofsA64.P4.AcIpcTmo

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ0 σb σ σ' : State Z} {p q : ObjRef} {B : Set ObjRef}

structure SendK2 (aag : PASA L) (σ0 σb : State Z) (p q : ObjRef) (B : Set ObjRef) (σ : State Z) : Prop where
  pas : PasRefined aag σ
  hold : HoldBut2 aag σ0 σb p q σ
  mem : ∀ a, a ∉ B → σ.machineState.underlyingMemory a = σ0.machineState.underlyingMemory a
  caps : capsOfState σ = capsOfState σ0
  tcbp : ∃ t, σ.kheap p = some (.tcb t)
  tcbq : ∃ t, σ.kheap q = some (.tcb t)
  ne : p ≠ q
  cn : ∀ r n cs, σ0.kheap r = some (.cnode n cs) ↔ σ.kheap r = some (.cnode n cs)

/-- The start of the delivery: `q` is a thread of `σb`, other than `p`. -/
theorem SendK2.base (k : SendK aag σ0 p B σb) {t : Tcb} (ht : σb.kheap q = some (.tcb t)) (hpq : p ≠ q) :
    SendK2 aag σ0 σb p q B σb where
  pas := k.pas
  hold := HoldBut2.base k.hold q
  mem := k.mem
  caps := k.caps
  tcbp := k.tcbp
  tcbq := ⟨t, ht⟩
  ne := hpq
  cn := k.cn

theorem SendK2.fc (hm : aag.mayEditReadyQueues) (k : SendK2 aag σ0 σb p q B σ) (f : FrameC σ σ') :
    SendK2 aag σ0 σb p q B σ' where
  pas := PasRefined.of_frameC k.pas f
  hold := k.hold.frameC hm f
  mem a ha := by rw [f.machine.mem]; exact k.mem a ha
  caps := (capsOfState_frameC f).trans k.caps
  tcbp := by
    obtain ⟨t, h⟩ := k.tcbp
    exact ⟨t, f.keep_obj h (fun _ _ e => by cases e)⟩
  tcbq := by
    obtain ⟨t, h⟩ := k.tcbq
    exact ⟨t, f.keep_obj h (fun _ _ e => by cases e)⟩
  ne := k.ne
  cn r n cs := (k.cn r n cs).trans (f.cnode r n cs)

/-- The message transfer into the second deferred thread. -/
theorem SendK2.xferQ (hm : aag.mayEditReadyQueues) (k : SendK2 aag σ0 σb p q B σ) {Bq : Set ObjRef} (hB : Bq ⊆ B)
    (x : XferA q Bq σ σ') : SendK2 aag σ0 σb p q B σ' where
  pas := x.pas k.pas
  hold := k.hold.xferQ hm x
  mem a ha := (x.mem a (fun hb => ha (hB hb))).trans (k.mem a ha)
  caps := by
    rcases x.heap with e | ⟨t, regs, h, e⟩
    · funext ptr
      refine Eq.trans ?_ (congrFun k.caps ptr)
      unfold capsOfState
      rw [e]
    · exact (capsOfState_update_same (σ' := σ') h e rfl).trans k.caps
  tcbp := by
    obtain ⟨tp, htp⟩ := k.tcbp
    rcases x.heap with e | ⟨t, regs, h, e⟩
    · rw [e]; exact ⟨tp, htp⟩
    · exact ⟨tp, by rw [e, Function.update_of_ne k.ne]; exact htp⟩
  tcbq := by
    rcases x.heap with e | ⟨t, regs, h, e⟩
    · rw [e]; exact k.tcbq
    · exact ⟨{ t with tcbArch := setRegs t.tcbArch regs }, by rw [e, Function.update_self]⟩
  ne := k.ne
  cn r n cs := (k.cn r n cs).trans (x.cnode r n cs)

/-- One non-arch object write: a deferred thread's (a thread), or another object with a rule from its current value. -/
theorem SendK2.write (hm : aag.mayEditReadyQueues) (k : SendK2 aag σ0 σb p q B σ) {r : ObjRef} {old new : KernelObject}
    (hold : σ.kheap r = some old) (ho : NonArchObj old) (hn : NonArchObj new)
    (hfpu : ∀ hw, objFpu hw old = objFpu hw new) (hc : capOf new = capOf old)
    (hpas : PasRefined aag (updHeap σ r new)) (hp : r = p → ∃ t, new = .tcb t) (hq : r = q → ∃ t, new = .tcb t)
    (hat : r ≠ p → r ≠ q → IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs r) (some old) (some new))
    (hcn : (∀ n cs, old ≠ .cnode n cs) ∧ (∀ n cs, new ≠ .cnode n cs) := by
      exact ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩) :
    SendK2 aag σ0 σb p q B (updHeap σ r new) where
  pas := hpas
  hold := by
    by_cases h1 : r = p
    · subst h1; exact k.hold.self_p k.ne new
    · by_cases h2 : r = q
      · subst h2; exact k.hold.self_q new
      · exact k.hold.other hm h1 h2 hold ho hn hfpu (k.hold.chain h1 h2 hold (hat h1 h2))
  mem := k.mem
  caps := (capsOfState_update_same (σ' := updHeap σ r new) hold rfl hc).trans k.caps
  tcbp := by
    by_cases h : r = p
    · obtain ⟨t, e⟩ := hp h
      exact ⟨t, by rw [h]; simp [updHeap, e]⟩
    · obtain ⟨t, ht⟩ := k.tcbp
      exact ⟨t, by simp only [updHeap, Function.update_of_ne (Ne.symm h)]; exact ht⟩
  tcbq := by
    by_cases h : r = q
    · obtain ⟨t, e⟩ := hq h
      exact ⟨t, by rw [h]; simp [updHeap, e]⟩
    · obtain ⟨t, ht⟩ := k.tcbq
      exact ⟨t, by simp only [updHeap, Function.update_of_ne (Ne.symm h)]; exact ht⟩
  ne := k.ne
  cn r' n cs := by
    refine (k.cn r' n cs).trans ?_
    by_cases h : r' = r
    · rw [h, hold]
      simp only [updHeap, Function.update_self, Option.some.injEq]
      exact ⟨fun e => absurd e (hcn.1 _ _), fun e => absurd e (hcn.2 _ _)⟩
    · simp only [updHeap, Function.update_of_ne h]

/-- `setThreadState` of a deferred thread to a state that confers no authority. -/
theorem SendK2.setState (hm : aag.mayEditReadyQueues) (k : SendK2 aag σ0 σb p q B σ) {r : ObjRef}
    (hr : r = p ∨ r = q) {st : ThreadState} (hst : tcbStToAuth st = ∅) {x : Unit × State Z}
    (h : x ∈ ((setThreadState r st : SMonad Z Unit) σ).1) :
    ∃ t, σ.kheap r = some (.tcb t) ∧ SendK2 aag σ0 σb p q B x.2 ∧
      x.2.kheap r = some (.tcb { t with tcbState := st }) ∧
      ∀ r' ko, (∀ a b, ko ≠ .schedContext a b) → r' ≠ r → σ.kheap r' = some ko → x.2.kheap r' = some ko := by
  unfold setThreadState at h
  obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨t, hk, e⟩ := threadSet_memT h1
  have es : s1 = updHeap σ r (.tcb { t with tcbState := st }) := (Prod.mk.inj e).2
  subst es
  have f := (inferInstance : IsFC (setThreadStateAct (Z := Z) r)).fc _ x h2
  have hw : SendK2 aag σ0 σb p q B (updHeap σ r (.tcb { t with tcbState := st })) := by
    refine k.write hm hk trivial trivial (fun _ => rfl) rfl ?_ (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩)
      (fun h1 h2 => absurd hr (by rintro (e | e) <;> [exact h1 e; exact h2 e]))
    exact PasRefined.of_tcbLink (p := r) (t := t) (t' := { t with tcbState := st }) k.pas hk rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (fun sc h => Or.inl h) (fun y hy => by simp [hst] at hy)
      (fun ep r' pl e => by
        have : (ep, Auth.receive) ∈ tcbStToAuth st := by
          have e' : st = .blockedOnReceive ep (some r') pl := e
          rw [e']; exact Or.inl rfl
        simp [hst] at this)
  exact ⟨t, hk, hw.fc hm f, f.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e),
    fun r' ko hn hne hko => f.keep_obj (by rw [updHeap_ne hne]; exact hko) hn⟩

/-- Recording a fault in the first deferred thread. -/
theorem SendK2.setFault (hm : aag.mayEditReadyQueues) (k : SendK2 aag σ0 σb p q B σ) {ex : Fault} {t : Tcb}
    (ht : σ.kheap p = some (.tcb t))
    {x : Unit × State Z} (h : x ∈ ((threadSet (fun tcb => { tcb with tcbFault := some ex }) p : SMonad Z Unit) σ).1) :
    SendK2 aag σ0 σb p q B x.2 ∧ x.2.kheap p = some (.tcb { t with tcbFault := some ex }) ∧
      ∀ r, r ≠ p → x.2.kheap r = σ.kheap r := by
  obtain ⟨t', hk, e⟩ := threadSet_memT h
  rw [ht] at hk
  cases hk
  have es : x.2 = updHeap σ p (.tcb { t with tcbFault := some ex }) := (Prod.mk.inj e).2
  rw [es]
  refine ⟨?_, updHeap_eq _ _, fun r hr => updHeap_ne hr⟩
  refine k.write hm ht trivial trivial (fun _ => rfl) rfl ?_ (fun _ => ⟨_, rfl⟩) (fun e => absurd e k.ne)
    (fun hq _ => absurd rfl hq)
  exact PasRefined.of_tcbLink (p := p) (t := t) (t' := { t with tcbFault := some ex }) k.pas ht rfl rfl rfl rfl
    rfl rfl rfl rfl rfl (fun sc h => Or.inl h) (fun y hy => Or.inl hy) (fun _ _ _ _ => Or.inl rfl)

/-- A Reply-object write (`replyUnlinkRecvVia`, `replyLinkVia`). -/
theorem SendK2.reply (hm : aag.mayEditReadyQueues) (k : SendK2 aag σ0 σb p q B σ)
    (u : (Option ObjRef → Option ObjRef) → Reply → Reply) {r : ObjRef} {new : Option ObjRef} {x : Unit × State Z}
    (h : x ∈ ((setReplyObjRef u r new : SMonad Z Unit) σ).1)
    (hlink : ∀ ro, σ.kheap r = some (.reply ro) → ∀ t, (u (fun _ => new) ro).replyTcb = some t →
      ro.replyTcb = some t ∨ ReplyLinkOk aag r t (capsOfState σ0))
    (hat : ∀ ro, σ.kheap r = some (.reply ro) → IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs r)
      (some (.reply ro)) (some (.reply (u (fun _ => new) ro)))) :
    ∃ ro, σ.kheap r = some (.reply ro) ∧ SendK2 aag σ0 σb p q B x.2 ∧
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
  have hrq : r ≠ q := by
    intro e'
    obtain ⟨t, ht⟩ := k.tcbq
    rw [← e', hk] at ht
    cases ht
  refine k.write hm hk trivial trivial (fun _ => rfl) rfl ?_ (fun e' => absurd e' hrp) (fun e' => absurd e' hrq)
    (fun _ _ => hat ro hk)
  refine PasRefined.of_replyUpdate (p := r) (ro := ro) k.pas hk rfl rfl rfl rfl (fun t ht => ?_)
  rcases hlink ro hk t ht with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1.edge, fun ptr rr a hc ha => h1 ptr rr a (by rwa [k.caps] at hc) ha⟩

/-- Dequeuing a receiver on behalf of a thread `tl` the subject may reply to (`epVia`). -/
theorem SendK2.epDequeueVia (hm : aag.mayEditReadyQueues) (k : SendK2 aag σ0 σb p q B σ) {t ep : ObjRef} {tl : L}
    (hrep : aag.hasAuthToLabel {aag.subject} .reply tl) (hres : (tl, .reset, aag.objAbs ep) ∈ aag.policy)
    {x : Unit × State Z} (h : x ∈ ((tcbEpDequeue t ep : SMonad Z Unit) σ).1) :
    SendK2 aag σ0 σb p q B x.2 ∧ ∀ r ko, (∀ e, ko ≠ .endpoint e) → σ.kheap r = some ko → x.2.kheap r = some ko := by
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
  obtain ⟨old, hold, ex⟩ := setSimpleKo_val KernelObject.endpoint h10
  have ex2 : x.2 = updHeap σ ep (.endpoint new) := by rw [ex]
  have hep : ep ≠ p := by
    intro e
    obtain ⟨t', ht'⟩ := k.tcbp
    rw [← e, hold] at ht'
    cases ht'
  have hepq : ep ≠ q := by
    intro e
    obtain ⟨t', ht'⟩ := k.tcbq
    rw [← e, hold] at ht'
    cases ht'
  refine ⟨?_, fun r ko hn hq => ?_⟩
  · rw [ex2]
    exact k.write hm hold trivial trivial (fun _ => rfl) rfl (PasRefined.of_epWrite k.pas hold)
      (fun e => absurd e hep) (fun e => absurd e hepq)
      (fun _ _ => IntegrityAtomic.epVia old new tl hrep hres)
  · have hne : r ≠ ep := by
      intro e
      rw [e, hold] at hq
      cases hq
      exact hn _ rfl
    rw [ex2, updHeap_ne hne]
    exact hq

end

end Fl4ProofsA64.P4
