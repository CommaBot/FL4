/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, `invokeTcb (threadControlCaps …)`** and `threadControlSched` with a new fault handler
(l4v `invoke_tcb_reads_respects`; the A64 `ConfInvTcbCapsTop`). The five stages are `installTcbCap` of the TCB's CSlots 3, 4, 0, 1 and
`installTcbFrameCap`; `XtcapCapsPre` asks each stage's premises of the states the earlier stages reach.
Premises: `RdCtxX` (**[W]**/**[P]**) with `X86HwP`; **[S]** `XtcapCapsPre` / the sched arm's premises after the install. No [J].
-/
import Fl4Proofs.P4.ConfTcbFrameInstallX
import Fl4Proofs.P4.ConfInvTcbSchedX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- `Q` of every pair of states the stage `m` reaches from `s` and `t`. -/
def XtcapNext (aag : PASX L) (l : L) (m : PMonad DetExt Unit) (Q : State DetExt → State DetExt → Prop) (s t : State DetExt) : Prop :=
  ∀ s' t', (Except.ok (), s') ∈ (m s).1 → (Except.ok (), t') ∈ (m t).1 → ReadsEquivX aag s' t' → AffectsEquivX aag l s' t' → Q s' t'

/-- The premise chain of `threadControlCaps`. -/
def XtcapCapsPre (aag : PASX L) (l : L) (K : State DetExt → Prop) (target : ObjRef) (slot : CslotPtr)
    (fh th cr vr : Option (Cap × CslotPtr)) (buffer : Option (VSpaceRef × Option (Cap × CslotPtr))) (s t : State DetExt) : Prop :=
  XtcapPre aag l K s t target 3 fh ∧ XtcapNext aag l (installTcbCap target slot 3 fh) (fun s1 t1 =>
    XtcapPre aag l K s1 t1 target 4 th ∧ XtcapNext aag l (installTcbCap target slot 4 th) (fun s2 t2 =>
      XtcapPre aag l K s2 t2 target 0 cr ∧ XtcapNext aag l (installTcbCap target slot 0 cr) (fun s3 t3 =>
        XtcapPre aag l K s3 t3 target 1 vr ∧ XtcapNext aag l (installTcbCap target slot 1 vr) (fun s4 t4 =>
          XtcapFPre aag l K s4 t4 target slot buffer) s3 t3) s2 t2) s1 t1) s t

/-- **`invoke_tcb_reads_respects`, `ThreadControlCaps`.** -/
theorem invokeTcb_caps_rr [X86HwP] {aag : PASX L} {l : L} {K : State DetExt → Prop} (ctx : RdCtxX aag K) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {target : ObjRef} {slot : CslotPtr}
    {fh th cr vr : Option (Cap × CslotPtr)} {buffer : Option (VSpaceRef × Option (Cap × CslotPtr))}
    (h : XtcapCapsPre aag l K target slot fh th cr vr buffer s t) (hslot : aag.canRead slot.1) (htgt : aag.canRead target) :
    ERun aag l (invokeTcb (.threadControlCaps target slot fh th cr vr buffer) : PMonad DetExt (List Data)) s t := by
  obtain ⟨p1, k1⟩ := h
  unfold invokeTcb
  refine err_bind (fun a ha b hb => installTcbCap_rr ctx hI hA p1 hslot htgt ha hb) (fun _ s1 t1 h1 g1 I1 A1 => ?_)
  obtain ⟨p2, k2⟩ := k1 s1 t1 h1 g1 I1 A1
  refine err_bind (fun a ha b hb => installTcbCap_rr ctx I1 A1 p2 hslot htgt ha hb) (fun _ s2 t2 h2 g2 I2 A2 => ?_)
  obtain ⟨p3, k3⟩ := k2 s2 t2 h2 g2 I2 A2
  refine err_bind (fun a ha b hb => installTcbCap_rr ctx I2 A2 p3 hslot htgt ha hb) (fun _ s3 t3 h3 g3 I3 A3 => ?_)
  obtain ⟨p4, k4⟩ := k3 s3 t3 h3 g3 I3 A3
  refine err_bind (fun a ha b hb => installTcbCap_rr ctx I3 A3 p4 hslot htgt ha hb) (fun _ s4 t4 h4 g4 I4 A4 => ?_)
  have p5 := k4 s4 t4 h4 g4 I4 A4
  refine err_bind (fun a ha b hb => installTcbFrameCap_rr ctx I4 A4 p5 hslot htgt ha hb) (fun _ s5 t5 _ _ I5 A5 => ?_)
  intro a ha b hb
  rw [returnOkE_mem ha, returnOkE_mem hb]
  exact ⟨rfl, I5, A5⟩

/-- The premises of the sched arm without a fault handler (`invokeTcb_sched_rr`), at the states it starts from. -/
def XtcapSchedArm (aag : PASX L) (tid : ObjRef) (prio : Option (Word8 × ObjRef)) (sc : Option (Option ObjRef))
    (s t : State DetExt) : Prop :=
  (∃ x, s.kheap tid = some (.tcb x) ∧ aag.objAbs tid ∈ aag.domainAbs x.tcbDomain ∧
      (prio ≠ none → runnable x.tcbState ∧ RschPre aag s)) ∧
    (prio ≠ none → sc ≠ none → ∀ p, s.schedulerAction ≠ .switchThread p) ∧ ScArmPreX aag tid sc s ∧ ScArmPreX aag tid sc t

/-- **`invoke_tcb_reads_respects`, `ThreadControlSched`** with or without a new fault handler. -/
theorem invokeTcb_sched_all_rr [X86HwP] {aag : PASX L} {l : L} {K : State DetExt → Prop} (ctx : RdCtxX aag K)
    {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {tid : ObjRef} (htgt : aag.canRead tid)
    {slot : CslotPtr} (hslot : aag.canRead slot.1) {fh : Option (Cap × CslotPtr)} {mcp prio : Option (Word8 × ObjRef)}
    {sc : Option (Option ObjRef)} (h : XtcapPre aag l K s t tid 3 fh)
    (k : XtcapNext aag l (installTcbCap tid slot 3 fh) (XtcapSchedArm aag tid prio sc) s t) :
    ERun aag l (invokeTcb (.threadControlSched tid slot fh mcp prio sc) : PMonad DetExt (List Data)) s t := by
  unfold invokeTcb
  refine err_bind (fun a ha b hb => installTcbCap_rr ctx hI hA h hslot htgt ha hb) (fun _ s1 t1 h1 g1 I1 A1 => ?_)
  obtain ⟨⟨x, hk, hm, hpr⟩, hq, hs, ht⟩ := k s1 t1 h1 g1 I1 A1
  have R := invokeTcb_sched_rr I1 A1 htgt hk hm slot mcp prio sc hpr hq hs ht
  intro a ha b hb
  have lift : ∀ (σ : State DetExt) (m : Unit → PMonad DetExt (List Data)) (y : Except Unit (List Data) × State DetExt),
      y ∈ ((m ()) σ).1 → y ∈ ((installTcbCap tid slot 3 none >>= m : PMonad DetExt (List Data)) σ).1 :=
    fun σ m y hy => ⟨(Except.ok (), σ), Set.mem_singleton _, hy⟩
  unfold invokeTcb at R
  exact R a (lift s1 _ a ha) b (lift t1 _ b hb)

end

end Fl4Proofs.P4
