/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3 TCB, the arms that stop or start a thread** (`invokeTcb`, l4v
`invoke_tcb_reads_respects`): `suspend`, `resume`, `readRegisters` suspending the source, `writeRegisters` resuming the target, and
unbinding the notification.

Premises beyond a readable thread, all [S]: those of `suspend_rr` (`CxPre`, `SuspPreX`) and of `restart_rr` (`RestPreX`);
`writeRegisters` with resume additionally asks that the target is not the current thread and is not waiting on a reply (`NoReplyX`: the
`CxPre` shapes that carry `PasRefined` are not carried through the register writes). Unbinding needs nothing more. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfInvTcbRestartX
import Fl4Proofs.P4.ConfInvTcbRegsX
import Fl4Proofs.P4.ConfFinHelpX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- **`suspend`**. -/
theorem invokeTcb_suspend_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {tid : ObjRef} (ht : aag.canRead tid) (h : CxPre aag tid s) (h' : CxPre aag tid t) (y : SuspPreX tid s) (y' : SuspPreX tid t) :
    ERun aag l (invokeTcb (.suspend tid) : PMonad DetExt (List Data)) s t := by
  unfold invokeTcb
  exact liftE_rr (rr_bind (suspend_rr hI hA ht h h' y y') fun _ _ _ _ _ I A => pureRR I A _)

/-- **`resume`**. -/
theorem invokeTcb_resume_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {tid : ObjRef} (ht : aag.canRead tid) (h : RestPreX aag tid s) (h' : RestPreX aag tid t) :
    ERun aag l (invokeTcb (.resume tid) : PMonad DetExt (List Data)) s t := by
  unfold invokeTcb
  exact liftE_rr (rr_bind (restart_rr hI hA ht h h') fun _ _ _ _ _ I A => pureRR I A _)

/-- **`readRegisters`** suspending the source. -/
theorem readRegisters_susp_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {src : ObjRef} (hs : aag.canRead src) (n : Word) (a : ArchCopyRegisterSets) (h : CxPre aag src s) (h' : CxPre aag src t)
    (y : SuspPreX src s) (y' : SuspPreX src t) :
    ERun aag l (invokeTcb (.readRegisters src true n a) : PMonad DetExt (List Data)) s t := by
  unfold invokeTcb
  refine liftE_rr ?_
  refine rr_bind (xtcr_when hI hA fun _ => suspend_rr hI hA hs h h' y y') (fun _ s1 t1 _ _ I1 A1 => ?_)
  refine rr_bind (xtcr_gets I1 A1 I1.curThread) (fun _ s2 t2 _ _ I2 A2 => ?_)
  refine pureBind_rr ?_
  exact asUser_rr I2 A2 hs (UDet.mapM (fun r => UDet.getRegister r) _)

/-- The thread is not waiting on a reply (neither blocked on reply nor on a receive that holds a reply object). -/
def NoReplyX (t : ObjRef) (σ : State DetExt) : Prop :=
  ∀ x, σ.kheap t = some (.tcb x) → cxTag x.tcbState ≠ 2 ∧ cxTag x.tcbState ≠ 3

theorem xsr_archWr {aag : PASX L} {t : ObjRef} {σ τ : State DetExt} (h : RestPreX aag t σ) (n : NoReplyX t σ) (w : ArchWr t σ τ) :
    RestPreX aag t τ ∧ NoReplyX t τ := by
  have rs : RschPre aag σ → RschPre aag τ := fun r => r.archWr w
  obtain ⟨x, ar, hk, rfl⟩ := w
  obtain ⟨x0, h0, hb⟩ := h
  have ex : x0 = x := KernelObject.tcb.inj (Option.some.inj (h0.symm.trans hk))
  rw [ex] at hb
  have kt : (updHeap σ t (.tcb { x with tcbArch := ar })).kheap t = some (.tcb { x with tcbArch := ar }) := Function.update_self ..
  have ko : ∀ p, p ≠ t → (updHeap σ t (.tcb { x with tcbArch := ar })).kheap p = σ.kheap p := fun p e => Function.update_of_ne e _ _
  have nr : NoReplyX t (updHeap σ t (.tcb { x with tcbArch := ar })) := fun z hz => by
    rw [kt] at hz
    rw [← KernelObject.tcb.inj (Option.some.inj hz)]
    exact n x hk
  refine ⟨⟨_, kt, fun c => ?_⟩, nr⟩
  obtain ⟨cx, r, ok⟩ := hb c
  have cx' : CxPre aag t (updHeap σ t (.tcb { x with tcbArch := ar })) := by
    obtain ⟨z, hz, sh⟩ := cx.shape
    have ez : z = x := KernelObject.tcb.inj (Option.some.inj (hz.symm.trans hk))
    rw [ez] at sh
    rcases sh with ⟨⟨m, x1, y, k1, hs, kn, hm⟩, -⟩ | ⟨⟨e, x1, q, k1, hs, ke, hm⟩, -⟩ | ⟨-, c2⟩ | ⟨-, c3⟩ | c4
    · have e1 : x1 = x := KernelObject.tcb.inj (Option.some.inj (k1.symm.trans hk))
      rw [e1] at hs
      have ne : m ≠ t := fun c => by rw [c, hk] at kn; cases kn
      exact Or.inl ⟨m, _, y, kt, hs, (ko m ne).trans kn, hm⟩
    · have e1 : x1 = x := KernelObject.tcb.inj (Option.some.inj (k1.symm.trans hk))
      rw [e1] at hs
      have ne : e ≠ t := fun c => by rw [c, hk] at ke; cases ke
      exact Or.inr (Or.inl ⟨e, _, q, kt, hs, (ko e ne).trans ke, hm⟩)
    · exact absurd c2 (n x hk).1
    · exact absurd c3 (n x hk).2
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, kt, c4⟩)))
  refine ⟨cx', rs r, fun p e => ?_⟩
  obtain ⟨hp, cc, m, hsc, a1, a2, a3, a4, a5⟩ := ok p e
  have ne : p ≠ t := fun c => by rw [c, hk] at hsc; cases hsc
  exact ⟨hp, cc, m, (ko p ne).trans hsc, a1, a2, a3, a4, a5⟩

/-- **`writeRegisters`** resuming a target that is not the current thread. -/
theorem writeRegisters_resume_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {dest : ObjRef} (hd : aag.canRead dest) (values : List Word) (a : ArchCopyRegisterSets)
    (hne : dest ≠ s.curThread) (h : RestPreX aag dest s) (h' : RestPreX aag dest t) (n : NoReplyX dest s) (n' : NoReplyX dest t) :
    ERun aag l (invokeTcb (.writeRegisters dest true values a) : PMonad DetExt (List Data)) s t := by
  unfold invokeTcb
  refine liftE_rr ?_
  refine rr_bind (xtcr_gets hI hA hI.curThread) (fun self s1 t1 h1 g1 I1 A1 => ?_)
  obtain ⟨es, e1⟩ := Prod.mk.inj (show (self, s1) = (s.curThread, s) from h1)
  have f1 : t1 = t := (Prod.mk.inj (show (self, t1) = (t.curThread, t) from g1)).2
  rw [e1, f1] at I1 A1 ⊢
  refine rr_bind (xtcr_sanitise I1 A1 dest) (fun b s2 t2 h2 g2 I2 A2 => ?_)
  rw [xtcr_sanitise_state h2, xtcr_sanitise_state g2] at I2 A2 ⊢
  refine rr_bind (asUser_rr I2 A2 hd ?_) (fun _ s3 t3 h3 g3 I3 A3 => ?_)
  · exact UDet.bind (UDet.zipWithM (fun r v => UDet.setRegister r _) _ _) fun _ =>
      UDet.bind (UDet.getRegister _) fun _ => UDet.setRegister _ _
  have p3 := xsr_archWr h n (asUser_wr h3)
  have q3 := xsr_archWr h' n' (asUser_wr g3)
  have post : ERun aag l (archPostModifyRegisters self dest : SMonad DetExt Unit) s3 t3 :=
    xtcr_when I3 A3 (fun _ => asUser_rr I3 A3 hd (UDet.setRegister _ _))
  refine rr_bind post (fun _ s4 t4 h4 g4 I4 A4 => ?_)
  have step : ∀ (σ τ : State DetExt), ((), τ) ∈ ((archPostModifyRegisters self dest : SMonad DetExt Unit) σ).1 →
      RestPreX aag dest σ ∧ NoReplyX dest σ → RestPreX aag dest τ := fun σ τ hm p => by
    unfold archPostModifyRegisters NonDet.when at hm
    split_ifs at hm
    · exact (xsr_archWr p.1 p.2 (asUser_wr hm)).1
    · obtain rfl : τ = σ := (Prod.mk.inj (pure_mem hm)).2
      exact p.1
  refine rr_bind (xtcr_when I4 A4 fun _ => restart_rr I4 A4 hd (step _ _ h4 p3) (step _ _ g4 q3)) (fun _ s5 t5 _ _ I5 A5 => ?_)
  have off : ¬ dest = self := fun e => hne (e.trans es)
  refine rr_bind (xtcr_when I5 A5 fun c => absurd c off) (fun _ _ _ _ _ I6 A6 => ?_)
  exact pureRR I6 A6 _

/-- The unbind arm of `invokeTcb` (`unbindNotification_rr`, `ConfFinHelpX`). -/
theorem invokeTcb_unbindNtfn_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {tid : ObjRef} (ht : aag.canRead tid) :
    ERun aag l (invokeTcb (.notificationControl tid none) : PMonad DetExt (List Data)) s t := by
  unfold invokeTcb
  exact liftE_rr (rr_bind (unbindNotification_rr hI hA ht) fun _ _ _ _ _ I A => pureRR I A _)

end

end Fl4Proofs.P4
