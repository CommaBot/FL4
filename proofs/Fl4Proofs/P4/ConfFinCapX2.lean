/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, `finaliseCap`** (l4v `finalise_cap_reads_respects`; port of the A64
`ConfInvFinCap`): every cap, final or not. Premises: `X86HwP` for the architecture and FPU arms; `XfcPre` per run (readability and the
shapes along each arm, with their **[S]** facts) and `XirqPre` for a final IRQ handler cap (`FinalAgree`, `CdtLab`). No [J]/[W].
-/
import Fl4Proofs.P4.ConfFinHelpX
import Fl4Proofs.P4.ConfSuspendX
import Fl4Proofs.P4.ConfFinArchBX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- What the final thread arm needs along its steps. -/
def XutPre (aag : PASX L) (r : ObjRef) (σ : State DetExt) : Prop :=
  ∀ a ∈ ((unbindNotification r : SMonad DetExt Unit) σ).1, XufPre aag r a.2 ∧
    ∀ b ∈ ((unbindFromSc r : SMonad DetExt Unit) a.2).1, CxPre aag r b.2 ∧ SuspPreX r b.2

/-- What the final scheduling-context arm needs along its steps. -/
def XscPre (aag : PASX L) (sc : ObjRef) (σ : State DetExt) : Prop :=
  UnbPreX aag sc σ ∧ ∀ a ∈ ((schedContextUnbindAllTcbs sc : SMonad DetExt Unit) σ).1, UnbNtfnPreX aag sc a.2 ∧
    ∀ b ∈ ((schedContextUnbindNtfn sc : SMonad DetExt Unit) a.2).1, RPX aag sc b.2 ∧
      ∀ c ∈ ((schedContextUnbindReply sc : SMonad DetExt Unit) b.2).1, XyfPre aag sc c.2

/-- What one run needs of the cap being finalised. -/
def XfcPre (aag : PASX L) (σ : State DetExt) : Cap → Bool → Prop
  | .replyCap r rr, true => XffPre aag σ (.replyCap r rr)
  | .endpointCap r b g, true => XffPre aag σ (.endpointCap r b g)
  | .notificationCap r b g, true => XffPre aag σ (.notificationCap r b g)
  | .threadCap r, true => aag.canRead r ∧ XutPre aag r σ
  | .schedContextCap sc _, true => aag.canRead sc ∧ XscPre aag sc σ
  | .archObjectCap a, f => PasRefined aag σ ∧ RootAlignedA σ ∧ VsAligned σ ∧ FinArchPre aag a f
  | _, _ => True

/-- What a final IRQ handler cap needs of the two runs (`deletingIrqHandler_rr`). -/
def XirqPre (aag : PASX L) (s t : State DetExt) (irq : Irq) : Prop :=
  SubjectReads aag.policy aag.subject (aag.irqAbs irq) ∧ PasRefined aag s ∧ CdtLab aag s ∧ CdtLab aag t ∧ FinalAgree aag s t ∧
    ∀ cap, capsOfState s (s.interruptIrqNode irq, []) = some cap → isFinalCap' cap s → XffPre aag s cap ∧ XffPre aag t cap

/-- The final thread arm. -/
theorem xfc_thread_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {r : ObjRef} (hr : aag.canRead r) (ps : XutPre aag r s) (pt : XutPre aag r t)
    {v : Cap × Cap} :
    ERun aag l (do
      NonDet.when (true = true) (unbindNotification r)
      NonDet.when (true = true) (unbindFromSc r)
      NonDet.when (true = true) (suspend r)
      NonDet.when (true = true) (prepareThreadDelete r)
      pure v : SMonad DetExt (Cap × Cap)) s t := by
  intro x hx y hy
  simp only [NonDet.when, if_true] at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨a', ha', hy1⟩ := bind_mem hy
  have W1 := (unbindNotification_rr hI hA hr a ha a' ha').2
  obtain ⟨u1, k1⟩ := ps a ha
  obtain ⟨u1', k1'⟩ := pt a' ha'
  obtain ⟨b, hb, hx2⟩ := bind_mem hx1
  obtain ⟨b', hb', hy2⟩ := bind_mem hy1
  have W2 := (unbindFromSc_rr W1.1 W1.2 hr u1 u1' b hb b' hb').2
  obtain ⟨c1, s1⟩ := k1 b hb
  obtain ⟨c1', s1'⟩ := k1' b' hb'
  obtain ⟨c, hc, hx3⟩ := bind_mem hx2
  obtain ⟨c', hc', hy3⟩ := bind_mem hy2
  have W3 := (suspend_rr W2.1 W2.2 hr c1 c1' s1 s1' c hc c' hc').2
  obtain ⟨d, hd, hx4⟩ := bind_mem hx3
  obtain ⟨d', hd', hy4⟩ := bind_mem hy3
  have W4 := (fpuRelease_rr W3.1 W3.2 hr d hd d' hd').2
  rw [pure_mem hx4, pure_mem hy4]
  exact ⟨rfl, W4⟩

/-- The final scheduling-context arm. -/
theorem xfc_sc_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {sc : ObjRef} (hr : aag.canRead sc) (ps : XscPre aag sc s) (pt : XscPre aag sc t)
    {v : Cap × Cap} :
    ERun aag l (do
      NonDet.when (true = true) (schedContextUnbindAllTcbs sc)
      NonDet.when (true = true) (schedContextUnbindNtfn sc)
      NonDet.when (true = true) (schedContextUnbindReply sc)
      NonDet.when (true = true) (schedContextUnbindYieldFrom sc)
      NonDet.when (true = true) (schedContextSetInactive sc)
      pure v : SMonad DetExt (Cap × Cap)) s t := by
  intro x hx y hy
  simp only [NonDet.when, if_true] at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨a', ha', hy1⟩ := bind_mem hy
  have W1 := schedContextUnbindAllTcbs_rrX aag l hI hA hr ps.1 pt.1 ha ha'
  obtain ⟨n1, k1⟩ := ps.2 a ha
  obtain ⟨n1', k1'⟩ := pt.2 a' ha'
  obtain ⟨b, hb, hx2⟩ := bind_mem hx1
  obtain ⟨b', hb', hy2⟩ := bind_mem hy1
  have W2 := schedContextUnbindNtfn_rrX aag l W1.1 W1.2 hr n1 n1' hb hb'
  obtain ⟨r1, k2⟩ := k1 b hb
  obtain ⟨r1', k2'⟩ := k1' b' hb'
  obtain ⟨c, hc, hx3⟩ := bind_mem hx2
  obtain ⟨c', hc', hy3⟩ := bind_mem hy2
  have W3 := schedContextUnbindReply_rrX aag l W2.1 W2.2 hr r1 r1' hc hc'
  obtain ⟨d, hd, hx4⟩ := bind_mem hx3
  obtain ⟨d', hd', hy4⟩ := bind_mem hy3
  have W4 := (schedContextUnbindYieldFrom_rr W3.1 W3.2 hr (k2 c hc) (k2' c' hc') d hd d' hd').2
  obtain ⟨e, he, hx5⟩ := bind_mem hx4
  obtain ⟨e', he', hy5⟩ := bind_mem hy4
  have W5 := (schedContextSetInactive_rr W4.1 W4.2 e he e' he').2
  rw [pure_mem hx5, pure_mem hy5]
  exact ⟨rfl, W5⟩

/-- A step whose value is replaced by a constant. -/
theorem xfc_lift {α β : Type} {aag : PASX L} {l : L} {s t : State DetExt} {m : SMonad DetExt α} (v : β)
    (h : ∀ a ∈ (m s).1, ∀ b ∈ (m t).1, ReadsEquivX aag a.2 b.2 ∧ AffectsEquivX aag l a.2 b.2) :
    ERun aag l (NonDet.liftM (fun _ => v) m) s t := by
  intro x hx y hy
  unfold NonDet.liftM at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  rw [pure_mem hx1, pure_mem hy1]
  exact ⟨rfl, h a ha b hb⟩

/-- **`finalise_cap_reads_respects`**. -/
theorem finaliseCap_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (cap : Cap) (final : Bool) (ps : XfcPre aag s cap final) (pt : XfcPre aag t cap final)
    (hirq : ∀ irq, cap = .irqHandlerCap irq → final = true → XirqPre aag s t irq) :
    ERun aag l (finaliseCap cap final : SMonad DetExt (Cap × Cap)) s t := by
  have skip : ∀ v : Cap × Cap, ERun aag l (pure v : SMonad DetExt (Cap × Cap)) s t := fun v => pureRR hI hA v
  have quiet : ∀ c : Cap, canFastFinalise c = true → (final = true → XffPre aag s c ∧ XffPre aag t c) →
      ERun aag l (NonDet.liftM (fun _ => (Cap.nullCap, Cap.nullCap)) (fastFinalise c final) : SMonad DetExt (Cap × Cap)) s t := by
    intro c _ h
    refine xfc_lift _ fun a ha b hb => ?_
    cases final with
    | false =>
      rw [fastFinalise_false ha, fastFinalise_false hb]; exact ⟨hI, hA⟩
    | true => exact fastFinalise_rr hI hA (h rfl).1 (h rfl).2 ha hb
  cases cap with
  | replyCap r rr =>
    exact quiet (.replyCap r rr) rfl fun hf => by subst hf; exact ⟨ps, pt⟩
  | endpointCap r b g =>
    exact quiet (.endpointCap r b g) rfl fun hf => by subst hf; exact ⟨ps, pt⟩
  | notificationCap r b g =>
    exact quiet (.notificationCap r b g) rfl fun hf => by subst hf; exact ⟨ps, pt⟩
  | threadCap r =>
    cases final with
    | false =>
      intro x hx y hy
      simp only [finaliseCap, NonDet.when, Bool.false_eq_true, if_false] at hx hy
      erw [nd_pure_bind', nd_pure_bind', nd_pure_bind', nd_pure_bind'] at hx hy
      exact skip _ x hx y hy
    | true => exact xfc_thread_rr hI hA ps.1 ps.2 pt.2
  | schedContextCap sc n =>
    cases final with
    | false =>
      intro x hx y hy
      simp only [finaliseCap, NonDet.when, Bool.false_eq_true, if_false] at hx hy
      erw [nd_pure_bind', nd_pure_bind', nd_pure_bind', nd_pure_bind', nd_pure_bind'] at hx hy
      exact skip _ x hx y hy
    | true => exact xfc_sc_rr hI hA ps.1 ps.2 pt.2
  | zombie r b n =>
    cases final with
    | false =>
      intro x hx
      simp only [finaliseCap] at hx
      obtain ⟨a, ha, -⟩ := bind_mem hx
      exact absurd ha.1 Bool.false_ne_true
    | true =>
      intro x hx y hy
      simp only [finaliseCap] at hx hy
      obtain ⟨a, ha, hx1⟩ := bind_mem hx
      obtain ⟨b, hb, hy1⟩ := bind_mem hy
      rw [pure_mem hx1, pure_mem hy1, show a = ((), s) from ha.2, show b = ((), t) from hb.2]
      exact ⟨rfl, hI, hA⟩
  | irqHandlerCap irq =>
    cases final with
    | false => exact skip _
    | true =>
      obtain ⟨hr, hp, cs, ct, hfin, hP⟩ := hirq irq rfl rfl
      intro x hx y hy
      simp only [finaliseCap, if_true] at hx hy
      obtain ⟨a, ha, hx1⟩ := bind_mem hx
      obtain ⟨b, hb, hy1⟩ := bind_mem hy
      have W := (deletingIrqHandler_rr hI hA hr hp cs ct hfin hP a ha b hb).2
      rw [pure_mem hx1, pure_mem hy1]
      exact ⟨rfl, W⟩
  | archObjectCap a => exact archFinaliseCap_rr ps.1 ps.2.1 ps.2.2.1 hI hA a final ps.2.2.2
  | _ => exact skip _

end

end Fl4Proofs.P4
