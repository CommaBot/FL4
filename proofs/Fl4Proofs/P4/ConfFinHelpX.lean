/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, the parts the thread, scheduling-context and IRQ arms of `finaliseCap` need**
(l4v `unbind_notification`, `unbind_from_sc`, `sched_context_unbind_yield_from`, `sched_context_set_inactive`,
`deleting_irq_handler` `_reads_respects`). Premises: readability of the objects followed, the shapes (`XyfPre`, `XufPre`), and for
`completeYieldTo` E2b's `YfPreX` (**[S]** the yielder has no IPC buffer). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfFinCapX1
import Fl4Proofs.P4.ConfInvScYieldX3
import Fl4Proofs.P4.ConfInvScUnbindX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- **`sched_context_set_inactive_reads_respects`**. -/
theorem schedContextSetInactive_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {p : ObjRef} :
    ERun aag l (schedContextSetInactive p : SMonad DetExt Unit) s t := by
  intro x hx y hy
  refine ⟨Subsingleton.elim _ _, ?_⟩
  unfold schedContextSetInactive at hx hy
  obtain ⟨a1, ha1, x1⟩ := bind_mem hx
  obtain ⟨b1, hb1, y1⟩ := bind_mem hy
  have W1 := xfx_sc_rr hI hA ha1 hb1
  obtain ⟨a2, ha2, x2⟩ := bind_mem x1
  obtain ⟨b2, hb2, y2⟩ := bind_mem y1
  have W2 := xfx_sc_rr W1.1 W1.2 ha2 hb2
  obtain ⟨a3, ha3, x3⟩ := bind_mem x2
  obtain ⟨b3, hb3, y3⟩ := bind_mem y2
  have W3 := xfx_sc_rr W2.1 W2.2 ha3 hb3
  exact xfx_sc_rr W3.1 W3.2 x3 y3

/-- The pending yield of a context, if any: a readable yielder in `completeYieldTo`'s shape. -/
def XyfPre (aag : PASX L) (sc : ObjRef) (σ : State DetExt) : Prop :=
  ∃ c m, σ.kheap sc = some (.schedContext c m) ∧ ∀ yf, c.scYieldFrom = some yf → aag.canRead yf ∧ YfPreX sc yf σ

/-- **`sched_context_unbind_yield_from_reads_respects`**. -/
theorem schedContextUnbindYieldFrom_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {sc : ObjRef} (hsr : aag.canRead sc) (ps : XyfPre aag sc s) (pt : XyfPre aag sc t) :
    ERun aag l (schedContextUnbindYieldFrom sc : SMonad DetExt Unit) s t := by
  intro x hx y hy
  refine ⟨Subsingleton.elim _ _, ?_⟩
  obtain ⟨c, m, hs, ys⟩ := ps
  obtain ⟨c', m', ht, yt⟩ := pt
  have e := xix_kheap_eq hI hA (Or.inl hsr)
  rw [hs, ht] at e
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  unfold schedContextUnbindYieldFrom at hx hy
  rw [nd_bind_one (xsc_getScG hs)] at hx
  rw [nd_bind_one (xsc_getScG ht)] at hy
  cases hyf : c.scYieldFrom with
  | none =>
    rw [hyf] at hx hy
    rw [pure_mem hx, pure_mem hy]; exact ⟨hI, hA⟩
  | some yf =>
    rw [hyf] at hx hy
    obtain ⟨hyr, ps⟩ := ys yf hyf
    exact completeYieldTo_rr aag l hI hA hsr hyr ps (yt yf hyf).2 hx hy

/-- **`unbind_notification_reads_respects`** of a readable thread. -/
theorem unbindNotification_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {tp : ObjRef} (htr : aag.canRead tp) :
    ERun aag l (unbindNotification tp : SMonad DetExt Unit) s t := by
  intro x hx y hy
  refine ⟨Subsingleton.elim _ _, ?_⟩
  unfold unbindNotification at hx hy
  obtain ⟨⟨o, a⟩, ha, hx1⟩ := bind_mem hx
  obtain ⟨⟨o', b⟩, hb, hy1⟩ := bind_mem hy
  obtain ⟨xs, ks, ea⟩ := threadGet_memZ ha
  obtain ⟨xt, kt, eb⟩ := threadGet_memZ hb
  obtain rfl := cx_tcb_same hI hA htr ks kt
  simp only [Prod.mk.injEq] at ea eb
  obtain ⟨rfl, rfl⟩ := ea
  obtain ⟨rfl, rfl⟩ := eb
  cases hn : xs.tcbBoundNotification with
  | none =>
    rw [hn] at hx1 hy1
    rw [pure_mem hx1, pure_mem hy1]; exact ⟨hI, hA⟩
  | some n =>
    rw [hn] at hx1 hy1
    simp only [NonDet.maybeM] at hx1 hy1
    obtain ⟨c, hc, hx2⟩ := bind_mem hx1
    obtain ⟨d, hd, hy2⟩ := bind_mem hy1
    obtain ⟨q1, k1, e1⟩ := xfx_ntfnSet hc
    obtain ⟨q2, k2, e2⟩ := xfx_ntfnSet hd
    have w : ReadsEquivX aag c.2 d.2 ∧ AffectsEquivX aag l c.2 d.2 := by
      rw [e1, e2]
      exact xbl_write2 hI hA n (a := .notification (ntfnBoundTcbUpdate (fun _ => none) q1))
        (b := .notification (ntfnBoundTcbUpdate (fun _ => none) q2)) trivial trivial fun ho => by
          have e := xix_kheap_eq hI hA ho
          rw [k1, k2] at e
          rw [KernelObject.notification.inj (Option.some.inj e)]
    exact xfx_tcb_rr w.1 w.2 hx2 hy2

/-- What `unbind_from_sc` needs: the thread's context is readable, in E1's unbind shape, and its pending yield after the unbind. -/
def XufPre (aag : PASX L) (tp : ObjRef) (σ : State DetExt) : Prop :=
  ∃ x, σ.kheap tp = some (.tcb x) ∧ ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc ∧ ScuPreX aag sc σ ∧
    ∀ a ∈ ((schedContextUnbindTcb sc : SMonad DetExt Unit) σ).1, XyfPre aag sc a.2

/-- **`unbind_from_sc_reads_respects`** of a readable thread. -/
theorem unbindFromSc_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {tp : ObjRef} (htr : aag.canRead tp) (ps : XufPre aag tp s) (pt : XufPre aag tp t) :
    ERun aag l (unbindFromSc tp : SMonad DetExt Unit) s t := by
  intro x hx y hy
  refine ⟨Subsingleton.elim _ _, ?_⟩
  obtain ⟨xs, ks, us⟩ := ps
  obtain ⟨xt, kt, ut⟩ := pt
  obtain rfl := cx_tcb_same hI hA htr ks kt
  unfold unbindFromSc at hx hy
  rw [nd_bind_one (xsc_getTcbObjRef ks _)] at hx
  rw [nd_bind_one (xsc_getTcbObjRef kt _)] at hy
  cases hsc : xs.tcbSchedContext with
  | none =>
    rw [hsc] at hx hy
    obtain ⟨a, ha, hx1⟩ := bind_mem hx
    obtain ⟨b, hb, hy1⟩ := bind_mem hy
    rw [pure_mem ha] at hx1
    rw [pure_mem hb] at hy1
    rw [pure_mem hx1, pure_mem hy1]; exact ⟨hI, hA⟩
  | some sc =>
    rw [hsc] at hx hy
    obtain ⟨hsr, ps, ys⟩ := us sc hsc
    obtain ⟨-, pt, yt⟩ := ut sc hsc
    obtain ⟨a, ha, hx1⟩ := bind_mem hx
    obtain ⟨b, hb, hy1⟩ := bind_mem hy
    have W := schedContextUnbindTcb_rrX aag l hI hA hsr ps pt ha hb
    exact (schedContextUnbindYieldFrom_rr W.1 W.2 hsr (ys a ha) (yt b hb) x hx1 y hy1).2

/-- **`deleting_irq_handler_reads_respects`** of a readable IRQ. -/
theorem deletingIrqHandler_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {irq : Irq} (hirq : SubjectReads aag.policy aag.subject (aag.irqAbs irq))
    (hp : PasRefined aag s) (hs : CdtLab aag s) (ht : CdtLab aag t) (hfin : FinalAgree aag s t)
    (hP : ∀ cap, capsOfState s (s.interruptIrqNode irq, []) = some cap → isFinalCap' cap s → XffPre aag s cap ∧ XffPre aag t cap) :
    ERun aag l (deletingIrqHandler irq : SMonad DetExt Unit) s t := by
  intro x hx y hy
  refine ⟨Subsingleton.elim _ _, ?_⟩
  have e : s.interruptIrqNode irq = t.interruptIrqNode irq := (hI.states _ hirq).irqNode irq rfl
  unfold deletingIrqHandler getIrqSlot at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  have ea : a = ((s.interruptIrqNode irq, []), s) := ha
  have eb : b = ((t.interruptIrqNode irq, []), t) := hb
  rw [ea] at hx1
  rw [eb, ← e] at hy1
  have hsl : aag.canRead (s.interruptIrqNode irq) := by
    show SubjectReads aag.policy aag.subject (aag.objAbs (s.interruptIrqNode irq))
    rw [hp.irqMap irq]; exact hirq
  exact capDeleteOne_rr_fin hI hA (slot := (s.interruptIrqNode irq, [])) hsl hs ht hfin hP hx1 hy1

end

end Fl4Proofs.P4
