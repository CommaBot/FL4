/-
P3 (aarch64, A64-P3 Untyped, full-record post, part A): **`sq` after a creation.** `JEntA.sq` is P1's
`SchedQueuesInv` at the relation's queue lists. The creation's P1 post gives it at some lists `Q0` / `R0` (inside
`BlkOK`), and P3's `SchedCoreA` holds at the record's `Q` / `R` (`utRt_fullSchedSRA`). Membership of both is fixed by
the TCBs' queued bits, so the other fields carry over to `Q` / `R`.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.ScCoreA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem utRt_sqA {T Cs Ω : Set U64} {H : Heap} {s : S} {Q Q0 : U64 → U64 → List U64} {R R0 : U64 → List U64}
    (h : SchedCoreA st T Cs s Q R) (h0 : SchedQueuesInv st T Cs Ω H s Q0 R0) :
    SchedQueuesInv st T Cs Ω H s Q R := by
  -- a member of a ready list of `Q` is a member of the same list of `Q0`
  have mq : ∀ c ∈ Cs, ∀ p : U64, p.val < 256 → ∀ t ∈ Q c p, t ∈ Q0 c p := fun c hc p hp t ht => by
    have tT : t ∈ T := ((h.ready c hc).1.rel p hp).mem t ht
    obtain ⟨ea, ep⟩ := h.inQ c hc p hp t ht
    have bit := (h.queued t tT).2 (by rw [ea, ep]; exact ht)
    have := (h0.queued t tT).1 bit
    rwa [ea, ep] at this
  have mr : ∀ c ∈ Cs, ∀ t ∈ R c, t ∈ R0 c := fun c hc t ht => by
    have tT : t ∈ T := (h.release c hc).mem t ht
    have ea := h.inR c hc t ht
    have bit := (h.released t tT).2 (by rw [ea]; exact ht)
    have := (h0.released t tT).1 bit
    rwa [ea] at this
  exact
    { tcbs := h.tcbs, nodes := h.nodes, cur := h0.cur, aff := h.aff, prio := h.prio, ready := h.ready
      release := h.release, inQ := h.inQ, inR := h.inR, queued := h.queued, released := h.released, excl := h.excl
      action := h0.action
      runQ := fun c hc p hp t ht => h0.runQ c hc p hp t (mq c hc p hp t ht)
      runR := fun c hc t ht => h0.runR c hc t (mr c hc t ht)
      actOK := fun a => ⟨(h0.actOK a).1, fun c hc k => (h0.actOK a).2 c hc (mr c hc _ k)⟩
      eps := h0.eps, curT := h0.curT, idleT := h0.idleT, ksOut := h0.ksOut, omega := h0.omega, inqLt := h0.inqLt }

end

end Fl4ProofsA64.P3
