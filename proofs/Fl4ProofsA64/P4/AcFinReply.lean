/-
P4 (DESIGN.md §9), S2f, AArch64: **single-write steps of the reply path** (`replyUnlinkSc`, `replyUnlinkTcb`, `replyRemove`):
the write of one Reply object's links and of one scheduling context's reply stack, each as one atomic S0 step.
Authority (S0 delta 2 rows 5, G3, G8 and delta 4): the Reply `r` is in the stack of `sc` (policy edge `scReply`), and the
subject holds `schedBind` from `sc`.
-/
import Fl4ProofsA64.P4.AcFinSc

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- A Reply object's `replySc` link set to `none` or to `sc`, by a subject with `schedBind` from `sc` to itself and to
the Reply's label (`replySetSc`). -/
theorem replySc_write {σ : State Z} {r sc : ObjRef} {rep : Reply} {v : Option ObjRef} (hp : PasRefined aag σ)
    (hk : σ.kheap r = some (.reply rep)) (hv : v = some sc ∨ v = none)
    (h1 : (aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy)
    (h2 : (aag.objAbs sc, Auth.schedBind, aag.objAbs r) ∈ aag.policy) :
    Integrity aag σ (updHeap σ r (.reply { rep with replySc := v })) ∧
      PasRefined aag (updHeap σ r (.reply { rep with replySc := v })) :=
  ⟨Integrity.of_finObj hk (by simp) (by simp) (fun _ => rfl)
      (Relation.ReflTransGen.single (.replySetSc rep sc v aag.subject rfl h1 h2 hv)),
    hp.of_shrink hk (new := .reply { rep with replySc := v }) (Or.inl rfl)⟩

/-- A Reply object's thread link dropped, by a subject that owns the thread or may `reply` to it (`replyDrop`; the
`replySc` link goes with it). -/
theorem replyDrop_write {σ : State Z} {r t : ObjRef} {rep : Reply} (hp : PasRefined aag σ)
    (hk : σ.kheap r = some (.reply rep)) (ht : rep.replyTcb = some t)
    (ha : aag.objAbs t = aag.subject ∨ (aag.subject, Auth.reply, aag.objAbs t) ∈ aag.policy) :
    Integrity aag σ (updHeap σ r (.reply { replyTcb := none, replySc := none })) ∧
      PasRefined aag (updHeap σ r (.reply { replyTcb := none, replySc := none })) := by
  refine ⟨Integrity.of_finObj hk (by simp) (by simp) (fun _ => rfl)
      (Relation.ReflTransGen.single (.replyDrop rep t ht ?_)), hp.of_shrink hk (new := .reply _) (Or.inr rfl)⟩
  rcases ha with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨aag.subject, rfl, h⟩

end

end Fl4ProofsA64.P4
