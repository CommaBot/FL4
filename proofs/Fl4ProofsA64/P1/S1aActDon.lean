import Fl4ProofsA64.P1.QueueFinCur
import Fl4ProofsA64.P1.QueueReplyPop
import Fl4ProofsA64.P1.S1aActPrim
import Fl4ProofsA64.P1.S1aActIpcR
import Fl4ProofsA64.P1.S1aActSig

/-!
P1 (aarch64, A64-P1 Wave-27 slot 3): **`schedcontext.donate` keeps `SchedAct` at every action**, the donation from the
current thread and the donation to it included.

* **`sched.dequeue.schedActX`, `sched.release_remove.schedActX`**: the two queue steps for any exception set `X`
  (`S1aActPrim`'s lemmas are the case `X = ∅`; `donate.curRP`'s hooks quantify over `X`).
* **`schedcontext.donate.schedActP`**: `donate.curRP` with `P := SchedAct`; the idle word is `donate.idle`.

Why no condition on the action: the only writes of the current thread's `STATE` / `IN_QUEUES` words are the dequeue and the
release removal, which clear flags; a `sc.tcb` that is current is followed by `reschedule_required` (action `choose-new`);
`set_sc` and `migrate_tcb` write other words. `c` is any thread other than the receiver (`donate.curRP`'s witness for its
reply frame, e.g. the blocked sender). No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat} {X : Set U64}

theorem sched.dequeue.schedActX {s s' : S} {t : U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hS : SgOK st Ω Sg s) (ht : t ∈ T)
    (e : sched.dequeue st s t = ok s') (hs : SchedAct st s) : SchedAct st s' := by
  have hc := h.aff t ht
  have hp := h.prio t ht
  have hf := sched.dequeue.foot s t _ h.tcbs ht hp (h.nodes _ hc) (h.nodes _ h.cur)
    ((h.ready _ hc).1.rel _ hp) (h.queued t ht).1
  rw [e] at hf
  simp only [WP.spec_ok] at hf
  obtain ⟨hw, hinq⟩ := hf
  have hW : ∀ w ∈ Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ T := fun w hw => h.memT hc hp hw
  obtain ⟨f, hi, ea, ec, -⟩ := qfoot_keep h hS hW hc ht p128 hw
  have hcT : L.curW s ∈ T := h.curT
  refine hs.qstep hcT f hi ea ec fun e _ _ hq hr => ?_
  subst e
  rw [hinq, ite_eq_right fun hc => hc hq]
  exact ⟨hq, hr⟩

theorem sched.release_remove.schedActX {s s' : S} {t : U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hS : SgOK st Ω Sg s) (ht : t ∈ T)
    (e : sched.release_remove st s t = ok s') (hs : SchedAct st s) : SchedAct st s' := by
  have hc := h.aff t ht
  have hf := sched.release_remove.foot s t _ h.tcbs ht (h.nodes _ hc) (h.nodes _ h.cur) (h.release _ hc)
    (h.released t ht).1
  rw [e] at hf
  simp only [WP.spec_ok] at hf
  obtain ⟨hw, hinq⟩ := hf
  have hW : ∀ w ∈ R (L.mem s (affA t)), w ∈ T := fun w hw => h.memTR hc hw
  obtain ⟨f, hi, ea, ec, -⟩ := qfoot_keep h hS hW hc ht prel hw
  have hcT : L.curW s ∈ T := h.curT
  refine hs.qstep hcT f hi ea ec fun e _ _ hq hr => ?_
  subst e
  rw [hinq, ite_eq_right fun hc => hc hr]
  exact ⟨hq, hr⟩

/-- **`donate` keeps `SchedAct`**, the current and idle threads, and the action (or leaves it non-zero). -/
theorem schedcontext.donate.schedActP {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A)
    (sc dst c : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hsc : sc ∈ Scs) (hdst : dst ∈ T) (hc : c ∈ T)
    (hne : dst ≠ c) (hrv : L.mem s (runVcpuA dst) = 0#u64) (hs : SchedAct st s) :
    schedcontext.donate st ar s a sc dst ⦃ s' _ => SchedAct st s' ∧ L.curW s' = L.curW s ∧
      L.idleW s' = L.idleW s ∧ (L.actionW s' = L.actionW s ∨ L.actionW s' ≠ 0#u64) ⦄ := by
  have hcur : L.curW s ∈ T := h.1.choose_spec.choose_spec.curT
  refine WP.spec_mono (WP.spec_and
    (schedcontext.donate.curRP hA s a sc dst c h hsc hdst hc hne hrv (SchedAct st) hs ?hSt ?hDq ?hRr ?hWr ?hRs ?hTl)
    (schedcontext.donate.idle hA s a sc dst h hsc hdst hrv)) fun r hh => ?hPost
  case hPost =>
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hh ⊢
    obtain ⟨⟨⟨ec, -, -, ea, -⟩, hs'⟩, ei⟩ := hh
    refine ⟨hs', ec, ei, ?_⟩
    rcases ea with e | e
    · exact Or.inl e
    · exact Or.inr (by rw [e]; decide)
  case hSt =>
    intro i s2 a2 _ _ ea ec ei hw hs0
    refine hs0.keep' (Or.inl ea) ec ei ?_ ?_
    · rw [stA_eq]; exact hw _ hcur _ (by simp) (by simp)
    · rw [inqA_eq]; exact hw _ hcur _ (by simp) (by simp)
  case hDq =>
    intro X i s2 s3 Q R h2 hS2 hi e hs2
    exact sched.dequeue.schedActX h2 hS2 hi e hs2
  case hRr =>
    intro X i s3 s4 Q R h3 hS3 hi e hs3
    exact sched.release_remove.schedActX h3 hS3 hi e hs3
  case hWr =>
    intro X i s4 Q R h4 hi hs4
    have hcT : L.curW s4 ∈ T := h4.curT
    obtain ⟨ea, ec, ei, f1, f2⟩ := wr_tcb_keys (K := 3464#u64) (v := 0#u64) h4.tcbs hi (h4.nodes _ h4.cur)
      (by simp) (by simp) (by simp) (by simp)
    exact hs4.keep' (Or.inl ea) ec ei (f1 _ hcT) (f2 _ hcT)
  case hRs =>
    intro X s5 s6 Q R h5 _ e _ h0
    have hf := sched.reschedule_required.inv s5 Q R h5
    rw [e] at hf
    simp only [WP.spec_ok] at hf
    rw [hf.2.1] at h0
    exact absurd h0 (by decide)
  case hTl =>
    intro X s1 a1 r Q R h1 _ _ ec ei ea fr hs1
    have hcT : L.curW s1 ∈ T := h1.curT
    exact hs1.keep' (Or.inl ea) ec ei (fr _ hcT).1 (fr _ hcT).2

end

end Fl4ProofsA64.P1
