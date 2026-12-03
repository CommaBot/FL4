/-
P1 (aarch64, A64-P1 completion, stage 2 (c), c1 part 2): **the end of a timeslice without a timeout fault**.

* **`sched.append.kwB8`**: QueueFootS's `append.kw` over QueueFoot8's `K8` words (as `enqueue.kwB8`).
* **`end_suff.dmd`**: QueueBudget2's `end_suff` block (the current thread appended, or its SC postponed) is a `DMD p`
  step with `BlkOK` at its end (S1aCYieldTo's `qstep`; the postpone as S1aCReplyTl's `postpone.dmd`, from `CurOK`).

Named premises: [P] `P0.ArchTotal`.
-/
import Fl4ProofsA64.P1.S1aCTime

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

theorem sched.append.kwB8 {T Ω Sg Scs Es X : Set U64} {Z : U64 → Nat} {Q : U64 → U64 → List U64}
    {R : U64 → List U64} (s : S) (t : obj.Tcb) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) :
    sched.append st s t ⦃ s' => K8.FootB st T Cs Sg Scs Z Es s s' ⦄ := by
  have hc := h.aff t ht
  have hp := h.prio t ht
  have hR1 := h.ready _ hc
  refine WP.spec_mono (sched.append.foot s t _ h.tcbs ht hp (h.nodes _ hc) (h.nodes _ h.cur) (hR1.1.rel _ hp)
    (fun h0 => h.notQ ht h0 hc hp)) fun s' hh =>
      K8.FootB.of hh.1 fun b hb => hb.kwB8 ?_ hc h.cur ht (fun o ho => by omega)
  intro w hw
  rcases List.mem_cons.1 hw with rfl | hw
  · exact ht
  · exact (hR1.1.rel _ hp).mem w hw

set_option maxHeartbeats 4000000 in
/-- **The SC's postpone from `CurOK`** is a `DMD p` step. -/
theorem end_postpone.dmd (p : U64) {s : S} (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) (hc : CurOK st H.tcbs s) :
    sched.postpone st s (L.cscW s) ⦃ s' => DMD st H Cs p s s' ∧ BK s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hcT : L.curW s ∈ H.tcbs := q.curT
  obtain ⟨hSc, htc, hcore⟩ := hX.2.2.bound (L.curW s) hcT hc.bnd
  rw [← hc.csc] at hSc htc hcore
  have hco : OutsideObjs st H.tcbs Cs s (scCoreA (L.cscW s)) := q.omega _ ((objs_omega hX.1 hSg.sub).2 _ hSc).2.1
  have ht' : L.mem s (scTcbA (L.cscW s)) ∈ H.tcbs := by rw [htc]; exact hcT
  have hr0 : (L.mem s (inqA (L.mem s (scTcbA (L.cscW s)))) &&& sched.Q_RELEASE) = 0#u64 := by rw [htc]; exact hc.rel
  have F := spec_all (P := fun (K : {K : U64 // K.val < 4096 ∧ K.val % 8 = 0 ∧
      (K.val < 224 ∨ K.val = 3512 ∨ K.val = 3664 ∨ K.val = 3672)}) (s' : S) =>
      ∀ y ∈ H.tcbs, L.mem s' (wa y K.1) = L.mem s (wa y K.1))
    (WP.spec_mono (sched.postpone.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s _ Q R q ht' hr0
      hco hcore) fun _ _ => trivial)
    fun K => sched.postpone.fld s _ Q R q ht' hr0 hco hcore K.2.1 K.2.2.1
      (by have := K.2.2.2; omega) (by have := K.2.2.2; omega)
  refine WP.spec_mono (WP.spec_and (WP.spec_and (sched.postpone.allF s _ Q R q ht' hB hX hSg hr0 hco hcore
    (by rw [htc]; exact hc.run) (by rw [htc]; exact hc.act) (by rw [htc]; exact hc.bnd)
    (by rw [htc]; exact (hS.act _ (hc.csc ▸ hSc)).2 hc.rmx))
    (sched.postpone.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s _ Q R q ht' hr0 hco hcore)) F) ?_
  rintro s' ⟨⟨⟨Q', R', q', hB', hX', hSg', f5, -⟩, f⟩, k⟩
  exact ⟨DMD.ofNone h h0 Y VR (K8.Foot.d (K8.Foot.ofQ C.tcb f fun y hy K h1 h2 h3 => k ⟨K, h1, h2, h3⟩ y hy))
    (LvF.of_fr C f5), ⟨⟨Q', R', q'⟩, hB', hX', hS.fr f5, hSg'⟩⟩

set_option maxHeartbeats 4000000 in
/-- **`end_suff`'s block is a `DMD p` step** (module docstring). -/
theorem end_suff.dmd (hA : P0.ArchTotal ar) (p : U64) {s : S} (a : A) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (hc : CurOK st H.tcbs s) :
    (do
      let b ← sporadic.ready st s (L.cscW s)
      if b = true then do
        let b1 ← sporadic.sufficient st ar s a (L.cscW s) 0#u64
        if b1 = true then do let s1 ← sched.append st s (L.curW s); ok (s1, a)
        else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)
      else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)) ⦃ s' _ => DMD st H Cs p s s' ∧ BK s' ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hcT : L.curW s ∈ H.tcbs := q.curT
  have PP : (do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)) ⦃ s' _ => DMD st H Cs p s s' ∧ BK s' ⦄ :=
    WP.spec_bind (end_postpone.dmd p h h0 Y VR hc) fun s1 h1 => (WP.spec_ok _).2 h1
  step with sporadic.ready.spec as ⟨b⟩
  split
  · step with sporadic.sufficient.ok (st := st) hA as ⟨b1⟩
    split
    · refine WP.spec_bind (WP.spec_and (sched.append.sch s _ Q R q hB hSg hcT (fun _ => hc.rel) (fun _ => hc.run)
        (fun _ => hc.bnd) (fun _ => (hS.act _ (hX.2.2.bound _ hcT hc.bnd).1).2 hc.rmx))
        (sched.append.kwB8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s _ q hcT)) ?_
      rintro s1 ⟨⟨p1, -, -, -⟩, f1⟩
      obtain ⟨b1', -, d1⟩ := qstep p h h0 Y VR p1 (K8.FootB.foot f1)
      exact (WP.spec_ok _).2 ⟨d1, b1'⟩
    · exact PP
  · exact PP

end Fl4ProofsA64.P1.W7.R.ST
