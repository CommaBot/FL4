/-
P3 (aarch64, A64-P3 Stage 3, Lift 3e): **`reorder_ep` / `reorder_ntfn` with their frames** (x86 `P3/IpcSetPrio`'s
`ep_reorder_full` / `ntfn_reorder_full`, ported; FL4's AArch64 `reorder_ep` / `reorder_ntfn` are the x86 text):
`t` is taken out of the queue (`tcbqueue::remove`) and put back in priority order (`append_by_prio`), the object's
state kept; the writes are the object's two words and the `Ep` links of the queue's TCBs.

No named premise. New module.
-/
import Fl4ProofsA64.P3.EpQueueA
import Fl4ProofsA64.P3.NtfnQueueA
import Fl4ProofsA64.P3.NtfnBlockA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}

/-- **`reorder_ep`** of a member, with its frame (x86 `ep_reorder_full`). -/
theorem ep_reorder_fullA (hP : EPlaced T E R Bf) (s : S) {e : U64} (he : e ∈ E) (t : obj.Tcb) (xs : List U64)
    (h : QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs) (ht : t ∈ xs) :
    endpoint.reorder_ep st s e t ⦃ s' =>
      QueueRel (L.mem s') T .Ep (qOf (L.mem s') e)
        (insPrio (fun y => L.mem s (prioA y)) (L.mem s (prioA t)) t (xs.erase t)) ∧
      stOf (L.mem s') e = stOf (L.mem s) e ∧ QAgree T e xs (L.mem s) (L.mem s') ∧
      WritesIn st s s' (EWrite T E R Bf) ⦄ := by
  have hE := hP.epPlaced he
  have hT := hP.tcb
  unfold endpoint.reorder_ep
  step with Fl4ProofsA64.P1.obj.Ep.state.spec as ⟨st0, hst0⟩
  step with Fl4ProofsA64.P1.endpoint.get_queue.spec as ⟨q, q_post⟩
  subst q_post hst0
  refine WP.spec_bind (tcbqueue.remove.rel s .Ep _ t xs hT h ht) ?_
  rintro ⟨q1, s1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨hr1, hf1, -, -⟩ := h1
  have htT : t ∈ T := h.mem t ht
  have hn : t ∉ xs.erase t := h.nodup.not_mem_erase
  refine WP.spec_bind (tcbqueue.append_by_prio.rel s1 .Ep q1 t _ hT hr1 htT hn) ?_
  rintro ⟨q2, s2⟩ h2
  simp only [WP.uncurry'_pair] at h2
  obtain ⟨hr2, hf2⟩ := h2
  have hW : ∀ w ∈ xs, w ∈ T := h.mem
  have hWa : ∀ w ∈ xs, TcbAddr w := h.addr hT
  have hpr : ∀ y, TcbAddr y → L.mem s1 (prioA y) = L.mem s (prioA y) := fun y hy => prio_framed hy hWa hf1
  have hf : Framed st .Ep xs s s2 := hf1.trans (hf2.mono fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact List.mem_of_mem_erase hw)
  step with Fl4ProofsA64.P1.endpoint.set_queue.spec as ⟨s3, hs3⟩
  subst hs3
  obtain ⟨h3, h4⟩ := ep_set_queue (state := L.epState s e) hT hE hr2
  obtain ⟨q1', q2'⟩ := qagree_of hP he hW hf q2.head ((q2.end &&& ~~~3#u64) ||| (L.epState s e &&& 3#u64))
  refine ⟨?_, by rw [← epState_eq, h4, epState_and3, epState_eq], q1', q2'⟩
  have e' : insPrio (fun y => L.mem s1 (prioA y)) (L.mem s1 (prioA t)) t (xs.erase t) =
      insPrio (fun y => L.mem s (prioA y)) (L.mem s (prioA t)) t (xs.erase t) := by
    rw [hpr t (hWa t ht)]
    exact insPrio_congr fun y hy => hpr y (hWa y (List.mem_of_mem_erase hy))
  rw [← e']; exact h3

end

end

end Fl4ProofsA64.P3.Endp

namespace Fl4ProofsA64.P3.Notif
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {N T : Set U64}

/-- **`reorder_ntfn`** of a member, with its frame (x86 `ntfn_reorder_full`). -/
theorem ntfn_reorder_fullA (hP : NPlaced T N) (s : S) {n : U64} (hn : n ∈ N) (t : obj.Tcb) (xs : List U64)
    (h : QueueRel (L.mem s) T .Ep (qOf (L.mem s) n) xs) (ht : t ∈ xs) :
    notification.reorder_ntfn st s n t ⦃ s' =>
      QueueRel (L.mem s') T .Ep (qOf (L.mem s') n)
        (insPrio (fun y => L.mem s (prioA y)) (L.mem s (prioA t)) t (xs.erase t)) ∧
      stOf (L.mem s') n = stOf (L.mem s) n ∧ QKeeps st N T n xs s s' ⦄ := by
  have hE : EpPlaced T n :=
    ⟨by have := (hP.ntfn n hn).align; omega, by have := (hP.ntfn n hn).fits; omega,
     fun t ht => by have := hP.disj n hn t ht; omega⟩
  have hT := hP.tcb
  unfold notification.reorder_ntfn
  step with Fl4ProofsA64.P1.obj.Ntfn.state.spec as ⟨st0, hst0⟩
  step with Fl4ProofsA64.P1.notification.get_queue.spec as ⟨q, q_post⟩
  subst q_post hst0
  refine WP.spec_bind (tcbqueue.remove.rel s .Ep _ t xs hT h ht) ?_
  rintro ⟨q1, s1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨hr1, hf1, -, -⟩ := h1
  have htT : t ∈ T := h.mem t ht
  have hn' : t ∉ xs.erase t := h.nodup.not_mem_erase
  refine WP.spec_bind (tcbqueue.append_by_prio.rel s1 .Ep q1 t _ hT hr1 htT hn') ?_
  rintro ⟨q2, s2⟩ h2
  simp only [WP.uncurry'_pair] at h2
  obtain ⟨hr2, hf2⟩ := h2
  have hW : ∀ w ∈ xs, w ∈ T := h.mem
  have hWa : ∀ w ∈ xs, TcbAddr w := h.addr hT
  have hpr : ∀ y, TcbAddr y → L.mem s1 (prioA y) = L.mem s (prioA y) := fun y hy => prio_framed hy hWa hf1
  have hf : Framed st .Ep xs s s2 := hf1.trans (hf2.mono fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact List.mem_of_mem_erase hw)
  step with Fl4ProofsA64.P1.notification.set_queue.spec as ⟨s3, hs3⟩
  subst hs3
  obtain ⟨h3, h4⟩ := ep_set_queue (state := L.epState s n) hT hE hr2
  refine ⟨?_, by rw [← epState_eq, h4, epState_and3, epState_eq], qkeeps_of hP hn hW hf _ _⟩
  have e' : insPrio (fun y => L.mem s1 (prioA y)) (L.mem s1 (prioA t)) t (xs.erase t) =
      insPrio (fun y => L.mem s (prioA y)) (L.mem s (prioA t)) t (xs.erase t) := by
    rw [hpr t (hWa t ht)]
    exact insPrio_congr fun y hy => hpr y (hWa y (List.mem_of_mem_erase hy))
  rw [← e']; exact h3

end

end

end Fl4ProofsA64.P3.Notif
