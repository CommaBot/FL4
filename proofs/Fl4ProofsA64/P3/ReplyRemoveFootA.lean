/-
P3 (AArch64): concrete write footprints of the reply removal arms.

The relational posts of `reply_remove_relA` carry no footprint. This module
states each arm's concrete `WritesIn` over the exact words it writes, so that
the next transfer can derive its slot, buffer and TCB-cap facts from the
pre-state. Nothing is assumed: each footprint uses the same hypotheses as
the matching relational lemma.
-/
import Fl4ProofsA64.P3.IpcScPopA
import Fl4ProofsA64.P3.IpcScRemoveTopA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- The unlink writes the reply's TCB word, the caller's state word, and at
most the current core's scheduler-action word. -/
theorem replyUnlinkFootA {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) {t r : U64} (ht : t ∈ Z.T) (hr : r ∈ R)
    {x : Tcb} {xr : Reply} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hkr : σ.kheap (specPtr r) = some (.reply xr))
    (hblock : x.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, x.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue) :
    ipc.reply_unlink st s r t ⦃ s' =>
      WritesIn st s s' (fun b => EWrite Z.T E R Bf b ∨
        b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ⦄ := by
  have hrt : specPtr r ≠ specPtr t := by intro e; rw [e, hk] at hkr; cases hkr
  have hta := PE.tcb t ht
  have hra := (a_rtcb PE hr).1
  set σ1 := updK σ (specPtr r) (.reply { xr with replyTcb := none }) with e1
  set σ2 := updK σ1 (specPtr t) (.tcb { x with tcbState := .inactive }) with e2
  have hkt1 : σ1.kheap (specPtr t) = some (.tcb x) := by
    rw [e1, updK_kheap, Function.update_of_ne hrt.symm, hk]
  have hkt2 : σ2.kheap (specPtr t) = some (.tcb { x with tcbState := .inactive }) := by
    rw [e2, updK_kheap, Function.update_self]
  have hcase : runnable x.tcbState = false ∧ x.tcbState ≠ .idleThreadState := by
    rcases hblock with h | ⟨ep, d, h⟩ <;> rw [h] <;> exact ⟨rfl, by intro e; cases e⟩
  unfold ipc.reply_unlink
  refine WP.spec_bind (obj.Reply.set_tcb.spec s r 0#u64) ?_
  rintro s1 rfl
  have he1 : EpStateRel Z.T E R Bf (L.mem (L.wr s (rTcbA r) 0#u64)) σ1 :=
    HE.upd_reply PE hr _ ((agree_wr (L := L) (s := s) (v := 0#u64) hra).mono fun b hb => by rw [rTcbA_val]; exact hb.2)
      (by rw [rd_wr_eq hra, optRef_zero])
  have hw1 : WritesIn st s (L.wr s (rTcbA r) 0#u64) (EWrite Z.T E R Bf) :=
    (writesIn_wr hra).mono fun b hb => by subst b; exact Or.inr (Or.inl ⟨r, hr, rTcbA_val r⟩)
  unfold sched.set_thread_state
  refine WP.spec_bind (obj.Tcb.set_state.spec _ t sched.TS_INACTIVE) ?_
  rintro s2 rfl
  obtain ⟨he2, hw2, hs2⟩ := write_state_rel PE _ σ1 he1 ht hkt1
    (notq_updR hq r { xr with replyTcb := none }) .inactive (by decide) sched.TS_INACTIVE
    (by rw [ts_inactive]; rfl)
  have hOnly : OnlyT σ σ2 (specPtr t) :=
    (OnlyT.refl σ _).updO _ (fun _ h => by cases h)
      |>.updP _
  have hNB := NoBlockE.only hk hkt2 hOnly (Or.inr (Or.inr ⟨rfl, hcase⟩))
  have H2 := H.stable (WritesIn.ew hw1 hw2) (fun _ hb => endpWriteOffRead H.toSchedSRN P hb)
    (endpSchedStep ((EpStep.reply hkr none).trans hs2)) hNB
  refine WP.spec_mono (schedule_tcb_refinesA H2 t (popStateWords he2)) ?_
  rintro s3 ⟨hwa, -⟩
  have hw12 := WritesIn.ew hw1 hw2
  refine (hw12.trans hwa).mono fun b hb => ?_
  rcases hb with h | h
  · exact Or.inl h
  · right
    rw [h, nodeAt_of_ksb hw12.1, hw12.2.1]

end Store
end
end Fl4ProofsA64.P3.Endp
