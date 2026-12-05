/-
P3 (AArch64, delete hooks W3): `EntryInvA3` across the Notification finaliser.

* `JStage3TA.ent_stepNWA`: `EntryInvA3` across any step that writes only scheduler / IPC-object words and
  re-establishes `BlkOK` (the VSpace words are outside `SchedStepNWA`; `UserOK` reads `ksb` only).
* `JStage3TA.blkA`: the record's `BXI` as `BlkOK`.
* `JStage3TA.ntfnFin_blkA`: `BlkOK` after `finalise_cap_object` of a notification cap (A64 P1's `fin_ntfn.blk`).

No premise.
-/
import Fl4ProofsA64.P3.Stage3BA
import Fl4ProofsA64.P1.QueueFinal
import Fl4ProofsA64.P3.DelNtfnLoopFrA
import Fl4ProofsA64.P3.DelNtfnBoundA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} [J7PpA st J7]

/-- The record's `BXI` as `BlkOK`. -/
theorem JStage3BA.blkA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := J.ent.bxi
  exact ⟨b1, b2, b3, b5, b4⟩

/-- `JStage3BA.blkA` at `JStage3TA`. -/
theorem JStage3TA.blkA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s :=
  J.toBA.blkA

/-- **`EntryInvA3` across a scheduler / IPC-object write step** that re-establishes `BlkOK`. -/
theorem JStage3BA.ent_stepNWA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s))
    (blk : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s') :
    EntryInvA3 st H Z.Cs OS U Ac Pp Tb Lv s' := by
  have kb : L.ksb s' = L.ksb s := w.1
  refine ppEntA3 J.ent blk kb (utVsPt_keepA J.ent.vs kb fun b hb => ?_).1
  have vr := J.vsOk
  refine w.mem_eq (vr.al _ hb) ?_
  by_cases h : AsW (L.ksb s) b
  · obtain ⟨o, o1, o2, -, e⟩ := h
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
    have ev : b.val = (L.ksb s).val + o.val := by
      rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact J.asid_offStepNA (by omega) (by omega)
  · exact J.vsr_offStepNA vr hb h

/-- `JStage3BA.ent_stepNWA` at `JStage3TA`. -/
theorem JStage3TA.ent_stepNWA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s))
    (blk : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s') :
    EntryInvA3 st H Z.Cs OS U Ac Pp Tb Lv s' :=
  J.toBA.ent_stepNWA w blk

/-- **`BlkOK` after the Notification finaliser** (A64 P1's `fin_ntfn.blk`). -/
theorem JStage3TA.ntfnFin_blkA {ar : machine.Arch A}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p b0 : U64} {b1 b2 fin : Bool} (hp : p ∈ H.ntfns) (hH : H p = some .ntfn) :
    objects.finalise_cap_object st ar s a (.Notification p b0 b1 b2) fin ⦃ r =>
      r.1 = (.Null, .Null) ∧ r.2.2 = a ∧
      BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ⦄ :=
  WP.spec_mono (Fl4ProofsA64.P1.fin_ntfn.blk s a p b0 b1 b2 fin J.blkA hp hH)
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

/-- **The bound-TCB unlink's two writes** are scheduler / IPC-object writes (the write set of
`irqUnbindNotificationTcb_someA`). -/
theorem JStage3TA.unbindTcb_wA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p t : U64} (hp : p ∈ N) (ht : t ∈ Z.T) :
    WritesIn st s (L.wr (L.wr s (ntfnBtA p) 0#u64) (boundA t) 0#u64)
      (SchedStepNWA (st := st) N E Rp Z m σ s) := by
  have hna := J.iplaced.n.ntfn p hp
  have hta := J.iplaced.e.tcb t ht
  have eb : boundA t = tBoundA t := rfl
  have aB : Aligned (boundA t) := eb ▸ (a_bound hta).1
  have h24 : (layout.ntfn.BOUND_TCB).val = 24 := by simp [layout.ntfn.BOUND_TCB]
  have vN : (ntfnBtA p).val = p.val + 24 := by
    unfold ntfnBtA
    rw [nfield_val hna (by omega), h24]
  have aN : Aligned (ntfnBtA p) := by
    unfold ntfnBtA
    exact nfield_aligned hna (by omega) (by omega)
  have wN : SchedStepNWA (st := st) N E Rp Z m σ s (ntfnBtA p) :=
    Or.inr (Or.inl ⟨p, hp, by omega, by omega⟩)
  have wB : SchedStepNWA (st := st) N E Rp Z m σ s (boundA t) := by
    have hfit := (J.sr.core.tcbs t ht).fits
    have hv : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e : boundA t = wa t 3368#u64 := rfl
    have v : (boundA t).val = t.val + 3368 := by rw [e, hv _ (by simp)]; simp
    refine Or.inl (Or.inr ⟨t, ht, by omega, by omega, fun h => ?_, fun h => ?_⟩)
    · have := congrArg (fun w : U64 => w.val) h
      simp only [v, hv 3664#u64 (by simp)] at this
      simp at this
    · unfold runVcpuA at h
      have := congrArg (fun w : U64 => w.val) h
      simp only [v, hv 3672#u64 (by simp)] at this
      simp at this
  refine ⟨by rw [L.ksb_wr, L.ksb_wr], by rw [L.cpu_wr, L.cpu_wr], fun b hb hn => ?_⟩
  rw [L.mem_wr_ne aB hb (fun h => hn (UScalar.eq_of_val_eq h ▸ wB)),
    L.mem_wr_ne aN hb (fun h => hn (UScalar.eq_of_val_eq h ▸ wN))]

end

end

end Fl4ProofsA64.P3
