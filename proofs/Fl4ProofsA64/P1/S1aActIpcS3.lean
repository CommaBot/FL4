import Fl4ProofsA64.P1.S1aActIpcS2
import Fl4ProofsA64.P1.S1aActIpcR

/-!
P1 (aarch64, A64-P1 Wave-28 slot 3): **`send_ipc` keeps `SchedAct` with no `[S]` premise.**

* `SAK.donate`: the donation of the sender's own SC at the receiving arm's state `s3` (the receiver `hd` still in the exception set `X3`)
  keeps `SAK st s`, by `schedcontext.donate.ipcP` (QueueIpc, the `X`-generic walk of `donate.ipc` with a carried predicate) with
  `P := SAK st s` and its four hooks (`hSt`: the remote stall's frames; `hWr`: the clear of the sender's `SC` field, `wr_tcb_keys`;
  `hRs`: `reschedule_required` sets the action `≠ 0`; `hTl`: `set_tcb` / `set_sc` / `migrate_tcb` frames).
* **`endpoint.send_ipc.schedAct'`**: `send_ipc.schedAct` with its `[S] hDonS` discharged by `SAK.donate`. No new premise; new file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

/-- **The donation of `send_ipc`'s receiving arm keeps `SAK st s`** (the hook `hDonS`). -/
theorem SAK.donate {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A) (can_donate : Bool) (t hd : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64) (hc : CanBlock st T Ac s t)
    (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64) (hdi : L.idleW s ≠ hd) (hdt : hd ≠ t) (hdT : hd ∈ T)
    (i : U64) (s3 : S) (r : S × A) (hP3 : SndRcvP3 st T Cs Ω H Sg Rp Scs Nt Ac Z Q R s t hd i s3) (hcd : can_donate = true)
    (he : (do let i2 ← obj.Tcb.sc st hd s3
              if i2 = 0#u64 then do
                  let i3 ← obj.Tcb.sc st t s3
                  schedcontext.donate st ar s3 a i3 hd
                else ok (s3, a) : Result (S × A)) = ok r)
    (hP : SAK st s s3) : SAK st s r.1 := by
  have ht := hc.mem
  obtain ⟨X3, h3, hB3, hX3, hS3, hSg3, hXc3, hx3, hnr3, hz3, hin3, hpu3, st3, iq3, sc3, na3, ei3, shd3, rv3⟩ := hP3
  have htq3 : (L.mem s3 (inqA t) &&& sched.Q_QUEUED) = 0#u64 := by rw [iq3]; exact hc.nq
  have htr3 : (L.mem s3 (inqA t) &&& sched.Q_RELEASE) = 0#u64 := by rw [iq3]; exact hc.nr
  have hidle3 : L.idleW s3 ≠ t := by rw [ei3]; exact hc.ni
  have htA3 : L.mem s3 (scA t) ≠ 0#u64 → L.mem s3 (scA t) ∈ Ac := fun h0 => by
    rw [sc3] at h0 ⊢; exact hc.ac h0
  obtain ⟨dq, dr, da⟩ := blocked_out h3 hdT hnr3
  have key : (do let i2 ← obj.Tcb.sc st hd s3
                 if i2 = 0#u64 then do
                     let i3 ← obj.Tcb.sc st t s3
                     schedcontext.donate st ar s3 a i3 hd
                   else ok (s3, a) : Result (S × A)) ⦃ r => SAK st s r.1 ⦄ := by
    step with obj.Tcb.sc.spec as ⟨i2, ei2⟩
    split
    · rename_i hi2
      step with obj.Tcb.sc.spec as ⟨i3, ei3'⟩
      refine WP.spec_mono (schedcontext.donate.ipcP hA s3 a i3 hd t Q R h3 hB3 hX3 hS3 hSg3 ht ei3'.symm
        (by rw [ei3', sc3]; exact hdon hcd) ⟨htq3, htr3, na3⟩ hidle3 hdT (by rw [← ei2, hi2]) dq dr da hdt
        (by rw [ei3']; exact htA3 (by rw [sc3]; exact hdon hcd)) (by rw [ei3]; exact hdi) rv3 (SAK st s) hP ?_ ?_ ?_ ?_)
        fun r hh => hh.2.2.2.2
      · intro i' s2 a2 hi' _ ea ec ei fk hP2
        have hcT : L.curW s3 ∈ T := h3.curT
        refine hP2.step (hP2.1.keep' (Or.inl ea) ec ei ?_ ?_) (Or.inl ea) ec fun _ => ei
        · rw [stA_eq]; exact fk _ hcT _ (by simp) (by simp)
        · rw [inqA_eq]; exact fk _ hcT _ (by simp) (by simp)
      · intro s4 i' Q' R' h4 hi' hP4
        have hcT : L.curW s4 ∈ T := h4.curT
        obtain ⟨ea, ec, ei, f1, f2⟩ := wr_tcb_keys (K := 3464#u64) (v := 0#u64) h4.tcbs hi' (h4.nodes _ h4.cur)
          (by simp) (by simp) (by simp) (by simp)
        exact hP4.step (hP4.1.keep' (Or.inl ea) ec ei (f1 _ hcT) (f2 _ hcT)) (Or.inl ea) ec fun _ => ei
      · intro s5 s6 Q' R' h5 _ e hP5
        have hf := sched.reschedule_required.inv s5 Q' R' h5
        rw [e] at hf
        simp only [WP.spec_ok] at hf
        have h1 : L.actionW s6 = 1#u64 := hf.2.1
        exact ⟨fun h0 => absurd (h1 ▸ h0) (by decide), fun h0 => absurd (h1 ▸ h0) (by decide)⟩
      · intro s1 a1 r' Q' R' h1 _ ec ei ea fr hP1
        have hcT : L.curW s1 ∈ T := h1.curT
        exact hP1.step (hP1.1.keep' (Or.inl ea) ec ei (fr _ hcT).1 (fr _ hcT).2) (Or.inl ea) ec fun _ => ei
    · exact (WP.spec_ok _).2 hP
  exact spec_of_eq (r := r) key he

/-- **`send_ipc` keeps `SchedAct`** (`send_ipc.schedAct` with `hDonS` discharged). -/
theorem endpoint.send_ipc.schedAct' {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64}
    {G : S → Prop} (hxf : XferOKA st ar T Cs Ω H Sg Rp Scs Nt Z U G) (s : S) (a : A) (blocking do_call : Bool)
    (badge : U64) (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (hG : ∀ s1, H e = some .ep → (L.epState s e = 1#u64 ∨ L.epState s e = 2#u64) →
      endpoint.ep_dequeue st s e (L.epQ s e).head = ok s1 → G s1)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hU : UserOK st T Cs Ω H U s)
    (hc : CanBlock st T Ac s t) (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64)
    (hH : H e = some .ep) (hRV : RunVcpuInv st T s) (hs : SchedAct st s) (hcur : L.actionW s = 0#u64 → L.curW s = t) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SchedAct st s' ⦄ :=
  endpoint.send_ipc.schedAct hA hxf s a blocking do_call badge can_grant can_grant_reply can_donate t e Q R hG h hB hX hS hSg hU hc
    hdon hH hRV hs hcur fun hcd s3 i r hP3 hdT hdt hdi he hP =>
      SAK.donate hA s a can_donate t (L.epQ s e).head Q R hc hdon hdi hdt hdT i s3 r hP3 hcd he hP

end

end Fl4ProofsA64.P1
