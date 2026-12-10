import Fl4ProofsA64.P1.S1aActIpcS3

/-!
P1 (aarch64, A64-P1 Wave-29 slot 4): **`send_ipc` keeps `SchedAct` without `XferOKA`.**

* **`endpoint.send_ipc.schedActC`**: `send_ipc.schedAct'` over `schedActG2C`: the transfer premise `hXfer` speaks only of **this** call (from
  the state `ep_dequeue` leaves, on a receiving endpoint) and concludes `XferPost`, the conclusion of `do_ipc_transfer.xferCall`. The donation
  hook is `SAK.donate`, `reply_push` is `reply_push.schedAct`.

No `[S]`. `hXfer` is the call's own post, not a new premise kind. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

/-- **`send_ipc` keeps `SchedAct`, from one transfer call** (module docstring). Call condition `hcur`: the sender is the current thread at
the resume action. -/
theorem endpoint.send_ipc.schedActC {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64}
    (s : S) (a : A) (blocking do_call : Bool)
    (badge : U64) (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (hXfer : L.epState s e = 2#u64 → ∀ (X : Set U64) (s1 : S),
      endpoint.ep_dequeue st s e (L.epQ s e).head = ok s1 → SchedQueuesInvX st T Cs Ω H X s1 Q R →
      BoundInv st T Ac s1 → XInv st T Cs Ω Sg Rp Scs Nt Z s1 → SCsOK st T Ω Sg Scs Z Ac s1 → SgOK st Ω Sg s1 →
      UserOK st T Cs Ω H U s1 →
      ipc.do_ipc_transfer st ar s1 a t e badge can_grant (L.epQ s e).head
        ⦃ s2 => XferPost st T Cs Ω H Sg Rp Scs Nt Z Ac X Q R s1 s2 ⦄)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hU : UserOK st T Cs Ω H U s)
    (hc : CanBlock st T Ac s t) (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64)
    (hH : H e = some .ep) (hRV : RunVcpuInv st T s) (hs : SchedAct st s) (hcur : L.actionW s = 0#u64 → L.curW s = t) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SchedAct st s' ⦄ := by
  have ht := hc.mem
  have hcurN : L.epState s e = 2#u64 → L.actionW s = 0#u64 → L.curW s ≠ (L.epQ s e).head := fun e0 h0 hcc => by
    obtain ⟨-, -, -, hds⟩ := ep_head h hH (Or.inr rfl) e0
    have hds := hds rfl
    exact hc.nb (by rw [← hcc.symm.trans (hcur h0), hds]; exact Or.inr (Or.inl rfl))
  refine WP.spec_mono (endpoint.send_ipc.schedActG2C hA s a blocking do_call badge can_grant can_grant_reply can_donate t e Q R
    h hB hX hS hSg hU hc hdon hH hRV hs hcurN
    (fun hcd s3 i r hP3 hdT hdt hdi he hP =>
      SAK.donate hA s a can_donate t (L.epQ s e).head Q R hc hdon hdi hdt hdT i s3 r hP3 hcd he hP)
    (fun e0 X s1 eq1 h1 hB1 hX1 hS1 hSg1 hU1 hP1 => by
      refine WP.spec_mono (hXfer e0 X s1 eq1 h1 hB1 hX1 hS1 hSg1 hU1) fun s2 x => ⟨x, ?_⟩
      obtain ⟨-, -, -, -, -, ea, ec, ei, f, -⟩ := x
      have hc1 : L.curW s1 ∈ T := h1.curT
      refine hP1.step (hP1.1.keep' (Or.inl ea) ec ei ?_ ?_) (Or.inl ea) ec fun _ => ei
      · rw [stA_eq]; exact f _ hc1 _ (by simp) (by simp) (by simp) (by simp)
      · rw [inqA_eq]; exact f _ hc1 _ (by simp) (by simp) (by simp) (by simp))
    ?_) fun _ hh => hh.1
  intro s3 cd i r hP3 hi hdT' hdt' hdi he hp
  obtain ⟨X3, h3, hB3, hX3, hS3, hSg3, hXc3, hx3, hnr3, hz3, hin3, hpu3, st3, iq3, sc3, na3, ei3, shd3, rv3⟩ := hP3
  obtain ⟨hdX, hiR, hiz⟩ := hpu3 hi
  have hi0 : i ≠ 0#u64 := by simpa using hi
  have hnb3 : ¬ Blocked (L.mem s3 (stA t)) := by rw [st3]; exact hc.nb
  have htq3 : (L.mem s3 (inqA t) &&& sched.Q_QUEUED) = 0#u64 := by rw [iq3]; exact hc.nq
  have htr3 : (L.mem s3 (inqA t) &&& sched.Q_RELEASE) = 0#u64 := by rw [iq3]; exact hc.nr
  have hidle3 : L.idleW s3 ≠ t := by rw [ei3]; exact hc.ni
  have hnrp3 : L.mem s3 (stA t) ≠ sched.TS_BLOCKED_ON_REPLY := by rw [st3]; exact hc.nrp
  have hcold3 : L.mem s3 (stA t) ≠ sched.TS_BLOCKED_ON_REPLY ∧ L.mem s3 (stA t) ≠ sched.TS_BLOCKED_ON_RECV :=
    ⟨hnrp3, fun e' => hnb3 (Or.inr (Or.inl e'))⟩
  obtain ⟨dq, dr, da⟩ := blocked_out h3 hdT' hnr3
  have htA3 : L.mem s3 (scA t) ≠ 0#u64 → L.mem s3 (scA t) ∈ Ac := fun h0 => by
    rw [sc3] at h0 ⊢; exact hc.ac h0
  have hcur3 : L.actionW s3 = 0#u64 → L.curW s3 = t := fun h0 => by
    obtain ⟨a0, c0, -⟩ := hp.2 h0
    rw [c0]; exact hcur a0
  have key := spec_of_eq (ipc.reply_push.schedAct hA s3 a t (L.epQ s e).head i cd Q R h3
    (fun y hy => absurd (hXc3 y hy ▸ hy) hdX) (Or.inr hnb3) hB3 hX3 hS3 hSg3 ht htq3 htr3 na3 hidle3 hcold3 hiR hi0 hiz hdT'
    hdt' dq dr da (by rw [ei3]; exact hdi) htA3 rv3 hp.1 hcur3) he
  exact hp.step key.1 key.2.2.2 key.2.1 key.2.2.1

end

end Fl4ProofsA64.P1
