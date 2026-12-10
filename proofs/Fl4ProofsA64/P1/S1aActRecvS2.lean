import Fl4ProofsA64.P1.S1aActIpcR3

/-!
P1 (aarch64, A64-P1 Wave-29 slot 4): **`receive_from_sender` keeps `SchedAct` without `XferOK`.**

* **`PC.of_xferPost`**: one transfer call with `XferPost` keeps `PC` (the current thread's `STATE` / `INQ`, action, current, idle).
* **`endpoint.receive_from_sender.schedActC`**: `receive_from_sender.schedAct'` over `ipcPXC`: the transfer premise `hXfer` speaks only of
  **this** call (from the state `ep_dequeue` leaves) and concludes `XferPost`, the conclusion of `do_ipc_transfer.xferCall`.

No `[S]`. `hXfer` is the call's own post, not a new premise kind. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

/-- **One transfer call keeps `PC`.** -/
theorem PC.of_xferPost {t0 : U64} {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s s' : S}
    (hc : L.curW s ∈ T) (x : XferPost st T Cs Ω H Sg Rp Scs Nt Z Ac X Q R s s') (hP : PC st t0 s) : PC st t0 s' := by
  obtain ⟨-, -, -, -, -, ea, ec, ei, f, -⟩ := x
  refine hP.of_frames (Or.inl ea) ec ei ?_ ?_
  · rw [stA_eq]; exact f _ hc _ (by simp) (by simp) (by simp) (by simp)
  · rw [inqA_eq]; exact f _ hc _ (by simp) (by simp) (by simp) (by simp)

/-- **`receive_from_sender` keeps `SchedAct`, from one transfer call** (module docstring). -/
theorem endpoint.receive_from_sender.schedActC {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    {U : Set U64} (s : S) (a : A) (thread e reply : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (hXfer : ∀ (X : Set U64) (s1 : S) (a1 : A) (badge : U64) (grant : Bool),
      endpoint.ep_dequeue st s e (L.epQ s e).head = ok s1 → SchedQueuesInvX st T Cs Ω H X s1 Q R →
      BoundInv st T Ac s1 → XInv st T Cs Ω Sg Rp Scs Nt Z s1 → SCsOK st T Ω Sg Scs Z Ac s1 → SgOK st Ω Sg s1 →
      UserOK st T Cs Ω H U s1 →
      ipc.do_ipc_transfer st ar s1 a1 (L.epQ s e).head e badge grant thread
        ⦃ s2 => XferPost st T Cs Ω H Sg Rp Scs Nt Z Ac X Q R s1 s2 ⦄)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hU : UserOK st T Cs Ω H U s)
    (hc : CanBlock st T Ac s thread)
    (hH : H e = some .ep) (hst : L.epState s e ≠ 0#u64 ∧ L.epState s e ≠ 2#u64)
    (hr : reply ≠ 0#u64 → reply ∈ Rp ∧ (L.mem s (rTcbA reply) = 0#u64 ∨ L.mem s (rTcbA reply) = thread))
    (hRV : RunVcpuInv st T s) (hvm : L.mem s (stA thread) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s) :
    endpoint.receive_from_sender st ar s a thread e reply ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      SchedAct st s' ⦄ := by
  have hst1 : L.epState s e = 1#u64 := by
    rcases ep_state3 h hH with e0 | e0 | e0
    · exact absurd e0 hst.1
    · exact e0
    · exact absurd e0 hst.2
  obtain ⟨-, -, hds, -⟩ := ep_head h hH (Or.inl rfl) hst1
  have hds := hds rfl
  have hcur : CurNeW st (L.epQ s e).head s := fun h0 _ =>
    SchedAct.curNe (t := (L.epQ s e).head) hs hB (by rw [hds]; exact Or.inl rfl) h0
  refine WP.spec_mono (endpoint.receive_from_sender.ipcPXC hA (L.epQ s e).head (PC st (L.epQ s e).head)
    (fun s e hd Q R h hdT hH hhd hds hbe hP => PC.ep_dequeue s e hd Q R h hdT hds hbe hP)
    (fun X s t Q R h hB hX hS hSg ht _ hP => PC.unblock_sporadic s t h hB hX hS hSg ht hP)
    (fun X s a hd thread reply cd Q R h hB hX hS hSg hdT hds hc hne h0 hrp hrt hrv hXc hx hq hr' ha hi hcold hcA hP =>
      PC.reply_push hA s a hd thread reply cd Q R h hXc hx hB hX hS hSg hdT hq hr' ha hi hcold hrp h0 hrt hc.mem hne hc.nq
        hc.nr hc.na hc.ni hcA hrv hP)
    (fun X s t v Q R h ht _ hP => PC.set_thread_state s t v h ht hP)
    (fun s t Q R h hB hSg ht hrun hsc ht0 hP => PC.possible_switch_to s t Q R h hB hSg ht hrun hsc ht0 hP)
    s a thread e reply Q R
    (fun X s1 a1 badge grant eq1 h1 hB1 hX1 hS1 hSg1 hU1 hP1 =>
      WP.spec_mono (hXfer X s1 a1 badge grant eq1 h1 hB1 hX1 hS1 hSg1 hU1) fun _ x =>
        ⟨x, PC.of_xferPost h1.curT x hP1⟩)
    h hB hX hS hSg hU hc hH hst hr hRV hvm rfl ⟨hs, hcur⟩) fun _ hh => ⟨hh.1, hh.2.1⟩

end

end Fl4ProofsA64.P1
