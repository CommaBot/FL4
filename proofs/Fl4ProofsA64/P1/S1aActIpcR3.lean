import Fl4ProofsA64.P1.S1aActIpcR2
import Fl4ProofsA64.P1.S1aActDon
import Fl4ProofsA64.P1.S1aActPush

/-!
P1 (aarch64, A64-P1 Wave-28 slot 3): **`receive_from_sender` keeps `SchedAct` with no `[S]` premise.**

* `PC.reply_push`: `ipc.reply_push` keeps `PC st t0` when its caller is not current (`CurNeW`), by `ipc.reply_push.ipcAP` with
  `P := PC st t0`; `hWΩ` (an `Ω` write: `SchedAct.wrΩ` and the node frames), `hBr` (`set_blocked_on_reply.schedAct` and its key frames),
  `hDn` (`PC.donate_hook` over `schedcontext.donate.schedActP`).
* **`endpoint.receive_from_sender.schedAct'`**: `receive_from_sender.schedAct` with its `[S] hRP` discharged by `PC.reply_push` (the hook
  `hRP` of `receive_from_sender.ipcP` now carries the `ipc.reply_push.ipcAP` facts). No new premise; new file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

/-- **`reply_push` keeps `PC st t0`.** -/
theorem PC.reply_push {t0 : U64} {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {X : Set U64} (s : S) (a : A)
    (caller callee r : U64) (can_donate : Bool) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hXc : ExcT X caller)
    (hx : caller ∈ X ∨ ¬ Blocked (L.mem s (stA caller)))
    (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s) (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s)
    (hcl : caller ∈ T) (hcq : (L.mem s (inqA caller) &&& sched.Q_QUEUED) = 0#u64)
    (hcr : (L.mem s (inqA caller) &&& sched.Q_RELEASE) = 0#u64) (hca : L.actionW s ≠ caller)
    (hci : L.idleW s ≠ caller)
    (hcold : L.mem s (stA caller) ≠ sched.TS_BLOCKED_ON_REPLY ∧ L.mem s (stA caller) ≠ sched.TS_BLOCKED_ON_RECV)
    (hr : r ∈ Rp) (hr00 : r ≠ 0#u64) (hr0 : L.mem s (rTcbA r) = 0#u64)
    (hce : callee ∈ T) (hne : callee ≠ caller) (heq : (L.mem s (inqA callee) &&& sched.Q_QUEUED) = 0#u64)
    (her : (L.mem s (inqA callee) &&& sched.Q_RELEASE) = 0#u64) (hea : L.actionW s ≠ callee)
    (hcei : L.idleW s ≠ callee)
    (hcA : L.mem s (scA caller) ≠ 0#u64 → L.mem s (scA caller) ∈ Ac)
    (hcrv : L.mem s (runVcpuA callee) = 0#u64) (hP : PC st t0 s) :
    Pres (PC st t0) Prod.fst (ipc.reply_push st ar s a caller callee r can_donate) := by
  intro Q' hQ
  have hO := hX.1
  obtain ⟨hrΩ, -⟩ := objs_omega hO hSg.sub
  refine WP.spec_mono (WP.spec_and hQ (ipc.reply_push.ipcAP hA s a caller callee r can_donate Q R h hXc hx hB hX hS hSg hcl hcq
    hcr hca hci hcold hr hr00 hr0 hce hne heq her hea hcei hcA hcrv (PC st t0) hP ?_ ?_ ?_)) fun r' hh => ⟨hh.1, hh.2.2.2.2⟩
  · -- a write of an `Ω` word
    intro X' s3 s4 b v Q' R' h3 hb e hP3
    subst e
    have hW := omega_wr (v := v) h3 hb
    have hN := h3.nodes _ h3.cur
    have hoo := h3.omega _ hb
    have hn : ∀ o : U64, o.val < 4288 → L.nodeAt s3 (L.cpu s3) o ≠ b := fun o ho e => by
      have hv := nodeAt_val hN ho
      rw [e] at hv
      rcases hoo.2.2 _ h3.cur with h | h <;> omega
    have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
        L.mem (L.wr s3 b v) (L.nodeAt s3 (L.cpu s3) o) = L.mem s3 (L.nodeAt s3 (L.cpu s3) o) := fun o ho h8 =>
      L.mem_wr_ne hoo.1 (nodeAt_aligned hN ho h8) (fun e => hn o ho (UScalar.eq_of_val_eq e.symm))
    have ec : L.curW (L.wr s3 b v) = L.curW s3 := by
      unfold LawfulStore.curW
      simp only [LawfulStore.cpu_wr, nodeAt_wr]
      exact nd _ (by rw [curth0]; omega) (by rw [curth0])
    have ei : L.idleW (L.wr s3 b v) = L.idleW s3 := by
      unfold LawfulStore.idleW
      simp only [LawfulStore.cpu_wr, nodeAt_wr]
      exact nd _ (by rw [idle8]; omega) (by rw [idle8])
    exact ⟨SchedAct.wrΩ h3 hb hP3.1, CurNeW.of_frames hP3.2 (Or.inl hW.2.1) ec ei⟩
  · -- `set_blocked_on_reply`
    intro s2 h' hcl' he hP1
    have a2 := spec_of_eq (sched.set_blocked_on_reply.ipc s caller r Q R h hXc hx hB hX hS hSg hcl hcq hcr hca hci hcold hr hr00
      hr0 hcA) he
    have b2 := spec_of_eq (sched.set_blocked_on_reply.schedAct (L.wr s (rTcbA r) caller) caller r
      (omega_wr (v := caller) h (hrΩ r hr).1).1 hcl hP1.1) he
    refine ⟨b2, CurNeW.of_frames hP.2 ?_ a2.2.2.2.2.2.2.2.2.1 a2.2.2.2.2.2.2.2.2.2.1⟩
    rcases a2.2.2.2.2.2.2.2.1 with e | e
    · exact Or.inl e
    · exact Or.inr (by rw [e]; decide)
  · -- the donation
    intro s6 r' Q6 R6 h6 hB6 hX6 hS6 hSg6 hiS hce' hcl' hrv6 _ _ _ he hP6
    exact PC.donate_hook s a caller callee (fun s6 a sc dst c h hsc hdst hc hne hrv hs =>
      schedcontext.donate.schedActP hA s6 a sc dst c h hsc hdst hc hne hrv hs) hne s6 r' Q6 R6 h6 hB6 hX6 hS6 hSg6 hiS hce'
      hcl' hrv6 he hP6

/-- **`receive_from_sender` keeps `SchedAct`** (`receive_from_sender.schedAct` with `hRP` discharged). -/
theorem endpoint.receive_from_sender.schedAct' {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    {U : Set U64} {G : S → Prop} (hxf : XferOK st ar T Cs Ω H Sg Rp Scs Nt Z U G) (s : S) (a : A)
    (thread e reply : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (hG : ∀ s1, H e = some .ep → (L.epState s e = 1#u64 ∨ L.epState s e = 2#u64) →
      endpoint.ep_dequeue st s e (L.epQ s e).head = ok s1 → G s1)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hU : UserOK st T Cs Ω H U s)
    (hc : CanBlock st T Ac s thread)
    (hH : H e = some .ep) (hst : L.epState s e ≠ 0#u64 ∧ L.epState s e ≠ 2#u64)
    (hr : reply ≠ 0#u64 → reply ∈ Rp ∧ (L.mem s (rTcbA reply) = 0#u64 ∨ L.mem s (rTcbA reply) = thread))
    (hRV : RunVcpuInv st T s) (hvm : L.mem s (stA thread) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s) :
    endpoint.receive_from_sender st ar s a thread e reply ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      SchedAct st s' ⦄ :=   by
  have hst1 : L.epState s e = 1#u64 := by
    rcases ep_state3 h hH with e0 | e0 | e0
    · exact absurd e0 hst.1
    · exact e0
    · exact absurd e0 hst.2
  obtain ⟨hdT, hbe, hds, -⟩ := ep_head h hH (Or.inl rfl) hst1
  have hds := hds rfl
  have hcur : CurNeW st (L.epQ s e).head s := fun h0 _ =>
    SchedAct.curNe (t := (L.epQ s e).head) hs hB (by rw [hds]; exact Or.inl rfl) h0
  refine WP.spec_mono (endpoint.receive_from_sender.ipcPX hA hxf (L.epQ s e).head (PC st (L.epQ s e).head)
    (fun s e hd Q R h hdT hH hhd hds hbe hP => PC.ep_dequeue s e hd Q R h hdT hds hbe hP)
    (fun X s a snd ep badge grant rcv Q R hsnd hrcv h hB hX hS hSg hU hG hP =>
      PC.do_ipc_transfer hxf.toA s a snd ep badge grant rcv hsnd hrcv h hB hX hS hSg hU hG hP)
    (fun X s t Q R h hB hX hS hSg ht hP => PC.unblock_sporadic s t h hB hX hS hSg ht hP)
    (fun X s a hd thread reply cd Q R h hB hX hS hSg hdT hds hc hne h0 hrp hrt hrv hXc hx hq hr' ha hi hcold hcA hP =>
      PC.reply_push hA s a hd thread reply cd Q R h hXc hx hB hX hS hSg hdT hq hr' ha hi hcold hrp h0 hrt hc.mem hne hc.nq
        hc.nr hc.na hc.ni hcA hrv hP)
    (fun X s t v Q R h ht hP => PC.set_thread_state s t v h ht hP)
    (fun s t Q R h hB hSg ht hrun hsc ht0 hP => PC.possible_switch_to s t Q R h hB hSg ht hrun hsc ht0 hP)
    s a thread e reply Q R hG h hB hX hS hSg hU hc hH hst hr hRV hvm rfl ⟨hs, hcur⟩) fun _ hh => ⟨hh.1, hh.2.1⟩

end

end Fl4ProofsA64.P1
