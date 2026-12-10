import Fl4ProofsA64.P1.S1aActIpcS
import Fl4ProofsA64.P1.S1aActPush
import Fl4ProofsA64.P1.S1aActPst

/-!
P1 (aarch64, A64-P1 Wave-27 slot 5): **`SchedAct` through the whole of `endpoint.send_ipc`**.

* The blocking arms (idle or sending endpoint) are `send_ipc.block.schedAct` (S1aActIpcS).
* The receiving arm is `send_ipc.rcvAP` (QueueXferA) with the carried predicate **`SAK s`**:
  `SchedAct s' ∧ (action s' = 0 → action s = 0 ∧ cur s' = cur s ∧ idle s' = idle s)`. `SAK.step` builds it from a step's key frames.
  Each hook is a step lemma: `hDq` by `ep_dequeue.inv`, `hXf` by `do_ipc_transfer`'s post, `hUl` by `reply_unlink.inv` (the receiver is not current:
  `hcur` and `hd ≠ t`), `hPush` by `ipc.reply_push.schedAct` (S1aActPush).

Call condition (not a premise of the kernel): **`hcur : action = 0 → cur = t`**, the sender is the current thread at the resume action (both call paths of
`send_ipc`: the syscall one and the fault one).

Named premises of `send_ipc.schedAct` that are not proved here, marked **[S]** (to the `rcvAP` hooks, in their exact hook form): see the theorem.
No new [J] / [W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

variable (st) in
/-- The predicate `send_ipc.schedAct` carries along the receiving arm (relative to the entry state `s0`). -/
def SAK (s0 s : S) : Prop :=
  SchedAct st s ∧ (L.actionW s = 0#u64 → L.actionW s0 = 0#u64 ∧ L.curW s = L.curW s0 ∧ L.idleW s = L.idleW s0)

theorem SAK.refl (s : S) (hs : SchedAct st s) : SAK st s s := ⟨hs, fun h0 => ⟨h0, rfl, rfl⟩⟩

/-- One more step: `SchedAct`, the action stays or leaves `0`, the current thread is kept, the idle thread at action `0`. -/
theorem SAK.step {s0 s1 s2 : S} (hP : SAK st s0 s1) (hs2 : SchedAct st s2)
    (ea : L.actionW s2 = L.actionW s1 ∨ L.actionW s2 ≠ 0#u64) (ec : L.curW s2 = L.curW s1)
    (ei : L.actionW s2 = 0#u64 → L.idleW s2 = L.idleW s1) : SAK st s0 s2 := by
  refine ⟨hs2, fun h0 => ?_⟩
  rcases ea with e | e
  · obtain ⟨a, c, i⟩ := hP.2 (e ▸ h0)
    exact ⟨a, ec.trans c, (ei h0).trans i⟩
  · exact absurd h0 e

/-- A `KeepT` step (the state write of `set_thread_state t`): the current thread is kept, the action stays or becomes `1`. -/
theorem SAK.ofK {Cs Rp Scs Nt : Set U64} {s0 s1 s2 : S} {t : U64} (hP : SAK st s0 s1) (hs2 : SchedAct st s2)
    (k : KeepT st T Cs Rp Scs Nt t s1 s2) : SAK st s0 s2 :=
  hP.step hs2 (k.act.imp id fun e => by rw [e]; decide) k.curW fun _ => k.idleW

/-- **`schedActG2C` with a second carried predicate `W`** (Rule R, W31): `W` holds at the start, follows every step that keeps
the current thread (`hKeep`), the blocking arms keep it (`hWblk`) and the three hooks keep it. `schedActG2C` is the instance
`W := True`. -/
theorem endpoint.send_ipc.schedActG2CW {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64}
    (s : S) (a : A) (blocking do_call : Bool)
    (badge : U64) (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hU : UserOK st T Cs Ω H U s)
    (hc : CanBlock st T Ac s t) (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64)
    (hH : H e = some .ep) (hRV : RunVcpuInv st T s) (hs : SchedAct st s) (hcurN : L.epState s e = 2#u64 → L.actionW s = 0#u64 → L.curW s ≠ (L.epQ s e).head)
    (W : S → Prop) (hW : W s) (hKeep : ∀ s1 s2 : S, L.curW s2 = L.curW s1 → W s1 → W s2)
    (hWblk : L.epState s e ≠ 2#u64 →
      endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e ⦃ s' _ => W s' ⦄)
    (hDonS : can_donate = true → ∀ (s3 : S) (i : U64) (r : S × A),
          SndRcvP3 st T Cs Ω H Sg Rp Scs Nt Ac Z Q R s t (L.epQ s e).head i s3 →
          (L.epQ s e).head ∈ T → (L.epQ s e).head ≠ t → L.idleW s ≠ (L.epQ s e).head →
          (do let i2 ← obj.Tcb.sc st (L.epQ s e).head s3
              if i2 = 0#u64 then do
                  let i3 ← obj.Tcb.sc st t s3
                  schedcontext.donate st ar s3 a i3 (L.epQ s e).head
                else ok (s3, a) : Result (S × A)) = ok r → SAK st s s3 → W s3 → SAK st s r.1 ∧ W r.1)
    (hXferC : L.epState s e = 2#u64 → ∀ (X : Set U64) (s1 : S), endpoint.ep_dequeue st s e (L.epQ s e).head = ok s1 →
      SchedQueuesInvX st T Cs Ω H X s1 Q R → BoundInv st T Ac s1 → XInv st T Cs Ω Sg Rp Scs Nt Z s1 →
      SCsOK st T Ω Sg Scs Z Ac s1 → SgOK st Ω Sg s1 → UserOK st T Cs Ω H U s1 → SAK st s s1 → W s1 →
      ipc.do_ipc_transfer st ar s1 a t e badge can_grant (L.epQ s e).head
        ⦃ s2 => XferPost st T Cs Ω H Sg Rp Scs Nt Z Ac X Q R s1 s2 ∧ SAK st s s2 ∧ W s2 ⦄)
    (hPush : ∀ (s3 : S) (cd : Bool) (i : U64) (r : S × A),
      SndRcvP3 st T Cs Ω H Sg Rp Scs Nt Ac Z Q R s t (L.epQ s e).head i s3 →
      (i != 0#u64) = true → (L.epQ s e).head ∈ T → (L.epQ s e).head ≠ t → L.idleW s ≠ (L.epQ s e).head →
      ipc.reply_push st ar s3 a t (L.epQ s e).head i cd = ok r → SAK st s s3 → W s3 → SAK st s r.1 ∧ W r.1) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SchedAct st s' ∧ (blocking = true → (L.actionW s = 0#u64 → L.idleW s ≠ L.curW s → L.curW s ≠ t) →
        (L.actionW s' = 0#u64 → L.idleW s' ≠ L.curW s' → L.curW s' ≠ t)) ∧ W s' ⦄ := by
  have ht := hc.mem
  rcases ep_state3 h hH with e0 | e0 | e0
  · exact WP.spec_mono (WP.spec_and (WP.spec_and (endpoint.send_ipc.block.schedAct' ar s a blocking do_call badge can_grant can_grant_reply
      can_donate t e Q R h (fun _ => hc) hH (Or.inl e0) hs) (endpoint.send_ipc.block ar s a blocking do_call badge can_grant
      can_grant_reply can_donate t e Q R h hB hX hS hSg (fun _ => hc) hH (Or.inl e0)))
      (hWblk (by rw [e0]; decide))) fun _ hh => ⟨hh.1.1.1, fun hbl _ h0 _ => hh.1.1.1.curNe hh.1.2.2.1 (Or.inl (hh.1.1.2 hbl)) h0, hh.2⟩
  · exact WP.spec_mono (WP.spec_and (WP.spec_and (endpoint.send_ipc.block.schedAct' ar s a blocking do_call badge can_grant can_grant_reply
      can_donate t e Q R h (fun _ => hc) hH (Or.inr e0) hs) (endpoint.send_ipc.block ar s a blocking do_call badge can_grant
      can_grant_reply can_donate t e Q R h hB hX hS hSg (fun _ => hc) hH (Or.inr e0)))
      (hWblk (by rw [e0]; decide))) fun _ hh => ⟨hh.1.1.1, fun hbl _ h0 _ => hh.1.1.1.curNe hh.1.2.2.1 (Or.inl (hh.1.1.2 hbl)) h0, hh.2⟩
  obtain ⟨hdT, hbe, -, hds⟩ := ep_head h hH (Or.inr rfl) e0
  have hds := hds rfl
  have hdt : (L.epQ s e).head ≠ t := fun e' => hc.nb (by rw [← e', hds]; exact Or.inr (Or.inl rfl))
  have hcT : L.curW s ∈ T := h.curT
  have hT := h.tcbs
  have hta := hT t ht
  have hInact : ∀ (s3 : S) (i : U64) (r : S × A), SndRcvP3 st T Cs Ω H Sg Rp Scs Nt Ac Z Q R s t (L.epQ s e).head i s3 →
          (L.epQ s e).head ∈ T → (L.epQ s e).head ≠ t → L.idleW s ≠ (L.epQ s e).head →
          (do let s5 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
              ok (s5, a) : Result (S × A)) = ok r → SAK st s s3 ∧ W s3 → SAK st s r.1 ∧ W r.1 := by
    intro s3 i r hP3 _ _ _ he ⟨hP, hw⟩
    obtain ⟨X3, h3, hB3, hX3, hS3, hSg3, hXc3, hx3, hnr3, hz3, hin3, hpu3, st3, iq3, sc3, na3, ei3, shd3, rv3⟩ := hP3
    have hnb3 : ¬ Blocked (L.mem s3 (stA t)) := by rw [st3]; exact hc.nb
    have htq3 : (L.mem s3 (inqA t) &&& sched.Q_QUEUED) = 0#u64 := by rw [iq3]; exact hc.nq
    have htr3 : (L.mem s3 (inqA t) &&& sched.Q_RELEASE) = 0#u64 := by rw [iq3]; exact hc.nr
    have hnrp3 : L.mem s3 (stA t) ≠ sched.TS_BLOCKED_ON_REPLY := by rw [st3]; exact hc.nrp
    have hnt3 : ∀ r ∈ Rp, L.mem s3 (rTcbA r) ≠ t :=
      hX3.noref hta hnrp3 (fun e' => hnb3 (Or.inr (Or.inl e')))
    have key : (do let s5 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
                   ok (s5, a) : Result (S × A)) ⦃ r => SAK st s r.1 ∧ W r.1 ⦄ := by
      refine WP.spec_bind (WP.spec_and (sts_all s3 t _ Q R h3 hB3 hX3 hS3 hSg3 ht not_blocked_inactive inactive_ne (Or.inr hnb3)
        hnt3 ⟨fun c hc' p hp hm => absurd hm (h3.notQ ht htq3 hc' hp), fun c hc' hm => absurd hm (h3.notR ht htr3 hc'),
          fun e' => absurd e' na3⟩) (sched.set_thread_state.schedAct s3 t sched.TS_INACTIVE h3 ht hP.1)) fun s4 hh => ?_
      obtain ⟨⟨-, -, -, -, -, -, k4⟩, hs4⟩ := hh
      exact (WP.spec_ok _).2 ⟨SAK.ofK hP hs4 k4, hKeep _ _ k4.curW hw⟩
    exact spec_of_eq (r := r) key he
  have hTail : ∀ (s4 : S) (a1 : A) (r : S × A), (L.epQ s e).head ∈ T → (L.epQ s e).head ≠ t → L.idleW s ≠ (L.epQ s e).head →
          SndRcvP4 st T Cs Ω H Sg Rp Scs Nt Ac Z (L.epQ s e).head s4 →
          (do let s5 ← sched.set_thread_state st s4 (L.epQ s e).head sched.TS_RUNNING
              let s6 ← endpoint.unblock_sporadic st s5 (L.epQ s e).head
              let s7 ← sched.possible_switch_to st s6 (L.epQ s e).head
              ok (s7, a1) : Result (S × A)) = ok r → SAK st s s4 ∧ W s4 → SAK st s r.1 ∧ W r.1 := by
    intro s4 a1 r hdT hdt _ hP4 he ⟨hP, hw⟩
    obtain ⟨X4, ⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4, hXc4, hx4, hnr4, hdA4⟩ := id hP4
    have hd0 : (L.epQ s e).head ≠ 0#u64 := fun e2 => notT_small hT (by simp) (e2 ▸ hdT)
    have key : (do let s5 ← sched.set_thread_state st s4 (L.epQ s e).head sched.TS_RUNNING
                   let s6 ← endpoint.unblock_sporadic st s5 (L.epQ s e).head
                   let s7 ← sched.possible_switch_to st s6 (L.epQ s e).head
                   ok (s7, a1) : Result (S × A)) ⦃ r => SAK st s r.1 ∧ W r.1 ⦄ := by
      refine WP.spec_bind (WP.spec_and (sts_all s4 (L.epQ s e).head _ Q4 R4 h4 hB4 hX4 hS4 hSg4 hdT not_blocked_running running_ne hx4 hnr4
        ⟨fun _ _ _ _ _ => runnable_running, fun _ _ _ => runnable_running, fun _ => runnable_running⟩)
        (sched.set_thread_state.schedAct s4 (L.epQ s e).head sched.TS_RUNNING h4 hdT hP.1)) fun s5 hh => ?_
      obtain ⟨⟨h5, hB5, hX5, hS5, hSg5, e5, k5⟩, hs5⟩ := hh
      have P5 : SAK st s s5 := SAK.ofK hP hs5 k5
      have h5' := h5.congrX (excT_congr hXc4)
      refine WP.spec_bind (WP.spec_and (endpoint.unblock_sporadic.all s5 (L.epQ s e).head h5' hB5 hX5 hS5 hSg5 hdT)
        (endpoint.unblock_sporadic.schedAct s5 (L.epQ s e).head Q4 R4 h5' hB5 hX5 hS5 hSg5 hdT hs5)) fun s6 hh => ?_
      obtain ⟨⟨h6, hB6, hX6, hS6, hSg6, ea6, ec6, ei6, f6, -⟩, hs6⟩ := hh
      have P6 : SAK st s s6 := P5.step hs6 (Or.inl ea6) ec6 fun _ => ei6
      have e6 : L.mem s6 (stA (L.epQ s e).head) = sched.TS_RUNNING := by
        rw [stA_eq, f6 _ hdT _ (by simp) (by simp), ← stA_eq]; exact e5
      have sc6 : L.mem s6 (scA (L.epQ s e).head) = L.mem s4 (scA (L.epQ s e).head) := by
        rw [scA_eq, f6 _ hdT _ (by simp) (by simp), ← scA_eq]; exact k5.scf hdT
      have hrun : Runnable (L.mem s6 (stA (L.epQ s e).head)) := by rw [e6]; exact runnable_running
      have hta6 : L.mem s6 (scA (L.epQ s e).head) ≠ 0#u64 → L.mem s6 (scA (L.epQ s e).head) ∈ Ac :=
        fun h0 => by rw [sc6] at h0 ⊢; exact hdA4 h0
      refine WP.spec_bind (WP.spec_and (WP.spec_and
        (sched.possible_switch_to.sch s6 (L.epQ s e).head Q4 R4 h6 hB6 hSg6 hdT hrun hta6)
        (sched.possible_switch_to.inq s6 (L.epQ s e).head Q4 R4 h6 hB6 hSg6 hdT hrun hta6))
        (sched.possible_switch_to.schedAct' s6 (L.epQ s e).head Q4 R4 h6 hB6 hSg6 hdT hrun hta6 hs6 fun h0 _ => by
          obtain ⟨a0, c0, -⟩ := P6.2 h0
          rw [c0]; exact hcurN e0 a0)) fun s7 hh => ?_
      obtain ⟨⟨⟨p7, ec7, -⟩, -, a7⟩, hs7⟩ := hh
      refine (WP.spec_ok _).2 ⟨P6.step hs7 ?_ ec7 fun _ => p7.fr.idle, hKeep _ _ (ec7.trans (ec6.trans k5.curW)) hw⟩
      rcases a7 with e7 | e7 | e7
      · exact Or.inl e7
      · exact Or.inr (by rw [e7]; exact hd0)
      · exact Or.inr (by rw [e7]; decide)
    exact spec_of_eq (r := r) key he
  refine WP.spec_mono (endpoint.send_ipc.rcvAPC hA s a blocking do_call badge can_grant can_grant_reply can_donate t e Q R
    h hB hX hS hSg hU hc hdon hH hRV e0 (fun s' => SAK st s s' ∧ W s') ⟨SAK.refl s hs, hW⟩ ?_
    (fun X s1 eq1 h1 hB1 hX1 hS1 hSg1 hU1 hP1 => hXferC e0 X s1 eq1 h1 hB1 hX1 hS1 hSg1 hU1 hP1.1 hP1.2) ?_
    (fun s3 cd i r h1 h2 h3 h4 h5 he hP => hPush s3 cd i r h1 h2 h3 h4 h5 he hP.1 hP.2) hInact
    (fun hcd s3 i r hP3 hdT hdt hdi he hP => hDonS hcd s3 i r hP3 hdT hdt hdi he hP.1 hP.2) hTail) fun r hh => ?_
  · -- `ep_dequeue`
    intro s1 he hdT' hbe' hds' ⟨hP, hw⟩
    have he' : endpoint.ep_dequeue st s (L.mem s (blockA (L.epQ s e).head)) (L.epQ s e).head = ok s1 := by rw [hbe']; exact he
    obtain ⟨-, f, -, nd, -⟩ := spec_of_eq (endpoint.ep_dequeue.inv s (L.epQ s e).head Q R h hdT' (by simp)
      (Or.inr (Or.inl hds'))) he'
    have ea : L.actionW s1 = L.actionW s := nd _ (by rw [act_val]; omega) (by rw [act_val])
    have ec : L.curW s1 = L.curW s := nd _ (by rw [curth0]; omega) (by rw [curth0])
    have ei : L.idleW s1 = L.idleW s := nd _ (by rw [idle8]; omega) (by rw [idle8])
    refine ⟨hP.step (hP.1.keep' (Or.inl ea) ec ei ?_ ?_) (Or.inl ea) ec fun _ => ei, hKeep _ _ ec hw⟩
    · rw [stA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (by simp)
    · rw [inqA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (by simp)
  · -- `reply_unlink`
    intro X i s2 s3 h2 hO hsub hi hit hnrun hx hid2 hdT' he ⟨hP, hw⟩
    obtain ⟨-, -, k, -⟩ := spec_of_eq (ipc.reply_unlink.inv s2 i (L.epQ s e).head Q R h2 hdT' hO hsub hi hit hnrun hx) he
    have hne : L.actionW s2 = 0#u64 → L.curW s2 ≠ (L.epQ s e).head := fun h0 => by
      obtain ⟨a0, c0, -⟩ := hP.2 h0
      rw [c0]; exact hcurN e0 a0
    have ei : L.idleW s3 = L.idleW s2 := k.nd _ (Or.inr (Or.inl idle8))
    exact ⟨hP.step (hP.1.keepT h2.curT k hne) (k.act.imp id fun e' => by rw [e']; decide) k.curW fun _ => ei,
      hKeep _ _ k.curW hw⟩
  · obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hh ⊢
    refine ⟨hh.2.1.1, fun _ hCN h0 hid => ?_, hh.2.2⟩
    obtain ⟨a0, c0, i0⟩ := hh.2.1.2 h0
    rw [c0]
    exact hCN a0 (by rw [i0, c0] at hid; exact hid)


/-- **`send_ipc` keeps `SchedAct`, from one transfer call** (W29): `schedActG2` with `XferOKA` and the transfer hook replaced by
`rcvAPC`'s `hXferC` with `P := SAK st s`. -/
theorem endpoint.send_ipc.schedActG2C {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64}
    (s : S) (a : A) (blocking do_call : Bool)
    (badge : U64) (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hU : UserOK st T Cs Ω H U s)
    (hc : CanBlock st T Ac s t) (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64)
    (hH : H e = some .ep) (hRV : RunVcpuInv st T s) (hs : SchedAct st s) (hcurN : L.epState s e = 2#u64 → L.actionW s = 0#u64 → L.curW s ≠ (L.epQ s e).head)
    (hDonS : can_donate = true → ∀ (s3 : S) (i : U64) (r : S × A),
          SndRcvP3 st T Cs Ω H Sg Rp Scs Nt Ac Z Q R s t (L.epQ s e).head i s3 →
          (L.epQ s e).head ∈ T → (L.epQ s e).head ≠ t → L.idleW s ≠ (L.epQ s e).head →
          (do let i2 ← obj.Tcb.sc st (L.epQ s e).head s3
              if i2 = 0#u64 then do
                  let i3 ← obj.Tcb.sc st t s3
                  schedcontext.donate st ar s3 a i3 (L.epQ s e).head
                else ok (s3, a) : Result (S × A)) = ok r → SAK st s s3 → SAK st s r.1)
    (hXferC : L.epState s e = 2#u64 → ∀ (X : Set U64) (s1 : S), endpoint.ep_dequeue st s e (L.epQ s e).head = ok s1 →
      SchedQueuesInvX st T Cs Ω H X s1 Q R → BoundInv st T Ac s1 → XInv st T Cs Ω Sg Rp Scs Nt Z s1 →
      SCsOK st T Ω Sg Scs Z Ac s1 → SgOK st Ω Sg s1 → UserOK st T Cs Ω H U s1 → SAK st s s1 →
      ipc.do_ipc_transfer st ar s1 a t e badge can_grant (L.epQ s e).head
        ⦃ s2 => XferPost st T Cs Ω H Sg Rp Scs Nt Z Ac X Q R s1 s2 ∧ SAK st s s2 ⦄)
    (hPush : ∀ (s3 : S) (cd : Bool) (i : U64) (r : S × A),
      SndRcvP3 st T Cs Ω H Sg Rp Scs Nt Ac Z Q R s t (L.epQ s e).head i s3 →
      (i != 0#u64) = true → (L.epQ s e).head ∈ T → (L.epQ s e).head ≠ t → L.idleW s ≠ (L.epQ s e).head →
      ipc.reply_push st ar s3 a t (L.epQ s e).head i cd = ok r → SAK st s s3 → SAK st s r.1) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SchedAct st s' ∧ (blocking = true → (L.actionW s = 0#u64 → L.idleW s ≠ L.curW s → L.curW s ≠ t) →
        (L.actionW s' = 0#u64 → L.idleW s' ≠ L.curW s' → L.curW s' ≠ t)) ⦄ :=
  WP.spec_mono (endpoint.send_ipc.schedActG2CW hA s a blocking do_call badge can_grant can_grant_reply can_donate t e Q R
    h hB hX hS hSg hU hc hdon hH hRV hs hcurN (fun _ => True) trivial (fun _ _ _ _ => trivial)
    (fun e0 => by
      have h2 := endpoint.send_ipc.block ar s a blocking do_call badge can_grant can_grant_reply can_donate t e Q R h hB hX hS
        hSg (fun _ => hc) hH (by rcases ep_state3 h hH with x | x | x; exacts [Or.inl x, Or.inr x, absurd x e0])
      exact WP.spec_mono h2 fun _ _ => trivial)
    (fun hcd s3 i r hP3 hdT hdt hdi he hP _ => ⟨hDonS hcd s3 i r hP3 hdT hdt hdi he hP, trivial⟩)
    (fun e0 X s1 eq1 h1 hB1 hX1 hS1 hSg1 hU1 hP1 _ =>
      WP.spec_mono (hXferC e0 X s1 eq1 h1 hB1 hX1 hS1 hSg1 hU1 hP1) fun _ x => ⟨x.1, x.2, trivial⟩)
    (fun s3 cd i r h1 h2 h3 h4 h5 he hP _ => ⟨hPush s3 cd i r h1 h2 h3 h4 h5 he hP, trivial⟩))
    fun _ x => ⟨x.1, x.2.1⟩

/-- **`send_ipc` keeps `SchedAct` and the sender's non-currency, the message transfer and `reply_push` as hooks** (Rule R, W28: `schedActG` is the
instance for the sender being the current thread at the resume action, `schedActN` the one for a sender that is not). `hcurN`: the receiving arm's
head is not the current thread at the resume action. Post: `SchedAct`; and for a blocking send, the sender is not current at the resume
action afterwards if it was not before (blocked in `BLOCKED_ON_SEND`, or the frames of `SAK`). `hXf`, `hPush` are `send_ipc.rcvAP`'s hooks with `P := SAK st s`. -/
theorem endpoint.send_ipc.schedActG2 {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64}
    {G : S → Prop} (hxf : XferOKA st ar T Cs Ω H Sg Rp Scs Nt Z U G) (s : S) (a : A) (blocking do_call : Bool)
    (badge : U64) (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (hG : ∀ s1, H e = some .ep → (L.epState s e = 1#u64 ∨ L.epState s e = 2#u64) →
      endpoint.ep_dequeue st s e (L.epQ s e).head = ok s1 → G s1)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hU : UserOK st T Cs Ω H U s)
    (hc : CanBlock st T Ac s t) (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64)
    (hH : H e = some .ep) (hRV : RunVcpuInv st T s) (hs : SchedAct st s) (hcurN : L.epState s e = 2#u64 → L.actionW s = 0#u64 → L.curW s ≠ (L.epQ s e).head)
    (hDonS : can_donate = true → ∀ (s3 : S) (i : U64) (r : S × A),
          SndRcvP3 st T Cs Ω H Sg Rp Scs Nt Ac Z Q R s t (L.epQ s e).head i s3 →
          (L.epQ s e).head ∈ T → (L.epQ s e).head ≠ t → L.idleW s ≠ (L.epQ s e).head →
          (do let i2 ← obj.Tcb.sc st (L.epQ s e).head s3
              if i2 = 0#u64 then do
                  let i3 ← obj.Tcb.sc st t s3
                  schedcontext.donate st ar s3 a i3 (L.epQ s e).head
                else ok (s3, a) : Result (S × A)) = ok r → SAK st s s3 → SAK st s r.1)
    (hXf : ∀ (X : Set U64) (s1 s2 : S), SchedQueuesInvX st T Cs Ω H X s1 Q R → BoundInv st T Ac s1 →
      XInv st T Cs Ω Sg Rp Scs Nt Z s1 → SCsOK st T Ω Sg Scs Z Ac s1 → SgOK st Ω Sg s1 → UserOK st T Cs Ω H U s1 → G s1 →
      (L.epQ s e).head ∈ T → ipc.do_ipc_transfer st ar s1 a t e badge can_grant (L.epQ s e).head = ok s2 →
      SAK st s s1 → SAK st s s2)
    (hPush : ∀ (s3 : S) (cd : Bool) (i : U64) (r : S × A),
      SndRcvP3 st T Cs Ω H Sg Rp Scs Nt Ac Z Q R s t (L.epQ s e).head i s3 →
      (i != 0#u64) = true → (L.epQ s e).head ∈ T → (L.epQ s e).head ≠ t → L.idleW s ≠ (L.epQ s e).head →
      ipc.reply_push st ar s3 a t (L.epQ s e).head i cd = ok r → SAK st s s3 → SAK st s r.1) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SchedAct st s' ∧ (blocking = true → (L.actionW s = 0#u64 → L.idleW s ≠ L.curW s → L.curW s ≠ t) →
        (L.actionW s' = 0#u64 → L.idleW s' ≠ L.curW s' → L.curW s' ≠ t)) ⦄ :=
  endpoint.send_ipc.schedActG2C hA s a blocking do_call badge can_grant can_grant_reply can_donate t e Q R h hB hX hS hSg hU hc
    hdon hH hRV hs hcurN hDonS
    (fun e0 X s1 eq1 h1 hB1 hX1 hS1 hSg1 hU1 p1 => by
      have hdT := (ep_head h hH (Or.inr rfl) e0).1
      have g := hG s1 hH (Or.inr e0) eq1
      refine WP.spec_mono (spec_eq' (hxf _ _ _ _ s1 a t e badge can_grant _ hc.mem hdT h1 hB1 hX1 hS1 hSg1 hU1 g)) ?_
      rintro s2 ⟨eq2, h2, hB2, hX2, hS2, hSg2, f, -⟩
      exact ⟨⟨h2, hB2, hX2, hS2, hSg2, f.1, f.2.1, f.2.2.1, fun y hy K a b c d => f.2.2.2.2.1 y hy K a b c fun _ => d,
        f.2.2.2.2.2.1⟩, hXf X s1 s2 h1 hB1 hX1 hS1 hSg1 hU1 g hdT eq2 p1⟩)
    hPush

/-- **`send_ipc` keeps `SchedAct`, the message transfer and `reply_push` as hooks** (Rule R, W28: `endpoint.send_ipc.schedAct` below is the instance with `hXf` by `do_ipc_transfer`'s `XferOKA` and `hPush` by `ipc.reply_push.schedAct`). `hXf` and `hPush` are `send_ipc.rcvAP`'s hooks of the same name with `P := SAK st s`. Call condition `hcur`, **[S]** `hDonS` as for `schedAct`. -/
theorem endpoint.send_ipc.schedActG {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64}
    {G : S → Prop} (hxf : XferOKA st ar T Cs Ω H Sg Rp Scs Nt Z U G) (s : S) (a : A) (blocking do_call : Bool)
    (badge : U64) (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (hG : ∀ s1, H e = some .ep → (L.epState s e = 1#u64 ∨ L.epState s e = 2#u64) →
      endpoint.ep_dequeue st s e (L.epQ s e).head = ok s1 → G s1)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hU : UserOK st T Cs Ω H U s)
    (hc : CanBlock st T Ac s t) (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64)
    (hH : H e = some .ep) (hRV : RunVcpuInv st T s) (hs : SchedAct st s) (hcur : L.actionW s = 0#u64 → L.curW s = t)
    (hDonS : can_donate = true → ∀ (s3 : S) (i : U64) (r : S × A),
          SndRcvP3 st T Cs Ω H Sg Rp Scs Nt Ac Z Q R s t (L.epQ s e).head i s3 →
          (L.epQ s e).head ∈ T → (L.epQ s e).head ≠ t → L.idleW s ≠ (L.epQ s e).head →
          (do let i2 ← obj.Tcb.sc st (L.epQ s e).head s3
              if i2 = 0#u64 then do
                  let i3 ← obj.Tcb.sc st t s3
                  schedcontext.donate st ar s3 a i3 (L.epQ s e).head
                else ok (s3, a) : Result (S × A)) = ok r → SAK st s s3 → SAK st s r.1)
    (hXf : ∀ (X : Set U64) (s1 s2 : S), SchedQueuesInvX st T Cs Ω H X s1 Q R → BoundInv st T Ac s1 →
      XInv st T Cs Ω Sg Rp Scs Nt Z s1 → SCsOK st T Ω Sg Scs Z Ac s1 → SgOK st Ω Sg s1 → UserOK st T Cs Ω H U s1 → G s1 →
      (L.epQ s e).head ∈ T → ipc.do_ipc_transfer st ar s1 a t e badge can_grant (L.epQ s e).head = ok s2 →
      SAK st s s1 → SAK st s s2)
    (hPush : ∀ (s3 : S) (cd : Bool) (i : U64) (r : S × A),
      SndRcvP3 st T Cs Ω H Sg Rp Scs Nt Ac Z Q R s t (L.epQ s e).head i s3 →
      (i != 0#u64) = true → (L.epQ s e).head ∈ T → (L.epQ s e).head ≠ t → L.idleW s ≠ (L.epQ s e).head →
      ipc.reply_push st ar s3 a t (L.epQ s e).head i cd = ok r → SAK st s s3 → SAK st s r.1) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SchedAct st s' ⦄ := by
  have ht := hc.mem
  refine WP.spec_mono (endpoint.send_ipc.schedActG2 hA hxf s a blocking do_call badge can_grant can_grant_reply can_donate t e Q R hG
    h hB hX hS hSg hU hc hdon hH hRV hs ?_ hDonS hXf hPush) fun _ hh => hh.1
  intro e0 h0 hcc
  obtain ⟨hdT, hbe, -, hds⟩ := ep_head h hH (Or.inr rfl) e0
  have hds := hds rfl
  exact hc.nb (by rw [← hcc.symm.trans (hcur h0), hds]; exact Or.inr (Or.inl rfl))

/-- **`send_ipc` keeps `SchedAct`.** Call condition `hcur`: the sender is the current thread at the resume action. **[S]** `hDonS`: the `rcvAP` hook of the donation of the sender's own SC (`donate.schedActP` asks `BlkOK`, which does not hold at `s3` when the receiver is still in the exception set `X3`), as `send_ipc.rcvAP` states it with `P := SAK s`. The `INACTIVE` write (`hInact`) and the receiver's wake-up (`hTail`) are proved here. -/
theorem endpoint.send_ipc.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64}
    {G : S → Prop} (hxf : XferOKA st ar T Cs Ω H Sg Rp Scs Nt Z U G) (s : S) (a : A) (blocking do_call : Bool)
    (badge : U64) (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (hG : ∀ s1, H e = some .ep → (L.epState s e = 1#u64 ∨ L.epState s e = 2#u64) →
      endpoint.ep_dequeue st s e (L.epQ s e).head = ok s1 → G s1)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hU : UserOK st T Cs Ω H U s)
    (hc : CanBlock st T Ac s t) (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64)
    (hH : H e = some .ep) (hRV : RunVcpuInv st T s) (hs : SchedAct st s) (hcur : L.actionW s = 0#u64 → L.curW s = t)
    (hDonS : can_donate = true → ∀ (s3 : S) (i : U64) (r : S × A),
          SndRcvP3 st T Cs Ω H Sg Rp Scs Nt Ac Z Q R s t (L.epQ s e).head i s3 →
          (L.epQ s e).head ∈ T → (L.epQ s e).head ≠ t → L.idleW s ≠ (L.epQ s e).head →
          (do let i2 ← obj.Tcb.sc st (L.epQ s e).head s3
              if i2 = 0#u64 then do
                  let i3 ← obj.Tcb.sc st t s3
                  schedcontext.donate st ar s3 a i3 (L.epQ s e).head
                else ok (s3, a) : Result (S × A)) = ok r → SAK st s s3 → SAK st s r.1) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SchedAct st s' ⦄ := by
  have ht := hc.mem
  refine endpoint.send_ipc.schedActG hA hxf s a blocking do_call badge can_grant can_grant_reply can_donate t e Q R hG
    h hB hX hS hSg hU hc hdon hH hRV hs hcur hDonS ?_ ?_
  · -- `do_ipc_transfer`
    intro X s1 s2 h1 hB1 hX1 hS1 hSg1 hU1 hG1 hdT' he hP
    obtain ⟨-, -, -, -, -, ⟨ea, ec, ei, -, f, -⟩, -⟩ := spec_of_eq (hxf _ _ _ _ s1 a t e badge can_grant (L.epQ s e).head ht hdT'
      h1 hB1 hX1 hS1 hSg1 hU1 hG1) he
    have hc1 : L.curW s1 ∈ T := h1.curT
    have hP1 : SchedAct st s1 := hP.1
    refine hP.step (hP1.keep' (Or.inl ea) ec ei ?_ ?_) (Or.inl ea) ec fun _ => ei
    · rw [stA_eq]; exact f _ hc1 _ (by simp) (by simp) (by simp) (fun _ => by simp)
    · rw [inqA_eq]; exact f _ hc1 _ (by simp) (by simp) (by simp) (fun _ => by simp)
  · -- `reply_push`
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

/-- **`send_ipc` for a sender that is not the current thread** (W28; `fault` / `timeout` IPC of a replied-to thread): `schedActG2` with `hcurN` from
`SchedAct.curNe` (the receiver is blocked, so not current at the resume action) and `hPush` by `ipc.reply_push.schedActN`. Post as `schedActG2`:
a blocking sender that was not current at the resume action is still not current after. **[S]** `hDonS` as for `schedAct`. -/
theorem endpoint.send_ipc.schedActN {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64}
    {G : S → Prop} (hxf : XferOKA st ar T Cs Ω H Sg Rp Scs Nt Z U G) (s : S) (a : A) (blocking do_call : Bool)
    (badge : U64) (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (hG : ∀ s1, H e = some .ep → (L.epState s e = 1#u64 ∨ L.epState s e = 2#u64) →
      endpoint.ep_dequeue st s e (L.epQ s e).head = ok s1 → G s1)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hU : UserOK st T Cs Ω H U s)
    (hc : CanBlock st T Ac s t) (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64)
    (hH : H e = some .ep) (hRV : RunVcpuInv st T s) (hs : SchedAct st s)
    (hDonS : can_donate = true → ∀ (s3 : S) (i : U64) (r : S × A),
          SndRcvP3 st T Cs Ω H Sg Rp Scs Nt Ac Z Q R s t (L.epQ s e).head i s3 →
          (L.epQ s e).head ∈ T → (L.epQ s e).head ≠ t → L.idleW s ≠ (L.epQ s e).head →
          (do let i2 ← obj.Tcb.sc st (L.epQ s e).head s3
              if i2 = 0#u64 then do
                  let i3 ← obj.Tcb.sc st t s3
                  schedcontext.donate st ar s3 a i3 (L.epQ s e).head
                else ok (s3, a) : Result (S × A)) = ok r → SAK st s s3 → SAK st s r.1) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SchedAct st s' ∧ (blocking = true → (L.actionW s = 0#u64 → L.idleW s ≠ L.curW s → L.curW s ≠ t) →
        (L.actionW s' = 0#u64 → L.idleW s' ≠ L.curW s' → L.curW s' ≠ t)) ⦄ := by
  have ht := hc.mem
  refine endpoint.send_ipc.schedActG2 hA hxf s a blocking do_call badge can_grant can_grant_reply can_donate t e Q R hG
    h hB hX hS hSg hU hc hdon hH hRV hs ?_ hDonS ?_ ?_
  · intro e0 h0 hcc
    obtain ⟨hdT, hbe, -, hds⟩ := ep_head h hH (Or.inr rfl) e0
    exact hs.curNe hB (Or.inr (Or.inl (hds rfl))) h0 hcc
  · -- `do_ipc_transfer`
    intro X s1 s2 h1 hB1 hX1 hS1 hSg1 hU1 hG1 hdT' he hP
    obtain ⟨-, -, -, -, -, ⟨ea, ec, ei, -, f, -⟩, -⟩ := spec_of_eq (hxf _ _ _ _ s1 a t e badge can_grant (L.epQ s e).head ht hdT'
      h1 hB1 hX1 hS1 hSg1 hU1 hG1) he
    have hc1 : L.curW s1 ∈ T := h1.curT
    have hP1 : SchedAct st s1 := hP.1
    refine hP.step (hP1.keep' (Or.inl ea) ec ei ?_ ?_) (Or.inl ea) ec fun _ => ei
    · rw [stA_eq]; exact f _ hc1 _ (by simp) (by simp) (by simp) (fun _ => by simp)
    · rw [inqA_eq]; exact f _ hc1 _ (by simp) (by simp) (by simp) (fun _ => by simp)
  · -- `reply_push`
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
    have key := spec_of_eq (ipc.reply_push.schedActN hA s3 a t (L.epQ s e).head i cd Q R h3
      (fun y hy => absurd (hXc3 y hy ▸ hy) hdX) (Or.inr hnb3) hB3 hX3 hS3 hSg3 ht htq3 htr3 na3 hidle3 hcold3 hiR hi0 hiz hdT'
      hdt' dq dr da (by rw [ei3]; exact hdi) htA3 rv3 hp.1) he
    exact hp.step key.1 key.2.2.2 key.2.1 key.2.2.1

end

end Fl4ProofsA64.P1
