import Fl4ProofsA64.P1.S1aActAwaken
import Fl4ProofsA64.P1.S1aActSig
import Fl4ProofsA64.P1.S1aActPst

/-!
P1 (aarch64, A64-P1 Wave-27 slot 3): **`send_signal` keeps `SchedAct`**, and with it `timer::fire` and `awaken` (the
premise `hSig` of `S1aActAwaken` discharged).

* **`notification.maybe_donate_sched_context.keys`**: `maybe_donate_sched_context` keeps the current thread and the action.
* **`notification.send_signal.schedAct`**: `send_signal.walk` with the step lemmas at its three leaves. The donation here
  is never from the current thread: `maybe_donate_sched_context` donates only an SC with `sc.tcb = 0`.
* **`timer.fire.schedAct'`**, **`sched.awaken.schedAct'`**.

No premise of its own; [J] `RunVcpuInv` as in `S1aActAwaken`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

/-- `maybe_donate_sched_context` keeps the current thread and the action (`donate` of a thread-less SC, then `resume`). -/
theorem notification.maybe_donate_sched_context.keys {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (s : S) (a : A) (t n : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (ht : t ∈ T)
    (htq : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (htr : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hta' : L.actionW s ≠ t) (hti : L.idleW s ≠ t)
    (hns : L.mem s (ntfnScA n) ≠ 0#u64 → L.mem s (scTcbA (L.mem s (ntfnScA n))) = 0#u64 →
      L.mem s (scA t) = 0#u64 → L.mem s (ntfnScA n) ∈ Scs ∧ L.mem s (scCoreA (L.mem s (ntfnScA n))) ∈ Cs ∧
        (Sch st s t → L.mem s (ntfnScA n) ∈ Ac))
    (hrv : L.mem s (runVcpuA t) = 0#u64) (hs : SchedAct st s) :
    notification.maybe_donate_sched_context st ar s a t n ⦃ s' _ => L.curW s' = L.curW s ∧
      L.actionW s' = L.actionW s ⦄ := by
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => L.curW s' = L.curW s ∧ L.actionW s' = L.actionW s ⦄ :=
    (WP.spec_ok _).2 ⟨rfl, rfl⟩
  unfold notification.maybe_donate_sched_context
  step with obj.Tcb.sc.spec as ⟨i, ei⟩
  split
  · rename_i hi
    step with obj.Ntfn.sc.val as ⟨i1, ei1⟩
    step with obj.Sc.is_null.spec as ⟨b, eb⟩
    split
    · exact ok0
    rename_i hb
    have hi10 : i1 ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
    step with obj.Sc.tcb.spec as ⟨i2, ei2⟩
    split
    · rename_i hi2
      have htc0 : L.mem s (scTcbA i1) = 0#u64 := by rw [← ei2, hi2]
      obtain ⟨hS1, hcore1, hin1⟩ := hns (by rw [← ei1]; exact hi10) (by rw [← ei1]; exact htc0) (by rw [← ei, hi])
      rw [← ei1] at hS1 hin1 hcore1
      refine WP.spec_bind (WP.spec_and (schedcontext.donate.unbound hA s a i1 t Q R h hB hX hS hSg ht htq htr hS1
        hi10 htc0 hcore1 hin1 (by rw [← ei, hi]) hti hrv)
        (schedcontext.donate.schedAct hA s a i1 t Q R h hX hSg hS1 ht htc0 hrv hs)) ?_
      rintro ⟨s4, a4⟩ ⟨⟨⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩, -, -, -, sc4, tc4, ea4⟩, -, ec4, ea4'⟩
      refine WP.spec_mono (schedcontext.resume.allF hA s4 a4 i1 Q4 R4 h4 hB4 hX4 hSg4 hS4 fun _ _ => ?_) ?_
      · obtain ⟨-, -, hc4⟩ := hX4.2.2.bound t ht (by rw [sc4]; exact hi10)
        rw [sc4] at hc4
        rw [tc4]
        exact ⟨ht, h4.omega _ ((objs_omega hX4.1 hSg4.sub).2 i1 hS1).2.1, hc4, by rw [ea4]; exact hta'⟩
      · rintro ⟨s5, a5⟩ ⟨-, -, -, -, -, -, -, ea5, ec5, -⟩
        exact ⟨ec5.trans ec4, ea5.trans ea4'⟩
    · exact ok0
  · exact ok0

/-- **`send_signal` keeps `SchedAct`.** -/
theorem notification.send_signal.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (s : S) (a : A) (n badge : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hn : n ∈ Nt)
    (hH : H n = some .ntfn) (hRV : ∀ y ∈ T, Blocked (L.mem s (stA y)) → L.mem s (runVcpuA y) = 0#u64)
    (hs : SchedAct st s) :
    notification.send_signal st ar s a n badge ⦃ s' _ => SchedAct st s' ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  refine notification.send_signal.walk hA s a n badge (fun s' _ => SchedAct st s') h hn hH hRV
    (fun hst0 i b _ => ?_) (fun v => ?_)
    (fun s2 a1 dst Q2 R2 h2 hB2 hX2 hS2 hSg2 hd dq dr da di dR rv _ hbl ec2 eact ei2 oth => ?_)
  · refine WP.spec_bind (WP.spec_and (notification.set_active.tinv s n badge h hn hH hst0)
      (notification.set_active.schedAct s n badge Q R q hB hX hS hSg hn hH hst0 hs)) fun s1 h1 => ?_
    obtain ⟨⟨c1, c2, c3, c4, c5⟩, hs1⟩ := h1
    refine sig_if _ _ _ _ (fun _ => (WP.spec_ok _).2 hs1) (fun _ => ?_)
    step with obj.Tcb.state.spec
    refine sig_if _ _ _ _ (fun _ => ?_) (fun _ => (WP.spec_ok _).2 hs1)
    exact notification.kick_guest.schedAct hA s1 a i ⟨c1, c2, c3, c5, c4⟩ hs1
  · exact obj.Ntfn.set_badge.schedAct q (hSg.sub _ (hX.1.ntB n hn).1) hs
  · have hne2 : L.actionW s2 = 0#u64 → L.idleW s2 ≠ L.curW s2 → L.curW s ≠ dst ∧ L.actionW s = 0#u64 := by
      intro h0 _
      have h0s : L.actionW s = 0#u64 := by
        rcases eact with e | e
        · rw [← e]; exact h0
        · exact absurd h0 e
      exact ⟨SchedAct.curNe hs hB hbl h0s, h0s⟩
    have hs2 : SchedAct st s2 := by
      intro h0 hi
      obtain ⟨hc, h0s⟩ := hne2 h0 hi
      rw [ei2, ec2] at hi
      have hcT : L.curW s ∈ T := q.curT
      rw [ec2, (oth _ hcT hc).1, (oth _ hcT hc).2]
      exact hs h0s hi
    refine WP.spec_bind (WP.spec_and (signal_tail.pre s2 dst n badge Q2 R2 h2 hB2 hX2 hS2 hSg2 hd hn dq dr da di dR rv)
      (obj.Tcb.set_reg.schedAct dst layout.reg.BADGE badge hs2 h2.tcbs h2.curT hd (h2.nodes _ h2.cur)
        (by simp [layout.reg.BADGE]))) fun s3 h3' => ?_
    obtain ⟨⟨⟨⟨Q3, R3, h3⟩, hB3, hX3, hS3, hSg3⟩, -, dq3, dr3, da3, di3, hns3, rv3, ea3, ec3, ei3, -⟩, hs3⟩ := h3'
    have hne3 : L.actionW s3 = 0#u64 → L.idleW s3 ≠ L.curW s3 → L.curW s3 ≠ dst := fun h0 hi => by
      rw [ec3]
      rw [ea3] at h0
      rw [ei3, ec3] at hi
      rw [ec2]; exact (hne2 h0 hi).1
    -- the donation: invariants, `SchedAct`, and the current thread / action
    have hne3' : L.actionW s3 = 0#u64 → L.curW s3 ≠ dst := fun h0 e => by
      by_cases hi : L.idleW s3 = L.curW s3
      · exact di3 (hi.trans e)
      · exact hne3 h0 hi e
    refine WP.spec_bind (WP.spec_and (notification.maybe_donate_sched_context.tinv hA s3 a1 dst n Q3 R3 h3 hB3 hX3 hS3
        hSg3 hd dq3 dr3 da3 di3 hns3 rv3)
      (WP.spec_and (notification.maybe_donate_sched_context.schedAct hA s3 a1 dst n Q3 R3 h3 hB3 hX3 hS3 hSg3 hd
          dq3 dr3 da3 di3 hns3 rv3 hs3 hne3')
        (notification.maybe_donate_sched_context.keys hA s3 a1 dst n Q3 R3 h3 hB3 hX3 hS3 hSg3 hd dq3 dr3 da3 di3
          hns3 rv3 hs3))) ?_
    rintro ⟨s4, a2⟩ ⟨⟨⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩, -⟩, hs4, ec4, ea4⟩
    step with sched.is_schedulable.spec' as ⟨b1, hb1⟩
    refine WP.spec_bind (Pₘ := fun s5 => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s5 ∧ SchedAct st s5) ?_ ?_
    · split
      · rename_i hb
        have hta : L.mem s4 (scA dst) ≠ 0#u64 → L.mem s4 (scA dst) ∈ Ac :=
          fun _ => (hS4.act _ (hX4.2.2.bound dst hd (hb1 hb).2.1).1).2 (hb1 hb).2.2.2
        refine WP.spec_mono (WP.spec_and (sched.possible_switch_to.sch s4 dst Q4 R4 h4 hB4 hSg4 hd (hb1 hb).1 hta)
          (sched.possible_switch_to.schedAct' s4 dst Q4 R4 h4 hB4 hSg4 hd (hb1 hb).1 hta hs4 fun h0 _ => by
            rw [ec4]; exact hne3' (ea4.symm.trans h0))) fun s5 hh => ?_
        obtain ⟨⟨p5, -, -⟩, hs5⟩ := hh
        exact ⟨⟨p5.inv, p5.bnd, hX4.fr p5.fr, hS4.fr p5.fr, hSg4.fr p5.fr⟩, hs5⟩
      · exact (WP.spec_ok _).2 ⟨⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩, hs4⟩
    rintro s5 ⟨⟨⟨Q5, R5, h5⟩, hB5, hX5, hS5, hSg5⟩, hs5⟩
    refine WP.spec_bind (endpoint.unblock_sporadic.schedAct s5 dst Q5 R5 h5 hB5 hX5 hS5 hSg5 hd hs5) fun s6 hs6 => ?_
    exact (WP.spec_ok _).2 hs6

end

end Fl4ProofsA64.P1

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs Ac : Set U64} {A : Type _} {ar : machine.Arch A}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **`timer::fire` keeps `SchedAct`.** -/
theorem timer.fire.schedAct' (hA : P0.ArchTotal ar) {s : S} (a : A) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (hRV : RunVcpuInv st H.tcbs s) (hs : SchedAct st s) :
    timer.fire st ar s a ⦃ s' _ => SchedAct st s' ∧ (BK s') ⦄ :=
  timer.fire.schedAct hA a h h0 Y VR hRV
    (fun s a n badge h hn hH _ _ hRV hs => notification.send_signal.schedAct hA s a n badge h hn hH hRV hs) hs

/-- **`awaken` keeps `SchedAct`.** -/
theorem sched.awaken.schedAct' (hA : P0.ArchTotal ar) {s : S} (a : A) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (hRV : RunVcpuInv st H.tcbs s) (hs : SchedAct st s) :
    sched.awaken st ar s a ⦃ s' _ => SchedAct st s' ⦄ :=
  sched.awaken.schedAct hA a h h0 Y VR hRV
    (fun s a n badge h hn hH _ _ hRV hs => notification.send_signal.schedAct hA s a n badge h hn hH hRV hs) hs

end

end Fl4ProofsA64.P1.W7.R.ST
