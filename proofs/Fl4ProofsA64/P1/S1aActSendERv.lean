import Fl4ProofsA64.P1.RunVcpuKeep
import Fl4ProofsA64.P1.QueueBind
import Fl4ProofsA64.P1.QueueFinRvReply
import Fl4ProofsA64.P1.QueueXferA
import Fl4ProofsA64.P1.S1aActPush

/-!
P1 (aarch64, A64-P1 Wave-29 slot 4): **[J] `RunVcpuInv` through the two donations of `send_ipc`** (toward the endpoint arm's `SnRun`).

* **`ipc.reply_push.rvi`**: `reply_push` keeps `RunVcpuInv` when the caller and the callee run no VCPU: with no SC on the callee through
  `reply_push.ipcAQ` (the donation by `donate.genR`), otherwise no donation happens.
* **`schedcontext.donate.rvi`**: the direct donation (receiver still in the exception set) through `donate.ipcQ`.

No `[S]`; [J] `RunVcpuInv` at the start. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

variable (st T) in
/-- [J] `RunVcpuInv` at `x`, and every thread's `RUN_VCPU` word as at `s`. -/
def RVK (s x : S) : Prop := RunVcpuInv st T x ∧ ∀ y ∈ T, L.mem x (runVcpuA y) = L.mem s (runVcpuA y)

theorem RVK.refl (s : S) (hRV : RunVcpuInv st T s) : RVK st T s s := ⟨hRV, fun _ _ => rfl⟩

theorem RVK.step {s x y : S} (h : RVK st T s x) (hy : RunVcpuInv st T y)
    (f : ∀ t ∈ T, L.mem y (runVcpuA t) = L.mem x (runVcpuA t)) : RVK st T s y :=
  ⟨hy, fun t ht => (f t ht).trans (h.2 t ht)⟩

theorem RVK.rvSt {s x y : S} (h : RVK st T s x) (f : RvSt st T x y) : RVK st T s y :=
  h.step (h.1.rvSt f) fun t ht => (f t ht).2

/-- **`reply_push` keeps [J] `RunVcpuInv`** when neither the caller nor the callee runs a VCPU (`reply_push.ipcAQ` with
`P := RunVcpuInv` where a donation can happen). -/
theorem ipc.reply_push.rvi {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {X : Set U64} (s : S) (a : A)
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
    (hcei : L.idleW s ≠ callee) (hcA : L.mem s (scA caller) ≠ 0#u64 → L.mem s (scA caller) ∈ Ac)
    (hcrv : L.mem s (runVcpuA callee) = 0#u64) (hclrv : L.mem s (runVcpuA caller) = 0#u64) (hRV : RunVcpuInv st T s) :
    ipc.reply_push st ar s a caller callee r can_donate ⦃ s' _ => RVK st T s s' ⦄ := by
  -- the `BLOCKED_ON_REPLY` writes: only the caller's `STATE` changes among `STATE` / `RUN_VCPU`
  have hBr : ∀ s2 : S, (∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (y = caller → K.val ≠ 3328 ∧ K.val ≠ 3336 ∧ K.val ≠ 3344 ∧ K.val ≠ 3352 ∧ K.val ≠ 3360) →
      L.mem s2 (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K)) → RVK st T s s2 := by
    intro s2 f
    refine ⟨fun y hy h0 => ?_, fun y hy => f y hy 3672#u64 (by simp) (by simp) (fun _ => by simp)⟩
    have erv : L.mem s2 (runVcpuA y) = L.mem s (runVcpuA y) :=
      f y hy 3672#u64 (by simp) (by simp) (fun _ => by simp)
    by_cases e : y = caller
    · exact absurd (erv.trans (e ▸ hclrv)) h0
    · rw [stA_eq, f y hy _ (by simp) (by simp) (fun e' => absurd e' e), ← stA_eq]
      exact hRV y hy (by rw [← erv]; exact h0)
  by_cases hd : L.mem s (scA caller) ≠ 0#u64 ∧ L.mem s (scA callee) = 0#u64
  · obtain ⟨hsc, hd0⟩ := hd
    refine WP.spec_mono (ipc.reply_push.ipcAQ hA s a caller callee r can_donate Q R h hXc hx hB hX hS hSg hcl hcq hcr hca hci
      hcold hr hr00 hr0 hce hne heq her hea hcei hcA hcrv (RVK st T s) (RVK.refl s hRV) ?_ ?_ ?_) fun x hh => ?_
    · intro X' s3 s4 b v Q' R' h3 hb e hp
      subst e
      exact hp.rvSt (RvSt.wr_out h3.tcbs (h3.omega _ hb))
    · intro s2 _ _ e _
      have a2 := spec_of_eq (sched.set_blocked_on_reply.ipc s caller r Q R h hXc hx hB hX hS hSg hcl hcq hcr hca hci hcold hr
        hr00 hr0 hcA) e
      exact hBr s2 a2.2.2.2.2.2.1
    · intro s6 r' Q6 R6 h6 hB6 hX6 hS6 hSg6 _ hce' hcl' hrv6 _ _ hi6 hfr _ hact heq' hp
      have hda : L.actionW s6 ≠ callee := by
        rcases hact with e | e
        · rw [e]; exact hea
        · rw [e]; exact fun e' => notT_small h.tcbs (by simp) (e' ▸ hce)
      have hh := schedcontext.donate.genR hA s6 a (L.mem s (scA caller)) callee caller Q6 R6 h6 hB6 hX6 hS6 hSg6 hcl'
        (hfr caller hcl').1 hsc (by rw [hi6]; exact hci) hce' (by rw [(hfr callee hce').1]; exact hd0)
        (by rw [(hfr callee hce').2]; exact heq) (by rw [(hfr callee hce').2]; exact her) hda hne (hcA hsc)
        (by rw [hi6]; exact hcei) hrv6
      rw [heq'] at hh
      have hh := (WP.spec_ok _).1 hh
      obtain ⟨s', a'⟩ := r'
      simp only [WP.uncurry'_pair] at hh ⊢
      exact hp.rvSt hh.2.2.2.2
    · obtain ⟨s', a'⟩ := x
      simp only [WP.uncurry'_pair] at hh ⊢
      exact hh.2.2.2
  · unfold ipc.reply_push
    step with obj.Tcb.sc.spec as ⟨i, ei⟩
    step with obj.Reply.set_tcb.spec as ⟨s1, e1⟩
    subst e1
    refine WP.spec_bind (sched.set_blocked_on_reply.ipc s caller r Q R h hXc hx hB hX hS hSg hcl hcq hcr hca hci
      hcold hr hr00 hr0 hcA) ?_
    rintro s2 ⟨-, -, -, -, -, f2, -⟩
    have rv2 := hBr s2 f2
    step with obj.Sc.is_null.spec as ⟨b, eb⟩
    split
    · exact (WP.spec_ok _).2 rv2
    rename_i hb
    have hi0 : i ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
    step with obj.Tcb.sc.spec as ⟨i1, ei1⟩
    split
    · rename_i hi1
      refine absurd ⟨by rw [← ei]; exact hi0, ?_⟩ hd
      have e : L.mem s2 (scA callee) = L.mem s (scA callee) := by
        rw [scA_eq]; exact f2 callee hce _ (by simp) (by simp) (fun e' => absurd e' hne)
      rw [← e, ← ei1, hi1]
    · exact (WP.spec_ok _).2 rv2

/-- **The direct donation keeps [J] `RunVcpuInv`** (`donate.ipcQ` with `P := RunVcpuInv`). -/
theorem schedcontext.donate.rvi {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {X : Set U64} (s : S) (a : A)
    (sc dst fr : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hfr : fr ∈ T) (hscf : L.mem s (scA fr) = sc)
    (hsc0 : sc ≠ 0#u64)
    (hfout : (L.mem s (inqA fr) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem s (inqA fr) &&& sched.Q_RELEASE) = 0#u64 ∧
      L.actionW s ≠ fr)
    (hfi : L.idleW s ≠ fr) (hdst : dst ∈ T) (hd0 : L.mem s (scA dst) = 0#u64)
    (hdq : (L.mem s (inqA dst) &&& sched.Q_QUEUED) = 0#u64) (hdr : (L.mem s (inqA dst) &&& sched.Q_RELEASE) = 0#u64)
    (hda : L.actionW s ≠ dst) (hne : dst ≠ fr) (hscA : sc ∈ Ac) (hdi : L.idleW s ≠ dst)
    (hdrv : L.mem s (runVcpuA dst) = 0#u64) (hRV : RunVcpuInv st T s) :
    schedcontext.donate st ar s a sc dst ⦃ s' _ => RVK st T s s' ⦄ := by
  refine WP.spec_mono (schedcontext.donate.ipcQ hA s a sc dst fr Q R h hB hX hS hSg hfr hscf hsc0 hfout hfi hdst hd0 hdq
    hdr hda hne hscA hdi hdrv (RVK st T s) (RVK.refl s hRV) ?_ ?_ ?_ ?_) fun r hh => ?_
  · intro i s2 a2 _ _ _ _ _ hw hp
    exact hp.rvSt fun y hy => ⟨by rw [stA_eq]; exact hw y hy _ (by simp) (by simp), hw y hy 3672#u64 (by simp) (by simp)⟩
  · intro s4 i Q' R' h4 hi hp
    exact hp.rvSt (RvSt.wr_field (K := 3464#u64) h4.tcbs hi (by simp) (by simp) (by simp) (by simp))
  · intro s5 s6 Q' R' h5 _ e hp
    have h1 := spec_of_eq (sched.reschedule_required.inv s5 Q' R' h5) e
    have h2 := spec_of_eq (sched.reschedule_required.rv0 s5 h5) e
    exact hp.rvSt fun y hy => ⟨h1.2.2 y hy, h2 y hy⟩
  · intro s1 a1 r Q' R' _ _ _ _ _ hf hrv hp
    exact hp.rvSt fun y hy => ⟨(hf y hy).1, hrv y hy⟩
  · obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hh ⊢
    exact hh.2.2.2.2

end

end Fl4ProofsA64.P1
