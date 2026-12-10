import Fl4ProofsA64.P1.S1aActIpcS
import Fl4ProofsA64.P1.QueueFinCur
import Fl4ProofsA64.P1.S1aActDon

/-!
P1 (aarch64, A64-P1 Wave-27 slot 5): **`SchedAct` through `ipc.reply_push`**, by `ipc.reply_push.ipcAP` (QueueIpc) with the carried predicate
`P s' := SchedAct s' ∧ (action s' = 0 → action s = 0)`.

* `hWΩ` (a write of an `Ω` word: reply objects and SC words): `SchedAct.wrΩ`; the action word is kept (`omega_wr`).
* `hBr` (`set_blocked_on_reply` of the caller): `set_blocked_on_reply.schedAct`; the action stays or becomes `1`
  (`set_blocked_on_reply.ipc`), so `P`'s second conjunct holds.
* `hDn` (the donation): the caller is the current thread at the resume action (named premise `hcur`), blocked on the reply, so `SchedAct` at the
  donation forces the action `≠ 0`; then `donate.curR` (with `c := caller`, which is not the receiver) keeps the action `≠ 0`, which makes `SchedAct`
  hold and `P` vacuous.

Named premise: **`hcur : action = 0 → cur = caller`** (a hypothesis of `reply_push.schedAct`; both `send_ipc` call paths, the syscall and the fault one, send
from the current thread). No new [S] / [J] / [W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

/-- A computation that succeeds with `r` and satisfies a spec satisfies the post at `r`. -/
theorem spec_of_eq {α : Type _} {m : Result α} {Q : α → Prop} {r : α} (h : m ⦃ Q ⦄) (e : m = ok r) : Q r := by
  rw [e] at h
  exact (WP.spec_ok _).1 h

/-- **`reply_push` keeps `SchedAct`, the donation as a hook** (Rule R, W28: `ipc.reply_push.schedAct` is the instance for the caller being the current thread, `ipc.reply_push.schedActN` the one by `donate.schedActP` for any caller; `hDnF` is `ipc.reply_push.ipcAP`'s hook `hDn` for `P := PushF`). -/
theorem ipc.reply_push.schedActG {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {X : Set U64} (s : S) (a : A)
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
    (hcrv : L.mem s (runVcpuA callee) = 0#u64)
    (hs : SchedAct st s)
    (hDnF : ∀ (s6 : S) (r' : S × A) (Q6 : U64 → U64 → List U64) (R6 : U64 → List U64),
      SchedQueuesInv st T Cs Ω H s6 Q6 R6 → BoundInv st T Ac s6 → XInv st T Cs Ω Sg Rp Scs Nt Z s6 →
      SCsOK st T Ω Sg Scs Z Ac s6 → SgOK st Ω Sg s6 → L.mem s (scA caller) ∈ Scs → callee ∈ T → caller ∈ T →
      L.mem s6 (runVcpuA callee) = 0#u64 → L.mem s6 (stA caller) = sched.TS_BLOCKED_ON_REPLY →
      L.curW s6 = L.curW s → L.idleW s6 = L.idleW s →
      schedcontext.donate st ar s6 a (L.mem s (scA caller)) callee = ok r' →
      (SchedAct st s6 ∧ L.curW s6 = L.curW s ∧ (L.actionW s6 = 0#u64 → L.idleW s6 = L.idleW s) ∧
        (L.actionW s6 = L.actionW s ∨ L.actionW s6 ≠ 0#u64)) →
      (SchedAct st r'.1 ∧ L.curW r'.1 = L.curW s ∧ (L.actionW r'.1 = 0#u64 → L.idleW r'.1 = L.idleW s) ∧
        (L.actionW r'.1 = L.actionW s ∨ L.actionW r'.1 ≠ 0#u64))) :
    ipc.reply_push st ar s a caller callee r can_donate ⦃ s' _ => SchedAct st s' ∧ L.curW s' = L.curW s ∧
      (L.actionW s' = 0#u64 → L.idleW s' = L.idleW s) ∧ (L.actionW s' = L.actionW s ∨ L.actionW s' ≠ 0#u64) ⦄ := by
  have hO := hX.1
  obtain ⟨hrΩ, -⟩ := objs_omega hO hSg.sub
  refine WP.spec_mono (ipc.reply_push.ipcAP hA s a caller callee r can_donate Q R h hXc hx hB hX hS hSg hcl hcq hcr hca hci hcold
    hr hr00 hr0 hce hne heq her hea hcei hcA hcrv
    (fun s' => SchedAct st s' ∧ L.curW s' = L.curW s ∧ (L.actionW s' = 0#u64 → L.idleW s' = L.idleW s) ∧
      (L.actionW s' = L.actionW s ∨ L.actionW s' ≠ 0#u64))
    ⟨hs, rfl, fun _ => rfl, Or.inl rfl⟩ ?_ ?_ hDnF) fun r' hh => ?_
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
    refine ⟨SchedAct.wrΩ h3 hb hP3.1, ec.trans hP3.2.1, fun h0 => ei.trans (hP3.2.2.1 (by rw [← hW.2.1]; exact h0)), ?_⟩
    rcases hP3.2.2.2 with e | e
    · exact Or.inl (hW.2.1.trans e)
    · exact Or.inr (by rw [hW.2.1]; exact e)
  · -- `set_blocked_on_reply`
    intro s2 h' hcl' he hP1
    have hW := omega_wr (v := caller) h (hrΩ r hr).1
    have a2 := spec_of_eq (sched.set_blocked_on_reply.ipc s caller r Q R h hXc hx hB hX hS hSg hcl hcq hcr hca hci hcold hr hr00
      hr0 hcA) he
    have b2 := spec_of_eq (sched.set_blocked_on_reply.schedAct (L.wr s (rTcbA r) caller) caller r hW.1 hcl hP1.1) he
    refine ⟨b2, a2.2.2.2.2.2.2.2.2.1, fun _ => a2.2.2.2.2.2.2.2.2.2.1, ?_⟩
    rcases a2.2.2.2.2.2.2.2.1 with e | e
    · exact Or.inl e
    · exact Or.inr (by rw [e]; decide)
  · obtain ⟨s', a'⟩ := r'
    simp only [WP.uncurry'_pair] at hh ⊢
    exact hh.2.2.2

/-- **`reply_push` keeps `SchedAct`**, when the caller is the current thread at the resume action (`hcur`). -/
theorem ipc.reply_push.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {X : Set U64} (s : S) (a : A)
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
    (hcrv : L.mem s (runVcpuA callee) = 0#u64)
    (hs : SchedAct st s) (hcur : L.actionW s = 0#u64 → L.curW s = caller) :
    ipc.reply_push st ar s a caller callee r can_donate ⦃ s' _ => SchedAct st s' ∧ L.curW s' = L.curW s ∧
      (L.actionW s' = 0#u64 → L.idleW s' = L.idleW s) ∧ (L.actionW s' = L.actionW s ∨ L.actionW s' ≠ 0#u64) ⦄ := by
  refine ipc.reply_push.schedActG hA s a caller callee r can_donate Q R h hXc hx hB hX hS hSg hcl hcq hcr hca hci hcold hr hr00 hr0
    hce hne heq her hea hcei hcA hcrv hs ?_
  · -- the donation
    intro s6 r' Q6 R6 h6 hB6 hX6 hS6 hSg6 hiS hce' hcl' hrv6 hst6 hc6 hi6 he hP6
    have hact : L.actionW s6 ≠ 0#u64 := by
      intro h0
      have hs0 : L.actionW s = 0#u64 := by
        rcases hP6.2.2.2 with e | e
        · exact e ▸ h0
        · exact absurd h0 e
      have hcc : L.curW s6 = caller := hc6.trans (hcur hs0)
      have hnid : L.idleW s6 ≠ L.curW s6 := by rw [hi6, hcc]; exact hci
      have hrun := (hP6.1 h0 hnid).1
      rw [hcc, hst6] at hrun
      exact not_runnable_reply hrun
    have hc := spec_of_eq (schedcontext.donate.curR (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp) (Scs := Scs)
      (Nt := Nt) (Z := Z) (Ac := Ac) hA s6 a (L.mem s (scA caller)) callee caller ⟨⟨Q6, R6, h6⟩, hB6, hX6, hS6, hSg6⟩ hiS hce' hcl'
      hne hrv6) he
    have hc' : L.actionW r'.1 ≠ 0#u64 := by
      rcases hc.2.2.2.1 with e | e
      · rw [e]; exact hact
      · rw [e]; exact by decide
    exact ⟨fun h0 => absurd h0 hc', hc.1.trans hP6.2.1, fun h0 => absurd h0 hc', Or.inr hc'⟩


/-- **`reply_push` keeps `SchedAct` for any caller** (W28): the donation by `schedcontext.donate.schedActP` (the current and idle threads kept,
the action kept or made non-zero) in place of the caller being current. -/
theorem ipc.reply_push.schedActN {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {X : Set U64} (s : S) (a : A)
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
    (hcrv : L.mem s (runVcpuA callee) = 0#u64)
    (hs : SchedAct st s) :
    ipc.reply_push st ar s a caller callee r can_donate ⦃ s' _ => SchedAct st s' ∧ L.curW s' = L.curW s ∧
      (L.actionW s' = 0#u64 → L.idleW s' = L.idleW s) ∧ (L.actionW s' = L.actionW s ∨ L.actionW s' ≠ 0#u64) ⦄ := by
  refine ipc.reply_push.schedActG hA s a caller callee r can_donate Q R h hXc hx hB hX hS hSg hcl hcq hcr hca hci hcold hr hr00 hr0
    hce hne heq her hea hcei hcA hcrv hs ?_
  intro s6 r' Q6 R6 h6 hB6 hX6 hS6 hSg6 hiS hce' hcl' hrv6 hst6 hc6 hi6 he hP6
  obtain ⟨hs', ec, ei, ea⟩ := spec_of_eq (schedcontext.donate.schedActP hA s6 a (L.mem s (scA caller)) callee caller
    ⟨⟨Q6, R6, h6⟩, hB6, hX6, hS6, hSg6⟩ hiS hce' hcl' hne hrv6 hP6.1) he
  refine ⟨hs', ec.trans hP6.2.1, fun h0 => ?_, ?_⟩
  · rcases ea with e | e
    · exact ei.trans (hP6.2.2.1 (e.symm.trans h0))
    · exact absurd h0 e
  · rcases ea with e | e
    · rcases hP6.2.2.2 with e2 | e2
      · exact Or.inl (e.trans e2)
      · exact Or.inr (by rw [e]; exact e2)
    · exact Or.inr e


end

end Fl4ProofsA64.P1
