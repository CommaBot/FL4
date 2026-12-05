/-
P3 (aarch64, A64-P3-MCS gen 5): **the sporadic unblock and the local restart tail** on `SchedSRA` (ruling 23:14Z
gen-5 item 2; x86 `P3/ScNtfn`'s `unblock_sporadic_refines`, `P3/IpcEpTail`).

* **`ifCond_eqA`**: l4v `if_cond_refill_unblock_check (Some p) (Some False) (Some a)` (both the `assert` and the
  `test` variant) of an SC is `refill_unblock_check p` when the SC is sporadic and not `cur_sc`, else nothing.
* **`unblock_sporadic_SRA`** (x86 `unblock_sporadic_refines`): FL4's `notification::unblock_sporadic t` (the
  endpoint copy is the same body, `endpoint_unblock_sporadic_eqA`) refines `if_cond_refill_unblock_check` of `t`'s
  SC on `SchedSRA`, single outcome, frame `UnbFrA`.
* **`restart_tail_refinesA`**: the local **`restartTail`** of the IPC line's `SchedOpsA` / `SchedOpsEA`
  (`rustRestartTailN` / `rustRestartTail` against `Endp.specRestartTail`, the same texts inline here): for a runnable
  thread on the current core (`affA t = cur_cpu`, ruling 23:14Z item 2), single spec outcome and `SchedSRA` after with
  new lists `Q'`.

Gen 10 (ruling 01:39Z item 1): **`UnbFrA.mfr`** (the unblock's frame as the bundle `MFrA` of `P3/ScSWrA`),
**`restart_tail_frameA`** (the restart tail with `MFrA`; `restart_tail_refinesA` is now its corollary) and
`wake_tail_nodonateA` with `MFrA`.

No named premise. Hypotheses: `ht`, `hon` (the local case), `hrun`, `hst` (`StEqA`, ruled 22:45Z); gen 6: `hnq`
(`t` not in the release queue: IPC's `NotQueued`, so that the unblock keeps `ScInvA.sorted`) and, for
`unblock_sporadic_SRA`, `hrq` (if `t` is released its SC's head is not ready).
-/
import Fl4ProofsA64.P3.ScSporA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section Spec
open Fl4SpecA64

/-- `if_cond_refill_unblock_check (Some p) (Some False) (Some a)` of an SC (module docstring). -/
theorem ifCond_eqA {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (asst : Bool) :
    ifCondRefillUnblockCheck (Z := Unit) (some p) (some false) (some asst) σ =
      if x.scSporadic = true ∧ p ≠ σ.curSc then refillUnblockCheck (Z := Unit) p σ else ({((), σ)}, False) := by
  unfold ifCondRefillUnblockCheck
  simp only [Fl4Spec.NonDet.maybeM]
  rw [nd_bind_oneSc (getSchedContext_eqA hk), nd_gets_bindSc, nd_pure_bindSc]
  by_cases e1 : x.scSporadic = true <;> by_cases e2 : p = σ.curSc <;> cases asst <;>
    simp [Fl4Spec.NonDet.when, Fl4Spec.NonDet.pure, e1, e2]

end Spec

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The endpoint copy of `unblock_sporadic` is the notification one. -/
theorem endpoint_unblock_sporadic_eqA (s : S) (t : obj.Tcb) :
    endpoint.unblock_sporadic st s t = notification.unblock_sporadic st s t := rfl

/-- The view's current SC is the current core's `CUR_SC` word, renamed. -/
theorem SchedSRA.curScW {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) : σ.curSc = scNameA m (L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_SC)) := by
  rw [← H.sch.csc, H.sch.core]; exact H.sch.curScOfW _ H.sch.cpuCs

/-- **`unblock_sporadic` on `SchedSRA`** (x86 `unblock_sporadic_refines`; module docstring). -/
theorem unblock_sporadic_SRA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) (asst : Bool)
    (hrq : specPtr t ∈ σ.releaseQueue → ∀ y n, σ.kheap (scNameA m (L.mem s (scA t))) = some (.schedContext y n) →
      Fl4SpecA64.refillReady σ.curTime (Fl4SpecA64.refillHd y) = false) :
    notification.unblock_sporadic st s t ⦃ s' => ∃ σ',
      Fl4SpecA64.ifCondRefillUnblockCheck (Z := Unit) (optScA m (L.mem s (scA t))) (some false) (some asst) σ =
        ({((), σ')}, False) ∧ SchedSRA st Z m κ s' σ' ∧ UnbFrA (st := st) Z m s s' σ σ' ⦄ := by
  unfold notification.unblock_sporadic
  refine WP.spec_bind (obj.Tcb.sc.spec s t) ?_
  rintro i rfl
  rw [sc_sporadic_eq]
  simp only [bind_ok]
  by_cases h0 : L.mem s (scA t) = 0#u64
  · rw [if_pos h0]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨σ, ?_, H, UnbFrA.refl Z m s σ⟩
    rw [h0, show optScA m 0#u64 = none by simp [optScA]]; rfl
  rw [if_neg h0]
  have hscC := H.rest.scMem t ht h0
  obtain ⟨x, n, hk, hx⟩ := H.scr.sc _ hscC
  have hopt : optScA m (L.mem s (scA t)) = some (scNameA m (L.mem s (scA t))) := by
    unfold optScA; rw [if_neg h0]; rfl
  rw [hopt, ifCond_eqA hk asst]
  have esp : sporA (L.mem s (scA t)) = scWA (L.mem s (scA t)) 64#u64 := by
    unfold sporA scWA layout.sc.SPORADIC; rfl
  rw [esp]
  by_cases hsp : L.mem s (scWA (L.mem s (scA t)) 64#u64) ≠ 0#u64
  · have hb : (L.mem s (scWA (L.mem s (scA t)) 64#u64) != 0#u64) = true := by simpa using hsp
    rw [hb]
    simp only [↓reduceIte]
    refine WP.spec_bind (sched.cur_sc.spec s) ?_
    rintro s1 rfl
    rw [sc_ne_eqA]
    simp only [bind_ok]
    have hxs : x.scSporadic = true := by rw [hx.sporadic]; simpa using hsp
    by_cases e : L.mem s (scA t) = L.mem s (L.nodeA s layout.node.CUR_SC)
    · rw [decide_eq_false (fun h => h e)]
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨σ, ?_, H, UnbFrA.refl Z m s σ⟩
      rw [if_neg (fun h => h.2 (by rw [H.curScW]; exact congrArg (scNameA m) e))]
    · rw [decide_eq_true e]
      simp only [↓reduceIte]
      have ha : Fl4SpecA64.scActive x = true := by
        have h1 := hx.spor hsp
        rw [hx.max] at h1
        simp [Fl4SpecA64.scActive, Fl4SpecA64.activeSc]; omega
      have hnr : Fl4SpecA64.refillReady σ.curTime (Fl4SpecA64.refillHd x) = true → x.scPeriod ≠ 0 →
          ∀ u ∈ σ.releaseQueue, ∀ y, σ.kheap u = some (.tcb y) →
            y.tcbSchedContext ≠ some (scNameA m (L.mem s (scA t))) := by
        intro hrd _ u hu y hy hys
        obtain ⟨xt, hkt, hsct⟩ := H.sch.tcb t ht
        obtain ⟨w1, k1, hw1, hb1⟩ := H.inv.back u y _ hy hys
        obtain ⟨w2, k2, hw2, hb2⟩ := H.inv.back _ xt _ hkt (hsct.trans hopt)
        rw [hw1] at hw2; cases hw2
        rw [hb1] at hb2; cases hb2
        rw [hrq hu x n hk] at hrd; cases hrd
      refine WP.spec_mono (H.unblock_checkA hscC hk ha hnr) ?_
      rintro s' ⟨σ', h1, H', F⟩
      refine ⟨σ', ?_, H', F⟩
      rw [if_pos ⟨hxs, fun h => e (H.scp.inj _ hscC _ H.cscC (h.trans H.curScW))⟩, h1]
  · have hb : (L.mem s (scWA (L.mem s (scA t)) 64#u64) != 0#u64) = false := by rw [not_not.1 hsp]; simp
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨σ, ?_, H, UnbFrA.refl Z m s σ⟩
    rw [if_neg (fun h => by rw [hx.sporadic] at h; exact hsp (by simpa using h.1))]

/-- The facts at the end of a sporadic unblock that the switch step reads: `t`'s affinity, `StEqA`, and the spec TCB
of `t`. -/
theorem UnbFrA.switch_pre {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (F : UnbFrA (st := st) Z m s s' σ σ') {t : U64} (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) (hst : StEqA Z.T (L.mem s) σ) :
    L.mem s' (affA t) = L.cpu s' ∧ StEqA Z.T (L.mem s') σ' ∧
      (∀ x, σ.kheap (specPtr t) = some (.tcb x) → σ'.kheap (specPtr t) = some (.tcb x)) ∧
      (∀ x, σ'.kheap (specPtr t) = some (.tcb x) → σ.kheap (specPtr t) = some (.tcb x)) := by
  have hr56 : layout.node.REPROGRAM.val = 56 := by unfold layout.node.REPROGRAM; rfl
  obtain ⟨-, -, tK⟩ := H.keepW F.wr (o0 := layout.node.REPROGRAM) (by rw [hr56]; omega) (fun b hb => hb)
  have back : ∀ u ∈ Z.T, ∀ y, σ'.kheap (specPtr u) = some (.tcb y) → σ.kheap (specPtr u) = some (.tcb y) := by
    intro u hu y hy
    obtain ⟨x0, hx0, -⟩ := H.sch.tcb u hu
    rw [F.obj _ _ hx0 (fun _ _ h => by cases h)] at hy
    rw [hx0, hy]
  refine ⟨?_, fun u hu y hy => ?_, fun x hx => F.obj _ _ hx (fun _ _ h => by cases h), back t ht⟩
  · rw [F.wr.2.1, show affA t = wa t 3520#u64 from rfl, tK t ht 3520#u64 (by simp) (by simp)]; exact hon
  · rw [stA_eq, tK u hu 3328#u64 (by simp) (by simp), ← stA_eq]; exact hst u hu y (back u hu y hy)

/-- (gen 10) **The sporadic unblock's frame as the bundle `MFrA`** (`REPROGRAM` is a block word). -/
theorem UnbFrA.mfr {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) (F : UnbFrA (st := st) Z m s s' σ σ') : MFrA (st := st) Z m s s' σ σ' :=
  MFrA.ofParts (F.wr.mono fun _ hb => hb.elim Or.inl fun e => Or.inr (by rw [e]; exact H.repr_swr)) (SKeepA.of_obj F.obj) F.sz

/-- **The local restart tail** (`SchedOpsA.restartTail` / `SchedOpsEA.restartTail`, local case; module docstring):
`unblock_sporadic t` then `possible_switch_to t` refines the spec's sporadic check then `possible_switch_to t`;
(gen 10) with the frame `MFrA`. -/
theorem restart_tail_frameA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (hrun : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hst : StEqA Z.T (L.mem s) σ) (hnq : specPtr t ∉ σ.releaseQueue) :
    (do
      let s2 ← notification.unblock_sporadic st s t
      sched.possible_switch_to st s2 t) ⦃ s' => ∃ σ' Q',
      (do
        let scOpt ← Fl4SpecA64.getTcbObjRef (Z := Unit) Fl4SpecA64.Tcb.tcbSchedContext (specPtr t)
        Fl4SpecA64.ifSporadicCurScAssertRefillUnblockCheck scOpt
        Fl4SpecA64.possibleSwitchTo (specPtr t)) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with Q := Q' } m κ s' σ' ∧ MFrA (st := st) Z m s s' σ σ' ⦄ := by
  obtain ⟨x, hkt, hsct⟩ := H.sch.tcb t ht
  refine WP.spec_bind (unblock_sporadic_SRA H ht true (fun h => absurd h hnq)) ?_
  rintro s2 ⟨σ2, h2, H2, F⟩
  obtain ⟨hon2, hst2, -, hb⟩ := F.switch_pre H ht hon hst
  refine WP.spec_mono (possible_switch_to_refinesA H2 t ht hon2 (fun y hy => hrun y (hb y hy)) hst2) ?_
  rintro s' ⟨σ', Q', h3, hk3, hw3, H'⟩
  refine ⟨σ', Q', ?_, H', (F.mfr H.toSchedSRN).trans (MFrA.of_sw hk3 hw3) rfl rfl⟩
  have h2' : Fl4SpecA64.ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) (optScA m (L.mem s (scA t))) σ =
      ({((), σ2)}, False) := h2
  unfold Fl4SpecA64.getTcbObjRef
  rw [nd_bind_oneSc (threadGet_eqSc _ hkt), hsct, nd_bind_oneSc h2']
  exact h3

/-- **The local restart tail** (`SchedOpsA.restartTail` / `SchedOpsEA.restartTail`, local case; gen 5's statement,
from `restart_tail_frameA`). -/
theorem restart_tail_refinesA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (hrun : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hst : StEqA Z.T (L.mem s) σ) (hnq : specPtr t ∉ σ.releaseQueue) :
    (do
      let s2 ← notification.unblock_sporadic st s t
      sched.possible_switch_to st s2 t) ⦃ s' => ∃ σ' Q',
      (do
        let scOpt ← Fl4SpecA64.getTcbObjRef (Z := Unit) Fl4SpecA64.Tcb.tcbSchedContext (specPtr t)
        Fl4SpecA64.ifSporadicCurScAssertRefillUnblockCheck scOpt
        Fl4SpecA64.possibleSwitchTo (specPtr t)) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with Q := Q' } m κ s' σ' ⦄ :=
  WP.spec_mono (restart_tail_frameA H ht hon hrun hst hnq) fun _ ⟨σ', Q', h1, h2, _⟩ => ⟨σ', Q', h1, h2⟩

/-- (gen 11, ruling 02:05Z item 2) **The local restart tail of a running or restarted thread** (`SchedOpsEA.restartTail`
widened to `Running ∨ Restart`, IPC's `RunTailOpA.runTail` included; the endpoint program text): a corollary of
`restart_tail_frameA` (whose `hrun` already covers both states). -/
theorem restart_tail_localA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) {t : U64} {x : Fl4SpecA64.Tcb} (ht : t ∈ Z.T)
    (hkt : σ.kheap (specPtr t) = some (.tcb x))
    (hrs : x.tcbState = .running ∨ x.tcbState = .restart) (hon : L.mem s (affA t) = L.cpu s)
    (hst : StEqA Z.T (L.mem s) σ) (hnq : specPtr t ∉ σ.releaseQueue) :
    (do
      let s2 ← endpoint.unblock_sporadic st s t
      sched.possible_switch_to st s2 t) ⦃ s' => ∃ σ' Q',
      (do
        let scOpt ← Fl4SpecA64.getTcbObjRef (Z := Unit) Fl4SpecA64.Tcb.tcbSchedContext (specPtr t)
        Fl4SpecA64.ifSporadicCurScAssertRefillUnblockCheck scOpt
        Fl4SpecA64.possibleSwitchTo (specPtr t)) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with Q := Q' } m κ s' σ' ∧ MFrA (st := st) Z m s s' σ σ' ⦄ :=
  restart_tail_frameA H ht hon (fun y hy => by
    rw [hkt] at hy; cases hy; rcases hrs with e | e <;> rw [e] <;> rfl) hst hnq

/-- (gen 6) Two `SchedSRA` states of the same view with the same release lists have the same spec release
queue. -/
theorem SchedSRA.relQ_eq {Z Z' : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (H' : SchedSRA st Z' m κ s' σ') (hR : Z'.R = Z.R) :
    σ'.releaseQueue = σ.releaseQueue := by
  rw [H'.rest.rel, H.rest.rel, hR, H.cpu_eq H']

variable {A : Type} {ar : machine.Arch A}

/-- A `let` of a pair (x86 `TcbCtl.let_pair2`). -/
theorem let_pairSc {α β γ : Type} (x : α) (y : β) (f : α → β → Result γ) (Q : γ → Prop)
    (h : f x y ⦃ res => Q res ⦄) : (let (s1, a1) := (x, y); f s1 a1) ⦃ res => Q res ⦄ := h

/-- **The local wake tail without a donation** (`SchedOpsA.wakeTail`, the no-donation case of ruling 23:14Z item 1;
x86 `IpcWake.wakeTail_top`'s composition): `maybe_donate_sched_context` (no donation: `hno`), the local switch, the
sporadic unblock, against the spec's `specWakeTail` (the IPC line's text, inline); (gen 10) with the frame `MFrA`. -/
theorem wake_tail_nodonateA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (a : A) {t n : U64} (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (hst : StEqA Z.T (L.mem s) σ) (hN : NtfnScEqA m n (L.mem s) σ) (hnq : specPtr t ∉ σ.releaseQueue)
    (hno : L.mem s (scA t) ≠ 0#u64 ∨ L.mem s (nScSc n) = 0#u64 ∨
      (L.mem s (nScSc n) ∈ Z.C ∧ L.mem s (scTcbA (L.mem s (nScSc n))) ≠ 0#u64)) :
    (do
      let (s4, a2) ← notification.maybe_donate_sched_context st ar s a t n
      let b1 ← sched.is_schedulable st s4 t
      let s5 ← if b1 then sched.possible_switch_to st s4 t else ok s4
      let s6 ← notification.unblock_sporadic st s5 t
      ok (s6, a2)) ⦃ r => r.2 = a ∧ ∃ σ' Q',
      (do
        Fl4SpecA64.maybeDonateSc (Z := Unit) (specPtr t) (specPtr n)
        let b ← Fl4Spec.NonDet.gets (Fl4SpecA64.schedulable (Z := Unit) (specPtr t))
        Fl4Spec.NonDet.when b <| Fl4SpecA64.possibleSwitchTo (specPtr t)
        let scopt ← Fl4SpecA64.getTcbObjRef Fl4SpecA64.Tcb.tcbSchedContext (specPtr t)
        Fl4SpecA64.ifSporadicCurScTestRefillUnblockCheck scopt) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with Q := Q' } m κ r.1 σ' ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
  refine WP.spec_bind (maybe_donate_nodonateA H a t n ht hN hno) ?_
  rintro r ⟨rfl, hd⟩
  refine let_pairSc s a (fun s4 a2 => do
      let b1 ← sched.is_schedulable st s4 t
      let s5 ← if b1 then sched.possible_switch_to st s4 t else ok s4
      let s6 ← notification.unblock_sporadic st s5 t
      ok (s6, a2)) _ ?_
  beta_reduce
  have hsw := switch_if_refinesA H t ht hon hst
  rw [is_schedulable_eqA] at hsw ⊢
  simp only [bind_ok] at hsw ⊢
  refine WP.spec_bind hsw ?_
  rintro s5 ⟨σ2, Q', hw2, hk2, hwr2, H2⟩
  obtain ⟨x2, hkt2, hsc2⟩ := H2.sch.tcb t ht
  refine WP.spec_bind (unblock_sporadic_SRA H2 ht false (fun h => (hnq (by rw [← H.relQ_eq H2 rfl]; exact h)).elim)) ?_
  rintro s6 ⟨σ', h3, H', F⟩
  rw [WP.spec_ok]
  refine ⟨rfl, σ', Q', ?_, H', (MFrA.of_sw hk2 hwr2).trans (F.mfr H2.toSchedSRN) rfl rfl⟩
  rw [nd_gets_bindSc] at hw2
  have h3' : Fl4SpecA64.ifSporadicCurScTestRefillUnblockCheck (Z := Unit) (optScA m (L.mem s5 (scA t))) σ2 =
      ({((), σ')}, False) := h3
  unfold Fl4SpecA64.getTcbObjRef
  rw [nd_bind_oneSc hd, nd_gets_bindSc, nd_bind_oneSc hw2, nd_bind_oneSc (threadGet_eqSc _ hkt2), hsc2]
  exact h3'

end

end

end Fl4ProofsA64.P3.Sched
