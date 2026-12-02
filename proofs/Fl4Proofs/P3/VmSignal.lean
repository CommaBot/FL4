/-
P3 (line mmuAD, gen 42b71, the Architect's ruling (c2) item 2): **`send_signal` at `VmEptState`**, against the
extended spec's `sendSignalVF` with the oracles read off FL4's state (P3/JAtZV3SigComp's `v3OnCore st s`,
`v3RemCur st s`), without routing through `JAtZV3`. One lemma for both callers of the signal: `check_interrupt`'s
handler and the timers of `schedule` (`fl4AwakenVF`).

* `v3_sigComp_one`: the spec's `vmSignalCompletes` of a TCB has one outcome (`v3_sigComp_none` / `v3_sigComp_some`).
* `v3_ssVF_nvm`: `sendSignalVF` is the ported `sendSignal` unless the notification is idle and bound to a
  `runningVM` thread (`v3_ssVF_nc`).
* **`VmEptState.signalVm`**: an idle notification bound to a `runningVM` thread. P3/JAtZV3SigVm's `signalVmWG` at
  `P := VmEptState` (`VmEptState.toB`; the report by P3/EptReport's `VmEptState.reportJ3`; the tail by
  P3/JAtZV3SigTail's `sigVmTailG` with P3/JAtZV3SigDon's `sigVmDonG`, the SC-code steps by `VmEptState.ofTK`); when the
  VMEnter does not complete, FL4's `set_active` + `kick_guest` is a native step (`JAtZB.signal_badge_post`, ScSignalJN's
  `JAtZB.badgeN`, `VmEptState.ofNat`; the guest kick keeps `AR`, `VmEptState.archV`).
* **`VmEptState.signalVF`**: every arm. The others by ScSignalJN's `JAtZB.signal_atNV` (the `RunningVM` case excluded
  for the signalled notification only) and `VmEptState.ofNat`.

(gen 42b73) `RvmSub` (no thread becomes `runningVM`; `ZvK.rvm`); **`VmEptState.signalVmK`** / **`signalVFK`**: the two
lemmas with that frame, and the bound thread `runningVM` after only if FL4's `signal_completes` refused it (the report
by `JAtZB.repKh`, the tail by `natK_tkw`; P3/JAtZV3SigVm's `signalVmWG` with records `Pm` / `Pf` for the report and
the tail); `signalVm` / `signalVF` their corollaries (statements unchanged).

Premises: `P0.ArchTotal`, and the [P] facts `JAtZV3.signalVmJ3` already takes (`ZvVirtAgree`, `ARKeep`, the
platform's `MIN_BUDGET`). No named premise; no existing statement changed.
-/
import Fl4Proofs.P3.EptReport
import Fl4Proofs.P3.JAtZV3SigDon
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
open Fl4Spec Classical Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp

/-- The spec's `vmSignalCompletes` of a TCB has one outcome, the state kept. -/
theorem v3_sigComp_one (on rc : ObjRef → Bool) {σ : State Unit} {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) : ∃ c, vmSignalCompletes (Z := Unit) on rc t σ = ({(c, σ)}, False) := by
  cases hvo : tcbVcpuOf σ t with
  | none => exact ⟨false, v3_sigComp_none on rc hvo⟩
  | some v =>
    obtain ⟨vs, hkv⟩ := v3_tcbVcpuOf_some hvo
    exact ⟨_, v3_sigComp_some on rc hk hvo hkv⟩

/-- **`sendSignalVF` is `sendSignal` off the `runningVM`-bound arm** (module docstring). -/
theorem v3_ssVF_nvm (on rc : ObjRef → Bool) (b : Badge) {σ : State Unit} {n : ObjRef} {x : Notification}
    (hk : σ.kheap n = some (.notification x))
    (h : x.ntfnObj = .idleNtfn → ∀ t, x.ntfnBoundTcb = some t →
      ∃ y, σ.kheap t = some (.tcb y) ∧ y.tcbState ≠ .runningVM) :
    sendSignalVF (Z := Unit) on rc n b σ = sendSignal n b σ := by
  cases ho : x.ntfnObj
  case idleNtfn =>
    cases hb : x.ntfnBoundTcb with
    | none =>
      unfold sendSignalVF
      rw [nd_bind_one (getNotification_eq hk), ho, hb]
    | some t =>
      obtain ⟨y, hkt, hy⟩ := h ho t hb
      obtain ⟨c, hc⟩ := v3_sigComp_one on rc hkt
      exact v3_ssVF_nc on rc b hk ho hb hkt hc fun h' => hy h'.1
  all_goals
    unfold sendSignalVF
    rw [nd_bind_one (getNotification_eq hk), ho]

end

section
variable {σ1 σ2 σ3 : Fl4Spec.State Unit}

/-- (gen 42b73) **No thread becomes `runningVM`** from `σ1` to `σ2` (P3/NatFoot's `ZvK`, third clause). -/
def RvmSub (σ1 σ2 : Fl4Spec.State Unit) : Prop :=
  ∀ o x', σ2.kheap o = some (.tcb x') → x'.tcbState = .runningVM →
    ∃ x, σ1.kheap o = some (.tcb x) ∧ x.tcbState = .runningVM

theorem RvmSub.refl (σ : Fl4Spec.State Unit) : RvmSub σ σ := fun _ x' h hr => ⟨x', h, hr⟩

theorem RvmSub.trans (h1 : RvmSub σ1 σ2) (h2 : RvmSub σ2 σ3) : RvmSub σ1 σ3 := fun o x h hr =>
  let ⟨y, hy, hry⟩ := h2 o x h hr; h1 o y hy hry

theorem ZvK.rvm (h : ZvK σ1 σ2) : RvmSub σ1 σ2 := h.2.2.1

end

section
open Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

set_option maxHeartbeats 4000000 in
/-- (gen 42b73) **`VmEptState.signalVm` with the `runningVM` frame**: no thread becomes `runningVM` (`RvmSub`), and
the bound thread stays `runningVM` only when FL4's `signal_completes` refused it (the report and the tail by
`JAtZB.repKh` and `natK_tkw`; the activation is a native step). -/
theorem VmEptState.signalVmK (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {n : U64} (hn : n ∈ Z.N)
    {x : Fl4Spec.Notification} (hk : σ.kheap n.bv = some (.notification x)) (hidle : x.ntfnObj = .idleNtfn)
    {t : U64} (hb : x.ntfnBoundTcb = some t.bv) {y : Fl4Spec.Tcb} (hkt : σ.kheap t.bv = some (.tcb y))
    (hrs : y.tcbState = .runningVM) (badge : U64) :
    notification.send_signal st arI s a n badge ⦃ r =>
      ∃ (σ' : Fl4Spec.State Unit) (Ac' : Set U64) (Lst' : U64 → List U64),
        Fl4Spec.sendSignalVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) n.bv badge.bv σ = ({((), σ')}, False) ∧
        σ'.domainTime = σ.domainTime ∧ VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2 σ' ∧
        RvmSub σ σ' ∧ ((∃ x', σ'.kheap t.bv = some (.tcb x') ∧ x'.tcbState = .runningVM) →
          vcpu.signal_completes st s t = ok false) ⦄ := by
  have B := J.1.1
  have hNt : ∀ m ∈ P1.Heap.ntfns H, H m = some .ntfn := fun _ h => h
  have hnH : n ∈ P1.Heap.ntfns H := B.zH.2.2.2 n hn
  have hP1 := P1.notification.send_signal.tinv hAT s a n badge B.blk hnH (hNt n hnH) B.bufAtJ.1 B.bufAtJ.2
  have hTK : ∀ {Ac1 : Set U64} {Lst1 : U64 → List U64} {s1 : S} {a1 : A} {σ1 : Fl4Spec.State Unit}
      {Ac2 : Set U64} {Lst2 : U64 → List U64} {s2 : S} {a2 : A} {σ2 : Fl4Spec.State Unit},
      (VmEptState (L := L) arI V X XL AR Z H Cs Ac1 Lst1 D s1 a1 σ1 ∧ RvmSub σ σ1 ∧
        ∀ x', σ1.kheap t.bv = some (.tcb x') → x'.tcbState ≠ .runningVM) →
      JAtZB (L := L) arI AR Z H Cs Ac2 Lst2 D s2 a2 σ2 →
      P1.WritesIn st s1 s2 (Sched.TFoot st Z.T Z.N Z.C Z.c s1 σ1) → Sched.ScTKw (fun _ => False) σ1 σ2 →
      VmEptState (L := L) arI V X XL AR Z H Cs Ac2 Lst2 D s2 a2 σ2 ∧ RvmSub σ σ2 ∧
        ∀ x', σ2.kheap t.bv = some (.tcb x') → x'.tcbState ≠ .runningVM :=
    fun ⟨J1, R1, N1⟩ B2 hw hK' =>
      have R12 : RvmSub _ _ := ZvK.rvm (natK_tkw hK' fun _ h => h.elim).1
      ⟨J1.ofTK B2 hw hK', R1.trans R12, fun x' hx' hr => by
        obtain ⟨x1, hx1, hr1⟩ := R12 _ x' hx' hr
        exact N1 x1 hx1 hr1⟩
  have hW := signalVmWG (t := t)
    (P := fun Ac' Lst' s' a' σ' => VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D s' a' σ' ∧ RvmSub σ σ')
    (Pm := fun Ac' Lst' s' a' σ' => VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D s' a' σ' ∧ RvmSub σ σ' ∧
      ∀ x', σ'.kheap t.bv = some (.tcb x') → x'.tcbState ≠ .runningVM)
    (Pf := fun Ac' Lst' s' a' σ' => VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D s' a' σ' ∧ RvmSub σ σ' ∧
      ∀ x', σ'.kheap t.bv = some (.tcb x') → x'.tcbState ≠ .runningVM)
    (fun J' => J'.1.toB)
    (@fun _ _ _ _ σ1 J' ht hr b => WP.spec_mono (J'.1.reportJ3 hAT hVA ht hr b) fun _ ⟨σr, Ac', Lst', h1, J'', _, _⟩ => by
      obtain ⟨x1, hk1, -⟩ := hr
      obtain ⟨hkh, ⟨yr, hkr, hyr⟩, -⟩ := J'.1.1.1.repKh ht hk1 h1
      refine ⟨σr, Ac', Lst', h1, J'', fun o x' ho hx' => ?_, fun x' hx' => ?_⟩
      · obtain ⟨u, hu, rfl⟩ := J''.1.1.obj.tcb o x' ho
        have hot : u.bv ≠ t.bv := fun e => by
          rw [e, hkr] at ho; cases ho; rw [hyr] at hx'; cases hx'
        obtain ⟨x0, hk0, -⟩ := J'.1.1.1.specTcb (J'.1.1.1.thTcb hu)
        have e : σr.kheap u.bv = σ1.kheap u.bv := hkh u.bv hot (fun vs e => by rw [hk0] at e; cases e)
        exact J'.2 u.bv x' (by rw [← e]; exact ho) hx'
      · rw [hkr] at hx'; cases hx'; rw [hyr]; exact fun h => by cases h)
    (sigVmTailG
      (P := fun Ac' Lst' s' a' σ' => VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D s' a' σ' ∧ RvmSub σ σ' ∧
        ∀ x', σ'.kheap t.bv = some (.tcb x') → x'.tcbState ≠ .runningVM)
      (fun J' => J'.1.1.1) hTK (sigVmDonG
        (P := fun Ac' Lst' s' a' σ' => VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D s' a' σ' ∧ RvmSub σ σ' ∧
          ∀ x', σ'.kheap t.bv = some (.tcb x') → x'.tcbState ≠ .runningVM)
        (fun J' => J'.1.1.1) hTK hAT hmb) · · · · · t)
    hAT hK ⟨J, RvmSub.refl σ⟩ hn hk hidle hb hkt hrs badge
  refine WP.spec_mono (WP.spec_and hW hP1) ?_
  rintro ⟨s', a'⟩ ⟨h1, hbk⟩
  try simp only [WP.uncurry'_pair] at hbk
  rcases h1 with ⟨σ', Ac', Lst', h1, h2, J', R', N'⟩ | ⟨hnc, hA1, hSR, hcf⟩
  · exact ⟨σ', Ac', Lst', h1, h2, J', R', fun ⟨x', hx', hr'⟩ => absurd hr' (N' x' hx')⟩
  · have hspec := sendSignal_activate hk hidle (Or.inr ⟨t.bv, y, hb, hkt, by rw [hrs]; rfl⟩) badge.bv
    obtain ⟨σ1, h1, -, B1⟩ := B.signal_badge_post (y := Fl4Spec.ntfnObjUpdate (fun _ => .activeNtfn badge.bv) x) hn hk
      (by rw [hidle]; intro l e; cases e) (fun l e => by simp [Fl4Spec.ntfnObjUpdate] at e) rfl rfl hspec hSR hbk
    have e : σ1 = updK σ n.bv (.notification (Fl4Spec.ntfnObjUpdate (fun _ => .activeNtfn badge.bv) x)) := by
      have h3 := (Prod.mk.inj (h1.symm.trans hspec)).1
      exact congrArg Prod.snd (Set.singleton_injective h3)
    subst e
    have F := B.badgeN hk (hspec ▸ hSR)
    exact ⟨_, Ac, Lst, hnc.trans hspec, rfl, (J.ofNat (V' := Z.vs) B1 F).archV hA1, ZvK.rvm F.fk.1, fun _ => hcf⟩

/-- **`send_signal` to an idle notification bound to a `runningVM` thread at `VmEptState`, against `sendSignalVF`**
(module docstring). (gen 42b73) `signalVmK` without the frame. -/
theorem VmEptState.signalVm (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {n : U64} (hn : n ∈ Z.N)
    {x : Fl4Spec.Notification} (hk : σ.kheap n.bv = some (.notification x)) (hidle : x.ntfnObj = .idleNtfn)
    {t : U64} (hb : x.ntfnBoundTcb = some t.bv) {y : Fl4Spec.Tcb} (hkt : σ.kheap t.bv = some (.tcb y))
    (hrs : y.tcbState = .runningVM) (badge : U64) :
    notification.send_signal st arI s a n badge ⦃ r =>
      ∃ (σ' : Fl4Spec.State Unit) (Ac' : Set U64) (Lst' : U64 → List U64),
        Fl4Spec.sendSignalVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) n.bv badge.bv σ = ({((), σ')}, False) ∧
        σ'.domainTime = σ.domainTime ∧ VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2 σ' ⦄ :=
  WP.spec_mono (J.signalVmK hAT hVA hK hmb hn hk hidle hb hkt hrs badge) fun _ ⟨σ', Ac', Lst', h1, h2, J', _⟩ =>
    ⟨σ', Ac', Lst', h1, h2, J'⟩

set_option maxHeartbeats 4000000 in
/-- (gen 42b73) **`VmEptState.signalVF` with the `runningVM` frame** (`signalVmK`; the other arms are native
steps, `ZvK`): no thread becomes `runningVM`, and the thread bound to an idle notification stays `runningVM` only when
FL4's `signal_completes` refused it. -/
theorem VmEptState.signalVFK (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {n : U64} (hn : n ∈ Z.N) (badge : U64) :
    notification.send_signal st arI s a n badge ⦃ r =>
      ∃ (σ' : Fl4Spec.State Unit) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        Fl4Spec.sendSignalVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) n.bv badge.bv σ = ({((), σ')}, False) ∧
        σ'.domainTime = σ.domainTime ∧ VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D' r.1 r.2 σ' ∧
        RvmSub σ σ' ∧ ∀ (x : Fl4Spec.Notification) (t : U64), σ.kheap n.bv = some (.notification x) →
          x.ntfnObj = .idleNtfn → x.ntfnBoundTcb = some t.bv →
          (∃ x', σ'.kheap t.bv = some (.tcb x') ∧ x'.tcbState = .runningVM) →
          vcpu.signal_completes st s t = ok false ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨x, hk, hx⟩ := B.xtop.ipc.toN.ntfn n hn
  by_cases hvm : x.ntfnObj = .idleNtfn ∧ ∃ t y, x.ntfnBoundTcb = some t ∧ σ.kheap t = some (.tcb y) ∧
      y.tcbState = .runningVM
  · obtain ⟨hidle, t, y, hb, hkt, hrs⟩ := hvm
    obtain ⟨-, hbt⟩ := Notif.optRef_some (hx.bound ▸ hb)
    refine WP.spec_mono (J.signalVmK hAT hVA hK hmb hn hk hidle (t := L.mem s (nBoundA n)) (by rw [hbt]; exact hb)
      (by rw [hbt]; exact hkt) hrs badge) fun _ ⟨σ', Ac', Lst', h1, h2, J', R', hc⟩ =>
        ⟨σ', Ac', Lst', D, h1, h2, J', R', fun x1 t1 hk1 _ hb1 hr1 => ?_⟩
    rw [hk] at hk1; cases hk1
    have e : L.mem s (nBoundA n) = t1 := P1.eq_of_bv (hbt.trans (Option.some.inj (hb.symm.trans hb1)))
    subst e
    exact hc hr1
  · have heq : Fl4Spec.sendSignalVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) n.bv badge.bv σ =
        Fl4Spec.sendSignal n.bv badge.bv σ := v3_ssVF_nvm _ _ _ hk fun ho t hb => by
      obtain ⟨hb0, hbt⟩ := Notif.optRef_some (hx.bound ▸ hb)
      obtain ⟨tcb, hkt, -⟩ := hI.1.tcb _ (hx.bound_mem hb0)
      rw [hbt] at hkt
      exact ⟨tcb, hkt, fun hr => hvm ⟨ho, t, tcb, hb, hkt, hr⟩⟩
    refine WP.spec_mono (B.signal_atNV hAT hmb n badge hn fun x' t tcb hk' ho hb hkt hr => ?_)
      fun _ ⟨σ', Ac', Lst', D', h1, h2, B', F⟩ => ⟨σ', Ac', Lst', D', heq.trans h1, h2, J.ofNat (V' := Z.vs) B' F,
        ZvK.rvm F.fk.1, fun x1 t1 hk1 ho1 hb1 ⟨x', hx', hr'⟩ => by
          obtain ⟨y0, hy0, hr0⟩ := ZvK.rvm F.fk.1 _ x' hx' hr'
          rw [hk] at hk1; cases hk1
          exact absurd ⟨ho1, t1.bv, y0, hb1, hy0, hr0⟩ hvm⟩
    rw [hk] at hk'
    cases hk'
    exact hvm ⟨ho, t, tcb, hb, hkt, hr⟩

/-- **`send_signal` at `VmEptState`, every arm, against `sendSignalVF`** (module docstring). (gen 42b73) `signalVFK`
without the frame. -/
theorem VmEptState.signalVF (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {n : U64} (hn : n ∈ Z.N) (badge : U64) :
    notification.send_signal st arI s a n badge ⦃ r =>
      ∃ (σ' : Fl4Spec.State Unit) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        Fl4Spec.sendSignalVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) n.bv badge.bv σ = ({((), σ')}, False) ∧
        σ'.domainTime = σ.domainTime ∧ VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D' r.1 r.2 σ' ⦄ :=
  WP.spec_mono (J.signalVFK hAT hVA hK hmb hn badge) fun _ ⟨σ', Ac', Lst', D', h1, h2, J', _⟩ =>
    ⟨σ', Ac', Lst', D', h1, h2, J'⟩

end

end

end Fl4Proofs.P3
