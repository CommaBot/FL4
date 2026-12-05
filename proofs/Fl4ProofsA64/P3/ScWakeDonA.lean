/-
P3 (aarch64, A64-P3-MCS gen 7): **`maybe_donate_sched_context` with a donation and the local wake tail with a
donation** (ruling 00:22Z gen-7 item 2; x86 `P3/ScDonateRef`'s `maybe_donate_refines` and `P3/IpcWake`'s
`wakeTail_top`, ported).

* `SchedSRN.qBit0`: a thread of the current core in no spec ready queue has its `Q_QUEUED` bit clear.
* `SchedSRN.donAddr`: the two donation words are aligned and distinct.
* **`maybe_donate_localA`** (x86 `maybe_donate_refines`, donation case): the thread has no SC, the notification's
  SC `sc ∈ Z.C` is bound to no TCB and lies on the current core (**`hcpu`, the ruled `donLocal`**, so `donate`'s
  `migrate_tcb` is the no-op): FL4's `maybe_donate_sched_context` (`donate` then `resume`) refines l4v's
  `maybe_donate_sc` (`sched_context_donate` then `sched_context_resume`) with a single outcome; `SchedSRA` holds
  after with new release lists (`SchedSRA.donateB`, `resume_refinesA`); the facts the rest of the wake tail reads
  (clock, TCB states and `t`'s SC, every TCB's state word, "`t` released ⇒ its SC's head not ready").
* **`wake_tail_donateA`** (`SchedOpsA.wakeTail`, the donation case): `rustWakeTail` against `specWakeTail` (the IPC
  line's texts, inline), with `SchedSRA {Z with Q := Q', R := R'}` after. With `wake_tail_nodonateA` (P3/ScTailA)
  this covers every case of the local `wakeTail`: `hno` there is the negation of `hts0 ∧ hsc0 ∧ hC ∧ htw0` here.

Gen 10 (ruling 01:39Z item 1): `maybe_donate_localA` also gives `SKeepA` / `SSzA` of the donation + resume
(`SKeepA.two`); **`SchedSRN.mwr_don`** / **`SchedSRN.mwr_two`** (moved here from `P3/ScFrameA`, `mwr_don` now through
`SchedSRN.qfoot_swr`) put its write set in `MWrA`, **`SchedSRN.don_mfr`** bundles it as `MFrA`, and
`wake_tail_donateA` carries the frame `MFrA` end to end.

No named premise. Hypotheses: `ht` / `hon` (local thread), `hN` (the notification's `SC` word, a projection of IPC's
`NtfnStateRel.sc`), `hst` (`StEqA`), `hnqs` / `hnq` (IPC's `NotQueued`), `hrunt` (IPC's `x.tcbState = .running`),
the case selectors `hts0` / `hsc0` / `hC` / `htw0`, `hcpu` (`donLocal`), `hmb` (the platform's `MIN_BUDGET`).
-/
import Fl4ProofsA64.P3.ScDonBA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- A thread of the current core in no spec ready queue has its `Q_QUEUED` bit clear. -/
theorem SchedSRN.qBit0 {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (hnqs : ∀ d p, specPtr t ∉ σ.readyQueues d p) : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64 := by
  by_contra h
  have hq := (H.core.queued t ht).1 h
  rw [hon] at hq
  exact hnqs 0 _ (by rw [H.rest.rq _ (H.core.prio t ht)]; exact List.mem_map_of_mem hq)

/-- The donation's two words (the SC's `TCB` word, the TCB's `SC` word) are aligned and distinct. -/
theorem SchedSRN.donAddr {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {sc t : U64} (hsc : sc ∈ Z.C) (ht : t ∈ Z.T) :
    Aligned (scTcbA sc) ∧ Aligned (scA t) ∧ (scA t).val ≠ (scTcbA sc).val := by
  obtain ⟨x, n, hk, hx⟩ := H.scr.sc sc hsc
  have h24 := hx.hdr (K := 24#u64) (by simp) (by simp)
  have hF : ScFootA Z.C m σ (scTcbA sc) := by rw [scTcbA_eqSc]; exact ⟨sc, hsc, x, n, hk, hx.in_obj h24.2⟩
  have hFt := H.scp.th_out hF ((H.thT t).2 ht)
  have hT := H.core.tcbs t ht
  have hTf := hT.fits
  have hTa := hT.align
  simp only [ObjKindA.size] at hFt
  have hv2 : (scA t).val = t.val + 3464 := by
    show (wa t 3464#u64).val = _
    rw [wa_valm]; have : (3464#u64 : U64).val = 3464 := by simp
    omega
  refine ⟨by rw [scTcbA_eqSc]; exact h24.1, by unfold Aligned; rw [hv2]; omega, by rw [hv2]; omega⟩

/-- **The donation + resume write set is in `MWrA`** (gen 9, moved from `P3/ScFrameA`). -/
theorem SchedSRN.mwr_don {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {b sc t : U64} (hsc : sc ∈ Z.C) (ht : t ∈ Z.T)
    (hb : b = scTcbA sc ∨ b = scA t ∨ L.QFootN s (t :: Z.R (L.cpu s)) (L.cpu s) RelOffs t b ∨
        b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) : MWrA (st := st) Z m σ s b := by
  rcases hb with e | e | e | e
  · obtain ⟨x, n, hk, hx⟩ := H.scr.sc sc hsc
    have h24 := hx.hdr (K := 24#u64) (by simp) (by simp)
    exact Or.inl (by rw [e, scTcbA_eqSc]; exact ⟨sc, hsc, x, n, hk, hx.in_obj h24.2⟩)
  · exact Or.inr (Or.inr ⟨t, ht, Or.inl e⟩)
  · refine Or.inr (H.qfoot_swr (fun w hw => ?_) H.sch.cpuCs ht e)
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact (H.relAct w hw).1
  · rw [e]; exact Or.inr H.repr_swr

/-- The unbinding's two words are in `MWrA` (gen 9, moved from `P3/ScFrameA`). -/
theorem SchedSRN.mwr_two {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {b sc t : U64} (hsc : sc ∈ Z.C) (ht : t ∈ Z.T)
    (hb : b = scTcbA sc ∨ b = scA t) : MWrA (st := st) Z m σ s b :=
  H.mwr_don hsc ht (hb.elim Or.inl (fun e => Or.inr (Or.inl e)))

/-- (gen 10) **The donation's frame as `MFrA`.** -/
theorem SchedSRN.don_mfr {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ σ' : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) {sc t : U64} (hsc : sc ∈ Z.C) (ht : t ∈ Z.T)
    (hw : WritesIn st s s' (fun b => b = scTcbA sc ∨ b = scA t ∨
      L.QFootN s (t :: Z.R (L.cpu s)) (L.cpu s) RelOffs t b ∨ b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM))
    (hK : SKeepA σ σ' ∧ SSzA σ σ') : MFrA (st := st) Z m s s' σ σ' :=
  ⟨hw.mono fun _ hb => H.mwr_don hsc ht hb, hK.1, hK.2⟩

/-- An SC word read as the spec's SC reference (`optScA`) names the SC. -/
theorem scNameA_of_optSc {m : Fl4SpecA64.McState} {w : U64} {N : Fl4SpecA64.ObjRef} (h : optScA m w = some N) :
    scNameA m w = N := by
  unfold optScA at h
  split_ifs at h
  injection h

/-- **`maybe_donate_sched_context` with a donation, local case** (module docstring; x86 `maybe_donate_refines`). -/
theorem maybe_donate_localA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (a : A)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) {t n sc : U64} (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) (hN : NtfnScEqA m n (L.mem s) σ) (hst : StEqA Z.T (L.mem s) σ)
    (hnqs : ∀ d p, specPtr t ∉ σ.readyQueues d p) (hnq : specPtr t ∉ σ.releaseQueue)
    (hrunt : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hts0 : L.mem s (scA t) = 0#u64) (hscn : L.mem s (nScSc n) = sc) (hsc0 : sc ≠ 0#u64) (hC : sc ∈ Z.C)
    (htw0 : L.mem s (scTcbA sc) = 0#u64) (hcpu : L.mem s (scCoreA sc) = L.cpu s) :
    notification.maybe_donate_sched_context st ar s a t n ⦃ r => r.2 = a ∧ ∃ σ' R',
      Fl4SpecA64.maybeDonateSc (Z := Unit) (specPtr t) (specPtr n) σ = ({((), σ')}, False) ∧
      σ'.curTime = σ.curTime ∧
      (specPtr t ∈ σ'.releaseQueue → ∀ y k, σ'.kheap (scNameA m sc) = some (.schedContext y k) →
        Fl4SpecA64.refillReady σ'.curTime (Fl4SpecA64.refillHd y) = false) ∧
      (∀ u x, σ'.kheap u = some (.tcb x) → ∃ x0, σ.kheap u = some (.tcb x0) ∧ x0.tcbState = x.tcbState) ∧
      (∀ x, σ'.kheap (specPtr t) = some (.tcb x) → x.tcbSchedContext = some (scNameA m sc)) ∧
      (∀ y ∈ Z.T, L.mem r.1 (stA y) = L.mem s (stA y)) ∧
      (∀ p, p ≠ specPtr t → p ≠ scNameA m sc → σ'.kheap p = σ.kheap p) ∧
      (∀ x, σ.kheap (specPtr t) = some (.tcb x) →
        σ'.kheap (specPtr t) = some (.tcb { x with tcbSchedContext := some (scNameA m sc) })) ∧
      (SKeepA σ σ' ∧ SSzA σ σ') ∧
      WritesIn st s r.1 (fun b => b = scTcbA sc ∨ b = scA t ∨ L.QFootN s (t :: Z.R (L.cpu s)) (L.cpu s) RelOffs t b ∨
        b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ∧
      SchedSRA st { Z with R := R' } m κ r.1 σ' ⦄ := by
  obtain ⟨xt, hkt, hsct⟩ := H.sch.tcb t ht
  have hxt0 : xt.tcbSchedContext = none := by rw [hsct, hts0]; simp [optScA]
  obtain ⟨z, hkn, hzs⟩ := hN
  obtain ⟨xs, ns, hks, hxs⟩ := H.scr.sc sc hC
  have hzN : z.ntfnSc = some (scNameA m sc) := by
    rw [hzs, hscn]; unfold optScA; rw [if_neg hsc0]; rfl
  have hni : NotIdleScA m (scNameA m sc) :=
    ⟨fun e => H.inv.ntfnIdle _ z hkn (by rw [hzN, e]), fun c hc e => H.inv.ntfnIdleOf _ z hkn c hc (by rw [hzN, e])⟩
  have hx0 : xs.scTcb = none := by rw [hxs.tcb, ← scTcbA_eqSc, htw0, optRefS_zero]
  have hNT : scNameA m sc ≠ specPtr t := fun e => by rw [e, hkt] at hks; cases hks
  obtain ⟨hA1, hA2, hne⟩ := H.donAddr hC ht
  have H2 := H.donateB hC ht hsc0 htw0 hts0 hni hks hkt
  obtain ⟨-, -, tK, -⟩ := H.donW hC ht ((writesIn_wr hA1).trans (writesIn_wr hA2))
  have hcpu2 : L.cpu (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) = L.cpu s := by
    rw [L.cpu_wr, L.cpu_wr]
  have hon2 : L.mem (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) (affA t) =
      L.cpu (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) := by
    rw [hcpu2, show affA t = wa t 3520#u64 from rfl, tK t ht 3520#u64 (by simp) (by simp) (fun _ => by simp)]
    exact hon
  have hcpuS : L.mem (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) (scCoreA sc) =
      L.cpu (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) := by
    rw [hcpu2, H2.scCore sc hC, ← H.scCore sc hC]; exact hcpu
  have htw2 : L.mem (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) (scTcbA sc) = t := by
    rw [L.mem_wr_ne hA2 hA1 hne, L.mem_wr_same hA1]
  have hts2 : L.mem (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) (scA t) = sc := L.mem_wr_same hA2
  have hstK : ∀ u ∈ Z.T, L.mem (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) (stA u) = L.mem s (stA u) := fun u hu => by
    rw [stA_eq]; exact tK u hu 3328#u64 (by simp) (by simp) (fun _ => by simp)
  have hrunt2 : ∀ x, (donStA σ (scNameA m sc) (specPtr t) xs ns xt).kheap (specPtr t) = some (.tcb x) →
      Fl4SpecA64.runnable x.tcbState = true := by
    intro x hx
    rw [donStA_kheap hNT, if_pos rfl] at hx; cases hx; exact hrunt xt hkt
  have hst2 : StEqA Z.T (L.mem (L.wr (L.wr s (scTcbA sc) t) (scA t) sc))
      (donStA σ (scNameA m sc) (specPtr t) xs ns xt) := by
    intro u hu x hx
    rw [hstK u hu]
    rw [donStA_kheap hNT] at hx
    split_ifs at hx with h1 h2
    · cases hx; exact hst u hu xt (by rw [h1]; exact hkt)
    · cases hx
    · exact hst u hu x hx
  have hspec : ∀ σ', Fl4SpecA64.schedContextResume (Z := Unit) (scNameA m sc)
      (donStA σ (scNameA m sc) (specPtr t) xs ns xt) = ({((), σ')}, False) →
      Fl4SpecA64.maybeDonateSc (Z := Unit) (specPtr t) (specPtr n) σ = ({((), σ')}, False) := by
    intro σ' hres
    unfold Fl4SpecA64.maybeDonateSc Fl4SpecA64.getTcbObjRef
    rw [nd_bind_oneSc (threadGet_eqSc _ hkt)]
    simp only [Fl4Spec.NonDet.when]
    rw [if_pos hxt0]
    refine (nd_bind_oneSc (getNtfnSc_eqSc hkn) _).trans ?_
    rw [hzs, hscn,
      show optScA m sc = some (scNameA m sc) by unfold optScA; rw [if_neg hsc0]; rfl]
    show (do
      let scTcb ← Fl4SpecA64.getScObjRef Fl4SpecA64.SchedContext.scTcb (scNameA m sc)
      if scTcb = none then (do
        Fl4SpecA64.schedContextDonate (scNameA m sc) (specPtr t)
        Fl4SpecA64.schedContextResume (scNameA m sc)) else Fl4Spec.NonDet.pure ()) σ = _
    rw [nd_bind_oneSc (getScTcb_eqSc hks), hx0, if_pos (show (none : Option Fl4SpecA64.ObjRef) = none from rfl),
      nd_bind_oneSc (donate_specA hks hkt hx0)]
    exact hres
  unfold notification.maybe_donate_sched_context
  refine WP.spec_bind (obj.Tcb.sc.spec s t) ?_
  rintro i rfl
  rw [if_pos hts0]
  refine WP.spec_bind (ntfn_sc_specSc s n) ?_
  rintro i1 rfl
  rw [hscn]
  refine WP.spec_bind (obj.Sc.is_null.spec _) ?_
  rintro b rfl
  rw [if_neg (by simpa using hsc0)]
  refine WP.spec_bind (obj.Sc.tcb.spec s _) ?_
  rintro i2 rfl
  rw [if_pos htw0]
  refine WP.spec_bind (donate_localA s a sc t htw0 (by rw [hon2, hcpuS])) ?_
  rintro r rfl
  refine WP.spec_mono (resume_refinesA H2 a hmb hC ht hon2 htw2 hts2 hsc0 hcpuS hni (H2.qBit0 ht hon2 hnqs)
    ((H2.relOn ht hon2).2 hnq) hnqs hrunt2 hst2) ?_
  rintro r ⟨hr2, σ', R', hres, hk', -, hct', -, hrel', hst', hwR, H'⟩
  have hwD : WritesIn st s (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) (fun b => b = scTcbA sc ∨ b = scA t) :=
    (writesIn_wr hA1).trans (writesIn_wr hA2)
  refine ⟨hr2, σ', R', hspec σ' hres, hct', fun hm y k hy => ?_, fun u x hx => ?_, fun x hx => ?_,
    fun y hy => (hst' y hy).trans (hstK y hy), fun p h1 h2 => ?_, fun x hx => ?_,
    SKeepA.two (ys := { xs with scTcb := some (specPtr t) }) (o := some (scNameA m sc))
      (fun p => by rw [hk', donStA_kheap hNT]) hks hkt, (hwD.trans hwR).mono fun b hb => ?_, H'⟩
  · rw [hct']; exact hrel' hm y k (by rw [← hk']; exact hy)
  · rw [hk', donStA_kheap hNT] at hx
    split_ifs at hx with h1 h2
    · cases hx; exact ⟨xt, by rw [h1]; exact hkt, rfl⟩
    · cases hx
    · exact ⟨x, hx, rfl⟩
  · rw [hk', donStA_kheap hNT, if_pos rfl] at hx; cases hx; rfl
  · rw [hk', donStA_kheap hNT, if_neg h1, if_neg h2]
  · rw [hkt] at hx; cases hx; rw [hk', donStA_kheap hNT, if_pos rfl]
  · rcases hb with (e | e) | (e | e)
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [hcpu2] at e
      unfold LawfulStore.QFootN LawfulStore.NodeOf at e ⊢
      simpa only [nodeAt_of_ksb (show L.ksb (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) = L.ksb s by
        rw [L.ksb_wr, L.ksb_wr]), hcpu2] using e
    · rw [hcpu2, nodeAt_of_ksb (show L.ksb (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) = L.ksb s by
        rw [L.ksb_wr, L.ksb_wr])] at e
      exact Or.inr (Or.inr (Or.inr e))

/-- **The local wake tail with a donation** (`SchedOpsA.wakeTail`, the donation case; module docstring). -/
theorem wake_tail_donateA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (a : A)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) {t n sc : U64} (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) (hN : NtfnScEqA m n (L.mem s) σ) (hst : StEqA Z.T (L.mem s) σ)
    (hnqs : ∀ d p, specPtr t ∉ σ.readyQueues d p) (hnq : specPtr t ∉ σ.releaseQueue)
    (hrunt : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hts0 : L.mem s (scA t) = 0#u64) (hscn : L.mem s (nScSc n) = sc) (hsc0 : sc ≠ 0#u64) (hC : sc ∈ Z.C)
    (htw0 : L.mem s (scTcbA sc) = 0#u64) (hcpu : L.mem s (scCoreA sc) = L.cpu s) :
    (do
      let (s4, a2) ← notification.maybe_donate_sched_context st ar s a t n
      let b1 ← sched.is_schedulable st s4 t
      let s5 ← if b1 then sched.possible_switch_to st s4 t else ok s4
      let s6 ← notification.unblock_sporadic st s5 t
      ok (s6, a2)) ⦃ r => r.2 = a ∧ ∃ σ' Q' R',
      (do
        Fl4SpecA64.maybeDonateSc (Z := Unit) (specPtr t) (specPtr n)
        let b ← Fl4Spec.NonDet.gets (Fl4SpecA64.schedulable (Z := Unit) (specPtr t))
        Fl4Spec.NonDet.when b <| Fl4SpecA64.possibleSwitchTo (specPtr t)
        let scopt ← Fl4SpecA64.getTcbObjRef Fl4SpecA64.Tcb.tcbSchedContext (specPtr t)
        Fl4SpecA64.ifSporadicCurScTestRefillUnblockCheck scopt) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with Q := Q', R := R' } m κ r.1 σ' ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
  refine WP.spec_bind (maybe_donate_localA H a hmb ht hon hN hst hnqs hnq hrunt hts0 hscn hsc0 hC htw0 hcpu) ?_
  rintro ⟨s3, a3⟩ ⟨hra, σ3, R', hd, -, hrel3, hTk3, hTsc3, hst3, -, -, hK3, hw3, H3⟩
  dsimp only at hra hst3 H3 hw3
  have F3 := H.toSchedSRN.don_mfr hC ht hw3 hK3
  subst hra
  refine let_pairSc s3 a3 (fun s4 a2 => do
      let b1 ← sched.is_schedulable st s4 t
      let s5 ← if b1 then sched.possible_switch_to st s4 t else ok s4
      let s6 ← notification.unblock_sporadic st s5 t
      ok (s6, a2)) _ ?_
  beta_reduce
  have hon3 : L.mem s3 (affA t) = L.cpu s3 := by
    have e1 := H.sch.aff t ht
    have e2 := H3.sch.aff t ht
    rw [e1] at e2
    injection e2 with e2
    rw [UScalar.eq_of_val_eq e2.symm, show L.cpu s3 = L.cpu s from
      UScalar.eq_of_val_eq (H3.sch.core.symm.trans H.sch.core)]
    exact hon
  have hst3' : StEqA Z.T (L.mem s3) σ3 := fun u hu x hx => by
    obtain ⟨x0, h0, e0⟩ := hTk3 _ x hx
    rw [hst3 u hu, ← e0]; exact hst u hu x0 h0
  have hsw := switch_if_refinesA H3 t ht hon3 hst3'
  rw [is_schedulable_eqA] at hsw ⊢
  simp only [bind_ok] at hsw ⊢
  refine WP.spec_bind hsw ?_
  rintro s5 ⟨σ4, Q', hw2, hk4, hwr4, H4⟩
  obtain ⟨x4, hkt4, hsc4⟩ := H4.sch.tcb t ht
  rw [nd_gets_bindSc] at hw2
  have hrq4 : specPtr t ∈ σ4.releaseQueue → ∀ y n, σ4.kheap (scNameA m (L.mem s5 (scA t))) =
      some (.schedContext y n) → Fl4SpecA64.refillReady σ4.curTime (Fl4SpecA64.refillHd y) = false := by
    intro hm y k hy
    have hm3 : specPtr t ∈ σ3.releaseQueue := by rw [← H3.relQ_eq H4 rfl]; exact hm
    have hsf : Fl4SpecA64.schedulable (Z := Unit) (specPtr t) σ3 = false := by
      by_contra h; exact (schedulable_partsA (by simpa using h)).2 hm3
    have e43 : σ3 = σ4 := by
      simp only [Fl4Spec.NonDet.when, hsf, Bool.false_eq_true, ↓reduceIte] at hw2
      exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hw2))).2
    subst e43
    rw [scNameA_of_optSc (hsc4.symm.trans (hTsc3 x4 hkt4))] at hy
    exact hrel3 hm y k hy
  refine WP.spec_bind (unblock_sporadic_SRA H4 ht false hrq4) ?_
  rintro s6 ⟨σ', h3, H', F⟩
  rw [WP.spec_ok]
  refine ⟨rfl, σ', Q', R', ?_, H',
    (F3.trans (MFrA.of_sw hk4 hwr4) rfl rfl).trans (F.mfr H4.toSchedSRN) rfl rfl⟩
  have h3' : Fl4SpecA64.ifSporadicCurScTestRefillUnblockCheck (Z := Unit) (optScA m (L.mem s5 (scA t))) σ4 =
      ({((), σ')}, False) := h3
  unfold Fl4SpecA64.getTcbObjRef
  rw [nd_bind_oneSc hd, nd_gets_bindSc, nd_bind_oneSc hw2, nd_bind_oneSc (threadGet_eqSc _ hkt4), hsc4]
  exact h3'

end

end

end Fl4ProofsA64.P3.Sched
