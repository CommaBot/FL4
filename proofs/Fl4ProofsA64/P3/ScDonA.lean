/-
P3 (aarch64, A64-P3-MCS gen 4): **`maybe_donate_sched_context` without a donation** and **the wake-up's switch
step** over `SchedSRA` (x86 `P3/ScDonate`'s `maybe_donate_nodonate`; the `is_schedulable` / `possible_switch_to`
step of x86 `SchedHyps.wakeTail`'s proofs, `P3/SchedSwitch`), the pieces of the IPC line's `SchedOpsA.wakeTail`
that need no donation.

* **`maybe_donate_nodonateA`** (x86 `maybe_donate_nodonate`): when the thread has an SC, or the notification has
  none, or the notification's SC is bound to a TCB, FL4 and the spec change nothing.
* **`switch_if_refinesA`**: `let b ← is_schedulable t; if b then possible_switch_to t` refines
  `do sched ← gets (schedulable t); when sched (possible_switch_to t)` for a target on the current core
  (`possible_switch_to_refinesA`; ruling 22:45Z item 1: the l4v contracts take the local-core precondition).

The notification's `SC` word is related by **`NtfnScEqA`** (a projection of the IPC line's `NtfnStateRel`'s
`ntfn` / `NtfnRelA.sc`, passed like `StEqA`; renamed by `optScA`, see the handoff's open question on `optRef`).
No named premise.
-/
import Fl4ProofsA64.P3.ScSwitchA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- A notification's `SC` word (= the IPC line's `NtfnRelA.nScA`, `rfl`). -/
def nScSc (n : U64) : U64 := wa n layout.ntfn.SC

/-! ## The spec -/

section Spec
open Fl4SpecA64

/-- (x86 `partialInv_ntfn`) -/
theorem partialInv_ntfnSc (x : Notification) :
    partialInv KernelObject.notification (.notification x) = some x := by
  have hu : ∃! y, KernelObject.notification y = .notification x := ⟨x, rfl, fun y h => by cases h; rfl⟩
  unfold partialInv The
  simp only [hu, ↓reduceIte, ↓reduceDIte]
  have h := (Classical.choose_spec hu).1
  injection h with h
  rw [h]

theorem getSimpleKo_ntfnSc {σ : State Unit} {p : ObjRef} {z : Notification}
    (hk : σ.kheap p = some (.notification z)) :
    getSimpleKo (Z := Unit) KernelObject.notification p σ = ({(z, σ)}, False) := by
  unfold getSimpleKo
  rw [nd_bind_oneSc (getObject_eqSc hk)]
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.assert (σ := State Unit) (isSimpleType (.notification z)) σ =
    ({((), σ)}, False) by simp [Fl4Spec.NonDet.assert, isSimpleType, aType])]
  simp only [partialInv_ntfnSc]; rfl

theorem getNtfnSc_eqSc {σ : State Unit} {p : ObjRef} {z : Notification}
    (hk : σ.kheap p = some (.notification z)) :
    getNtfnObjRef (Z := Unit) Notification.ntfnSc p σ = ({(z.ntfnSc, σ)}, False) := by
  show getSkObjRef KernelObject.notification Notification.ntfnSc p σ = _
  unfold getSkObjRef
  rw [nd_bind_oneSc (getSimpleKo_ntfnSc hk)]; rfl

theorem getScTcb_eqSc {σ : State Unit} {p : ObjRef} {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) :
    getScObjRef (Z := Unit) SchedContext.scTcb p σ = ({(y.scTcb, σ)}, False) := by
  unfold getScObjRef
  rw [nd_bind_oneSc (getSchedContext_eqA hk)]; rfl

end Spec

/-! ## FL4 -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem ntfn_sc_specSc (s : S) (n : obj.Ntfn) : obj.Ntfn.sc st n s ⦃ v => v = L.mem s (nScSc n) ⦄ := by
  unfold obj.Ntfn.sc; step*; simp_all [nScSc]

theorem scTcbA_eqSc (c : U64) : scTcbA c = scWA c 24#u64 := by unfold scTcbA scWA layout.sc.TCB; rfl

/-- **The notification's `SC` word is its spec `ntfn_sc`** (renamed; a projection of the IPC line's
`NtfnStateRel`). -/
def NtfnScEqA (m : Fl4SpecA64.McState) (n : U64) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) : Prop :=
  ∃ z, σ.kheap (specPtr n) = some (.notification z) ∧ z.ntfnSc = optScA m (mem (nScSc n))

variable {A : Type} {ar : machine.Arch A}

/-- **No donation** (x86 `maybe_donate_nodonate`): the thread has an SC, or the notification has none, or the
notification's SC is bound to a TCB. -/
theorem maybe_donate_nodonateA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (a : A) (t n : U64) (ht : t ∈ Z.T) (hN : NtfnScEqA m n (L.mem s) σ)
    (hno : L.mem s (scA t) ≠ 0#u64 ∨ L.mem s (nScSc n) = 0#u64 ∨
      (L.mem s (nScSc n) ∈ Z.C ∧ L.mem s (scTcbA (L.mem s (nScSc n))) ≠ 0#u64)) :
    notification.maybe_donate_sched_context st ar s a t n ⦃ r =>
      r = (s, a) ∧ Fl4SpecA64.maybeDonateSc (Z := Unit) (specPtr t) (specPtr n) σ = ({((), σ)}, False) ⦄ := by
  obtain ⟨x, hkt, hsct⟩ := H.sch.tcb t ht
  obtain ⟨z, hkn, hzs⟩ := hN
  have pre :
      Fl4SpecA64.maybeDonateSc (Z := Unit) (specPtr t) (specPtr n) σ =
      (if L.mem s (scA t) = 0#u64 then Fl4Spec.NonDet.bind (Fl4SpecA64.getNtfnObjRef (Z := Unit) Fl4SpecA64.Notification.ntfnSc (specPtr n))
        (Fl4Spec.NonDet.maybeM fun scPtr => do
          let scTcb ← Fl4SpecA64.getScObjRef Fl4SpecA64.SchedContext.scTcb scPtr
          Fl4Spec.NonDet.when (scTcb = none) <| do
            Fl4SpecA64.schedContextDonate scPtr (specPtr t)
            Fl4SpecA64.schedContextResume scPtr)
       else Fl4Spec.NonDet.pure ()) σ := by
    unfold Fl4SpecA64.maybeDonateSc Fl4SpecA64.getTcbObjRef
    rw [nd_bind_oneSc (threadGet_eqSc _ hkt), hsct]
    simp only [Fl4Spec.NonDet.when]
    have e : (optScA m (L.mem s (scA t)) = none) ↔ L.mem s (scA t) = 0#u64 := by
      unfold optScA; split_ifs with h <;> simp [h]
    by_cases hp : L.mem s (scA t) = 0#u64
    · rw [if_pos (e.2 hp), if_pos hp]
    · rw [if_neg (fun h => hp (e.1 h)), if_neg hp]
  unfold notification.maybe_donate_sched_context
  refine WP.spec_bind (obj.Tcb.sc.spec s t) ?_
  rintro i rfl
  by_cases h0 : L.mem s (scA t) = 0#u64
  · rw [if_pos h0]
    refine WP.spec_bind (ntfn_sc_specSc s n) ?_
    rintro i1 rfl
    refine WP.spec_bind (obj.Sc.is_null.spec _) ?_
    rintro b rfl
    have hsp := pre
    rw [if_pos h0] at hsp
    by_cases h2 : L.mem s (nScSc n) = 0#u64
    · rw [if_pos (decide_eq_true h2), WP.spec_ok]
      refine ⟨rfl, hsp.trans ?_⟩
      refine (nd_bind_oneSc (getNtfnSc_eqSc hkn) _).trans ?_
      rw [hzs, h2, show optScA m 0#u64 = none by simp [optScA]]
      rfl
    · rw [if_neg (by simpa using h2)]
      refine WP.spec_bind (obj.Sc.tcb.spec s _) ?_
      rintro i2 rfl
      obtain ⟨hC, h3⟩ : L.mem s (nScSc n) ∈ Z.C ∧ L.mem s (scTcbA (L.mem s (nScSc n))) ≠ 0#u64 := by
        rcases hno with h | h | h
        · exact absurd h0 h
        · exact absurd h h2
        · exact h
      rw [if_neg h3, WP.spec_ok]
      refine ⟨rfl, hsp.trans ?_⟩
      obtain ⟨y, k, hky, hr⟩ := H.scr.sc _ hC
      refine (nd_bind_oneSc (getNtfnSc_eqSc hkn) _).trans ?_
      rw [hzs, show optScA m (L.mem s (nScSc n)) = some (scNameA m (L.mem s (nScSc n))) by
        unfold optScA; rw [if_neg h2]; rfl]
      show (do
        let scTcb ← Fl4SpecA64.getScObjRef Fl4SpecA64.SchedContext.scTcb (scNameA m (L.mem s (nScSc n)))
        Fl4Spec.NonDet.when (scTcb = none) <| do
          Fl4SpecA64.schedContextDonate (scNameA m (L.mem s (nScSc n))) (specPtr t)
          Fl4SpecA64.schedContextResume (scNameA m (L.mem s (nScSc n)))) σ = _
      rw [nd_bind_oneSc (getScTcb_eqSc hky), hr.tcb, ← scTcbA_eqSc, optRefS_ne h3]
      simp only [Fl4Spec.NonDet.when]
      rw [if_neg (by simp)]
      rfl
  · rw [if_neg h0, WP.spec_ok]
    refine ⟨rfl, ?_⟩
    rw [pre, if_neg h0]
    rfl

/-- **The wake-up's switch step** for a target on the current core: `is_schedulable` then `possible_switch_to`
refines `gets (schedulable t)` then `when … possible_switch_to t` (single spec outcome, heap kept; gen 10: FL4 writes
in `SWrA`). -/
theorem switch_if_refinesA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (t : U64) (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (hst : StEqA Z.T (L.mem s) σ) :
    (do
      let b ← sched.is_schedulable st s t
      if b then sched.possible_switch_to st s t else ok s) ⦃ s' => ∃ σ' Q',
      (do
        let b ← Fl4Spec.NonDet.gets (Fl4SpecA64.schedulable (Z := Unit) (specPtr t))
        Fl4Spec.NonDet.when (b = true) (Fl4SpecA64.possibleSwitchTo (Z := Unit) (specPtr t))) σ =
        ({((), σ')}, False) ∧ σ'.kheap = σ.kheap ∧ WritesIn st s s' (SWrA (st := st) Z s) ∧
        SchedSRA st { Z with Q := Q' } m κ s' σ' ⦄ := by
  rw [is_schedulable_eqA, bind_ok, schedulable_eqA H.toSchedSRN ht (H.relOn ht hon) hst]
  by_cases hs : Fl4SpecA64.schedulable (specPtr t) σ = true
  · rw [if_pos hs]
    refine WP.spec_mono (possible_switch_to_refinesA H t ht hon (schedulable_partsA hs).1 hst) ?_
    rintro s' ⟨σ', Q', h1, h2, hw, H'⟩
    refine ⟨σ', Q', ?_, h2, hw, H'⟩
    rw [nd_gets_bindSc]
    simp only [Fl4Spec.NonDet.when]
    rw [if_pos hs]; exact h1
  · rw [if_neg hs, WP.spec_ok]
    refine ⟨σ, Z.Q, ?_, rfl, WritesIn.refl _ _, H⟩
    rw [nd_gets_bindSc]
    simp only [Fl4Spec.NonDet.when]
    rw [if_neg hs]; rfl

end

end

end Fl4ProofsA64.P3.Sched
