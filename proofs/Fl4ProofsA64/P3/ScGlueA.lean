/-
P3 (aarch64, A64-P3-MCS gen 7): **the laws `coreKeep` / `donLocalKeep`, the whole local `wakeTail`, and the SC
placement at boot** (ruling 00:22Z gen-7 items 3–4).

* **`SchedSRA.coreKeepA`** (IPC's `SchedOpsA.coreKeep` / `Endp.SchedOpsEA.coreKeep`, `CoreKeep` inline): two states
  related by `SchedSRA` at the same `m` (the join's `SR = ∃ Q' R', SchedSRA st {Z with Q := Q', R := R'} m κ`)
  agree on the current core and on every affinity word.
* **`DonLocalA`** (the MCS instance of IPC's `donLocal`, ruling gen 8 Q1): the notification's SC word, if not null,
  names a related SC whose `CORE` word is the current core. Membership of `Z.C` is part of it (the SC relation
  needs it, and nothing else in `SR` relates a notification's SC to `Z.C`).
* **`SchedSRA.donLocalKeepA`** (IPC's `SchedOpsA.donLocalKeep`): through the fixed map `κ` (`SchedSRN.scCore`) and the
  fixed current core, `DonLocalA` passes between related states agreeing on the notification's SC word.
* **`wake_tail_localA`** (`SchedOpsA.wakeTail`, local case, every case): `wake_tail_nodonateA` or
  `wake_tail_donateA`, selected by the words; `DonLocalA` supplies the donation's placement. (Gen 10) it is the
  corollary of **`wake_tail_frameA`**, the same with the frame `MFrA` (`P3/ScSWrA`).
* **`boot_scPlacedA`** (item 3; x86 `SchedRel.scOut` / `scDisj` at boot): at A64-Boot's layout (`w0` and `w1` share
  the idle area and the kernel-state block; `w1` adds no SC) the idle SCs (`bootCA`, 128-byte objects at
  `idle_base + 8192 c + 4096`) have distinct names, are disjoint and lie off the idle TCBs, the IRQ node and the block.

No named premise. Hypotheses: as `wake_tail_*A`; `hL` / `hK` (the boot layouts, `[J]` premises of `jbootA`).
-/
import Fl4ProofsA64.P3.ScWakeDonA
import Fl4ProofsA64.P3.JBootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **`coreKeep` for `SchedSRA`** (module docstring). -/
theorem SchedSRA.coreKeepA {Z Z' : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ σ' : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (H' : SchedSRA st Z' m κ s' σ') (hT : Z'.T = Z.T) :
    L.cpu s' = L.cpu s ∧ ∀ u ∈ Z.T, L.mem s' (affA u) = L.mem s (affA u) :=
  ⟨H.cpu_eq H', fun u hu => H.aff_eq H' hu (by rw [hT]; exact hu)⟩

/-- **The MCS `donLocal`** (module docstring). -/
def DonLocalA (C : Set U64) (s : S) (n : U64) : Prop :=
  ∀ sc, L.mem s (nScSc n) = sc → sc ≠ 0#u64 → sc ∈ C ∧ L.mem s (scCoreA sc) = L.cpu s

/-- **`donLocalKeep` for `SchedSRA`** (module docstring). -/
theorem SchedSRA.donLocalKeepA {Z Z' : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ σ' : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (H' : SchedSRA st Z' m κ s' σ') (hC : Z'.C = Z.C)
    {n : U64} (hn : L.mem s' (nScSc n) = L.mem s (nScSc n)) (hd : DonLocalA (st := st) Z.C s n) :
    DonLocalA (st := st) Z.C s' n := by
  intro sc e h0
  obtain ⟨hsc, hc⟩ := hd sc (hn.symm.trans e) h0
  refine ⟨hsc, ?_⟩
  rw [H'.scCore sc (by rw [hC]; exact hsc), ← H.scCore sc hsc, hc, H.cpu_eq H']

/-- **The local wake tail with its frame** (`SchedOpsA.wakeTail`, local case; gen 10: `MFrA`). -/
theorem wake_tail_frameA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (a : A)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) {t n : U64} (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) (hN : NtfnScEqA m n (L.mem s) σ) (hst : StEqA Z.T (L.mem s) σ)
    (hnqs : ∀ d p, specPtr t ∉ σ.readyQueues d p) (hnq : specPtr t ∉ σ.releaseQueue)
    (hrunt : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hd : DonLocalA (st := st) Z.C s n) :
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
  by_cases h0 : L.mem s (scA t) = 0#u64
  · by_cases h1 : L.mem s (nScSc n) = 0#u64
    · exact WP.spec_mono (wake_tail_nodonateA H a ht hon hst hN hnq (Or.inr (Or.inl h1)))
        fun r ⟨e1, σ', Q', e2, H', F⟩ => ⟨e1, σ', Q', Z.R, e2, H', F⟩
    · obtain ⟨hC, hc⟩ := hd _ rfl h1
      by_cases h2 : L.mem s (scTcbA (L.mem s (nScSc n))) = 0#u64
      · exact wake_tail_donateA H a hmb ht hon hN hst hnqs hnq hrunt h0 rfl h1 hC h2 hc
      · exact WP.spec_mono (wake_tail_nodonateA H a ht hon hst hN hnq (Or.inr (Or.inr ⟨hC, h2⟩)))
          fun r ⟨e1, σ', Q', e2, H', F⟩ => ⟨e1, σ', Q', Z.R, e2, H', F⟩
  · exact WP.spec_mono (wake_tail_nodonateA H a ht hon hst hN hnq (Or.inl h0))
      fun r ⟨e1, σ', Q', e2, H', F⟩ => ⟨e1, σ', Q', Z.R, e2, H', F⟩

/-- **The local wake tail** (`SchedOpsA.wakeTail`, local case; module docstring). -/
theorem wake_tail_localA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (a : A)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) {t n : U64} (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) (hN : NtfnScEqA m n (L.mem s) σ) (hst : StEqA Z.T (L.mem s) σ)
    (hnqs : ∀ d p, specPtr t ∉ σ.readyQueues d p) (hnq : specPtr t ∉ σ.releaseQueue)
    (hrunt : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hd : DonLocalA (st := st) Z.C s n) :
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
      SchedSRA st { Z with Q := Q', R := R' } m κ r.1 σ' ⦄ :=
  WP.spec_mono (wake_tail_frameA H a hmb ht hon hN hst hnqs hnq hrunt hd)
    fun _ ⟨e1, σ', Q', R', e2, H', _⟩ => ⟨e1, σ', Q', R', e2, H'⟩

end

/-! ## The SC placement at boot -/

/-- **`ScPlacedA` at boot** (module docstring). -/
theorem boot_scPlacedA {kb ib now mt : U64} {nc : Nat} (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) :
    ScPlacedA (bootThA kb ib nc) kb (bootCA ib nc) (bootMA ib nc) (bootSA kb ib nc now mt) := by
  have hname : ∀ i, i < nc → scNameA (bootMA ib nc) (idleSA ib i) =
      if i = 0 then Fl4SpecA64.idleScPtr else specPtr (idleSA ib i) := by
    intro i hi
    by_cases e : i = 0
    · subst e; rw [if_pos rfl]; exact bootRen0 hL
    · rw [if_neg e]; exact bootRen hL (Nat.pos_of_ne_zero e) hi
  have hsz : ∀ p x n, (bootSA kb ib nc now mt).kheap p = some (.schedContext x n) → n = 0 := by
    intro p x n h
    rw [bootSA_kheap] at h
    unfold bootKA at h
    split_ifs at h <;> cases h <;> rfl
  have h128 : 2 ^ (0 + Fl4SpecA64.minSchedContextBits) = 128 := by unfold Fl4SpecA64.minSchedContextBits; rfl
  have hf := hL.fit
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ e
    rw [hname i hi, hname j hj] at e
    by_cases ei : i = 0 <;> by_cases ej : j = 0
    · rw [ei, ej]
    · rw [if_pos ei, if_neg ej] at e; exact absurd e.symm (idleSA_ne_sc hL hj)
    · rw [if_neg ei, if_pos ej] at e; exact absurd e (idleSA_ne_sc hL hi)
    · rw [if_neg ei, if_neg ej] at e; rw [idleSA_inj hL hi hj e]
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne x n x' n' h1 h2 a a1 a2
    have e1 := hsz _ _ _ h1
    have e2 := hsz _ _ _ h2
    subst e1 e2
    unfold ScObjA at a1 a2
    rw [h128, idleSA_val hL hi] at a1
    rw [h128, idleSA_val hL hj] at a2
    have : i ≠ j := fun e => hne (by rw [e])
    omega
  · rintro _ ⟨i, hi, rfl⟩ x n h1 a a1
    have e1 := hsz _ _ _ h1
    subst e1
    unfold ScObjA at a1
    rw [h128, idleSA_val hL hi] at a1
    have hap := hK.apart
    unfold ksSizeA at hap ⊢
    refine ⟨fun p k hp => ?_, by omega⟩
    rcases bootTh_loc hL hK hp with ⟨c, hc, -, hv, -, hs⟩ | ⟨-, q, hq, hv, -, hs⟩
    · rw [hv, hs]
      by_cases e : c = i
      · subst e; omega
      · omega
    · rw [hv, hs]; omega

end

end Fl4ProofsA64.P3.Sched
