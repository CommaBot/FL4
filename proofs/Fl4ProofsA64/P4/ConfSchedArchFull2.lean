/-
P4 (DESIGN.md §9), confidentiality **C6-1a: `archSwitchToThread` at `SchedEq` level, with no FPU `[S]`** (`ConfSchedArchFull` is `ReadsEquiv`).
`archSwitchToThread_full_eval`: one-run union form (FPU disabled: `swF σ a' mr false`; enabled: `fpuPost (swF σ a' mr fpuEnabled) a tA mr2`); `archSwitchToThread_full_frame`: `curThread`
and `schedulerAction` unchanged; `archSwitchToThread_full_sched`: `SchedEq` and `AffectsEquiv` of two runs (premises of `archSwitchToThread_full_rr`, `hS : SchedEq`). No new premise.
-/
import Fl4ProofsA64.P4.ConfSchedArchFull
import Fl4ProofsA64.P4.ConfSchedAwaken

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

theorem archSwitchToThread_full_eval {σ : State DetExt} {a : ObjRef} {tA : Tcb} (hk : σ.kheap a = some (.tcb tA)) (hc : σ.archState.armCurrentVcpu = none)
    (hv : tA.tcbArch.tcbVcpu = none) {x : Unit × State DetExt} (h : x ∈ ((archSwitchToThread a : SMonad DetExt Unit) σ).1) :
    ∃ a' mr, ArchKeep a' σ ∧ ((TcbFlag.fpuDisabled ∈ tA.tcbFlags ∧ x.2 = swF σ a' mr false) ∨
      (TcbFlag.fpuDisabled ∉ tA.tcbFlags ∧ ∃ mr2, x.2 = fpuPost (swF σ a' mr σ.machineState.fpuEnabled) a tA mr2)) := by
  by_cases hf : TcbFlag.fpuDisabled ∈ tA.tcbFlags
  · obtain ⟨a', mr, ka, e⟩ := archSwitchToThread_eval ⟨hc, tA, hk, hv, hf⟩ h
    exact ⟨a', mr, ka, Or.inl ⟨hf, e⟩⟩
  · obtain ⟨a', mr, ka, hl⟩ := switch_prefix hk hc hv h
    obtain ⟨mr2, e⟩ := lazyFpuOn_eval (σ := swF σ a' mr σ.machineState.fpuEnabled) hk hf hl
    exact ⟨a', mr, ka, Or.inr ⟨hf, mr2, by rw [e]⟩⟩

theorem archSwitchToThread_full_frame {σ : State DetExt} {a : ObjRef} {tA : Tcb} (hk : σ.kheap a = some (.tcb tA)) (hc : σ.archState.armCurrentVcpu = none)
    (hv : tA.tcbArch.tcbVcpu = none) {x : Unit × State DetExt} (h : x ∈ ((archSwitchToThread a : SMonad DetExt Unit) σ).1) :
    x.2.curThread = σ.curThread ∧ x.2.schedulerAction = σ.schedulerAction := by
  rcases archSwitchToThread_full_eval hk hc hv h with ⟨a', mr, -, ⟨-, e⟩ | ⟨-, mr2, e⟩⟩ <;> exact ⟨by rw [e]; rfl, by rw [e]; rfl⟩

/-- `fpuPost` of the same candidate in two `SchedEq` states. -/
theorem SchedEq.fpuPost {aag : PASA L} {s t : State DetExt} {a : ObjRef} {tA : Tcb} {mr mr' : MachineStateRest} (h : SchedEq aag s t)
    (hA : s.kheap a = some (.tcb tA)) (hB : t.kheap a = some (.tcb tA)) : SchedEq aag (fpuPost s a tA mr) (fpuPost t a tA mr') :=
  fun c a0 => { h c a0 with states := fun d hd => StatesEquivFor.fpuPost ((h c a0).states d hd) hA hB (Or.inl rfl) }

/-- `ConfSchedTop`'s `SchedEq.swF`/`AffectsEquiv.swF` (primed: `ConfSchedTop` imports this module in 1b, which then drops its copies). -/
theorem SchedEq.swF' {aag : PASA L} {s t : State DetExt} (h : SchedEq aag s t) {a a' : ArchState} {mr mr' : MachineStateRest}
    (ka : ArchKeep a s) (ka' : ArchKeep a' t) : SchedEq aag (swF s a mr false) (swF t a' mr' false) :=
  fun c a0 => { h c a0 with states := fun d hd => StatesEquivFor.swF ((h c a0).states d hd) ⟨ka.tbl, ka.vcpu, ka.nlr, ka.own⟩ ⟨ka'.tbl, ka'.vcpu, ka'.nlr, ka'.own⟩ }

/-- **`archSwitchToThread`, no FPU `[S]`, at `SchedEq` level** (`archSwitchToThread_full_rr` with `hS : SchedEq`). -/
theorem archSwitchToThread_full_sched {aag : PASA L} {l : L} {s t : State DetExt} {a b : ObjRef} {tA tB : Tcb} (hS : SchedEq aag s t)
    (hA : AffectsEquiv aag l s t) (hcs : s.archState.armCurrentVcpu = none) (hct : t.archState.armCurrentVcpu = none)
    (hka : s.kheap a = some (.tcb tA)) (hkb : t.kheap b = some (.tcb tB)) (hva : tA.tcbArch.tcbVcpu = none) (hvb : tB.tcbArch.tcbVcpu = none)
    (hsw : a = b ∨ (¬ (aag.canRead a ∨ aag.canAffect l a) ∧ ¬ (aag.canRead b ∨ aag.canAffect l b)))
    (hds : ∀ p y, s.kheap p = some (.tcb y) → aag.objAbs p ∈ aag.domainAbs y.tcbDomain)
    (hdt : ∀ p y, t.kheap p = some (.tcb y) → aag.objAbs p ∈ aag.domainAbs y.tcbDomain) (hd : aag.DomainsDistinct)
    (hfs : FpuDom s) (hft : FpuDom t) (hda : tA.tcbDomain = s.curDomain) (hdb : tB.tcbDomain = t.curDomain)
    {p q : Unit × State DetExt} (hp : p ∈ ((archSwitchToThread a : SMonad DetExt Unit) s).1)
    (hq : q ∈ ((archSwitchToThread b : SMonad DetExt Unit) t).1) : SchedEq aag p.2 q.2 ∧ AffectsEquiv aag l p.2 q.2 := by
  by_cases hQ : aag.canRead a ∨ aag.canAffect l a
  · obtain rfl : a = b := hsw.resolve_right fun h => h.1 hQ
    obtain rfl : tA = tB := by
      have h0 : s.kheap a = t.kheap a := kheap_eq_of_obs (hS 0 .resumeCurThread) (hA.setCA 0 .resumeCurThread) hQ
      rw [hka, hkb] at h0
      exact KernelObject.tcb.inj (Option.some.inj h0)
    obtain ⟨a1, m1, k1, c1⟩ := archSwitchToThread_full_eval hka hcs hva hp
    obtain ⟨a2, m2, k2, c2⟩ := archSwitchToThread_full_eval hkb hct hvb hq
    rcases c1 with ⟨hf, e1⟩ | ⟨hf, mr1, e1⟩ <;> rcases c2 with ⟨hf2, e2⟩ | ⟨hf2, mr2, e2⟩
    · rw [e1, e2]; exact ⟨hS.swF' k1 k2, fun hc => StatesEquivFor.swF (hA hc) k1 k2⟩
    · exact absurd hf hf2
    · exact absurd hf2 hf
    · rw [e1, e2]
      have w1 := swR_equiv (aag := aag) (l := l) m1 k1
      have w2 := swR_equiv (aag := aag) (l := l) m2 k2
      have hAw := w1.2.symm.trans (hA.trans w2.2)
      exact ⟨SchedEq.fpuPost (w1.1.sched.symm.trans (hS.trans w2.1.sched)) hka hkb,
        fun hc => StatesEquivFor.fpuPost (hAw hc) hka hkb (Or.inl rfl)⟩
  · have hQ' : ¬ (aag.canRead b ∨ aag.canAffect l b) := hsw.elim (fun e => e ▸ hQ) (·.2)
    obtain ⟨r1, r2⟩ := switch_silent (l := l) hka hcs hva (owner_silent hds hd hfs hka hda hQ) hQ hp
    obtain ⟨r3, r4⟩ := switch_silent (l := l) hkb hct hvb (owner_silent hdt hd hft hkb hdb hQ') hQ' hq
    exact ⟨r1.sched.symm.trans (hS.trans r3.sched), r2.symm.trans (hA.trans r4)⟩

end

end Fl4ProofsA64.P4
