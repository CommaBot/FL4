/-
P4 (DESIGN.md §9), S2f, AArch64: **the arms of `fl4FinaliseCap`**, one `FinArm` per cap shape, and their assembly
into `FinOk` (`P4/AcFinRec`).

Closed here: the arms that write nothing (null, Untyped, domain, SchedControl, IRQ control, CNode, Zombie, and the
non-final reply, endpoint, notification, thread, scheduling-context and IRQ-handler caps).

Open (`FinRest`, each an arm statement): the final reply / endpoint / notification / thread / scheduling-context /
IRQ-handler caps (they wait for S1's scheduler frames and the S0 delta constructors: fault -> inactive, SC and Reply
unbinding) and the VCPU cap.

**`[W] ArchFinOk`** (approved by the Architect; discharged by S4): the arms of every arch cap except the VCPU cap. It
covers (1) the page-table unmapping behind frame and page-table caps, which needs S4's `state_vrefs`
(`extUnmapPage`, `extUnmapTable`, `unmapPage`, `unmapPageTable`); (2) ASID and ASID-pool deletion (`deleteAsid`,
`deleteAsidPool`); (3) finalisation of the FL4 Ext root caps (Stage-2 VSpace, HighVSpace). It also owes that these
arms keep the loop invariant `K`.
-/
import Fl4ProofsA64.P4.AcFinRec

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {K : State Unit → Prop}

/-- `FinOk` at one cap. -/
def FinArm (aag : PASA L) (K : State Unit → Prop) (Fn : FinFnA) (cap : Cap) : Prop :=
  ∀ (σ : State Unit) (slot : CslotPtr), PasRefined aag σ → K σ → HolderOkA σ slot.1 →
    capsOfState σ slot = some cap → aag.objAbs slot.1 = aag.subject →
    ∀ x ∈ (Fn cap (decide (isFinalCap' cap σ)) σ).1,
      Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ K x.2 ∧ ZombieOrNull x.1.1 ∧
        CapPolicyOk aag x.2 slot.1 x.1.1 ∧ CleanupOk aag x.1.2

theorem FinOk.of_arms {Fn : FinFnA} (h : ∀ cap, FinArm aag K Fn cap) : FinOk aag K Fn :=
  fun cap σ slot => h cap σ slot

/-- An arm that returns without writing. -/
theorem FinArm.pure {Fn : FinFnA} {cap : Cap} {rem : Cap}
    (h : ∀ σ slot, PasRefined aag σ → capsOfState σ slot = some cap → aag.objAbs slot.1 = aag.subject →
      ∀ x ∈ (Fn cap (decide (isFinalCap' cap σ)) σ).1, x = ((rem, .nullCap), σ) ∧ ZombieOrNull rem ∧
        CapPolicyOk aag σ slot.1 rem) : FinArm aag K Fn cap := by
  intro σ slot hp hk _ hc ho x hx
  obtain ⟨rfl, hz, hpol⟩ := h σ slot hp hc ho x hx
  exact ⟨Integrity.refl _ _, hp, hk, hz, hpol, CleanupOk.null⟩

/-- An arm that returns the null cap without writing. -/
theorem FinArm.null {Fn : FinFnA} {cap : Cap}
    (h : ∀ σ : State Unit, ∀ x ∈ (Fn cap (decide (isFinalCap' cap σ)) σ).1, x = ((.nullCap, .nullCap), σ)) :
    FinArm aag K Fn cap :=
  FinArm.pure fun σ _ _ _ _ x hx => ⟨h σ x hx, Or.inl rfl, CapPolicyOk.nullCap _ _⟩

/-- The arm of a final cap. -/
def FinalArm (aag : PASA L) (K : State Unit → Prop) (cap : Cap) : Prop :=
  ∀ (σ : State Unit) (slot : CslotPtr), PasRefined aag σ → K σ → HolderOkA σ slot.1 →
    capsOfState σ slot = some cap → aag.objAbs slot.1 = aag.subject → isFinalCap' cap σ →
    ∀ x ∈ (fl4FinaliseCap cap true σ).1,
      Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ K x.2 ∧ ZombieOrNull x.1.1 ∧
        CapPolicyOk aag x.2 slot.1 x.1.1 ∧ CleanupOk aag x.1.2

/-- A cap whose non-final arm writes nothing and whose final arm is `FinalArm`. -/
theorem FinArm.of_final {cap : Cap} (hf : FinalArm aag K cap)
    (hn : ∀ σ : State Unit, ∀ x ∈ (fl4FinaliseCap cap false σ).1, x = ((.nullCap, .nullCap), σ)) :
    FinArm aag K fl4FinaliseCap cap := by
  intro σ slot hp hk hh hc ho x hx
  by_cases h : isFinalCap' cap σ
  · rw [decide_eq_true h] at hx
    exact hf σ slot hp hk hh hc ho h x hx
  · rw [decide_eq_false h] at hx
    obtain rfl := hn σ x hx
    exact ⟨Integrity.refl _ _, hp, hk, Or.inl rfl, CapPolicyOk.nullCap _ _, CleanupOk.null⟩

/-- The arms still open (module docstring). -/
structure FinRest (aag : PASA L) (K : State Unit → Prop) : Prop where
  reply : ∀ r rr, FinalArm aag K (.replyCap r rr)
  endpoint : ∀ p b r, FinalArm aag K (.endpointCap p b r)
  notification : ∀ p b r, FinalArm aag K (.notificationCap p b r)
  thread : ∀ t, FinalArm aag K (.threadCap t)
  schedContext : ∀ sc n, FinalArm aag K (.schedContextCap sc n)
  irqHandler : ∀ i, FinalArm aag K (.irqHandlerCap i)
  vcpu : ∀ v, FinArm aag K fl4FinaliseCap (.archObjectCap (.vcpuCap v))

/-- **[W]** The S4 part of finalisation (module docstring): every arch cap but the VCPU cap. Besides `Integrity`,
`PasRefined` and the remainder facts, each arm also states that it **keeps the loop invariant `K`** (`FinArm`'s
`K x.2`): S4 owes that too (Architect ruling for `P4-FinInv`). -/
structure ArchFinOk (aag : PASA L) (K : State Unit → Prop) : Prop where
  arch : ∀ a : ArchCap, (∀ v, a ≠ .vcpuCap v) → FinArm aag K fl4FinaliseCap (.archObjectCap a)

/-! ## The arms that write nothing -/

theorem when_false_bind {α : Type} {m : SMonad Unit Unit} {c : Prop} [Decidable c] (hc : ¬ c)
    {f : Unit → SMonad Unit α} {σ : State Unit} {x : α × State Unit}
    (h : x ∈ ((NonDet.when c m >>= f) σ).1) : x ∈ (f () σ).1 := by
  obtain ⟨y, hy, h1⟩ := bind_mem h
  unfold NonDet.when at hy
  rw [if_neg hc] at hy
  have e : y = ((), σ) := hy
  subst e
  exact h1

theorem liftM_when_false {α : Type} {m : SMonad Unit Unit} {c : Prop} [Decidable c] (hc : ¬ c) {g : Unit → α}
    {σ : State Unit} {x : α × State Unit} (h : x ∈ (NonDet.liftM g (NonDet.when c m) σ).1) : x = (g (), σ) :=
  pure_mem (when_false_bind (f := fun u => Pure.pure (g u)) hc h)

/-- **The dispatch**: the closed arms, the open ones and the S4 bundle make `fl4FinaliseCap` `FinOk`. -/
theorem fl4FinaliseCap_finOk (hr : FinRest aag K) (ha : ArchFinOk aag K) : FinOk aag K fl4FinaliseCap := by
  refine FinOk.of_arms fun cap => ?_
  cases cap with
  | nullCap => exact FinArm.null fun σ x hx => pure_mem hx
  | untypedCap => exact FinArm.null fun σ x hx => pure_mem hx
  | domainCap => exact FinArm.null fun σ x hx => pure_mem hx
  | schedControlCap => exact FinArm.null fun σ x hx => pure_mem hx
  | irqControlCap => exact FinArm.null fun σ x hx => pure_mem hx
  | replyCap r rr =>
    exact FinArm.of_final (hr.reply r rr) fun σ x hx => liftM_when_false (by simp) hx
  | endpointCap p b r =>
    exact FinArm.of_final (hr.endpoint p b r) fun σ x hx => liftM_when_false (by simp) hx
  | notificationCap p b r =>
    exact FinArm.of_final (hr.notification p b r) fun σ x hx => liftM_when_false (by simp) hx
  | threadCap t =>
    refine FinArm.of_final (hr.thread t) fun σ x hx => ?_
    have h0 := when_false_bind (f := fun _ => finaliseCap (.threadCap t) false) (by simp) hx
    unfold finaliseCap at h0
    have h1 := when_false_bind (by simp) h0
    have h2 := when_false_bind (by simp) h1
    have h3 := when_false_bind (by simp) h2
    have h4 := when_false_bind (by simp) h3
    exact pure_mem h4
  | schedContextCap sc n =>
    refine FinArm.of_final (hr.schedContext sc n) fun σ x hx => ?_
    have h0 : x ∈ ((finaliseCap (.schedContextCap sc n) false : SMonad Unit (Cap × Cap)) σ).1 := hx
    unfold finaliseCap at h0
    have h1 := when_false_bind (by simp) h0
    have h2 := when_false_bind (by simp) h1
    have h3 := when_false_bind (by simp) h2
    have h4 := when_false_bind (by simp) h3
    have h5 := when_false_bind (by simp) h4
    exact pure_mem h5
  | irqHandlerCap i =>
    exact FinArm.of_final (hr.irqHandler i) fun σ x hx => pure_mem hx
  | cnodeCap o bits g =>
    intro σ slot hp hk _ hc ho x hx
    have e := pure_mem (show x ∈ ((Pure.pure (if decide (isFinalCap' (.cnodeCap o bits g) σ) = true then
      Cap.zombie o (some bits) (2 ^ bits) else .nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) σ).1 from hx)
    subst e
    have hown := hp.cnodeCap_owned ho hc
    refine ⟨Integrity.refl _ _, hp, hk, ?_, ?_, CleanupOk.null⟩
    · dsimp only
      split
      · exact Or.inr ⟨_, _, _, rfl⟩
      · exact Or.inl rfl
    · dsimp only
      split
      · exact CapPolicyOk.zombie_of_owned hp ho hown
      · exact CapPolicyOk.nullCap _ _
  | zombie p b n =>
    refine FinArm.pure (rem := .zombie p b n) fun σ slot hp hc ho x hx => ?_
    obtain ⟨y, hy, h1⟩ := bind_mem (show x ∈ ((NonDet.assert (decide (isFinalCap' (.zombie p b n) σ) = true) >>=
      fun _ => Pure.pure (Cap.zombie p b n, Cap.nullCap) : SMonad Unit (Cap × Cap)) σ).1 from hx)
    obtain ⟨-, e⟩ := hy
    subst e
    exact ⟨pure_mem h1, Or.inr ⟨_, _, _, rfl⟩, CapPolicyOk.of_slot hp hc⟩
  | archObjectCap a =>
    by_cases hv : ∃ v, a = .vcpuCap v
    · obtain ⟨v, rfl⟩ := hv
      exact hr.vcpu v
    · exact ha.arch a fun v e => hv ⟨v, e⟩

/-! ## The invocations -/

/-- **`fl4CapDelete`** keeps `Integrity` and `PasRefined`. -/
theorem fl4CapDelete_fin (hr : FinRest aag K) (ha : ArchFinOk aag K) (hS : FinStable aag K) {slot : CslotPtr}
    {σ : State Unit} (hp : PasRefined aag σ) (hk : K σ) (hown : aag.objAbs slot.1 = aag.subject)
    {y : Except Unit Unit × State Unit} (hy : y ∈ (fl4CapDelete slot σ).1) : FinPost aag K σ y.2 :=
  capDelete_fin (fl4FinaliseCap_finOk hr ha) hS hp hk hown (by rw [capDeleteGA_fl4]; exact hy)

/-- **`fl4CapRevoke`** keeps `Integrity` and `PasRefined`. -/
theorem fl4CapRevoke_fin (hr : FinRest aag K) (ha : ArchFinOk aag K) (hS : FinStable aag K) {slot : CslotPtr}
    {σ : State Unit} (hp : PasRefined aag σ) (hk : K σ) (hown : aag.objAbs slot.1 = aag.subject)
    {y : Except Unit Unit × State Unit} (hy : y ∈ (fl4CapRevoke slot σ).1) : FinPost aag K σ y.2 := by
  refine capRevoke_fin (fl4FinaliseCap_finOk hr ha) hS hp hk hown ?_
  rw [capDeleteGA_fl4, capRevokeGA_fl4]
  exact hy

end

end Fl4ProofsA64.P4
