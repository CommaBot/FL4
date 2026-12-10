/-
P4 (DESIGN.md §9), confidentiality **C4, the arms of `finaliseCap`** (the `[W] fc` premise of `RdCtx` split by cap shape).

The finaliser's outcome is a function of `(cap, final)` alone for every arm that writes nothing: null, Untyped, domain, SchedControl, IRQ control, CNode (a Zombie when final, else Null), Zombie
(asserts `final`), and every non-final reply / endpoint / notification / thread / scheduling-context / IRQ-handler cap (`finaliseCap_pure`). The remaining arms are the **final** reply, endpoint,
notification, thread, scheduling-context and IRQ-handler caps (the scheduler loops `cancelAllIpc`/`cancelAllSignals`, `suspend`, SC unbinding, `deletingIrqHandler`) and the arch caps:
they stay the named premise `[W] FcArms` (the same cut as `AcFinArms`'s `FinRest`/`ArchFinOk`). `RdCtx.fc` is then a theorem (`fc_of_arms`).
-/
import Fl4ProofsA64.P4.ConfInvRecDel
import Fl4ProofsA64.P4.ConfInvCancelAll

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

theorem when_false_bindD {α : Type} {m : SMonad DetExt Unit} {c : Prop} [Decidable c] (hc : ¬ c)
    {f : Unit → SMonad DetExt α} {σ : State DetExt} {x : α × State DetExt}
    (h : x ∈ ((NonDet.when c m >>= f) σ).1) : x ∈ (f () σ).1 := by
  obtain ⟨y, hy, h1⟩ := bind_mem h
  unfold NonDet.when at hy
  rw [if_neg hc] at hy
  have e : y = ((), σ) := hy
  subst e
  exact h1

theorem liftM_when_falseD {α : Type} {m : SMonad DetExt Unit} {c : Prop} [Decidable c] (hc : ¬ c) {g : Unit → α}
    {σ : State DetExt} {x : α × State DetExt} (h : x ∈ (NonDet.liftM g (NonDet.when c m) σ).1) : x = (g (), σ) :=
  pure_mem (when_false_bindD (f := fun u => Pure.pure (g u)) hc h)

/-- The caps whose **final** arm writes (module docstring); the arch caps are in this class for every `final`. -/
def ArmCap : Cap → Prop
  | .replyCap _ _ => True
  | .endpointCap _ _ _ => True
  | .notificationCap _ _ _ => True
  | .threadCap _ => True
  | .schedContextCap _ _ => True
  | .irqHandlerCap _ => True
  | _ => False

def ArchCapP : Cap → Prop
  | .archObjectCap _ => True
  | _ => False

/-- The caps whose finalisation (at this finality) is not a pure function of `(cap, final)`. -/
def ImpureFin (cap : Cap) (fin : Bool) : Prop := (fin = true ∧ ArmCap cap) ∨ ArchCapP cap

/-- **The pure arms**: the outcome is `(v, σ)` for a `v` depending on `(cap, final)` only. -/
theorem finaliseCap_pure {cap : Cap} {fin : Bool} (h : ¬ ImpureFin cap fin) :
    ∃ v : Cap × Cap, ∀ (σ : State DetExt) (x : (Cap × Cap) × State DetExt), x ∈ ((finaliseCap cap fin : SMonad DetExt (Cap × Cap)) σ).1 → x = (v, σ) := by
  cases cap with
  | nullCap => exact ⟨(.nullCap, .nullCap), fun σ x hx => pure_mem hx⟩
  | untypedCap d p b f => exact ⟨(.nullCap, .nullCap), fun σ x hx => pure_mem hx⟩
  | domainCap => exact ⟨(.nullCap, .nullCap), fun σ x hx => pure_mem hx⟩
  | schedControlCap => exact ⟨(.nullCap, .nullCap), fun σ x hx => pure_mem hx⟩
  | irqControlCap => exact ⟨(.nullCap, .nullCap), fun σ x hx => pure_mem hx⟩
  | cnodeCap r bits g => exact ⟨((if fin then Cap.zombie r (some bits) (2 ^ bits) else Cap.nullCap), .nullCap), fun σ x hx => pure_mem hx⟩
  | zombie r b n =>
    refine ⟨(.zombie r b n, .nullCap), fun σ x hx => ?_⟩
    obtain ⟨y, hy, h2⟩ := bind_mem hx
    have e : y.2 = σ := by rw [hy.2]
    rw [e] at h2
    exact pure_mem h2
  | replyCap r rr =>
    have hfin : fin = false := by
      cases fin
      · rfl
      · exact absurd (Or.inl ⟨rfl, trivial⟩) h
    subst hfin
    exact ⟨(.nullCap, .nullCap), fun σ x hx => liftM_when_falseD (by simp) hx⟩
  | endpointCap r b g =>
    have hfin : fin = false := by
      cases fin
      · rfl
      · exact absurd (Or.inl ⟨rfl, trivial⟩) h
    subst hfin
    exact ⟨(.nullCap, .nullCap), fun σ x hx => liftM_when_falseD (by simp) hx⟩
  | notificationCap r b g =>
    have hfin : fin = false := by
      cases fin
      · rfl
      · exact absurd (Or.inl ⟨rfl, trivial⟩) h
    subst hfin
    exact ⟨(.nullCap, .nullCap), fun σ x hx => liftM_when_falseD (by simp) hx⟩
  | threadCap r =>
    have hfin : fin = false := by
      cases fin
      · rfl
      · exact absurd (Or.inl ⟨rfl, trivial⟩) h
    subst hfin
    refine ⟨(.nullCap, .nullCap), fun σ x hx => ?_⟩
    unfold finaliseCap at hx
    have h1 := when_false_bindD (by simp) hx
    have h2 := when_false_bindD (by simp) h1
    have h3 := when_false_bindD (by simp) h2
    have h4 := when_false_bindD (by simp) h3
    exact pure_mem h4
  | schedContextCap sc n =>
    have hfin : fin = false := by
      cases fin
      · rfl
      · exact absurd (Or.inl ⟨rfl, trivial⟩) h
    subst hfin
    refine ⟨(.nullCap, .nullCap), fun σ x hx => ?_⟩
    unfold finaliseCap at hx
    have h1 := when_false_bindD (by simp) hx
    have h2 := when_false_bindD (by simp) h1
    have h3 := when_false_bindD (by simp) h2
    have h4 := when_false_bindD (by simp) h3
    have h5 := when_false_bindD (by simp) h4
    exact pure_mem h5
  | irqHandlerCap irq =>
    have hfin : fin = false := by
      cases fin
      · rfl
      · exact absurd (Or.inl ⟨rfl, trivial⟩) h
    subst hfin
    exact ⟨(.nullCap, .nullCap), fun σ x hx => pure_mem hx⟩
  | archObjectCap a => exact absurd (Or.inr trivial) h

/-- The statement of an arm of `finaliseCap` for the caps `P` selects (the body of `FcArms`). -/
def FcArmStmt (aag : PASA L) (l : L) (K : State DetExt → Prop) (P : Cap → Bool → Prop) : Prop :=
  ∀ (s t : State DetExt) (cap : Cap) (fin : Bool) (slot : CslotPtr), P cap fin → ReadsEquiv aag s t → AffectsEquiv aag l s t →
    PasRefined aag s → PasRefined aag t → K s → K t → aag.objAbs slot.1 = aag.subject → capsOfState s slot = some cap →
    ∀ x ∈ ((finaliseCap cap fin : SMonad DetExt (Cap × Cap)) s).1, ∀ y ∈ ((finaliseCap cap fin : SMonad DetExt (Cap × Cap)) t).1,
      x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2

theorem FcArmStmt.or {aag : PASA L} {l : L} {K : State DetExt → Prop} {P Q : Cap → Bool → Prop} (hP : FcArmStmt aag l K P) (hQ : FcArmStmt aag l K Q) :
    FcArmStmt aag l K (fun c f => P c f ∨ Q c f) :=
  fun s t cap fin slot h => h.elim (hP s t cap fin slot) (hQ s t cap fin slot)

theorem FcArmStmt.mono {aag : PASA L} {l : L} {K : State DetExt → Prop} {P Q : Cap → Bool → Prop} (h : FcArmStmt aag l K Q)
    (hPQ : ∀ c f, P c f → Q c f) : FcArmStmt aag l K P :=
  fun s t cap fin slot hp => h s t cap fin slot (hPQ _ _ hp)

/-- The final endpoint cap. -/
def EpFin (cap : Cap) (fin : Bool) : Prop := ∃ r b g, cap = .endpointCap r b g ∧ fin = true

/-- **The final endpoint arm** (`cancelAllIpc`): a theorem, from `cancelAllIpc_rr`. `hKe` [P] (unary, with `K`; l4v `valid_cap` and `pas_cap_cur_auth`): an owned endpoint cap names a readable
endpoint object, whose queue satisfies the loop invariant `CaInv`; `hpres` [P]: one iteration keeps it. -/
theorem fcEp_arm {aag : PASA L} {l : L} {K : State DetExt → Prop}
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CaInv aag r σ z.epQueue)
    (hpres : ∀ e u rest (σ : State DetExt), CaInv aag e σ (u :: rest) → ∀ y ∈ ((removeAndRestartEpQueuedThread u e : SMonad DetExt Unit) σ).1, CaInv aag e y.2 rest) :
    FcArmStmt aag l K EpFin := by
  intro s t cap fin slot hP hI hA ps pt ks kt hown hcap x hx y hy
  obtain ⟨r, b, g, rfl, rfl⟩ := hP
  have hsl : aag.canRead slot.1 := canRead_of_owned hown
  have e0 : s.kheap slot.1 = t.kheap slot.1 := kheap_eq_of_obs hI hA (Or.inl hsl)
  have hcapt : capsOfState t slot = some (.endpointCap r b g) := by
    have e1 : capsOfState t slot = capsOfState s slot := by unfold capsOfState; rw [e0]
    rw [e1]; exact hcap
  obtain ⟨hr, z, hz, hinv⟩ := hKe s ks slot r b g hcap hown
  obtain ⟨-, z', hz', hinv'⟩ := hKe t kt slot r b g hcapt hown
  have e2 := kheap_eq_of_obs hI hA (Or.inl hr : aag.canRead r ∨ aag.canAffect l r)
  rw [hz, hz'] at e2
  obtain rfl : z = z' := KernelObject.endpoint.inj (Option.some.inj e2)
  unfold finaliseCap at hx hy
  obtain ⟨a, ha, hx2⟩ := bind_mem (show x ∈ ((NonDet.when (true = true) (cancelAllIpc r) >>= fun u =>
    (Pure.pure ((fun _ => (Cap.nullCap, Cap.nullCap)) u) : SMonad DetExt (Cap × Cap))) s).1 from hx)
  obtain ⟨b1, hb1, hy2⟩ := bind_mem (show y ∈ ((NonDet.when (true = true) (cancelAllIpc r) >>= fun u =>
    (Pure.pure ((fun _ => (Cap.nullCap, Cap.nullCap)) u) : SMonad DetExt (Cap × Cap))) t).1 from hy)
  have ha1 : a ∈ ((cancelAllIpc r : SMonad DetExt Unit) s).1 := by
    rcases when_memS ha with ⟨_, h⟩ | ⟨hc, _⟩
    · exact h
    · exact absurd rfl hc
  have hb2 : b1 ∈ ((cancelAllIpc r : SMonad DetExt Unit) t).1 := by
    rcases when_memS hb1 with ⟨_, h⟩ | ⟨hc, _⟩
    · exact h
    · exact absurd rfl hc
  have ex : x = ((Cap.nullCap, Cap.nullCap), a.2) := pure_mem hx2
  have ey : y = ((Cap.nullCap, Cap.nullCap), b1.2) := pure_mem hy2
  have key := cancelAllIpc_rr aag l hI hA hr hz hz' hinv hinv' (hpres r) ha1 hb2
  rw [ex, ey]
  exact ⟨rfl, key.1, key.2.1⟩

/-- **`[W] FcArms`**: the impure arms of `finaliseCap` respect the equivalence. -/
structure FcArms (aag : PASA L) (l : L) (K : State DetExt → Prop) : Prop where
  arm : ∀ (s t : State DetExt) (cap : Cap) (fin : Bool) (slot : CslotPtr), ImpureFin cap fin → ReadsEquiv aag s t → AffectsEquiv aag l s t →
    PasRefined aag s → PasRefined aag t → K s → K t → aag.objAbs slot.1 = aag.subject → capsOfState s slot = some cap →
    ∀ x ∈ ((finaliseCap cap fin : SMonad DetExt (Cap × Cap)) s).1, ∀ y ∈ ((finaliseCap cap fin : SMonad DetExt (Cap × Cap)) t).1,
      x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2

/-- **`FcArms` from the proved endpoint arm and the rest** (`[W]`: reply, notification, thread, scheduling-context, IRQ-handler and arch arms). -/
theorem FcArms.of_ep_rest {aag : PASA L} {l : L} {K : State DetExt → Prop} (hep : FcArmStmt aag l K EpFin)
    (hrest : FcArmStmt aag l K (fun c f => ImpureFin c f ∧ ¬ EpFin c f)) : FcArms aag l K :=
  ⟨fun s t cap fin slot hi => by
    by_cases h : EpFin cap fin
    · exact hep s t cap fin slot h
    · exact hrest s t cap fin slot ⟨hi, h⟩⟩

/-- `RdCtx.fc` for the plain `finaliseCap`, from the pure arms and `[W] FcArms`. -/
theorem fc_of_arms {aag : PASA L} {l : L} {K : State DetExt → Prop} (hA : FcArms aag l K) :
    ∀ (s t : State DetExt) (cap : Cap) (fin : Bool) (slot : CslotPtr), ReadsEquiv aag s t → AffectsEquiv aag l s t → PasRefined aag s →
    PasRefined aag t → K s → K t → aag.objAbs slot.1 = aag.subject → capsOfState s slot = some cap →
    ∀ x ∈ (finaliseCap cap fin s).1, ∀ y ∈ (finaliseCap cap fin t).1, x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro s t cap fin slot hI hAf ps pt ks kt hown hcap x hx y hy
  by_cases himp : ImpureFin cap fin
  · exact hA.arm s t cap fin slot himp hI hAf ps pt ks kt hown hcap x hx y hy
  · obtain ⟨v, hv⟩ := finaliseCap_pure himp
    have ex := hv s x hx
    have ey := hv t y hy
    subst ex ey
    exact ⟨rfl, hI, hAf⟩

end

end Fl4ProofsA64.P4
