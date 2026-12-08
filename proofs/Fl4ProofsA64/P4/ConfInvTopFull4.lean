/-
P4 (DESIGN.md §9), confidentiality **C7-A2 Stage 1b-ii: the badged-send cancel arm of `performInvocation`** (`invokeCNode (cancelBadgedSendsCall (endpointCap ..))`), layered on `ConfInvTopFull3`.

`cancelBadgedSends_rr` (`ConfInvCancelBadged`) is wired into `performInvocation`: `invokeCnode (.cancelBadgedSendsCall (.endpointCap r b g))` is `withoutPreemption (when (b ≠ 0) (cancelBadgedSends r b))` then
`returnOk []`, i.e. `perfLift_rr`. `TopCov4` / `TopPre4` / `performInvocation_rr4` override only this one invocation; every other arm is `performInvocation_rr3`.
Premises (named, as `fcEp_arm`): `hKe` [P] (unary, with `K`; l4v `valid_cap` and `pas_cap_cur_auth`): an owned endpoint cap names a readable endpoint whose send queue satisfies `CbInv`; `hpres` [P]: one
`removeAndRestartBadgedThread` iteration keeps `CbInv` for the rest of the queue. The owned source slot of the cap is the decode's (`CnodeDestOk`, `AcCancelBadgedS3b`).
-/
import Fl4ProofsA64.P4.ConfInvTopFull3
import Fl4ProofsA64.P4.ConfInvCancelBadged

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- `TopCov3` with the badged-send cancel of an endpoint cap. -/
def TopCov4 (aag : PASA L) : Invocation → Prop
  | .invokeCNode (.cancelBadgedSendsCall (.endpointCap _ _ _)) => True
  | inv => TopCov3 aag inv

/-- `TopPre3` with the badged-send cancel: the cap sits in an owned slot, and `K`. -/
def TopPre4 (aag : PASA L) (K : State DetExt → Prop) (W : Invocation → State DetExt → Prop) (block call canDonate : Bool) : Invocation → State DetExt → Prop
  | .invokeCNode (.cancelBadgedSendsCall (.endpointCap r b g)) =>
      fun s => ∃ q, aag.objAbs q.1 = aag.subject ∧ capsOfState s q = some (.endpointCap r b g) ∧ K s
  | inv => TopPre3 aag K W block call canDonate inv

theorem TopCov4_of_ne (aag : PASA L) {inv : Invocation} (h : ¬ ∃ r b g, inv = .invokeCNode (.cancelBadgedSendsCall (.endpointCap r b g))) :
    TopCov4 aag inv = TopCov3 aag inv := by
  cases inv <;> first | rfl | (rename_i i; cases i <;> first | rfl | (rename_i c; cases c <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ h))

theorem TopPre4_of_ne (aag : PASA L) (K : State DetExt → Prop) (W : Invocation → State DetExt → Prop) (block call canDonate : Bool) {inv : Invocation}
    (h : ¬ ∃ r b g, inv = .invokeCNode (.cancelBadgedSendsCall (.endpointCap r b g))) :
    TopPre4 aag K W block call canDonate inv = TopPre3 aag K W block call canDonate inv := by
  cases inv <;> first | rfl | (rename_i i; cases i <;> first | rfl | (rename_i c; cases c <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ h))

/-- **The badged-send cancel arm of `performInvocation`**: a theorem, from `cancelBadgedSends_rr`. -/
theorem perf_cancelBadged (aag : PASA L) (l : L) {K : State DetExt → Prop}
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (hpres : ∀ e (b : Badge) u rest (σ : State DetExt), CbInv aag e σ (u :: rest) → ∀ y ∈ ((removeAndRestartBadgedThread u e b : SMonad DetExt Unit) σ).1, CbInv aag e y.2 rest)
    (block call canDonate : Bool) (r : ObjRef) (b : Badge) (g : CapRights) :
    PerfArm aag l (fun s => ∃ q, aag.objAbs q.1 = aag.subject ∧ capsOfState s q = some (.endpointCap r b g) ∧ K s)
      (performInvocation block call canDonate (.invokeCNode (.cancelBadgedSendsCall (.endpointCap r b g)))) := by
  intro s t hI hA ⟨q, hq, hc, ks⟩ ⟨q', hq', hc', kt⟩
  obtain ⟨hr, z, hz, hinv⟩ := hKe s ks q r b g hc hq
  obtain ⟨-, z', hz', hinv'⟩ := hKe t kt q' r b g hc' hq'
  have e2 := kheap_eq_of_obs hI hA (Or.inl hr : aag.canRead r ∨ aag.canAffect l r)
  rw [hz, hz'] at e2
  obtain rfl : z = z' := KernelObject.endpoint.inj (Option.some.inj e2)
  refine perfLift_rr aag l (n := NonDet.when (b ≠ 0) (cancelBadgedSends r b)) ?_
  intro x hx y hy
  rcases when_memS hx with ⟨_, h1⟩ | ⟨hn1, ex⟩ <;> rcases when_memS hy with ⟨_, h2⟩ | ⟨hn2, ey⟩
  · have key := cancelBadgedSends_rr aag l hI hA hz hz' ⟨hinv.1, hinv.2.1⟩ ⟨hinv'.1, hinv'.2.1⟩ hinv hinv' (hpres r b) h1 h2
    exact ⟨key.1, key.2.1⟩
  · exact absurd ‹b ≠ 0› hn2
  · exact absurd ‹b ≠ 0› hn1
  · rw [ex, ey]
    exact ⟨hI, hA⟩

/-- `W` with the badged-send cancel of an endpoint cap taken out (its arm is proved). -/
def WOut (W : Invocation → State DetExt → Prop) : Invocation → State DetExt → Prop
  | .invokeCNode (.cancelBadgedSendsCall (.endpointCap _ _ _)) => fun _ => False
  | inv => W inv

theorem TopPre3_WOut (aag : PASA L) (K : State DetExt → Prop) (W : Invocation → State DetExt → Prop) (block call canDonate : Bool) {inv : Invocation}
    (h : ¬ ∃ r b g, inv = .invokeCNode (.cancelBadgedSendsCall (.endpointCap r b g))) :
    TopPre3 aag K (WOut W) block call canDonate inv = TopPre3 aag K W block call canDonate inv := by
  cases inv <;> first | rfl | (rename_i i; cases i <;> first | rfl | (rename_i c; cases c <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ h))

/-- **`performInvocation` respects the equivalence**, `performInvocation_rr3` with the badged-send cancel of an endpoint cap wired. -/
theorem performInvocation_rr4 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (hpres : ∀ e (b : Badge) u rest (σ : State DetExt), CbInv aag e σ (u :: rest) → ∀ y ∈ ((removeAndRestartBadgedThread u e b : SMonad DetExt Unit) σ).1, CbInv aag e y.2 rest)
    (W : Invocation → State DetExt → Prop) (block call canDonate : Bool)
    (hW : ∀ inv, ¬ TopCov4 aag inv → PerfArm aag l (W inv) (performInvocation block call canDonate inv)) :
    ∀ inv, PerfArm aag l (TopPre4 aag K W block call canDonate inv) (performInvocation block call canDonate inv) := by
  intro inv
  by_cases h : ∃ r b g, inv = .invokeCNode (.cancelBadgedSendsCall (.endpointCap r b g))
  · obtain ⟨r, b, g, rfl⟩ := h
    exact perf_cancelBadged aag l hKe hpres block call canDonate r b g
  · rw [TopPre4_of_ne aag K W block call canDonate h, ← TopPre3_WOut aag K W block call canDonate h]
    refine performInvocation_rr3 aag l ctx c (WOut W) block call canDonate (fun inv' hn => ?_) inv
    by_cases h' : ∃ r b g, inv' = .invokeCNode (.cancelBadgedSendsCall (.endpointCap r b g))
    · obtain ⟨r, b, g, rfl⟩ := h'
      exact fun s t _ _ hs => hs.elim
    · have : WOut W inv' = W inv' := by
        cases inv' <;> first | rfl | (rename_i i; cases i <;> first | rfl | (rename_i c; cases c <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ h'))
      rw [this]
      exact hW inv' (by rw [TopCov4_of_ne aag h']; exact hn)

end

end Fl4ProofsA64.P4
