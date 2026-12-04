/-
P3 (line mmuAD, Stage 3, Thread labels, route F): **the label posts of FL4's TCB extension labels** (SetFlags, the
debug, timer and FPU labels: `invokeFl4TCB`), over `JAtZB` with `NatFoot`.

* `ThrPostF`: as `ThrPost` (P3/JAtZBThrPost) with the decoder's invocation an `invokeFl4TCB j` and the outcome one of
  FL4's `invokeFl4Tcb j`.
* `ThrPostRF`: as `ThrPostR` for the extension labels that reply inside the decoder.

The VM adapters are `VmEptState.thrPostF` / `thrPostRF` (P3/VmEntryS3ThrAdapt). No premise. New file; no existing
statement changed.
-/
import Fl4Proofs.P3.JAtZBThrPost
import Fl4Proofs.P3.XTopJointMidRunS
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- The post of a route-F TCB extension label (module docstring). -/
def ThrPostF (arI : machine.Arch A) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs : Set U64) (s : S) (a : A)
    (σ : Fl4Spec.State Unit) (m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4Invocation)
    (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  (∃ e, res.1 = .Err e ∧ res.2.1 = s ∧ res.2.2 = a ∧
    ∃ e', m.run σ = ({(.error e', σ)}, False) ∧ ErrRel e e') ∨
  (∃ j : Fl4Spec.Fl4TcbInvocation, DecOut m σ (.invokeFl4TCB j) ∧
    res.1 = .Ok () ∧ ∃ σ1, Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
    ∃ σ', ((.ok [], σ') : Except Unit (List Fl4Spec.Data) × Fl4Spec.State Unit) ∈
        ((Fl4Spec.invokeFl4Tcb (Z := Unit) j).run σ1).1 ∧
      ∃ (V : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        JAtZB (L := L) arI AR (Z.mv Z.G V) H Cs Ac' Lst' D' res.2.1 res.2.2 σ' ∧
        NatFoot (L := L) Z s σ res.2.1 σ')

/-- The post of a route-F TCB extension label replying inside the decoder (module docstring). -/
def ThrPostRF (arI : machine.Arch A) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs : Set U64) (s : S)
    (a : A) (σ : Fl4Spec.State Unit) (call : Bool) (m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4Invocation) (ct : U64)
    (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  (∃ e, res.1 = .Err e ∧ res.2.1 = s ∧ res.2.2 = a ∧
    ∃ e', m.run σ = ({(.error e', σ)}, False) ∧ ErrRel e e') ∨
  (res.1 = .Ok () ∧ L.mem res.2.1 (stA ct) ≠ sched.TS_RESTART ∧
    ∃ j : Fl4Spec.Fl4TcbInvocation, DecOut m σ (.invokeFl4TCB j) ∧
    ∃ σ1, Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
    ∃ rr σy, ((.ok rr, σy) : Except Unit (List Fl4Spec.Data) × Fl4Spec.State Unit) ∈
        ((Fl4Spec.invokeFl4Tcb (Z := Unit) j).run σ1).1 ∧
      ∃ z ∈ (specTail call ct.bv rr σy).1, RelTopM (L := L) res.2.1 z.2 ∧
      ∃ (V : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        JAtZB (L := L) arI AR (Z.mv Z.G V) H Cs Ac' Lst' D' res.2.1 res.2.2 z.2 ∧
        NatFoot (L := L) Z s σ res.2.1 z.2)

/-- `JAtZB` at the sets `Z` with some VSpace sets, with the native footprint from `(s0, σ0)`: the state predicate
the FPU labels hand to the native `fpu_refinesX`. -/
def JBN (arI : machine.Arch A) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs : Set U64) (s0 : S)
    (σ0 : Fl4Spec.State Unit) (s' : S) (a' : A) (σ' : Fl4Spec.State Unit) : Prop :=
  ∃ (V : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
    JAtZB (L := L) arI AR (Z.mv Z.G V) H Cs Ac' Lst' D' s' a' σ' ∧ NatFoot (L := L) Z s0 σ0 s' σ'

/-- `ThrPostF` with `JBN` in the error arm (the FPU labels: the native decode's error arm keeps the store but
states the arch value only through its state predicate). -/
def ThrPostFX (arI : machine.Arch A) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs : Set U64) (s : S)
    (σ : Fl4Spec.State Unit) (m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4Invocation)
    (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  (∃ e, res.1 = .Err e ∧ res.2.1 = s ∧ (∃ e', m.run σ = ({(.error e', σ)}, False) ∧ ErrRel e e') ∧
    JBN (L := L) arI AR Z H Cs s σ res.2.1 res.2.2 σ) ∨
  (∃ j : Fl4Spec.Fl4TcbInvocation, DecOut m σ (.invokeFl4TCB j) ∧
    res.1 = .Ok () ∧ ∃ σ1, Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
    ∃ σ', ((.ok [], σ') : Except Unit (List Fl4Spec.Data) × Fl4Spec.State Unit) ∈
        ((Fl4Spec.invokeFl4Tcb (Z := Unit) j).run σ1).1 ∧
      JBN (L := L) arI AR Z H Cs s σ res.2.1 res.2.2 σ')

/-- FL4's TCB extension invocations never fail: every outcome is `.ok`. -/
theorem invokeFl4Tcb_ok {j : Fl4Spec.Fl4TcbInvocation} {σ1 : Fl4Spec.State Unit}
    {y : Except Unit (List Fl4Spec.Data) × Fl4Spec.State Unit}
    (h : y ∈ ((Fl4Spec.invokeFl4Tcb (Z := Unit) j).run σ1).1) : ∃ v, y.1 = .ok v := by
  cases j with
  | setBreakpoint => exact ⟨[], by rw [(h : y = (.ok [], σ1))]⟩
  | unsetBreakpoint => exact ⟨[], by rw [(h : y = (.ok [], σ1))]⟩
  | fpuTransfer t toFrame frame =>
    cases toFrame
    · exact ⟨[], by rw [(h : y = (.ok [], σ1))]⟩
    · obtain ⟨x, -, rfl⟩ := MidRun.mem_liftE_inv' h; exact ⟨_, rfl⟩
  | _ => obtain ⟨x, -, rfl⟩ := MidRun.mem_liftE_inv' h; exact ⟨_, rfl⟩

/-- **A native `TopPostDMX` over `JBN` of a TCB extension decode is a `ThrPostFX`** (the invocation an
`invokeFl4TCB`, P3/VsDomF's `decOut_liftME_inv`; no preempted outcome, `invokeFl4Tcb_ok`). -/
theorem ThrPostFX.of_dmx {m0 : Fl4Spec.SEMonad Unit Fl4Spec.Fl4TcbInvocation} {blk call don : Bool}
    {res : core.result.Result Unit error.Exc × S × A}
    (h : TopPostDMX (L := L) (JBN (L := L) arI AR Z H Cs s σ) σ blk call don
      (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeFl4TCB m0) s res) :
    ThrPostFX (L := L) arI AR Z H Cs s σ (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeFl4TCB m0) res := by
  rcases h with ⟨e, h1, h2, h3, hX⟩ | ⟨inv, hD, σ1, hst, ⟨r, σ'⟩, hy, ⟨th', G', hc, _⟩, hX⟩
  · exact Or.inl ⟨e, h1, h2, h3, hX⟩
  · obtain ⟨j, rfl⟩ := decOut_liftME_inv hD
    have hy' : (r, σ') ∈ ((Fl4Spec.invokeFl4Tcb (Z := Unit) j).run σ1).1 := hy
    rcases hc with ⟨h1, h2⟩ | ⟨-, h2⟩
    · simp only at h2 hX
      subst h2
      exact Or.inr ⟨j, hD, h1, σ1, hst, σ', hy', hX⟩
    · obtain ⟨v, hv⟩ := invokeFl4Tcb_ok hy'
      simp only at h2 hv
      rw [hv] at h2; cases h2

end

end

end Fl4Proofs.P3
