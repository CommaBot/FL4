/-
P4 (DESIGN.md §9), S2f, x86 Batch 2: **the FL4 extension arms that are VSpace-light** (`fl4ArchPerformInvocation`: `pml4Flush`, `testAndClearAccessed`) and the
**decode side of `ioPortControl`**.

* `performPml4Flush_piv`: `flushAll` is a machine step (`flushAll_step`); no premise, no decode fact.
* `performTestAndClearAccessed_piv`: the perform is a nondeterministic pure answer, the state is kept.
* `ioPortControl_decode_perform`: the decode is read-only; its output is the destination slot in a held CNode (`irqIssue_tail`). The perform needs the
  subject to control the labels of the ports it issues (`performIoportControl_step`'s `hio`). **`IoCtlOk`** is that fact as the policy clause it is: a
  holder of the I/O port control cap controls every port label (`PasRefined` has the edges of a held I/O port cap, `StateIoToPolicy.port`, but none for the
  control cap). A premise of the entry layer, state-dependent, kept by every step that keeps the held control caps (it is not part of `PasRefined`:
  extending `StateIoToPolicy` costs about 25 construction sites).
-/
import Fl4Proofs.P4.AcVsDecAsid
import Fl4Proofs.P4.AcInvArch
import Fl4Proofs.P4.AcDecodeIrq
import Fl4Proofs.P4.AcDecodeRoS3b
import Fl4Proofs.P4.AcPerformS3b

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L}

theorem performPml4Flush_piv {Z : Type} [StateExt Z] [VsMachP] (iv : Fl4Pml4Invocation) :
    PIV aag (performPml4Flush iv : SMonad Z Unit) := by
  cases iv with
  | flush p asid =>
    intro σ hp x hx
    obtain ⟨-, P⟩ := flushAll_step hp hx
    exact ⟨P.int, P.pas⟩

theorem performTestAndClearAccessed_piv {Z : Type} [StateExt Z] (slot : ObjRef) :
    PIV aag (performTestAndClearAccessed slot : SMonad Z (List Data)) := by
  intro σ hp x hx
  unfold performTestAndClearAccessed at hx
  obtain ⟨-, e⟩ := hx
  rw [e]
  exact ⟨Integrity.refl _ _, hp⟩

/-- **The policy clause for the I/O port control cap**: a subject-held control cap gives control over every port label. -/
def IoCtlOk (aag : PASX L) (σ : State Z) : Prop :=
  ∀ sl, aag.objAbs sl.1 = aag.subject → capsOfState σ sl = some (.archObjectCap .ioPortControlCap) →
    ∀ q, aag.hasAuthToLabel {aag.subject} .control (HasIoAbs.ioAbs q)

instance roIsIoportRangeFree {Z : Type} [StateExt Z] (f l : IoPort) : IsRO (isIoportRangeFree (Z := Z) f l) := by
  unfold isIoportRangeFree; infer_instance

theorem decodeIoportControl_facts {σ s' : State Unit} (hp : PasRefined aag σ) {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr}
    {ex : List (Cap × CslotPtr)} {inv : ArchInvocation} (hx : ∀ c ∈ ex, HeldOwned aag σ c.1)
    (h : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xs cte .ioPortControlCap ex : SEMonad Unit ArchInvocation) σ).1) :
    s' = σ ∧ ∃ f l dest, aag.objAbs dest.1 = aag.subject ∧ inv = .invokeIOPortControl (.ioPortControlInvocation f l dest cte) := by
  have hs' : s' = σ := (roe_archDecodeInvocation label args xs cte .ioPortControlCap ex).ro σ _ h
  refine ⟨hs', ?_⟩
  rw [hs'] at h
  simp only [archDecodeInvocation, decodeIoportControlInvocation] at h
  by_cases hl : invocationType label = .archInvocationLabel .x64IOPortControlIssue
  swap
  · rw [if_neg hl] at h; thr h
  rw [if_pos hl] at h
  by_cases hlen : args.length ≥ 4 ∧ (ex.map Prod.fst).length ≥ 1
  swap
  · rw [if_neg hlen] at h; thr h
  rw [if_pos hlen] at h
  have hcps : ∀ c ∈ ex.map Prod.fst, HeldOwned aag σ c := fun c hc => by
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact hx c' hc'
  dW h
  dL h
  dW h
  obtain ⟨dest, hdo, hrest⟩ := irqIssue_tail hp hcps hlen.2 h
  obtain ⟨ei, -⟩ := returnOkE_ok hrest
  exact ⟨_, _, dest, hdo, ei⟩

/-- **The I/O port control arm**: decode in σ, perform in σp. -/
theorem ioPortControl_decode_perform {σ s' σp : State Unit} {t0 : ObjRef} (C : Carry t0 σ σp) (hpp : PasRefined aag σp)
    {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr} {ex : List (Cap × CslotPtr)} {inv : ArchInvocation}
    {i : IoPortControlInvocation} {y : Unit × State Unit} (hp : PasRefined aag σ) (hio : IoCtlOk aag σ)
    (hcte : HeldAt aag σ cte (.archObjectCap .ioPortControlCap)) (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (hdec : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xs cte .ioPortControlCap ex : SEMonad Unit ArchInvocation) σ).1)
    (hi : inv = .invokeIOPortControl i) (hperf : y ∈ ((performIoportControlInvocation i : SMonad Unit Unit) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, f, l, dest, hdo, hinv⟩ := decodeIoportControl_facts hp (fun c hc => (hx c hc).toOwned) hdec
  have hinv' := hi.symm.trans hinv
  injection hinv' with hi'
  subst hi'
  exact performIoportControl_step hpp hcte.own hdo (fun q _ _ => hio cte hcte.own hcte.cap q) hperf

end

end Fl4Proofs.P4
