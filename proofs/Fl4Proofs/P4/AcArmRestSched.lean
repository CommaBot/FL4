/-
P4 (DESIGN.md §9), S3b-A3, x86: **`perform_tcb_sched` without `hScOwn`** (the link-based restatement, `AcArmRestLink`).
The scheduling-context `none` arm (unbind the target's own context) is authorised by `TcbScLink t` at the state it runs in; it
holds at the invocation's start (`AcInvQA.tcbSc`) and is kept by the install and the priority steps. `InstKeeps` (discharged: `instKeepsU`,
`AcTcbScLArch`): `installTcbCap` keeps `TcbScLink t` (the install runs `capDelete`, whose finalise arms write contexts
and TCBs; FinInv's `AcInvQcapA` does not mention this link). New module.
-/
import Fl4Proofs.P4.AcTcbInstQ
import Fl4Proofs.P4.AcArmRestLink

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ σp : State Unit} {t0 : ObjRef}

/-- **`TL`**: every thread's scheduling context names the thread back (`AcInvQA.tcbSc`; `AcTcbScL`). -/
def TL (σ : State Unit) : Prop := ∀ t, TcbScLink t σ

theorem TL.of_inv (I : AcInvQA σ) : TL σ := fun _ => TcbScLink.of_inv I

/-- **`InstKeeps t`** (`AcTcbScL`, `instKeeps`): the install of a TCB cap keeps `TcbScLink t`, from `PasRefined`, `FinK''` and `TL`
at the start. -/
def InstKeeps (aag : PASX L) (t : ObjRef) : Prop :=
  FinRest aag FinK'' → ArchFinOk aag FinK'' → ∀ (σ1 : State Unit) (slot : CslotPtr) (n : Nat) (o : Option (Cap × CslotPtr)) (y : Except Unit Unit × State Unit),
    PasRefined aag σ1 → FinK'' σ1 → TL σ1 → y ∈ ((installTcbCap t slot n o : PMonad Unit Unit) σ1).1 →
      ∀ a, y.1 = .ok a → TcbScLink t y.2

/-- The `none` arm of the scheduling-context argument, at a state where the target's context links back. -/
theorem unbindOwnL_piv (hmq : aag.mayEditReadyQueues) {t : ObjRef} (ht : aag.objAbs t = aag.subject)
    (hp : PasRefined aag σ) (hl : TcbScLink t σ) {y : Unit × State Unit}
    (hy : y ∈ ((unbindOwn t : SMonad Unit Unit) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold unbindOwn at hy
  obtain ⟨⟨no, s1⟩, hy1, h1⟩ := bind_mem hy
  unfold getTcbObjRef at hy1
  obtain ⟨x, hkx, e1⟩ := threadGet_memT hy1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  cases hs : x.tcbSchedContext with
  | none =>
    rw [hs] at h1
    have : y = ((), _) := h1
    subst this
    exact ⟨Integrity.refl _ _, hp⟩
  | some sc =>
    rw [hs] at h1
    exact schedContextUnbindTcb_stepL hmq hp ht hkx hs hl h1

/-- `liftE` followed by the rest. -/
theorem bindE_liftE {α β : Type} {m : SMonad Unit α} {f : α → PMonad Unit β} {y : Except Unit β × State Unit}
    {τ : State Unit} (h : y ∈ ((NonDetE.liftE m >>= f : PMonad Unit β) τ).1) :
    ∃ a s2, (a, s2) ∈ (m τ).1 ∧ y ∈ ((f a : PMonad Unit β) s2).1 := by
  rcases bindE_mem h with ⟨a, s2, h1, h2⟩ | ⟨e, s2, h1, h2⟩
  · obtain ⟨a', s', ha, e⟩ := liftE_mem h1
    obtain ⟨he, hs⟩ := Prod.mk.inj e
    have ea : a = a' := Except.ok.inj he
    subst ea; subst hs
    exact ⟨a, s2, ha, h2⟩
  · obtain ⟨a', s', ha, e⟩ := liftE_mem h1
    cases (Prod.mk.inj e).1

/-- **`threadControlSched`**, `hScOwn` replaced by the link. -/
theorem perform_tcb_schedL (hm : aag.mayEditReadyQueues) (hr : FinRest aag FinK'') (ha : ArchFinOk aag FinK'')
    (hpp : PasRefined aag σp) (I : FinK'' σ) (hq : AcInvQA σ) (C : Carry t0 σ σp) {t : ObjRef}
    (ht : aag.objAbs t = aag.subject) (hInst : InstKeeps aag t) {inv : TcbInvocation} (hi : SchedOk aag t inv)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeTCB inv) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  cases inv <;> try exact hi.elim
  rename_i tg slot fh mcp prio sc
  obtain ⟨rfl, hfh, hsc⟩ := hi
  unfold fl4PerformInvocation at h
  have h' : y ∈ ((do
      installTcbCap tg slot 3 fh
      NonDetE.liftE <| NonDet.maybeM (fun (newmcp, _) => setMcpriority tg newmcp) mcp
      NonDetE.liftE <| NonDet.maybeM (fun (prio, _) => setPriority tg prio) prio
      NonDetE.liftE <| NonDet.maybeM (fun scopt =>
          match scopt with
          | none => do
              let scPtrOpt ← getTcbObjRef Tcb.tcbSchedContext tg
              let scPtr ← NonDet.assertOpt scPtrOpt
              schedContextUnbindTcb scPtr
          | some scPtr => schedContextBindTcb scPtr tg) sc
      NonDetE.returnOk [] : PMonad Unit (List Data)) σp).1 := h
  rcases bindE_mem h' with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · have F := fl4InstallTcbCap_fpeK hr ha ht hfh σp hpp (I.carry C) _ h1
    have hl1 : TcbScLink tg s1 := hInst hr ha σp slot 3 fh _ hpp (I.carry C) (TL.of_inv (C.q hq)) h1 a rfl
    obtain ⟨u1, s2, hA, g1⟩ := bindE_liftE h2
    have P1 : Integrity aag s1 s2 ∧ PasRefined aag s2 := by
      refine (PIV.maybeM (fun a _ => ?_) : PIV aag
        (NonDet.maybeM (fun (newmcp, _) => setMcpriority tg newmcp) mcp)) s1 F.2.1 (u1, s2) hA
      obtain ⟨newmcp, _⟩ := a
      exact setMcpriority_piv ht newmcp
    have hl2 : TcbScLink tg s2 :=
      (IsLK.lk (self := lkMaybeM (fun (a : Priority × _) => setMcpriority tg a.1) mcp)) s1 (u1, s2) hA hl1
    obtain ⟨u2, s3, hB, g2⟩ := bindE_liftE g1
    have P2 : Integrity aag s2 s3 ∧ PasRefined aag s3 := by
      refine (PIV.maybeM (fun a _ => ?_) : PIV aag
        (NonDet.maybeM (fun (prio, _) => setPriority tg prio) prio)) s2 P1.2 (u2, s3) hB
      obtain ⟨p, _⟩ := a
      exact fun σ0 hp0 y0 hy0 => setPriority_piv hm hp0 ht p hy0
    have hl3 : TcbScLink tg s3 :=
      (IsLK.lk (self := lkMaybeM (fun (a : Priority × _) => setPriority tg a.1) prio)) s2 (u2, s3) hB hl2
    obtain ⟨u3, s4, hC, g3⟩ := bindE_liftE g2
    have P3 : Integrity aag s3 s4 ∧ PasRefined aag s4 := by
      rcases maybeM_cases hC with ⟨-, e'⟩ | ⟨scopt, hs, hy⟩
      · obtain ⟨-, rfl⟩ := Prod.mk.inj e'
        exact ⟨Integrity.refl _ _, P2.2⟩
      · cases scopt with
        | none =>
          obtain ⟨⟨o, s5⟩, g4, g5⟩ := bind_mem hy
          obtain ⟨⟨p, s6⟩, g6, g7⟩ := bind_mem g5
          cases o with
          | none => exact absurd g6 (by simp [NonDet.assertOpt, NonDet.fail])
          | some p0 =>
            have e : (p, s6) = (p0, s5) := pure_mem g6
            cases e
            exact unbindOwnL_piv hm ht P2.2 hl3 (y := (u3, s4)) (Fl4Proofs.P3.mem_bind_nd g4 g7)
        | some p => exact schedContextBindTcb_step hm P2.2 (hsc p hs) ht hy
    have e4 : y.2 = s4 := by rw [returnOkE_mem g3]
    rw [e4]
    exact ⟨Integrity.trans F.1 (Integrity.trans P1.1 (Integrity.trans P2.1 P3.1)), P3.2⟩
  · subst h2
    have F := fl4InstallTcbCap_fpeK hr ha ht hfh σp hpp (I.carry C) _ h1
    exact ⟨F.1, F.2.1⟩

/-- **`TcbHooks.sched`** from `InstKeeps`. -/
theorem schedHook (hInst : ∀ t, aag.objAbs t = aag.subject → InstKeeps aag t) : SchedHook aag :=
  fun _ _ _ t hm hr ha hpp I hq C ht _ hi _ _ _ _ h => perform_tcb_schedL hm hr ha hpp I hq C ht (hInst t ht) hi h

end

end Fl4Proofs.P4
