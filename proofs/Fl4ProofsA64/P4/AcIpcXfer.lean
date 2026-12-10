/-
P4 (DESIGN.md §9), S3a, AArch64: **IPC transfer, part 0 — the `grant` gate (Architect ruling O4).** Cap transfer
(`transferCaps`) is reached only through `doNormalTransfer`'s `grant` guard (`Fl4SpecA64/Ipc.lean`, l4v `do_normal_transfer`),
so it is not a spec bug that `transferCaps` has no `canGrant` test of its own. What integrity needs is the consequence of
`PolicyWf` clause 3: a subject holding `grant` over an endpoint whose receiver label `r` receives on it controls `r`, and
`control` is confined to the subject itself (clause 1), hence **the receiver of a granted transfer is a subject**.
No premises.

**Part 1, the message transfer** (l4v `copy_mrs_respects_in_ipc`, `transfer_caps_respects_in_ipc`).
`XferA recv B σ σ'`: only the registers of `recv`'s TCB and the memory in `B` changed. `copyMrs_xfer` puts `copyMrs`
inside it (`B` = the receiver's IPC buffer); for a foreign receiver the composite (send / reply) turns it into integrity
once the receiver is running, for a subject receiver `XferA.integrity_own` does it here. `transferCaps_nil` (no caps: the
state is unchanged) and `transferCaps_own` (a subject receiver; caps from subject slots; S2a's `capInsert_step`).
Hypotheses of the lemmas: the buffer does not wrap, the message length is at most `msgMaxLength`, at most
`msgMaxExtraCaps` caps, and for `transferCaps_own` write authority over the buffer. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.AcNeg
import Fl4ProofsA64.P4.AcIpcBlock
import Fl4ProofsA64.P4.AcCsIns
import Fl4ProofsA64.P4.AcCsDeriveM
import Fl4ProofsA64.P4.AcUtMem
import Fl4ProofsA64.P4.AcUtReset1

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-- The subject's `grant` over an endpoint a label receives on makes that label the subject. -/
theorem PolicyWf.grant_receiver_subject (hw : aag.PolicyWf) {ep : ObjRef} {r : L}
    (hg : aag.hasAuthTo {aag.subject} .grant ep) (hr : (r, .receive, aag.objAbs ep) ∈ aag.policy) :
    r = aag.subject := by
  obtain ⟨s, hs, hgs⟩ := hg
  have hs' : s = aag.subject := hs
  rw [hs'] at hgs
  exact (hw.1 r (hw.2.2.1 aag.subject r _ hgs hr).1).symm

/-- A receiver blocked on `ep` has the `receive` edge to `ep` (`sbta_ts`), so under the subject's `grant` it is a subject. -/
theorem PolicyWf.grant_blocked_receiver_subject (hw : aag.PolicyWf) {ep : ObjRef} {r : L}
    (hg : aag.hasAuthTo {aag.subject} .grant ep) (hr : (r, .receive, aag.objAbs ep) ∈ aag.policy) :
    r ∈ ({aag.subject} : Set L) :=
  PolicyWf.grant_receiver_subject hw hg hr

/-! ### Read-only steps of the exception monad -/

section
variable {Z : Type} [StateExt Z]

instance roLiftE {ε α : Type} (m : SMonad Z α) [h : IsRO m] :
    IsRO (NonDetE.liftE m : NonDetE (State Z) ε α) := ⟨fun σ y hy => by
  obtain ⟨a, s', ha, e⟩ := liftE_mem hy
  rw [e]; exact h.ro σ _ ha⟩

instance roReturnOk {ε α : Type} (a : α) : IsRO (NonDetE.returnOk a : NonDetE (State Z) ε α) :=
  ⟨fun σ y hy => by rw [returnOkE_mem hy]⟩

instance roThrow {ε α : Type} (e : ε) : IsRO (NonDetE.throwError e : NonDetE (State Z) ε α) :=
  ⟨fun σ y hy => by rw [throwE_mem hy]⟩

theorem roBindE {ε α β : Type} {m : NonDetE (State Z) ε α} {f : α → NonDetE (State Z) ε β}
    (h1 : IsRO (Z := Z) (α := Except ε α) m) (h2 : ∀ a, IsRO (Z := Z) (α := Except ε β) (f a)) :
    IsRO (Z := Z) (α := Except ε β) (m >>= f : NonDetE (State Z) ε β) := ⟨fun σ y hy => by
  rcases bindE_mem hy with ⟨a, s', h, h'⟩ | ⟨e, s', h, e'⟩
  · have e1 : s' = σ := h1.ro σ _ h
    rw [(h2 a).ro s' y h', e1]
  · rw [e']; exact h1.ro σ _ h⟩

theorem roWhenE {ε : Type} (c : Prop) [Decidable c] {m : NonDetE (State Z) ε Unit}
    (h : IsRO (Z := Z) (α := Except ε Unit) m) :
    IsRO (Z := Z) (α := Except ε Unit) (NonDetE.whenE c m) := by
  unfold NonDetE.whenE
  by_cases hc : c
  · rw [if_pos hc]; exact h
  · rw [if_neg hc]; exact roReturnOk ()

instance roGetCap (p : CslotPtr) : IsRO (getCap p : SMonad Z Cap) :=
  ⟨fun _ _ hy => (getCap_memC hy).2⟩

instance roResolve (cap : Cap) (ref : CapRef) :
    IsRO (resolveAddressBits' (cap, ref) : LFMonad Z (CslotPtr × CapRef)) := by
  generalize hn : ref.length = n
  induction n using Nat.strong_induction_on generalizing cap ref with
  | _ n ih =>
    unfold resolveAddressBits'
    cases cap with
    | cnodeCap o r g =>
      simp only
      split
      · exact roLiftE _
      · refine roBindE (roWhenE _ (roThrow _)) fun _ => ?_
        refine roBindE (roWhenE _ (roThrow _)) fun _ => ?_
        refine roBindE (roReturnOk _) fun _ => ?_
        split
        · exact roReturnOk _
        · rename_i hr
          refine roBindE (roLiftE _) fun nc => ?_
          split
          · refine ih _ ?_ nc _ rfl
            rw [← hn]
            simp only [List.length_drop]
            have h1 := List.length_pos_iff.mpr hr
            simp only [List.length_drop] at h1
            omega
          · exact roReturnOk _
    | _ => exact roThrow _

instance roLookupSlot (t : ObjRef) (cref : CapRef) :
    IsRO (lookupSlotForThread t cref : LFMonad Z (CslotPtr × CapRef)) := by
  unfold lookupSlotForThread resolveAddressBits
  exact roBindE (roLiftE _) fun _ => roResolve _ _

instance roLookupCap (t : ObjRef) (cref : CapRef) : IsRO (lookupCap t cref : LFMonad Z Cap) := by
  unfold lookupCap
  exact roBindE (roLookupSlot _ _) fun _ => roLiftE _

instance roLookupSlotCn (b : Bool) (croot : Cap) (ptr : CapRef) (depth : Nat) :
    IsRO (lookupSlotForCnodeOp b croot ptr depth : SEMonad Z CslotPtr) := by
  unfold lookupSlotForCnodeOp
  split
  · refine roBindE (roWhenE _ (roThrow _)) fun _ => ?_
    unfold lookupErrorOnFailure NonDetE.handleE
    refine ⟨fun σ y hy => ?_⟩
    obtain ⟨⟨r, s1⟩, h1, h2⟩ := bind_mem hy
    have e1 : s1 = σ := by
      refine (roBindE (roReturnOk _) fun _ => roBindE (roResolve _ _) fun p => ?_).ro σ _ h1
      obtain ⟨slot, rem⟩ := p
      cases rem
      · exact roReturnOk _
      · exact roThrow _
    cases r with
    | ok a =>
      have : y = (Except.ok a, s1) := h2
      rw [this]; exact e1
    | error e =>
      have := throwE_mem h2
      rw [this]; exact e1
  · exact roThrow _

theorem loadWord_keep {p w : Word} {ms ms' : MachineState} (h : (w, ms') ∈ (loadWord p ms).1) : ms' = ms := by
  unfold loadWord at h
  obtain ⟨y1, hy1, h1⟩ := nbind_mem h
  have e1 : y1 = (ms.underlyingMemory, ms) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := nbind_mem h1
  have e2 : y2 = ((), ms) := hy2.2
  subst e2
  exact (Prod.mk.inj (show (w, ms') = _ from h2)).2

instance roLoadWord (p : Word) : IsRO (doMachineOp (loadWord p) : SMonad Z Word) := ⟨fun σ x hx => by
  obtain ⟨ms', e, h⟩ := doMachineOp_mem hx
  rw [e, loadWord_keep h]⟩

instance roLoadWordOffs (p : ObjRef) (n : Nat) : IsRO (loadWordOffs p n : SMonad Z Word) := by
  unfold loadWordOffs; exact roLoadWord _

instance roCapTransfer (b : ObjRef) : IsRO (loadCapTransfer b : SMonad Z CapTransfer) := by
  unfold loadCapTransfer captransferFromWords
  infer_instance

/-- `getReceiveSlots` reads only. -/
instance roReceiveSlots (t : ObjRef) (buf : Option ObjRef) :
    IsRO (getReceiveSlots t buf : SMonad Z (List CslotPtr)) := by
  cases buf with
  | none => unfold getReceiveSlots; exact ⟨fun σ x hx => by have : x = ([], σ) := hx; rw [this]⟩
  | some b =>
    unfold getReceiveSlots
    refine roBind _ _ (h1 := roCapTransfer b) (h2 := fun ct => ?_)
    unfold emptyOnFailure NonDetE.catch
    refine ⟨fun σ x hx => ?_⟩
    obtain ⟨⟨r, s1⟩, h1, h2⟩ := bind_mem hx
    have unify : ∀ {F α : Type} (m : NonDetE (State Z) F α), IsRO (Z := Z) (α := Except F α) m →
        IsRO (Z := Z) (α := Except Unit α) (unifyFailure m) := by
      intro F α m hm
      unfold unifyFailure NonDetE.handleE
      refine ⟨fun σ y hy => ?_⟩
      obtain ⟨⟨r, s1⟩, h1, h2⟩ := bind_mem hy
      have e1 : s1 = σ := hm.ro σ _ h1
      cases r with
      | ok a =>
        have : y = (Except.ok a, s1) := h2
        rw [this]; exact e1
      | error e =>
        have := throwE_mem h2
        rw [this]; exact e1
    have e1 : s1 = σ := by
      refine (roBindE (unify _ (roLookupCap _ _)) fun cnode => ?_).ro σ _ h1
      refine roBindE (unify _ (roLookupSlotCn _ _ _ _)) fun slot => ?_
      refine roBindE (roLiftE _) fun cap => ?_
      exact roBindE (roWhenE _ (roThrow _)) fun _ => roReturnOk _
    cases r with
    | ok a =>
      have : x = (a, s1) := h2
      rw [this]; exact e1
    | error e =>
      have : x = ([], s1) := h2
      rw [this]; exact e1

instance roDeriveCap (slot : CslotPtr) (cap : Cap) : IsRO (deriveCap slot cap : SEMonad Z Cap) := by
  unfold deriveCap
  cases cap with
  | archObjectCap a =>
    simp only
    unfold archDeriveCap
    cases a with
    | pageTableCap p ty md => cases md <;> first | exact roReturnOk _ | exact roThrow _
    | ext e => cases e <;> simp only [ExtArchCap.deriveWith] <;> (try split) <;>
        first | exact roReturnOk _ | exact roThrow _
    | _ => exact roReturnOk _
  | untypedCap d p b f =>
    simp only
    refine roBindE ?_ fun _ => roReturnOk _
    unfold ensureNoChildren
    exact roBindE (roLiftE _) fun _ => roWhenE _ (roThrow _)
  | _ => exact roReturnOk _

end

/-! ### The transfer relation -/

section
variable {Z : Type} [StateExt Z]

/-- Only the registers of `recv`'s TCB and the memory in `B` changed. -/
structure XferA (recv : ObjRef) (B : Set ObjRef) (σ σ' : State Z) : Prop where
  heap : σ'.kheap = σ.kheap ∨ ∃ t regs, σ.kheap recv = some (.tcb t) ∧
    σ'.kheap = Function.update σ.kheap recv (some (.tcb { t with tcbArch := setRegs t.tcbArch regs }))
  cdt : σ'.cdt = σ.cdt
  orig : σ'.isOriginalCap = σ.isOriginalCap
  irqNode : σ'.interruptIrqNode = σ.interruptIrqNode
  irqState : σ'.interruptStates = σ.interruptStates
  rq : σ'.readyQueues = σ.readyQueues
  relq : σ'.releaseQueue = σ.releaseQueue
  arch : σ'.archState = σ.archState
  mach : MemOnly σ.machineState σ'.machineState
  mem : ∀ a, a ∉ B → σ'.machineState.underlyingMemory a = σ.machineState.underlyingMemory a

variable {recv : ObjRef} {B : Set ObjRef}

theorem XferA.refl (σ : State Z) : XferA recv B σ σ :=
  ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, MemOnly.refl _, fun _ _ => rfl⟩

theorem XferA.trans {σ σ' σ'' : State Z} (h1 : XferA recv B σ σ') (h2 : XferA recv B σ' σ'') :
    XferA recv B σ σ'' where
  heap := by
    rcases h1.heap with e1 | ⟨t1, r1, k1, e1⟩
    · rcases h2.heap with e2 | ⟨t2, r2, k2, e2⟩
      · exact Or.inl (e2.trans e1)
      · rw [e1] at k2 e2; exact Or.inr ⟨t2, r2, k2, e2⟩
    · rcases h2.heap with e2 | ⟨t2, r2, k2, e2⟩
      · exact Or.inr ⟨t1, r1, k1, e2.trans e1⟩
      · rw [e1, Function.update_self] at k2
        cases k2
        refine Or.inr ⟨t1, r2, k1, ?_⟩
        rw [e2, e1, Function.update_idem]
        rfl
  cdt := h2.cdt.trans h1.cdt
  orig := h2.orig.trans h1.orig
  irqNode := h2.irqNode.trans h1.irqNode
  irqState := h2.irqState.trans h1.irqState
  rq := h2.rq.trans h1.rq
  relq := h2.relq.trans h1.relq
  arch := h2.arch.trans h1.arch
  mach := h1.mach.trans h2.mach
  mem a ha := (h2.mem a ha).trans (h1.mem a ha)

theorem XferA.of_eq {σ σ' : State Z} (h : σ' = σ) : XferA recv B σ σ' := by subst h; exact XferA.refl _

/-- The transfer keeps `PasRefined`. -/
theorem XferA.pas {aag : PASA L} {σ σ' : State Z} (h : XferA recv B σ σ') (hp : PasRefined aag σ) :
    PasRefined aag σ' := by
  rcases h.heap with e | ⟨t, regs, k, e⟩
  · exact PasRefined.of_same hp e h.cdt h.irqNode (by rw [h.arch])
  · exact PasRefined.of_tcbLink (p := recv) (t := t) (t' := { t with tcbArch := setRegs t.tcbArch regs }) hp k e
      h.cdt h.irqNode (by rw [h.arch]) rfl rfl rfl rfl rfl (fun _ h => Or.inl h) (fun _ h => Or.inl h)
      (fun _ _ _ _ => Or.inl rfl)

/-- A transfer to a **subject** receiver, into memory the subject may write, preserves integrity. -/
theorem XferA.integrity_own {aag : PASA L} {σ σ' : State Z} (h : XferA recv B σ σ')
    (hown : aag.objAbs recv = aag.subject)
    (hB : ∀ a ∈ B, aag.objAbs a = aag.subject ∨ aag.hasAuthTo {aag.subject} .write a) :
    Integrity aag σ σ' := by
  have other : ∀ x, aag.objAbs x ∉ ({aag.subject} : Set L) → σ'.kheap x = σ.kheap x := by
    intro x hx
    have hne : x ≠ recv := fun e => hx (e ▸ hown)
    rcases h.heap with e | ⟨t, regs, _, e⟩
    · rw [e]
    · rw [e, Function.update_of_ne hne]
  exact
  { obj := fun x => by
      by_cases hx : aag.objAbs x ∈ ({aag.subject} : Set L)
      · exact Relation.ReflTransGen.single (.lrefl _ _ hx)
      · rw [other x hx] <;> exact IntegrityObj.refl _ _
    cdt := fun q => Or.inl (by simp [cdtView, h.cdt, h.orig])
    irq := fun i => by rw [h.irqNode, h.irqState] <;> exact IntegrityIrq.refl _ _ _ _
    rq := fun d p => by rw [h.rq] <;> exact IntegrityRq.refl _ _ _ _
    relq := by rw [h.relq] <;> exact IntegrityRelQ.refl _ _ _ _
    mem := fun a => by
      by_cases ha : a ∈ B
      · rcases hB a ha with h1 | h1
        · exact .lrefl h1
        · exact .write h1
      · exact .orefl (h.mem a ha).symm
    dev := fun a => .orefl (by rw [h.mach.dev])
    asids := fun x a => by
      unfold IntegrityAsids
      rw [h.arch]
      refine ⟨fun hc => absurd rfl hc, fun hx pool hp => ?_⟩
      rw [other x hx]
      refine ⟨⟨pool, hp⟩, fun pool' hp' hne => ?_⟩
      rw [hp] at hp'
      simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at hp'
      exact absurd hp' hne
    hyp := fun x => by
      refine ⟨by rw [h.arch], fun hx => ?_⟩
      have hv : vcpuAt σ' x = vcpuAt σ x := by unfold vcpuAt; rw [other x hx]
      rw [hv, h.arch, h.mach.vcpu]
      exact ⟨rfl, VcpuRunRel.refl _ _⟩
    fpu := fun x hx => by
      have : tcbOf σ' x = tcbOf σ x := by unfold tcbOf; rw [other x hx]
      simp [fpuOfState, this, h.mach.fpu] }

/-! ### The register and memory writes -/

theorem asUser_memX {σ : State Z} {t : ObjRef} {α : Type} {f : UserMonad α} {x : α × State Z}
    (h : x ∈ ((asUser t f : SMonad Z α) σ).1) :
    ∃ tcb uc', σ.kheap t = some (.tcb tcb) ∧ (x.1, uc') ∈ (f (archTcbContextGet tcb.tcbArch)).1 ∧
      x.2.kheap = Function.update σ.kheap t (some (.tcb { tcb with tcbArch := archTcbContextSet uc' tcb.tcbArch })) ∧
      x.2 = { σ with kheap := x.2.kheap } := by
  unfold asUser at h
  obtain ⟨⟨tcb, s1⟩, h1, h2⟩ := bind_mem h
  have e1 : s1 = σ := (inferInstance : IsRO (NonDet.getsThe (getTcb (Z := Z) t))).ro σ _ h1
  have hk : getTcb t σ = some tcb := by
    unfold NonDet.getsThe at h1
    cases hg : getTcb (Z := Z) t σ with
    | none => simp [hg, NonDet.assertOpt, NonDet.fail] at h1
    | some a =>
      simp only [hg, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
      rw [h1.1]
  subst s1
  obtain ⟨y2, hy2, h3⟩ := bind_mem h2
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨p, s3⟩, hy3, h4⟩ := bind_mem h3
  obtain ⟨hp, e3⟩ := hy3
  simp only at hp e3 h4
  subst s3
  obtain ⟨a, uc'⟩ := p
  obtain ⟨y4, hy4, h5⟩ := bind_mem h4
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨⟨u, s5⟩, hy5, h6⟩ := bind_mem h5
  obtain ⟨old, _, e5⟩ := setObject_memC hy5
  have e6 := pure_mem h6
  subst e6
  have e7 := (Prod.mk.inj e5).2
  refine ⟨tcb, uc', getTcb_eq.mp hk, hp, ?_, ?_⟩
  · show s5.kheap = _
    rw [e7] <;> rfl
  · show s5 = _
    rw [e7] <;> rfl

theorem asUser_getRegister_ro (t : ObjRef) (r : Register) : IsRO (asUser t (getRegister r) : SMonad Z Word) :=
  ⟨fun σ x hx => by
    obtain ⟨tcb, uc', hk, hf, hh, he⟩ := asUser_memX hx
    have e : uc' = archTcbContextGet tcb.tcbArch := by
      have : (x.1, uc') = ((archTcbContextGet tcb.tcbArch).userRegs r, archTcbContextGet tcb.tcbArch) := hf
      exact (Prod.mk.inj this).2
    have e' : Function.update σ.kheap t (some (.tcb { tcb with tcbArch := archTcbContextSet uc' tcb.tcbArch })) =
        σ.kheap := by
      rw [e]
      exact Function.update_eq_self_iff.mpr hk.symm
    rw [he, hh, e']⟩

theorem asUser_setRegister_xfer (recv : ObjRef) (B : Set ObjRef) {σ : State Z} {r : Register} {v : Word}
    {x : Unit × State Z} (h : x ∈ ((asUser recv (setRegister r v) : SMonad Z Unit) σ).1) : XferA recv B σ x.2 := by
  obtain ⟨tcb, uc', hk, hf, hh, he⟩ := asUser_memX h
  have e : uc' = ⟨(archTcbContextGet tcb.tcbArch).userFpuState,
      Function.update (archTcbContextGet tcb.tcbArch).userRegs r v⟩ := by
    simp only [setRegister, NonDet.modify, Set.mem_singleton_iff, Prod.mk.injEq] at hf
    exact hf.2
  rw [he]
  exact
    { heap := Or.inr ⟨tcb, Function.update (archTcbContextGet tcb.tcbArch).userRegs r v, hk, by
        show x.2.kheap = _
        rw [hh, e]; rfl⟩
      cdt := rfl, orig := rfl, irqNode := rfl, irqState := rfl, rq := rfl, relq := rfl, arch := rfl
      mach := MemOnly.refl _, mem := fun _ _ => rfl }

theorem msgAlignBits_eq : msgAlignBits = 10 := by
  unfold msgAlignBits
  rw [(Nat.find_eq_iff _).2 (⟨by decide, fun n hn => by interval_cases n <;> decide⟩ :
    maxIpcLength ≤ 2 ^ 7 ∧ ∀ n < 7, ¬ maxIpcLength ≤ 2 ^ n)]
  rfl

/-- A word of an IPC buffer that does not wrap lies in the buffer's range. -/
theorem ipcWord_mem {b : ObjRef} {off i : Nat} (hw : b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64) (hoff : off < 128)
    (hi : i < 8) : b + BitVec.ofNat 64 (off * wordSize) + BitVec.ofNat 64 i ∈ ptrRange b msgAlignBits := by
  rw [msgAlignBits_eq] at hw ⊢
  have hws : wordSize = 8 := rfl
  have e : (b + BitVec.ofNat 64 (off * wordSize) + BitVec.ofNat 64 i).toNat = b.toNat + off * 8 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hws]
    omega
  refine ⟨?_, ?_⟩ <;> rw [e] <;> omega

theorem storeWordOffs_xfer (recv : ObjRef) {B : Set ObjRef} {σ : State Z} {b : ObjRef} {off : Nat} {v : Word}
    {x : Unit × State Z} (hw : b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64) (hB : ptrRange b msgAlignBits ⊆ B)
    (hoff : off < 128) (h : x ∈ ((storeWordOffs b off v : SMonad Z Unit) σ).1) : XferA recv B σ x.2 := by
  unfold storeWordOffs at h
  obtain ⟨⟨s0, s1⟩, h1, h2⟩ := bind_mem h
  have e1 : (s0, s1) = (σ, σ) := h1
  obtain ⟨-, e1⟩ := Prod.mk.inj e1
  subst s1
  obtain ⟨y2, hy2, h3⟩ := bind_mem h2
  have e2 : y2 = ((), σ) := hy2.2
  subst e2
  obtain ⟨ms', e3, hm⟩ := doMachineOp_mem h3
  obtain ⟨-, hmo, hch⟩ := storeWord_spec hm
  rw [e3]
  exact
    { heap := Or.inl rfl, cdt := rfl, orig := rfl, irqNode := rfl, irqState := rfl, rq := rfl, relq := rfl
      arch := rfl, mach := hmo
      mem := fun a ha => by
        refine Classical.byContradiction fun hc => ha (hB ?_)
        obtain ⟨i, hi, rfl⟩ := hch a hc
        exact ipcWord_mem hw hoff hi }

theorem mapM_rel {α β : Type} {R : State Z → State Z → Prop} (hr : ∀ σ, R σ σ)
    (ht : ∀ a b c, R a b → R b c → R a c) (f : α → SMonad Z β) :
    ∀ (l : List α), (∀ c ∈ l, ∀ σ, ∀ x ∈ (f c σ).1, R σ x.2) →
      ∀ σ, ∀ x ∈ (NonDet.mapM f l σ).1, R σ x.2
  | [], _, σ, x, hx => by
    have : x = ([], σ) := hx
    rw [this]; exact hr σ
  | a :: rest, h, σ, x, hx => by
    unfold NonDet.mapM at hx
    obtain ⟨y, hy, h1⟩ := bind_mem hx
    obtain ⟨z, hz, h2⟩ := bind_mem h1
    have e := pure_mem h2
    have r1 := h a (List.mem_cons_self ..) σ y hy
    have r2 := mapM_rel hr ht f rest (fun c hc => h c (List.mem_cons_of_mem _ hc)) y.2 z hz
    rw [e]
    exact ht _ _ _ r1 r2

/-- **`copyMrs`** changes only the receiver's registers and its IPC buffer. -/
theorem copyMrs_xfer {σ : State Z} {sender recv : ObjRef} {sbuf rbuf : Option ObjRef} {n : LengthType}
    {B : Set ObjRef} {x : LengthType × State Z}
    (hbuf : ∀ b, rbuf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B)
    (hn : unat n ≤ msgMaxLength)
    (h : x ∈ ((copyMrs sender sbuf recv rbuf n : SMonad Z LengthType) σ).1) : XferA recv B σ x.2 := by
  have regs : ∀ (l : List Register) (s : State Z), ∀ z ∈ (NonDet.mapM (fun r => do
        let v ← asUser sender <| getRegister r
        asUser recv <| setRegister r v) l s).1, XferA recv B s z.2 := by
    intro l s z hz
    refine mapM_rel (R := XferA recv B) XferA.refl (fun _ _ _ => XferA.trans) _ _ (fun r _ s' w hw => ?_) s z hz
    obtain ⟨v, hv, hw'⟩ := bind_mem hw
    have e := (asUser_getRegister_ro (Z := Z) sender r).ro s' v hv
    have X := asUser_setRegister_xfer recv B hw'
    rw [e] at X; exact X
  unfold copyMrs at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have X1 : XferA recv B σ y2.2 := regs _ σ y2 hy2
  refine X1.trans ?_
  cases sbuf with
  | none =>
    dsimp only [letFun] at h2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    exact XferA.of_eq (by rw [pure_mem h3, pure_mem hy3])
  | some sb =>
    cases rbuf with
    | none =>
      dsimp only [letFun] at h2
      obtain ⟨y3, hy3, h3⟩ := bind_mem h2
      exact XferA.of_eq (by rw [pure_mem h3, pure_mem hy3])
    | some rb =>
      dsimp only [letFun] at h2
      obtain ⟨y3, hy3, h3⟩ := bind_mem h2
      have X2 : XferA recv B y2.2 y3.2 := by
        refine mapM_rel (R := XferA recv B) XferA.refl (fun _ _ _ => XferA.trans) _ _ (fun off hoff s z hz => ?_)
          _ y3 hy3
        obtain ⟨w, hw, hz'⟩ := bind_mem hz
        have e := (roLoadWordOffs (Z := Z) sb off).ro s w hw
        have hlt : off < 128 := by
          rw [List.mem_range'_1] at hoff
          have h120 : msgMaxLength = 120 := rfl
          omega
        have X := storeWordOffs_xfer recv (hbuf rb rfl).1 (hbuf rb rfl).2 hlt hz'
        rw [e] at X; exact X
      rw [pure_mem h3]
      exact X2

/-! ### Capability transfer -/

/-- **`transferCaps` with no caps** (every transfer without `grant`) changes nothing. -/
theorem transferCaps_nil {σ : State Z} {info : MessageInfo} {ep : Option ObjRef} {recv : ObjRef}
    {rbuf : Option ObjRef} {x : MessageInfo × State Z}
    (h : x ∈ ((transferCaps info [] ep recv rbuf : SMonad Z MessageInfo) σ).1) : x.2 = σ := by
  unfold transferCaps at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := (roReceiveSlots (Z := Z) recv rbuf).ro σ y1 hy1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  cases rbuf with
  | none =>
    have e := pure_mem h2
    rw [e]; exact e1
  | some b =>
    simp only [transferCapsLoop] at h2
    have e := pure_mem h2
    rw [e]; exact e1

/-- The caps still to transfer: each in a subject slot, and carrying no more than what that slot holds. -/
def CapsFromSubjectA (aag : PASA L) (σ : State Z) (caps : List (Cap × CslotPtr)) : Prop :=
  ∀ e ∈ caps, aag.objAbs e.2.1 = aag.subject ∧ ∀ c0, capsOfState σ e.2 = some c0 → AuthDerived e.1 c0

variable {aag : PASA L}

theorem transferCapsLoop_own (recv : ObjRef) (hown : aag.objAbs recv = aag.subject) (ep : Option ObjRef)
    (b : ObjRef) (hw : b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64)
    (hB : ∀ a ∈ ptrRange b msgAlignBits, aag.objAbs a = aag.subject ∨ aag.hasAuthTo {aag.subject} .write a) :
    ∀ (caps : List (Cap × CslotPtr)) (n : Nat) (slots : List CslotPtr) (mi : MessageInfo) (σ : State Z)
      (x : MessageInfo × State Z), PasRefined aag σ → n + caps.length ≤ msgMaxExtraCaps →
      (slots = [] ∨ ∃ d, slots = [d] ∧ aag.objAbs d.1 = aag.subject ∧ CapsFromSubjectA aag σ caps) →
      x ∈ ((transferCapsLoop ep b n caps slots mi : SMonad Z MessageInfo) σ).1 →
      Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  intro caps
  induction caps with
  | nil =>
    intro n slots mi σ x hp _ _ h
    simp only [transferCapsLoop] at h
    have e := pure_mem h
    rw [e]; exact ⟨Integrity.refl _ _, hp⟩
  | cons hd tl ih =>
    intro n slots mi σ x hp hn hs h
    obtain ⟨cap, slot⟩ := hd
    have hn' : (n + 1) + tl.length ≤ msgMaxExtraCaps := by
      simp only [List.length_cons] at hn; omega
    have h3 : msgMaxExtraCaps = 3 := rfl
    have ret : ∀ {τ : State Z} {a : MessageInfo} {y : Except SyscallError MessageInfo × State Z},
        y ∈ ((NonDetE.returnOk a : SEMonad Z MessageInfo) τ).1 → y.2 = τ := fun hy => by rw [returnOkE_mem hy]
    simp only [transferCapsLoop] at h
    unfold constOnFailure NonDetE.catch at h
    obtain ⟨⟨r, s1⟩, hb, hx⟩ := bind_mem h
    have ex : x.2 = s1 := by
      cases r with
      | ok a => rw [pure_mem hx]
      | error e => rw [pure_mem hx]
    rw [ex]
    clear hx h ex x
    rcases bindE_mem hb with ⟨rest, s2, h1, hb1⟩ | ⟨e, s2, h1, _⟩
    swap
    · have := returnOkE_mem h1; simp at this
    have e1 := returnOkE_mem h1
    simp only [Prod.mk.injEq, Except.ok.injEq] at e1
    obtain ⟨erest, e1⟩ := e1
    subst s2 rest
    split at hb1
    · -- the endpoint's own cap: only its badge is written
      have step : ∀ {y : Except SyscallError Unit × State Z},
          y ∈ ((NonDetE.liftE (setExtraBadge b (capEpBadge cap) n) : SEMonad Z Unit) σ).1 →
          XferA recv (ptrRange b msgAlignBits) σ y.2 := by
        intro y hy
        obtain ⟨a, s', ha, e⟩ := liftE_mem hy
        rw [e]
        unfold setExtraBadge at ha
        refine storeWordOffs_xfer recv hw (fun _ h => h) ?_ ha
        have h122 : bufferCptrIndex = 122 := rfl
        simp only [List.length_cons] at hn
        omega
      rcases bindE_mem hb1 with ⟨u, s2, h2, hb2⟩ | ⟨e, s2, h2, e'⟩
      swap
      · have X := step h2
        have es : s1 = s2 := (Prod.mk.inj e').2
        rw [es]; exact ⟨X.integrity_own hown hB, X.pas hp⟩
      have X := step h2
      obtain ⟨a, s', ha, e⟩ := liftE_mem hb2
      have es : s1 = s' := (Prod.mk.inj e).2
      have hs2 : slots = [] ∨ ∃ d, slots = [d] ∧ aag.objAbs d.1 = aag.subject ∧ CapsFromSubjectA aag s2 tl := by
        rcases hs with h0 | ⟨d, hd1, hd2, hc⟩
        · exact Or.inl h0
        refine Or.inr ⟨d, hd1, hd2, fun e he => ?_⟩
        have hcaps : capsOfState s2 = capsOfState σ := by
          have hk : s2.kheap = σ.kheap := by
            obtain ⟨a', s'', ha', e''⟩ := liftE_mem h2
            have es'' : s2 = s'' := (Prod.mk.inj e'').2
            unfold setExtraBadge storeWordOffs at ha'
            obtain ⟨⟨s0, s3⟩, g1, g2⟩ := bind_mem ha'
            have g1' : (s0, s3) = (σ, σ) := g1
            obtain ⟨-, g1'⟩ := Prod.mk.inj g1'
            subst s3
            obtain ⟨y2, hy2, g3⟩ := bind_mem g2
            have g4 : y2 = ((), σ) := hy2.2
            subst g4
            obtain ⟨ms', g5, _⟩ := doMachineOp_mem g3
            rw [es'']
            have g6 : s'' = { σ with machineState := ms' } := g5
            rw [g6]
          exact capsOfState_of_kheap hk
        have := hc e (List.mem_cons_of_mem _ he)
        exact ⟨this.1, fun c0 h0 => this.2 c0 (by rwa [hcaps] at h0)⟩
      have R := ih (n + 1) slots _ s2 (a, s') (X.pas hp) hn' hs2 ha
      rw [es]
      exact ⟨Integrity.trans (X.integrity_own hown hB) R.1, R.2⟩
    · split at hb1
      swap
      · have er := ret hb1
        simp only at er
        rw [er]; exact ⟨Integrity.refl _ _, hp⟩
      rename_i hne
      rcases hs with h0 | ⟨d, hd1, hd2, hc⟩
      · exact absurd h0 hne
      subst hd1
      rcases bindE_mem hb1 with ⟨cap', s2, h2, hb2⟩ | ⟨e, s2, h2, e'⟩
      swap
      · have es : s1 = s2 := (Prod.mk.inj e').2
        have e2 : s2 = σ := (roDeriveCap (Z := Z) slot cap).ro σ _ h2
        rw [es, e2]; exact ⟨Integrity.refl _ _, hp⟩
      obtain ⟨hder, e2⟩ := deriveCap_derived h2
      subst s2
      rcases bindE_mem hb2 with ⟨u, s3, h3', hb3⟩ | ⟨e, s3, h3', e'⟩
      swap
      · have es : s1 = s3 := (Prod.mk.inj e').2
        have e3 : s3 = σ := (roWhenE (Z := Z) _ (roThrow _)).ro σ _ h3'
        rw [es, e3]; exact ⟨Integrity.refl _ _, hp⟩
      have e3 : s3 = σ := (roWhenE (Z := Z) _ (roThrow _)).ro σ _ h3'
      subst s3
      have hcs := hc (cap, slot) (List.mem_cons_self ..)
      have ins : ∀ {y : Except SyscallError Unit × State Z},
          y ∈ ((NonDetE.liftE (capInsert cap' slot (the [d].head?)) : SEMonad Z Unit) σ).1 →
          Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
        intro y hy
        obtain ⟨a, s', ha, e⟩ := liftE_mem hy
        rw [e]
        have ed : (the [d].head?) = d := rfl
        rw [ed] at ha
        exact capInsert_step (x := (a, s')) hp hcs.1 hd2
          (fun c0 h0 => AuthDerived.trans hder (hcs.2 c0 h0)) ha
      rcases bindE_mem hb3 with ⟨u', s4, h4, hb4⟩ | ⟨e, s4, h4, e'⟩
      swap
      · have es : s1 = s4 := (Prod.mk.inj e').2
        rw [es]; exact ins h4
      have I := ins h4
      obtain ⟨a, s', ha, e⟩ := liftE_mem hb4
      have es : s1 = s' := (Prod.mk.inj e).2
      have R := ih (n + 1) [] _ s4 (a, s') I.2 hn' (Or.inl rfl) ha
      rw [es]
      exact ⟨Integrity.trans I.1 R.1, R.2⟩

/-! ### The receive slot of a subject receiver -/

theorem tcbCnodeMap_ctable (x : Tcb) : tcbCnodeMap x (tcbCnodeIndex 0) = some x.tcbCtable := by
  have h1 : ¬ tcbCnodeIndex 0 = tcbCnodeIndex tcbHighVSpaceSlot := by unfold tcbHighVSpaceSlot; decide
  have h2 : ¬ tcbCnodeIndex 0 = tcbCnodeIndex tcbStage2Slot := by unfold tcbStage2Slot; decide
  have h3 : ¬ tcbCnodeIndex 0 = tcbCnodeIndex 4 := by decide
  have h4 : ¬ tcbCnodeIndex 0 = tcbCnodeIndex 3 := by decide
  have h5 : ¬ tcbCnodeIndex 0 = tcbCnodeIndex 2 := by decide
  have h6 : ¬ tcbCnodeIndex 0 = tcbCnodeIndex 1 := by decide
  simp [tcbCnodeMap, Function.update_apply, h1, h2, h3, h4, h5, h6]

/-- A slot resolved in a subject thread's CSpace is a subject slot. -/
theorem lookupSlotForThread_own {σ : State Z} (hp : PasRefined aag σ) {t : ObjRef} (hown : aag.objAbs t = aag.subject)
    {ref : CapRef} {slot : CslotPtr} {rem : CapRef} {s' : State Z}
    (h1 : (Except.ok (slot, rem), s') ∈ ((lookupSlotForThread t ref : LFMonad Z (CslotPtr × CapRef)) σ).1) :
    aag.objAbs slot.1 = aag.subject := by
  unfold lookupSlotForThread resolveAddressBits at h1
  rcases bindE_mem h1 with ⟨tcb, s3, h3, h4⟩ | ⟨e, s3, _, h4⟩
  swap
  · simp at h4
  obtain ⟨tcb', s4, ht, e4⟩ := liftE_mem h3
  have et : tcb = tcb' := by
    have := (Prod.mk.inj e4).1
    simpa using this
  have e3 : s3 = σ := (roLiftE (Z := Z) (ε := LookupFailure) (NonDet.getsThe (getTcb t))).ro σ _ h3
  have hk : getTcb t σ = some tcb := by
    unfold NonDet.getsThe at ht
    cases hg : getTcb (Z := Z) t σ with
    | none => simp [hg, NonDet.assertOpt, NonDet.fail] at ht
    | some v =>
      simp only [hg, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at ht
      rw [et, ht.1]
  rw [e3] at h4
  have hct : capsOfState σ (t, tcbCnodeIndex 0) = some tcb.tcbCtable := by
    simp only [capsOfState, getTcb_eq.mp hk, capOf]
    exact tcbCnodeMap_ctable tcb
  cases hcc : tcb.tcbCtable with
  | cnodeCap o r g =>
    rw [hcc] at h4 hct
    have ho := hp.cnodeCap_owned (ptr := (t, tcbCnodeIndex 0)) hown hct
    exact (resolveAddressBits'_owned hp _ _ ref le_rfl ⟨o, r, g, rfl, ho⟩ _ h4 slot rem rfl).2
  | _ =>
    rw [hcc] at h4
    unfold resolveAddressBits' at h4
    have := throwE_mem h4
    simp at this

/-- A CNode cap looked up in a subject thread's CSpace names a subject CNode. -/
theorem lookupCap_cnode_owned {σ : State Z} (hp : PasRefined aag σ) {t : ObjRef} (hown : aag.objAbs t = aag.subject)
    {ref : CapRef} {c : Cap} {s' : State Z} (h : (Except.ok c, s') ∈ ((lookupCap t ref : LFMonad Z Cap) σ).1) :
    ∀ o r g, c = .cnodeCap o r g → aag.objAbs o = aag.subject := by
  unfold lookupCap at h
  rcases bindE_mem h with ⟨p, s1, h1, h2⟩ | ⟨e, s1, _, h2⟩
  swap
  · simp at h2
  have e1 : s1 = σ := (roLookupSlot (Z := Z) t ref).ro σ _ h1
  rw [e1] at h1 h2
  obtain ⟨slot, rem⟩ := p
  obtain ⟨a, s2, ha, e2⟩ := liftE_mem h2
  obtain ⟨hc, -⟩ := getCap_memC ha
  have ec : c = a := by
    have := (Prod.mk.inj e2).1
    simpa using this
  intro o r g eo
  rw [← ec, eo] at hc
  exact hp.cnodeCap_owned (lookupSlotForThread_own hp hown h1) hc

/-- The receive slot of a subject receiver is a subject slot (at most one). -/
theorem getReceiveSlots_own {σ : State Z} (hp : PasRefined aag σ) {t : ObjRef} (hown : aag.objAbs t = aag.subject)
    {buf : Option ObjRef} {x : List CslotPtr × State Z}
    (h : x ∈ ((getReceiveSlots t buf : SMonad Z (List CslotPtr)) σ).1) :
    x.1 = [] ∨ ∃ d, x.1 = [d] ∧ aag.objAbs d.1 = aag.subject := by
  cases buf with
  | none =>
    unfold getReceiveSlots at h
    have e : x = ([], σ) := h
    exact Or.inl (by rw [e])
  | some b =>
    unfold getReceiveSlots at h
    obtain ⟨y1, hy1, h1⟩ := bind_mem h
    have e1 := (roCapTransfer (Z := Z) b).ro σ y1 hy1
    rw [e1] at h1
    unfold emptyOnFailure NonDetE.catch at h1
    obtain ⟨⟨r, s1⟩, h2, h3⟩ := bind_mem h1
    cases r with
    | error e =>
      have : x = ([], s1) := h3
      exact Or.inl (by rw [this])
    | ok l =>
      have ex : x = (l, s1) := h3
      rw [ex]
      have unify : ∀ {F α : Type} {m : NonDetE (State Z) F α} {τ τ' : State Z} {a : α},
          (Except.ok a, τ') ∈ ((unifyFailure m : NonDetE (State Z) Unit α) τ).1 → (Except.ok a, τ') ∈ (m τ).1 := by
        intro F α m τ τ' a hu
        unfold unifyFailure NonDetE.handleE at hu
        obtain ⟨⟨r, s2⟩, g1, g2⟩ := bind_mem hu
        cases r with
        | ok v =>
          have g3 : (Except.ok a, τ') = ((Except.ok v : Except Unit α), s2) := g2
          obtain ⟨g4, g5⟩ := Prod.mk.inj g3
          cases g4
          rw [g5]; exact g1
        | error e =>
          have := throwE_mem g2
          simp at this
      rcases bindE_mem h2 with ⟨cnode, s2, h4, h5⟩ | ⟨e, s2, _, h5⟩
      swap
      · simp at h5
      have h4' := unify h4
      have e2 : s2 = σ := (roLookupCap (Z := Z) _ _).ro σ _ h4'
      rw [e2] at h4' h5
      have hcn := lookupCap_cnode_owned hp hown h4'
      rcases bindE_mem h5 with ⟨slot, s3, h6, h7⟩ | ⟨e, s3, _, h7⟩
      swap
      · simp at h7
      have h6' := unify h6
      unfold lookupTargetSlot at h6'
      obtain ⟨e3, hsl⟩ := lookupSlotForCnodeOp_owned' hp hcn h6'
      rw [e3] at h7
      rcases bindE_mem h7 with ⟨cap, s4, h8, h9⟩ | ⟨e, s4, _, h9⟩
      swap
      · simp at h9
      rcases bindE_mem h9 with ⟨u, s5, h10, h11⟩ | ⟨e, s5, _, h11⟩
      swap
      · simp at h11
      have e11 := returnOkE_mem h11
      have el : l = [slot] := by
        have := (Prod.mk.inj e11).1
        simpa using this
      exact Or.inr ⟨slot, el, hsl⟩

/-- **`transferCaps` to a subject receiver**, caps from subject slots. -/
theorem transferCaps_own {σ : State Z} (hp : PasRefined aag σ) {recv : ObjRef}
    (hown : aag.objAbs recv = aag.subject) {info : MessageInfo} {caps : List (Cap × CslotPtr)} {ep : Option ObjRef}
    {rbuf : Option ObjRef} (hlen : caps.length ≤ msgMaxExtraCaps) (hc : CapsFromSubjectA aag σ caps)
    (hbuf : ∀ b, rbuf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧
      ∀ a ∈ ptrRange b msgAlignBits, aag.objAbs a = aag.subject ∨ aag.hasAuthTo {aag.subject} .write a)
    {x : MessageInfo × State Z} (h : x ∈ ((transferCaps info caps ep recv rbuf : SMonad Z MessageInfo) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold transferCaps at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := (roReceiveSlots (Z := Z) recv rbuf).ro σ y1 hy1
  have hs := getReceiveSlots_own hp hown hy1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  cases rbuf with
  | none =>
    have e := pure_mem h2
    rw [e]
    show Integrity aag σ y1.2 ∧ PasRefined aag y1.2
    rw [e1]; exact ⟨Integrity.refl _ _, hp⟩
  | some b =>
    have h3 : x ∈ ((transferCapsLoop ep b 0 caps y1.1 ⟨info.miLength, 0, 0, info.miLabel⟩ :
        SMonad Z MessageInfo) y1.2).1 := h2
    rw [e1] at h3
    refine transferCapsLoop_own recv hown ep b (hbuf b rfl).1 (hbuf b rfl).2 caps 0 y1.1 _ σ x hp
      (by omega) ?_ h3
    rcases hs with h0 | ⟨d, hd, hdo⟩
    · exact Or.inl h0
    · exact Or.inr ⟨d, hd, hdo, hc⟩

end

end

end Fl4ProofsA64.P4
