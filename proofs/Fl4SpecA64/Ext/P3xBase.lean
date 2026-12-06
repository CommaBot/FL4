/-
FL4 difference (Fl4SpecA64/PORTING.md, "P3x"): **P3x for the AArch64 extensions, Tier A
(the part that needs no extension object)**; the AArch64 twin of the x86 port's
`Fl4Spec/Ext/VirtP3x.lean` (DESIGN.md §2 superset rule, §9 P3x).

This module holds the shared vocabulary and the finalisation hooks:

* `IsExtCap`, `NoExtCaps`, `NoExtObjects`: no `ext` cap or VCPU cap, no `ext` or VCPU object, no thread
  bound to or running a VCPU, no `runningVM` thread, no current VCPU;
* the execution lemmas of the `NonDet` monad used below (`nd_bind_det`, `ndE_liftE_bind`, ...);
* `fl4FinaliseCap_eq`: on a cap that is not an `ext` / VCPU cap, FL4's finalisation is the ported
  `finalise_cap`.

Kernel-level preservation of `NoExtObjects ∧ NoExtCaps` (every ported operation, `rec_del`'s fixed
point, retype) is **open**, as x86 VIRT-PLAN.md §11 R7 is: the theorems here are stated at the
dispatcher and hook level, on states that satisfy the predicates.

**Tier B: the exceptions** (PORTING.md, "P3x"; chain Tier A ∘ Tier B ∘ #157 `Fl4SpecEquivA64`). Where FL4's
extended spec differs from l4v with no extension object:

* X1 retype gate (`ExtRetypeGate`): type 14 `ArmHighVSpace` is created even when `fl4A64Virt = false`; 13, and 12
  with virtualization (12 without it is refused: B5), so `NoExtObjects` does not follow from `¬ virt`;
* X2 `TCBSetHighVSpace` without a high-window extra cap (FL4's error, l4v `IllegalOperation`);
* X3 FL4-only labels with an FL4 decoder (`TCBReadFPU`/`WriteFPU`/`SetTimer`/`SetPACKeys`/`SetFlags`,
  `ARMPageDeriveSubframe`, `ARMPageTestAndClearAccessed`, `GetTriggerCore`, `GetMSI`);
* B2 4 KiB TCBs (`fl4ObjBitsApi`) and `Zombie r None 7`: two more null-slot `rec_del` steps on a thread delete;
* B1 labels, B3 `userVtop`, B4 EL1 cache maintenance, B6 IRQ control and masking, B7 budget, Reply and fault
  reply, B8 entry ([S] EC-0, ESR width), B10 VGIC LR / `eisr = 0` (known, `_eq_l4v` theorems with their hypotheses);
* B9 `SchedTail`: inert without FL4 timer calls (empty timer tree, `earliest = 0`, reprogram decision), against the
  two intentional seL4-callable deltas: YieldTo completion before the activation (`fl4ActivateThread`) and the
  bounded domain schedule (`fl4NextDomainIndex`).

Open (as x86 VIRT-PLAN.md §11 R7, and not a conjunct of any P3 record): kernel-level preservation of
`NoExtObjects ∧ NoExtCaps` by every ported operation, `rec_del`'s fixed point and retype.

The ported modules are not changed.
-/
import Fl4SpecA64.Ext.Invocation
import Fl4SpecA64.Ext.Finalise

namespace Fl4SpecA64

open Fl4Spec

noncomputable section
open Classical

/-- A capability of the AArch64 extensions: an `ext` arch cap (Stage-2 VSpace, `ArmHighVSpace`,
Stage-2 frame) or a VCPU cap. -/
def IsExtCap : Cap → Prop
  | .archObjectCap (.ext _) => True
  | .archObjectCap (.vcpuCap _) => True
  | _ => False

/-- No object holds an extension cap. -/
def NoExtCaps {Z : Type} (σ : State Z) : Prop :=
  ∀ p ko, σ.kheap p = some ko → ∀ c ∈ capsOf ko, ¬ IsExtCap c

/-- **No extension object** (scope [S], the premise of P3x): no `ext` or VCPU kernel object, no TCB
bound to or running a VCPU, no `runningVM` thread, no current VCPU. -/
structure NoExtObjects {Z : Type} (σ : State Z) : Prop where
  noExtObj : ∀ p o, σ.kheap p ≠ some (.archObj (.ext o))
  noVcpuObj : ∀ p v, σ.kheap p ≠ some (.archObj (.vcpu v))
  tcbNoVcpu : ∀ t tcb, σ.kheap t = some (.tcb tcb) → tcb.tcbArch.tcbVcpu = none
  tcbNoRun : ∀ t tcb, σ.kheap t = some (.tcb tcb) → tcb.tcbExt.tcbRunVcpu = none
  noRunningVM : ∀ t tcb, σ.kheap t = some (.tcb tcb) → tcb.tcbState ≠ .ext .runningVM
  noCurVcpu : σ.archState.armCurrentVcpu = none

namespace P3xLaws

/-- The `NonDet` monad satisfies the monad laws (so `ExceptT` over it does). Scoped: a global instance
changes `simp` on `NonDet` goals in unrelated modules (`ScEntryEndA`), so the P3x files `open scoped P3xLaws`. -/
scoped instance ndLawfulMonad {σ : Type} : LawfulMonad (NonDet σ) :=
  LawfulMonad.mk'
    (id_map := by
      intro α x
      funext s
      show NonDet.bind x (fun y => NonDet.pure (id y)) s = x s
      unfold NonDet.bind NonDet.pure
      apply Prod.ext
      · ext r; simp
      · simp)
    (pure_bind := by
      intro α β a f
      funext s
      show NonDet.bind (NonDet.pure a) f s = f a s
      unfold NonDet.bind NonDet.pure
      apply Prod.ext
      · ext r; simp
      · simp)
    (bind_assoc := by
      intro α β γ x f g
      funext s
      show NonDet.bind (NonDet.bind x f) g s = NonDet.bind x (fun a => NonDet.bind (f a) g) s
      unfold NonDet.bind
      apply Prod.ext
      · ext r
        simp only [Set.mem_setOf_eq]
        constructor <;> aesop
      · apply propext
        simp only [Set.mem_setOf_eq]
        constructor <;> aesop)

end P3xLaws

open scoped P3xLaws

section
variable {Z : Type} [StateExt Z]

/-! ### Execution lemmas of the `NonDet` monad -/

/-- A bind whose first computation has the one outcome `(a, s)`. -/
theorem nd_bind_det {σ α β : Type} (m : NonDet σ α) (f : α → NonDet σ β) (s : σ) (a : α)
    (h : m s = ({(a, s)}, False)) : (m >>= f) s = f a s := by
  show NonDet.bind m f s = _
  unfold NonDet.bind
  rw [h]
  apply Prod.ext
  · ext r; simp
  · simp

/-- `liftE` of a one-outcome computation, bound. -/
theorem ndE_liftE_bind {σ ε α β : Type} (m : NonDet σ α) (f : α → NonDetE σ ε β) (s : σ) (a : α)
    (h : m s = ({(a, s)}, False)) :
    ExceptT.run ((NonDetE.liftE m : NonDetE σ ε α) >>= f) s = ExceptT.run (f a) s := by
  have h1 : ((Except.ok <$> m : NonDet σ (Except ε α)) s) = ({(Except.ok a, s)}, False) := by
    exact (nd_bind_det (σ := σ) m (fun x => NonDet.pure (Except.ok x)) s a h).trans rfl
  exact (nd_bind_det (σ := σ) (Except.ok <$> m : NonDet σ (Except ε α)) (ExceptT.bindCont f) s
    (Except.ok a) h1).trans rfl

/-- `gets_the` of a defined lookup. -/
theorem getsThe_det {α : Type} {f : State Z → Option α} {σ : State Z} {a : α} (h : f σ = some a) :
    NonDet.getsThe f σ = ({(a, σ)}, False) := by
  show NonDet.assertOpt (f σ) σ = _
  rw [h]
  rfl

/-- `thread_get` of an existing TCB. -/
theorem threadGet_det {α : Type} (f : Tcb → α) {σ : State Z} {t : ObjRef} {tcb : Tcb}
    (hk : σ.kheap t = some (.tcb tcb)) : threadGet f t σ = ({(f tcb, σ)}, False) := by
  unfold threadGet
  rw [nd_bind_det (NonDet.getsThe (getTcb t)) _ σ tcb
    (getsThe_det (by simp [getTcb, readObject, hk]))]
  rfl

/-- `arch_thread_get` of an existing TCB. -/
theorem archThreadGet_det {α : Type} (f : ArchTcb → α) {σ : State Z} {t : ObjRef} {tcb : Tcb}
    (hk : σ.kheap t = some (.tcb tcb)) :
    archThreadGet f t σ = ({(f tcb.tcbArch, σ)}, False) := by
  unfold archThreadGet
  rw [nd_bind_det (NonDet.getsThe (getTcb t)) _ σ tcb
    (getsThe_det (by simp [getTcb, readObject, hk]))]
  rfl

/-! ### The kind of root an ASID names -/

/-- Without extension objects every root is a Stage-1 root. -/
theorem rootKindAt_noExt {σ : State Z} (hn : NoExtObjects σ) (r : ObjRef) :
    rootKindAt σ r = .stage1 := by
  unfold rootKindAt extObjAt
  cases hk : σ.kheap r with
  | none => rfl
  | some ko =>
    cases ko with
    | archObj a =>
      cases a with
      | ext o => exact absurd hk (hn.noExtObj r o)
      | _ => rfl
    | _ => rfl

/-- `extKindOfAsid` finds no FL4 root. -/
theorem extKindOfAsid_noExt {σ : State Z} (hn : NoExtObjects σ) (asid : Asid) :
    extKindOfAsid (Z := Z) asid σ = ({(none, σ)}, False) := by
  have hk : asidRootKind σ asid = none ∨ asidRootKind σ asid = some .stage1 := by
    unfold asidRootKind
    cases hv : vspaceForAsid asid σ with
    | none => exact Or.inl rfl
    | some r => exact Or.inr (by simp [Option.map, rootKindAt_noExt hn])
  unfold extKindOfAsid
  rw [nd_bind_det (NonDet.gets fun s : State Z => asidRootKind s asid) _ σ (asidRootKind σ asid) rfl]
  rcases hk with h | h <;> rw [h] <;> rfl

/-! ### The thread hooks do nothing -/

/-- `vcpu::cancel_run` of a thread without a run link. -/
theorem fl4CancelRun_noExt {σ : State Z} (hn : NoExtObjects σ) {t : ObjRef} {tcb : Tcb}
    (hk : σ.kheap t = some (.tcb tcb)) : fl4CancelRun (Z := Z) t σ = ({((), σ)}, False) := by
  unfold fl4CancelRun
  rw [nd_bind_det (getRunVcpu t) _ σ none (by
    unfold getRunVcpu
    rw [threadGet_det _ hk, hn.tcbNoRun t tcb hk])]
  rfl

/-- The finalisation hook of a final thread cap: `cancel_run` and the unbinding of a bound VCPU. -/
theorem threadHook_noExt {σ : State Z} (hn : NoExtObjects σ) {t : ObjRef} {tcb : Tcb}
    (hk : σ.kheap t = some (.tcb tcb)) :
    (do fl4CancelRun (Z := Z) t
        let vOpt ← archThreadGet ArchTcb.tcbVcpu t
        match vOpt with
        | some v => fl4VcpuEndRun v
        | none => pure () : SMonad Z Unit) σ = ({((), σ)}, False) := by
  rw [nd_bind_det _ _ σ () (fl4CancelRun_noExt hn hk)]
  show (archThreadGet ArchTcb.tcbVcpu t >>= _) σ = _
  rw [nd_bind_det _ _ σ none (by rw [archThreadGet_det _ hk, hn.tcbNoVcpu t tcb hk])]
  rfl

/-! ### Finalisation -/

/-- **P3x, finalisation** (module docstring): on a cap that is not an extension cap, FL4's finalisation
is the ported `finalise_cap` (a thread cap needs its TCB). -/
theorem fl4FinaliseCap_eq {σ : State Z} (hn : NoExtObjects σ) (cap : Cap) (final : Bool)
    (hc : ¬ IsExtCap cap) (ht : ∀ t, cap = .threadCap t → ∃ tcb, σ.kheap t = some (.tcb tcb)) :
    fl4FinaliseCap (Z := Z) cap final σ = finaliseCap cap final σ := by
  cases cap with
  | archObjectCap a =>
    cases a with
    | frameCap p r sz d m =>
      cases m with
      | none => rfl
      | some am =>
        obtain ⟨asid, va⟩ := am
        simp only [fl4FinaliseCap]
        rw [nd_bind_det _ _ σ none (extKindOfAsid_noExt hn asid)]
    | pageTableCap p pt m =>
      cases pt with
      | vsRootPtT => rfl
      | normalPtT =>
        cases m with
        | none => rfl
        | some am =>
          obtain ⟨asid, va⟩ := am
          simp only [fl4FinaliseCap]
          rw [nd_bind_det _ _ σ none (extKindOfAsid_noExt hn asid)]
    | ext _ => exact absurd trivial hc
    | vcpuCap _ => exact absurd trivial hc
    | _ => rfl
  | threadCap t =>
    obtain ⟨tcb, hk⟩ := ht t rfl
    simp only [fl4FinaliseCap]
    rw [nd_bind_det _ _ σ () (by
      cases final with
      | false => rfl
      | true => exact threadHook_noExt hn hk)]
  | _ => rfl

end

end

end Fl4SpecA64
