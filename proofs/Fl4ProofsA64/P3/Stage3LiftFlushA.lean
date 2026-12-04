/-
P3 (aarch64, A64-P3 Lift 1): **the cache-maintenance (flush) arms at record level** (VSpace-root, Stage-2 root and
frame flushes), from `JSyscallA` to `JStage3A`.

The closed `JEntA` tops (`decInv_vspace_jA`, `decInv_s2Vspace_jA`, `decInv_frame_jA`) are used at the arch relation
`fun a _ => AR a Z.hw` (`ArchKeepsA.snap`), so their `∃ Z'` post still gives `AR a' Z.hw`. FL4's accepted flush writes
only the caller's restart (`FlushFootA`); every accepted decode is a flush invocation (`FlushInvA`), whose perform
changes only the machine state and keeps `underlyingMemory` (`UmA`). So the record at the end is
`JSyscallA.restartMachA`'s.

Named premises: [P] `ArchKeepsA`.
-/
import Fl4ProofsA64.P3.Stage3LiftMachA
import Fl4ProofsA64.P3.Stage3LiftBodyA
import Fl4ProofsA64.P3.Stage3VsFootFlushA
import Fl4ProofsA64.P3.Stage3VsFootA
import Fl4ProofsA64.P3.Stage3OffAsEA
import Fl4ProofsA64.P3.FrFlushA
import Fl4ProofsA64.P3.VsS2FlushA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-! ## The accepted invocations and their performs -/

/-- Every `.ok` result of `m` satisfies `P`. -/
def OkAllA {σ ε α : Type} (P : α → Prop) (m : NonDetE σ ε α) : Prop :=
  ∀ s x s', (Except.ok x, s') ∈ (m.run s).1 → P x

section okall
variable {σ ε α β : Type} {P : α → Prop}

theorem OkAllA.pure {x : α} (h : P x) : OkAllA P (Pure.pure x : NonDetE σ ε α) := fun s y s' hy => by
  rw [ExceptT.run_pure] at hy
  have e := Set.mem_singleton_iff.1 hy
  injection e with e _; injection e with e; rw [e]; exact h

theorem OkAllA.returnOk {x : α} (h : P x) : OkAllA P (NonDetE.returnOk x : NonDetE σ ε α) := OkAllA.pure h

theorem OkAllA.throwE (e : ε) : OkAllA P (NonDetE.throwError e : NonDetE σ ε α) := fun s y s' hy => by
  have e' := Set.mem_singleton_iff.1 hy
  injection e' with e' _; cases e'

theorem OkAllA.fail : OkAllA P (NonDetE.liftE NonDet.fail : NonDetE σ ε α) := fun s y s' hy => by
  unfold NonDetE.liftE at hy
  rw [ExceptT.run_lift] at hy
  obtain ⟨x, hx, -⟩ := hy
  exact (Set.notMem_empty x hx).elim

theorem OkAllA.bind {m : NonDetE σ ε β} {f : β → NonDetE σ ε α} (h : ∀ x, OkAllA P (f x)) : OkAllA P (m >>= f) :=
  fun s y s' hy => by
    rw [ExceptT.run_bind] at hy
    obtain ⟨⟨r, s1⟩, -, hy⟩ := hy
    cases r with
    | ok x => exact h x s1 y s' hy
    | error e =>
      have e' := Set.mem_singleton_iff.1 hy
      injection e' with e' _; cases e'

theorem OkAllA.ite {c : Prop} [Decidable c] {x y : NonDetE σ ε α} (hx : OkAllA P x) (hy : OkAllA P y) :
    OkAllA P (if c then x else y) := by split <;> assumption

theorem OkAllA.liftME {f : β → α} {m : NonDetE σ ε β} {Q : β → Prop} (hm : OkAllA Q m) (h : ∀ x, Q x → P (f x)) :
    OkAllA P (NonDetE.liftME f m) := fun s y s' hy => by
  unfold NonDetE.liftME at hy
  rw [ExceptT.run_bind] at hy
  obtain ⟨⟨r, s1⟩, hr, hy⟩ := hy
  cases r with
  | ok x =>
    have e' := Set.mem_singleton_iff.1 hy
    injection e' with e' _; injection e' with e'; rw [e']; exact h x (hm s x s1 hr)
  | error e =>
    have e' := Set.mem_singleton_iff.1 hy
    injection e' with e' _; cases e'

end okall

/-- The flush (cache maintenance) invocations. -/
def FlushInvA : Fl4ArchInvocation → Prop
  | .spec (.invokeVSpace _) => True
  | .spec (.invokePage (.pageFlush ..)) => True
  | .extVSpace (.flush _) => True
  | _ => False

/-- A step of the spec state changing only the machine state, `underlyingMemory` and `lastMachineTime` kept. -/
def UmA (σ σ' : Fl4SpecA64.State Unit) : Prop :=
  ∃ ms, σ' = { σ with machineState := ms } ∧ ms.underlyingMemory = σ.machineState.underlyingMemory ∧
    ms.lastMachineTime = σ.machineState.lastMachineTime

theorem umA_refl (σ : Fl4SpecA64.State Unit) : UmA σ σ := ⟨σ.machineState, rfl, rfl, rfl⟩

theorem umA_trans : ∀ a b c : Fl4SpecA64.State Unit, UmA a b → UmA b c → UmA a c := by
  rintro a b c ⟨m1, rfl, h1, l1⟩ ⟨m2, rfl, h2, l2⟩
  exact ⟨m2, rfl, h2.trans h1, l2.trans l1⟩

/-- A machine operation keeping `underlyingMemory` and `lastMachineTime`. -/
def MUmA (m m' : Fl4SpecA64.MachineState) : Prop :=
  m'.underlyingMemory = m.underlyingMemory ∧ m'.lastMachineTime = m.lastMachineTime

theorem mumA_trans : ∀ a b c : Fl4SpecA64.MachineState, MUmA a b → MUmA b c → MUmA a c :=
  fun _ _ _ h1 h2 => ⟨Eq.trans h2.1 h1.1, Eq.trans h2.2 h1.2⟩

theorem mumA_refl (m : Fl4SpecA64.MachineState) : MUmA m m := ⟨rfl, rfl⟩

theorem machineOpLift_umA (g : MachineRestMonad Unit) : NdOkA MUmA (machineOpLift g) := by
  unfold machineOpLift machineRestLift
  refine NdOkA.bind mumA_trans (NdOkA.gets mumA_refl _) fun mr =>
    NdOkA.bind mumA_trans (NdOkA.selectF mumA_refl ((ignoreFailure_okA g) mr).1
      ((ignoreFailure_okA g) mr).2.1) fun x => ?_
  rcases x with ⟨r, mr'⟩
  exact NdOkA.bind mumA_trans (NdOkA.modify (Q := MUmA) fun _ => ⟨rfl, rfl⟩) fun _ => NdOkA.pure mumA_refl r

theorem doFlush_umA (t : FlushType) (v e p : Fl4SpecA64.Word) : NdOkA MUmA (doFlush t v e p) := by
  cases t
  · exact machineOpLift_umA _
  · exact machineOpLift_umA _
  · exact machineOpLift_umA _
  · exact NdOkA.bind mumA_trans (machineOpLift_umA _) fun _ => NdOkA.bind mumA_trans (machineOpLift_umA _) fun _ =>
      NdOkA.bind mumA_trans (machineOpLift_umA _) fun _ => NdOkA.bind mumA_trans (machineOpLift_umA _) fun _ =>
        machineOpLift_umA _

theorem doMachineOp_umA {α : Type} {mop : NonDet Fl4SpecA64.MachineState α} (h : NdOkA MUmA mop) :
    NdOkA UmA (doMachineOp (Z := Unit) mop) := by
  intro σ
  have h0 := h σ.machineState
  obtain ⟨hf, ⟨y, hy⟩, hq⟩ := h0
  have run : doMachineOp (Z := Unit) mop σ =
      ({r | ∃ x ∈ (mop σ.machineState).1, r = (x.1, { σ with machineState := x.2 })},
        (mop σ.machineState).2) := by
    unfold doMachineOp
    refine Prod.ext ?_ ?_
    · ext r
      constructor
      · rintro ⟨a, ha, b, ⟨hb, hbs⟩, c, hc, hr⟩
        cases Set.mem_singleton_iff.1 ha
        cases Set.mem_singleton_iff.1 hc
        cases Set.mem_singleton_iff.1 hr
        obtain ⟨b1, b2⟩ := b
        cases hbs
        exact ⟨b1, hb, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, rfl, (x, σ), ⟨hx, rfl⟩, _, rfl, rfl⟩
    · apply propext
      constructor
      · rintro (h | ⟨a, ha, h⟩)
        · exact h.elim
        cases Set.mem_singleton_iff.1 ha
        rcases h with h | ⟨b, -, h⟩
        · exact h
        rcases h with h | ⟨c, -, h⟩
        exacts [h.elim, h.elim]
      · exact fun h => Or.inr ⟨_, rfl, Or.inl h⟩
  rw [run]
  refine ⟨hf, ⟨_, y, hy, rfl⟩, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  exact ⟨x.2, rfl, (hq x hx).1, (hq x hx).2⟩

theorem performFlush_umA (t : FlushType) (vs ve : VSpaceRef) (ps : Paddr) (sp : ObjRef) (asd : Asid) :
    NdOkA UmA (performFlush (Z := Unit) t vs ve ps sp asd) := by
  unfold performFlush
  refine NdOkA.bind umA_trans (NdOkA.pure umA_refl _) fun _ => NdOkA.bind umA_trans (NdOkA.pure umA_refl _) fun _ => ?_
  unfold NonDet.when
  split
  · exact doMachineOp_umA (doFlush_umA _ _ _ _)
  · exact NdOkA.pure umA_refl _

theorem perfVsInv_umA (iv : VSpaceInvocation) : NdOkA UmA (performVspaceInvocation (Z := Unit) iv) := by
  unfold performVspaceInvocation
  cases iv with
  | vspaceNothing => exact NdOkA.pure umA_refl _
  | vspaceFlush t vs ve ps sp asd => exact performFlush_umA t vs ve ps sp asd

/-- **Every outcome of a flush invocation's perform keeps `underlyingMemory`**. -/
theorem flushPerf_umA {inv : Fl4ArchInvocation} (h : FlushInvA inv) :
    NdOkA UmA ((fl4ArchPerformInvocation (Z := Unit) inv).run) := by
  rcases inv with iv | iv | iv | iv | iv | iv
  all_goals try exact h.elim
  · cases iv with
    | invokeVSpace o =>
      show NdOkA UmA (NonDetE.liftE (ε := _) (archNoReturn (performVspaceInvocation (Z := Unit) o))).run
      exact NdOkA.liftE umA_refl umA_trans
        (NdOkA.bind umA_trans (perfVsInv_umA o) fun _ => NdOkA.pure umA_refl _)
    | invokePage p =>
      cases p with
      | pageFlush t vs ve ps sp asd =>
        show NdOkA UmA (NonDetE.liftE (ε := _) (performPageInvocation (Z := Unit) (.pageFlush t vs ve ps sp asd))).run
        exact NdOkA.liftE umA_refl umA_trans
          (NdOkA.bind umA_trans (performFlush_umA _ _ _ _ _ _) fun _ => NdOkA.pure umA_refl _)
      | _ => exact h.elim
    | _ => exact h.elim
  · cases iv with
    | flush o =>
      show NdOkA UmA (NonDetE.liftE (ε := _) (performExtVSpace (Z := Unit) (.flush o))).run
      exact NdOkA.liftE umA_refl umA_trans
        (NdOkA.bind umA_trans (perfVsInv_umA o) fun _ => NdOkA.pure umA_refl _)
    | _ => exact h.elim

/-! ## The decoders accept only flush invocations -/

theorem vsFlushFrame_okA (lab start finish : Data) (v : ObjRef) (asid : Asid) (fi : Option (VMPageSize × PTE)) :
    OkAllA (fun iv => ∃ o, iv = ArchInvocation.invokeVSpace o)
      (fl4VsFlushFrame (Z := Unit) lab start finish v asid fi) := by
  cases fi with
  | none => exact OkAllA.returnOk ⟨_, rfl⟩
  | some x =>
    obtain ⟨pg, pte⟩ := x
    unfold fl4VsFlushFrame
    dsimp only
    exact OkAllA.ite (OkAllA.throwE _) (OkAllA.ite (OkAllA.throwE _) (OkAllA.returnOk ⟨_, rfl⟩))

theorem frFlushFrame_okA (lab start finish : Data) (p : ObjRef) (pg : VMPageSize) (va : VSpaceRef) (v : ObjRef)
    (asid : Asid) (fi : Option (VMPageSize × PTE)) :
    OkAllA (fun iv => ∃ t x y z w u, iv = ArchInvocation.invokePage (.pageFlush t x y z w u))
      (fl4FrFlushFrame (Z := Unit) lab start finish p pg va v asid fi) := by
  cases fi with
  | none => exact OkAllA.throwE _
  | some x =>
    obtain ⟨sz, pte⟩ := x
    unfold fl4FrFlushFrame
    dsimp only
    exact OkAllA.ite (OkAllA.ite (OkAllA.throwE _) (OkAllA.returnOk ⟨_, _, _, _, _, _, rfl⟩)) (OkAllA.throwE _)

theorem decodeVsFl_okA (lab : Data) (args : List Data) (cte : CslotPtr) (p : ObjRef)
    (md : Option (Asid × VSpaceRef)) (exs : List (Cap × CslotPtr)) :
    OkAllA (fun iv => ∃ o, iv = ArchInvocation.invokeVSpace o)
      (decodeFl4VsInvFlush (Z := Unit) lab args cte (.pageTableCap p .vsRootPtT md) exs) := by
  unfold decodeFl4VsInvFlush
  dsimp only
  refine OkAllA.ite ?_ (OkAllA.throwE _)
  repeat' (first
    | exact vsFlushFrame_okA _ _ _ _ _ _
    | (refine OkAllA.bind fun _ => ?_)
    | (split))

theorem decodeFrFl_okA (lab : Data) (args : List Data) (cte : CslotPtr) (p : ObjRef) (R : CapRights)
    (sz : VMPageSize) (dev : Bool) (md : Option (Asid × VSpaceRef)) (exs : List (Cap × CslotPtr)) :
    OkAllA (fun iv => ∃ t x y z w u, iv = ArchInvocation.invokePage (.pageFlush t x y z w u))
      (decodeFl4FrInvFlush (Z := Unit) lab args cte (.frameCap p R sz dev md) exs) := by
  unfold decodeFl4FrInvFlush
  dsimp only
  refine OkAllA.ite ?_ (OkAllA.throwE _)
  repeat' (first
    | exact frFlushFrame_okA _ _ _ _ _ _ _ _ _
    | (refine OkAllA.bind fun _ => ?_)
    | (split))

theorem decodeExtFlAt_okA (k : ExtRootKind) (lab : Data) (args : List Data) (p : ObjRef) (sz : VMPageSize)
    (dev : Bool) (md : Option (Asid × VSpaceRef)) :
    OkAllA (fun iv => ∃ o, iv = ExtVSpaceInvocation.flush o)
      (decodeExtPageFlushAt (Z := Unit) k lab args p sz dev md) := by
  unfold decodeExtPageFlushAt
  repeat' (first
    | exact OkAllA.throwE _
    | exact OkAllA.returnOk ⟨_, rfl⟩
    | (refine OkAllA.bind fun _ => ?_)
    | (refine OkAllA.ite ?_ ?_)
    | (split))

theorem decodeS2Fl_okA (lab : Data) (args : List Data) (cap : Cap) :
    OkAllA (fun iv => ∃ o, iv = ExtVSpaceInvocation.flush o) (decodeS2Flush (Z := Unit) lab args cap) := by
  unfold decodeS2Flush
  repeat' (first
    | exact OkAllA.throwE _
    | exact OkAllA.returnOk ⟨_, rfl⟩
    | (refine OkAllA.bind fun _ => ?_)
    | (refine OkAllA.ite ?_ ?_)
    | (split))

theorem extFl_flushA {m : SEMonad Unit ExtVSpaceInvocation}
    (h : OkAllA (fun iv => ∃ o, iv = ExtVSpaceInvocation.flush o) m) :
    OkAllA FlushInvA (NonDetE.liftME Fl4ArchInvocation.extVSpace m) :=
  OkAllA.liftME h fun _ ⟨_, e⟩ => by rw [e]; trivial

/-- **The dispatcher on a VSpace root at a cache label accepts only flushes.** -/
theorem dec_vsFlush_okA (calling : Bool) (xSlot : CapRef) (cte : CslotPtr) (exs : List (Cap × CslotPtr))
    (args : List Data) (l : Fl4Label) (hf : isVSpaceFlushLabel (invocationType (specLabelWord l)) = true)
    (p : ObjRef) (md : Option (Asid × VSpaceRef)) :
    OkAllA FlushInvA (fl4ArchDecodeInvocation (Z := Unit) calling l args xSlot cte (.pageTableCap p .vsRootPtT md)
      exs) := by
  rw [dec_vsFlushA calling xSlot cte exs args l hf]
  exact OkAllA.liftME (decodeVsFl_okA _ _ _ _ _ _) fun _ ⟨_, e⟩ => by rw [e]; trivial

/-- **The dispatcher on a Stage-2 VSpace root accepts only flushes.** -/
theorem dec_s2Flush_okA (calling : Bool) (xSlot : CapRef) (cte : CslotPtr) (exs : List (Cap × CslotPtr))
    (args : List Data) (l : Fl4Label) (p : ObjRef) (d : Option Asid) :
    OkAllA FlushInvA (fl4ArchDecodeInvocation (Z := Unit) calling l args xSlot cte (.ext (.stage2VSpaceCap p d))
      exs) := by
  unfold fl4ArchDecodeInvocation
  exact extFl_flushA (decodeS2Fl_okA _ _ _)

/-- **The dispatcher on a frame cap at a page-flush label accepts only flushes.** -/
theorem dec_frFlush_okA (calling : Bool) (xSlot : CapRef) (cte : CslotPtr) (exs : List (Cap × CslotPtr))
    (args : List Data) (l : Fl4Label) (hf : isPageFlushLabel (invocationType (specLabelWord l)) = true)
    (hd : l ≠ .ext .armPageDeriveSubframe) (ht : l ≠ .ext .armPageTestAndClearAccessed) (e : Bool) (p : ObjRef)
    (R : CapRights) (sz : VMPageSize) (dev : Bool) (md : Option (Asid × VSpaceRef)) :
    OkAllA FlushInvA (fl4ArchDecodeInvocation (Z := Unit) calling l args xSlot cte (absFrameE e p R sz dev md)
      exs) := by
  cases e with
  | true =>
    rw [show absFrameE true p R sz dev md = .ext (.stage2FrameCap p R sz dev md) from rfl,
      dec_frFlS2A calling xSlot cte exs args l hf hd ht]
    exact extFl_flushA (decodeExtFlAt_okA _ _ _ _ _ _ _)
  | false =>
    rw [show absFrameE false p R sz dev md = .frameCap p R sz dev md from rfl]
    unfold fl4ArchDecodeInvocation
    dsimp only
    rw [if_neg hd, if_neg ht, if_pos hf]
    cases md <;> dsimp only <;> refine OkAllA.bind fun k => ?_ <;> cases k <;> dsimp only <;> first
      | exact OkAllA.liftME (decodeFrFl_okA _ _ _ _ _ _ _ _ _) fun _ ⟨_, _, _, _, _, _, e⟩ => by rw [e]; trivial
      | exact extFl_flushA (decodeExtFlAt_okA _ _ _ _ _ _ _)

/-! ## The record -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- `AR` at the fixed hardware roots `h`, at every second argument. -/
def snapA (AR : A → HwRootA → Prop) (h : HwRootA) : A → HwRootA → Prop := fun a _ => AR a h

theorem ArchKeepsA.snap {ar : machine.Arch A} (K : ArchKeepsA ar AR) (h : HwRootA) : ArchKeepsA ar (snapA AR h) :=
  { invPage := fun a _ x y ha => K.invPage a h x y ha
    invAsid := fun a _ x ha => K.invAsid a h x ha
    cacheOp := fun a _ o r s v n p ha => K.cacheOp a h o r s v n p ha
    invS2Page := fun a _ x y ha => K.invS2Page a h x y ha
    invS2Vmid := fun a _ x ha => K.invS2Vmid a h x ha
    invHiPage := fun a _ x ha => K.invHiPage a h x ha
    invHiVs := fun a _ x ha => K.invHiVs a h x ha
    hwAccessFlag := K.hwAccessFlag }

variable (st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n) in
/-- **One cache-maintenance invocation's result** (module docstring): an `Err` keeps the record and the spec throws
the related error; an accepted one is a flush invocation performed after the caller's restart, and the record holds. -/
def FlushPostA (ar : machine.Arch A) (nA : U64) (m : Fl4SpecA64.McState) (σ : Fl4SpecA64.State Unit)
    (D : Set (Except Fl4SpecA64.SyscallError Fl4ArchInvocation × Fl4SpecA64.State Unit) × Prop)
    (r : core.result.Result Unit error.Exc × S × A) : Prop :=
  match r.1 with
  | .Err e =>
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) r.2.1 r.2.2
        σ m ∧
      ∃ e', D = ({(.error e', σ)}, False) ∧ VsErrRelA e e'
  | .Ok () =>
    ∃ inv x σ' rv, (.ok inv, σ) ∈ D.1 ∧ ¬ D.2 ∧ σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (.ok rv, σ') ∈ ((fl4ArchPerformInvocation (Z := Unit) inv).run (stUpdA σ σ.curThread x .restart)).1 ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ' ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) r.2.1 r.2.2
        σ' m

variable {ar : machine.Arch A} {nA : U64}

set_option maxHeartbeats 1000000 in
/-- **A flush arm at record level** (module docstring), from its `JEntA` top at `snapA AR Z.hw`. -/
theorem JSyscallA.flushLiftA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    {f : Result (core.result.Result Unit error.Exc × S × A)}
    {D : Set (Except Fl4SpecA64.SyscallError Fl4ArchInvocation × Fl4SpecA64.State Unit) × Prop}
    (hfoot : FlushFootA st s f) (hshape : ∀ inv, (.ok inv, σ) ∈ D.1 → FlushInvA inv)
    (top : f ⦃ res => VsTopPostA (L := L) (snapA AR Z.hw) Z OS m σ D s a res ⦄) :
    f ⦃ r => FlushPostA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA m σ D r ⦄ := by
  obtain ⟨res, e, p⟩ := spec_existsA top
  rw [e, WP.spec_ok]
  obtain ⟨y, s', a'⟩ := res
  cases y with
  | Err er =>
    obtain ⟨rfl, rfl, h⟩ := p
    exact ⟨J.toJStage3A, h⟩
  | Ok u =>
    cases u
    obtain ⟨inv, ⟨hD, hnf⟩, σ1, hset', σ', rv, hperf, Z', -, -, hJ, -, -⟩ := p
    obtain ⟨x, hx, hst, hset, k⟩ := J.restartMachA hsl hcov hext
    have e1 : σ1 = stUpdA σ σ.curThread x .restart := by
      rw [hset] at hset'
      have := Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hset')
      exact ((Prod.mk.inj this).2).symm
    subst e1
    have hs' : s' = L.wr s (stA (L.curW s)) sched.TS_RESTART := by
      have h := hfoot _ e rfl
      rw [hst] at h
      exact (ok_inj_ff h).symm
    have har : AR a' Z.hw := hJ.1.ar
    obtain ⟨ms, hms, hum, hlt⟩ := (flushPerf_umA (hshape _ hD) _).2.2 _ hperf
    change σ' = { stUpdA σ σ.curThread x .restart with machineState := ms } at hms
    have J2 := k a' har ms hum
    have BK : Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ' := by
      rw [hms]; exact Sched.BodyKeepA.ofMach _ _ hlt
    rw [← hms, ← hs'] at J2
    exact ⟨inv, x, σ', rv, hD, hnf, hx, hset, hperf, BK, J2⟩

/-- **The VSpace-root flush** (labels 42..45). -/
theorem JSyscallA.vsFlushA (K : ArchKeepsA ar AR)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hcov : SlotCov st OS s (cslotAddrA cte))
    (ptr asid : U64) (mp : Bool) (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Pml4 ptr mp asid)
    (lbl length buf : U64) (hl : 42 ≤ lbl.val ∧ lbl.val ≤ 45) (block call cd fp : Bool)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    syscall.decode_invocation st ar s a lbl length (cslotAddrA cte) (.Pml4 ptr mp asid) block call cd fp buf extra
      ⦃ r => FlushPostA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA m σ
        ((fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf lbl.bv) (args.map UScalar.bv) xSlot cte
          (.pageTableCap (specPtr ptr) .vsRootPtT (mapDataA mp asid 0#u64)) exs).run σ) r ⦄ := by
  have hsl : cslotAddrA cte ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have J' := J.toJStage3A.arSwapA (AR' := snapA AR Z.hw) J.j.1.ar
  have RS := J'.rsSiteA hext hsl hcov J.actW J.running J.cur
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  refine J.flushLiftA hsl hcov hext ?_ ?_
    (decInv_vspace_jA (K.snap Z.hw) J'.toJEntA RS hTr cte hab ptr asid mp hcap lbl length buf block call cd fp call
      extra args hlen hargs xSlot exs)
  · rw [decode_vs_flushA ar lbl length _ ptr asid mp block call cd fp buf extra hl]
    exact fun r h => vsFlush_footA h
  · intro inv h
    have hf : isVSpaceFlushLabel (invocationType (specLabelWord (fl4LabelOf lbl.bv))) = true := by
      rw [fl4LabelOf_bvA]; exact vsFlush_inNA hl
    exact dec_vsFlush_okA _ _ _ _ _ _ hf _ _ σ inv σ h

/-- **The Stage-2 root flush** (every label; the others are `IllegalOperation`). -/
theorem JSyscallA.s2FlushA (K : ArchKeepsA ar AR)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hIpa : S2IpaE ar a)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hcov : SlotCov st OS s (cslotAddrA cte))
    (ptr asid va : U64) (mp : Bool) (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Ept ptr 0#u64 mp asid va)
    (lbl length buf : U64) (block call cd fp : Bool)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    syscall.decode_invocation st ar s a lbl length (cslotAddrA cte) (.Ept ptr 0#u64 mp asid va) block call cd fp buf
      extra
      ⦃ r => FlushPostA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA m σ
        ((fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf lbl.bv) (args.map UScalar.bv) xSlot cte
          (.ext (.stage2VSpaceCap (specPtr ptr) (asidDataA mp asid))) exs).run σ) r ⦄ := by
  have hsl : cslotAddrA cte ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have J' := J.toJStage3A.arSwapA (AR' := snapA AR Z.hw) J.j.1.ar
  have RS := J'.rsSiteA hext hsl hcov J.actW J.running J.cur
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  refine J.flushLiftA hsl hcov hext ?_ ?_
    (decInv_s2Vspace_jA (K.snap Z.hw) J'.toJEntA RS hTr hIpa cte hab ptr asid va mp hcap lbl length buf block call cd
      fp call extra args hlen hargs xSlot exs)
  · unfold syscall.decode_invocation
    simp only [cur_thread_ok, bind_ok]
    exact ept_decode_footA
  · exact fun inv h => dec_s2Flush_okA _ _ _ _ _ _ _ _ σ inv σ h

/-- **The frame flush** (labels 51..54, every frame cap). -/
theorem JSyscallA.frFlushA (K : ArchKeepsA ar AR)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hIpa : S2IpaE ar a)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hcov : SlotCov st OS s (cslotAddrA cte))
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp e : Bool)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp e asid va)
    (lbl length buf : U64) (hl : 51 ≤ lbl.val ∧ lbl.val ≤ 54) (block call cd fpb : Bool)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst)) :
    syscall.decode_invocation st ar s a lbl length (cslotAddrA cte) (.Frame fp sz rt dev mp e asid va) block call cd
        fpb buf extra
      ⦃ r => FlushPostA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA m σ
        ((fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf lbl.bv) (args.map UScalar.bv) xSlot cte
          (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) exs).run σ) r ⦄ := by
  have hsl : cslotAddrA cte ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have J' := J.toJStage3A.arSwapA (AR' := snapA AR Z.hw) J.j.1.ar
  have RS := J'.rsSiteA hext hsl hcov J.actW J.running J.cur
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have h49 : lbl ≠ fl4_abi.label.ARMPageMap := fun h => by
    have : fl4_abi.label.ARMPageMap.val = 49 := by simp [fl4_abi.label.ARMPageMap]
    rw [h, this] at hl; omega
  refine J.flushLiftA hsl hcov hext ?_ ?_
    (decInv_frame_jA (K.snap Z.hw) J'.toJEntA RS J.tabS1 J.tabExt J.toJStage3A.ksbAligned J.toJStage3A.offAsE hIpa
      hTr (fun y hy hn => J.j5.2.2 y hy hn) cte hab hsl fp rt asid va sz dev mp e hcap lbl length buf block call cd
      fpb call extra args hlen hargs x0 hx0 xSlot exs hex (Or.inl (by omega)) (fun h => absurd h h49))
  · rw [decInv_frameA, decode_frame_flA ar lbl length _ fp rt asid va sz dev mp e call buf extra hl]
    exact page_flush_footA
  · intro inv h
    obtain ⟨hfl, -, hd, ht⟩ := labNA_frFlA lbl.val hl.1 hl.2
    have hf : isPageFlushLabel (invocationType (specLabelWord (fl4LabelOf lbl.bv))) = true := by
      rw [fl4LabelOf_bvA, invType_specA]; exact hfl
    rw [← fl4LabelOf_bvA] at hd ht
    exact dec_frFlush_okA _ _ _ _ _ _ hf hd ht _ _ _ _ _ _ σ inv σ h

end

end

end Fl4ProofsA64.P3
