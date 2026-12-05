/-
P3 (AArch64, delete hooks, contract §78): **the spec's `fpu_release` at the record** (Thread finaliser, step 4b).
The concrete `fpu_release` writes no kernel word; the spec's `fpuRelease t` may run `switchLocalFpuOwner none`, which
changes `t`'s saved FPU state and `tcbCurFpu`, the machine's FPU bits and `armCurrentFpuOwner`. No relation of the
record reads any of these.

* `FpuStepA`: the spec-only step. `fpuRelease_memA`: `fpuRelease` has an outcome that is such a step.
* `JStage3TA.fpu_recA`: the record across it, at any arch state related to the same hardware root.

No premise.
-/
import Fl4ProofsA64.P3.DelThrSusA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

noncomputable section

/-- A TCB with its saved FPU state replaced and `tcbCurFpu` cleared. -/
def fpuTcbA (f : FpuState) (x : Fl4SpecA64.Tcb) : Fl4SpecA64.Tcb :=
  { x with tcbArch := { x.tcbArch with tcbContext := { x.tcbArch.tcbContext with userFpuState := f },
                                       tcbCurFpu := false } }

/-- **A spec step that changes only FPU data** (module docstring). -/
structure FpuStepA (σ σ' : State Unit) : Prop where
  eq : σ' = { σ with kheap := σ'.kheap, archState := σ'.archState, machineState := σ'.machineState }
  arch : σ'.archState = { σ.archState with armCurrentFpuOwner := σ'.archState.armCurrentFpuOwner }
  um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory
  time : σ'.machineState.timeState = σ.machineState.timeState
  last : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime
  kh : ∀ p, σ'.kheap p = σ.kheap p ∨
    ∃ x f, σ.kheap p = some (.tcb x) ∧ σ'.kheap p = some (.tcb (fpuTcbA f x))

namespace FpuStepA
variable {σ σ' : State Unit} (F : FpuStepA σ σ')
include F

theorem get {p : ObjRef} {o : KernelObject} (h : σ.kheap p = some o) (ht : ∀ x, o ≠ .tcb x) :
    σ'.kheap p = some o := by
  rcases F.kh p with e | ⟨x, f, e1, -⟩
  · rw [e]; exact h
  · rw [h] at e1; exact absurd (Option.some.inj e1) (ht x)

theorem back {p : ObjRef} {o : KernelObject} (h : σ'.kheap p = some o) (ht : ∀ x, o ≠ .tcb x) :
    σ.kheap p = some o := by
  rcases F.kh p with e | ⟨x, f, -, e2⟩
  · rw [← e]; exact h
  · rw [h] at e2; exact absurd (Option.some.inj e2) (ht _)

theorem tcb {p : ObjRef} {x : Fl4SpecA64.Tcb} (h : σ.kheap p = some (.tcb x)) :
    ∃ y, σ'.kheap p = some (.tcb y) ∧ (y = x ∨ ∃ f, y = fpuTcbA f x) := by
  rcases F.kh p with e | ⟨x', f, e1, e2⟩
  · exact ⟨x, by rw [e]; exact h, Or.inl rfl⟩
  · rw [h] at e1; cases e1; exact ⟨_, e2, Or.inr ⟨f, rfl⟩⟩

theorem tcbBack {p : ObjRef} {y : Fl4SpecA64.Tcb} (h : σ'.kheap p = some (.tcb y)) :
    ∃ x, σ.kheap p = some (.tcb x) ∧ (y = x ∨ ∃ f, y = fpuTcbA f x) := by
  rcases F.kh p with e | ⟨x, f, e1, e2⟩
  · exact ⟨y, by rw [← e]; exact h, Or.inl rfl⟩
  · rw [h] at e2; cases e2; exact ⟨x, e1, Or.inr ⟨f, rfl⟩⟩

theorem qkeep : QKeepA σ σ' := by
  refine ⟨fun p y h => ?_, fun _ x h => ⟨x, F.back h (fun _ e => by cases e), List.Sublist.refl _⟩,
    fun _ x h => ⟨x, F.back h (fun _ e => by cases e), List.Sublist.refl _⟩,
    fun _ y k h => ⟨y, k, F.back h (fun _ e => by cases e), fun r => ⟨r, id⟩⟩,
    fun _ y h => ⟨y, F.back h (fun _ e => by cases e), id⟩,
    ⟨congrArg (·.domainIndex) F.eq, congrArg (·.domainStartIndex) F.eq, congrArg (·.domainList) F.eq, (by rw [F.arch])⟩⟩
  obtain ⟨x, hx, e⟩ := F.tcbBack h
  rcases e with rfl | ⟨f, rfl⟩
  · exact ⟨_, hx, rfl⟩
  · exact ⟨x, hx, rfl⟩

theorem sched : SpecSchedA σ σ' where
  kh p := by
    rcases F.kh p with e | ⟨x, f, e1, e2⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨x, _, e1, e2, rfl, rfl, rfl⟩)
  irqS := by rw [F.eq]
  irqN := by rw [F.eq]
  asid := by rw [F.arch]
  vcur := by rw [F.arch]
  cdt := by rw [F.eq]
  orig := by rw [F.eq]

theorem ssz : SSzA σ σ' := fun _ y _ h => ⟨y, F.back h (fun _ e => by cases e)⟩

theorem sstep : Sched.SStepA σ σ' where
  fix := by constructor <;> rw [F.eq]
  act := by rw [F.eq]
  rq := by rw [F.eq]
  rel := by rw [F.eq]
  sc _ _ _ h := (F.get h (fun _ e => by cases e)).trans h.symm
  tcb _ x h := by
    obtain ⟨y, hy, e | ⟨f, e⟩⟩ := F.tcb h <;> subst y <;> exact ⟨_, hy, rfl, rfl, rfl⟩
  scBack _ _ _ h := (F.back h (fun _ e => by cases e)).trans h.symm
  tcbBack _ _ h := let ⟨x, hx, _⟩ := F.tcbBack h; ⟨x, hx⟩
  ntfnBack _ y h := ⟨y, F.back h (fun _ e => by cases e), rfl⟩

theorem noBlock : NoBlockESc σ σ' := fun p x y hx hy => by
  obtain ⟨y', hy', e⟩ := F.tcb hx
  rw [hy] at hy'; cases hy'
  rcases e with e | ⟨f, e⟩ <;> subst y <;> exact Or.inl ⟨rfl, id⟩

theorem irqA (h : SpecIrqA σ) : SpecIrqA σ' := by
  have enode : σ'.interruptIrqNode = σ.interruptIrqNode := by rw [F.eq]
  have hct : ∀ n p, capTableAt n p σ' ↔ capTableAt n p σ := fun n p => by
    unfold capTableAt
    rcases F.kh p with e | ⟨x, f, e1, e2⟩
    · rw [e]
    · simp [e1, e2]
  have cap : ∀ p o b c, σ'.kheap p = some o → capOf o b = some c →
      ∃ o0, σ.kheap p = some o0 ∧ capOf o0 b = some c := fun p o b c e hc => by
    rcases F.kh p with e' | ⟨x, f, e1, e2⟩
    · exact ⟨o, by rw [← e']; exact e, hc⟩
    · rw [e2] at e; cases e; exact ⟨_, e1, hc⟩
  obtain ⟨⟨⟨hinj, hcn⟩, hdom⟩, hsl, href⟩ := h
  refine ⟨⟨⟨by rw [enode]; exact hinj, fun irq hi => by rw [enode]; exact (hct _ _).2 (hcn irq hi)⟩,
    fun irq hi k hk => hdom irq hi k ((hct _ _).1 (by rw [enode] at hk; exact hk))⟩,
    fun irq hi o b c e hc => ?_, fun p o b c e hc => ?_⟩
  · obtain ⟨o0, e0, h0⟩ := cap _ o b c e hc
    exact hsl irq hi o0 b c (by rw [enode] at e0; exact e0) h0
  · obtain ⟨o0, e0, h0⟩ := cap p o b c e hc
    rw [enode]
    exact href p o0 b c e0 h0

end FpuStepA

private theorem mop_memA {α : Type} {mop : NonDet MachineState α} {τ : State Unit} {r : α} {ms' : MachineState}
    (h : (r, ms') ∈ (mop τ.machineState).1) :
    (r, { τ with machineState := ms' }) ∈ (doMachineOp (Z := Unit) mop τ).1 :=
  ⟨(τ.machineState, τ), rfl, ((r, ms'), τ), ⟨h, rfl⟩, ((), { τ with machineState := ms' }), rfl, rfl⟩

private theorem lift_memA (g : MachineRestMonad Unit) (ms : MachineState) :
    ∃ r, ((), { ms with machineStateRest := r }) ∈ (machineOpLift g ms).1 := by
  have ne : ((ignoreFailure g) ms.machineStateRest).1.Nonempty := by
    unfold ignoreFailure
    split
    · exact Set.singleton_nonempty _
    · exact Set.nonempty_iff_ne_empty.2 ‹_›
  obtain ⟨⟨u, r⟩, hr⟩ := ne
  exact ⟨r, (ms.machineStateRest, ms), rfl, (((), r), ms), ⟨hr, rfl⟩, ((), { ms with machineStateRest := r }), rfl, rfl⟩

private theorem setTcb_memA {σ : State Unit} {t : ObjRef} {x y : Fl4SpecA64.Tcb} (hk : σ.kheap t = some (.tcb x)) :
    ((), updKSc σ t (.tcb y)) ∈ (setObject (Z := Unit) t (.tcb y) σ).1 := by
  rw [setObject_eqSc (o' := .tcb y) hk rfl]; exact rfl

private theorem getTcb_memA {σ : State Unit} {t : ObjRef} {x : Fl4SpecA64.Tcb} (hk : σ.kheap t = some (.tcb x)) :
    (x, σ) ∈ (NonDet.getsThe (getTcb (Z := Unit) t) σ).1 := by
  rw [Notif.getTcb_eq hk]; exact rfl

/-- **The spec's `fpu_release` has an outcome that is an `FpuStepA`.** -/
theorem fpuRelease_memA {σ : State Unit} {t : ObjRef} {x : Fl4SpecA64.Tcb} (hk : σ.kheap t = some (.tcb x)) :
    ∃ σ', ((), σ') ∈ (fpuRelease (Z := Unit) t σ).1 ∧ FpuStepA σ σ' := by
  by_cases h : σ.archState.armCurrentFpuOwner = some t
  swap
  · refine ⟨σ, ?_, ⟨rfl, rfl, rfl, rfl, rfl, fun _ => Or.inl rfl⟩⟩
    refine ⟨(σ.archState.armCurrentFpuOwner, σ), rfl, ?_⟩
    show ((), σ) ∈ (NonDet.when (σ.archState.armCurrentFpuOwner = some t) (switchLocalFpuOwner none) σ).1
    unfold NonDet.when
    rw [if_neg h]
    exact rfl
  -- `enable_fpu`
  obtain ⟨r1, h1⟩ := lift_memA enableFpuImpl σ.machineState
  obtain ⟨ms1, e1⟩ : ∃ ms : MachineState, ms = { σ.machineState with machineStateRest := r1, fpuEnabled := true } :=
    ⟨_, rfl⟩
  have m1 : ((), ms1) ∈ (enableFpu σ.machineState).1 := by
    subst e1
    exact ⟨((), _), h1, rfl⟩
  have M1 := mop_memA (τ := σ) m1
  obtain ⟨σ1, s1⟩ : ∃ τ : State Unit, τ = { σ with machineState := ms1 } := ⟨_, rfl⟩
  rw [← s1] at M1
  -- `save_fpu_state`
  have en : ms1.fpuEnabled = true := by rw [e1]
  have rd : (ms1.fpuState, σ1) ∈ (doMachineOp (Z := Unit) readFpuState σ1).1 := by
    have e : σ1.machineState = ms1 := by rw [s1]
    have m : (ms1.fpuState, ms1) ∈ (readFpuState σ1.machineState).1 := by
      rw [e]; exact ⟨((), ms1), ⟨en, rfl⟩, rfl⟩
    have es : ({ σ1 with machineState := ms1 } : State Unit) = σ1 := by rw [s1]
    have := mop_memA (τ := σ1) m
    rwa [es] at this
  have k1 : σ1.kheap t = some (.tcb x) := by rw [s1]; exact hk
  obtain ⟨x2, ex2⟩ : ∃ y : Fl4SpecA64.Tcb, y =
      { x with tcbArch := archTcbContextSet ⟨ms1.fpuState, x.tcbArch.tcbContext.userRegs⟩ x.tcbArch } := ⟨_, rfl⟩
  obtain ⟨σ2, s2⟩ : ∃ τ : State Unit, τ = updKSc σ1 t (.tcb x2) := ⟨_, rfl⟩
  have us : ((), σ2) ∈ (asUser (Z := Unit) t (setFPUState ms1.fpuState) σ1).1 := by
    refine ⟨(x, σ1), getTcb_memA k1, (archTcbContextGet x.tcbArch, σ1), rfl,
      (((), ⟨ms1.fpuState, x.tcbArch.tcbContext.userRegs⟩), σ1), ⟨rfl, rfl⟩, (x2, σ1), ?_, ((), σ2), ?_, rfl⟩
    · rw [ex2]; exact rfl
    · rw [s2]; exact setTcb_memA k1
  have sv : ((), σ2) ∈ (saveFpuState (Z := Unit) t σ1).1 := ⟨(ms1.fpuState, σ1), rd, us⟩
  -- `disable_fpu`
  obtain ⟨r3, h3⟩ := lift_memA disableFpuImpl σ2.machineState
  obtain ⟨ms3, e3⟩ : ∃ ms : MachineState, ms = { σ2.machineState with machineStateRest := r3, fpuEnabled := false } :=
    ⟨_, rfl⟩
  have m3 : ((), ms3) ∈ (disableFpu σ2.machineState).1 := by
    subst e3
    exact ⟨((), _), h3, rfl⟩
  have M3 := mop_memA (τ := σ2) m3
  obtain ⟨σ3, s3⟩ : ∃ τ : State Unit, τ = { σ2 with machineState := ms3 } := ⟨_, rfl⟩
  rw [← s3] at M3
  -- `set_arm_current_fpu_owner none`
  have own : σ3.archState.armCurrentFpuOwner = some t := by rw [s3, s2, s1]; exact h
  have k3 : σ3.kheap t = some (.tcb x2) := by rw [s3, s2]; simp [updKSc]
  obtain ⟨x4, ex4⟩ : ∃ y : Fl4SpecA64.Tcb, y = { x2 with tcbArch := { x2.tcbArch with tcbCurFpu := false } } :=
    ⟨_, rfl⟩
  obtain ⟨σ4, s4⟩ : ∃ τ : State Unit, τ = updKSc σ3 t (.tcb x4) := ⟨_, rfl⟩
  have at4 : ((), σ4) ∈ (archThreadSet (Z := Unit) (fun a => { a with tcbCurFpu := false }) t σ3).1 := by
    refine ⟨(x2, σ3), getTcb_memA k3, ?_⟩
    rw [s4, ex4]; exact setTcb_memA k3
  obtain ⟨σ5, s5⟩ : ∃ τ : State Unit, τ = { σ4 with archState := { σ4.archState with armCurrentFpuOwner := none } } :=
    ⟨_, rfl⟩
  have sa : ((), σ5) ∈ (setArmCurrentFpuOwner (Z := Unit) none σ3).1 := by
    refine ⟨(some t, σ3), by rw [← own]; exact rfl, ((), σ4), at4, ((), σ5), by rw [s5]; exact rfl, rfl⟩
  have sw : ((), σ5) ∈ (switchLocalFpuOwner (Z := Unit) none σ).1 :=
    ⟨(some t, σ), by rw [← h]; exact rfl, ((), σ1), M1, ((), σ2), sv, ((), σ3), M3, sa⟩
  refine ⟨σ5, ?_, ?_⟩
  · refine ⟨(σ.archState.armCurrentFpuOwner, σ), rfl, ?_⟩
    show ((), σ5) ∈ (NonDet.when (σ.archState.armCurrentFpuOwner = some t) (switchLocalFpuOwner none) σ).1
    unfold NonDet.when
    rw [if_pos h]
    exact sw
  have ek : σ5.kheap = Function.update σ.kheap t (some (.tcb (fpuTcbA ms1.fpuState x))) := by
    have ex : x4 = fpuTcbA ms1.fpuState x := by rw [ex4, ex2]; rfl
    rw [s5, s4, ← ex, s3, s2, s1]
    simp [updKSc]
  have em : σ5.machineState = ms3 := by rw [s5, s4, s3]; rfl
  have m2 : σ2.machineState = ms1 := by rw [s2, s1]; rfl
  refine ⟨by rw [s5, s4, s3, s2, s1]; rfl, by rw [s5, s4, s3, s2, s1]; rfl, by rw [em, e3, m2, e1],
    by rw [em, e3, m2, e1], by rw [em, e3, m2, e1], fun p => ?_⟩
  rw [ek]
  by_cases e : p = t
  · subst e
    exact Or.inr ⟨x, _, hk, Function.update_self ..⟩
  · exact Or.inl (Function.update_of_ne e ..)

variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ σ' : State Unit} {m : McState}

/-- **The record across an `FpuStepA`**, at any arch state related to the same hardware root (module docstring). -/
theorem JStage3TA.fpu_recA [J7PpA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (F : FpuStepA σ σ') {a' : A} (har : AR a' Z.hw) (j7 : J7 Z H OS s σ' m) :
    JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a' σ' m := by
  have HS := F.sched
  have ntcb : ∀ {p : ObjRef} {o : KernelObject}, σ.kheap p = some o → (∀ x, o ≠ .tcb x) → σ'.kheap p = some o :=
    fun h ht => F.get h ht
  have eidle : σ'.idleThread = σ.idleThread := by rw [F.eq]
  have ecur : σ'.curThread = σ.curThread := by rw [F.eq]
  have ecsc : σ'.curSc = σ.curSc := by rw [F.eq]
  have eact : σ'.schedulerAction = σ.schedulerAction := by rw [F.eq]
  have erq : σ'.readyQueues = σ.readyQueues := by rw [F.eq]
  have erl : σ'.releaseQueue = σ.releaseQueue := by rw [F.eq]
  have enode : σ'.interruptIrqNode = σ.interruptIrqNode := by rw [F.eq]
  have sr : SchedSRA st Z m κ s σ' :=
    J.sr.stable (W := fun _ => False) (WritesIn.refl _ _) (fun _ h => h.elim) F.sstep F.noBlock
  have scCov : ScCovA Z.C m σ' := fun p x k h => J.scCov p x k (F.back h (fun _ e => by cases e))
  have bufAl : UtBufAlA Z.T σ' := fun t ht y hy => by
    obtain ⟨x, hx, e | ⟨f, e⟩⟩ := F.tcbBack hy <;> subst y <;> exact J.bufAl t ht x hx
  have ep : EpStateRel Z.T E Rp Bf (L.mem s) σ' := by
    refine ⟨fun e he => ?_, fun r hr => ?_, fun t ht => ?_, fun bp hb k hk => by rw [F.um]; exact J.ep.buf bp hb k hk⟩
    · obtain ⟨x, hx, h⟩ := J.ep.ep e he
      exact ⟨x, ntcb hx (fun _ e => by cases e), h⟩
    · obtain ⟨x, hx, h⟩ := J.ep.reply r hr
      exact ⟨x, ntcb hx (fun _ e => by cases e), h⟩
    · obtain ⟨x, hx, h⟩ := J.ep.tcb t ht
      obtain ⟨y, hy, e | ⟨f, e⟩⟩ := F.tcb hx <;> subst e
      · exact ⟨_, hy, h⟩
      · exact ⟨_, hy, ⟨h.st, h.blk, h.send, h.recv, h.reply, h.regs, h.prio, h.fault0, h.faultT, h.bound, h.faultR⟩⟩
  have ntfn : NtfnStateRel N Z.T (L.mem s) σ' := by
    refine ⟨fun p hp => ?_, fun t ht => ?_⟩
    · obtain ⟨x, hx, h⟩ := J.ntfn.ntfn p hp
      exact ⟨x, ntcb hx (fun _ e => by cases e), h⟩
    · obtain ⟨x, hx, h⟩ := J.ntfn.tcb t ht
      obtain ⟨y, hy, e | ⟨f, e⟩⟩ := F.tcb hx <;> subst e
      · exact ⟨_, hy, h⟩
      · exact ⟨_, hy, ⟨h.st, h.blk, h.badge, h.prio⟩⟩
  have reply : ReplyStackRelA (L.mem s) Rp Z.C σ' (scNameA m) stack :=
    { stackRel := fun c hc => by
        obtain ⟨⟨x, k, hx, e⟩, h⟩ := J.reply.stackRel c hc
        exact ⟨⟨x, k, ntcb hx (fun _ e => by cases e), e⟩, h⟩
      unique := J.reply.unique
      owner := fun r hr x hx p => J.reply.owner r hr x (F.back hx (fun _ e => by cases e)) p
      detached := J.reply.detached }
  have buf : BufCover st Z.T Bf s σ' := fun t ht y b sb w hy hb hw => by
    obtain ⟨x, hx, e | ⟨f, e⟩⟩ := F.tcbBack hy <;> subst y <;> exact J.bufCover t ht x b sb w hx hb hw
  have idle : IdleNoFaultA m σ' := fun c hc => by
    obtain ⟨x, hx, h⟩ := J.idleNoFault c hc
    obtain ⟨y, hy, e | ⟨f, e⟩⟩ := F.tcb hx <;> subst y <;> exact ⟨_, hy, h⟩
  have mcp : McpRelA Z.T m (L.mem s) σ' := fun t ht => by
    obtain ⟨x, hx, h, hf⟩ := J.mcp t ht
    obtain ⟨y, hy, e | ⟨f, e⟩⟩ := F.tcb hx <;> subst y <;> exact ⟨_, hy, h, hf⟩
  have yr : YieldRelA Z.T Z.C m (L.mem s) σ' := by
    refine ⟨fun t ht => ?_, fun t ht hne => ?_, fun c hc y k hy p hp =>
      J.yieldRel.frm c hc y k (F.back hy (fun _ e => by cases e)) p hp⟩
    · obtain ⟨x, hx, h⟩ := J.yieldRel.tcb t ht
      obtain ⟨y, hy, e | ⟨f, e⟩⟩ := F.tcb hx <;> subst y <;> exact ⟨_, hy, h⟩
    · obtain ⟨hC, y, k, hy, h⟩ := J.yieldRel.toSc t ht hne
      exact ⟨hC, y, k, ntcb hy (fun _ e => by cases e), h⟩
  have tcbS : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧ y.tcbState = x.tcbState ∧
      y.tcbSchedContext = x.tcbSchedContext := fun p x hx => by
    obtain ⟨y, hy, e | ⟨f, e⟩⟩ := F.tcb hx <;> subst y <;> exact ⟨_, hy, rfl, rfl⟩
  have tcbB : ∀ p y, σ'.kheap p = some (.tcb y) → ∃ x, σ.kheap p = some (.tcb x) ∧ y.tcbState = x.tcbState :=
    fun p y hy => by obtain ⟨x, hx, e | ⟨f, e⟩⟩ := F.tcbBack hy <;> subst y <;> exact ⟨_, hx, rfl⟩
  have CF := CurFactsA.back (σ := σ) (σ' := σ') ⟨J.sinv.zc, J.sinv.rlsRun, J.sinv.curScReady⟩
    (fun t ht => by rw [erl] at ht; exact ht) (by rw [F.eq]) ecsc (by rw [F.eq])
    (fun p y hy => by obtain ⟨x, hx, e | ⟨f, e⟩⟩ := F.tcbBack hy <;> subst y <;> exact ⟨x, hx, rfl⟩)
    (fun p x hx _ => by
      obtain ⟨y, hy, e, -⟩ := tcbS p x hx
      exact ⟨y, hy, fun r => by rw [e]; exact r⟩)
    (fun y k hy => ⟨y, F.back hy (fun _ e => by cases e), fun a => ⟨a, id⟩⟩)
  have sinv : SInvXA σ' m n :=
    { mc := J.sinv.mc
      view := by unfold McView; rw [eidle]; exact J.sinv.view
      curTcb := by
        obtain ⟨x, hx⟩ := J.sinv.curTcb
        obtain ⟨y, hy, -⟩ := tcbS _ x hx
        exact ⟨y, by rw [ecur]; exact hy⟩
      idleTcb := by
        obtain ⟨x, hx, h⟩ := J.sinv.idleTcb
        obtain ⟨y, hy, e, -⟩ := tcbS _ x hx
        exact ⟨y, by rw [eidle]; exact hy, e.trans h⟩
      onlyIdle := fun t y hy h => by
        obtain ⟨x, hx, e⟩ := tcbB t y hy
        exact J.sinv.onlyIdle t x hx (e ▸ h)
      idleSc := by
        obtain ⟨x, y, k, hx, h1, h2, h3⟩ := J.sinv.idleSc
        obtain ⟨x', hx', -, e⟩ := tcbS _ x hx
        exact ⟨x', y, k, by rw [eidle]; exact hx', e.trans h1, ntcb h2 (fun _ e => by cases e), by rw [eidle]; exact h3⟩
      curSc := by
        obtain ⟨y, k, hy⟩ := J.sinv.curSc
        exact ⟨y, k, by rw [ecsc]; exact ntcb hy (fun _ e => by cases e)⟩
      ctQ := fun ha => by rw [ecur, erq]; exact J.sinv.ctQ (eact.symm.trans ha)
      idleQ := by rw [erq]; exact J.sinv.idleQ
      rq := fun d p t ht => by
        rw [erq] at ht
        obtain ⟨x, hx, h⟩ := J.sinv.rq d p t ht
        obtain ⟨y, hy, e, -⟩ := tcbS _ x hx
        exact ⟨y, hy, by rw [e]; exact h⟩
      rls := fun t ht => by
        rw [erl] at ht
        obtain ⟨x, hx⟩ := J.sinv.rls t ht
        obtain ⟨y, hy, -⟩ := tcbS _ x hx
        exact ⟨y, hy⟩
      rpos := fun p y k hy => J.sinv.rpos p y k (F.back hy (fun _ e => by cases e))
      zc := CF.1
      rlsRun := CF.2.1
      curScReady := CF.2.2
      faultSt := fun p y hy fl => by
        obtain ⟨x, hx, e | ⟨f, e⟩⟩ := F.tcbBack hy <;> subst y <;> exact J.sinv.faultSt p x hx fl
      irqN := F.irqA J.sinv.irqN }
  have idleVt : ∀ c < n, vtCapA σ' (m.idleThreadOf c) = some .nullCap ∧ vcpuOfA σ' (m.idleThreadOf c) = none := by
    intro c hc
    obtain ⟨x, hx, -⟩ := J.sidle.f3 c hc
    obtain ⟨y, hy, e | ⟨f, e⟩⟩ := F.tcb hx <;> subst y <;>
      exact idleVtKeepA hx hy rfl rfl (J.sidle.idleSlot c hc) (J.sidle.idleBound c hc)
  have sidle : SIdleA σ' m n :=
    { f3 := fun c hc => by
        obtain ⟨x, hx, h⟩ := J.sidle.f3 c hc
        obtain ⟨y, hy, e, -⟩ := tcbS _ x hx
        exact ⟨y, hy, e.trans h⟩
      f4 := fun y k hy => J.sidle.f4 y k (F.back hy (fun _ e => by cases e))
      f5 := fun p y k hy h => J.sidle.f5 p y k (F.back hy (fun _ e => by cases e)) (by rw [← eidle]; exact h)
      f6 := J.sidle.f6.of_eq HS.specCapAt
      f7 := fun y k hy => by
        rw [show σ'.curTime = σ.curTime by rw [F.eq]]
        exact J.sidle.f7 y k (F.back hy (fun _ e => by cases e))
      idleSlot := fun c hc => (idleVt c hc).1
      idleBound := fun c hc => (idleVt c hc).2 }
  have sact : SActA σ' :=
    { f1 := fun u hu => by rw [ecur, eidle]; exact J.sact.f1 u (eact ▸ hu)
      f2 := by
        obtain ⟨x, hx, h⟩ := J.sact.f2
        obtain ⟨y, hy, e, -⟩ := tcbS _ x hx
        exact ⟨y, by rw [ecur]; exact hy, by rw [e]; exact h⟩ }
  have blkQ : BlkQueuedA Z.T E N (L.mem s) σ' := by
    refine ⟨fun t ht y hy e he => ?_, fun t ht y hy p hp => ?_⟩
    · obtain ⟨x, hx, es⟩ := tcbB _ y hy
      obtain ⟨h1, z, h2, h3⟩ := J.blkQ.ep t ht x hx e (es ▸ he)
      exact ⟨h1, z, ntcb h2 (fun _ e => by cases e), h3⟩
    · obtain ⟨x, hx, es⟩ := tcbB _ y hy
      obtain ⟨h1, z, q, h2, h3⟩ := J.blkQ.ntfn t ht x hx p (es ▸ hp)
      exact ⟨h1, z, q, ntcb h2 (fun _ e => by cases e), h3⟩
  exact JStage3TA.of_schedWrSN J (stack' := stack) (fun _ _ h => h) (Ac' := Ac) (Q := Z.Q) (Rl := Z.R)
    (curOf := Z.curOf) (curScOf := Z.curScOf) (s' := s) (a' := a') (σ' := σ') (WritesIn.refl _ _) HS F.ssz F.qkeep F.um har
    (fun _ _ => rfl) bufAl J.ent J.sq J.poolOff sr scCov ep ntfn reply buf idle mcp yr sinv sidle J.runVcpu J.vr
    (fun u => by rw [eact]; exact J.noSwitch u) sact (blkQ := blkQ) J.j5 j7

end

end Fl4ProofsA64.P3
