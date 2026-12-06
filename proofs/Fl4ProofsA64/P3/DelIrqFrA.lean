/-
P3 (AArch64, delete hooks, contract §64 item 1): **the IRQ-state twins of the scheduler-step frame lemmas**.

`SpecGlobA` / `SpecSchedA` / `UtCnStepA` carry `irqS` (the spec's `interrupt_states` kept), which the IRQ cleanup
`post_cap_deletion (IrqHandler i)` changes at index `i`. Scripted copies (`handoff/tools/gen_irqfr.py`) without that
field: `SpecGlobIA`, `UtCnStepIA` with the `utFrI_*` frame lemmas, `SpecSchedIA`, `SchedKeepMemIA` (no `irqW`) and
`JAtZAX.of_schedI`, which takes the IRQ relation at the new state as a hypothesis in place of `H.irqW` / `HS.irqS`.
No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SchedPresA
import Fl4ProofsA64.P3.UtFrA
import Fl4ProofsA64.P3.Stage3SchedWrTA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
open Fl4SpecA64 Fl4Spec

/-- **`SpecGlobA` without `irqS`** (`P3/FrameA`'s record, the IRQ states left free). -/
structure SpecGlobIA (σ σ' : Fl4SpecA64.State Unit) : Prop where
  cur : σ'.curThread = σ.curThread
  idle : σ'.idleThread = σ.idleThread
  csc : σ'.curSc = σ.curSc
  act : σ'.schedulerAction = σ.schedulerAction
  time : σ'.curTime = σ.curTime
  irqN : σ'.interruptIrqNode = σ.interruptIrqNode
  rq : σ'.readyQueues = σ.readyQueues
  rls : σ'.releaseQueue = σ.releaseQueue
  cons : σ'.consumedTime = σ.consumedTime
  repr : σ'.reprogramTimer = σ.reprogramTimer
  dom : σ'.curDomain = σ.curDomain
  domT : σ'.domainTime = σ.domainTime
  asid : σ'.archState.armAsidTable = σ.archState.armAsidTable


/-- **A spec step that changes at most CNodes**: globals, IRQ and ASID tables, user memory and every non-CNode object
kept. -/
structure UtCnStepIA (σ σ' : State Unit) : Prop extends SpecGlobIA σ σ' where
  kh : ∀ p, σ'.kheap p = σ.kheap p ∨
    ∃ r cs cs', σ.kheap p = some (.cnode r cs) ∧ σ'.kheap p = some (.cnode r cs')
  um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory


theorem UtCnStepIA.keep {σ σ' : State Unit} (H : UtCnStepIA σ σ') {p : ObjRef} {ko : KernelObject}
    (h : σ.kheap p = some ko) (hk : ∀ r cs, ko ≠ .cnode r cs) : σ'.kheap p = some ko := by
  rcases H.kh p with e | ⟨r, cs, cs', e1, -⟩
  · rw [e]; exact h
  · rw [h] at e1; exact absurd (Option.some.inj e1) (hk r cs)

theorem UtCnStepIA.back {σ σ' : State Unit} (H : UtCnStepIA σ σ') {p : ObjRef} {ko : KernelObject}
    (h : σ'.kheap p = some ko) (hk : ∀ r cs, ko ≠ .cnode r cs) : σ.kheap p = some ko := by
  rcases H.kh p with e | ⟨r, cs, cs', -, e2⟩
  · rw [← e]; exact h
  · rw [h] at e2; exact absurd (Option.some.inj e2) (hk r cs')

theorem UtCnStepIA.sched {σ σ' : State Unit} (H : UtCnStepIA σ σ') : SchedSameA σ σ' := by
  refine ⟨fun p ko hko => ?_, H.cur, H.idle, H.csc, H.rq, H.rls, H.time, H.cons⟩
  have hk : ∀ r cs, ko ≠ .cnode r cs := fun r cs e => by
    rcases hko with ⟨x, e'⟩ | ⟨y, k, e'⟩ <;> rw [e'] at e <;> cases e
  exact ⟨fun h => H.back h hk, fun h => H.keep h hk⟩

theorem UtCnStepIA.sstep {σ σ' : State Unit} (H : UtCnStepIA σ σ') : SStepA σ σ' := by
  refine ⟨⟨H.cur, H.csc, H.idle, H.time, H.cons, H.repr, H.dom, H.domT⟩, H.act, H.rq, H.rls, ?_, ?_, ?_, ?_, ?_⟩
  · intro p x n h; rw [h]; exact H.keep h (fun _ _ e => by cases e)
  · intro p x h; exact ⟨x, H.keep h (fun _ _ e => by cases e), rfl, rfl, rfl⟩
  · intro p x n h; rw [h]; exact H.back h (fun _ _ e => by cases e)
  · intro p y h; exact ⟨y, H.back h (fun _ _ e => by cases e)⟩
  · intro p y h; exact ⟨y, H.back h (fun _ _ e => by cases e), rfl⟩

theorem UtCnStepIA.noBlock {σ σ' : State Unit} (H : UtCnStepIA σ σ') : NoBlockESc σ σ' := by
  intro p x y hx hy
  have := (H.keep hx (fun _ _ e => by cases e)).symm.trans hy
  cases this
  exact Or.inl ⟨rfl, id⟩

/-! ## Spec-only fields -/
theorem utCnI_scCovA {C : Set U64} {m : McState} {σ σ' : State Unit} (h : ScCovA C m σ) (H : UtCnStepIA σ σ') :
    ScCovA C m σ' := fun p x n hk => h p x n (H.back hk (fun _ _ e => by cases e))


theorem utCnI_idleNoFaultA {m : McState} {σ σ' : State Unit} (h : IdleNoFaultA m σ) (H : UtCnStepIA σ σ') :
    IdleNoFaultA m σ' := fun c hc => by
  obtain ⟨x, hx, hf⟩ := h c hc
  exact ⟨x, H.keep hx (fun _ _ e => by cases e), hf⟩

theorem utCnI_sinvA {m : McState} {n : Nat} {σ σ' : State Unit} (h : SInvXA σ m n)
    (H : UtCnStepIA σ σ') (hI : SpecIrqA σ') : SInvXA σ' m n :=
  h.of_spec H.sched H.act hI


section fr
variable {Z : XSetsA} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {m : McState} {s s' : S} {σ σ' : State Unit}
  {W : U64 → Prop} (hw : WritesIn st s s' W) (hW : ∀ a, W a → ¬ UtRdA st Z N E Rp Bf m s σ a)
  (H : UtCnStepIA σ σ')
include hw hW H

theorem utFrI_schedSRA {κ : U64 → U64} (h : SchedSRA st Z m κ s σ) : SchedSRA st Z m κ s' σ' :=
  h.stable hw (fun a ha hr => hW a ha (Or.inl hr)) H.sstep H.noBlock

theorem utFrI_epA (h : EpStateRel Z.T E Rp Bf (L.mem s) σ) (hP : EPlaced Z.T E Rp Bf) :
    EpStateRel Z.T E Rp Bf (L.mem s') σ' := by
  refine h.frame hP (fun a ha hf => ut_rd_keepA hw hW ha (Or.inr (Or.inl hf)))
    ⟨fun p x hk => H.keep hk (fun _ _ e => by cases e),
      fun p x hk => ⟨x, H.keep hk (fun _ _ e => by cases e), rfl⟩,
      fun p x hk => ⟨x, H.keep hk (fun _ _ e => by cases e), rfl, rfl, rfl, rfl, rfl⟩, H.um⟩

theorem utFrI_ntfnA (h : NtfnStateRel N Z.T (L.mem s) σ) (hP : NPlaced Z.T N) :
    NtfnStateRel N Z.T (L.mem s') σ' := by
  refine h.frame hP (fun a ha hf => ut_rd_keepA hw hW ha (Or.inr (Or.inr (Or.inl hf))))
    ⟨fun p x hk => H.keep hk (fun _ _ e => by cases e),
      fun p x hk => ⟨x, H.keep hk (fun _ _ e => by cases e), rfl, rfl, rfl⟩⟩

theorem utFrI_replyA {C : Set U64} {scRef : U64 → ObjRef} {stack : U64 → List U64}
    (h : ReplyStackRelA (L.mem s) Rp C σ scRef stack) (hal : ∀ r ∈ Rp, Aligned (rNextA r) ∧ Aligned (rPrevA r)) :
    ReplyStackRelA (L.mem s') Rp C σ' scRef stack := by
  refine h.frame (fun r hr => ?_) (fun c _ x n hk => ⟨x, n, H.keep hk (fun _ _ e => by cases e), rfl⟩)
    (fun r _ x hk => ⟨x, H.back hk (fun _ _ e => by cases e), rfl⟩)
  have k : ∀ a, (a = rNextA r ∨ a = rPrevA r) → UtRdA st Z N E Rp Bf m s σ a :=
    fun a ha => Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, ha⟩)))
  exact ⟨ut_rd_keepA hw hW (hal r hr).1 (k _ (Or.inl rfl)), ut_rd_keepA hw hW (hal r hr).2 (k _ (Or.inr rfl))⟩

set_option linter.unusedSectionVars false in
/-- A TCB word of `UtRdA`'s last disjunct is kept. -/
theorem ut_rd_tcbIA {t a : U64} (ht : t ∈ Z.T) (hal : Aligned a)
    (ha : a = mcpA t ∨ a = yieldA t ∨ a = sbWordA t ∨ a = wa (sbWordA t) 8#u64 ∨ a = wa t 3512#u64 ∨
      a = wa t 3664#u64 ∨ a = flagsA t) : L.mem s' a = L.mem s a :=
  ut_rd_keepA hw hW hal (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, ha⟩))))

theorem ut_ibSameIA {t : U64} (ht : t ∈ Z.T) (h1 : Aligned (wa t 3512#u64)) (h2 : Aligned (sbWordA t))
    (h3 : Aligned (wa (sbWordA t) 8#u64)) : IbSame (L := L) s s' t :=
  ⟨ut_rd_tcbIA hw hW H ht h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    ut_rd_tcbIA hw hW H ht h2 (Or.inr (Or.inr (Or.inl rfl))),
    ut_rd_tcbIA hw hW H ht h3 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩

theorem utFrI_bufCoverA (h : BufCover st Z.T Bf s σ)
    (hal : ∀ t ∈ Z.T, Aligned (wa t 3512#u64) ∧ Aligned (sbWordA t) ∧ Aligned (wa (sbWordA t) 8#u64)) :
    BufCover st Z.T Bf s' σ' := by
  intro t ht x b sb w hx hb hl
  obtain ⟨h1, h2, h3⟩ := hal t ht
  rw [lookup_ipc_buffer_sameA (ut_ibSameIA hw hW H ht h1 h2 h3)] at hl
  exact h t ht x b sb w (H.back hx (fun _ _ e => by cases e)) hb hl

theorem utFrI_mcpA (h : McpRelA Z.T m (L.mem s) σ) (hal : ∀ t ∈ Z.T, Aligned (mcpA t) ∧ Aligned (flagsA t)) :
    McpRelA Z.T m (L.mem s') σ' := fun t ht => by
  obtain ⟨x, hx, he, hf⟩ := h t ht
  refine ⟨x, H.keep hx (fun _ _ e => by cases e), ?_, fun g => (hf g).keep ?_ rfl⟩
  · rw [ut_rd_tcbIA hw hW H ht (hal t ht).1 (Or.inl rfl)]; exact he
  · exact ut_rd_tcbIA hw hW H ht (hal t ht).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

theorem utFrI_yieldA {C : Set U64} (h : YieldRelA Z.T C m (L.mem s) σ) (hal : ∀ t ∈ Z.T, Aligned (yieldA t)) :
    YieldRelA Z.T C m (L.mem s') σ' := by
  have k : ∀ t ∈ Z.T, L.mem s' (yieldA t) = L.mem s (yieldA t) :=
    fun t ht => ut_rd_tcbIA hw hW H ht (hal t ht) (Or.inr (Or.inl rfl))
  refine ⟨fun t ht => ?_, fun t ht hnz => ?_, fun c hc y n hy p hp => ?_⟩
  · obtain ⟨x, hx, he⟩ := h.tcb t ht
    exact ⟨x, H.keep hx (fun _ _ e => by cases e), by rw [k t ht]; exact he⟩
  · rw [k t ht] at hnz ⊢
    obtain ⟨hc, y, n, hy, hf⟩ := h.toSc t ht hnz
    exact ⟨hc, y, n, H.keep hy (fun _ _ e => by cases e), hf⟩
  · obtain ⟨t, ht, e1, e2⟩ := h.frm c hc y n (H.back hy (fun _ _ e => by cases e)) p hp
    exact ⟨t, ht, e1, by rw [k t ht]; exact e2⟩


end fr

/-- **A scheduler spec step**: objects are kept, or are TCBs with the same cap slots and VCPU links, or are SCs,
notifications, endpoints or replies replaced by one of their kind; the IRQ state, ASID table, CDT and original-cap map
are kept. -/
structure SpecSchedIA (σ σ' : Fl4SpecA64.State Unit) : Prop where
  kh : ∀ p, σ'.kheap p = σ.kheap p ∨
    (∃ x x', σ.kheap p = some (.tcb x) ∧ σ'.kheap p = some (.tcb x') ∧ TcbSlotKeepA x x') ∨
    ∃ o o', σ.kheap p = some o ∧ σ'.kheap p = some o' ∧ FrameStepA o o'
  irqN : σ'.interruptIrqNode = σ.interruptIrqNode
  asid : σ'.archState.armAsidTable = σ.archState.armAsidTable
  /-- (record edit #7) The current VCPU is kept. -/
  vcur : σ'.archState.armCurrentVcpu = σ.archState.armCurrentVcpu
  cdt : σ'.cdt = σ.cdt
  orig : σ'.isOriginalCap = σ.isOriginalCap

namespace SpecSchedIA
variable {σ σ' : Fl4SpecA64.State Unit} (H : SpecSchedIA σ σ')
include H

theorem keep {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject} (h : σ.kheap p = some ko)
    (ht : ∀ x, ko ≠ .tcb x) (hs : ¬ FrameKindA ko) : σ'.kheap p = some ko := by
  rcases H.kh p with e | ⟨x, x', e1, -⟩ | ⟨o, o', e1, -, f⟩
  · rw [e]; exact h
  · rw [h] at e1; exact absurd (Option.some.inj e1) (ht x)
  · rw [h] at e1; cases e1; exact absurd f.kind hs

theorem back {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject} (h : σ'.kheap p = some ko)
    (ht : ∀ x, ko ≠ .tcb x) (hs : ¬ FrameKindA ko) : σ.kheap p = some ko := by
  rcases H.kh p with e | ⟨x, x', -, e2, -⟩ | ⟨o, o', -, e2, f⟩
  · rw [← e]; exact h
  · rw [h] at e2; exact absurd (Option.some.inj e2) (ht x')
  · rw [h] at e2; cases e2; exact absurd f.kind' hs

theorem tcb {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb} (h : σ.kheap p = some (.tcb x)) :
    ∃ x', σ'.kheap p = some (.tcb x') ∧ TcbSlotKeepA x x' := by
  rcases H.kh p with e | ⟨y, y', e1, e2, hy⟩ | ⟨o, o', e1, -, f⟩
  · exact ⟨x, by rw [e]; exact h, rfl, rfl, rfl⟩
  · rw [h] at e1
    obtain rfl : x = y := by injection e1 with e1; injection e1
    exact ⟨y', e2, hy⟩
  · rw [h] at e1; cases e1; exact absurd f.kind FrameKindA.tcb_not

theorem tcbBack {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb} (h : σ'.kheap p = some (.tcb x)) :
    ∃ y, σ.kheap p = some (.tcb y) := by
  rcases H.kh p with e | ⟨y, _, e1, -⟩ | ⟨o, o', -, e2, f⟩
  · exact ⟨x, by rw [← e]; exact h⟩
  · exact ⟨y, e1⟩
  · rw [h] at e2; cases e2; exact absurd f.kind' FrameKindA.tcb_not

/-- An object that is neither a TCB nor of a changeable kind is untouched. -/
theorem other {p : Fl4SpecA64.ObjRef} (ht : ∀ x, σ.kheap p ≠ some (.tcb x))
    (hs : ∀ o, FrameKindA o → σ.kheap p ≠ some o) : σ'.kheap p = σ.kheap p := by
  rcases H.kh p with e | ⟨x, x', e1, -⟩ | ⟨o, o', e1, -, f⟩
  · exact e
  · exact absurd e1 (ht x)
  · exact absurd e1 (hs o f.kind)

/-- A scheduler or IPC step keeps the cap every spec slot holds (CNodes are untouched; TCBs keep their slots). -/
theorem specCapAt (sl : Fl4SpecA64.CslotPtr) : specCapAtA σ' sl = specCapAtA σ sl := by
  unfold specCapAtA
  rcases H.kh sl.1 with e | ⟨x, x', e1, e2, k⟩ | ⟨o, o', e1, e2, f⟩
  · rw [e]
  · rw [e1, e2]
    show Fl4SpecA64.tcbCnodeMap x' sl.2 = Fl4SpecA64.tcbCnodeMap x sl.2
    rw [k.1]
  · rw [e1, e2]
    rcases f with ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> rfl

end SpecSchedIA

/-- **The memory a scheduler step keeps** among the words `JAtZAX` reads: the CSpace / TCB slots, the TCB VCPU
links, the VCPUs, the IRQ states and the VSpace and Stage-2 words. -/
structure SchedKeepMemIA (Z : XSetsA) (s s' : S) : Prop where
  ksb : L.ksb s' = L.ksb s
  cpu : L.cpu s' = L.cpu s
  slot : ∀ y, SlotWA Z.th y → ∀ w, (w = y ∨ w = wa y 8#u64 ∨ w = wa y 16#u64 ∨ w = wa y 24#u64) →
    L.mem s' w = L.mem s w
  tcbW : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) ∧ L.mem s' (runVcpuA t) = L.mem s (runVcpuA t)
  vcW : ∀ v ∈ Z.V, L.mem s' v = L.mem s v ∧ L.mem s' (wa v 24#u64) = L.mem s (wa v 24#u64)
  vs : ∀ w, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) w → L.mem s' w = L.mem s w
  ext : ∀ w, ExtFootE Z.X Z.Y Z.T2 w → L.mem s' w = L.mem s w

variable {A : Type} in
/-- **`JAtZAX` across a scheduler step**: the scheduler relations and the nodes' cursor typing come from the step's
post, the rest from `SchedKeepMemIA` and `SpecSchedIA`. The sibling of `JAtZAX.of_slot` (which needs agreement on all of
`FootNA`, including the words a scheduler step writes). -/
theorem JAtZAX.of_schedI {AR : A → HwRootA → Prop} {Z : XSetsA} {s s' : S} {a a' : A}
    {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} (J : JAtZAX (L := L) AR Z s a σ m)
    {Q : U64 → U64 → List U64} {R : U64 → List U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef}
    (H : SchedKeepMemIA (st := st) Z s s') (HS : SpecSchedIA σ σ') (har : AR a' Z.hw)
    (hirq : IrqRelA (L.mem s') (L.ksb s') σ')
    (hsch : SchedRelA (L := L) Z.T Z.C Z.Cs curOf curScOf s' σ' m)
    (hrest : SchedRestA (L := L) { Z with Q := Q, R := R, curOf := curOf, curScOf := curScOf } s' σ' m)
    (hidleT : ∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T)
    (hidleC : ∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_SC) ∈ Z.C)
    (hcurT : ∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.CUR_THREAD) ∈ Z.T)
    (hcscC : ∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.CUR_SC) ∈ Z.C) :
    JAtZAX (L := L) AR { Z with Q := Q, R := R, curOf := curOf, curScOf := curScOf } s' a' σ' m := by
  obtain ⟨J, V, X, Y⟩ := J
  have hcap : ∀ y, SlotWA Z.th y → capAtA (L.mem s') y = capAtA (L.mem s) y := fun y hy => by
    unfold capAtA
    rw [H.slot y hy _ (Or.inl rfl), H.slot y hy _ (Or.inr (Or.inl rfl))]
  have hst : StateRelA Z.th (L.mem s') σ' := by
    constructor
    · intro p r hp
      obtain ⟨cs, h1, h2, h3⟩ := J.st.cnode p r hp
      refine ⟨cs, HS.keep h1 (fun _ h => by cases h) (fun h => by rcases h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e), h2, fun idx hl => ?_⟩
      obtain ⟨ac, e, hr⟩ := h3 idx hl
      exact ⟨ac, e, by rw [hcap _ (Or.inr ⟨p, r, hp, idx, hl, rfl⟩)]; exact hr⟩
    · intro t ht
      obtain ⟨x, h1, h2⟩ := J.st.tcb t ht
      obtain ⟨x', e', hx⟩ := HS.tcb h1
      refine ⟨x', e', fun i hi => ?_⟩
      obtain ⟨ac, e, hr⟩ := h2 i hi
      refine ⟨ac, by rw [hx.1]; exact e, ?_⟩
      rw [hcap _ (Or.inl ⟨t, Or.inr ⟨ht, i, hi, rfl⟩⟩)]; exact hr
  have hcdt : CdtRelA st Z.th s' σ' Z.G :=
    CdtRelA.mkA (treeA_of_mem J.cdt.tree fun y hy =>
        ⟨H.slot y (Or.inl hy) _ (Or.inl rfl), H.slot y (Or.inl hy) _ (Or.inr (Or.inl rfl)),
          H.slot y (Or.inl hy) _ (Or.inr (Or.inr (Or.inl rfl))), H.slot y (Or.inl hy) _ (Or.inr (Or.inr (Or.inr rfl)))⟩)
      (by rw [HS.cdt]; exact J.cdt.cdt) (by rw [HS.cdt]; exact J.cdt.cdt_slot)
      (fun sl hs => by
        have e : revA (L.mem s') (cslotAddrA sl) = revA (L.mem s) (cslotAddrA sl) := by
          unfold revA
          rw [H.slot _ (absSlot_w hs) _ (Or.inr (Or.inr (Or.inr rfl)))]
        rw [HS.orig, e]; exact J.cdt.orig sl hs)
      J.cdt.par_slot (by unfold SpecPOA; rw [HS.cdt, HS.orig]; exact J.cdt.po)
  have J' : JAtZA (L := L) AR { Z with Q := Q, R := R, curOf := curOf, curScOf := curScOf } s' a' σ' m :=
    { st := hst
      cdt := hcdt
      sch := hsch
      ar := har
      place := by rw [H.ksb]; exact J.place
      irq := hirq
      rest := hrest
      thT := J.thT
      csN := J.csN
      idleT := hidleT
      idleC := hidleC
      curT := hcurT
      cscC := hcscC
      ksFit := by rw [H.ksb]; exact J.ksFit
      scOffD := J.scOffD
      cv := fun y hy => by rw [hcap y (Or.inl hy)]; exact J.cv y hy
      pml := fun y hy => by rw [hcap y (Or.inl hy)]; exact J.pml y hy
      vs := by
        refine (show VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s') (L.ksb s') σ from ?_).of_spec HS.asid fun p hp =>
          HS.other (fun x h => J.vs.not_tcb hp h) (fun o ho h => ?_)
        · rw [H.ksb]; exact J.vs.of_mem fun b hb => H.vs b hb
        · rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
          · obtain ⟨f, hk, -⟩ := J.vs.pool q hq; rw [hk] at h; cases h; rcases ho with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
          · obtain ⟨t, hk, -⟩ := J.vs.pt q hq; rw [hk] at h; cases h; rcases ho with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
          · obtain ⟨l1, hk, -⟩ := J.vs.high q hq; rw [hk] at h; cases h; rcases ho with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
      ext := by
        refine (J.ext.of_mem fun b hb => H.ext b hb).of_spec HS.asid fun q hq =>
          HS.other (fun x h => ?_) (fun o ho h => ?_)
        · rcases hq with hq | hq
          · obtain ⟨f, hk, -⟩ := J.vs.pool q hq; rw [hk] at h; cases h
          · exact J.ext.not_tcb hq x h
        rcases hq with hq | hq | hq
        · obtain ⟨f, hk, -⟩ := J.vs.pool q hq; rw [hk] at h; cases h; rcases ho with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
        · obtain ⟨es, hk, -⟩ := J.ext.s2root q hq; rw [hk] at h; cases h; rcases ho with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
        · obtain ⟨pt, hk, -⟩ := J.ext.s2pt q hq; rw [hk] at h; cases h; rcases ho with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
      vsu := J.vsuOf H.ksb (fun b hb => by
          rcases hb with hb | hb
          · exact H.ext b hb
          · exact H.vs b hb)
        ⟨HS.asid, fun p hp => HS.other (fun x h => J.vs.not_tcb (Or.inl ⟨p, hp, rfl⟩) h) (fun o ho h => by
          obtain ⟨f, hk, -⟩ := J.vs.pool p hp; rw [hk] at h; cases h
          rcases ho with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)⟩
        (PtClosedA.of_cap fun y hy => Or.inl (hcap y (Or.inl hy))) }
  have hsl : ∀ y, IsSlotA Z.th y → capAtA (L.mem s') y = capAtA (L.mem s) y := fun y hy => hcap y (Or.inl hy)
  refine ⟨J', ?_, ?_, ?_⟩
  · refine ⟨fun v hv => ?_, fun p x e => V.back p x (HS.back e (fun _ h => by cases h) (fun h => by rcases h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)),
      fun t ht => ?_, fun y hy p e => V.cap y hy p (by rw [← hsl y hy]; exact e)⟩
    · obtain ⟨x, e, h2⟩ := V.obj v hv
      rw [(H.vcW v hv).1, (H.vcW v hv).2]
      exact ⟨x, HS.keep e (fun _ h => by cases h) (fun h => by rcases h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e), h2⟩
    · obtain ⟨x, e, h1, h2⟩ := V.tcb t ht
      obtain ⟨x', e', hx⟩ := HS.tcb e
      rw [(H.tcbW t ht).1, (H.tcbW t ht).2]
      exact ⟨x', e', by rw [hx.2.1]; exact h1, by rw [hx.2.2]; exact h2⟩
  · refine ⟨fun r hr => ?_, fun p es e => X.back p es (HS.back e (fun _ h => by cases h) (fun h => by rcases h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)),
      fun y hy p l mp asid va e => X.cap y hy p l mp asid va (by rw [← hsl y hy]; exact e)⟩
    obtain ⟨es, e⟩ := X.obj r hr
    exact ⟨es, HS.keep e (fun _ h => by cases h) (fun h => by rcases h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)⟩
  · refine ⟨fun r hr => ?_, fun p l1 e => Y.back p l1 (HS.back e (fun _ h => by cases h) (fun h => by rcases h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)),
      fun y hy p mp asid e => Y.cap y hy p mp asid (by rw [← hsl y hy]; exact e)⟩
    obtain ⟨l1, e⟩ := Y.obj r hr
    exact ⟨l1, HS.keep e (fun _ h => by cases h) (fun h => by rcases h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)⟩

end

end

end Fl4ProofsA64.P3
