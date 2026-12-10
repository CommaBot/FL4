/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C0: the truncation `State DetExt` → `State Unit`** (port of `ConfTruncSim`'s base).
`truncX` forgets the deterministic extension. `xtr_TS m m'` says every outcome of the `DetExt` computation `m` from `s` is, truncated, an
outcome of the `Unit` computation `m'` from `truncX s`; `xtr_TSE` is the same for the preemption monad. Closed under the monad's operations,
with the object, cap, machine, extension and thread-state leaves. `PasRefined`, `capsOfState`, `tcbOf` carry over. Sims of the larger
operations (delete, finalise, decode) belong to the lines that use them. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.AcCsMon

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- Forget the deterministic extension. -/
def truncX (s : State DetExt) : State Unit := State.mk s.toAbstractState ()

/-- Simulation with a result relation. -/
def xtr_TSR {α β : Type} (R : α → β → Prop) (m : NonDet (State DetExt) α) (m' : NonDet (State Unit) β) : Prop :=
  ∀ s a t, (a, t) ∈ (m s).1 → ∃ b, R a b ∧ (b, truncX t) ∈ (m' (truncX s)).1

/-- Simulation with equal results. -/
abbrev xtr_TS {α : Type} (m : NonDet (State DetExt) α) (m' : NonDet (State Unit) α) : Prop := xtr_TSR Eq m m'

theorem xtr_pure {α : Type} (a : α) : xtr_TS (NonDet.pure a : NonDet (State DetExt) α) (NonDet.pure a) := by
  intro s x t hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hx)
  exact ⟨_, rfl, Set.mem_singleton _⟩

theorem xtr_TSR.bind {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {m : NonDet (State DetExt) α} {m' : NonDet (State Unit) β}
    {f : α → NonDet (State DetExt) γ} {f' : β → NonDet (State Unit) δ} (hm : xtr_TSR R m m') (hf : ∀ a b, R a b → xtr_TSR Q (f a) (f' b)) :
    xtr_TSR Q (m >>= f) (m' >>= f') := by
  intro s c t h
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := h
  obtain ⟨b, hR, hb⟩ := hm s a s1 h1
  obtain ⟨d, hQ, hd⟩ := hf a b hR s1 c t h2
  exact ⟨d, hQ, ⟨(b, truncX s1), hb, hd⟩⟩

theorem xtr_bind {α β : Type} {m : NonDet (State DetExt) α} {m' : NonDet (State Unit) α} {f : α → NonDet (State DetExt) β}
    {f' : α → NonDet (State Unit) β} (hm : xtr_TS m m') (hf : ∀ a, xtr_TS (f a) (f' a)) : xtr_TS (m >>= f) (m' >>= f') :=
  xtr_TSR.bind hm fun a b h => by subst h; exact hf a

theorem xtr_assert (P : Prop) : xtr_TS (NonDet.assert P : NonDet (State DetExt) Unit) (NonDet.assert P) := by
  intro s a t h
  obtain ⟨hp, he⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨(), rfl, ⟨hp, rfl⟩⟩

theorem xtr_fail {α : Type} : xtr_TS (NonDet.fail : NonDet (State DetExt) α) NonDet.fail := fun _ _ _ h => h.elim

theorem xtr_assertOpt {α : Type} (o : Option α) : xtr_TS (NonDet.assertOpt o : NonDet (State DetExt) α) (NonDet.assertOpt o) := by
  cases o with
  | none => exact xtr_fail
  | some a => exact xtr_pure a

theorem xtr_gets {α : Type} {f : State DetExt → α} {g : State Unit → α} (h : ∀ s, g (truncX s) = f s) :
    xtr_TS (NonDet.gets f) (NonDet.gets g) := by
  intro s a t hx
  obtain ⟨ha, ht⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hx)
  refine ⟨g (truncX s), by rw [ha]; exact (h s).symm, ?_⟩
  rw [ht]; exact Set.mem_singleton _

theorem xtr_modify {f : State DetExt → State DetExt} {g : State Unit → State Unit} (h : ∀ s, truncX (f s) = g (truncX s)) :
    xtr_TS (NonDet.modify f) (NonDet.modify g) := by
  intro s a t hx
  obtain ⟨ha, ht⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hx)
  exact ⟨(), ha, by rw [ht, h s]; exact Set.mem_singleton _⟩

theorem xtr_selectF {α : Type} (S : Set α × Prop) : xtr_TS (NonDet.selectF S : NonDet (State DetExt) α) (NonDet.selectF S) := by
  intro s a t hx
  obtain ⟨h1, rfl⟩ := hx
  exact ⟨a, rfl, ⟨h1, rfl⟩⟩

theorem xtr_when (P : Prop) [Decidable P] {m : NonDet (State DetExt) Unit} {m' : NonDet (State Unit) Unit} (h : xtr_TS m m') :
    xtr_TS (NonDet.when P m) (NonDet.when P m') := by
  unfold NonDet.when
  split
  · exact h
  · exact xtr_pure ()

theorem xtr_getsThe {α : Type} {f : State DetExt → Option α} {g : State Unit → Option α} (h : ∀ s, g (truncX s) = f s) :
    xtr_TS (NonDet.getsThe f) (NonDet.getsThe g) := by
  intro s a t hx
  unfold NonDet.getsThe at hx ⊢
  rw [h s]
  exact (xtr_assertOpt (f s) s a t hx).imp fun b hb => ⟨hb.1, by simpa [truncX] using hb.2⟩

/-! ### Leaves -/

theorem xtr_getPut {f : State DetExt → State DetExt} {g : State Unit → State Unit} (h : ∀ s, truncX (f s) = g (truncX s)) :
    xtr_TS (NonDet.get >>= fun s => NonDet.put (f s)) (NonDet.get >>= fun s => NonDet.put (g s)) := by
  intro s a t hx
  obtain ⟨⟨s0, s1⟩, h1, h2⟩ := hx
  obtain ⟨hs0, hs1⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h1)
  obtain ⟨ha, ht⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h2)
  exact ⟨(), ha, ⟨(truncX s, truncX s), Set.mem_singleton _, by rw [ht, hs0, h s]; exact Set.mem_singleton _⟩⟩

theorem xtr_getObject (p : ObjRef) : xtr_TS (getObject p : SMonad DetExt KernelObject) (getObject p) := by
  unfold getObject; exact xtr_getsThe fun _ => rfl

theorem xtr_setObject (p : ObjRef) (o : KernelObject) : xtr_TS (setObject p o : SMonad DetExt Unit) (setObject p o) := by
  unfold setObject
  exact xtr_bind (xtr_getObject p) fun _ => xtr_bind (xtr_assert _) fun _ => xtr_getPut fun _ => rfl

theorem xtr_getCap (ptr : CslotPtr) : xtr_TS (getCap ptr : SMonad DetExt Cap) (getCap ptr) := by
  obtain ⟨o, c⟩ := ptr
  unfold getCap
  dsimp only
  refine xtr_bind (xtr_getObject o) fun obj => ?_
  cases obj <;> dsimp only <;>
    repeat' first | exact xtr_fail | exact xtr_pure _ | exact xtr_assert _ | exact xtr_assertOpt _ | refine xtr_bind ?_ fun _ => ?_ | split

theorem xtr_setCap (cap : Cap) (ptr : CslotPtr) : xtr_TS (setCap cap ptr : SMonad DetExt Unit) (setCap cap ptr) := by
  obtain ⟨o, c⟩ := ptr
  unfold setCap
  dsimp only
  refine xtr_bind (xtr_getObject o) fun obj => ?_
  cases obj <;> dsimp only <;>
    repeat' first | exact xtr_fail | exact xtr_pure _ | exact xtr_setObject _ _ | refine xtr_bind ?_ fun _ => ?_ | split

theorem xtr_setCdt (t : Cdt) : xtr_TS (setCdt t : SMonad DetExt Unit) (setCdt t) := by
  unfold setCdt; exact xtr_getPut fun _ => rfl

theorem xtr_setOriginal (slot : CslotPtr) (v : Bool) : xtr_TS (setOriginal slot v : SMonad DetExt Unit) (setOriginal slot v) := by
  unfold setOriginal; exact xtr_bind (xtr_gets fun _ => rfl) fun _ => xtr_modify fun _ => rfl

theorem xtr_doExtendedOp (eop : DetExtMonad Unit) : xtr_TS (doExtendedOp eop : NonDet (State DetExt) Unit) (doExtendedOp eop) := by
  intro s a t h
  obtain ⟨e, he⟩ := doExtendedOp_mem h
  obtain ⟨ha, ht⟩ := Prod.mk.inj he
  have h2 : truncX t = truncX s := by rw [ht]; rfl
  refine ⟨(), ha, ?_⟩
  rw [h2]
  unfold doExtendedOp
  exact ⟨(truncX s, truncX s), rfl, (((), truncX s), truncX s), ⟨Set.mem_singleton _, rfl⟩, rfl⟩

theorem xtr_doMachineOp {α : Type} (mop : NonDet MachineState α) :
    xtr_TS (doMachineOp mop : NonDet (State DetExt) α) (doMachineOp mop) := by
  unfold doMachineOp
  refine xtr_bind (xtr_gets fun _ => rfl) fun ms => xtr_bind (xtr_selectF _) fun r => ?_
  obtain ⟨r, ms'⟩ := r
  exact xtr_bind (xtr_modify fun _ => rfl) fun _ => xtr_pure _

theorem xtr_setThreadState (ref : ObjRef) (ts : ThreadState) :
    xtr_TS (setThreadState ref ts : SMonad DetExt Unit) (setThreadState ref ts) := by
  unfold setThreadState threadSet setThreadStateAct setSchedulerAction
  refine xtr_bind (xtr_bind (xtr_getsThe fun _ => rfl) fun _ => xtr_setObject _ _) fun _ => ?_
  refine xtr_bind (xtr_gets fun _ => rfl) fun _ => xtr_bind (xtr_gets fun _ => rfl) fun _ => ?_
  exact xtr_bind (xtr_gets fun _ => rfl) fun _ => xtr_when _ (xtr_modify fun _ => rfl)

/-! ### The preemption monad -/

/-- Simulation of preemptible computations. -/
def xtr_TSE {α : Type} (m : PMonad DetExt α) (m' : PMonad Unit α) : Prop :=
  xtr_TS (m.run : NonDet (State DetExt) (Except Unit α)) m'.run

theorem xtr_TSE.pure {α : Type} (a : α) : xtr_TSE (NonDetE.returnOk a : PMonad DetExt α) (NonDetE.returnOk a) :=
  xtr_pure (Except.ok a)

theorem xtr_TSE.bind {α β : Type} {m : PMonad DetExt α} {m' : PMonad Unit α} {f : α → PMonad DetExt β} {f' : α → PMonad Unit β}
    (hm : xtr_TSE m m') (hf : ∀ a, xtr_TSE (f a) (f' a)) : xtr_TSE (m >>= f) (m' >>= f') := by
  unfold xtr_TSE
  rw [ExceptT.run_bind, ExceptT.run_bind]
  refine xtr_bind hm fun a => ?_
  cases a with
  | ok x => exact hf x
  | error e => exact xtr_pure _

theorem xtr_TSE.liftE {α : Type} {m : NonDet (State DetExt) α} {m' : NonDet (State Unit) α} (h : xtr_TS m m') :
    xtr_TSE (NonDetE.liftE m : PMonad DetExt α) (NonDetE.liftE m') := by
  have e : ∀ {τ : Type} (n : NonDet τ α), (NonDetE.liftE n : NonDetE τ Unit α).run = (n >>= fun a => NonDet.pure (.ok a)) :=
    fun _ => rfl
  unfold xtr_TSE
  rw [e, e]
  exact xtr_bind h fun _ => xtr_pure _

/-! ### State predicates and the policy

`truncX σ` and `σ` share the abstract state, so each lemma is stated for two states over one `AbstractState`. -/

theorem xtr_capsOfState (σ : State DetExt) : capsOfState (truncX σ) = capsOfState σ := rfl

theorem xtr_tcbOf (σ : State DetExt) : tcbOf (truncX σ) = tcbOf σ := rfl

section
variable {L Z Z' : Type} (a : AbstractState) (e : Z) (e' : Z')

theorem xtr_vsReach {p : ObjRef} (h : VsReach (State.mk a e) p) : VsReach (State.mk a e') p := by
  induction h with
  | pool hi p f h1 h2 => exact .pool hi p f h1 h2
  | root pl r ko _ h1 h2 ih => exact .root pl r ko ih h1 h2
  | child q p ko _ h1 h2 ih => exact .child q p ko ih h1 h2

theorem xtr_objs {x y : ObjRef} {au : Auth} (h : StateObjsToPolicy (State.mk a e) x au y) :
    StateObjsToPolicy (State.mk a e') x au y := by
  cases h with
  | caps ptr cap oref a1 h1 h2 h3 => exact .caps ptr cap _ _ h1 h2 h3
  | untyped ptr cap oref h1 h2 => exact .untyped ptr cap _ h1 h2
  | threadSt _ _ st _ h1 h2 => exact .threadSt _ _ st _ h1 h2
  | bound _ _ _ h1 h2 => exact .bound _ _ _ h1 h2
  | cdt s s' h1 => exact .cdt s s' h1
  | cdtDel s s' h1 => exact .cdtDel s s' h1
  | hrefTcb _ _ h1 => exact .hrefTcb _ _ h1
  | hrefVcpu _ _ h1 => exact .hrefVcpu _ _ h1
  | scTcb _ _ h1 => exact .scTcb _ _ h1
  | tcbSc _ _ h1 => exact .tcbSc _ _ h1
  | ntfnSc _ _ h1 => exact .ntfnSc _ _ h1
  | replyCapTcb ptr r _ _ h1 => exact .replyCapTcb ptr r _ _ h1
  | scReply _ _ h1 => exact .scReply _ _ h1
  | replyTcb _ _ h1 => exact .replyTcb _ _ h1
  | scYieldFrom _ _ h1 => exact .scYieldFrom _ _ h1
  | vref _ _ _ h1 =>
    obtain ⟨ko, hr, hk, hx⟩ := h1
    exact .vref _ _ _ ⟨ko, xtr_vsReach a e e' hr, hk, hx⟩

theorem xtr_pasRefined_mk [HasIoAbs L] (aag : PASX L) (h : PasRefined aag (State.mk a e)) : PasRefined aag (State.mk a e') :=
  { wf := h.wf, irqMap := h.irqMap, domMap := h.domMap
    objs := fun x au y hx => h.objs x au y (xtr_objs a e' e hx)
    asids := fun l au l' hx => h.asids l au l' (by
      cases hx with
      | asid p c ai h1 h2 => exact .asid p c ai h1 h2
      | pool ai pp h1 h2 => exact .pool ai pp h1 h2
      | lookup ai pp r h1 h2 => exact .lookup ai pp r h1 h2)
    irqs := fun l au l' hx => h.irqs l au l' (by
      cases hx with
      | controlled p c i h1 h2 => exact .controlled p c i h1 h2)
    replyCapLabel := h.replyCapLabel, recvReplyLabel := h.recvReplyLabel, replyGrantLabel := h.replyGrantLabel
    io := fun l au l' hx => h.io l au l' (by
      cases hx with
      | port p f t o q h1 h2 h3 => exact .port p f t o q h1 h2 h3
      | ctl p q h1 => exact .ctl p q h1) }

end

/-- `PasRefined` does not see the deterministic extension. -/
theorem xtr_pasRefined {L : Type} [HasIoAbs L] (aag : PASX L) (σ : State DetExt) :
    PasRefined aag (truncX σ) ↔ PasRefined aag σ :=
  ⟨fun h => xtr_pasRefined_mk σ.toAbstractState () σ.exst aag h, fun h => xtr_pasRefined_mk σ.toAbstractState σ.exst () aag h⟩

end

end Fl4Proofs.P4
