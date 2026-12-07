/-
P4 (DESIGN.md §9), FinInv, x86: **the `FKV` / `KP` keep framework** the finalise-side `K`-keeping proofs share
(`FKV m`: `m` keeps everything `K` reads, `ObjKeep` + `CapKeep`; `KP m`: `m` keeps `FinK`), and `FreeSt` / `Unqueued.of_free`.
Split from the A64 `AcFinInvVcpu`, whose VCPU half (`setVcpu`, `vcpuFlush`, `vcpuArm_K`, ...) is not ported: x86 P4 has no VCPU arm
(Architect: EPT/VT-x out of scope). No premises.
-/
import Fl4Proofs.P4.AcFinInvQ

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3
open Classical

noncomputable section

/-! ## Threads no object refers to -/

/-- Not blocked on an endpoint, a notification or a Reply object. -/
def FreeSt (st : ThreadState) : Prop :=
  (∀ p d, st ≠ .blockedOnSend p d) ∧ (∀ p r d, st ≠ .blockedOnReceive p r d) ∧
    (∀ n, st ≠ .blockedOnNotification n) ∧ ∀ r, st ≠ .blockedOnReply r

theorem FreeSt.not_epBlocked {st : ThreadState} (hf : FreeSt st) {p : ObjRef} (h : epBlocked st = some p) : False := by
  cases st with
  | blockedOnSend q d => exact hf.1 q d rfl
  | blockedOnReceive q r d => exact hf.2.1 q r d rfl
  | _ => simp [epBlocked] at h

theorem Unqueued.of_free {σ : State Unit} (h : FinK σ) {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hf : FreeSt x.tcbState) : Unqueued σ t where
  ep p y hn hy hm := by
    obtain ⟨y', hy', hq⟩ := h.ofEp hn
    rw [hy] at hy'; cases hy'
    obtain ⟨z, hz, hs⟩ := hq t hm
    rw [hk] at hz; cases hz
    cases y with
    | idleEP => exact hs
    | sendEP q => exact FreeSt.not_epBlocked hf hs
    | recvEP q => exact FreeSt.not_epBlocked hf hs
  ntfn p y q hn hy hq hm := by
    obtain ⟨y', hy', hqs, -⟩ := h.ofNtfn hn
    rw [hy] at hy'; cases hy'
    obtain ⟨z, hz, hs⟩ := hqs q hq t hm
    rw [hk] at hz; cases hz
    exact hf.2.2.1 p hs
  reply r z hn hz he := by
    obtain ⟨z', hz', hq⟩ := h.ofReply hn
    rw [hz] at hz'; cases hz'
    obtain ⟨w, hw, hs⟩ := hq t he
    rw [hk] at hw; cases hw
    rcases hs with e | ⟨ep, d, e⟩
    · exact hf.2.2.2 r e
    · exact hf.2.1 ep (some r) d e

/-! ## `FKV` -/

/-- `m` keeps what `K` reads. -/
def FKV {α : Type} (m : SMonad Unit α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, ObjKeep σ x.2 ∧ CapKeep σ x.2

/-- `m` keeps `K`. -/
def KP {α : Type} (m : SMonad Unit α) : Prop := ∀ σ, FinK σ → ∀ x ∈ (m σ).1, FinK x.2

theorem KP.ofFKV {α : Type} {m : SMonad Unit α} (h : FKV m) : KP m :=
  fun σ hk x hx => hk.keep (h σ x hx).1 (h σ x hx).2

theorem KP.bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : KP m) (h2 : ∀ a, KP (f a)) :
    KP (m >>= f) := fun σ hk x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact h2 y.1 y.2 (h1 σ hk y hy) x hx'

theorem ObjKeep.trans {σ σ' σ'' : State Unit} (a : ObjKeep σ σ') (b : ObjKeep σ' σ'') : ObjKeep σ σ'' where
  ra h := b.ra (a.ra h)
  ep p y := (b.ep p y).trans (a.ep p y)
  ntfn p y := (b.ntfn p y).trans (a.ntfn p y)
  reply p y := (b.reply p y).trans (a.reply p y)
  tcb t x h := by
    obtain ⟨x1, h1, e1, b1⟩ := a.tcb t x h
    obtain ⟨x2, h2, e2, b2⟩ := b.tcb t x1 h1
    exact ⟨x2, h2, e2.trans e1, b2.trans b1⟩

theorem FKV.bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : FKV m) (h2 : ∀ a, FKV (f a)) :
    FKV (m >>= f) := fun σ x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  obtain ⟨o1, c1⟩ := h1 σ y hy
  obtain ⟨o2, c2⟩ := h2 y.1 y.2 x hx'
  exact ⟨o1.trans o2, fun c hn hav => c1 c hn (c2 c hn hav)⟩

theorem FKV.ofKH {α : Type} {m : SMonad Unit α} (h : KH m) : FKV m :=
  fun σ x hx => ⟨ObjKeep.of_kheap (h σ x hx).1 (h σ x hx).2, CapKeep.of_kheap (h σ x hx).1⟩

theorem FKV.pure {α : Type} (a : α) : FKV (Pure.pure a : SMonad Unit α) := FKV.ofKH (KH.pure a)
theorem FKV.gets {α : Type} (f : State Unit → α) : FKV (NonDet.gets f : SMonad Unit α) := FKV.ofKH (KH.gets f)
theorem FKV.doMachineOp {α : Type} (m : NonDet MachineState α) : FKV (Fl4Spec.doMachineOp m : SMonad Unit α) :=
  FKV.ofKH (KH.doMachineOp m)
theorem FKV.fail {α : Type} : FKV (NonDet.fail : SMonad Unit α) := fun σ x hx => by simp [NonDet.fail] at hx
theorem FKV.same {α : Type} {m : SMonad Unit α} (h : ∀ σ, ∀ x ∈ (m σ).1, x.2 = σ) : FKV m :=
  FKV.ofKH fun σ x hx => by rw [h σ x hx]; exact HeapSame.refl _
theorem FKV.assert (c : Prop) : FKV (NonDet.assert c : SMonad Unit Unit) := FKV.same fun σ x hx => by
  obtain ⟨-, e⟩ := hx
  rw [e]
theorem FKV.get : FKV (NonDet.get : SMonad Unit (State Unit)) := FKV.same fun σ x hx => by
  have e : x = (σ, σ) := hx
  rw [e]

theorem FKV.when {c : Prop} [Decidable c] {m : SMonad Unit Unit} (h : FKV m) : FKV (NonDet.when c m) := by
  unfold NonDet.when
  split
  · exact h
  · exact FKV.pure _

theorem FKV.ite {α : Type} {c : Prop} [Decidable c] {a b : SMonad Unit α} (h1 : FKV a) (h2 : FKV b) :
    FKV (if c then a else b) := by split <;> assumption

theorem FKV.mapMx {α β : Type} {f : α → SMonad Unit β} (h : ∀ a, FKV (f a)) : ∀ l, FKV (NonDet.mapMx f l)
  | [] => FKV.pure ()
  | a :: l => show FKV (f a >>= fun _ => NonDet.mapMx f l) from FKV.bind (h a) fun _ => FKV.mapMx h l

theorem FKV.mapM {α β : Type} {f : α → SMonad Unit β} (h : ∀ a, FKV (f a)) : ∀ l, FKV (NonDet.mapM f l)
  | [] => FKV.pure _
  | a :: l => show FKV (f a >>= fun b => NonDet.mapM f l >>= fun bs => Pure.pure (b :: bs)) from
      FKV.bind (h a) fun _ => FKV.bind (FKV.mapM h l) fun _ => FKV.pure _

/-! ## The writes -/

theorem setObject_type {σ : State Unit} {p : ObjRef} {new : KernelObject} {x : Unit × State Unit}
    (h : x ∈ ((setObject p new : SMonad Unit Unit) σ).1) :
    ∃ old, σ.kheap p = some old ∧ aType old = aType new ∧ x.2 = updHeap σ p new := by
  have e := setObject_memC h
  obtain ⟨old, hk, hx⟩ := e
  refine ⟨old, hk, ?_, by rw [hx]⟩
  unfold setObject at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  obtain ⟨ko, hk', rfl⟩ := getObject_memC hy
  obtain ⟨y2, hy2, -⟩ := bind_mem h1
  rw [hk] at hk'; cases hk'
  exact hy2.1

/-- A TCB write keeping state, binding and cap slots. -/
theorem kv_tcb {σ : State Unit} {t : ObjRef} {x x' : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hs : x'.tcbState = x.tcbState) (hb : x'.tcbBoundNotification = x.tcbBoundNotification)
    (hc : capOf (.tcb x') = capOf (.tcb x)) :
    ObjKeep σ (updHeap σ t (.tcb x')) ∧ CapKeep σ (updHeap σ t (.tcb x')) := by
  have ne : ∀ q (o : KernelObject), (∀ y, o ≠ .tcb y) →
      ((updHeap σ t (.tcb x')).kheap q = some o ↔ σ.kheap q = some o) := by
    intro q o ho
    by_cases hq : q = t
    · subst hq
      rw [upd_eq, hk]
      exact ⟨fun e => absurd (Option.some.inj e).symm (ho _), fun e => absurd (Option.some.inj e).symm (ho _)⟩
    · rw [upd_ne hq]
  refine ⟨{ ra := RootAlignedA.upd hk (by simp [IsVsObj]) (by simp [IsVsObj])
            ep := fun q y => ne q _ (by simp), ntfn := fun q y => ne q _ (by simp)
            reply := fun q y => ne q _ (by simp), tcb := fun u y hy => ?_ },
    fun c _ hav => avail_write hk ⟨hc, fun _ => ⟨x, rfl⟩, fun _ _ e => by cases e⟩ c hav⟩
  by_cases hu : u = t
  · subst hu
    rw [hk] at hy; cases hy
    exact ⟨x', upd_eq, hs, hb⟩
  · exact ⟨y, by rw [upd_ne hu]; exact hy, rfl, rfl⟩

theorem FKV.asUser {α : Type} (t : ObjRef) (f : UserMonad α) : FKV (Fl4Spec.asUser t f : SMonad Unit α) := by
  intro σ x hx
  unfold Fl4Spec.asUser at hx
  obtain ⟨⟨tc, s0⟩, h1, g1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getsTheTcb_mem h1
  dsimp only at hk es g1
  subst es
  obtain ⟨y2, h2, g2⟩ := bind_mem g1
  have e2 := pure_mem h2
  subst e2
  obtain ⟨⟨⟨a, uc'⟩, s3⟩, h3, g3⟩ := bind_mem g2
  have es3 : s3 = s0 := by
    unfold NonDet.selectF at h3
    exact h3.2
  subst es3
  obtain ⟨y4, h4, g4⟩ := bind_mem g3
  have e4 := pure_mem h4
  subst e4
  obtain ⟨⟨u, s5⟩, h5, g5⟩ := bind_mem g4
  obtain ⟨-, -, e5⟩ := setObject_memC h5
  cases e5
  have e6 := pure_mem g5
  rw [e6]
  exact kv_tcb hk rfl rfl rfl

theorem FKV.archThreadSet (f : ArchTcb → ArchTcb) (t : ObjRef) : FKV (Fl4Spec.archThreadSet f t : SMonad Unit Unit) := by
  intro σ x hx
  unfold Fl4Spec.archThreadSet at hx
  obtain ⟨⟨tc, s0⟩, h1, g1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getsTheTcb_mem h1
  dsimp only at hk es g1
  subst es
  obtain ⟨-, -, e⟩ := setObject_memC g1
  rw [e]
  exact kv_tcb hk rfl rfl rfl

theorem FKV.getsTheTcb (p : ObjRef) : FKV (NonDet.getsThe (getTcb p) : SMonad Unit Tcb) := FKV.ofKH (KH.getsThe _)

/-- Closes `FKV` goals made of binds, guards, loops, VCPU writes, register writes and machine operations. -/
macro "kvsteps" : tactic => `(tactic| repeat' first
  | exact FKV.pure _
  | exact FKV.gets _
  | exact FKV.get
  | exact FKV.fail
  | exact FKV.assert _
  | exact FKV.doMachineOp _
  | exact FKV.getsTheTcb _
  | exact FKV.asUser _ _
  | exact FKV.archThreadSet _ _
  | exact FKV.ofKH (KH.modify _ (fun _ => rfl))
  | refine FKV.when ?_
  | refine FKV.mapMx (fun _ => ?_) _
  | refine FKV.mapM (fun _ => ?_) _
  | refine FKV.bind ?_ (fun _ => ?_)
  | refine FKV.ite ?_ ?_
  | split)


end

end Fl4Proofs.P4
