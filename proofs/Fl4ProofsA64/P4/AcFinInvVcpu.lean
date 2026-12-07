/-
P4 (DESIGN.md §9), FinInv, AArch64: **the VCPU cap arm keeps `K`** (`vcpuArm_fin`'s hypothesis `hK`, `P4/AcFinRun`).
`FKV m`: `m` keeps everything `K` reads (`ObjKeep`, `CapKeep`): VCPU writes, register and VCPU-link writes of TCBs,
machine operations. The one thread-state write, at the end of a run, is of a thread in `runningVM`, which no queue or
link refers to (`Unqueued.of_free`). No premises.
-/
import Fl4ProofsA64.P4.AcFinInvQ
import Fl4ProofsA64.P4.AcFinRun

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

/-! ## Threads no object refers to -/

/-- Not blocked on an endpoint, a notification or a Reply object. -/
def FreeSt (st : ThreadState) : Prop :=
  (∀ p d, st ≠ .blockedOnSend p d) ∧ (∀ p r d, st ≠ .blockedOnReceive p r d) ∧
    (∀ n, st ≠ .blockedOnNotification n) ∧ ∀ r, st ≠ .blockedOnReply r

theorem Unqueued.of_free {σ : State Unit} (h : FinK σ) {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hf : FreeSt x.tcbState) : Unqueued σ t where
  ep p y hn hy hm := by
    obtain ⟨y', hy', hq⟩ := h.ofEp hn
    rw [hy] at hy'; cases hy'
    obtain ⟨z, hz, hs⟩ := hq t hm
    rw [hk] at hz; cases hz
    cases y with
    | idleEP => exact hs
    | sendEP q =>
      obtain ⟨d, e⟩ := hs
      exact hf.1 p d e
    | recvEP q =>
      obtain ⟨r, d, e⟩ := hs
      exact hf.2.1 p r d e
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
theorem FKV.doMachineOp {α : Type} (m : NonDet MachineState α) : FKV (Fl4SpecA64.doMachineOp m : SMonad Unit α) :=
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

theorem FKV.setVcpu (p : ObjRef) (v : Vcpu) : FKV (Fl4SpecA64.setVcpu p v : SMonad Unit Unit) := by
  intro σ x hx
  unfold Fl4SpecA64.setVcpu at hx
  obtain ⟨old, hk, ht, hx2⟩ := setObject_type hx
  rw [hx2]
  have hold : ∃ a, old = .archObj a := by
    cases old <;> simp [aType] at ht ⊢
    all_goals (split at ht <;> simp at ht)
  obtain ⟨a, rfl⟩ := hold
  have ne : ∀ q (o : KernelObject), (∀ a', o ≠ .archObj a') →
      ((updHeap σ p (.archObj (.vcpu v))).kheap q = some o ↔ σ.kheap q = some o) := by
    intro q o ho
    by_cases hq : q = p
    · subst hq
      rw [upd_eq, hk]
      exact ⟨fun e => absurd (Option.some.inj e).symm (ho _), fun e => absurd (Option.some.inj e).symm (ho _)⟩
    · rw [upd_ne hq]
  have nva : ¬ IsVsObj (.archObj a) := by
    cases a <;> simp [aType, aaType, IsVsObj] at ht ⊢
  refine ⟨{ ra := RootAlignedA.upd hk nva (by simp [IsVsObj])
            ep := fun q y => ne q _ (by simp), ntfn := fun q y => ne q _ (by simp)
            reply := fun q y => ne q _ (by simp), tcb := fun t y hy => ⟨y, (ne t _ (by simp)).2 hy, rfl, rfl⟩ },
    fun c _ hav => ?_⟩
  exact avail_write (new := .archObj (.vcpu v)) hk ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩ c hav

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

theorem FKV.asUser {α : Type} (t : ObjRef) (f : UserMonad α) : FKV (Fl4SpecA64.asUser t f : SMonad Unit α) := by
  intro σ x hx
  unfold Fl4SpecA64.asUser at hx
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

theorem FKV.archThreadSet (f : ArchTcb → ArchTcb) (t : ObjRef) : FKV (Fl4SpecA64.archThreadSet f t : SMonad Unit Unit) := by
  intro σ x hx
  unfold Fl4SpecA64.archThreadSet at hx
  obtain ⟨⟨tc, s0⟩, h1, g1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getsTheTcb_mem h1
  dsimp only at hk es g1
  subst es
  obtain ⟨-, -, e⟩ := setObject_memC g1
  rw [e]
  exact kv_tcb hk rfl rfl rfl

theorem FKV.setRunVcpu (t : ObjRef) (v : Option ObjRef) : FKV (Fl4SpecA64.setRunVcpu t v : SMonad Unit Unit) := by
  intro σ x hx
  unfold Fl4SpecA64.setRunVcpu at hx
  obtain ⟨tc, hk, e⟩ := threadSet_memF hx
  rw [e]
  refine kv_tcb hk rfl rfl ?_
  rfl

theorem FKV.getVcpu (p : ObjRef) : FKV (Fl4SpecA64.getVcpu p : SMonad Unit Vcpu) :=
  FKV.same fun _ _ hx => getVcpu_same hx

theorem FKV.getsTheTcb (p : ObjRef) : FKV (NonDet.getsThe (getTcb p) : SMonad Unit Tcb) := FKV.ofKH (KH.getsThe _)

/-- Closes `FKV` goals made of binds, guards, loops, VCPU writes, register writes and machine operations. -/
macro "kvsteps" : tactic => `(tactic| repeat' first
  | exact FKV.pure _
  | exact FKV.gets _
  | exact FKV.get
  | exact FKV.fail
  | exact FKV.assert _
  | exact FKV.doMachineOp _
  | exact FKV.getVcpu _
  | exact FKV.getsTheTcb _
  | exact FKV.setVcpu _ _
  | exact FKV.asUser _ _
  | exact FKV.archThreadSet _ _
  | exact FKV.setRunVcpu _ _
  | exact FKV.ofKH (KH.modify _ (fun _ => rfl))
  | refine FKV.when ?_
  | refine FKV.mapMx (fun _ => ?_) _
  | refine FKV.mapM (fun _ => ?_) _
  | refine FKV.bind ?_ (fun _ => ?_)
  | refine FKV.ite ?_ ?_
  | split)

theorem FKV.vcpuDisable (o : Option ObjRef) : FKV (Fl4SpecA64.vcpuDisable o : SMonad Unit Unit) := by
  unfold Fl4SpecA64.vcpuDisable vgicUpdate Fl4SpecA64.vcpuUpdate Fl4SpecA64.vcpuSaveReg
  kvsteps

theorem FKV.vcpuInvalidateActive : FKV (Fl4SpecA64.vcpuInvalidateActive : SMonad Unit Unit) := by
  unfold Fl4SpecA64.vcpuInvalidateActive
  refine FKV.bind (FKV.gets _) fun c => ?_
  rcases c with _ | ⟨p, b⟩
  swap
  cases b
  all_goals
    dsimp only
    repeat' first
      | exact FKV.vcpuDisable _
      | exact FKV.pure _
      | exact FKV.ofKH (KH.modify _ (fun _ => rfl))
      | refine FKV.bind ?_ (fun _ => ?_)

theorem FKV.vcpuSave (o : Option (ObjRef × Bool)) : FKV (Fl4SpecA64.vcpuSave o : SMonad Unit Unit) := by
  unfold Fl4SpecA64.vcpuSave disableVirtTimer vcpuSaveRegRange vgicUpdateLr vgicUpdate Fl4SpecA64.vcpuUpdate
    Fl4SpecA64.vcpuSaveReg
  kvsteps

theorem FKV.fl4VcpuFlush (vc : ObjRef) : FKV (Fl4SpecA64.fl4VcpuFlush vc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.fl4VcpuFlush
  refine FKV.bind (FKV.gets _) fun _ => FKV.when ?_
  unfold vcpuFlush
  exact FKV.bind (FKV.gets _) fun c => FKV.when (FKV.bind (FKV.vcpuSave c) fun _ => FKV.vcpuInvalidateActive)

theorem FKV.dissociateVcpuTcb (vr t : ObjRef) : FKV (Fl4SpecA64.dissociateVcpuTcb vr t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.dissociateVcpuTcb Fl4SpecA64.archThreadGet
  refine FKV.bind (FKV.bind (FKV.getsTheTcb _) fun _ => FKV.pure _) fun _ => FKV.bind (FKV.getVcpu _) fun _ =>
    FKV.bind (FKV.assert _) fun _ => FKV.bind (FKV.gets _) fun _ =>
    FKV.bind (FKV.when FKV.vcpuInvalidateActive) fun _ => FKV.bind (FKV.archThreadSet _ _) fun _ =>
    FKV.bind (FKV.setVcpu _ _) fun _ => FKV.asUser _ _

theorem FKV.vcpuFinalise (vr : ObjRef) : FKV (Fl4SpecA64.vcpuFinalise vr : SMonad Unit Unit) := by
  unfold Fl4SpecA64.vcpuFinalise
  refine FKV.bind (FKV.getVcpu _) fun v => ?_
  cases v.vcpuTcb with
  | none => exact FKV.pure _
  | some t => exact FKV.dissociateVcpuTcb _ _

theorem FKV.fl4ReadStateToFrame (vc frame : ObjRef) (m : Word) :
    FKV (Fl4SpecA64.fl4ReadStateToFrame vc frame m : SMonad Unit Unit) := by
  unfold Fl4SpecA64.fl4ReadStateToFrame copyRegsToFrame fl4VcpuGet storeWordOffs
  kvsteps

/-! ## The end of a run -/

/-- `complete_run` of a thread in `runningVM`. -/
theorem fl4CompleteRun_K {σ : State Unit} (h : FinK σ) {ct : ObjRef} {tc : Tcb}
    (hk : σ.kheap ct = some (.tcb tc)) (hf : FreeSt tc.tcbState) {stop : RunStop} {w1 w2 w3 : Word}
    {x : Unit × State Unit} (hx : x ∈ ((fl4CompleteRun ct stop w1 w2 w3 : SMonad Unit Unit) σ).1) :
    FinK x.2 := by
  unfold fl4CompleteRun at hx
  obtain ⟨⟨vcOpt, s0⟩, h1, g1⟩ := bind_mem hx
  unfold getRunVcpu at h1
  obtain ⟨y0, -, e1⟩ := threadGet_memF h1
  cases e1
  dsimp only at g1
  cases hv : y0.tcbExt.tcbRunVcpu with
  | none =>
    rw [hv] at g1
    have e := pure_mem g1
    rw [e]; exact h
  | some vc =>
  rw [hv] at g1
  dsimp only at g1
  have final : ∀ (s : State Unit), FinK s → ∀ (y : Tcb), s.kheap ct = some (.tcb y) → FreeSt y.tcbState →
      ∀ x ∈ ((setThreadState ct .running : SMonad Unit Unit) s).1, FinK x.2 := by
    intro s hs y hy hfy x hx
    unfold setThreadState at hx
    obtain ⟨⟨u, s1⟩, h2, g2⟩ := bind_mem hx
    obtain ⟨y', hy', e2⟩ := threadSet_memF h2
    rw [hy] at hy'; cases hy'
    cases e2
    have K1 := hs.setTcb (x' := { y with tcbState := .running }) hy rfl (Or.inr (Unqueued.of_free hs hy hfy))
      (Or.inl rfl)
    have kh : KH (setThreadStateAct (Z := Unit) ct) := by
      unfold setThreadStateAct
      refine KH.bind (KH.gets _) fun _ => KH.bind (KH.gets _) fun _ => KH.bind (KH.gets _) fun _ => ?_
      unfold NonDet.when setSchedulerAction
      exact KH.ite _ (KH.modify _ fun _ => rfl) (KH.pure _)
    exact K1.of_kheap (kh _ x g2).1 (kh _ x g2).2
  -- everything before the last write keeps what `K` reads
  have split3 : ∀ {α : Type} (m : SMonad Unit α) (f : α → SMonad Unit Unit), FKV m →
      (∀ a (s : State Unit), FinK s → (∃ y, s.kheap ct = some (.tcb y) ∧ FreeSt y.tcbState) →
        ∀ x ∈ (f a s).1, FinK x.2) →
      ∀ (s : State Unit), FinK s → (∃ y, s.kheap ct = some (.tcb y) ∧ FreeSt y.tcbState) →
        ∀ x ∈ ((m >>= f) s).1, FinK x.2 := by
    intro α m f hm hf' s hs ⟨y, hy, hfy⟩ x hx
    obtain ⟨z, hz, hx'⟩ := bind_mem hx
    obtain ⟨o, c⟩ := hm s z hz
    obtain ⟨y', hy', es, -⟩ := o.tcb ct y hy
    exact hf' z.1 z.2 (hs.keep o c) ⟨y', hy', es ▸ hfy⟩ x hx'
  refine split3 _ _ (FKV.fl4VcpuFlush _) (fun _ => ?_) _ h ⟨tc, hk, hf⟩ x g1
  refine split3 _ _ (FKV.getVcpu _) fun v => ?_
  refine split3 _ _ (FKV.when ?_) fun _ => ?_
  · refine FKV.bind (FKV.same fun σ x hx => (getCap_memC hx).2) fun buf => ?_
    split
    · exact FKV.when (FKV.fl4ReadStateToFrame _ _ _)
    · exact FKV.pure _
  refine split3 _ _ (by unfold fl4VcpuExtUpdate; exact FKV.bind (FKV.getVcpu _) fun _ => FKV.setVcpu _ _) fun _ => ?_
  refine split3 _ _ (FKV.setRunVcpu _ _) fun _ => ?_
  refine split3 _ _ (FKV.asUser _ _) fun _ => ?_
  refine split3 _ _ (FKV.asUser _ _) fun _ => ?_
  refine split3 _ _ (by unfold setMessageInfo; exact FKV.asUser _ _) fun _ => ?_
  refine split3 _ _ (FKV.asUser _ _) fun _ => ?_
  intro s hs ⟨y, hy, hfy⟩ x hx
  exact final s hs y hy hfy x hx

theorem fl4VcpuEndRun_K (v : ObjRef) : KP (fl4VcpuEndRun v : SMonad Unit Unit) := by
  intro σ h x hx
  unfold fl4VcpuEndRun at hx
  obtain ⟨⟨vc, s0⟩, h1, g1⟩ := bind_mem hx
  have es := getVcpu_same h1
  dsimp only at es g1
  subst es
  cases hc : vc.vcpuExt.runCaller with
  | none =>
    rw [hc] at g1
    have e := pure_mem g1
    rw [e]; exact h
  | some c =>
  rw [hc] at g1
  dsimp only at g1
  obtain ⟨⟨st, s1⟩, h2, g2⟩ := bind_mem g1
  unfold getThreadState at h2
  obtain ⟨tc, htc, e2⟩ := threadGet_memF h2
  cases e2
  dsimp only at g2
  split at g2
  · rename_i hst
    refine fl4CompleteRun_K h htc ?_ g2
    rw [hst]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> intro e <;> cases e
  · refine KP.ofFKV ?_ _ h x g2
    exact FKV.bind (by unfold fl4VcpuExtUpdate; exact FKV.bind (FKV.getVcpu _) fun _ => FKV.setVcpu _ _) fun _ =>
      FKV.setRunVcpu _ _

/-- **The VCPU cap arm keeps `K`**: the `hK` of `vcpuArm_fin`. -/
theorem vcpuArm_K (v : ObjRef) (σ : State Unit) (final : Bool) (h : FinK σ) :
    ∀ x ∈ (fl4FinaliseCap (.archObjectCap (.vcpuCap v)) final σ).1, FinK x.2 := by
  intro x hx
  unfold fl4FinaliseCap at hx
  obtain ⟨⟨u, s⟩, h1, g⟩ := bind_mem hx
  have K1 : FinK s := by
    rcases when_mem h1 with h' | h'
    · exact fl4VcpuEndRun_K v σ h _ h'
    · cases h'; exact h
  unfold finaliseCap archFinaliseCap at g
  cases final with
  | false =>
    have e := pure_mem g
    rw [e]; exact K1
  | true =>
    obtain ⟨⟨u2, s2⟩, h2, g2⟩ := bind_mem g
    have e := pure_mem g2
    rw [e]
    exact KP.ofFKV (FKV.vcpuFinalise v) s K1 _ h2

end

end Fl4ProofsA64.P4
