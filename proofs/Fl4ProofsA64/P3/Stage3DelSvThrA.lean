/-
P3 (AArch64, delete hooks, contract §89): **`SchedValidA` across `fl4CancelRun`, `fl4VcpuEndRun` and
`prepareThreadDelete`**, the Thread finaliser's spec side, and its hook at `DelWTopA` / `DelWxTopA`.

`SvK`: queues and current / idle thread kept; the scheduler action kept or `chooseNewThread`; every TCB keeps its SC,
domain and priority and keeps its state or becomes unblocked; every other object but `ArchObj`s kept. None of the three
enqueues anything (ending a run only sets the thread `Running`), so no active-SC fact is needed for a `runningVM`
thread.

* **`SchedValidA.ofSvK`**, **`RqDomPrio.ofSvK`**; `NdSvKA` with its closure lemmas (`Stage3DelSvAkA`'s framework);
* **`fl4CancelRun_svK`**, **`fl4VcpuEndRun_svK`**, **`prepareThreadDelete_svK`**;
* **`threadFin_schedValid`**;
* **`FinHookKA.topSvA`** (a hook whose window carries `SchedValidA`, lifted) and **`finHookThreadSvA`**
  (applied to `finHookThreadA`, whose S4 hypotheses stay the caller's).

No named premise of its own. New module.
-/
import Fl4ProofsA64.P3.Stage3DelSvReplyA
import Fl4ProofsA64.P3.Stage3DelSvSuspendA
import Fl4ProofsA64.P3.DelThrTimeA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

set_option maxHeartbeats 1600000

/-- What a TCB write keeps. -/
def TcbSvK (x x' : Tcb) : Prop :=
  x'.tcbSchedContext = x.tcbSchedContext ∧ x'.tcbDomain = x.tcbDomain ∧ x'.tcbPriority = x.tcbPriority ∧
    (BlockedTsA x'.tcbState = true → x'.tcbState = x.tcbState)

theorem TcbSvK.refl (x : Tcb) : TcbSvK x x := ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem TcbSvK.trans {a b c : Tcb} (h1 : TcbSvK a b) (h2 : TcbSvK b c) : TcbSvK a c := by
  refine ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, fun h => ?_⟩
  have e := h2.2.2.2 h
  rw [e] at h ⊢
  exact h1.2.2.2 h

/-- The object changes of an `SvK` step. -/
inductive SvObjA : Option KernelObject → Option KernelObject → Prop
  | same (o : Option KernelObject) : SvObjA o o
  | arch (a a' : ArchKernelObj) : SvObjA (some (.archObj a)) (some (.archObj a'))
  | tcb (x x' : Tcb) (h : TcbSvK x x') : SvObjA (some (.tcb x)) (some (.tcb x'))

theorem SvObjA.trans {a b c : Option KernelObject} (h1 : SvObjA a b) (h2 : SvObjA b c) : SvObjA a c := by
  cases h1 with
  | same => exact h2
  | arch x y =>
    cases h2 with
    | same => exact .arch _ _
    | arch _ z => exact .arch _ _
  | tcb x y h =>
    cases h2 with
    | same => exact .tcb _ _ h
    | tcb _ z h' => exact .tcb _ _ (h.trans h')

/-- **A step keeping what `SchedValidA` and `RqDomPrio` read** (module docstring). -/
structure SvK (σ σ' : State Unit) : Prop where
  rq : σ'.readyQueues = σ.readyQueues
  rls : σ'.releaseQueue = σ.releaseQueue
  act : σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread
  cur : σ'.curThread = σ.curThread
  idle : σ'.idleThread = σ.idleThread
  kh : ∀ p, SvObjA (σ.kheap p) (σ'.kheap p)

theorem svK_refl (σ : State Unit) : SvK σ σ := ⟨rfl, rfl, Or.inl rfl, rfl, rfl, fun _ => .same _⟩

theorem svK_trans {a b c : State Unit} (h1 : SvK a b) (h2 : SvK b c) : SvK a c := by
  refine ⟨h2.rq.trans h1.rq, h2.rls.trans h1.rls, ?_, h2.cur.trans h1.cur, h2.idle.trans h1.idle,
    fun p => (h1.kh p).trans (h2.kh p)⟩
  rcases h2.act with e | e
  · rw [e]; exact h1.act
  · exact Or.inr e

theorem AkA.svK {σ σ' : State Unit} (h : AkA σ σ') : SvK σ σ' := by
  refine ⟨h.rq, h.rls, Or.inl h.act, h.cur, h.idle, fun p => ?_⟩
  rcases h.kh p with e | ⟨a, a', e, e'⟩
  · rw [e]; exact .same _
  · rw [e, e']; exact .arch _ _

theorem SvK.tcbFwd {σ σ' : State Unit} (H : SvK σ σ') {p : ObjRef} {x : Tcb} (e : σ.kheap p = some (.tcb x)) :
    ∃ x', σ'.kheap p = some (.tcb x') ∧ TcbSvK x x' := by
  have h := H.kh p
  rw [e] at h
  generalize σ'.kheap p = o at h ⊢
  cases h with
  | same => exact ⟨x, rfl, .refl x⟩
  | tcb _ x' h => exact ⟨x', rfl, h⟩

theorem SvK.tcbBack {σ σ' : State Unit} (H : SvK σ σ') {p : ObjRef} {x' : Tcb} (e : σ'.kheap p = some (.tcb x')) :
    ∃ x, σ.kheap p = some (.tcb x) ∧ TcbSvK x x' := by
  have h := H.kh p
  rw [e] at h
  generalize σ.kheap p = o at h ⊢
  cases h with
  | same => exact ⟨x', rfl, .refl x'⟩
  | tcb x _ h => exact ⟨x, rfl, h⟩

theorem SvK.scFwd {σ σ' : State Unit} (H : SvK σ σ') {p : ObjRef} {y : SchedContext} {k : Nat}
    (e : σ.kheap p = some (.schedContext y k)) : σ'.kheap p = some (.schedContext y k) := by
  have h := H.kh p
  rw [e] at h
  generalize σ'.kheap p = o at h ⊢
  cases h with
  | same => rfl

theorem SchedValidA.ofSvK {σ σ' : State Unit} (h : SchedValidA σ) (H : SvK σ σ') : SchedValidA σ' := by
  have act : ∀ q, ScActiveAtA σ q → ScActiveAtA σ' q := fun q ⟨y, k, e, a⟩ => ⟨y, k, H.scFwd e, a⟩
  have actT : ∀ t, (∃ x sc, σ.kheap t = some (.tcb x) ∧ x.tcbSchedContext = some sc ∧ ScActiveAtA σ sc) →
      ∃ x sc, σ'.kheap t = some (.tcb x) ∧ x.tcbSchedContext = some sc ∧ ScActiveAtA σ' sc := by
    rintro t ⟨x, sc, e, es, a⟩
    obtain ⟨x', e', k⟩ := H.tcbFwd e
    exact ⟨x', sc, e', k.1.trans es, act _ a⟩
  refine ⟨fun d p t hm => ?_, fun e1 e2 => ?_, fun t x' sc e1 e2 e3 => ?_, fun t ht => ?_⟩
  · rw [H.rq] at hm
    obtain ⟨a, nr⟩ := h.rq d p t hm
    exact ⟨actT t a, by rw [H.rls]; exact nr⟩
  · have ea : σ.schedulerAction = .resumeCurThread := by
      rcases H.act with e | e
      · rw [← e]; exact e1
      · rw [e] at e1; cases e1
    rw [H.cur, H.idle] at e2
    obtain ⟨a, nr⟩ := h.act ea e2
    rw [H.cur, H.rls]
    exact ⟨actT _ a, nr⟩
  · obtain ⟨x, e, k⟩ := H.tcbBack e1
    have es := k.2.2.2 e2
    exact act _ (h.blk t x sc e (es ▸ e2) (k.1 ▸ e3))
  · rw [H.rls] at ht
    exact actT t (h.rls t ht)

theorem RqDomPrio.ofSvK {σ σ' : State Unit} (h : RqDomPrio σ) (H : SvK σ σ') : RqDomPrio σ' := by
  intro f d p x' hx' hm
  obtain ⟨x, e, k⟩ := H.tcbBack hx'
  rw [H.rq] at hm
  rw [k.2.1, k.2.2.1]
  exact h f d p x e hm

/-- **Every outcome keeps `SvK`**. -/
def NdSvKA {α : Type} (m : NonDet (State Unit) α) : Prop := ∀ σ r, r ∈ (m σ).1 → SvK σ r.2

section
variable {m : Fl4SpecA64.McState}
variable {α β : Type}

theorem NdAkA.svK {m : NonDet (State Unit) α} (h : NdAkA m) : NdSvKA m := fun σ r hr => (h σ r hr).svK

theorem NdSvKA.bind {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : NdSvKA m)
    (hf : ∀ a, NdSvKA (f a)) : NdSvKA (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  exact svK_trans (hm σ x hx) (hf x.1 x.2 r hr)

theorem NdSvKA.nbind {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : NdSvKA m)
    (hf : ∀ a, NdSvKA (f a)) : NdSvKA (NonDet.bind m f) := NdSvKA.bind hm hf

theorem NdSvKA.when {P : Prop} {inst : Decidable P} {m : NonDet (State Unit) Unit} (h : NdSvKA m) :
    NdSvKA (NonDet.when P m) := by
  unfold NonDet.when; split
  · exact h
  · exact (NdAkA.npure _).svK

theorem NdSvKA.mapM {f : α → NonDet (State Unit) β} (h : ∀ a, NdSvKA (f a)) :
    ∀ l : List α, NdSvKA (NonDet.mapM f l)
  | [] => (NdAkA.npure _).svK
  | a :: l => NdSvKA.nbind (h a) fun _ => NdSvKA.nbind (NdSvKA.mapM h l) fun _ => (NdAkA.npure _).svK

theorem NdSvKA.mapMx {f : α → NonDet (State Unit) β} (h : ∀ a, NdSvKA (f a)) :
    ∀ l : List α, NdSvKA (NonDet.mapMx f l)
  | [] => (NdAkA.npure _).svK
  | a :: l => NdSvKA.nbind (h a) fun _ => NdSvKA.mapMx h l

theorem NdSvKA.zipWithMx {γ : Type} {f : α → β → NonDet (State Unit) γ} (h : ∀ a b, NdSvKA (f a b)) :
    ∀ (l : List α) (l' : List β), NdSvKA (NonDet.zipWithMx f l l')
  | a :: l, b :: l' => NdSvKA.nbind (h a b) fun _ => NdSvKA.zipWithMx h l l'
  | [], _ => by unfold NonDet.zipWithMx; exact (NdAkA.npure _).svK
  | _ :: _, [] => by unfold NonDet.zipWithMx; exact (NdAkA.npure _).svK

theorem NdSvKA.modify {g : State Unit → State Unit} (h : ∀ σ, SvK σ (g σ)) : NdSvKA (NonDet.modify g) :=
  fun σ r hr => by rw [Set.mem_singleton_iff.1 hr]; exact h σ

end

theorem SvK.updTcb {σ : State Unit} {p : ObjRef} {x x' : Tcb} (hx : σ.kheap p = some (.tcb x)) (k : TcbSvK x x') :
    SvK σ { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } := by
  refine ⟨rfl, rfl, Or.inl rfl, rfl, rfl, fun q => ?_⟩
  by_cases e : q = p
  · subst e
    show SvObjA _ (Function.update σ.kheap q _ q)
    rw [Function.update_self, hx]
    exact .tcb _ _ k
  · show SvObjA _ (Function.update σ.kheap p _ q)
    rw [Function.update_of_ne e]
    exact .same _

theorem threadSet_svK (f : Tcb → Tcb) (hf : ∀ x, TcbSvK x (f x)) (p : ObjRef) :
    NdSvKA (threadSet (Z := Unit) f p) := fun σ r hr => by
  obtain ⟨x, hx, e⟩ := threadSet_memA f p hr
  rw [e]
  exact SvK.updTcb hx (hf x)

theorem archThreadSet_svK (f : ArchTcb → ArchTcb) (p : ObjRef) : NdSvKA (archThreadSet (Z := Unit) f p) := by
  have e : archThreadSet (Z := Unit) f p = threadSet (Z := Unit) (fun t => { t with tcbArch := f t.tcbArch }) p := rfl
  rw [e]
  refine threadSet_svK _ (fun _ => ?_) p
  exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem asUser_svK {α : Type} (p : ObjRef) (f : UserMonad α) : NdSvKA (asUser (Z := Unit) p f) := fun σ r hr => by
  unfold asUser at hr
  obtain ⟨g, hg, hr⟩ := mem_bindA.1 hr
  change g ∈ (NonDet.assertOpt (getTcb (Z := Unit) p σ) σ).1 at hg
  cases hgt : getTcb (Z := Unit) p σ with
  | none => rw [hgt] at hg; exact absurd hg (Set.notMem_empty _)
  | some x =>
    rw [hgt] at hg
    obtain rfl : g = (x, σ) := hg
    have hx := getTcb_kheapA hgt
    dsimp only at hr
    obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
    obtain rfl : u = (archTcbContextGet x.tcbArch, σ) := hu
    dsimp only at hr
    obtain ⟨v, hv, hr⟩ := mem_bindA.1 hr
    have ev : v.2 = σ := hv.2
    obtain ⟨w, hw, hr⟩ := mem_bindA.1 hr
    obtain rfl : w = ({ x with tcbArch := archTcbContextSet v.1.2 x.tcbArch }, v.2) := hw
    dsimp only at hr
    obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
    have er : r.2 = z.2 := congrArg Prod.snd (show r = (v.1.1, z.2) from hr)
    rw [ev] at hz
    obtain ⟨x', ex'⟩ : ∃ x' : Tcb, x' = { x with tcbArch := archTcbContextSet v.1.2 x.tcbArch } := ⟨_, rfl⟩
    rw [← ex'] at hz
    have ez : z.2 = { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } := by
      unfold setObject at hz
      obtain ⟨o, ho, hz⟩ := mem_bindA.1 hz
      obtain ⟨e1, -⟩ := getObject_mem ho
      obtain ⟨y, hy, hz⟩ := mem_bindA.1 hz
      obtain ⟨-, hy⟩ := hy
      rw [hy] at hz
      obtain ⟨q, hq, hz⟩ := mem_bindA.1 hz
      obtain rfl : q = (o.2, o.2) := hq
      have ez' : z = ((), { o.2 with kheap := Function.update o.2.kheap p (some (.tcb x')) }) := hz
      rw [ez', e1]
    rw [er, ez]
    exact SvK.updTcb hx (by rw [ex']; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩)

theorem setSchedulerAction_choose_svK : NdSvKA (setSchedulerAction (Z := Unit) .chooseNewThread) := by
  unfold setSchedulerAction
  exact NdSvKA.modify fun _ => ⟨rfl, rfl, Or.inr rfl, rfl, rfl, fun _ => .same _⟩

theorem setThreadState_svK (t : ObjRef) (ts : ThreadState) (h : BlockedTsA ts = false) :
    NdSvKA (setThreadState (Z := Unit) t ts) := by
  unfold setThreadState setThreadStateAct
  refine NdSvKA.bind ?_ fun _ => ?_
  · refine threadSet_svK _ (fun _ => ?_) t
    refine ⟨rfl, rfl, rfl, fun c => ?_⟩
    change BlockedTsA ts = true at c
    rw [h] at c; cases c
  refine NdSvKA.bind (NdAkA.gets _).svK fun _ => NdSvKA.bind (NdAkA.gets _).svK fun _ =>
    NdSvKA.bind (NdAkA.gets _).svK fun _ => NdSvKA.when setSchedulerAction_choose_svK

theorem setVcpu_svK (p : ObjRef) (v : Vcpu) : NdSvKA (setVcpu (Z := Unit) p v) := by
  unfold setVcpu; exact (setObject_akA _ _).svK

/-- Walk a spec program at `SvK` (`DelThrTimeA`'s `tm` with these primitives). -/
macro "svk" : tactic => `(tactic| repeat' first
  | with_reducible exact (NdAkA.pure _).svK | with_reducible exact (NdAkA.npure _).svK
  | with_reducible exact (NdAkA.gets _).svK | with_reducible exact NdAkA.get.svK
  | with_reducible exact (NdAkA.assert _).svK | with_reducible exact (NdAkA.assertOpt _).svK
  | with_reducible exact (NdAkA.getsThe _).svK | with_reducible exact (NdAkA.getsMap _ _).svK
  | with_reducible exact (NdAkA.selectF _).svK | with_reducible exact NdAkA.fail.svK
  | with_reducible exact (getObject_akA _).svK | with_reducible exact (doMachineOp_akA _).svK
  | with_reducible exact (setVmRoot_akA _).svK | with_reducible exact setVcpu_svK _ _
  | with_reducible exact asUser_svK _ _ | with_reducible exact archThreadSet_svK _ _
  | with_reducible exact setThreadState_svK _ _ rfl
  | with_reducible refine threadSet_svK _ (fun _ => ?_) _
  | exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | with_reducible refine NdSvKA.modify (fun _ => ⟨rfl, rfl, Or.inl rfl, rfl, rfl, fun _ => SvObjA.same _⟩)
  | with_reducible refine NdSvKA.when ?_
  | with_reducible refine NdSvKA.mapMx (fun _ => ?_) _ | with_reducible refine NdSvKA.mapM (fun _ => ?_) _
  | with_reducible refine NdSvKA.zipWithMx (fun _ _ => ?_) _ _
  | with_reducible refine NdSvKA.bind ?_ (fun _ => ?_) | with_reducible refine NdSvKA.nbind ?_ (fun _ => ?_)
  | split
  | unfold NonDet.maybeM | unfold NonDet.liftM
  | unfold threadGet | unfold getTcb | unfold getRunVcpu | unfold getVcpu | unfold fl4VcpuExtUpdate
  | unfold setRunVcpu | unfold fl4CancelRun | unfold getThreadState | unfold dsb | unfold readVCPUHardwareReg
  | unfold vcpuUpdate | unfold vcpuSaveReg | unfold getGicVcpuCtrlHcr | unfold vgicUpdate
  | unfold writeVCPUHardwareReg | unfold checkExportArchTimer | unfold disableVirtTimer
  | unfold getGicVcpuCtrlVmcr | unfold getGicVcpuCtrlApr | unfold getGicVcpuCtrlLr | unfold vgicUpdateLr
  | unfold vcpuSaveRegRange | unfold vcpuSave | unfold setGicVcpuCtrlHcr | unfold setSCTLR | unfold writeTCR
  | unfold setHCR | unfold isb | unfold enableFpuEL01 | unfold maskInterrupt | unfold vcpuDisable
  | unfold vcpuInvalidateActive | unfold vcpuFlush | unfold fl4VcpuFlush | unfold getCap | unfold fl4VcpuGet
  | unfold storeWordOffs | unfold copyRegsToFrame | unfold fl4ReadStateToFrame | unfold setMessageInfo
  | unfold fl4CompleteRun | unfold fl4VcpuEndRun | unfold archThreadGet | unfold dissociateVcpuTcb
  | unfold enableFpu | unfold readFpuState | unfold setFPUState | unfold saveFpuState | unfold disableFpu
  | unfold getFPUState | unfold writeFpuState | unfold loadFpuState | unfold setArmCurrentFpuOwner
  | unfold switchLocalFpuOwner | unfold fpuRelease | unfold prepareThreadDelete)

theorem fl4CancelRun_svK (t : ObjRef) : NdSvKA (fl4CancelRun (Z := Unit) t) := by unfold fl4CancelRun; svk

theorem fl4VcpuEndRun_svK (v : ObjRef) : NdSvKA (fl4VcpuEndRun (Z := Unit) v) := by unfold fl4VcpuEndRun; svk

theorem prepareThreadDelete_svK (t : ObjRef) : NdSvKA (prepareThreadDelete (Z := Unit) t) := by
  unfold prepareThreadDelete; svk

theorem HT.svk {α : Type} {m : SMonad Unit α} (h : NdSvKA m) :
    HT (fun σ => SchedValidA σ ∧ RqDomPrio σ) m (fun _ σ => SchedValidA σ ∧ RqDomPrio σ) :=
  fun σ hσ r hr => ⟨SchedValidA.ofSvK hσ.1 (h σ r hr), RqDomPrio.ofSvK hσ.2 (h σ r hr)⟩

/-- **The Thread finaliser's spec side keeps `SchedValidA`** (module docstring). -/
theorem threadFin_schedValid (t : ObjRef) (d : Bool) :
    HT (fun σ => SchedValidA σ ∧ RqDomPrio σ) (fl4FinaliseCap (Z := Unit) (.threadCap t) d)
      (fun _ σ => SchedValidA σ) := by
  simp only [fl4FinaliseCap, finaliseCap]
  refine HT.bind (Q := fun _ σ => SchedValidA σ ∧ RqDomPrio σ)
    (HT.when (fun _ => HT.svk ?_) (fun _ _ h => h)) fun _ => ?_
  · refine NdSvKA.bind (fl4CancelRun_svK t) fun _ => NdSvKA.bind (by unfold archThreadGet; svk) fun o => ?_
    cases o with
    | none => exact (NdAkA.pure _).svK
    | some v => exact fl4VcpuEndRun_svK v
  refine HT.bind (Q := fun _ σ => SchedValidA σ ∧ RqDomPrio σ)
    (HT.when (fun _ => unbindNotification_schedValid t) (fun _ _ h => h)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => SchedValidA σ)
    (HT.when (fun _ => unbindFromSc_schedValid t) (fun _ _ h => h.1)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => SchedValidA σ)
    (HT.when (fun _ => suspend_schedValid t) (fun _ _ h => h)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => SchedValidA σ)
    (HT.when (fun _ σ h r hr => h.ofSvK (prepareThreadDelete_svK t σ r hr)) (fun _ _ h => h)) fun _ => ?_
  exact HT.pure _ fun _ h => h

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {κ : U64 → U64} {n : Nat} {ipa : U64} {Clock : A → MachineState → Prop} {s0 : S}
  {Rd Rz : S → A → State Unit → MdbGhostA → U64 → Prop}

variable {Ag : Set U64}

/-- **`FinHookKA.topA` for a hook whose window carries `SchedValidA`**. -/
theorem FinHookKA.topSvA {k : FinKindA}
    (H' : FinHookKA st k ar Z.th OS fl4FinaliseCap
      (fun s a σ G => (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st (J7R2A st ar ipa))) s a σ G ∧ DelPpTimeA Clock a σ) ∧ SchedValidA σ)
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st J7R2tA)) s a σ G ∧ DelPpTimeA Clock a σ) Rd Rz)
    (hS : ∀ (s : S) (a : A) (σ : State Unit) (G : MdbGhostA) (sl : CslotPtr) (c : capability.Cap) (ac : Cap),
      DStateA st Z.th OS s σ G → DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0 s a σ G →
      AbsSlotA Z.th sl → capA st s (cslotAddrA sl) = c → finKindA c = some k → CapEqA c ac →
      ∀ (d : Bool) (x : Cap × Cap) (σ' : State Unit), (d = true ↔ isFinalCap' ac σ) →
        (x, σ') ∈ (fl4FinaliseCap (Z := Unit) ac d σ).1 → SchedValidA σ') :
    FinHookKA st k ar Z.th OS fl4FinaliseCap
      (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
      (DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0) Rd Rz := by
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf
  have hW0 := hW
  obtain ⟨⟨sc, X, sv⟩, T⟩ := hW0
  refine WP.spec_mono (H' s a σ G sl c ac f D ⟨⟨⟨sc, X⟩, T⟩, sv⟩ hsl hc hk hg hac hf) ?_
  rintro r ⟨h1, h2, h3, σ', G', ⟨d, hd, hmem⟩, D', hc', hoth, ⟨hWn, hWx⟩, hRd, hRz⟩
  refine ⟨h1, h2, h3, σ', G', ⟨d, hd, hmem⟩, D', hc', hoth, ⟨fun h => ?_, fun h => ?_⟩, hRd, hRz⟩
  · obtain ⟨⟨⟨sc', X'⟩, T'⟩, sv'⟩ := hWn h
    exact ⟨⟨sc', X', sv'⟩, T'⟩
  · obtain ⟨⟨sc', X'⟩, T'⟩ := hWx h
    exact ⟨⟨sc', X', hS s a σ G sl c ac D hW hsl hc hk hac d _ σ' hd hmem⟩, T'⟩

/-- **The Thread hook at `DelWTopA`**, from `finHookThreadA`. -/
theorem finHookThreadSvA
    (H' : FinHookKA st .thread ar Z.th OS fl4FinaliseCap
      (fun s a σ G => (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st (J7R2A st ar ipa))) s a σ G ∧ DelPpTimeA Clock a σ) ∧ SchedValidA σ)
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st J7R2tA)) s a σ G ∧ DelPpTimeA Clock a σ) Rd Rz) :
    FinHookKA st .thread ar Z.th OS fl4FinaliseCap
      (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
      (DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0) Rd Rz := by
  refine FinHookKA.topSvA H' ?_
  intro s a σ G sl c ac D hW hsl hc hk hac d x σ' hd hmem
  obtain ⟨t, rfl⟩ : ∃ t, c = .Thread t := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, rfl⟩
  have eac : ac = .threadCap (specPtr t) := (show absCapA (.Thread t) = ac from hac).symm
  rw [eac] at hmem
  obtain ⟨⟨-, ⟨⟨Q, R, hw, Ac, Bf, stack, J, -⟩, -⟩, sv⟩, -⟩ := hW
  exact threadFin_schedValid (specPtr t) d σ ⟨sv, rqDomPrio_of_schedA J.sr⟩ (x, σ') hmem

end

end

end Fl4ProofsA64.P3
