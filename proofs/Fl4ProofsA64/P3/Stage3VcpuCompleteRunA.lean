/-
P3 (aarch64, A64 P6 guest-A): **the shape of the spec's `complete_run`**.

Split from `P3/Stage3VcpuExitChargeA` so that the guest-resume `finish` (`P3/Stage3KEntryVmCheckA`), which sits below the
fault and interrupt tops, can use it.

* `fl4CompleteRun_cases`: the spec's `complete_run` is a no-op without a run link, and otherwise a `DlA` prefix with exact
  TCB scheduling-context bindings (`SBindA`, `P3/Stage3SchedBindA`) followed by `set_thread_state ct Running`.
* `completeRunPostA`: the caller after `complete_run` is `running` or `restart`, bound to the same SC, the scheduler
  action is unchanged (the caller is schedulable, so `set_thread_state` does not reschedule).

Named premises: none. Moved without change.
-/
import Fl4ProofsA64.P3.Stage3VcpuExitA
import Fl4ProofsA64.P3.Stage3SchedBindA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-! ## `SBindA` across the VCPU operations of `complete_run` -/

section sbind

theorem setObject_bindA (p : ObjRef) (o : KernelObject) (ht : ∀ x, o ≠ .tcb x)
    (hs : ∀ y n, o ≠ .schedContext y n) : BPresA (setObject (Z := Unit) p o) := by
  intro σ r hr
  obtain ⟨-, -, hr2⟩ := setObject_memA hr
  rw [hr2]
  refine ⟨rfl, fun q z hz => ?_, fun q z k hz => ?_⟩
  · by_cases c : q = p
    · subst c
      simp only [Function.update_self, Option.some.injEq] at hz
      exact absurd hz (ht z)
    · exact ⟨z, by simpa [Function.update_of_ne c] using hz, rfl⟩
  · by_cases c : q = p
    · subst c
      simp only [Function.update_self, Option.some.injEq] at hz
      exact absurd hz (hs z k)
    · exact ⟨z, by simpa [Function.update_of_ne c] using hz, rfl, rfl⟩

theorem mapMx_bindA {α : Type} {f : α → SMonad Unit Unit} (h : ∀ a, BPresA (f a)) :
    ∀ l : List α, BPresA (NonDet.mapMx f l)
  | [] => PresR.pure _
  | a :: l => PresR.bind (h a) fun _ => mapMx_bindA h l

instance {α : Type} {f : α → SMonad Unit Unit} [hf : ∀ a, BPresInst (f a)] (l : List α) :
    BPresInst (NonDet.mapMx f l) := ⟨mapMx_bindA (fun a => (hf a).pres) l⟩

instance {γ α : Type} (g : State Unit → γ → Option α) (p : γ) :
    BPresInst (NonDet.getsMap g p : SMonad Unit α) :=
  ⟨PresR.bind (PresR.gets _) fun _ => PresR.assertOpt _⟩

instance (p : ObjRef) : BPresInst (getVcpu (Z := Unit) p) := ⟨by unfold getVcpu; exact BPresInst.pres⟩

instance (p : ObjRef) (v : Vcpu) : BPresInst (setVcpu (Z := Unit) p v) :=
  ⟨by unfold setVcpu; exact setObject_bindA _ _ (fun _ h => nomatch h) (fun _ _ h => nomatch h)⟩

instance (p : ObjRef) (f : Vcpu → Vcpu) : BPresInst (vcpuUpdate (Z := Unit) p f) :=
  ⟨by unfold vcpuUpdate; bpres⟩
instance (p : ObjRef) (f : GicVcpuInterface → GicVcpuInterface) : BPresInst (vgicUpdate (Z := Unit) p f) :=
  ⟨by unfold vgicUpdate; bpres⟩
instance (p : ObjRef) (i : Nat) (v : Virq) : BPresInst (vgicUpdateLr (Z := Unit) p i v) :=
  ⟨by unfold vgicUpdateLr; bpres⟩
instance (p : ObjRef) (r : VCPUReg) : BPresInst (vcpuSaveReg (Z := Unit) p r) :=
  ⟨by unfold vcpuSaveReg; bpres⟩
instance (p : ObjRef) (a b : VCPUReg) : BPresInst (vcpuSaveRegRange (Z := Unit) p a b) :=
  ⟨by unfold vcpuSaveRegRange; bpres⟩
instance (o : Option ObjRef) : BPresInst (disableVirtTimer (Z := Unit) o) :=
  ⟨by unfold disableVirtTimer; bpres⟩
instance (o : Option ObjRef) : BPresInst (vcpuDisable (Z := Unit) o) :=
  ⟨by unfold vcpuDisable; bpres⟩
instance : BPresInst (vcpuInvalidateActive (Z := Unit)) := ⟨by unfold vcpuInvalidateActive; bpres⟩
instance (vb : Option (ObjRef × Bool)) : BPresInst (vcpuSave (Z := Unit) vb) := ⟨by unfold vcpuSave; bpres⟩
instance : BPresInst (vcpuFlush (Z := Unit)) := ⟨by unfold vcpuFlush; bpres⟩
instance (vc : ObjRef) : BPresInst (fl4VcpuFlush (Z := Unit) vc) := ⟨by unfold fl4VcpuFlush; bpres⟩
instance (vc : ObjRef) (f : ExtVcpu → ExtVcpu) : BPresInst (fl4VcpuExtUpdate (Z := Unit) vc f) :=
  ⟨by unfold fl4VcpuExtUpdate; bpres⟩
instance (vc : ObjRef) (i : Nat) : BPresInst (fl4VcpuGet (Z := Unit) vc i) := ⟨by unfold fl4VcpuGet; bpres⟩
instance (p : ObjRef) (k : Nat) (w : Word) : BPresInst (storeWordOffs (Z := Unit) p k w) :=
  ⟨by unfold storeWordOffs; bpres⟩
instance (vc fr : ObjRef) (rs : List Nat) : BPresInst (copyRegsToFrame (Z := Unit) vc fr rs) :=
  ⟨by unfold copyRegsToFrame; bpres⟩
instance (vc fr : ObjRef) (m : Word) : BPresInst (fl4ReadStateToFrame (Z := Unit) vc fr m) :=
  ⟨by unfold fl4ReadStateToFrame; bpres⟩
instance (v : Option ObjRef) :
    TcbBFn (fun tcb : Tcb => { tcb with tcbExt := { tcb.tcbExt with tcbRunVcpu := v } }) := ⟨fun _ => rfl⟩
instance (t : ObjRef) (v : Option ObjRef) : BPresInst (setRunVcpu (Z := Unit) t v) :=
  ⟨by unfold setRunVcpu; bpres⟩
instance (t : ObjRef) : BPresInst (getRunVcpu (Z := Unit) t) := ⟨by unfold getRunVcpu; bpres⟩
instance (t : ObjRef) (i : MessageInfo) : BPresInst (setMessageInfo (Z := Unit) t i) :=
  ⟨by unfold setMessageInfo; bpres⟩

end sbind

/-! ## The shape of the spec's `complete_run` -/

section crShape

/-- A computation that ends in `set_thread_state ct Running`, after a prefix that is a `DlA` step keeping every TCB's
scheduling context. -/
def EndsRunA (ct : ObjRef) (m : SMonad Unit Unit) : Prop :=
  ∀ σ r, r ∈ (m σ).1 → ∃ σ', DlA σ σ' ∧ SBindA σ σ' ∧
    ((), r.2) ∈ (Fl4SpecA64.setThreadState (Z := Unit) ct .running σ').1

theorem EndsRunA.last (ct : ObjRef) : EndsRunA ct (Fl4SpecA64.setThreadState (Z := Unit) ct .running) := by
  intro σ r hr
  rcases r with ⟨⟨⟩, b⟩
  exact ⟨σ, dlA_refl σ, PreO.refl σ, hr⟩

theorem EndsRunA.bind {α : Type} {ct : ObjRef} {m : SMonad Unit α} {f : α → SMonad Unit Unit}
    (hd : NdDlA m) (hb : BPresA m) (hf : ∀ a, EndsRunA ct (f a)) : EndsRunA ct (m >>= f) := by
  intro σ r hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨σ', d, b, h⟩ := hf x.1 x.2 r hr
  exact ⟨σ', dlA_trans (hd σ x hx) d, PreO.trans (hb σ x hx) b, h⟩

/-- The body of `fl4CompleteRun` once the thread has a run link. -/
def crTail (ct : ObjRef) (stop : RunStop) (w1 w2 w3 : Word) (vc : ObjRef) : SMonad Unit Unit := do
  fl4VcpuFlush vc
  let v ← getVcpu vc
  let offset := v.vcpuExt.runOffset
  let outMask := v.vcpuExt.runOutMask
  NonDet.when (outMask ≠ 0) do
    let buf ← getCap (ct, tcbCnodeIndex 2)
    match frameRightsDev buf, stateWindow buf offset with
    | some (R, false), some (some frame) =>
      NonDet.when (R = vmReadWrite) <| fl4ReadStateToFrame vc frame outMask
    | _, _ => pure ()
  fl4VcpuExtUpdate vc fun e => { e with runCaller := none }
  setRunVcpu ct none
  asUser ct (setRegister badge_register 0)
  asUser ct do
    setRegister .x2 stop.word
    setRegister .x3 w1
    setRegister .x4 w2
    setRegister .x5 w3
  setMessageInfo ct ⟨4, 0, 0, 0⟩
  asUser ct do
    let ip ← getRegister nextInstructionRegister
    setRegister faultRegister ip
  setThreadState ct .running

theorem fl4CompleteRun_eq (ct : ObjRef) (stop : RunStop) (w1 w2 w3 : Word) :
    fl4CompleteRun (Z := Unit) ct stop w1 w2 w3 = (getRunVcpu ct >>= fun o =>
      match o with
      | none => pure ()
      | some vc => crTail ct stop w1 w2 w3 vc) := rfl

theorem crTail_ends (ct : ObjRef) (stop : RunStop) (w1 w2 w3 : Word) (vc : ObjRef) :
    EndsRunA ct (crTail ct stop w1 w2 w3 vc) := by
  unfold crTail
  refine EndsRunA.bind (fl4VcpuFlush_dlA _) BPresInst.pres fun _ => ?_
  refine EndsRunA.bind (getVcpu_dlA _) BPresInst.pres fun _ => ?_
  dsimp only
  refine EndsRunA.bind ?_ ?_ fun _ => ?_
  · refine NdDlA.when (NdDlA.bind (getCap_dlA _) fun buf => ?_)
    split
    · exact NdDlA.when (fl4ReadStateToFrame_dlA _ _ _)
    · exact NdDlA.pure _
  · bpres
  refine EndsRunA.bind (fl4VcpuExtUpdate_dlA _ _) BPresInst.pres fun _ => ?_
  refine EndsRunA.bind (setRunVcpu_dlA _ _) BPresInst.pres fun _ => ?_
  refine EndsRunA.bind (asUser_dlA _ _) BPresInst.pres fun _ => ?_
  refine EndsRunA.bind (asUser_dlA _ _) BPresInst.pres fun _ => ?_
  refine EndsRunA.bind (setMessageInfo_dlA _ _) BPresInst.pres fun _ => ?_
  refine EndsRunA.bind (asUser_dlA _ _) BPresInst.pres fun _ => ?_
  exact EndsRunA.last ct

/-- **The spec's `complete_run`**: a no-op without a run link, otherwise a `DlA` prefix keeping every TCB's scheduling
context, then `set_thread_state ct Running`. -/
theorem fl4CompleteRun_cases (ct : ObjRef) (stop : RunStop) (w1 w2 w3 : Word) {σ : State Unit} {x : Tcb}
    (hx : σ.kheap ct = some (.tcb x)) {r : Unit × State Unit}
    (hr : r ∈ (fl4CompleteRun (Z := Unit) ct stop w1 w2 w3 σ).1) :
    (x.tcbExt.tcbRunVcpu = none ∧ r.2 = σ) ∨
    (x.tcbExt.tcbRunVcpu ≠ none ∧ ∃ σ', DlA σ σ' ∧ SBindA σ σ' ∧
      ((), r.2) ∈ (Fl4SpecA64.setThreadState (Z := Unit) ct .running σ').1) := by
  rw [fl4CompleteRun_eq] at hr
  obtain ⟨⟨o, σ1⟩, h1, h2⟩ := mem_bindA.1 hr
  rw [getRunVcpu_eqA hx] at h1
  have e : (o, σ1) = (x.tcbExt.tcbRunVcpu, σ) := h1
  obtain ⟨ho, hs1⟩ := Prod.mk.inj e
  cases o with
  | none =>
    left
    refine ⟨ho.symm, ?_⟩
    obtain rfl : r = ((), σ1) := Set.mem_singleton_iff.1 h2
    exact hs1
  | some vc =>
    right
    refine ⟨(by rw [← ho]; exact fun h => nomatch h), ?_⟩
    have := crTail_ends ct stop w1 w2 w3 vc σ1 r h2
    rw [hs1] at this
    exact this

/-- **The caller after `complete_run`** (module docstring): still bound to the same SC, `running` or `restart`, and the
scheduler action is unchanged. -/
theorem completeRunPostA (ct : ObjRef) (stop : RunStop) (w1 w2 w3 : Word) {σ1 σ2 : State Unit} {x : Tcb}
    (hx : σ1.kheap ct = some (.tcb x)) (hsc : x.tcbSchedContext = some σ1.curSc)
    (hact : ∃ y k, σ1.kheap σ1.curSc = some (.schedContext y k) ∧ scActive y = true)
    (hnr : ct ∉ σ1.releaseQueue)
    (hrun : x.tcbState = .running ∨ x.tcbState = .restart ∨
      (x.tcbState = .ext .runningVM ∧ x.tcbExt.tcbRunVcpu ≠ none))
    (h : ((), σ2) ∈ (fl4CompleteRun (Z := Unit) ct stop w1 w2 w3 σ1).1) :
    σ2.schedulerAction = σ1.schedulerAction ∧ ∃ x2, σ2.kheap ct = some (.tcb x2) ∧
      x2.tcbSchedContext = some σ1.curSc ∧ (x2.tcbState = .running ∨ x2.tcbState = .restart) := by
  rcases fl4CompleteRun_cases ct stop w1 w2 w3 hx h with ⟨hl, e⟩ | ⟨hl, σ', D, B, hs⟩
  · simp only at e
    subst e
    refine ⟨rfl, x, hx, hsc, ?_⟩
    rcases hrun with h | h | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hl h
  · unfold Fl4SpecA64.setThreadState at hs
    obtain ⟨a1, ha1, h2⟩ := mem_bindA.1 hs
    obtain ⟨y, hy, ea⟩ := threadSet_memA _ _ ha1
    unfold Fl4SpecA64.setThreadStateAct at h2
    obtain ⟨d, hd, h2⟩ := mem_bindA.1 h2
    obtain rfl : d = (a1.2.curThread, a1.2) := hd
    obtain ⟨e, he, h2⟩ := mem_bindA.1 h2
    obtain rfl : e = (a1.2.schedulerAction, a1.2) := he
    obtain ⟨f, hf, h2⟩ := mem_bindA.1 h2
    obtain rfl : f = (schedulable ct a1.2, a1.2) := hf
    obtain ⟨x0, hx0, ey⟩ := B.tcb ct y hy
    rw [hx] at hx0
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx0)
    obtain ⟨ysc, k, hk, hao⟩ := hact
    have hne : σ1.curSc ≠ ct := fun e => by rw [e, hx] at hk; cases hk
    have hk' : a1.2.kheap σ1.curSc = some (.schedContext ysc k) := by
      rw [ea]
      show Function.update σ'.kheap ct _ σ1.curSc = _
      rw [Function.update_of_ne hne]
      exact D.scf _ _ _ hk
    have hkt : a1.2.kheap ct = some (.tcb { y with tcbState := .running }) := by
      rw [ea]; exact Function.update_self ..
    have hsch : schedulable ct a1.2 = true :=
      schedulable_of_act ⟨_, σ1.curSc, hkt, ey.trans hsc, ysc, k, hk', hao⟩
        (by rw [ea]; exact fun hm => hnr (D.rel ▸ hm))
        ⟨_, hkt, rfl⟩
    have key : σ2 = a1.2 := by
      unfold NonDet.when at h2
      split at h2
      · rename_i hc
        exact absurd hsch hc.2.2
      · exact (Prod.mk.inj (Set.mem_singleton_iff.1 h2)).2
    rw [key]
    refine ⟨by rw [ea]; exact D.act, _, hkt, ey.trans hsc, Or.inl rfl⟩

end crShape

end

end Fl4ProofsA64.P3
