/-
P4 (DESIGN.md §9), x86_64 confidentiality **W15 S2, Tier A (1/2): the first-phase invocation at the root-thread pair is the identity** (`ConfEntryInvIdX`,
over `ConfEntryRecvPreX`; prefix `cewi_`).

`SysReplyRecv`, `SysNBSendRecv` and `SysNBSendWait` run `handleInvocation false false true true cptr` (non-calling, **non-blocking**, first phase) and then
`handleRecv`. The root thread's capability space holds only null, CNode, thread and scheduling-context caps (`capAt1`): at the first phase every one of them is
refused by `fl4DecodeInvocation` (`invalidCapability`), and with `blocking = false` / `calling = false` neither the lookup-fault arm nor the error arm writes.
So whatever the cap register names (no register fact is needed), the invocation is the identity:
* `cewi_NK s`: every slot of `s` holds a null / CNode / thread / scheduling-context cap (a view of the heap; `σ1` has it by `capAt1`, the `FaultIP` write and
  the clock/budget stages keep it, `cewi_nk_R` moves it along the lockstep relation); `cewi_noEp_of_nk` gives `cewz_NoEp`.
* `cewi_lcs`: a successful `lookupCapAndSlot` returns the cap of a slot. `cewi_dec`: the first-phase decode of such a cap is `throwError`.
* **`cewi_inv_id`**: every outcome of `fl4HandleInvocationR rep false false true true cptr` at an `NK` state is `(ok (), s)`.
Named premises: none. No [J]/[W]. New module.
-/
import Fl4Proofs.P4.ConfEntryRecvPreX
import Fl4Proofs.P4.AcShellS3b

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

section
variable {Z : Type} [StateExt Z]

/-- The caps a first-phase invocation refuses. -/
def cewi_Kind (c : Cap) : Prop :=
  c = .nullCap ∨ (∃ a b g, c = .cnodeCap a b g) ∨ (∃ p, c = .threadCap p) ∨ ∃ p z, c = .schedContextCap p z

/-- **Every slot holds a null / CNode / thread / scheduling-context cap.** -/
def cewi_NK (s : State Z) : Prop := ∀ p cref c, capOpt (s.kheap p) cref = some c → cewi_Kind c

theorem cewi_noEp_of_nk {s : State Z} (h : cewi_NK s) : cewz_NoEp s := by
  intro p cref c hc
  rcases h p cref c hc with rfl | ⟨a, b, g, rfl⟩ | ⟨q, rfl⟩ | ⟨q, z, rfl⟩ <;> rintro (⟨e, b', R, h⟩ | ⟨n, b', R, h⟩) <;> cases h

/-- `NK` moves along the lockstep relation. -/
theorem cewi_nk_R {s t : State Z} (h : cewx2_R s t) (hN : cewi_NK s) : cewi_NK t := by
  obtain ⟨a, r, rfl⟩ := h
  intro p cref c hc
  apply hN p cref c
  have : capOpt ((cewx2_Ψ a r s).kheap p) cref = capOpt (s.kheap p) cref := by
    show capOpt (cewx2_arch a s.kheap p) cref = _
    unfold cewx2_arch
    rcases hk : s.kheap idT.bv with _ | ko
    · simp only [hk]
    · cases ko with
      | tcb tc =>
        simp only [hk]
        by_cases e : p = idT.bv
        · subst e; rw [Function.update_self, hk]; rfl
        · rw [Function.update_of_ne e]
      | _ => simp only [hk]
  rwa [this] at hc

/-- The `FaultIP` write keeps `NK` (it keeps the capability view of the heap). -/
theorem cewi_nk_fip {σ w : State Unit} (hN : cewi_NK σ)
    (hw : ((), w) ∈ (fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1) : cewi_NK w := by
  intro p cref c h
  apply hN p cref c
  have e := SInvV.hV_cap ((SInvV.hv_fl4SyscallFaultIP (P := fun x => SInvV.hV x = SInvV.hV σ) σ.curThread) σ rfl _ hw) p cref
  rw [e] at h
  exact h

/-- `NK` at the root-thread witness `σ1`. -/
theorem cewi_nk_one : cewi_NK JBootQ.σ1 := by
  intro p cref c h
  rw [Fl4Proofs.P3.VmFin.capOpt_eq_capAt] at h
  rcases capAt1 h with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))

/-- A successful `lookupCapAndSlot` returns the cap of a slot. -/
theorem cewi_lcs {σ : State Z} {t : ObjRef} {cptr : CapRef} {c : Cap} {sl : CslotPtr} {s' : State Z}
    (h : (Except.ok (c, sl), s') ∈ ((lookupCapAndSlot t cptr : LFMonad Z (Cap × CslotPtr)) σ).1) :
    capOpt (σ.kheap sl.1) sl.2 = some c := by
  unfold lookupCapAndSlot at h
  rcases bindE_mem h with ⟨p, s1, h1, h2⟩ | ⟨e, s1, _, h2⟩
  swap
  · simp at h2
  have e1 : s1 = σ := (roLookupSlot (Z := Z) t cptr).ro σ _ h1
  rw [e1] at h2
  obtain ⟨slot, cr⟩ := p
  dsimp only at h2
  rcases bindE_mem h2 with ⟨a, s2, ha, h3⟩ | ⟨e, s2, _, h3⟩
  swap
  · simp at h3
  obtain ⟨a', s2', ga, e2⟩ := liftE_mem ha
  obtain ⟨hc, -⟩ := cewz_getCap ga
  have ea : a = a' := Except.ok.inj (Prod.mk.inj e2).1
  have h4 := returnOkE_mem h3
  have h5 : c = a ∧ sl = slot := by
    have := (Prod.mk.inj h4).1
    obtain ⟨h6, h7⟩ := Prod.mk.inj (Except.ok.inj this)
    exact ⟨h6, h7⟩
  obtain ⟨rfl, rfl⟩ := h5
  rw [ea]
  exact hc

/-- The first-phase decode of a refused cap is `throwError`. -/
theorem cewi_dec {c : Cap} (hc : cewi_Kind c) (l : Data) (args : List Data) (ci : CapRef) (sl : CslotPtr)
    (ex : List (Cap × CslotPtr)) (buf : Option ObjRef) :
    fl4DecodeInvocation (Z := Z) true l args ci sl c ex buf = NonDetE.throwError (.invalidCapability 0) := by
  rcases hc with rfl | ⟨a, b, g, rfl⟩ | ⟨p, rfl⟩ | ⟨p, z, rfl⟩ <;> rfl

end

/-- **The first-phase, non-blocking, non-calling invocation is the identity at an `NK` state** (module docstring). -/
theorem cewi_inv_id {rep : Bool} {σ : State Unit} (hN : cewi_NK σ) (cptr : CapRef) :
    ∀ y ∈ ((fl4HandleInvocationR rep false false true true cptr : PMonad Unit Unit) σ).1, y = (Except.ok (), σ) := by
  intro y hy
  unfold fl4HandleInvocationR at hy
  rcases bindE_mem hy with ⟨thread, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h1; simp at e'
  obtain ⟨a1, s1', g1, e1⟩ := liftE_mem h1
  have e1a : a1 = σ.curThread ∧ s1' = σ := by
    have : (a1, s1') = (σ.curThread, σ) := g1
    exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
  have et : thread = σ.curThread := (Except.ok.inj (Prod.mk.inj e1).1).trans e1a.1
  have es1 : s1 = σ := (Prod.mk.inj e1).2.trans e1a.2
  rw [et, es1] at h2
  clear h1 g1 e1 e1a et es1
  rcases bindE_mem h2 with ⟨info, s2, h3, h4⟩ | ⟨e, s2, h3, h4⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h3; simp at e'
  have es2 : s2 = σ := by
    obtain ⟨a, s', g, e⟩ := liftE_mem h3
    exact (Prod.mk.inj e).2.trans ((roGetMessageInfo σ.curThread).ro σ _ g)
  rw [es2] at h4
  clear h2 h3 es2
  unfold syscall at h4
  rcases bindE_mem h4 with ⟨rf, s3, h5, h6⟩ | ⟨e, s3, h5, h6⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h5; simp at e'
  obtain ⟨rf', s3', g5, e5⟩ := liftE_mem h5
  have erf : rf = rf' := Except.ok.inj (Prod.mk.inj e5).1
  have es3 : s3 = s3' := (Prod.mk.inj e5).2
  rw [← erf, ← es3] at g5
  clear h4 h5 e5 erf es3
  have L0 : IsROE (do
      let (cap, slot) ← capFaultOnFailure (ofBl cptr) false <| lookupCapAndSlot σ.curThread cptr
      let buffer ← NonDetE.liftE <| lookupIpcBuffer false σ.curThread
      let extracaps ← lookupExtraCaps σ.curThread buffer info
      NonDetE.returnOk (slot, cap, extracaps, buffer) :
      FMonad Unit (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)) := by
    have : IsRO (lookupIpcBuffer false σ.curThread : SMonad Unit (Option ObjRef)) := lookupIpcBuffer_ro _ _
    roe
  have es3 : s3 = σ := L0.ro σ _ g5
  rw [es3] at h6 g5
  clear es3
  cases rf with
  | error f =>
    obtain ⟨a, s', g, e⟩ := liftE_mem h6
    have g' : (a, s') = ((), σ) := by
      have : (a, s') ∈ ((NonDet.pure () : SMonad Unit Unit) σ).1 := by simpa [NonDet.when] using g
      exact this
    rw [e, (Prod.mk.inj g').1, (Prod.mk.inj g').2]
  | ok a =>
    obtain ⟨slot, cap, extracaps, buffer⟩ := a
    have hK : cewi_Kind cap := by
      rcases bindE_mem g5 with ⟨⟨c1, sl1⟩, t1, k1, k2⟩ | ⟨e, t1, k1, k2⟩
      swap
      · cases (Prod.mk.inj k2).1
      have et1 : t1 = σ := (roeCapFault (ofBl cptr) false (lookupCapAndSlot σ.curThread cptr)).ro σ _ k1
      rw [et1] at k1 k2
      have kc : (Except.ok (c1, sl1), σ) ∈
          ((lookupCapAndSlot σ.curThread cptr : LFMonad Unit (Cap × CslotPtr)) σ).1 :=
        capFault_ok_mem k1
      have hc1 := cewi_lcs kc
      rcases bindE_mem k2 with ⟨buf, t2, k3, k4⟩ | ⟨e, t2, k3, k4⟩
      swap
      · cases (Prod.mk.inj k4).1
      have et2 : t2 = σ := by
        obtain ⟨b, s', g, e⟩ := liftE_mem k3
        exact (Prod.mk.inj e).2.trans ((lookupIpcBuffer_ro false σ.curThread).ro σ _ g)
      rw [et2] at k4
      rcases bindE_mem k4 with ⟨ex, t3, k5, k6⟩ | ⟨e, t3, k5, k6⟩
      swap
      · cases (Prod.mk.inj k6).1
      have er := returnOkE_mem k6
      have er1 := Except.ok.inj (Prod.mk.inj er).1
      have : cap = c1 := (Prod.mk.inj (Prod.mk.inj er1).2).1
      rw [this]
      exact hN _ _ _ hc1
    dsimp only at h6
    rcases bindE_mem h6 with ⟨re, s4, h7, h8⟩ | ⟨e, s4, h7, h8⟩
    swap
    · obtain ⟨_, _, _, e'⟩ := liftE_mem h7; simp at e'
    obtain ⟨re', s4', g7, e7⟩ := liftE_mem h7
    have ere : re = re' := Except.ok.inj (Prod.mk.inj e7).1
    have es4 : s4 = s4' := (Prod.mk.inj e7).2
    rw [← ere, ← es4] at g7
    clear h6 h7 e7 ere es4
    rcases bindE_mem g7 with ⟨args, t1, k1, k2⟩ | ⟨e, t1, k1, k2⟩
    swap
    · obtain ⟨_, _, _, e'⟩ := liftE_mem k1; simp at e'
    have et1 : t1 = σ := by
      obtain ⟨b, s', g, e⟩ := liftE_mem k1
      exact (Prod.mk.inj e).2.trans ((getMrs_ro σ.curThread buffer info).ro σ _ g)
    rw [et1] at k2
    rw [cewi_dec hK] at k2
    have k3 := throwE_mem k2
    cases re with
    | ok oper => cases (Prod.mk.inj k3).1
    | error err =>
      obtain ⟨a, s', g, e⟩ := liftE_mem h8
      have g' : (a, s') = ((), s4) := by
        have : (a, s') ∈ ((NonDet.pure () : SMonad Unit Unit) s4).1 := by simpa [NonDet.when] using g
        exact this
      rw [e, (Prod.mk.inj g').1, (Prod.mk.inj g').2, (Prod.mk.inj k3).2]

end

end Fl4Proofs.P4
