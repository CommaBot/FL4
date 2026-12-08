/-
P4 (DESIGN.md §9), confidentiality **C4, `perform_invocation`, `invokeTCB`: the dispatch (first slice)** on `State DetExt`.

`TcbCov` is the arms of `invokeTcb` proved here: `suspend`, `resume` (`restart`) and `notificationControl` (bind / unbind). Each arm is a `PerfArm`
(`ConfInvTop`): equal result lists, `ReadsEquiv`, `AffectsEquiv`. The thread is the subject's (`canRead`, from the thread cap's `control`), and the arms keep their
scope premises from `suspend_reads_respects` / `restart_reads_respects`: `hkeep` [P] (`cancelIpc` keeps the TCB and its context). The other arms
(`threadControlCaps` / `threadControlSched` stages, `copyRegisters`, `writeRegisters`, `setTLSBase`, ...) are the next slices.
-/
import Fl4ProofsA64.P4.ConfInvTop
import Fl4ProofsA64.P4.ConfInvTcbSusp
import Fl4ProofsA64.P4.ConfInvTcbRestart
import Fl4ProofsA64.P4.ConfInvTcbNtfn
import Fl4ProofsA64.P4.ConfInvTcbCopy

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The arms of `invokeTcb` covered so far. -/
def TcbCov (aag : PASA L) : TcbInvocation → Prop
  | .suspend t => aag.canRead t
  | .resume t => aag.canRead t
  | .notificationControl t _ => aag.objAbs t = aag.subject
  | .setTLSBase t _ => aag.objAbs t = aag.subject
  | .readRegisters t false _ _ => aag.objAbs t = aag.subject
  | .writeRegisters t false _ _ => aag.objAbs t = aag.subject
  | .copyRegisters d s false false _ _ _ => aag.objAbs d = aag.subject ∧ aag.objAbs s = aag.subject ∧ s ≠ d
  | _ => False

/-- **`invokeTcb suspend`** (`hkeep` [P], as `suspend_reads_respects`). -/
theorem perf_tcb_suspend (aag : PASA L) (l : L) (block call canDonate : Bool) {t : ObjRef} (hsub : aag.canRead t)
    (hkeep : ∀ s, CancelPre aag t s → ∀ r ∈ ((cancelIpc t : SMonad DetExt Unit) s).1, SuspPre t r.2) :
    PerfArm aag l (CancelPre aag t) (performInvocation block call canDonate (.invokeTCB (.suspend t))) := by
  intro s s' hI hA hs hs'
  exact perfLiftRet_rr aag l (n := suspend t) fun x hx y hy =>
    let h := suspend_reads_respects aag l t hsub hkeep s s' hI hA hs hs' x hx y hy
    ⟨h.2.1, h.2.2⟩

/-- **`invokeTcb resume`** (`restart`; `hkeep` [P], as `restart_reads_respects`). -/
theorem perf_tcb_resume (aag : PASA L) (l : L) (block call canDonate : Bool) {t : ObjRef} (hsub : aag.canRead t)
    (hkeep : ∀ s x, s.kheap t = some (.tcb x) → (¬runnable x.tcbState = true ∧ ¬idle x.tcbState) → CancelPre aag t s →
      ∀ r ∈ ((cancelIpc t : SMonad DetExt Unit) s).1, RestPre aag t x.tcbSchedContext r.2) :
    PerfArm aag l (fun s => ∃ x, s.kheap t = some (.tcb x) ∧ ((¬runnable x.tcbState = true ∧ ¬idle x.tcbState) → CancelPre aag t s))
      (performInvocation block call canDonate (.invokeTCB (.resume t))) := by
  intro s s' hI hA hs hs'
  exact perfLiftRet_rr aag l (n := restart t) fun x hx y hy =>
    let h := restart_reads_respects aag l t hsub hkeep s s' hI hA hs hs' x hx y hy
    ⟨h.2.1, h.2.2⟩

/-- **`invokeTcb notificationControl`** (bind / unbind the thread's notification). -/
theorem perf_tcb_ntfn (aag : PASA L) (l : L) (block call canDonate : Bool) {t : ObjRef} (hs : aag.objAbs t = aag.subject) (n : Option ObjRef) :
    PerfArm aag l (fun _ => True) (performInvocation block call canDonate (.invokeTCB (.notificationControl t n))) := by
  intro s s' hI hA _ _
  cases n with
  | none => exact perfLiftRet_rr aag l (n := unbindNotification t) fun x hx y hy => unbindNotification_rr aag l hI hA hs hx hy
  | some p => exact perfLiftRet_rr aag l (n := bindNotification t p) fun x hx y hy => bindNotification_rr aag l hI hA hs hx hy

/-- **`invokeTcb setTLSBase`**: the thread is the subject's, present, [S] `NoSwitch`. -/
theorem perf_tcb_tls (aag : PASA L) (l : L) (block call canDonate : Bool) {t : ObjRef} (v : Word) (hown : aag.objAbs t = aag.subject) :
    PerfArm aag l (fun s => (∃ x, s.kheap t = some (.tcb x)) ∧ NoSwitch s)
      (performInvocation block call canDonate (.invokeTCB (.setTLSBase t v))) := by
  intro s s' hI hA ⟨⟨xs, hks⟩, ns⟩ ⟨⟨xt, hkt⟩, nt⟩ a ha b hb
  have ha' : a ∈ (ExceptT.run (invokeTcb (Z := DetExt) (.setTLSBase t v)) s).1 := ha
  have hb' : b ∈ (ExceptT.run (invokeTcb (Z := DetExt) (.setTLSBase t v)) s').1 := hb
  rw [setTLSBase_out hks ns] at ha'
  rw [setTLSBase_out hkt nt] at hb'
  obtain rfl := Set.mem_singleton_iff.mp ha'
  obtain rfl := Set.mem_singleton_iff.mp hb'
  exact ⟨rfl, setTLSBase_rr aag l hI hA hown hks hkt ns nt⟩

/-- **`invokeTcb readRegisters`** (no suspend): the same registers are read in two related runs. -/
theorem perf_tcb_read (aag : PASA L) (l : L) (block call canDonate : Bool) {t : ObjRef} (n : Word) (ar : ArchCopyRegisterSets)
    (hown : aag.objAbs t = aag.subject) :
    PerfArm aag l (fun s => ∃ x, s.kheap t = some (.tcb x))
      (performInvocation block call canDonate (.invokeTCB (.readRegisters t false n ar))) := by
  intro s s' hI hA ⟨xs, hks⟩ ⟨xt, hkt⟩ a ha b hb
  have ha' : a ∈ (ExceptT.run (invokeTcb (Z := DetExt) (.readRegisters t false n ar)) s).1 := ha
  have hb' : b ∈ (ExceptT.run (invokeTcb (Z := DetExt) (.readRegisters t false n ar)) s').1 := hb
  rw [readRegisters_out hks] at ha'
  rw [readRegisters_out hkt] at hb'
  obtain rfl := Set.mem_singleton_iff.mp ha'
  obtain rfl := Set.mem_singleton_iff.mp hb'
  have e := kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned hown) : aag.canRead t ∨ aag.canAffect l t)
  rw [hks, hkt] at e
  obtain rfl : xs = xt := by simpa using e
  exact ⟨rfl, hI, hA⟩

/-- **`invokeTcb writeRegisters`** (no resume): [S] `NoSwitch`. -/
theorem perf_tcb_write (aag : PASA L) (l : L) (block call canDonate : Bool) {t : ObjRef} (vs : List Word) (ar : ArchCopyRegisterSets)
    (hown : aag.objAbs t = aag.subject) :
    PerfArm aag l (fun s => (∃ x, s.kheap t = some (.tcb x)) ∧ NoSwitch s)
      (performInvocation block call canDonate (.invokeTCB (.writeRegisters t false vs ar))) := by
  intro s s' hI hA ⟨⟨xs, hks⟩, ns⟩ ⟨⟨xt, hkt⟩, nt⟩ a ha b hb
  have ha' : a ∈ (ExceptT.run (invokeTcb (Z := DetExt) (.writeRegisters t false vs ar)) s).1 := ha
  have hb' : b ∈ (ExceptT.run (invokeTcb (Z := DetExt) (.writeRegisters t false vs ar)) s').1 := hb
  rw [writeRegisters_out hks ns] at ha'
  rw [writeRegisters_out hkt nt] at hb'
  obtain rfl := Set.mem_singleton_iff.mp ha'
  obtain rfl := Set.mem_singleton_iff.mp hb'
  exact ⟨rfl, writeRegisters_rr aag l hI hA hown hks hkt⟩

/-- **`invokeTcb copyRegisters`** (no suspend, no resume): [S] `NoSwitch`; source and destination distinct, both the subject's. -/
theorem perf_tcb_copy (aag : PASA L) (l : L) (block call canDonate : Bool) {d src : ObjRef} (tf ti : Bool) (ar : ArchCopyRegisterSets)
    (hd : aag.objAbs d = aag.subject) (hsr : aag.objAbs src = aag.subject) (hne : src ≠ d) :
    PerfArm aag l (fun s => (∃ x, s.kheap src = some (.tcb x)) ∧ (∃ x, s.kheap d = some (.tcb x)) ∧ NoSwitch s)
      (performInvocation block call canDonate (.invokeTCB (.copyRegisters d src false false tf ti ar))) := by
  intro s s' hI hA ⟨⟨xs, hks⟩, ⟨xd, hkd⟩, ns⟩ ⟨⟨xs', hks'⟩, ⟨xd', hkd'⟩, nt⟩ a ha b hb
  have ha' : a ∈ (ExceptT.run (invokeTcb (Z := DetExt) (.copyRegisters d src false false tf ti ar)) s).1 := ha
  have hb' : b ∈ (ExceptT.run (invokeTcb (Z := DetExt) (.copyRegisters d src false false tf ti ar)) s').1 := hb
  rw [copyRegisters_out hne hks hkd ns] at ha'
  rw [copyRegisters_out hne hks' hkd' nt] at hb'
  obtain rfl := Set.mem_singleton_iff.mp ha'
  obtain rfl := Set.mem_singleton_iff.mp hb'
  exact ⟨rfl, copyRegisters_rr aag l hI hA hd hsr hks hkd hks' hkd' tf ti⟩

end

end Fl4ProofsA64.P4
