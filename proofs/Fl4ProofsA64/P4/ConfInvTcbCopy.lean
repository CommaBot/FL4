/-
P4 (DESIGN.md §9), confidentiality **C4 invoke, TCB: `copyRegisters`** (`invokeTcb`, l4v `copy_registers_reads_respects`) without `suspend` / `restart` (`suspendSource = resumeTarget = false`)
and with `src ≠ dest`.

The destination's context is rewritten register by register from the source's (`mapMx`: each step reads the source's register through `asUser` and writes the
sanitised value into the destination's), the frame registers first and then `nextIP := faultIP`, then the general-purpose ones; the source's TCB is never written, so
the whole arm is one outcome (`copyRegisters_out`: `cpStep`). Both threads are the subject's (thread caps confer `control`, which stays in one label), so their TCBs are
equal in two related runs and the same TCB is written (`copyRegisters_rr`). **Scope [S]**: `NoSwitch` (C5), `src ≠ dest`, `suspend` / `restart` branches not covered.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfTcbBaseD
import Fl4ProofsA64.P4.ConfInvTcbRegs

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The destination context after writing the sanitised registers `rs` of the source context `us`. -/
def cpFold (b : Bool) (us : UserContext) (rs : List Register) (u : UserContext) : UserContext :=
  rs.foldl (fun v r => setRegUc v r (Fl4SpecA64.sanitiseRegister b r (us.userRegs r))) u

/-- The destination TCB after writing the registers `rs`. -/
def cpT (b : Bool) (xs xd : Tcb) (rs : List Register) : Tcb :=
  { xd with tcbArch := archTcbContextSet (cpFold b (archTcbContextGet xs.tcbArch) rs (archTcbContextGet xd.tcbArch)) xd.tcbArch }

/-- The destination TCB after writing the one register `r`. -/
def cpOne (b : Bool) (xs xd : Tcb) (r : Register) : Tcb :=
  { xd with tcbArch := archTcbContextSet (setRegUc (archTcbContextGet xd.tcbArch) r
    (Fl4SpecA64.sanitiseRegister b r ((archTcbContextGet xs.tcbArch).userRegs r))) xd.tcbArch }

theorem copyLoop_eq {src dest : ObjRef} (hsd : src ≠ dest) (b : Bool) :
    ∀ (rs : List Register) (σ : State DetExt) (xs xd : Tcb), σ.kheap src = some (.tcb xs) → σ.kheap dest = some (.tcb xd) →
      NonDet.mapMx (fun r => (do
          let v ← asUser (Z := DetExt) src (getRegister r)
          asUser dest (setRegister r (Fl4SpecA64.sanitiseRegister b r v)) : SMonad DetExt Unit)) rs σ =
        ({((), updK σ dest (.tcb (cpT b xs xd rs)))}, False)
  | [], σ, xs, xd, hs, hd => by
    unfold NonDet.mapMx
    have : cpT b xs xd [] = xd := rfl
    show (pure () : SMonad DetExt Unit) σ = _
    rw [this, updK_selfD hd]
    rfl
  | r :: rs, σ, xs, xd, hs, hd => by
    unfold NonDet.mapMx
    have step : (do
          let v ← asUser (Z := DetExt) src (getRegister r)
          asUser dest (setRegister r (Fl4SpecA64.sanitiseRegister b r v)) : SMonad DetExt Unit) σ =
        ({((), updK σ dest (.tcb (cpOne b xs xd r)))}, False) := by
      rw [nd_bind_one (asUser_read_eq hs (f := getRegister r) (a := (archTcbContextGet xs.tcbArch).userRegs r) rfl)]
      exact asUser_writeD hd (f := setRegister r (Fl4SpecA64.sanitiseRegister b r ((archTcbContextGet xs.tcbArch).userRegs r)))
        (u := setRegUc (archTcbContextGet xd.tcbArch) r (Fl4SpecA64.sanitiseRegister b r ((archTcbContextGet xs.tcbArch).userRegs r))) rfl
    rw [nd_bind_one' step]
    have hs' : (updK σ dest (.tcb (cpOne b xs xd r))).kheap src = some (.tcb xs) := by
      rw [updK_kheap, Function.update_of_ne hsd]; exact hs
    have hd' : (updK σ dest (.tcb (cpOne b xs xd r))).kheap dest = some (.tcb (cpOne b xs xd r)) := by
      rw [updK_kheap, Function.update_self]
    rw [copyLoop_eq hsd b rs _ xs _ hs' hd', updK_updKD]
    rfl


/-! ### The arm -/

/-- After the frame registers and `nextIP := faultIP`. -/
def pcT (T : Tcb) : Tcb :=
  { T with tcbArch := archTcbContextSet (setRegUc (archTcbContextGet T.tcbArch) .nextIP ((archTcbContextGet T.tcbArch).userRegs .faultIP)) T.tcbArch }

def cpT1 (b : Bool) (xs xd : Tcb) (tf : Bool) : Tcb := if tf then pcT (cpT b xs xd frame_registers) else xd
def cpT2 (b : Bool) (xs T : Tcb) (ti : Bool) : Tcb := if ti then cpT b xs T gp_registers else T

/-- The destination TCB after `copyRegisters`. -/
def cpTcb (xs xd : Tcb) (tf ti : Bool) : Tcb :=
  cpT2 (decide (xd.tcbArch.tcbVcpu ≠ none)) xs (cpT1 (decide (xd.tcbArch.tcbVcpu ≠ none)) xs xd tf) ti

def cpStep (σ : State DetExt) (dest : ObjRef) (xs xd : Tcb) (tf ti : Bool) : State DetExt :=
  if dest = σ.curThread then schedUpd (updK σ dest (.tcb (cpTcb xs xd tf ti))) .chooseNewThread
  else updK σ dest (.tcb (cpTcb xs xd tf ti))

theorem frame_phase {σ : State DetExt} {src dest : ObjRef} (hsd : src ≠ dest) (b : Bool) {xs xd : Tcb} (hs : σ.kheap src = some (.tcb xs))
    (hd : σ.kheap dest = some (.tcb xd)) (tf : Bool) :
    (NonDet.when tf (do
        NonDet.mapMx (fun r => (do
          let v ← asUser (Z := DetExt) src (getRegister r)
          asUser dest (setRegister r (Fl4SpecA64.sanitiseRegister b r v)) : SMonad DetExt Unit)) frame_registers
        let pc ← asUser dest getRestartPC
        asUser dest (setNextPC pc)) : SMonad DetExt Unit) σ = ({((), updK σ dest (.tcb (cpT1 b xs xd tf)))}, False) := by
  unfold NonDet.when cpT1
  by_cases h : tf = true
  · rw [if_pos h, if_pos h]
    rw [nd_bind_one (copyLoop_eq hsd b frame_registers σ xs xd hs hd)]
    have hd1 : (updK σ dest (.tcb (cpT b xs xd frame_registers))).kheap dest = some (.tcb (cpT b xs xd frame_registers)) := by
      rw [updK_kheap, Function.update_self]
    rw [nd_bind_one (asUser_read_eq hd1 (f := getRestartPC) (a := (archTcbContextGet (cpT b xs xd frame_registers).tcbArch).userRegs .faultIP) rfl)]
    rw [asUser_writeD hd1 (f := setNextPC ((archTcbContextGet (cpT b xs xd frame_registers).tcbArch).userRegs .faultIP))
      (u := setRegUc (archTcbContextGet (cpT b xs xd frame_registers).tcbArch) .nextIP
        ((archTcbContextGet (cpT b xs xd frame_registers).tcbArch).userRegs .faultIP)) rfl, updK_updKD]
    rfl
  · rw [if_neg h, if_neg h]
    erw [updK_selfD hd]
    rfl

theorem int_phase {σ : State DetExt} {src dest : ObjRef} (hsd : src ≠ dest) (b : Bool) {xs T : Tcb} (hs : σ.kheap src = some (.tcb xs))
    (hd : σ.kheap dest = some (.tcb T)) (ti : Bool) :
    (NonDet.when ti (NonDet.mapMx (fun r => (do
          let v ← asUser (Z := DetExt) src (getRegister r)
          asUser dest (setRegister r (Fl4SpecA64.sanitiseRegister b r v)) : SMonad DetExt Unit)) gp_registers) : SMonad DetExt Unit) σ =
      ({((), updK σ dest (.tcb (cpT2 b xs T ti)))}, False) := by
  unfold NonDet.when cpT2
  by_cases h : ti = true
  · rw [if_pos h, if_pos h]
    exact copyLoop_eq hsd b gp_registers σ xs T hs hd
  · rw [if_neg h, if_neg h]
    erw [updK_selfD hd]
    rfl


theorem copyRegisters_out {σ : State DetExt} {dest src : ObjRef} {xs xd : Tcb} {tf ti : Bool} {a : ArchCopyRegisterSets} (hsd : src ≠ dest)
    (hs : σ.kheap src = some (.tcb xs)) (hd : σ.kheap dest = some (.tcb xd)) (hns : NoSwitch σ) :
    ExceptT.run (invokeTcb (Z := DetExt) (.copyRegisters dest src false false tf ti a)) σ =
      ({(Except.ok [], cpStep σ dest xs xd tf ti)}, False) := by
  have hc : ∀ o, (updK σ dest o).curThread = σ.curThread := fun _ => rfl
  have key : ∀ o, rescheduleRequired (Z := DetExt) (updK σ dest o) = ({((), schedUpd (updK σ dest o) .chooseNewThread)}, False) :=
    fun o => rescheduleRequired_eq (fun p => hns p)
  have hs1 : (updK σ dest (.tcb (cpT1 (decide (xd.tcbArch.tcbVcpu ≠ none)) xs xd tf))).kheap src = some (.tcb xs) := by
    rw [updK_kheap, Function.update_of_ne hsd]; exact hs
  have hd1 : (updK σ dest (.tcb (cpT1 (decide (xd.tcbArch.tcbVcpu ≠ none)) xs xd tf))).kheap dest =
      some (.tcb (cpT1 (decide (xd.tcbArch.tcbVcpu ≠ none)) xs xd tf)) := by
    rw [updK_kheap, Function.update_self]
  unfold invokeTcb
  show NonDet.bind _ (fun a => NonDet.pure (Except.ok a)) σ = _
  have hm : (do
        NonDet.when false (suspend (Z := DetExt) src)
        NonDet.when false (restart (Z := DetExt) dest)
        let sanitiseInfo ← archGetSanitiseRegisterInfo (Z := DetExt) dest
        NonDet.when tf <| do
          NonDet.mapMx (fun r => (do
            let v ← asUser (Z := DetExt) src (getRegister r)
            asUser dest (setRegister r (Fl4SpecA64.sanitiseRegister sanitiseInfo r v)) : SMonad DetExt Unit)) frame_registers
          let pc ← asUser dest getRestartPC
          asUser dest <| setNextPC pc
        NonDet.when ti <| NonDet.mapMx (fun r => (do
            let v ← asUser (Z := DetExt) src (getRegister r)
            asUser dest (setRegister r (Fl4SpecA64.sanitiseRegister sanitiseInfo r v)) : SMonad DetExt Unit)) gpRegisters
        let cur ← NonDet.gets fun s : State DetExt => s.curThread
        archPostModifyRegisters cur dest
        NonDet.when (dest = cur) rescheduleRequired
        return [] : SMonad DetExt (List Data)) σ = ({([], cpStep σ dest xs xd tf ti)}, False) := by
    have wf : ∀ m : SMonad DetExt Unit, NonDet.when false m = (pure () : SMonad DetExt Unit) := fun m => by
      unfold NonDet.when; rw [if_neg (by decide)]; rfl
    simp only [wf]
    erw [nd_pure_bind', nd_pure_bind']
    rw [nd_bind_one (archGetSanitise_eq hd)]
    erw [nd_bind_one (frame_phase hsd (decide (xd.tcbArch.tcbVcpu ≠ none)) hs hd tf)]
    erw [nd_bind_one (int_phase hsd (decide (xd.tcbArch.tcbVcpu ≠ none)) hs1 hd1 ti)]
    rw [nd_gets_bind]
    unfold archPostModifyRegisters
    erw [nd_pure_bind']
    have hc2 : ∀ (τ : State DetExt) o, (updK τ dest o).curThread = τ.curThread := fun _ _ => rfl
    unfold NonDet.when cpStep cpTcb
    simp only [updK_updKD, hc2]
    by_cases h : dest = σ.curThread
    · rw [if_pos h, if_pos h, nd_bind_one (key _)]
      rfl
    · rw [if_neg h, if_neg h]
      erw [nd_pure_bind']
      rfl
  rw [nd_bind_one' hm]
  rfl


/-- **`copyRegisters` respects reads**: both threads are the subject's, so the same TCB is written. -/
theorem copyRegisters_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {dest src : ObjRef} (hd : aag.objAbs dest = aag.subject) (hsr : aag.objAbs src = aag.subject) {xs xd xs' xd' : Tcb}
    (hks : s.kheap src = some (.tcb xs)) (hkd : s.kheap dest = some (.tcb xd)) (hks' : t.kheap src = some (.tcb xs'))
    (hkd' : t.kheap dest = some (.tcb xd')) (tf ti : Bool) :
    ReadsEquiv aag (cpStep s dest xs xd tf ti) (cpStep t dest xs' xd' tf ti) ∧
      AffectsEquiv aag l (cpStep s dest xs xd tf ti) (cpStep t dest xs' xd' tf ti) := by
  have e1 := kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned hsr) : aag.canRead src ∨ aag.canAffect l src)
  have e2 := kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned hd) : aag.canRead dest ∨ aag.canAffect l dest)
  rw [hks, hks'] at e1
  rw [hkd, hkd'] at e2
  obtain rfl : xs = xs' := by simpa using e1
  obtain rfl : xd = xd' := by simpa using e2
  have W := write2_equiv hI hA dest (NonArch.tcb (cpTcb xs xd tf ti)) (NonArch.tcb (cpTcb xs xd tf ti)) (fun _ => rfl)
  unfold cpStep
  rw [← hI.curThread]
  by_cases h : dest = s.curThread
  · rw [if_pos h, if_pos h]
    exact ⟨W.1.schedUpd_same _, W.2.schedUpd_any _ _⟩
  · rw [if_neg h, if_neg h]
    exact W

end

end Fl4ProofsA64.P4
