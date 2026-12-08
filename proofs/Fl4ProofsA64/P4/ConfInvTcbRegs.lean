/-
P4 (DESIGN.md §9), confidentiality **C4 invoke, TCB: the register and field arms** (`invokeTcb`, l4v `invoke_tcb_reads_respects`): `setTLSBase` here; the rest of the arms
(read / write / copy registers, flags) follow the same shape.

An arm is a single outcome (`setTLSBase_out`): the target TCB gets one sanitised register written (`asUser`, `sanitiseRegister` at the target's VCPU link), and when the target is
the current thread `rescheduleRequired` sets the scheduler action to `chooseNewThread`. In two related runs the target is the subject's (a thread cap confers `control`, and
`control` stays in one label), so its TCB is equal; the scheduler action is equal (`ReadsEquiv`).

**Scope [S]**: `NoSwitch` in both runs (the scheduler action is not `switchThread`): `rescheduleRequired` otherwise reads the switch target's context; removed by C5 (as C3d).
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfTcbBaseD
import Fl4ProofsA64.P4.ConfFaultReply
import Fl4ProofsA64.P4.ConfSched
import Fl4ProofsA64.P4.ConfDonate

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

theorem archGetSanitise_eq {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    archGetSanitiseRegisterInfo (Z := DetExt) t σ = ({(decide (x.tcbArch.tcbVcpu ≠ none), σ)}, False) := by
  unfold archGetSanitiseRegisterInfo
  rw [nd_bind_one (show archThreadGet (Z := DetExt) ArchTcb.tcbVcpu t σ = ({(x.tcbArch.tcbVcpu, σ)}, False) by
    unfold archThreadGet
    rw [nd_bind_one (Fl4ProofsA64.P3.Notif.getTcb_eq hk)]
    rfl)]
  rfl

/-- The TCB after `setTLSBase`'s register write. -/
def tlsTcb (x : Tcb) (v : Word) : Tcb :=
  { x with tcbArch := archTcbContextSet (setRegUc (archTcbContextGet x.tcbArch) tlsBaseRegister
    (Fl4SpecA64.sanitiseRegister (decide (x.tcbArch.tcbVcpu ≠ none)) tlsBaseRegister v)) x.tcbArch }

/-- The state after `setTLSBase tcb v`. -/
def tlsStep (σ : State DetExt) (tcb : ObjRef) (x : Tcb) (v : Word) : State DetExt :=
  if tcb = σ.curThread then schedUpd (updK σ tcb (.tcb (tlsTcb x v))) .chooseNewThread else updK σ tcb (.tcb (tlsTcb x v))

theorem setTLSBase_out {σ : State DetExt} {tcb : ObjRef} {x : Tcb} {v : Word} (hk : σ.kheap tcb = some (.tcb x)) (hs : NoSwitch σ) :
    ExceptT.run (invokeTcb (Z := DetExt) (.setTLSBase tcb v)) σ = ({(Except.ok [], tlsStep σ tcb x v)}, False) := by
  have hm : (do
        let sanitiseInfo ← archGetSanitiseRegisterInfo (Z := DetExt) tcb
        asUser tcb <| setRegister tlsBaseRegister (Fl4SpecA64.sanitiseRegister sanitiseInfo tlsBaseRegister v)
        let cur ← NonDet.gets fun s : State DetExt => s.curThread
        NonDet.when (tcb = cur) rescheduleRequired
        return [] : SMonad DetExt (List Data)) σ = ({([], tlsStep σ tcb x v)}, False) := by
    rw [nd_bind_one (archGetSanitise_eq hk)]
    rw [nd_bind_one (asUser_writeD hk (f := setRegister tlsBaseRegister (Fl4SpecA64.sanitiseRegister (decide (x.tcbArch.tcbVcpu ≠ none)) tlsBaseRegister v))
      (u := setRegUc (archTcbContextGet x.tcbArch) tlsBaseRegister (Fl4SpecA64.sanitiseRegister (decide (x.tcbArch.tcbVcpu ≠ none)) tlsBaseRegister v)) rfl)]
    rw [nd_gets_bind]
    have hc : ∀ o, (updK σ tcb o).curThread = σ.curThread := fun _ => rfl
    have key : ∀ o, rescheduleRequired (Z := DetExt) (updK σ tcb o) = ({((), schedUpd (updK σ tcb o) .chooseNewThread)}, False) :=
      fun o => rescheduleRequired_eq (fun p => hs p)
    unfold NonDet.when tlsStep
    simp only [hc]
    by_cases h : tcb = σ.curThread
    · rw [if_pos h, if_pos h, nd_bind_one (key _)]
      rfl
    · rw [if_neg h, if_neg h]
      erw [nd_pure_bind']
      rfl
  unfold invokeTcb
  show NonDet.bind _ (fun a => NonDet.pure (Except.ok a)) σ = _
  rw [nd_bind_one' hm]
  rfl

/-- **`setTLSBase` respects reads**: the target is the subject's, `NoSwitch` in both runs. -/
theorem setTLSBase_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {tcb : ObjRef} {v : Word} (hown : aag.objAbs tcb = aag.subject) {xs xt : Tcb} (hks : s.kheap tcb = some (.tcb xs))
    (hkt : t.kheap tcb = some (.tcb xt)) (hns : NoSwitch s) (hnt : NoSwitch t) :
    ReadsEquiv aag (tlsStep s tcb xs v) (tlsStep t tcb xt v) ∧ AffectsEquiv aag l (tlsStep s tcb xs v) (tlsStep t tcb xt v) := by
  have e := kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned hown) : aag.canRead tcb ∨ aag.canAffect l tcb)
  rw [hks, hkt] at e
  obtain rfl : xs = xt := by simpa using e
  have W := write2_equiv hI hA tcb (NonArch.tcb (tlsTcb xs v)) (NonArch.tcb (tlsTcb xs v)) (fun _ => rfl)
  unfold tlsStep
  rw [← hI.curThread]
  by_cases h : tcb = s.curThread
  · rw [if_pos h, if_pos h]
    exact ⟨W.1.schedUpd_same _, W.2.schedUpd_any _ _⟩
  · rw [if_neg h, if_neg h]
    exact W


/-! ### `readRegisters` without `suspend` -/

theorem mapM_getRegister_eq : ∀ (rs : List Register) (u : UserContext),
    Fl4Spec.NonDet.mapM getRegister rs u = ({(rs.map u.userRegs, u)}, False)
  | [], _ => rfl
  | r :: rs, u => by
    unfold Fl4Spec.NonDet.mapM
    rw [nd_bind_one' (show getRegister r u = ({(u.userRegs r, u)}, False) from rfl), nd_bind_one' (mapM_getRegister_eq rs u)]
    rfl

/-- `as_user` of a read-only computation leaves the state unchanged. -/
theorem asUser_read_eq {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) {α : Type} {f : UserMonad α} {a : α}
    (hf : f (archTcbContextGet x.tcbArch) = ({(a, archTcbContextGet x.tcbArch)}, False)) :
    asUser (Z := DetExt) t f σ = ({(a, σ)}, False) := by
  unfold asUser
  show (Fl4Spec.NonDet.getsThe _ >>= _) σ = _
  rw [nd_bind_one (Fl4ProofsA64.P3.Notif.getTcb_eq hk)]
  show ((pure _ : Fl4Spec.NonDet (State DetExt) UserContext) >>= _) σ = _
  rw [nd_pure_bind']
  show (Fl4Spec.NonDet.selectF _ >>= _) σ = _
  rw [nd_bind_one (show Fl4Spec.NonDet.selectF (σ := State DetExt) (f (archTcbContextGet x.tcbArch)) σ =
      ({((a, archTcbContextGet x.tcbArch), σ)}, False) by
    rw [hf]; simp only [Fl4Spec.NonDet.selectF]
    ext ⟨a', c⟩ <;> simp)]
  show ((pure _ : Fl4Spec.NonDet (State DetExt) Tcb) >>= _) σ = _
  rw [nd_pure_bind']
  have hx : ({ x with tcbArch := archTcbContextSet (archTcbContextGet x.tcbArch) x.tcbArch } : Tcb) = x := rfl
  rw [hx]
  have := nd_bind_one (setObject_eq (o' := KernelObject.tcb x) hk rfl) (fun _ => (pure a : Fl4Spec.NonDet (State DetExt) α))
  rw [this, updK_selfD hk]
  rfl

/-- `readRegisters src false n`: the target's registers are read and returned; the state is **unchanged** (`as_user` writes back the context it read). -/
theorem readRegisters_out {σ : State DetExt} {src : ObjRef} {x : Tcb} {n : Word} {a : ArchCopyRegisterSets}
    (hk : σ.kheap src = some (.tcb x)) :
    ExceptT.run (invokeTcb (Z := DetExt) (.readRegisters src false n a)) σ =
      ({(Except.ok (((frame_registers ++ gp_registers).take (unat n)).map (archTcbContextGet x.tcbArch).userRegs), σ)}, False) := by
  unfold invokeTcb
  show NonDet.bind _ (fun a => NonDet.pure (Except.ok a)) σ = _
  have hm : (do
        NonDet.when false (suspend (Z := DetExt) src)
        let _self ← NonDet.gets fun s : State DetExt => s.curThread
        let regs ← pure ((frame_registers ++ gp_registers).take (unat n))
        asUser src (NonDet.mapM getRegister regs) : SMonad DetExt (List Data)) σ =
      ({(((frame_registers ++ gp_registers).take (unat n)).map (archTcbContextGet x.tcbArch).userRegs, σ)}, False) := by
    unfold NonDet.when
    rw [if_neg (by decide)]
    erw [nd_pure_bind']
    rw [nd_gets_bind, nd_pure_bind']
    exact asUser_read_eq hk (mapM_getRegister_eq _ _)
  rw [nd_bind_one' hm]
  rfl

theorem readRegisters_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) :
    ReadsEquiv aag s t ∧ AffectsEquiv aag l s t := ⟨hI, hA⟩


/-! ### `writeRegisters` without `restart` -/

theorem zipWithM_setReg_san (b : Bool) : ∀ (rl : List Register) (V : List Word) (u : UserContext),
    ∃ rs : List Unit, Fl4Spec.NonDet.zipWithM (fun r v => setRegister r (Fl4SpecA64.sanitiseRegister b r v)) rl V u =
      ({(rs, faultUcA u (frPairs b rl V))}, False)
  | [], _, _ => ⟨[], rfl⟩
  | _ :: _, [], _ => ⟨[], rfl⟩
  | r :: rl, v :: V, u => by
    obtain ⟨rs, h⟩ := zipWithM_setReg_san b rl V (setRegUc u r (Fl4SpecA64.sanitiseRegister b r v))
    refine ⟨() :: rs, ?_⟩
    unfold Fl4Spec.NonDet.zipWithM
    rw [nd_bind_one' (show setRegister r (Fl4SpecA64.sanitiseRegister b r v) u =
      ({((), setRegUc u r (Fl4SpecA64.sanitiseRegister b r v))}, False) from rfl), nd_bind_one' h]
    rfl

/-- The context after `writeRegisters`' `as_user` block. -/
def wrCtx (b : Bool) (values : List Word) (u : UserContext) : UserContext :=
  let u1 := faultUcA u (frPairs b (frameRegisters ++ gpRegisters) values)
  setRegUc u1 .nextIP (u1.userRegs .faultIP)

def wrTcb (x : Tcb) (values : List Word) : Tcb :=
  { x with tcbArch := archTcbContextSet (wrCtx (decide (x.tcbArch.tcbVcpu ≠ none)) values (archTcbContextGet x.tcbArch)) x.tcbArch }

def wrStep (σ : State DetExt) (dest : ObjRef) (x : Tcb) (values : List Word) : State DetExt :=
  if dest = σ.curThread then schedUpd (updK σ dest (.tcb (wrTcb x values))) .chooseNewThread else updK σ dest (.tcb (wrTcb x values))

theorem writeRegisters_out {σ : State DetExt} {dest : ObjRef} {x : Tcb} {values : List Word} {a : ArchCopyRegisterSets}
    (hk : σ.kheap dest = some (.tcb x)) (hs : NoSwitch σ) :
    ExceptT.run (invokeTcb (Z := DetExt) (.writeRegisters dest false values a)) σ = ({(Except.ok [], wrStep σ dest x values)}, False) := by
  have hf : (do
        let _ ← Fl4Spec.NonDet.zipWithM (fun r v => setRegister r (Fl4SpecA64.sanitiseRegister (decide (x.tcbArch.tcbVcpu ≠ none)) r v))
          (frameRegisters ++ gpRegisters) values
        let pc ← getRestartPC
        setNextPC pc : UserMonad Unit) (archTcbContextGet x.tcbArch) =
      ({((), wrCtx (decide (x.tcbArch.tcbVcpu ≠ none)) values (archTcbContextGet x.tcbArch))}, False) := by
    obtain ⟨rs, h⟩ := zipWithM_setReg_san (decide (x.tcbArch.tcbVcpu ≠ none)) (frameRegisters ++ gpRegisters) values (archTcbContextGet x.tcbArch)
    rw [nd_bind_one h]
    rw [nd_bind_one (show getRestartPC (faultUcA (archTcbContextGet x.tcbArch) (frPairs (decide (x.tcbArch.tcbVcpu ≠ none)) (frameRegisters ++ gpRegisters) values)) =
      ({((faultUcA (archTcbContextGet x.tcbArch) (frPairs (decide (x.tcbArch.tcbVcpu ≠ none)) (frameRegisters ++ gpRegisters) values)).userRegs .faultIP,
        faultUcA (archTcbContextGet x.tcbArch) (frPairs (decide (x.tcbArch.tcbVcpu ≠ none)) (frameRegisters ++ gpRegisters) values))}, False) from rfl)]
    rfl
  have hc : ∀ o, (updK σ dest o).curThread = σ.curThread := fun _ => rfl
  have key : ∀ o, rescheduleRequired (Z := DetExt) (updK σ dest o) = ({((), schedUpd (updK σ dest o) .chooseNewThread)}, False) :=
    fun o => rescheduleRequired_eq (fun p => hs p)
  unfold invokeTcb
  show NonDet.bind _ (fun a => NonDet.pure (Except.ok a)) σ = _
  have hm : (do
        let self ← NonDet.gets fun s : State DetExt => s.curThread
        let b ← archGetSanitiseRegisterInfo (Z := DetExt) dest
        asUser dest <| (do
          let _ ← Fl4Spec.NonDet.zipWithM (fun r v => setRegister r (Fl4SpecA64.sanitiseRegister b r v))
            (frameRegisters ++ gpRegisters) values
          let pc ← getRestartPC
          setNextPC pc)
        archPostModifyRegisters self dest
        NonDet.when false (restart (Z := DetExt) dest)
        NonDet.when (dest = self) rescheduleRequired
        return [] : SMonad DetExt (List Data)) σ = ({([], wrStep σ dest x values)}, False) := by
    rw [nd_gets_bind, nd_bind_one (archGetSanitise_eq hk)]
    rw [nd_bind_one (asUser_writeD hk hf)]
    unfold archPostModifyRegisters
    erw [nd_pure_bind']
    unfold NonDet.when wrStep
    rw [if_neg (by decide)]
    erw [nd_pure_bind']
    by_cases h : dest = σ.curThread
    · rw [if_pos h, if_pos h, nd_bind_one (key _)]
      rfl
    · rw [if_neg h, if_neg h]
      erw [nd_pure_bind']
      rfl
  rw [nd_bind_one' hm]
  rfl

theorem writeRegisters_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {dest : ObjRef} {values : List Word} (hown : aag.objAbs dest = aag.subject) {xs xt : Tcb} (hks : s.kheap dest = some (.tcb xs))
    (hkt : t.kheap dest = some (.tcb xt)) :
    ReadsEquiv aag (wrStep s dest xs values) (wrStep t dest xt values) ∧ AffectsEquiv aag l (wrStep s dest xs values) (wrStep t dest xt values) := by
  have e := kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned hown) : aag.canRead dest ∨ aag.canAffect l dest)
  rw [hks, hkt] at e
  obtain rfl : xs = xt := by simpa using e
  have W := write2_equiv hI hA dest (NonArch.tcb (wrTcb xs values)) (NonArch.tcb (wrTcb xs values)) (fun _ => rfl)
  unfold wrStep
  rw [← hI.curThread]
  by_cases h : dest = s.curThread
  · rw [if_pos h, if_pos h]
    exact ⟨W.1.schedUpd_same _, W.2.schedUpd_any _ _⟩
  · rw [if_neg h, if_neg h]
    exact W

end

end Fl4ProofsA64.P4
