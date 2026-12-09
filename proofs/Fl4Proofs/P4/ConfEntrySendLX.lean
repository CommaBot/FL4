/-
P4 (DESIGN.md §9), x86_64 confidentiality **W16 S2 (1.5/2): the root thread's lookups do not fault** (`ConfEntrySendLX`, over `ConfEntrySendTX`; prefix `cewt_`).

The root thread's capability register is 0 (the `FaultIP` write leaves it alone): `lookupCapAndSlot` with the 64 zero bits resolves one bit in the root CNode (radix 1, no
guard), finds the thread cap in slot `[false]` (which is no CNode, so the 63 bits left are returned), and the message has no extra caps. `cewt_Look`: so none of the lookups
of a *blocking* invocation can fault (otherwise `handleFault` would run); `cewt_look` proves it for the root's message info `cewt_INFO0`.
Named premises: none. No [J]/[S]/[W]. New module.
-/
import Fl4Proofs.P4.ConfEntrySendTX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

/-! ## The root thread's message label -/

/-- The root TCB after the `FaultIP` write. -/
def cewt_rootFip : Tcb :=
  { rootTcbV with tcbArch := archTcbContextSet (cewk_fipUc (archTcbContextGet rootTcbV.tcbArch)) rootTcbV.tcbArch }

/-- The current thread is the root, with its TCB as after the `FaultIP` write, and the root's CNode slot `[false]` holds its thread cap. -/
def cewt_L (s : State Unit) : Prop :=
  s.curThread = rT.bv ∧ s.kheap rT.bv = some (.tcb cewt_rootFip) ∧ capOpt (s.kheap rC.bv) [false] = some (.threadCap rT.bv)

/-- The message info the root thread reads after the `FaultIP` write. -/
def cewt_INFO0 : MessageInfo := dataToMessageInfo (cewt_rootFip.tcbArch.tcbContext.userRegs msg_info_register)

theorem cewt_mi {σ σ' : State Unit} {mi : MessageInfo} (hk : σ.kheap rT.bv = some (.tcb cewt_rootFip))
    (h : (mi, σ') ∈ (getMessageInfo (Z := Unit) rT.bv σ).1) : mi = cewt_INFO0 := by
  rw [getMessageInfo_eq hk] at h
  exact (Prod.mk.inj (Set.mem_singleton_iff.1 h)).1

theorem cewt_info0 : cewt_INFO0.miLabel = 0 ∧ cewt_INFO0.miExtraCaps = 0 := by
  have hne : msg_info_register ≠ faultRegister := by decide
  simp [cewt_INFO0, dataToMessageInfo, cewt_rootFip, archTcbContextSet, archTcbContextGet, cewk_fipUc, rootTcbV, idleTcbV,
    initArchTcb, emptyContext, Function.update_apply, hne]

/-- `m` has no error outcome at `σ`. -/
def cewt_NE {ε α : Type} (m : NonDetE (State Unit) ε α) (σ : State Unit) : Prop :=
  ∀ e s', (Except.error e, s') ∉ (m σ).1

/-- The lookups of an invocation at the root's message do not fault. -/
def cewt_Look (σ : State Unit) (cptr : CapRef) : Prop :=
  cewt_NE (do
      let (cap, slot) ← capFaultOnFailure (ofBl cptr) false <| lookupCapAndSlot σ.curThread cptr
      let buffer ← NonDetE.liftE <| lookupIpcBuffer false σ.curThread
      let extracaps ← lookupExtraCaps σ.curThread buffer cewt_INFO0
      NonDetE.returnOk (slot, cap, extracaps, buffer) :
      FMonad Unit (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)) σ


/-! ## No fault -/

theorem cewt_NE_liftE {ε α : Type} (m : SMonad Unit α) (σ : State Unit) : cewt_NE (NonDetE.liftE m : NonDetE (State Unit) ε α) σ := by
  intro e s' h
  obtain ⟨a, s'', -, he⟩ := liftE_mem h
  exact absurd (congrArg Prod.fst he) (by simp)

theorem cewt_NE_ret {ε α : Type} (a : α) (σ : State Unit) : cewt_NE (NonDetE.returnOk a : NonDetE (State Unit) ε α) σ := by
  intro e s' h
  exact absurd (congrArg Prod.fst (returnOkE_mem h)) (by simp)

theorem cewt_NE_bind {ε α β : Type} {m : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β} {σ : State Unit}
    (hm : cewt_NE m σ) (hf : ∀ a s', (Except.ok a, s') ∈ (m σ).1 → cewt_NE (f a) s') : cewt_NE (m >>= f) σ := by
  intro e s' h
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e1, s1, h1, -⟩
  · exact hf a s1 h1 e s' h2
  · exact hm e1 s1 h1

theorem cewt_NE_handle {ε ε' α : Type} {m : NonDetE (State Unit) ε α} {h : ε → NonDetE (State Unit) ε' α} {σ : State Unit}
    (hm : cewt_NE m σ) : cewt_NE (NonDetE.handleE m h) σ := by
  intro e s' hx
  unfold NonDetE.handleE at hx
  obtain ⟨⟨r, s0⟩, hr, h2⟩ := bind_mem hx
  cases r with
  | ok b =>
    have : (Except.error e, s') = (Except.ok b, s0) := h2
    simp at this
  | error e0 => exact hm e0 s0 hr

theorem cewt_bl0 : toBl (0 : Data) = List.replicate 64 false := by decide

theorem cewt_cap_thread {σ : State Unit} (hC : capOpt (σ.kheap rC.bv) [false] = some (.threadCap rT.bv)) :
    ∀ y ∈ ((getCap (rC.bv, [false]) : SMonad Unit Cap) σ).1, y = (.threadCap rT.bv, σ) := by
  intro y hy
  rw [(getCap_set_iff σ rC.bv [false] _).2 hC] at hy
  exact hy

theorem cewt_NE_whenF {ε : Type} {P : Prop} [Decidable P] (hP : ¬ P) (m : NonDetE (State Unit) ε Unit) (σ : State Unit) :
    cewt_NE (NonDetE.whenE P m) σ := by
  unfold NonDetE.whenE; rw [if_neg hP]; exact cewt_NE_ret _ _

theorem cewt_whenF {ε : Type} {P : Prop} [Decidable P] (hP : ¬ P) {m : NonDetE (State Unit) ε Unit} {σ s' : State Unit} {a : Unit}
    (h : (Except.ok a, s') ∈ ((NonDetE.whenE P m : NonDetE (State Unit) ε Unit) σ).1) : s' = σ := by
  unfold NonDetE.whenE at h; rw [if_neg hP] at h
  exact (Prod.mk.inj (returnOkE_mem h)).2

/-- **The all-zero address resolves in the root CNode.** -/
theorem cewt_resolve {σ : State Unit} (hC : capOpt (σ.kheap rC.bv) [false] = some (.threadCap rT.bv)) :
    cewt_NE (resolveAddressBits (Z := Unit) (rootCnCap, toBl (0 : Data))) σ := by
  unfold resolveAddressBits resolveAddressBits'
  rw [cewt_bl0]
  rw [dif_neg (by decide)]
  refine cewt_NE_bind (cewt_NE_whenF (by simp) _ _) fun _ s0 h0 => ?_
  obtain rfl := cewt_whenF (by simp) h0
  refine cewt_NE_bind (cewt_NE_whenF (by simp) _ _) fun _ s0 h0 => ?_
  obtain rfl := cewt_whenF (by simp) h0
  refine cewt_NE_bind (cewt_NE_ret _ _) fun offset s1 h => ?_
  have h' := returnOkE_mem h
  have eo := Except.ok.inj (Prod.mk.inj h').1
  have es := (Prod.mk.inj h').2
  subst eo
  subst es
  rw [dif_neg (by simp)]
  refine cewt_NE_bind (cewt_NE_liftE _ _) fun nextCap s2 h2 => ?_
  obtain ⟨a, s3, hg, he⟩ := liftE_mem h2
  have e1 : ((List.replicate 64 false).drop ([] : List Bool).length).take 1 = [false] := by decide
  rw [e1] at hg
  have hth := cewt_cap_thread hC (a, s3) hg
  obtain ⟨hA, hS⟩ := Prod.mk.inj hth
  have ha1 : nextCap = .threadCap rT.bv := (Except.ok.inj (Prod.mk.inj he).1).trans hA
  have ha2 := (Prod.mk.inj he).2.trans hS
  subst ha1
  subst ha2
  rw [if_neg (by decide)]
  exact cewt_NE_ret _ _

theorem cewt_extra_nil {σ : State Unit} (buffer : Option ObjRef) {a : List CapRef} {s' : State Unit}
    (h : (a, s') ∈ (getExtraCptrs (Z := Unit) buffer cewt_INFO0 σ).1) : a = [] := by
  cases buffer with
  | none =>
    have : (a, s') = ([], σ) := h
    exact (Prod.mk.inj this).1
  | some buf =>
    unfold getExtraCptrs at h
    change (a, s') ∈ ((NonDet.liftM (List.map dataToCptr) (NonDet.mapM (loadWordOffs buf)
      (List.range' bufferCptrIndex (bufferCptrIndex + unat cewt_INFO0.miExtraCaps - bufferCptrIndex))) : SMonad Unit (List CapRef)) σ).1 at h
    rw [cewt_info0.2] at h
    simp [NonDet.liftM, NonDet.mapM, unat] at h
    have h2 : (a, s') ∈ (((pure [] : NonDet (State Unit) (List Data)) >>=
        fun x => (pure (List.map dataToCptr x) : NonDet (State Unit) (List CapRef))) σ).1 := h
    rw [nd_pure_bind'] at h2
    exact (Prod.mk.inj (show (a, s') = (List.map dataToCptr [], σ) from h2)).1

theorem cewt_capreg {σ : State Unit} (hL : cewt_L σ) {a : CapRef} {s' : State Unit}
    (h : (a, s') ∈ ((getCapReg (Z := Unit) cap_register : SMonad Unit CapRef) σ).1) : a = toBl (0 : Data) ∧ s' = σ := by
  have hk : σ.kheap σ.curThread = some (.tcb cewt_rootFip) := by rw [hL.1]; exact hL.2.1
  have e : (getCapReg (Z := Unit) cap_register : SMonad Unit CapRef) σ =
      ({(dataToCptr (cewt_rootFip.tcbArch.tcbContext.userRegs cap_register), σ)}, False) := by
    unfold getCapReg
    rw [Fl4Proofs.P3.nd_bind_one (show (NonDet.gets fun s : State Unit => s.curThread : SMonad Unit ObjRef) σ = ({(σ.curThread, σ)}, False) from rfl)]
    show (asUser σ.curThread (getRegister cap_register) >>= fun y => (pure (dataToCptr y) : SMonad Unit CapRef)) σ = _
    rw [Fl4Proofs.P3.nd_bind_one (asUser_getRegister_eq hk _)]
    rfl
  rw [e] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h)
  refine ⟨h1.trans ?_, h2⟩
  have hne : cap_register ≠ faultRegister := by decide
  simp [dataToCptr, cewt_rootFip, archTcbContextSet, archTcbContextGet, cewk_fipUc, rootTcbV, idleTcbV, initArchTcb, emptyContext, hne]
  done

/-- **The root's lookups do not fault.** -/
theorem cewt_look {σ : State Unit} (hL : cewt_L σ) : cewt_Look σ (toBl (0 : Data)) := by
  unfold cewt_Look
  refine cewt_NE_bind ?_ fun r s1 h1 => ?_
  · refine cewt_NE_handle ?_
    unfold lookupCapAndSlot lookupSlotForThread
    refine cewt_NE_bind (cewt_NE_bind (cewt_NE_liftE _ _) fun tcb s' h => ?_) fun p s' h => ?_
    · obtain ⟨a, s2, g, e⟩ := liftE_mem h
      have hk : σ.kheap σ.curThread = some (.tcb cewt_rootFip) := by rw [hL.1]; exact hL.2.1
      have h1 := (cewf_getsThe (show getTcb σ.curThread σ = some cewt_rootFip by simp [getTcb, readObject, hk]) (a, s2)).1 g
      obtain ⟨ha, hs⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h1)
      have et : tcb = cewt_rootFip := (Except.ok.inj (Prod.mk.inj e).1).trans ha
      have es := (Prod.mk.inj e).2.trans hs
      subst et
      subst es
      exact cewt_resolve hL.2.2
    · exact cewt_NE_bind (cewt_NE_liftE _ _) fun _ _ _ => cewt_NE_ret _ _
  · have es1 : s1 = σ := (roeCapFault (ofBl (toBl (0 : Data))) false (lookupCapAndSlot σ.curThread (toBl (0 : Data)))).ro σ _ h1
    subst es1
    obtain ⟨cap, slot⟩ := r
    refine cewt_NE_bind (cewt_NE_liftE _ _) fun buffer s2 h2 => ?_
    have es2 : s2 = s1 := by
      obtain ⟨b, s', g, e⟩ := liftE_mem h2
      exact (Prod.mk.inj e).2.trans ((lookupIpcBuffer_ro false s1.curThread).ro s1 _ g)
    subst es2
    refine cewt_NE_bind ?_ fun ex s3 h3 => cewt_NE_ret _ _
    unfold lookupExtraCaps
    refine cewt_NE_bind (cewt_NE_liftE _ _) fun cptrs s4 h4 => ?_
    obtain ⟨a, s5, g, e⟩ := liftE_mem h4
    have hn := cewt_extra_nil buffer g
    have e1 : cptrs = a := Except.ok.inj (Prod.mk.inj e).1
    rw [e1, hn]
    exact cewt_NE_ret _ _

end

end Fl4Proofs.P4
