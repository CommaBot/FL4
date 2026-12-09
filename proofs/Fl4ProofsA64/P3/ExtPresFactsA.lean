/-
P3x (aarch64, W10-S5 V2, stage S4 facts): **the read-prefix facts of the entry theorem**: the register reads and the
fault-IP write of the entry keep the retype gate (`epk_Gate`) and the current thread.

* `epf_gate_asUser`: `asUser t f` keeps `epk_Gate` and `curThread` when `f` leaves the first message register alone.
* `epf_getMessageInfo`, `epf_getCapReg`, `epf_faultIP`: the instances of it the entry uses.

Named premises: none (the gate is S5's `epw_witSA_mr0` form). New module.
-/
import Fl4ProofsA64.P3.ExtPresKrnA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

theorem epf_getTcb_mem {t : ObjRef} {σ : State Unit} {z : Tcb × State Unit}
    (h : z ∈ (NonDet.getsThe (getTcb (Z := Unit) t) σ).1) : getTcb (Z := Unit) t σ = some z.1 ∧ z.2 = σ := by
  change z ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 at h
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at h; exact absurd h (Set.notMem_empty _)
  | some a =>
    rw [hg] at h
    have e : z = (a, σ) := h
    rw [e]; exact ⟨rfl, rfl⟩

theorem epf_gate_asUser {t : ObjRef} {α : Type} (f : UserMonad α)
    (hf : ∀ uc a uc', (a, uc') ∈ (f uc).1 →
      uc'.userRegs (msgRegisters.getD 0 .x0) = uc.userRegs (msgRegisters.getD 0 .x0))
    {σ : State Unit} (hG : epk_Gate σ) {y : α × State Unit} (hy : y ∈ (asUser (Z := Unit) t f σ).1) :
    epk_Gate y.2 ∧ y.2.curThread = σ.curThread := by
  unfold asUser at hy
  obtain ⟨⟨tcb0, s1⟩, hy1, hy⟩ := hy
  obtain ⟨hg, e1⟩ := epf_getTcb_mem hy1
  simp only [] at hg e1
  obtain ⟨⟨uc, s2⟩, hy2, hy⟩ := hy
  have e2 : (uc, s2) = (archTcbContextGet tcb0.tcbArch, s1) := hy2
  injection e2 with e21 e22
  obtain ⟨⟨⟨a, uc'⟩, s3⟩, hy3, hy⟩ := hy
  obtain ⟨hx, e3⟩ : (a, uc') ∈ (f uc).1 ∧ s3 = s2 := hy3
  obtain ⟨⟨tcb1, s4⟩, hy4, hy⟩ := hy
  have e4 : (tcb1, s4) = ({ tcb0 with tcbArch := archTcbContextSet uc' tcb0.tcbArch }, s3) := hy4
  injection e4 with e41 e42
  obtain ⟨⟨u, s5⟩, hy5, hy⟩ := hy
  obtain ⟨ko, hko, e5⟩ := setObject_memA hy5
  have e6 : y = (a, s5) := hy
  have hs : s4 = σ := by rw [e42, e3, e22, e1]
  subst e6 e21 e41
  simp only [] at e5
  rw [e5, hs]
  refine ⟨?_, rfl⟩
  intro tcb' h'
  have hk := getTcb_kheapA hg
  by_cases ht : σ.curThread = t
  · have h2 : (Function.update σ.kheap t (some (.tcb { tcb0 with tcbArch := archTcbContextSet uc' tcb0.tcbArch })))
        σ.curThread = some (.tcb tcb') := h'
    rw [ht, Function.update_self] at h2
    have h3 := KernelObject.tcb.inj (Option.some.inj h2)
    subst h3
    have h0 := hG tcb0 (by rw [ht]; exact hk)
    have := hf _ _ _ hx
    simp only [archTcbContextGet] at this
    show dataToNat (uc'.userRegs (msgRegisters.getD 0 .x0)) ∉ _
    rw [this]
    exact h0
  · have h2 : (Function.update σ.kheap t (some (.tcb { tcb0 with tcbArch := archTcbContextSet uc' tcb0.tcbArch })))
        σ.curThread = some (.tcb tcb') := h'
    rw [Function.update_of_ne ht] at h2
    exact hG tcb' h2

theorem epf_getMessageInfo (t : ObjRef) {σ : State Unit} (hG : epk_Gate σ) {y : MessageInfo × State Unit}
    (hy : y ∈ (getMessageInfo (Z := Unit) t σ).1) : epk_Gate y.2 ∧ y.2.curThread = σ.curThread := by
  unfold getMessageInfo at hy
  obtain ⟨z, hz, hy⟩ := hy
  have e : y = (dataToMessageInfo z.1, z.2) := hy
  rw [e]
  exact epf_gate_asUser (getRegister msg_info_register)
    (fun uc a uc' h => by
      have : (a, uc') = (uc.userRegs msg_info_register, uc) := h
      injection this with _ h2; rw [h2]) hG hz

theorem epf_getCapReg (r : Register) {σ : State Unit} (hG : epk_Gate σ) {y : CapRef × State Unit}
    (hy : y ∈ (getCapReg (Z := Unit) r σ).1) : epk_Gate y.2 := by
  unfold getCapReg at hy
  obtain ⟨z, hz, hy⟩ := hy
  have e1 : z = (σ.curThread, σ) := hz
  subst e1
  obtain ⟨w, hw, hy⟩ := hy
  have e : y = (dataToCptr w.1, w.2) := hy
  rw [e]
  exact (epf_gate_asUser (getRegister r)
    (fun uc a uc' h => by
      have : (a, uc') = (uc.userRegs r, uc) := h
      injection this with _ h2; rw [h2]) hG hw).1

theorem epf_faultIP (t : ObjRef) {σ : State Unit} (hG : epk_Gate σ) {y : Unit × State Unit}
    (hy : y ∈ (fl4SyscallFaultIP (Z := Unit) t σ).1) : epk_Gate y.2 := by
  unfold fl4SyscallFaultIP at hy
  refine (epf_gate_asUser _ ?_ hG hy).1
  intro uc a uc' h
  obtain ⟨⟨n, uc1⟩, h1, h2⟩ := h
  have e1 : (n, uc1) = (uc.userRegs nextInstructionRegister, uc) := h1
  injection e1 with _ e12
  have e2 : (a, uc') = ((), ⟨uc1.userFpuState, Function.update uc1.userRegs faultRegister (n - 4)⟩) := h2
  injection e2 with _ e22
  rw [e22, e12]
  simp only [Function.update_of_ne (show msgRegisters.getD 0 .x0 ≠ faultRegister by decide)]

/-! ## The lookup phase keeps the heap and the current thread -/

instance epf_doMachineOp_K {α : Type} (mop : NonDet MachineState α) : PI KhCt (doMachineOp (Z := Unit) mop) :=
  ⟨by
    unfold doMachineOp
    exact PresR.bind (PresR.gets _) (fun _ => PresR.bind (PresR.selectF _)
      (fun _ => PresR.bind (PresR.modify _ (fun _ => ⟨rfl, rfl⟩)) (fun _ => PresR.pure _)))⟩

instance epf_getObject_K (p : ObjRef) : PI KhCt (getObject (Z := Unit) p) := ⟨by unfold getObject; pi⟩
instance epf_getCap_K (slot : CslotPtr) : PI KhCt (getCap (Z := Unit) slot) :=
  ⟨by obtain ⟨o, c⟩ := slot; unfold getCap; pi⟩
instance epf_threadGet_K {α : Type} (f : Tcb → α) (t : ObjRef) : PI KhCt (threadGet (Z := Unit) f t) :=
  ⟨by unfold threadGet; pi⟩
instance epf_lookupIpcBuffer_K (b : Bool) (t : ObjRef) : PI KhCt (lookupIpcBuffer (Z := Unit) b t) :=
  ⟨by unfold lookupIpcBuffer; pi⟩
instance epf_loadWordOffs_K (p : ObjRef) (n : Nat) : PI KhCt (loadWordOffs (Z := Unit) p n) :=
  ⟨by unfold loadWordOffs; pi⟩
instance epf_getExtraCptrs_K (b : Option ObjRef) (mi : MessageInfo) : PI KhCt (getExtraCptrs (Z := Unit) b mi) :=
  ⟨by
    cases b with
    | none => exact PresR.pure _
    | some buf => exact PresR.bind (PresR.mapM (fun _ => PI.pres) _) (fun _ => PresR.pure _)⟩

theorem epf_resolve : ∀ (n : Nat) (p : Cap × CapRef), p.2.length = n →
    PresE KhCt (resolveAddressBits' (Z := Unit) p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp
    rw [resolveAddressBits']
    split
    · split
      · exact PresE.lift PresR.fail
      · rename_i h0
        refine PresE.bind (by epie) (fun _ => ?_)
        refine PresE.bind (by epie) (fun _ => ?_)
        refine epv_bindPureE ?_
        dsimp only
        split
        · exact PresE.pure _
        · rename_i hr
          refine PresE.bind (PresE.lift (by pi)) (fun nextCap => ?_)
          split
          · refine ih _ ?_ _ rfl
            have := List.length_pos_of_ne_nil hr
            simp only [List.length_drop] at this ⊢
            omega
          · exact PresE.pure _
    · exact PresE.throw _

instance epf_resolveAddressBits_K (p : Cap × CapRef) : PIE KhCt (resolveAddressBits (Z := Unit) p) :=
  ⟨epf_resolve _ p rfl⟩
instance epf_lookupSlotForThread_K (t : ObjRef) (c : CapRef) : PIE KhCt (lookupSlotForThread (Z := Unit) t c) :=
  ⟨by unfold lookupSlotForThread; epie⟩
instance epf_lookupCapAndSlot_K (t : ObjRef) (c : CapRef) : PIE KhCt (lookupCapAndSlot (Z := Unit) t c) :=
  ⟨by unfold lookupCapAndSlot; epie⟩

theorem epf_mapME {R : State Unit → State Unit → Prop} [PreO R] {ε α β : Type} {f : α → NonDetE (State Unit) ε β}
    (hf : ∀ a, PresE R (f a)) : ∀ l : List α, PresE R (NonDetE.mapME f l)
  | [] => by unfold NonDetE.mapME; exact PresE.pure _
  | a :: l => by
    unfold NonDetE.mapME
    exact PresE.bind (hf a) (fun _ => PresE.bind (epf_mapME hf l) (fun _ => PresE.pure _))

theorem epf_lookupPhase_K (thread : ObjRef) (cptr : CapRef) (info : MessageInfo) :
    PresE KhCt (epk_lookupPhase thread cptr info) := by
  unfold epk_lookupPhase
  refine PresE.bind (by epie) (fun r => ?_)
  refine PresE.bind (PresE.lift PI.pres) (fun buffer => ?_)
  refine PresE.bind ?_ (fun ex => PresE.pure _)
  unfold lookupExtraCaps
  exact PresE.bind (PresE.lift PI.pres) (fun cptrs => epf_mapME (fun cptr => by epie) cptrs)

/-- **`hL`**: the lookup phase keeps the retype gate and the current thread. -/
theorem epf_lookupPhase_gate (thread : ObjRef) (cptr : CapRef) (info : MessageInfo) {σ : State Unit}
    (hG : epk_Gate σ) {x : Except Fault EpkLook × State Unit}
    (hx : x ∈ (ExceptT.run (epk_lookupPhase thread cptr info) σ).1) :
    epk_Gate x.2 ∧ x.2.curThread = σ.curThread := by
  obtain ⟨h1, h2⟩ := epf_lookupPhase_K thread cptr info σ x hx
  exact ⟨fun tcb h => hG tcb (by rw [h1, h2] at h; exact h), h2⟩

/-- **`hMr`**: the decode's `args[0]` is the first message register of the current thread, so the gate carries. -/
theorem epf_getMrs_arg0 {t : ObjRef} {buf : Option ObjRef} {info : MessageInfo} {σ : State Unit}
    {y : List Message × State Unit} (hG : epk_Gate σ) (ht : t = σ.curThread)
    (h : y ∈ (getMrs (Z := Unit) t buf info σ).1) :
    ∀ a, y.1[0]? = some a → dataToNat a ∉ ({0, 12, 13, 14} : Set Nat) := by
  rcases buf with _ | pptr
  all_goals
    unfold getMrs threadGet at h
    obtain ⟨⟨c1, s1⟩, hy1, h⟩ := h
    obtain ⟨z, hz, hz2⟩ := hy1
    obtain ⟨hg, e1⟩ := epf_getTcb_mem hz
    have ec : (c1, s1) = ((archTcbGetRegisters ∘ Tcb.tcbArch) z.1, z.2) := hz2
    try dsimp only at h
    obtain ⟨⟨c2, s2⟩, hy2, h⟩ := h
    have ec2 : (c2, s2) = (List.map c1 msg_registers, s1) := hy2
    try dsimp only at h
    obtain ⟨⟨b, s3⟩, hy3, h⟩ := h
    try dsimp only at h
    have e : y = (((c2 ++ b).take (unat info.miLength)), s3) := h
    injection ec with ec1 _
    injection ec2 with ec21 _
    have h0 := hG z.1 (by rw [← ht]; exact getTcb_kheapA hg)
    intro a ha
    rw [e] at ha
    simp only [] at ha
    subst ec21
    cases hn : unat info.miLength with
    | zero => simp [hn] at ha
    | succ k =>
      have : a = c1 (msgRegisters.getD 0 .x0) := by
        simp [hn, msg_registers, msgRegisters, Register.x2ToX5, List.getElem?_take] at ha
        exact ha.symm
      rw [this, ec1]
      exact h0

/-! ## The entry theorem, closed under the decode carry -/

theorem epf_hInv (rep : Bool) (hD : epk_DecCarry) :
    ∀ a b c d (p : CapRef), PEg (fl4HandleInvocationR (Z := Unit) rep a b c d p) :=
  fun a b c d p σ hN hG x hx =>
    epk_handleInvocationR_ne rep a b c d p hD
      (fun thread σ' _ hG' _ y hy => epf_getMessageInfo thread hG' hy)
      (fun thread info σ' _ hG' _ x' hx' _ _ => epf_lookupPhase_gate thread p info hG' hx')
      (fun thread buf info σ' hG' ht y hy a ha => epf_getMrs_arg0 hG' ht hy a ha) hN hG hx

/-- **The kernel-step theorem for a syscall** (V2's top, W-b's operation): from `NE` and the retype gate off, the spec
entry `kOpA (.syscall ..) >>= fl4Finish` keeps `NE`, given the decode carry (`epk_DecCarry`: `ExtPresDecA`,
`ExtPresDecTcbA`, `ExtPresDecArchA`). -/
theorem epf_entry_ne (n : I64) (rep : Bool) (call : Syscall) (limit : Nat) (view : State Unit → Fl4TimerView)
    (hD : epk_DecCarry) {σ : State Unit} (hN : NE σ) (hG : epk_Gate σ) {x : Unit × State Unit}
    (hx : x ∈ ((kOpA (.syscall n rep call) >>= fun _ => fl4Finish (Z := Unit) limit view) σ).1) : NE x.2 :=
  epk_entry_ne n rep call limit view (fun t σ' _ hG' y hy => epf_faultIP t hG' hy)
    (epk_event_syscall rep call
      (epk_syscall_ne rep call (epf_hInv rep hD) (fun r σ' _ hG' y hy => epf_getCapReg r hG' hy))) hN hG hx

/-- **`fl4CallKernel` on a syscall event keeps `NE`** under the same scope. -/
theorem epf_callKernel_ne (limit : Nat) (timer : State Unit → Fl4TimerView) (rep : Bool) (call : Syscall)
    (hD : epk_DecCarry) {σ : State Unit} (hN : NE σ) (hG : epk_Gate σ) {x : Unit × State Unit}
    (hx : x ∈ (fl4CallKernel (Z := Unit) limit timer rep (.syscallEvent call) σ).1) : NE x.2 :=
  epk_callKernel_syscall limit timer rep call
    (epk_event_syscall rep call
      (epk_syscall_ne rep call (epf_hInv rep hD) (fun r σ' _ hG' y hy => epf_getCapReg r hG' hy))) hN hG hx

end

end Fl4ProofsA64.P3.Sched
