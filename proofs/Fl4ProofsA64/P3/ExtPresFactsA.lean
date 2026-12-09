/-
P3x (aarch64, W10-S5 V2, stage S4 facts): **the read-prefix facts of the entry theorem**: the register reads and the
fault-IP write of the entry keep the retype gate (`epk_Gate`) and the current thread.

* `epf_gate_asUser`: `asUser t f` keeps `epk_Gate` and `curThread` when `f` leaves the first message register alone.
* `epf_getMessageInfo`, `epf_getCapReg`, `epf_faultIP`: the instances of it the entry uses.

Named premises: none (the gate is S5's `epw_witSA_mr0` form). New module.
-/
import Fl4ProofsA64.P3.ExtPresKrnA
import Fl4ProofsA64.P3.ExtPresDecArchA
import Fl4ProofsA64.P3.ExtPresWit2A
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

/-! ## The invoked cap sits in the invoked slot -/

instance epf_getMrs_K (t : ObjRef) (b : Option ObjRef) (i : MessageInfo) : PI KhCt (getMrs (Z := Unit) t b i) :=
  ⟨by unfold getMrs; pi⟩

theorem epf_getMrs_kheap {t : ObjRef} {b : Option ObjRef} {i : MessageInfo} {σ : State Unit}
    {y : List Message × State Unit} (hy : y ∈ (getMrs (Z := Unit) t b i σ).1) : y.2.kheap = σ.kheap :=
  ((PI.pres : PresR KhCt (getMrs (Z := Unit) t b i)) σ y hy).1

theorem epf_cf_ok {α : Type} {m : LFMonad Unit α} {c : ObjRef} {r : Bool} {σ : State Unit}
    {x : Except Fault α × State Unit} (hx : x ∈ (ExceptT.run (capFaultOnFailure (Z := Unit) c r m) σ).1)
    {a : α} (ha : x.1 = Except.ok a) : ∃ z ∈ (ExceptT.run m σ).1, z.1 = Except.ok a ∧ z.2 = x.2 := by
  unfold capFaultOnFailure at hx
  obtain ⟨⟨r', s⟩, hz, hy⟩ := hx
  cases r' with
  | ok a' =>
    have e : x = (Except.ok a', s) := hy
    subst e
    simp only [] at ha
    injection ha with ha'
    subst ha'
    exact ⟨_, hz, rfl, rfl⟩
  | error e =>
    have e2 : x = (Except.error (Fault.capFault c r e), s) := hy
    rw [e2] at ha
    cases ha

theorem epf_lcs_slot (t : ObjRef) (c : CapRef) {σ : State Unit} {z : Except LookupFailure (Cap × CslotPtr) × State Unit}
    (hz : z ∈ (ExceptT.run (lookupCapAndSlot (Z := Unit) t c) σ).1) {a : Cap × CslotPtr} (ha : z.1 = Except.ok a) :
    ∃ o, σ.kheap a.2.1 = some o ∧ capOf o a.2.2 = some a.1 := by
  unfold lookupCapAndSlot at hz
  obtain ⟨y1, hy1, h | ⟨r1, hr1, hz2⟩⟩ := epk_bindE_mem hz
  · obtain ⟨e, -, rfl⟩ := h; cases ha
  · obtain ⟨slot, cr⟩ := r1
    have hk := ((epf_lookupSlotForThread_K t c).pres σ y1 hy1).1
    dsimp only at hz2
    obtain ⟨y2, hy2, h2 | ⟨cap, hc, hz3⟩⟩ := epk_bindE_mem hz2
    · obtain ⟨e, -, rfl⟩ := h2; cases ha
    · obtain ⟨w, hw, e⟩ := epk_liftE_mem hy2
      obtain ⟨hw2, o, ho, hco⟩ := getCap_memA hw
      have e1 : cap = w.1 := by have := congrArg Prod.fst e; simp only [] at this; exact (Except.ok.inj (hc.symm.trans this)).symm ▸ rfl
      have e3 : z = (Except.ok (cap, slot), y2.2) := hz3
      rw [e3] at ha
      simp only [] at ha
      injection ha with ha'
      subst ha'
      refine ⟨o, by rw [← hk]; exact ho, ?_⟩
      rw [e1]; exact hco


theorem epf_lookupPhase_slot (thread : ObjRef) (cptr : CapRef) (info : MessageInfo) {σ : State Unit}
    {x : Except Fault EpkLook × State Unit} (hx : x ∈ (ExceptT.run (epk_lookupPhase thread cptr info) σ).1)
    {a : EpkLook} (ha : x.1 = Except.ok a) : ∃ o, x.2.kheap a.1.1 = some o ∧ capOf o a.1.2 = some a.2.1 := by
  have hk := epf_lookupPhase_K thread cptr info σ x hx
  unfold epk_lookupPhase at hx
  obtain ⟨y1, hy1, h1 | ⟨r1, hr1, hx1⟩⟩ := epk_bindE_mem hx
  · obtain ⟨e, -, rfl⟩ := h1; cases ha
  · obtain ⟨cap, slot⟩ := r1
    obtain ⟨z, hz, hz1, -⟩ := epf_cf_ok hy1 hr1
    have hs := epf_lcs_slot thread cptr hz hz1
    dsimp only at hx1
    obtain ⟨y2, hy2, h2 | ⟨b, hb, hx2⟩⟩ := epk_bindE_mem hx1
    · obtain ⟨e, -, rfl⟩ := h2; cases ha
    · obtain ⟨y3, hy3, h3 | ⟨ex, he, hx3⟩⟩ := epk_bindE_mem hx2
      · obtain ⟨e, -, rfl⟩ := h3; cases ha
      · have e : x = (Except.ok (slot, cap, ex, b), y3.2) := hx3
        rw [e] at ha
        simp only [] at ha
        injection ha with ha'
        subst ha'
        obtain ⟨o, ho, hc⟩ := hs
        exact ⟨o, by rw [hk.1]; exact ho, hc⟩

/-! ## The entry theorem, closed under the decode carry -/

theorem epf_hInv (rep : Bool) (hD : epk_DecCarry) :
    ∀ a b c d (p : CapRef), PEg (fl4HandleInvocationR (Z := Unit) rep a b c d p) :=
  fun a b c d p σ hN hG x hx =>
    epk_handleInvocationR_ne rep a b c d p hD
      (fun thread σ' _ hG' _ y hy => epf_getMessageInfo thread hG' hy)
      (fun thread info σ' _ hG' _ x' hx' _ _ => epf_lookupPhase_gate thread p info hG' hx')
      (fun thread buf info σ' hG' ht y hy a ha => epf_getMrs_arg0 hG' ht hy a ha)
      (fun thread info σ' x' hx' a ha => epf_lookupPhase_slot thread p info hx' ha)
      (fun thread buf info σ' y hy => epf_getMrs_kheap hy) hN hG hx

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

/-- **The decode carry holds**: `epda_fl4DecodeInv` (`ExtPresDecArchA`) is `epk_DecCarry`. -/
theorem epf_decCarry : epk_DecCarry := by
  intro calling firstPhase label args cptr slot cap extracaps buffer σ hN hT hc hx hS x hxm
  obtain ⟨hn, hp⟩ := epda_fl4DecodeInv σ hN calling firstPhase label args cptr slot cap extracaps buffer hT hc hx hS x hxm
  refine ⟨hn, fun inv hi => ?_⟩
  have h := hp inv hi
  cases inv with
  | invokeArchObject i => exact ⟨trivial, fun j hj => by cases hj; exact h⟩
  | _ => exact ⟨by simpa [epk_PerfOk, epda_PerfOkAt] using h, fun j hj => by cases hj⟩

/-- **Closed**: the entry `kOpA (.syscall ..) >>= fl4Finish` keeps `NE` from `NE σ` and the retype gate alone. -/
theorem epf_entry_closed (n : I64) (rep : Bool) (call : Syscall) (limit : Nat) (view : State Unit → Fl4TimerView)
    {σ : State Unit} (hN : NE σ) (hG : epk_Gate σ) {x : Unit × State Unit}
    (hx : x ∈ ((kOpA (.syscall n rep call) >>= fun _ => fl4Finish (Z := Unit) limit view) σ).1) : NE x.2 :=
  epf_entry_ne n rep call limit view epf_decCarry hN hG hx

/-- **Closed**: `fl4CallKernel` on any event keeps `NE` from `NE σ` and the retype gate alone. -/
theorem epf_callKernel_closed (limit : Nat) (timer : State Unit → Fl4TimerView) (rep : Bool) (ev : Event)
    {σ : State Unit} (hN : NE σ) (hG : epk_Gate σ) {x : Unit × State Unit}
    (hx : x ∈ (fl4CallKernel (Z := Unit) limit timer rep ev σ).1) : NE x.2 := by
  by_cases h : ∃ c, ev = .syscallEvent c
  · obtain ⟨c, rfl⟩ := h
    exact epf_callKernel_ne limit timer rep c epf_decCarry hN hG hx
  · exact epk_callKernel_other limit timer rep ev (fun c hc => h ⟨c, hc⟩) σ x hx hN

end

end Fl4ProofsA64.P3.Sched

/-! ## Non-vacuity at the witness (W-a / W-b) -/

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64
  Classical

noncomputable section

/-- **W-a**: the retype gate is off at the Send witness (`x2 = 1000`). -/
theorem epf_witSA_gate {now mt sl : U64} {uw : U64 → U64} : epk_Gate (witSA now mt sl uw) := by
  intro tcb h
  obtain ⟨x, hx, hr, -⟩ := epw_witSA_mr0 (now := now) (mt := mt) (sl := sl) (uw := uw)
  have e : (some (KernelObject.tcb tcb) : Option KernelObject) = some (.tcb x) := h.symm.trans hx
  obtain rfl := KernelObject.tcb.inj (Option.some.inj e)
  rw [hr]
  decide

/-- **W-b**: at the Send witness, `NE` and the gate hold, the entry has an outcome, and every outcome keeps `NE`
(under the decode carry). -/
theorem epf_entry_nonvacuous (O : Wit2.OpaqueWA) (hI : ∀ n, Fl4SpecA64.irqOracle n = Fl4SpecA64.irqVGICMaintenance)
    (hD : epk_DecCarry) :
    ∃ (mt sl : U64) (uw : U64 → U64) (number : I64) (rep : Bool) (call : Syscall) (view : State Unit → Fl4TimerView),
      NE (witSA wNow mt sl uw) ∧ epk_Gate (witSA wNow mt sl uw) ∧
        ∃ τ, ((), τ) ∈ ((kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA view)
          (witSA wNow mt sl uw)).1 ∧ NE τ := by
  obtain ⟨r, mt, sl, uw, a, number, rep, call, view, hN, τ, hτ⟩ := epw_entry_nonempty O hI
  exact ⟨mt, sl, uw, number, rep, call, view, hN, epf_witSA_gate, τ, hτ,
    epf_entry_ne number rep call kLimitA view hD hN epf_witSA_gate hτ⟩

/-- **Closed non-vacuity** (W-a, W-b): no remaining decode-carry hypothesis (`hD` discharged); witness-platform
premises [P] `OpaqueWA` and the IRQ-oracle fact `hI` remain, as in `wit_top_send`. -/
theorem epf_entry_nonvacuous_closed (O : Wit2.OpaqueWA) (hI : ∀ n, Fl4SpecA64.irqOracle n = Fl4SpecA64.irqVGICMaintenance) :
    ∃ (mt sl : U64) (uw : U64 → U64) (number : I64) (rep : Bool) (call : Syscall) (view : State Unit → Fl4TimerView),
      NE (witSA wNow mt sl uw) ∧ epk_Gate (witSA wNow mt sl uw) ∧
        ∃ τ, ((), τ) ∈ ((kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA view)
          (witSA wNow mt sl uw)).1 ∧ NE τ :=
  epf_entry_nonvacuous O hI epf_decCarry

end

end Fl4ProofsA64.P3.Wit
