/-
P4 (DESIGN.md §9), L3, AArch64: **`ArchInvOk.vcpu` discharged** (`archInvOk_vcpu`, `ArchInvOk.of_ipa`): only a VCPU cap decodes to a VCPU outcome
(`fl4ArchDec_nv`), `FinK` and the current thread's `FreeSt` carry to the perform state, then `archVcpu_ok`. New module.
-/
import Fl4ProofsA64.P4.AcVcpuDecode
import Fl4ProofsA64.P4.AcArchWireS3b
import Fl4ProofsA64.P4.AcInvCurA

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

/-- Not a VCPU invocation. -/
abbrev NotVcpuInv (i : ArchInvocation) : Prop := ∀ j, i ≠ .invokeVCPU j

/-- Not a VCPU outcome of `fl4ArchDecodeInvocation`. -/
abbrev NotVcpuOut (i : Fl4ArchInvocation) : Prop := (∀ j, i ≠ .spec (.invokeVCPU j)) ∧ ∀ v, i ≠ .vcpu v

theorem notVcpuOut_ext (a : ExtVSpaceInvocation) : NotVcpuOut (.extVSpace a) :=
  ⟨fun j e => Fl4ArchInvocation.noConfusion e, fun v e => Fl4ArchInvocation.noConfusion e⟩

theorem notVcpuOut_derive (a : Fl4SubframeInvocation) : NotVcpuOut (.deriveSubframe a) :=
  ⟨fun j e => Fl4ArchInvocation.noConfusion e, fun v e => Fl4ArchInvocation.noConfusion e⟩

theorem notVcpuOut_tca (a : ObjRef) : NotVcpuOut (.testAndClearAccessed a) :=
  ⟨fun j e => Fl4ArchInvocation.noConfusion e, fun v e => Fl4ArchInvocation.noConfusion e⟩

theorem OkP.liftME {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → β} {m : SEMonad Unit α} (h : OkP P m)
    (hf : ∀ a, P a → Q (f a)) : OkP Q (NonDetE.liftME f m : SEMonad Unit β) := fun σ x hx b hb => by
  obtain ⟨x1, x2⟩ := x
  dsimp only at hb
  subst hb
  obtain ⟨a, hba, hm⟩ := liftME_ok hx
  subst hba
  exact hf a (h σ _ hm a rfl)

theorem OkP.liftE_fail {α : Type} {P : α → Prop} : OkP P (NonDetE.liftE NonDet.fail : SEMonad Unit α) :=
  fun σ x hx b hb => by
    obtain ⟨a, s', h, -⟩ := liftE_mem hx
    exact absurd h (by simp [NonDet.fail])

theorem OkP.pure' {α : Type} {P : α → Prop} (a : α) (h : P a) : OkP P (pure a : SEMonad Unit α) :=
  OkP.returnOk a h

set_option hygiene false in
macro "okn" : tactic => `(tactic|
  repeat' (first
    | exact OkP.throw _
    | exact OkP.returnOk _ (fun j e => by cases e)
    | exact OkP.liftE_fail
    | split
    | dsimp only
    | refine OkP.bind (fun _ => ?_)
    | exact decodeFrInvMap_nv _ _ _ _ _
    | exact decodeFrInvFlush_nv _ _ _ _ _
    | exact decodePtInvMap_nv _ _ _ _ _
    | exact decodeVsInvFlush_nv _ _ _ _ _
    | exact decodeFl4FrInvFlush_nv _ _ _ _ _
    | exact decodeFl4VsInvFlush_nv _ _ _ _ _
    | exact fl4VsFlushFrame_nv _ _ _ _ _ _
    | exact fl4FrFlushFrame_nv _ _ _ _ _ _ _ _ _
    | intro _))

theorem fl4VsFlushFrame_nv (label start fin : Data) (vspace : ObjRef) (asid : Asid) (o : Option (VMPageSize × PTE)) :
    OkP NotVcpuInv (fl4VsFlushFrame label start fin vspace asid o : SEMonad Unit ArchInvocation) := by
  unfold fl4VsFlushFrame
  split <;> okn

theorem fl4FrFlushFrame_nv (label start fin : Data) (p : ObjRef) (pgsz : VMPageSize) (vaddr : VSpaceRef)
    (vspace : ObjRef) (asid : Asid) (o : Option (VMPageSize × PTE)) :
    OkP NotVcpuInv (fl4FrFlushFrame label start fin p pgsz vaddr vspace asid o : SEMonad Unit ArchInvocation) := by
  unfold fl4FrFlushFrame
  split <;> okn

theorem decodeFrInvMap_nv (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    OkP NotVcpuInv (decodeFrInvMap label args cte cap ex : SEMonad Unit ArchInvocation) := by
  unfold decodeFrInvMap
  okn

theorem decodeFrInvFlush_nv (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    OkP NotVcpuInv (decodeFrInvFlush label args cte cap ex : SEMonad Unit ArchInvocation) := by
  unfold decodeFrInvFlush
  okn

theorem decodePtInvMap_nv (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    OkP NotVcpuInv (decodePtInvMap label args cte cap ex : SEMonad Unit ArchInvocation) := by
  unfold decodePtInvMap
  okn

theorem decodeVsInvFlush_nv (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    OkP NotVcpuInv (decodeVsInvFlush label args cte cap ex : SEMonad Unit ArchInvocation) := by
  unfold decodeVsInvFlush
  okn

theorem decodeFl4FrInvFlush_nv (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    OkP NotVcpuInv (decodeFl4FrInvFlush label args cte cap ex : SEMonad Unit ArchInvocation) := by
  unfold decodeFl4FrInvFlush
  okn

theorem decodeFl4VsInvFlush_nv (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    OkP NotVcpuInv (decodeFl4VsInvFlush label args cte cap ex : SEMonad Unit ArchInvocation) := by
  unfold decodeFl4VsInvFlush
  okn

theorem decodeVspace_nv (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    OkP NotVcpuInv (decodeVspaceInvocation label args cte cap ex : SEMonad Unit ArchInvocation) := by
  unfold decodeVspaceInvocation
  okn

theorem decodePageTable_nv (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    OkP NotVcpuInv (decodePageTableInvocation label args cte cap ex : SEMonad Unit ArchInvocation) := by
  unfold decodePageTableInvocation
  okn

theorem decodeFrame_nv (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    OkP NotVcpuInv (decodeFrameInvocation label args cte cap ex : SEMonad Unit ArchInvocation) := by
  unfold decodeFrameInvocation
  okn

theorem decodeAsidControl_nv (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    OkP NotVcpuInv (decodeAsidControlInvocation label args cte cap ex : SEMonad Unit ArchInvocation) := by
  unfold decodeAsidControlInvocation
  okn

theorem decodeAsidPool_nv (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    OkP NotVcpuInv (decodeAsidPoolInvocation label args cte cap ex : SEMonad Unit ArchInvocation) := by
  unfold decodeAsidPoolInvocation
  okn

theorem decodeSgi_nv (cap : ArchCap) : OkP NotVcpuInv (decodeSgiSignalInvocation cap : SEMonad Unit ArchInvocation) := by
  unfold decodeSgiSignalInvocation
  okn

theorem decodeSmc_nv (label : Data) (args : List Data) (cap : ArchCap) :
    OkP NotVcpuInv (decodeSmcInvocation label args cap : SEMonad Unit ArchInvocation) := by
  unfold decodeSmcInvocation
  okn

theorem archDec_nv (label : Data) (args : List Data) (xSlot : CapRef) (cte : CslotPtr) (cap : ArchCap)
    (ex : List (Cap × CslotPtr)) (hc : ∀ v, cap ≠ .vcpuCap v) :
    OkP NotVcpuInv (archDecodeInvocation label args xSlot cte cap ex : SEMonad Unit ArchInvocation) := by
  unfold archDecodeInvocation
  split <;> first
    | exact decodeVspace_nv _ _ _ _ _
    | exact decodePageTable_nv _ _ _ _ _
    | exact decodeFrame_nv _ _ _ _ _
    | exact decodeAsidControl_nv _ _ _ _ _
    | exact decodeAsidPool_nv _ _ _ _ _
    | exact decodeSgi_nv _
    | exact decodeSmc_nv _ _ _
    | exact OkP.liftE_fail
    | exact absurd rfl (hc _)

/-- **Only a VCPU cap decodes to a VCPU outcome** (`.vcpu _`, `.spec (.invokeVCPU _)`). -/
theorem fl4ArchDec_nv (calling : Bool) (l : Fl4Label) (args : List Data) (xSlot : CapRef) (cte : CslotPtr)
    (cap : ArchCap) (ex : List (Cap × CslotPtr)) (hc : ∀ v, cap ≠ .vcpuCap v) :
    OkP NotVcpuOut (fl4ArchDecodeInvocation calling l args xSlot cte cap ex : SEMonad Unit Fl4ArchInvocation) := by
  have S : ∀ {c : ArchCap}, (∀ v, c ≠ .vcpuCap v) → ∀ {l' : Data} {a : List Data} {x : CapRef} {t : CslotPtr}
      {e : List (Cap × CslotPtr)},
      OkP NotVcpuOut (NonDetE.liftME Fl4ArchInvocation.spec (archDecodeInvocation l' a x t c e) :
        SEMonad Unit Fl4ArchInvocation) :=
    fun hc' => OkP.liftME (archDec_nv _ _ _ _ _ _ hc') (fun a ha => ⟨fun j e => ha j (Fl4ArchInvocation.spec.inj e),
      fun v e => by cases e⟩)
  unfold fl4ArchDecodeInvocation
  dsimp only
  repeat' (first
    | exact OkP.throw _
    | exact OkP.returnOk _ (notVcpuOut_ext _)
    | exact OkP.returnOk _ (notVcpuOut_derive _)
    | exact OkP.returnOk _ (notVcpuOut_tca _)
    | exact OkP.pure' _ (notVcpuOut_ext _)
    | exact OkP.pure' _ (notVcpuOut_derive _)
    | exact OkP.pure' _ (notVcpuOut_tca _)
    | exact S hc
    | exact S (fun v e => by cases e)
    | exact absurd rfl (hc _)
    | exact OkP.liftME (decodeFl4FrInvFlush_nv _ _ _ _ _) (fun a ha => ⟨fun j e => ha j (Fl4ArchInvocation.spec.inj e), fun v e => by cases e⟩)
    | exact OkP.liftME (decodeFl4VsInvFlush_nv _ _ _ _ _) (fun a ha => ⟨fun j e => ha j (Fl4ArchInvocation.spec.inj e), fun v e => by cases e⟩)
    | exact OkP.liftME (P := fun _ => True) (fun _ _ _ _ _ => trivial) (fun a _ => notVcpuOut_ext a)
    | refine OkP.bind (fun _ => ?_)
    | dsimp only
    | split
    | intro _)

/-! ## `FinK` and the current thread carry to the perform state -/

theorem capKeep_of_carry {t : ObjRef} {σ σp : State Unit} (C : Carry t σ σp) : CapKeep σ σp := by
  rintro c - ⟨sl, h1, h2⟩
  exact ⟨sl, C.holder h1, by rw [C.caps] at h2; exact h2⟩

theorem Carry.tcb_blk {t : ObjRef} {σ σp : State Unit} (C : Carry t σ σp) {u : ObjRef} {x : Tcb}
    (hx : σ.kheap u = some (.tcb x)) (P : ThreadState → Prop) (hP : ∀ s, P s → ¬ IdleSt s) (hs : P x.tcbState) :
    ∃ x', σp.kheap u = some (.tcb x') ∧ P x'.tcbState ∧ x'.tcbBoundNotification = x.tcbBoundNotification := by
  obtain ⟨st, hx', hst⟩ := C.tcbF u x hx
  refine ⟨_, hx', ?_, rfl⟩
  rcases hst with e | ⟨-, hi0⟩
  · show P st
    rw [e]; exact hs
  · exact (hP _ hs hi0).elim

theorem EpQueuedSt.not_idle {y : Endpoint} {p : ObjRef} {s : ThreadState} (h : EpQueuedSt y p s) (hi : IdleSt s) : False := by
  rcases hi with rfl | rfl | rfl <;> cases y <;> simp [EpQueuedSt] at h

/-- `FinK` holds at the perform state: a `Carry` changes a thread's state only between the idle states. -/
theorem FinK.carry {t : ObjRef} {σ σp : State Unit} (C : Carry t σ σp) (h : FinK σ) : FinK σp where
  rootAligned := h.rootAligned.of_keep (vsKeep_of_carry C)
  frame := frameNoWrap_keep h.frame (capKeep_of_carry C)
  epCap sl p b r hh hc := by
    obtain ⟨y, hy, hq⟩ := h.epCap sl p b r (C.holder hh) (by rw [C.caps] at hc; exact hc)
    refine ⟨y, (C.other p _ (fun _ e => by cases e) (fun _ _ e => by cases e)).2 hy, fun u hu => ?_⟩
    obtain ⟨x, hx, hs⟩ := hq u hu
    obtain ⟨x', hx', hs', -⟩ := C.tcb_blk hx (EpQueuedSt y p) (fun s hs hi => hs.not_idle hi) hs
    exact ⟨x', hx', hs'⟩
  ntfnCap sl p b r hh hc := by
    obtain ⟨y, hy, hq, hb⟩ := h.ntfnCap sl p b r (C.holder hh) (by rw [C.caps] at hc; exact hc)
    refine ⟨y, (C.other p _ (fun _ e => by cases e) (fun _ _ e => by cases e)).2 hy, fun q hq' u hu => ?_, fun u hu => ?_⟩
    · obtain ⟨x, hx, hs⟩ := hq q hq' u hu
      obtain ⟨x', hx', hs', -⟩ := C.tcb_blk hx (· = .blockedOnNotification p)
        (fun s e hi => by subst e; rcases hi with e | e | e <;> cases e) hs
      exact ⟨x', hx', hs'⟩
    · obtain ⟨x, hx, hs⟩ := hb u hu
      obtain ⟨st, hx', -⟩ := C.tcbF u x hx
      exact ⟨_, hx', hs⟩
  replyCap sl r rr hh hc := by
    obtain ⟨z, hz, hq⟩ := h.replyCap sl r rr (C.holder hh) (by rw [C.caps] at hc; exact hc)
    refine ⟨z, (C.other r _ (fun _ e => by cases e) (fun _ _ e => by cases e)).2 hz, fun u hu => ?_⟩
    obtain ⟨x, hx, hs⟩ := hq u hu
    obtain ⟨x', hx', hs', -⟩ := C.tcb_blk hx (fun s => s = .blockedOnReply r ∨ ∃ ep d, s = .blockedOnReceive ep (some r) d)
      (fun s e hi => by rcases hi with rfl | rfl | rfl <;> rcases e with e | ⟨_, _, e⟩ <;> cases e) hs
    exact ⟨x', hx', hs'⟩

theorem FreeSt.of_notQueued {st : ThreadState} (h : ipcQueuedThreadState st = false) : FreeSt st := by
  refine ⟨fun p d e => ?_, fun p r d e => ?_, fun n e => ?_, fun r e => ?_⟩ <;> rw [e] at h <;> cases h

/-- **`ArchInvOk.vcpu`**, discharged. -/
theorem archInvOk_vcpu (aag : PASA L) : ∀ (σ σp : State Unit) (calling : Bool) (l : Fl4Label) (args : List Data)
    (xSlot : CapRef) (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) (inv : Fl4ArchInvocation)
    (s' : State Unit), ArchEntryA σ → PasRefined aag σ → PasRefined aag σp → Carry σ.curThread σ σp →
    σp.curDomain = σ.curDomain → aag.objAbs σ.curThread = aag.subject → HeldAt aag σ cte (.archObjectCap cap) →
    (∀ c ∈ ex, HeldAt aag σ c.2 c.1) →
    (Except.ok inv, s') ∈ ((fl4ArchDecodeInvocation calling l args xSlot cte cap ex : SEMonad Unit Fl4ArchInvocation) σ).1 →
    ((∃ i, inv = .vcpu i) ∨ ∃ j, inv = .spec (.invokeVCPU j)) →
    ∀ y ∈ ((fl4ArchPerformInvocation inv : PMonad Unit (List Data)) σp).1,
      Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  intro σ σp calling l args xSlot cte cap ex inv s' E hp hpp C hcd hown H hx hdec hv y hy
  by_cases hcv : ∃ v, cap = .vcpuCap v
  · obtain ⟨v, rfl⟩ := hcv
    obtain ⟨S, st, LS, A, ar, nA, AR, Z, Hh, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, Es, Rp, Bf, stack, κ, n, s, a, m, X⟩ := E
    have K : FinK σ := FinK.ofEntry X.toJStage3A
    obtain ⟨tc, -, hk, -, hq⟩ := (AcInvCurA.ofEntry X).cur
    exact archVcpu_ok hp hpp C (K.carry C) ⟨tc, hk, FreeSt.of_notQueued hq⟩ H hx K.frame hown hdec hy
  · have hc : ∀ v, cap ≠ .vcpuCap v := fun v e => hcv ⟨v, e⟩
    have N := fl4ArchDec_nv calling l args xSlot cte cap ex hc σ _ hdec inv rfl
    rcases hv with ⟨i, e⟩ | ⟨j, e⟩
    · exact (N.2 i e).elim
    · exact (N.1 j e).elim

/-- The arch arm's premises from the platform width alone: `ArchInvOk` has no [W] left. -/
theorem ArchInvOk.of_ipa (aag : PASA L) (hI : fl4A64Platform.s2IpaBits = 40) : ArchInvOk aag :=
  { ipa := hI, vcpu := archInvOk_vcpu aag }

end

end Fl4ProofsA64.P4
