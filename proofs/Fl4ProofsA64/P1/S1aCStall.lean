/-
P1 (aarch64, A64-P1 completion, stage 1 (a2)): **unknown TCB and SchedContext labels**.

Both decoders may stall a remote thread (`remote_tcb_stall`) before they reject the label, so the state is not
unchanged: the stall is a cap-keeping step (`stall_armS`).

Named premises: [P] `P0.ArchTotal`.
-/
import Fl4ProofsA64.P1.S1aCKeep

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

/-- A TCB label `tcb::decode` knows none of. -/
def UnknownTcbLbl (lbl : U64) : Prop :=
  lbl ≠ fl4_abi.label.TCBSetPACKeys ∧
    lbl ≠ fl4_abi.label.TCBSetHighVSpace ∧
    lbl ≠ fl4_abi.label.TCBSetEPTRoot ∧
    lbl ≠ fl4_abi.label.TCBReadRegisters ∧
    lbl ≠ fl4_abi.label.TCBWriteRegisters ∧
    lbl ≠ fl4_abi.label.TCBCopyRegisters ∧
    lbl ≠ fl4_abi.label.TCBSuspend ∧
    lbl ≠ fl4_abi.label.TCBResume ∧
    lbl ≠ fl4_abi.label.TCBConfigure ∧
    lbl ≠ fl4_abi.label.TCBSetPriority ∧
    lbl ≠ fl4_abi.label.TCBSetMCPriority ∧
    lbl ≠ fl4_abi.label.TCBSetSchedParams ∧
    lbl ≠ fl4_abi.label.TCBSetIPCBuffer ∧
    lbl ≠ fl4_abi.label.TCBSetSpace ∧
    lbl ≠ fl4_abi.label.TCBSetTimeoutEndpoint ∧
    lbl ≠ fl4_abi.label.TCBBindNotification ∧
    lbl ≠ fl4_abi.label.TCBUnbindNotification ∧
    lbl ≠ fl4_abi.label.TCBConfigureSingleStepping ∧
    lbl ≠ fl4_abi.label.TCBSetBreakpoint ∧
    lbl ≠ fl4_abi.label.TCBGetBreakpoint ∧
    lbl ≠ fl4_abi.label.TCBUnsetBreakpoint ∧
    lbl ≠ fl4_abi.label.TCBSetTLSBase ∧
    lbl ≠ fl4_abi.label.TCBSetFlags ∧
    lbl ≠ fl4_abi.label.TCBSetTimer ∧
    lbl ≠ fl4_abi.label.TCBReadFPU ∧
    lbl ≠ fl4_abi.label.TCBWriteFPU

/-- A SchedContext label `schedcontext::decode` knows none of. -/
def UnknownScLbl (lbl : U64) : Prop :=
  lbl ≠ fl4_abi.label.SchedContextConsumed ∧
    lbl ≠ fl4_abi.label.SchedContextBind ∧
    lbl ≠ fl4_abi.label.SchedContextUnbindObject ∧
    lbl ≠ fl4_abi.label.SchedContextUnbind ∧
    lbl ≠ fl4_abi.label.SchedContextYieldTo

/-- **The stall as a cap-keeping step**, from the decode's state. -/
theorem stall_armS {s s1 : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s)
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    ArmQIAt st H Cs OS Vc ia ie s s1 ∧ TabKeepOrZero st s s1 ∧ ArmVsK st H OS Vc s s1 ∧ OSKeep st OS s s1 := by
  have hS := SysL.df P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1
  have hK := ArmVsK.ofDFI I D P B d1
  have a := ArmQIAt.ofStall I h1 d1 ds1 vk1 hS hK
  exact ⟨a.1, a.2, hK, ds1.1⟩

/-- **An unknown TCB label** keeps every capability. -/
theorem syscall.decode_invocation.unknownTcb_armS (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : UnknownTcbLbl lbl) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  refine syscall.decode_invocation.tcbG
    (Φ := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x ∧ ArmVsK st H OS Vc s x ∧
      OSKeep st OS s x)
    ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeepOrZero.refl s, ArmVsK.refl s, OSKeep.rfl' s⟩ a len blk call don fp buf
    fun lbl' call' e => ?_
  subst e
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25⟩ := hl
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  have r := stall_armS I D P B Y h1 d1 ds1 vk1
  simp only [uncurry_apply_pair, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, ↓reduceIte, error.illegal, bind_ok]
  exact (WP.spec_ok _).2 r

/-- **An unknown SchedContext label** keeps every capability. -/
theorem syscall.decode_invocation.unknownSc_armS (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p b : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : UnknownScLbl lbl) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.SchedContext p b) blk call don fp buf extra ⦃ _ s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  have r0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s ∧ ArmVsK st H OS Vc s s ∧ OSKeep st OS s s :=
    ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeepOrZero.refl s, ArmVsK.refl s, OSKeep.rfl' s⟩
  obtain ⟨k0, k1, k2, k3, k4⟩ := hl
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  cases fp
  swap
  · simpa [WP.spec_ok] using r0
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold schedcontext.decode
  step with obj.Sc.tcb.spec as ⟨i, ei⟩
  refine WP.spec_bind (Pₘ := fun r : S × A =>
      ArmQIAt st H Cs OS Vc ia ie s r.1 ∧ TabKeepOrZero st s r.1 ∧ ArmVsK st H OS Vc s r.1 ∧
        OSKeep st OS s r.1) ?_ ?_
  · split
    · refine WP.spec_mono (smp.remote_tcb_stall.delS hA D I a i) ?_
      rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
      exact stall_armS I D P B Y h1 d1 ds1 vk1
    · exact (WP.spec_ok _).2 r0
  rintro ⟨s1, a1⟩ r
  simp only [uncurry_apply_pair, cur_thread_ok, bind_ok, k0, k1, k2, k3, k4, ↓reduceIte, error.illegal]
  exact (WP.spec_ok _).2 r

end Fl4ProofsA64.P1.W7.R.ST
