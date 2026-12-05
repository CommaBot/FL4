/-
P3 (aarch64, A64-P3 Lift 1b, T3 dispatch): **the IRQ handler arms' `InvSpecA`** (`IRQAckIRQ`, `IRQClearIRQHandler`,
`IRQSetIRQHandler`; `IrqHandlerSpecA.invSpecA`). The IRQ control arms are in `P3/Stage3InvSpecL1IrqCtlA`.

The spec decode of an IRQ handler cap is `irqHandler_specA` (exact branch selection by the generic label); the set
arm's extra cap is the first extra cap of the front end (`exCap0A`: `ExtraOKA` and the first extra slot).

Named premises: those of the arms (`IrqScopeA.sound`). New module.
-/
import Fl4ProofsA64.P3.Stage3InvSpecL1RpA
import Fl4ProofsA64.P3.Stage3DispIrqA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Vcpu Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- **The first extra cap of the front end** at a non-empty first extra slot `x0`: the spec's first extra cap and slot
(the slot is `AbsSlotA`, at the address `x0`) and the cap's relation to FL4's. -/
theorem exCap0A {th : TypedHeapA} {mem : U64 → U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {excaps : List (Cap × CslotPtr)} (hx : ExtraOKA th mem extra excaps) {x0 : U64}
    (he : Aeneas.Std.Array.index_usize extra 0#usize = ok x0) (hx0 : x0 ≠ 0#u64) :
    ∃ cp sl0 erest, excaps = (cp, sl0) :: erest ∧ cslotAddrA sl0 = x0 ∧ AbsSlotA th sl0 ∧
      CapRelA (capAtA mem x0) cp := by
  have ex0 : x0 = exAtA extra 0 := okinj (he.symm.trans (exAtA_idx0 extra))
  cases hcs : excaps with
  | nil => exact absurd (ex0.trans (hx.2.2 0 (by simp [hcs]) (by omega))) hx0
  | cons y rest' =>
    obtain ⟨ps, hth, hsp, hxa, hrel⟩ := hx.2.1 0 (by simp [hcs])
    simp only [hcs, List.getElem_cons_zero] at hth hsp hxa hrel
    refine ⟨y.1, y.2, rest', rfl, ?_, ⟨ps, hsp, Or.inl hth⟩, ?_⟩
    · rw [ex0]; exact hxa.symm
    · rw [ex0]; exact hrel

/-- **An IRQ handler arm's `InvSpecA`**, from the spec decoder's outcome and the invocation's perform. -/
theorem IrqHArm.invSpecA {call blk don : Bool} {ii : IrqHandlerInvocation} {σ σ1 σ' : State Unit} {irq : Irq}
    {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {args : List Data} {cptr : CapRef} (hc : c = .irqHandlerCap irq)
    (hspec : (decodeIrqHandlerInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel)) irq excaps).run σ =
      ({(.ok ii, σ)}, False))
    (hset : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hper : ((), σ') ∈ (fl4InvokeIrqHandler (Z := Unit) ii σ1).1) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  subst hc
  refine ⟨.invokeIRQHandler ii, σ1, ?_, hset, ?_, fun h => by first | cases h | simp_all⟩
  · have : fl4DecodeInvocation (Z := Unit) call false mi.miLabel args cptr sl (.archObjectCap .asidControlCap)
        excaps buffer = _ := rfl
    show (.ok (Fl4Invocation.invokeIRQHandler ii), σ) ∈ ((Fl4Spec.NonDetE.liftME Fl4Invocation.invokeIRQHandler
      (decodeIrqHandlerInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel)) irq excaps)).run σ).1
    rw [run_liftME_okA hspec]
    exact rfl
  · unfold PerfSpecA
    rw [if_pos rfl]
    refine ⟨[], Or.inl ⟨?_, fun _ _ _ => rfl⟩⟩
    have run : fl4PerformInvocation (Z := Unit) blk call don (.invokeIRQHandler ii) =
        (do Fl4Spec.NonDetE.liftE (fl4InvokeIrqHandler (Z := Unit) ii)
            Fl4Spec.NonDetE.returnOk ([] : List Data) : PMonad Unit (List Data)) := by
      cases blk <;> cases call <;> cases don <;> rfl
    rw [run]
    exact perform_thenNilA (liftE_memA hper)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **The IRQ handler arms' `InvSpecA`** (module docstring). -/
theorem IrqScopeA.handlerInvSpecA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : IrqScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ lbl len slot blk call don fp buf
      extra Out)
    (hH : lbl = fl4_abi.label.IRQAckIRQ ∨ lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler)
    {info : msginfo.MessageInfo} (hlI : lbl = info.label)
    {r : core.result.Result Unit error.Exc} {s' : S} {a' : A} {σ' : State Unit}
    (hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
      ok (r, s', a')) (hOut : Out σ')
    {done : Bool} (hdone : (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted))
    {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {args : List Data} (F : FrontPinA Z.th σ slot mi sl c excaps buffer args) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps) (B : ArgsLabA st s info buf mi args) (cptr : CapRef) :
    InvSpecA call blk don done mi.miLabel args cptr sl c excaps buffer σ σ' := by
  have hdn : r = .Ok () → done = true := fun e => by
    rcases hdone with ⟨h2, -⟩ | ⟨-, h2⟩
    · exact h2
    · rw [e] at h2; cases h2
  have hlab : mi.miLabel = lbl.bv := by rw [B.1, hlI]
  cases h with
  | ack hv _ irq hsl hcov hcap _ _ _ _ _ _ _ hext =>
    obtain ⟨⟨r0, s0, a0⟩, e, hr0, σ1, σ2, h1, h2, -, J2⟩ := spec_existsA (J.irqAckA hv hsl hcov irq extra hext)
    rw [hcap, decodeIrqHandler_programA] at hd
    have hr : r = r0 := (Prod.mk.inj (okinj (hd.symm.trans e))).1
    rw [hdn (hr.trans hr0)]
    obtain ⟨σ1', e1, e2⟩ := hOut
    have hc2 : CapEqA (.IrqHandler irq) c := by rw [← hcap]; exact hc.2
    have hgt : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .irqAckIRQ := by
      rw [hlab]
      refine genLabel_specA ?_
      rw [fl4_abi.label.IRQAckIRQ]; rfl
    refine IrqHArm.invSpecA (ii := .aCKIrq (BitVec.ofNat 13 irq.val)) (show c = _ from
      (show absCapA (.IrqHandler irq) = c from hc2).symm) ?_ e1 e2
    refine (irqHandler_specA _).trans ?_
    rw [hgt]
  | clear hCs h1 hmb hmax htu _ irq hsl hcov hcap _ _ _ _ _ _ _ hext hSC hvs hvc site =>
    obtain ⟨s2, a2, σ1, σ2, hdec, hset, hstep, hcur, hR⟩ := J.irqClearA (hCnt := hCnt) hA hM hPl hfm hCs h1 hmb hmax htu hsl hcov hcap
      hext hSC hvs hvc site
    have hr : r = .Ok () := (Prod.mk.inj (okinj (hd.symm.trans hdec))).1
    rw [hdn hr]
    obtain ⟨σ1', e1, e2⟩ := hOut
    have hc2 : CapEqA (.IrqHandler irq) c := by rw [← hcap]; exact hc.2
    have hgt : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .irqClearIRQHandler := by
      rw [hlab]
      refine genLabel_specA ?_
      rw [fl4_abi.label.IRQClearIRQHandler]; rfl
    refine IrqHArm.invSpecA (ii := .clearIRQHandler (BitVec.ofNat 13 irq.val)) (show c = _ from
      (show absCapA (.IrqHandler irq) = c from hc2).symm) ?_ e1 e2
    refine (irqHandler_specA _).trans ?_
    rw [hgt]
  | set hCs h1 hmb hmax htu _ irq hsl hcov hcap _ _ _ _ _ _ _ hext hSC hvs hvc site x0 pn bg recv hx0 hx1 hnc ss hAs
      hss =>
    obtain ⟨ps, hCsS, hpn⟩ := J.toJStage3A.cnAbs_ofA (hSC x0 (extra_memA hx0) hx1) hAs hss
    obtain ⟨s3, a3, σ1, σ3, hdec, hset, hstep, hcur, hR⟩ := J.irqSetA (hCnt := hCnt) hA hM hPl hfm hCs h1 hmb hmax htu hsl hcov hcap
      hext hSC hvs hvc site hx0 hx1 hnc ss hCsS hss hpn
    have hr : r = .Ok () := (Prod.mk.inj (okinj (hd.symm.trans hdec))).1
    rw [hdn hr]
    obtain ⟨σ1', e1, e2⟩ := hOut
    have hc2 : CapEqA (.IrqHandler irq) c := by rw [← hcap]; exact hc.2
    obtain ⟨cp, sl0, erest, hexc, hsl0, hab0, hrel0⟩ := exCap0A hx hx0 hx1
    have esl : sl0 = ss := cslotAddrA_inj J.j.1.place hab0 hAs (hsl0.trans hss.symm)
    subst esl
    have ecp : cp = absCapA (.Notification pn bg true recv) := by
      have h3 : CapEqA (.Notification pn bg true recv) cp := by
        rw [← hnc]; rw [capAtA_eq] at hrel0; exact hrel0.2
      exact (show absCapA (.Notification pn bg true recv) = cp from h3).symm
    subst ecp
    subst hexc
    have hgt : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .irqSetIRQHandler := by
      rw [hlab]
      refine genLabel_specA ?_
      rw [fl4_abi.label.IRQSetIRQHandler]; rfl
    refine IrqHArm.invSpecA (ii := .setIRQHandler (BitVec.ofNat 13 irq.val)
      (absCapA (.Notification pn bg true recv)) sl0) (show c = _ from
      (show absCapA (.IrqHandler irq) = c from hc2).symm) ?_ e1 e2
    refine (irqHandler_specA _).trans ?_
    rw [hgt]
    simp only [if_pos (show isNtfnCap (absCapA (.Notification pn bg true recv)) = true ∧
      AllowSend ∈ capRights (absCapA (.Notification pn bg true recv)) from ⟨rfl, rfl⟩)]
  | _ =>
    exfalso
    rcases hH with h | h | h <;> revert h <;>
      simp only [fl4_abi.label.IRQIssueIRQHandler, fl4_abi.label.ARMIRQIssueIRQHandlerTrigger,
        fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore, fl4_abi.label.ARMIRQIssueIRQHandlerMSI,
        fl4_abi.label.IRQAckIRQ, fl4_abi.label.IRQClearIRQHandler, fl4_abi.label.IRQSetIRQHandler] <;> decide

end

end

end Fl4ProofsA64.P3
