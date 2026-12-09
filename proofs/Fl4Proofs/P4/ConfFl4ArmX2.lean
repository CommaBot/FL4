/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4: the quiet FL4 TCB extension arms through `fl4HandleInvocationR`**: `setBreakpoint`,
`unsetBreakpoint`, `writeFpu` and `setTimer` on a thread cap (`xc4fl_handle_quiet`), from `ConfFl4HandleX`: the decode is the `NdSimE`
of `ConfFl4ExtX`, the perform is `invokeFl4Tcb_quiet_rr`, and the performs leave the heap alone (`xc4fl_quiet_kheap`), so the tail's
premise carries over. [S] the first phase is over, the invoked cap is a thread cap with one of those four labels, the caller is readable
(from `FrontPreX`), **the decoded request is quiet (`hq`, `XflxQuiet`): for `setTimer` this is proved in `ConfFl4ArmX`, for the other
three it is a premise on the decoder's outcomes**, and the thread's state after `setThreadState restart` satisfies `TailOkX`.
[P] `X86HwP`. No [J]/[W]. Not covered: `pml4Flush`, `fl4ArchCheckIrq` (IRQ issue), `deriveSubframe` (needs an extra cap) through the handler.
-/
import Fl4Proofs.P4.ConfFl4ArmX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The four arms. -/
def XflxArm (e : Fl4TcbExtLabel) : Prop :=
  e = .setBreakpoint ∨ e = .unsetBreakpoint ∨ e = .writeFpu ∨ e = .setTimer

theorem xc4fl_dec_ext {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hc : aag.canRead s.curThread) {fp : Bool} (hfp : fp = false) {label : Data} {e : Fl4TcbExtLabel}
    (hl : fl4TcbExtLabelOf label = some e) (hn : XflxArm e)
    (args : List Data) (cptr : CapRef) (slot : CslotPtr) (p : ObjRef) :
    NdSimE (fl4DecodeInvocation fp label args cptr slot (.threadCap p) [] none : SEMonad DetExt Fl4Invocation) s t := by
  have hg := xc4fl_ext_gen hl
  unfold fl4DecodeInvocation
  dsimp only
  rw [if_neg (by simp [hfp])]
  unfold fl4DecodeTcbInvocation
  rw [if_neg (by rw [hg]; intro h; cases h), hl]
  dsimp only
  refine xc4fl_liftME_sim ?_
  rcases hn with rfl | rfl | rfl | rfl
  · unfold decodeFl4TcbExt; exact decodeFl4SetBreakpoint_sim hI hA hc p
  · unfold decodeFl4TcbExt; exact decodeFl4UnsetBreakpoint_sim hI hA hc none p
  · unfold decodeFl4TcbExt; exact decodeFl4FpuTransfer_sim false args p []
  · unfold decodeFl4TcbExt; exact decodeFl4SetTimer_sim args p

/-- A quiet invocation leaves the heap alone. -/
theorem xc4fl_quiet_kheap {i : Fl4TcbInvocation} (h : XflxQuiet i) {s1 s2 : State DetExt} {reply : List Data}
    (p1 : (Except.ok reply, s2) ∈ ((invokeFl4Tcb i : PMonad DetExt (List Data)) s1).1) : s2.kheap = s1.kheap := by
  cases i with
  | setBreakpoint =>
    unfold invokeFl4Tcb at p1
    rw [(Prod.mk.inj (returnOkE_mem p1)).2]
  | unsetBreakpoint =>
    unfold invokeFl4Tcb at p1
    rw [(Prod.mk.inj (returnOkE_mem p1)).2]
  | fpuTransfer tp toFrame frame =>
    subst h
    unfold invokeFl4Tcb at p1
    simp only [Bool.false_eq_true, if_false] at p1
    rw [(Prod.mk.inj (returnOkE_mem p1)).2]
  | setTimer tp d b =>
    unfold invokeFl4Tcb at p1
    obtain ⟨a, sa, ha, e⟩ := liftE_mem p1
    obtain ⟨-, e2⟩ := Prod.mk.inj e
    obtain ⟨⟨v, s3⟩, h1, h2⟩ := bind_mem ha
    obtain ⟨-, e1⟩ := h1
    obtain ⟨⟨u, s4⟩, h3, h4⟩ := bind_mem h2
    obtain ⟨-, e3⟩ := Prod.mk.inj (show (u, s4) = ((), { s3 with reprogramTimer := s3.reprogramTimer || v }) from h3)
    obtain ⟨-, es⟩ := Prod.mk.inj (pure_mem h4)
    rw [e2, es, e3, show s3 = s1 from e1]
  | _ => exact h.elim

/-- **The quiet TCB extension arms through `fl4HandleInvocationR`.** -/
theorem xc4fl_handle_quiet [X86HwP] {aag : PASX L} {l : L} {rep calling blocking canDonate : Bool} {cptr : CapRef}
    {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (front : FrontPreX aag s.curThread s) (refT : PasRefined aag t)
    (reply : calling = true → RfkPreX s.curThread s ∧ RfkPreX s.curThread t) (tail : TailOkX aag calling s.curThread s)
    (fault : ∀ info, (info, s) ∈ ((getMessageInfo s.curThread : SMonad DetExt MessageInfo) s).1 →
      ∀ f, (Except.error f, s) ∈ ((frontX s.curThread cptr info : FMonad DetExt _) s).1 →
        FaultArmPreX aag blocking s.curThread f s t)
    (hcap : ∀ info, (info, s) ∈ ((getMessageInfo s.curThread : SMonad DetExt MessageInfo) s).1 →
      ∀ slot cap, (Except.ok (cap, slot), s) ∈ ((lookupCapAndSlot s.curThread cptr : LFMonad DetExt (Cap × CslotPtr)) s).1 →
        ∃ p e, cap = .threadCap p ∧ fl4TcbExtLabelOf info.miLabel = some e ∧ XflxArm e)
    (hq : ∀ info, (info, s) ∈ ((getMessageInfo s.curThread : SMonad DetExt MessageInfo) s).1 →
      ∀ slot cap oper, (Except.ok (cap, slot), s) ∈ ((lookupCapAndSlot s.curThread cptr : LFMonad DetExt (Cap × CslotPtr)) s).1 →
        (Except.ok oper, s) ∈ ((xflevStep false cptr s.curThread info (slot, cap, [], none) : SEMonad DetExt Fl4Invocation) s).1 →
        ∃ i, oper = .invokeFl4TCB i ∧ XflxQuiet i)
    (hT : ∀ s1, ((), s1) ∈ ((setThreadState s.curThread .restart : SMonad DetExt Unit) s).1 → TailOkX aag calling s.curThread s1) :
    ERun aag l (fl4HandleInvocationR rep calling blocking canDonate false cptr : PMonad DetExt Unit) s t := by
  have hc : aag.canRead s.curThread := canRead_of_owned front.own
  refine xc4fl_handle_rr hI hA
    { front := front, refT := refT, reply := reply, tail := tail, fault := fault, dec := ?_, perf := ?_ }
  · intro info hm slot cap hlk
    obtain ⟨p, e, rfl, hl, hn⟩ := hcap info hm slot cap hlk
    exact xc4fl_step_sim hI hA front false cptr info slot _ (fun args => xc4fl_dec_ext hI hA hc rfl hl hn args cptr slot p)
  · intro info hm slot cap oper hlk hd s1 t1 g1 g2 hI1 hA1
    obtain ⟨i, rfl, hqi⟩ := hq info hm slot cap oper hlk hd
    refine ⟨invokeFl4Tcb_quiet_rr hI1 hA1 i hqi, fun reply s2 p1 => ?_⟩
    obtain ⟨x, hk, hsc, hbuf⟩ := hT s1 g1
    exact ⟨x, by rw [xc4fl_quiet_kheap hqi p1]; exact hk, hsc, hbuf⟩

theorem xc4fl_dec_pml4Flush {aag : PASX L} {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {fp : Bool} {label : Data} (hl : dataToNat label = fl4Pml4FlushLabel) (p : ObjRef) (m : Option Asid)
    (ha : ∀ a, m = some a → aag.asidAbs a = aag.subject) (args : List Data) (cptr : CapRef) (slot : CslotPtr) :
    NdSimE (fl4DecodeInvocation fp label args cptr slot (.archObjectCap (.pml4Cap p m)) [] none : SEMonad DetExt Fl4Invocation) s t := by
  unfold fl4DecodeInvocation
  dsimp only
  unfold fl4ArchDecodeInvocation
  dsimp only
  rw [if_pos hl]
  exact xc4fl_liftME_sim (xc4fl_liftME_sim (decodePml4Flush_sim aag l hp hI hA p m ha))

theorem xc4fl_shape_pml4Flush {fp : Bool} {label : Data} (hl : dataToNat label = fl4Pml4FlushLabel) (p : ObjRef) (m : Option Asid)
    (args : List Data) (cptr : CapRef) (slot : CslotPtr) (σ : State DetExt) {y : Except SyscallError Fl4Invocation × State DetExt}
    (hy : y ∈ ((fl4DecodeInvocation fp label args cptr slot (.archObjectCap (.pml4Cap p m)) [] none : SEMonad DetExt Fl4Invocation) σ).1)
    {oper : Fl4Invocation} (ho : y.1 = Except.ok oper) : ∃ i, oper = .invokeArchObject (.pml4Flush i) := by
  unfold fl4DecodeInvocation at hy
  dsimp only at hy
  unfold fl4ArchDecodeInvocation at hy
  dsimp only at hy
  rw [if_pos hl] at hy
  obtain ⟨z, hz, rfl⟩ := (xc4fl_liftME_mem _ _ σ y).mp hy
  obtain ⟨w, hw, rfl⟩ := (xc4fl_liftME_mem _ _ σ z).mp hz
  obtain ⟨wr, ws⟩ := w
  cases wr with
  | ok c =>
    simp only [Except.map] at ho
    exact ⟨c, (Except.ok.inj ho).symm⟩
  | error er =>
    simp only [Except.map] at ho
    cases ho

theorem xc4fl_flush_kheap {b c d : Bool} {i : Fl4Pml4Invocation} {s1 s2 : State DetExt} {reply : List Data}
    (p1 : (Except.ok reply, s2) ∈ ((fl4PerformInvocation b c d (.invokeArchObject (.pml4Flush i)) : PMonad DetExt (List Data)) s1).1) :
    s2.kheap = s1.kheap := by
  obtain ⟨a, sa, ha, e⟩ := liftE_mem p1
  obtain ⟨-, e2⟩ := Prod.mk.inj e
  cases i with
  | flush p asid =>
    obtain ⟨⟨u, s3⟩, h1, h2⟩ := bind_mem ha
    have k := (doMachineOp_kheap (σ := s1) (x := (u, s3)) h1).1
    obtain ⟨-, es⟩ := Prod.mk.inj (pure_mem h2)
    rw [e2, es]
    exact k

/-- **`X64PML4Flush` through `fl4HandleInvocationR`.** -/
theorem xc4fl_handle_pml4Flush [X86HwP] {aag : PASX L} {l : L} {rep calling blocking canDonate firstPhase : Bool} {cptr : CapRef}
    {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (front : FrontPreX aag s.curThread s) (refT : PasRefined aag t)
    (reply : calling = true → RfkPreX s.curThread s ∧ RfkPreX s.curThread t) (tail : TailOkX aag calling s.curThread s)
    (fault : ∀ info, (info, s) ∈ ((getMessageInfo s.curThread : SMonad DetExt MessageInfo) s).1 →
      ∀ f, (Except.error f, s) ∈ ((frontX s.curThread cptr info : FMonad DetExt _) s).1 →
        FaultArmPreX aag blocking s.curThread f s t)
    (hcap : ∀ info, (info, s) ∈ ((getMessageInfo s.curThread : SMonad DetExt MessageInfo) s).1 →
      ∀ slot cap, (Except.ok (cap, slot), s) ∈ ((lookupCapAndSlot s.curThread cptr : LFMonad DetExt (Cap × CslotPtr)) s).1 →
        ∃ p m, cap = .archObjectCap (.pml4Cap p m) ∧ dataToNat info.miLabel = fl4Pml4FlushLabel ∧
          ∀ a, m = some a → aag.asidAbs a = aag.subject)
    (hT : ∀ s1, ((), s1) ∈ ((setThreadState s.curThread .restart : SMonad DetExt Unit) s).1 → TailOkX aag calling s.curThread s1) :
    ERun aag l (fl4HandleInvocationR rep calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) s t := by
  refine xc4fl_handle_rr hI hA
    { front := front, refT := refT, reply := reply, tail := tail, fault := fault, dec := ?_, perf := ?_ }
  · intro info hm slot cap hlk
    obtain ⟨p, m, rfl, hl, ha⟩ := hcap info hm slot cap hlk
    exact xc4fl_step_sim hI hA front firstPhase cptr info slot _
      (fun args => xc4fl_dec_pml4Flush front.refined hI hA hl p m ha args cptr slot)
  · intro info hm slot cap oper hlk hd s1 t1 g1 g2 hI1 hA1
    obtain ⟨p, m, rfl, hl, ha⟩ := hcap info hm slot cap hlk
    have shape : ∃ i, oper = .invokeArchObject (.pml4Flush i) := by
      unfold xflevStep at hd
      dsimp only at hd
      obtain ⟨z, hz, k⟩ := xflev_memE.mp hd
      obtain ⟨w, hw, rfl⟩ := xflev_liftE_mem.mp hz
      exact xc4fl_shape_pml4Flush hl p m w.1 cptr slot w.2 k rfl
    obtain ⟨i, rfl⟩ := shape
    refine ⟨liftE_rr ?_, fun reply s2 p1 => ?_⟩
    · intro x hx y hy
      obtain ⟨a, h1, h2⟩ := bind_mem hx
      obtain ⟨b, g1', g2'⟩ := bind_mem hy
      obtain ⟨-, I, A⟩ := performPml4Flush_rr hI1 hA1 i a h1 b g1'
      rw [pure_mem h2, pure_mem g2']
      exact ⟨rfl, I, A⟩
    · obtain ⟨x, hk, hsc, hbuf⟩ := hT s1 g1
      exact ⟨x, by rw [xc4fl_flush_kheap p1]; exact hk, hsc, hbuf⟩

end

end Fl4Proofs.P4
