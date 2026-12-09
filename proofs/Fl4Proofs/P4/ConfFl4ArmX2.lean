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

end

end Fl4Proofs.P4
