/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4: the decoded request of the quiet TCB extension arms is quiet** (the premise `hq` of
`xc4fl_handle_quiet`, `ConfFl4ArmX2`), proved for `unsetBreakpoint`, `writeFpu` and `setTimer` (`xc4fl_hq`): `unsetBreakpoint` decodes
only to `unsetBreakpoint`; `setTimer` only to `setTimer`; `writeFpu` through `fl4HandleInvocationR` has no extra cap, so it never decodes.
**`setBreakpoint` is not proved** (its decoder has about fifteen checks): it stays a premise. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfFl4ArmX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

theorem xc4fl_quiet_unset (args : List Data) (cptr : CapRef) (σ : State DetExt) (p : ObjRef)
    {y : Except SyscallError Fl4TcbInvocation × State DetExt} (hz : y ∈ ((decodeFl4UnsetBreakpoint none p : SEMonad DetExt Fl4TcbInvocation) σ).1)
    {i : Fl4TcbInvocation} (ho : y.1 = Except.ok i) : XflxQuiet i := by
  unfold decodeFl4UnsetBreakpoint fl4CheckBpNum at hz
  rcases bindE_mem hz with ⟨a, s1, h1, h2⟩ | ⟨er, s1, h1, h2⟩
  · rcases bindE_mem h2 with ⟨b, s2, h3, h4⟩ | ⟨er, s2, h3, h4⟩
    · rw [(Prod.mk.inj (returnOkE_mem h4)).1] at ho
      cases Except.ok.inj ho
      trivial
    · rw [h4] at ho
      cases ho
  · rw [h2] at ho
    cases ho

theorem xc4fl_quiet_fpu (args : List Data) (σ : State DetExt) (p : ObjRef)
    {y : Except SyscallError Fl4TcbInvocation × State DetExt} (hz : y ∈ ((decodeFl4FpuTransfer false args p [] : SEMonad DetExt Fl4TcbInvocation) σ).1)
    {i : Fl4TcbInvocation} (ho : y.1 = Except.ok i) : XflxQuiet i := by
  unfold decodeFl4FpuTransfer at hz
  rcases bindE_mem hz with ⟨a, s1, h1, h2⟩ | ⟨er, s1, h1, h2⟩
  · unfold NonDetE.whenE at h1
    rw [if_pos (Or.inl rfl)] at h1
    cases (Prod.mk.inj h1).1
  · rw [h2] at ho
    cases ho

/-- **The premise `hq` for `unsetBreakpoint`, `writeFpu` and `setTimer`.** -/
theorem xc4fl_hq {label : Data} {e : Fl4TcbExtLabel} (hl : fl4TcbExtLabelOf label = some e)
    (hn : e = .unsetBreakpoint ∨ e = .writeFpu ∨ e = .setTimer)
    (args : List Data) (cptr : CapRef) (slot : CslotPtr) (p : ObjRef) (σ : State DetExt)
    {y : Except SyscallError Fl4Invocation × State DetExt}
    (hy : y ∈ ((fl4DecodeInvocation false label args cptr slot (.threadCap p) [] none : SEMonad DetExt Fl4Invocation) σ).1)
    {oper : Fl4Invocation} (ho : y.1 = Except.ok oper) : ∃ i, oper = .invokeFl4TCB i ∧ XflxQuiet i := by
  have hg := xc4fl_ext_gen hl
  unfold fl4DecodeInvocation at hy
  dsimp only at hy
  rw [if_neg (by simp)] at hy
  unfold fl4DecodeTcbInvocation at hy
  rw [if_neg (by rw [hg]; intro h; cases h), hl] at hy
  dsimp only at hy
  obtain ⟨z, hz, rfl⟩ := (xc4fl_liftME_mem _ _ σ y).mp hy
  obtain ⟨zr, zs⟩ := z
  cases zr with
  | error er => cases ho
  | ok c =>
    simp only [Except.map] at ho
    obtain rfl := Except.ok.inj ho
    refine ⟨c, rfl, ?_⟩
    rcases hn with rfl | rfl | rfl
    · unfold decodeFl4TcbExt at hz
      exact xc4fl_quiet_unset args cptr σ p hz rfl
    · unfold decodeFl4TcbExt at hz
      exact xc4fl_quiet_fpu args σ p hz rfl
    · unfold decodeFl4TcbExt at hz
      unfold decodeFl4SetTimer at hz
      rcases bindE_mem hz with ⟨a, s1, h1, h2⟩ | ⟨er, s1, h1, h2⟩
      · obtain ⟨ez, -⟩ := Prod.mk.inj (returnOkE_mem h2)
        cases Except.ok.inj ez
        trivial
      · cases h2

variable {L : Type} [HasIoAbs L]

/-- **`unsetBreakpoint`, `writeFpu` and `setTimer` through `fl4HandleInvocationR`**, with the decoded request's quietness proved. -/
theorem xc4fl_handle_quiet3 [X86HwP] {aag : PASX L} {l : L} {rep calling blocking canDonate : Bool} {cptr : CapRef}
    {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (front : FrontPreX aag s.curThread s) (refT : PasRefined aag t)
    (reply : calling = true → RfkPreX s.curThread s ∧ RfkPreX s.curThread t) (tail : TailOkX aag calling s.curThread s)
    (fault : ∀ info, (info, s) ∈ ((getMessageInfo s.curThread : SMonad DetExt MessageInfo) s).1 →
      ∀ f, (Except.error f, s) ∈ ((frontX s.curThread cptr info : FMonad DetExt _) s).1 →
        FaultArmPreX aag blocking s.curThread f s t)
    (hcap : ∀ info, (info, s) ∈ ((getMessageInfo s.curThread : SMonad DetExt MessageInfo) s).1 →
      ∀ slot cap, (Except.ok (cap, slot), s) ∈ ((lookupCapAndSlot s.curThread cptr : LFMonad DetExt (Cap × CslotPtr)) s).1 →
        ∃ p e, cap = .threadCap p ∧ fl4TcbExtLabelOf info.miLabel = some e ∧
          (e = .unsetBreakpoint ∨ e = .writeFpu ∨ e = .setTimer))
    (hT : ∀ s1, ((), s1) ∈ ((setThreadState s.curThread .restart : SMonad DetExt Unit) s).1 → TailOkX aag calling s.curThread s1) :
    ERun aag l (fl4HandleInvocationR rep calling blocking canDonate false cptr : PMonad DetExt Unit) s t := by
  refine xc4fl_handle_quiet hI hA front refT reply tail fault ?_ ?_ hT
  · intro info hm slot cap hlk
    obtain ⟨p, e, rfl, hl, hn⟩ := hcap info hm slot cap hlk
    refine ⟨p, e, rfl, hl, ?_⟩
    rcases hn with rfl | rfl | rfl <;> simp [XflxArm]
  · intro info hm slot cap oper hlk hd
    obtain ⟨p, e, rfl, hl, hn⟩ := hcap info hm slot cap hlk
    unfold xflevStep at hd
    dsimp only at hd
    obtain ⟨z, hz, k⟩ := xflev_memE.mp hd
    obtain ⟨w, hw, rfl⟩ := xflev_liftE_mem.mp hz
    exact xc4fl_hq hl hn w.1 cptr slot p w.2 k rfl

end

end Fl4Proofs.P4
