/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4: FL4's `handle_invocation` on Thread, Untyped, IRQControl and arch caps with standard labels**.
`ConfFl4InvX` excluded these four caps. Here `fl4HandleInvocationR rep` has exactly the outcomes of `handleInvocation` on them too, when the
decoded request is one FL4 leaves to l4v (`xc4fl_inv_eq`; the per-cap equalities are `ConfFl4DelegateX`): TCB: not `tcbSetFlags` and no FL4
extension label; arch: `XflxArchStd`; IRQControl: neither the remapped label nor `irqIssueIRQHandler`; untyped: the type word is not 1.
[S] `XflevInvPre2`: those conditions at the invoked cap; an untyped invocation does not retype a TCB (4 KiB in FL4, 1 object size in l4v:
left out, as in X-C3); a caller that gets an error reply has no IPC buffer. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfFl4InvX
import Fl4Proofs.P4.ConfFl4DelegateX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-- An l4v invocation as FL4's, now including the four classes. -/
def xflevUp2 : Invocation → Fl4Invocation
  | .invokeUntyped i => .invokeUntyped i
  | .invokeTCB i => .invokeTCB i
  | .invokeIRQControl i => .invokeIRQControl (.spec i)
  | .invokeArchObject i => .invokeArchObject (.spec i)
  | i => xflevUp i

/-- What an invocation must satisfy for FL4's perform to be l4v's. -/
def XflevInv2 : Invocation → Prop
  | .invokeUntyped (.retype _ _ _ _ ty _ _ _) => ty ≠ .tcbObject
  | _ => True

/-- The decoded requests on which FL4's decoder is l4v's. -/
def XflevShared2 (label : Data) (args : List Data) : Cap → Prop
  | .threadCap _ => genInvocationType label ≠ .tcbSetFlags ∧ fl4TcbExtLabelOf label = none
  | .archObjectCap a => XflxArchStd label a
  | .irqControlCap => genInvocationType label ≠ .irqIssueIRQHandler ∧ isFl4RemappedLabel label = false
  | .untypedCap _ _ _ _ => dataToNat (the args[0]?) ≠ 1
  | _ => True

/-- `m'` has the outcomes of `m` through `xflevUp2`. -/
def XflevD2 (m' : SEMonad DetExt Fl4Invocation) (m : SEMonad DetExt Invocation) (σ : State DetExt) : Prop :=
  ∀ x, x ∈ (m' σ).1 ↔ ∃ y ∈ (m σ).1, x = (y.1.map xflevUp2, y.2)

theorem xc4fl_liftME_mem {γ β : Type} (k : γ → β) (d : SEMonad DetExt γ) (σ : State DetExt)
    (x : Except SyscallError β × State DetExt) :
    x ∈ ((NonDetE.liftME k d : SEMonad DetExt β) σ).1 ↔ ∃ z ∈ (d σ).1, x = (z.1.map k, z.2) := by
  unfold NonDetE.liftME
  rw [xflev_memE]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  obtain ⟨r, s⟩ := z
  cases r <;> exact Iff.rfl

theorem xc4fl_lift {γ δ : Type} {f : γ → Invocation} {g : δ → Fl4Invocation} {k : γ → δ}
    (h : ∀ c, xflevUp2 (f c) = g (k c)) {d' : SEMonad DetExt δ} {d : SEMonad DetExt γ} {σ : State DetExt}
    (hd : ∀ x, x ∈ (d' σ).1 ↔ ∃ y ∈ (d σ).1, x = (y.1.map k, y.2)) :
    XflevD2 (NonDetE.liftME g d') (NonDetE.liftME f d) σ := by
  intro x
  rw [xc4fl_liftME_mem g d' σ x]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (hd z).mp hz
    refine ⟨(y.1.map f, y.2), (xc4fl_liftME_mem f d σ _).mpr ⟨y, hy, rfl⟩, ?_⟩
    obtain ⟨r, s⟩ := y
    cases r with
    | ok c => exact congrArg (fun v => (Except.ok v, s)) (h c).symm
    | error e => rfl
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (xc4fl_liftME_mem f d σ _).mp hw
    refine ⟨(y.1.map k, y.2), (hd _).mpr ⟨y, hy, rfl⟩, ?_⟩
    obtain ⟨r, s⟩ := y
    cases r with
    | ok c => exact congrArg (fun v => (Except.ok v, s)) (h c)
    | error e => rfl

theorem xc4fl_hd_id {γ : Type} (d : SEMonad DetExt γ) (σ : State DetExt) :
    ∀ x, x ∈ (d σ).1 ↔ ∃ y ∈ (d σ).1, x = (y.1.map id, y.2) := by
  intro x
  constructor
  · intro hx
    refine ⟨x, hx, ?_⟩
    obtain ⟨r, s⟩ := x
    cases r <;> rfl
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨r, s⟩ := y
    cases r <;> exact hy

/-- A decoder with the outcomes of l4v's, on invocations FL4 shares. -/
theorem xc4fl_of_D {m' : SEMonad DetExt Fl4Invocation} {m : SEMonad DetExt Invocation} {σ : State DetExt}
    (h : XflevD m' m σ) : XflevD2 m' m σ := by
  intro x
  rw [h.1 x]
  refine exists_congr fun y => and_congr_right fun hy => ?_
  obtain ⟨r, s⟩ := y
  cases r with
  | error e => exact Iff.rfl
  | ok i =>
    have e : xflevUp2 i = xflevUp i := by
      have hi := h.2 i s hy
      cases i <;> first | exact hi.elim | rfl
    simp only [Except.map, e]

theorem xc4fl_decode {fp : Bool} {lab : Data} {args : List Data} {ci : CapRef} {slot : CslotPtr} {cap : Cap}
    {ex : List (Cap × CslotPtr)} {buf : Option ObjRef} (h : XflevShared2 lab args cap) (σ : State DetExt) :
    XflevD2 (fl4DecodeInvocation fp lab args ci slot cap ex buf) (decodeInvocation fp lab args ci slot cap ex buf) σ := by
  cases cap with
  | threadCap p =>
    unfold fl4DecodeInvocation decodeInvocation
    dsimp only
    by_cases fpc : fp = true
    · simp only [if_pos fpc]
      exact xc4fl_of_D xflevD_err
    · simp only [if_neg fpc]
      rw [xflx_decode_tcb h.1 h.2]
      exact xc4fl_lift (f := Invocation.invokeTCB) (g := Fl4Invocation.invokeTCB) (k := id) (fun _ => rfl) (xc4fl_hd_id _ σ)
  | archObjectCap a =>
    unfold fl4DecodeInvocation decodeInvocation
    dsimp only
    rw [xflx_decode_arch h]
    exact xc4fl_lift (f := Invocation.invokeArchObject) (g := Fl4Invocation.invokeArchObject) (k := Fl4ArchInvocation.spec) (fun _ => rfl) (xc4fl_liftME_mem _ _ σ)
  | irqControlCap =>
    unfold fl4DecodeInvocation decodeInvocation
    dsimp only
    rw [h.2, xflx_decode_irqControl h.1]
    exact xc4fl_lift (f := Invocation.invokeIRQControl) (g := Fl4Invocation.invokeIRQControl) (k := Fl4IrqControlInvocation.spec) (fun _ => rfl) (xc4fl_liftME_mem _ _ σ)
  | untypedCap d p n f =>
    unfold fl4DecodeInvocation decodeInvocation
    dsimp only
    have e := congrArg Prod.fst (xflx_decode_untyped (σ := σ) h lab slot (.untypedCap d p n f) (ex.map Prod.fst))
    exact xc4fl_lift (f := Invocation.invokeUntyped) (g := Fl4Invocation.invokeUntyped) (k := id) (fun _ => rfl) (fun x => (Set.ext_iff.mp e x).trans (xc4fl_hd_id _ σ x))
  | _ =>
    exact xc4fl_of_D (xflev_decode (by first | trivial | exact h) σ)

theorem xc4fl_step {fp : Bool} {cptr : CapRef} {thread : ObjRef} {info : MessageInfo}
    {a : CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef} (s : State DetExt)
    (h : ∀ args s', (args, s') ∈ ((getMrs thread a.2.2.2 info : SMonad DetExt (List Message)) s).1 →
      XflevShared2 info.miLabel args a.2.1) :
    ∀ x, x ∈ ((xflevStep fp cptr thread info a) s).1 ↔
      ∃ y ∈ ((decStepX fp cptr thread info a : SEMonad DetExt Invocation) s).1, x = (y.1.map xflevUp2, y.2) := by
  obtain ⟨slot, cap, extracaps, buffer⟩ := a
  unfold xflevStep decStepX
  dsimp only
  intro x
  rw [xflev_memE]
  constructor
  · rintro ⟨z, hz, k⟩
    obtain ⟨w, hw, rfl⟩ := xflev_liftE_mem.mp hz
    obtain ⟨y, hy, e⟩ := (xc4fl_decode (h w.1 w.2 hw) w.2 x).mp k
    exact ⟨y, xflev_memE.mpr ⟨_, hz, hy⟩, e⟩
  · rintro ⟨y, hy, e⟩
    obtain ⟨z, hz, k⟩ := xflev_memE.mp hy
    obtain ⟨w, hw, rfl⟩ := xflev_liftE_mem.mp hz
    exact ⟨_, hz, (xc4fl_decode (h w.1 w.2 hw) w.2 x).mpr ⟨y, k, e⟩⟩

theorem xc4fl_fin (thread : ObjRef) (blocking calling canDonate : Bool) {i : Invocation} (hi : XflevInv2 i) :
    xflevFin thread blocking calling canDonate (xflevUp2 i) = finX thread blocking calling canDonate i := by
  cases i with
  | invokeUntyped u =>
    cases u with
    | retype a b c d ty e f g =>
      have hp : fl4PerformInvocation (Z := DetExt) blocking calling canDonate
          (.invokeUntyped (.retype a b c d ty e f g)) =
          performInvocation blocking calling canDonate (.invokeUntyped (.retype a b c d ty e f g)) := by
        simp only [fl4PerformInvocation, performInvocation, xflx_perform_untyped hi]
      unfold xflevFin finX
      simp only [xflevUp2, hp]
  | _ => rfl

/-- [S] What makes FL4's invocation of `cptr` l4v's, now with the four classes on standard labels. -/
structure XflevInvPre2 (calling firstPhase : Bool) (cptr : CapRef) (σ : State DetExt) : Prop where
  shared : ∀ info s0, (info, s0) ∈ ((getMessageInfo σ.curThread : SMonad DetExt MessageInfo) σ).1 →
    ∀ a s1, (Except.ok a, s1) ∈ ((frontX σ.curThread cptr info : FMonad DetExt _) s0).1 →
    ∀ args s2, (args, s2) ∈ ((getMrs σ.curThread a.2.2.2 info : SMonad DetExt (List Message)) s1).1 →
      XflevShared2 info.miLabel args a.2.1
  inv : ∀ info s0, (info, s0) ∈ ((getMessageInfo σ.curThread : SMonad DetExt MessageInfo) σ).1 →
    ∀ a s1, (Except.ok a, s1) ∈ ((frontX σ.curThread cptr info : FMonad DetExt _) s0).1 →
    ∀ i s2, (Except.ok i, s2) ∈ ((decStepX firstPhase cptr σ.curThread info a : SEMonad DetExt Invocation) s1).1 →
      XflevInv2 i
  nobuf : calling = true → ∀ info s0, (info, s0) ∈ ((getMessageInfo σ.curThread : SMonad DetExt MessageInfo) σ).1 →
    ∀ a s1, (Except.ok a, s1) ∈ ((frontX σ.curThread cptr info : FMonad DetExt _) s0).1 →
    ∀ e s2, (Except.error e, s2) ∈ ((decStepX firstPhase cptr σ.curThread info a : SEMonad DetExt Invocation) s1).1 →
      RfkPreX σ.curThread s2

/-- **FL4's invocation has the outcomes of l4v's**, on the four classes too. -/
theorem xc4fl_inv_eq {rep calling blocking canDonate firstPhase : Bool} {cptr : CapRef} {σ : State DetExt}
    (h : XflevInvPre2 calling firstPhase cptr σ) :
    ((fl4HandleInvocationR rep calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) σ).1 =
      ((handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) σ).1 := by
  rw [xflev_eqR, handleInvocation_eqX]
  refine xflev_bindE rfl (fun thread s0 h0 => ?_)
  obtain ⟨w, hw, e0⟩ := xflev_liftE_mem.mp h0
  have ew : w = (σ.curThread, σ) := hw
  rw [ew] at e0
  have et : thread = σ.curThread := Except.ok.inj (Prod.mk.inj e0).1
  have es : s0 = σ := (Prod.mk.inj e0).2
  rw [et, es]
  refine xflev_bindE rfl (fun info s1 h1 => ?_)
  obtain ⟨w1, hw1, e1⟩ := xflev_liftE_mem.mp h1
  have mi : (info, s1) ∈ ((getMessageInfo σ.curThread : SMonad DetExt MessageInfo) σ).1 := by
    have a : info = w1.1 := Except.ok.inj (Prod.mk.inj e1).1
    have b : s1 = w1.2 := (Prod.mk.inj e1).2
    rw [a, b]
    exact hw1
  unfold syscall
  refine xflev_bindE rfl (fun rf s2 h2 => ?_)
  cases rf with
  | error f => rfl
  | ok a =>
    obtain ⟨w2, hw2, e2⟩ := xflev_liftE_mem.mp h2
    have fr : (Except.ok a, s2) ∈ ((frontX σ.curThread cptr info : FMonad DetExt _) s1).1 := by
      have x : Except.ok a = w2.1 := Except.ok.inj (Prod.mk.inj e2).1
      have y : s2 = w2.2 := (Prod.mk.inj e2).2
      rw [x, y]
      exact hw2
    have D := xc4fl_step (fp := firstPhase) (cptr := cptr) (thread := σ.curThread) (info := info) (a := a) s2
      (h.shared info s1 mi a s2 fr)
    have Di := h.inv info s1 mi a s2 fr
    dsimp only
    ext r
    rw [xflev_memE, xflev_memE]
    constructor
    · rintro ⟨z, hz, k⟩
      obtain ⟨v, hv, rfl⟩ := xflev_liftE_mem.mp hz
      obtain ⟨y, hy, ev⟩ := (D v).mp hv
      refine ⟨(.ok y.1, y.2), xflev_liftE_mem.mpr ⟨y, hy, rfl⟩, ?_⟩
      obtain ⟨yr, ys⟩ := y
      rw [ev] at k
      cases yr with
      | error er =>
        dsimp only [Except.map] at k ⊢
        have eq : ((NonDetE.liftE (NonDet.when (calling = true) (fl4ReplyFromKernelError rep σ.curThread
            (msgFromSyscallError er))) : PMonad DetExt Unit) ys).1 = ((NonDetE.liftE (NonDet.when (calling = true)
            (replyFromKernel σ.curThread (msgFromSyscallError er))) : PMonad DetExt Unit) ys).1 := by
          refine xflev_bind ?_ (fun _ _ => rfl)
          unfold NonDet.when
          split_ifs with hc
          · exact xflev_rfk (h.nobuf hc info s1 mi a s2 fr er ys hy)
          · rfl
        exact eq ▸ k
      | ok i =>
        dsimp only [Except.map] at k ⊢
        have eq := xc4fl_fin σ.curThread blocking calling canDonate (Di i ys hy)
        exact eq ▸ k
    · rintro ⟨z, hz, k⟩
      obtain ⟨y, hy, rfl⟩ := xflev_liftE_mem.mp hz
      refine ⟨(.ok (y.1.map xflevUp2), y.2), xflev_liftE_mem.mpr ⟨(y.1.map xflevUp2, y.2), (D _).mpr ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
      obtain ⟨yr, ys⟩ := y
      cases yr with
      | error er =>
        dsimp only [Except.map] at k ⊢
        have eq : ((NonDetE.liftE (NonDet.when (calling = true) (fl4ReplyFromKernelError rep σ.curThread
            (msgFromSyscallError er))) : PMonad DetExt Unit) ys).1 = ((NonDetE.liftE (NonDet.when (calling = true)
            (replyFromKernel σ.curThread (msgFromSyscallError er))) : PMonad DetExt Unit) ys).1 := by
          refine xflev_bind ?_ (fun _ _ => rfl)
          unfold NonDet.when
          split_ifs with hc
          · exact xflev_rfk (h.nobuf hc info s1 mi a s2 fr er ys hy)
          · rfl
        exact eq.symm ▸ k
      | ok i =>
        dsimp only [Except.map] at k ⊢
        have eq := xc4fl_fin σ.curThread blocking calling canDonate (Di i ys hy)
        exact eq.symm ▸ k

end

end Fl4Proofs.P4
