/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: FL4's `handle_invocation` on the invocations it shares with l4v**.
`fl4DecodeInvocation` / `fl4PerformInvocation` differ from `decodeInvocation` / `performInvocation` only for Thread, Untyped,
IRQControl and arch caps. On any other invoked cap `fl4HandleInvocationR rep` has exactly the outcomes of `handleInvocation`
(`xflev_inv_eq`); with `rep` the error reply agrees for a caller without an IPC buffer.

[S] `XflevInvPre`: the invoked cap is not one of those four; a caller that gets an error reply has no IPC buffer.
**Not covered: invocations of Thread, Untyped, IRQControl and arch caps.** No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfFl4DecodeX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-! ### The whole invocation -/

theorem xflev_rfk {rep : Bool} {t : ObjRef} {x : Data × List Data} {σ : State DetExt} (h : RfkPreX t σ) :
    (fl4ReplyFromKernelError (Z := DetExt) rep t x σ).1 = (replyFromKernel (Z := DetExt) t x σ).1 := by
  cases rep
  · rfl
  obtain ⟨y, hk, hf⟩ := h
  have nb : ipcBufOf true y = none := by
    unfold ipcBufOf
    rw [hf]
  have lb : lookupIpcBuffer (Z := DetExt) true t σ = ({(none, σ)}, False) := by
    rw [lookupIpcBuffer_eq hk, nb]
  unfold fl4ReplyFromKernelError replyFromKernel
  rw [if_pos rfl]
  refine xflev_bind rfl (fun z hz => ?_)
  have ez : z = (x, σ) := hz
  rw [ez]
  obtain ⟨label, msg⟩ := x
  dsimp only
  rw [nd_bind_one lb, nd_bind_one lb]

/-- [S] What makes FL4's invocation of `cptr` l4v's. -/
structure XflevInvPre (calling firstPhase : Bool) (cptr : CapRef) (σ : State DetExt) : Prop where
  shared : ∀ info s0, (info, s0) ∈ ((getMessageInfo σ.curThread : SMonad DetExt MessageInfo) σ).1 →
    ∀ a s1, (Except.ok a, s1) ∈ ((frontX σ.curThread cptr info : FMonad DetExt _) s0).1 → XflevShared a.2.1
  nobuf : calling = true → ∀ info s0, (info, s0) ∈ ((getMessageInfo σ.curThread : SMonad DetExt MessageInfo) σ).1 →
    ∀ a s1, (Except.ok a, s1) ∈ ((frontX σ.curThread cptr info : FMonad DetExt _) s0).1 →
    ∀ e s2, (Except.error e, s2) ∈ ((decStepX firstPhase cptr σ.curThread info a : SEMonad DetExt Invocation) s1).1 →
      RfkPreX σ.curThread s2

/-- FL4's decode step. -/
def xflevStep (fp : Bool) (cptr : CapRef) (thread : ObjRef) (info : MessageInfo) :
    CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef → SEMonad DetExt Fl4Invocation :=
  fun (slot, cap, extracaps, buffer) => do
    let args ← NonDetE.liftE <| getMrs thread buffer info
    fl4DecodeInvocation fp info.miLabel args cptr slot cap extracaps buffer

def xflevFin (thread : ObjRef) (blocking calling canDonate : Bool) (oper : Fl4Invocation) : PMonad DetExt Unit := do
  withoutPreemption <| setThreadState thread .restart
  let reply ← fl4PerformInvocation blocking calling canDonate oper
  withoutPreemption <| hiTailX thread calling reply

theorem xflev_eqR (rep calling blocking canDonate firstPhase : Bool) (cptr : CapRef) :
    (fl4HandleInvocationR rep calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) = (do
      let thread ← NonDetE.liftE <| NonDet.gets fun s : State DetExt => s.curThread
      let info ← withoutPreemption <| getMessageInfo thread
      syscall (frontX thread cptr info) (fun fault => NonDet.when blocking <| handleFault thread fault)
        (xflevStep firstPhase cptr thread info)
        (fun err => NonDet.when calling <| fl4ReplyFromKernelError rep thread <| msgFromSyscallError err)
        (xflevFin thread blocking calling canDonate)) := rfl

theorem xflev_liftE_mem {ε α : Type} {m : SMonad DetExt α} {s : State DetExt} {x : Except ε α × State DetExt} :
    x ∈ ((NonDetE.liftE m : NonDetE (State DetExt) ε α) s).1 ↔ ∃ y ∈ (m s).1, x = (.ok y.1, y.2) := by
  show x ∈ (NonDet.bind m (fun a => NonDet.pure (Except.ok a)) s).1 ↔ _
  simp only [NonDet.bind, NonDet.pure, Set.mem_setOf_eq, Set.mem_singleton_iff]

theorem xflev_step {fp : Bool} {cptr : CapRef} {thread : ObjRef} {info : MessageInfo}
    {a : CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef} (h : XflevShared a.2.1) (s : State DetExt) :
    (∀ x, x ∈ ((xflevStep fp cptr thread info a) s).1 ↔
      ∃ y ∈ ((decStepX fp cptr thread info a : SEMonad DetExt Invocation) s).1, x = (y.1.map xflevUp, y.2)) ∧
    ∀ i s', (Except.ok i, s') ∈ ((decStepX fp cptr thread info a : SEMonad DetExt Invocation) s).1 → XflevInv i := by
  obtain ⟨slot, cap, extracaps, buffer⟩ := a
  unfold xflevStep decStepX
  dsimp only
  refine ⟨fun x => ?_, fun i s' hx => ?_⟩
  · rw [xflev_memE]
    constructor
    · rintro ⟨z, hz, k⟩
      obtain ⟨w, hw, rfl⟩ := xflev_liftE_mem.mp hz
      obtain ⟨y, hy, e⟩ := ((xflev_decode h w.2).1 x).mp k
      exact ⟨y, xflev_memE.mpr ⟨_, hz, hy⟩, e⟩
    · rintro ⟨y, hy, e⟩
      obtain ⟨z, hz, k⟩ := xflev_memE.mp hy
      obtain ⟨w, hw, rfl⟩ := xflev_liftE_mem.mp hz
      exact ⟨_, hz, ((xflev_decode h w.2).1 x).mpr ⟨y, k, e⟩⟩
  · obtain ⟨z, hz, k⟩ := xflev_memE.mp hx
    obtain ⟨w, hw, rfl⟩ := xflev_liftE_mem.mp hz
    exact (xflev_decode h w.2).2 i s' k

/-- **FL4's invocation has the outcomes of l4v's.** -/
theorem xflev_inv_eq {rep calling blocking canDonate firstPhase : Bool} {cptr : CapRef} {σ : State DetExt}
    (h : XflevInvPre calling firstPhase cptr σ) :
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
    have sh := h.shared info s1 mi a s2 fr
    obtain ⟨D, Di⟩ := xflev_step (fp := firstPhase) (cptr := cptr) (thread := σ.curThread) (info := info) sh s2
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
        have inv := Di i ys hy
        have eq : xflevFin σ.curThread blocking calling canDonate (xflevUp i) = finX σ.curThread blocking calling canDonate i := by
          cases i <;> first
            | exact inv.elim
            | rfl
        exact eq ▸ k
    · rintro ⟨z, hz, k⟩
      obtain ⟨y, hy, rfl⟩ := xflev_liftE_mem.mp hz
      refine ⟨(.ok (y.1.map xflevUp), y.2), xflev_liftE_mem.mpr ⟨(y.1.map xflevUp, y.2), (D _).mpr ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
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
        have inv := Di i ys hy
        have eq : xflevFin σ.curThread blocking calling canDonate (xflevUp i) = finX σ.curThread blocking calling canDonate i := by
          cases i <;> first
            | exact inv.elim
            | rfl
        exact eq.symm ▸ k

end

end Fl4Proofs.P4
