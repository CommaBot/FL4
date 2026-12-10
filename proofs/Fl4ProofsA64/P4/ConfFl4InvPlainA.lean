/-
P4 (DESIGN.md §9), AArch64 confidentiality **W12-S5 Phase 5b, Spike: FL4's `handle_invocation` on the plain arms** (`ConfFl4InvPlainA`; twin of x86
`ConfFl4InvX` / `ConfFl4Inv2X`, over `P3x` Tier A).

`fl4HandleInvocationR rep` is the Rust-level entry's spec top; the frozen confidentiality chain (`ConfTopSys`, `ConfHandleInv*`, `ConfInv*`, `conf2K_spec`)
speaks about l4v's `handleInvocation`. Here the two are tied together for a decoded request that FL4 does not substitute:
* `cesp_eqR`: `fl4HandleInvocationR` is the `syscall` of `frontM`, `cespStep` (FL4's decoder step), the error reply and `cespFin` (FL4's perform);
* `cesp_step`: when the decoder is l4v's through `Invocation.toFl4` (`P3x`: `fl4DecodeInvocation_plain`, `_arch`, `_thread`; label canonical) and no decoded
  request is in `PerformSubst`, `cespStep` has the outcomes of `decStep` through `toFl4`;
* `cesp_fin`: for `i ∉ PerformSubst`, `cespFin (i.toFl4) = finM i` (`fl4PerformInvocation_spec`);
* **`cesp_inv_eq`**: `fl4HandleInvocationR rep` has exactly the outcomes of `handleInvocation` (so the frozen `handleInvocation_rr*` apply).

[S] `CespPre`: the decoder equality at the invoked cap / label, the decoded requests ∉ `PerformSubst`, the error reply agrees (`calling`). Any `PerformSubst` arm stays
out of scope (stop-loss). No [J]/[P]/[W]. New module.
-/
import Fl4ProofsA64.P4.ConfHandleInv
import Fl4SpecA64.Ext.P3xTop
import Fl4SpecA64.Ext.P3xHooks

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3
open Classical

noncomputable section

theorem cesp_memE {ε α β : Type} {m : NonDetE (State DetExt) ε α} {f : α → NonDetE (State DetExt) ε β} {σ : State DetExt}
    {x : Except ε β × State DetExt} : x ∈ ((m >>= f) σ).1 ↔ ∃ z ∈ (m σ).1,
      match z.1 with
      | .ok a => x ∈ (f a z.2).1
      | .error e => x = (.error e, z.2) := by
  show x ∈ (NonDet.bind m (ExceptT.bindCont f) σ).1 ↔ _
  simp only [NonDet.bind, Set.mem_setOf_eq]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  obtain ⟨r, s⟩ := z
  cases r <;> exact Iff.rfl

theorem cesp_bind {α β : Type} {m m' : NonDet (State DetExt) α} {f g : α → NonDet (State DetExt) β} {σ : State DetExt}
    (h1 : (m σ).1 = (m' σ).1) (h2 : ∀ y ∈ (m σ).1, (f y.1 y.2).1 = (g y.1 y.2).1) :
    (NonDet.bind m f σ).1 = (NonDet.bind m' g σ).1 := by
  ext r
  simp only [NonDet.bind, Set.mem_setOf_eq, ← h1]
  exact exists_congr fun y => and_congr_right fun hy => by rw [h2 y hy]

theorem cesp_bindE {ε α β : Type} {m m' : NonDetE (State DetExt) ε α} {f g : α → NonDetE (State DetExt) ε β}
    {σ : State DetExt} (h1 : (m σ).1 = (m' σ).1) (h2 : ∀ a s, (Except.ok a, s) ∈ (m σ).1 → (f a s).1 = (g a s).1) :
    ((m >>= f) σ).1 = ((m' >>= g) σ).1 := by
  refine cesp_bind (f := ExceptT.bindCont f) (g := ExceptT.bindCont g) h1 (fun y hy => ?_)
  obtain ⟨r, s⟩ := y
  cases r with
  | ok a => exact h2 a s hy
  | error e => rfl

theorem cesp_liftE_mem {ε α : Type} {m : SMonad DetExt α} {s : State DetExt} {x : Except ε α × State DetExt} :
    x ∈ ((NonDetE.liftE m : NonDetE (State DetExt) ε α) s).1 ↔ ∃ y ∈ (m s).1, x = (.ok y.1, y.2) := by
  show x ∈ (NonDet.bind m (fun a => NonDet.pure (Except.ok a)) s).1 ↔ _
  simp only [NonDet.bind, NonDet.pure, Set.mem_setOf_eq, Set.mem_singleton_iff]

theorem cesp_liftME_mem {γ β : Type} (k : γ → β) (d : SEMonad DetExt γ) (σ : State DetExt)
    (x : Except SyscallError β × State DetExt) :
    x ∈ ((NonDetE.liftME k d : SEMonad DetExt β) σ).1 ↔ ∃ z ∈ (d σ).1, x = (z.1.map k, z.2) := by
  unfold NonDetE.liftME
  rw [cesp_memE]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  obtain ⟨r, s⟩ := z
  cases r <;> simp [NonDetE.returnOk, NonDetE.throwError, Pure.pure, ExceptT.pure, ExceptT.mk, Except.map] <;>
    first | rfl | skip

/-- FL4's decode step (`fl4HandleInvocationR`'s). -/
def cespStep (calling fp : Bool) (cptr : CapRef) (thread : ObjRef) (info : MessageInfo) :
    CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef → SEMonad DetExt Fl4Invocation :=
  fun (slot, cap, extracaps, buffer) => do
    let args ← NonDetE.liftE <| getMrs thread buffer info
    fl4DecodeInvocation calling fp info.miLabel args cptr slot cap extracaps buffer

/-- FL4's finalise phase (`fl4HandleInvocationR`'s). -/
def cespFin (thread : ObjRef) (blocking calling canDonate : Bool) (oper : Fl4Invocation) : PMonad DetExt Unit := do
  withoutPreemption <| setThreadState thread .restart
  let reply ← fl4PerformInvocation blocking calling canDonate oper
  withoutPreemption <| hiTail thread calling reply

theorem cesp_eqR (rep calling blocking canDonate firstPhase : Bool) (cptr : CapRef) :
    (fl4HandleInvocationR rep calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) = (do
      let thread ← NonDetE.liftE <| NonDet.gets fun s : State DetExt => s.curThread
      let info ← withoutPreemption <| getMessageInfo thread
      syscall (frontM thread cptr info) (fun fault => NonDet.when blocking <| handleFault thread fault)
        (cespStep calling firstPhase cptr thread info)
        (fun err => NonDet.when calling <| fl4ReplyFromKernelError rep thread <| msgFromSyscallError err)
        (cespFin thread blocking calling canDonate)) := rfl

/-- [S] What makes FL4's invocation of `cptr` l4v's: the decoder is l4v's through `toFl4` at the looked-up cap (`P3x` `fl4DecodeInvocation_*`, label
canonical), the decoded requests are performed by the ported code, an error reply of a caller agrees. -/
structure CespPre (rep calling firstPhase : Bool) (cptr : CapRef) (σ : State DetExt) : Prop where
  dec : ∀ info s0, (info, s0) ∈ ((getMessageInfo σ.curThread : SMonad DetExt MessageInfo) σ).1 →
    ∀ a s1, (Except.ok a, s1) ∈ ((frontM σ.curThread cptr info : FMonad DetExt _) s0).1 →
    ∀ args s2, (args, s2) ∈ ((getMrs σ.curThread a.2.2.2 info : SMonad DetExt (List Data)) s1).1 →
      ((fl4DecodeInvocation (Z := DetExt) calling firstPhase info.miLabel args cptr a.1 a.2.1 a.2.2.1 a.2.2.2 : SEMonad DetExt Fl4Invocation) s2).1 =
        ((NonDetE.liftME Invocation.toFl4 (decodeInvocation firstPhase info.miLabel args cptr a.1 a.2.1 a.2.2.1 a.2.2.2) :
          SEMonad DetExt Fl4Invocation) s2).1
  noSubst : ∀ info s0, (info, s0) ∈ ((getMessageInfo σ.curThread : SMonad DetExt MessageInfo) σ).1 →
    ∀ a s1, (Except.ok a, s1) ∈ ((frontM σ.curThread cptr info : FMonad DetExt _) s0).1 →
    ∀ i s3, (Except.ok i, s3) ∈ ((decStep firstPhase cptr σ.curThread info a : SEMonad DetExt Invocation) s1).1 → ¬ PerformSubst i
  reply : calling = true → ∀ info s0, (info, s0) ∈ ((getMessageInfo σ.curThread : SMonad DetExt MessageInfo) σ).1 →
    ∀ a s1, (Except.ok a, s1) ∈ ((frontM σ.curThread cptr info : FMonad DetExt _) s0).1 →
    ∀ e s2, (Except.error e, s2) ∈ ((decStep firstPhase cptr σ.curThread info a : SEMonad DetExt Invocation) s1).1 →
      ((fl4ReplyFromKernelError (Z := DetExt) rep σ.curThread (msgFromSyscallError e) : SMonad DetExt Unit) s2).1 =
        ((replyFromKernel (Z := DetExt) σ.curThread (msgFromSyscallError e) : SMonad DetExt Unit) s2).1

theorem cesp_step {calling fp : Bool} {cptr : CapRef} {thread : ObjRef} {info : MessageInfo}
    {a : CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef} {s : State DetExt}
    (hd : ∀ args s2, (args, s2) ∈ ((getMrs thread a.2.2.2 info : SMonad DetExt (List Data)) s).1 →
      ((fl4DecodeInvocation (Z := DetExt) calling fp info.miLabel args cptr a.1 a.2.1 a.2.2.1 a.2.2.2 : SEMonad DetExt Fl4Invocation) s2).1 =
        ((NonDetE.liftME Invocation.toFl4 (decodeInvocation fp info.miLabel args cptr a.1 a.2.1 a.2.2.1 a.2.2.2) :
          SEMonad DetExt Fl4Invocation) s2).1) :
    ∀ x, x ∈ ((cespStep calling fp cptr thread info a : SEMonad DetExt Fl4Invocation) s).1 ↔
      ∃ y ∈ ((decStep fp cptr thread info a : SEMonad DetExt Invocation) s).1, x = (y.1.map Invocation.toFl4, y.2) := by
  obtain ⟨slot, cap, extracaps, buffer⟩ := a
  unfold cespStep decStep
  dsimp only at hd ⊢
  intro x
  rw [cesp_memE]
  constructor
  · rintro ⟨z, hz, k⟩
    obtain ⟨w, hw, rfl⟩ := cesp_liftE_mem.mp hz
    dsimp only at k
    have k' : x ∈ ((NonDetE.liftME Invocation.toFl4 (decodeInvocation fp info.miLabel w.1 cptr slot cap extracaps buffer) :
        SEMonad DetExt Fl4Invocation) w.2).1 := by rw [← hd w.1 w.2 hw]; exact k
    obtain ⟨y, hy, e⟩ := (cesp_liftME_mem _ _ _ _).mp k'
    exact ⟨y, cesp_memE.mpr ⟨_, hz, hy⟩, e⟩
  · rintro ⟨y, hy, e⟩
    obtain ⟨z, hz, k⟩ := cesp_memE.mp hy
    obtain ⟨w, hw, rfl⟩ := cesp_liftE_mem.mp hz
    refine ⟨_, hz, ?_⟩
    dsimp only at k ⊢
    rw [hd w.1 w.2 hw]
    exact (cesp_liftME_mem _ _ _ _).mpr ⟨y, k, e⟩

theorem cesp_fin (thread : ObjRef) (blocking calling canDonate : Bool) {i : Invocation} (h : ¬ PerformSubst i) :
    cespFin thread blocking calling canDonate i.toFl4 = finM thread blocking calling canDonate i := by
  unfold cespFin finM
  rw [fl4PerformInvocation_spec _ _ _ i h]

/-- **FL4's invocation has the outcomes of l4v's** on the plain arms. -/
theorem cesp_inv_eq {rep calling blocking canDonate firstPhase : Bool} {cptr : CapRef} {σ : State DetExt}
    (h : CespPre rep calling firstPhase cptr σ) :
    ((fl4HandleInvocationR rep calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) σ).1 =
      ((handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) σ).1 := by
  rw [cesp_eqR, handleInvocation_eq]
  refine cesp_bindE rfl (fun thread s0 h0 => ?_)
  obtain ⟨w, hw, e0⟩ := cesp_liftE_mem.mp h0
  have ew : w = (σ.curThread, σ) := hw
  rw [ew] at e0
  have et : thread = σ.curThread := Except.ok.inj (Prod.mk.inj e0).1
  have es : s0 = σ := (Prod.mk.inj e0).2
  rw [et, es]
  refine cesp_bindE rfl (fun info s1 h1 => ?_)
  obtain ⟨w1, hw1, e1⟩ := cesp_liftE_mem.mp h1
  have mi : (info, s1) ∈ ((getMessageInfo σ.curThread : SMonad DetExt MessageInfo) σ).1 := by
    have a : info = w1.1 := Except.ok.inj (Prod.mk.inj e1).1
    have b : s1 = w1.2 := (Prod.mk.inj e1).2
    rw [a, b]
    exact hw1
  unfold syscall
  refine cesp_bindE rfl (fun rf s2 h2 => ?_)
  cases rf with
  | error f => rfl
  | ok a =>
    obtain ⟨w2, hw2, e2⟩ := cesp_liftE_mem.mp h2
    have fr : (Except.ok a, s2) ∈ ((frontM σ.curThread cptr info : FMonad DetExt _) s1).1 := by
      have x : Except.ok a = w2.1 := Except.ok.inj (Prod.mk.inj e2).1
      have y : s2 = w2.2 := (Prod.mk.inj e2).2
      rw [x, y]
      exact hw2
    have D := cesp_step (calling := calling) (fp := firstPhase) (cptr := cptr) (thread := σ.curThread) (info := info) (a := a) (s := s2)
      (fun args s3 hm => h.dec info s1 mi a s2 fr args s3 hm)
    have Di := h.noSubst info s1 mi a s2 fr
    dsimp only
    ext r
    rw [cesp_memE, cesp_memE]
    constructor
    · rintro ⟨z, hz, k⟩
      obtain ⟨v, hv, rfl⟩ := cesp_liftE_mem.mp hz
      obtain ⟨y, hy, ev⟩ := (D v).mp hv
      refine ⟨(.ok y.1, y.2), cesp_liftE_mem.mpr ⟨y, hy, rfl⟩, ?_⟩
      obtain ⟨yr, ys⟩ := y
      rw [ev] at k
      cases yr with
      | error er =>
        dsimp only [Except.map] at k ⊢
        have eq : ((NonDetE.liftE (NonDet.when (calling = true) (fl4ReplyFromKernelError rep σ.curThread
            (msgFromSyscallError er))) : PMonad DetExt Unit) ys).1 = ((NonDetE.liftE (NonDet.when (calling = true)
            (replyFromKernel σ.curThread (msgFromSyscallError er))) : PMonad DetExt Unit) ys).1 := by
          refine cesp_bind ?_ (fun _ _ => rfl)
          unfold NonDet.when
          split_ifs with hc
          · exact h.reply hc info s1 mi a s2 fr er ys hy
          · rfl
        exact eq ▸ k
      | ok i =>
        dsimp only [Except.map] at k ⊢
        exact (cesp_fin σ.curThread blocking calling canDonate (Di i ys hy)) ▸ k
    · rintro ⟨z, hz, k⟩
      obtain ⟨y, hy, rfl⟩ := cesp_liftE_mem.mp hz
      refine ⟨(.ok (y.1.map Invocation.toFl4), y.2), cesp_liftE_mem.mpr ⟨(y.1.map Invocation.toFl4, y.2), (D _).mpr ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
      obtain ⟨yr, ys⟩ := y
      cases yr with
      | error er =>
        dsimp only [Except.map] at k ⊢
        have eq : ((NonDetE.liftE (NonDet.when (calling = true) (fl4ReplyFromKernelError rep σ.curThread
            (msgFromSyscallError er))) : PMonad DetExt Unit) ys).1 = ((NonDetE.liftE (NonDet.when (calling = true)
            (replyFromKernel σ.curThread (msgFromSyscallError er))) : PMonad DetExt Unit) ys).1 := by
          refine cesp_bind ?_ (fun _ _ => rfl)
          unfold NonDet.when
          split_ifs with hc
          · exact h.reply hc info s1 mi a s2 fr er ys hy
          · rfl
        exact eq.symm ▸ k
      | ok i =>
        dsimp only [Except.map] at k ⊢
        exact (cesp_fin σ.curThread blocking calling canDonate (Di i ys hy)).symm ▸ k

end

end Fl4ProofsA64.P4
