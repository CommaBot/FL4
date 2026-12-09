/-
P4 (DESIGN.md §9), x86_64 confidentiality **W17 S5 (1/2): `SysCall` at the flag-set root-thread pair, the spec body** (`ConfEntryCallRX`, over `ConfEntrySendNX`; prefix `cewc_`).

`SysCall` is `getCapReg cap_register; handleInvocation true true true false` (`calling = true`). At the root thread (`cewt_L`: label 0, cptr 0, root CNode slot `[false]` = its thread cap) the decode is an
`illegalOperation` error (`cewc_dec_err`), and with `calling = true` the error arm runs `replyFromKernel` (here the debug variant `fl4ReplyFromKernelError true`, which with no IPC buffer is the plain one):
`cewc_reply` writes the root's `badge` and message-info registers and nothing else, so the body is the explicit map `cewc_rep` (`cewc_body`).
* `cewc_lcs`: the all-zero address looks up the thread cap of slot `(rC, [false])` (positive form of `cewt_resolve`);
* `cewc_inv_call`, `cewc_body`: `fl4HandleInvocationR true true true true false 0` / `fl4HandleSyscall true .sysCall` return `ok ()` at `cewc_rep σ`.
Named premises: none. No [J]/[S]/[W]. New module.
-/
import Fl4Proofs.P4.ConfEntrySendNX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

/-! ## Positive forms: every outcome is `ok`, at the same state, with a value satisfying `P` -/

def cewc_Dp {ε α : Type} (m : NonDetE (State Unit) ε α) (σ : State Unit) (P : α → Prop) : Prop :=
  ∀ y ∈ (m σ).1, ∃ a, y = (Except.ok a, σ) ∧ P a

theorem cewc_Dp_ret {ε α : Type} (a : α) (σ : State Unit) : cewc_Dp (NonDetE.returnOk a : NonDetE (State Unit) ε α) σ (· = a) :=
  fun y hy => ⟨a, returnOkE_mem hy, rfl⟩

theorem cewc_Dp_liftE {ε α : Type} {m : SMonad Unit α} {σ : State Unit} {P : α → Prop}
    (h : ∀ y ∈ (m σ).1, y.2 = σ ∧ P y.1) : cewc_Dp (NonDetE.liftE m : NonDetE (State Unit) ε α) σ P := by
  intro y hy
  obtain ⟨a, s', hm, he⟩ := liftE_mem hy
  obtain ⟨h1, h2⟩ := h (a, s') hm
  exact ⟨a, by rw [he]; simp only at h1; rw [h1], h2⟩

theorem cewc_Dp_bind {ε α β : Type} {m : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β} {σ : State Unit}
    {P : α → Prop} {Q : β → Prop} (hm : cewc_Dp m σ P) (hf : ∀ a, P a → cewc_Dp (f a) σ Q) : cewc_Dp (m >>= f) σ Q := by
  intro y hy
  rcases bindE_mem hy with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, -⟩
  · obtain ⟨a', he, hp⟩ := hm _ h1
    obtain ⟨ea, es⟩ := Prod.mk.inj he
    have ea' : a = a' := Except.ok.inj ea
    subst ea'
    subst es
    exact hf a hp y h2
  · obtain ⟨a', he, -⟩ := hm _ h1
    exact absurd (Prod.mk.inj he).1 (by simp)

theorem cewc_Dp_handle {ε ε' α : Type} {m : NonDetE (State Unit) ε α} {h : ε → NonDetE (State Unit) ε' α} {σ : State Unit}
    {P : α → Prop} (hm : cewc_Dp m σ P) : cewc_Dp (NonDetE.handleE m h) σ P := by
  intro y hx
  unfold NonDetE.handleE at hx
  obtain ⟨⟨r, s0⟩, hr, h2⟩ := bind_mem hx
  cases r with
  | ok b =>
    obtain ⟨a', he, hp⟩ := hm _ hr
    obtain ⟨ea, es⟩ := Prod.mk.inj he
    have : y = (Except.ok b, s0) := h2
    have ea' : b = a' := Except.ok.inj ea
    subst ea'
    subst es
    exact ⟨b, this, hp⟩
  | error e0 =>
    obtain ⟨a', he, -⟩ := hm _ hr
    exact absurd (Prod.mk.inj he).1 (by simp)

theorem cewc_Dp_whenF {ε : Type} {P : Prop} [Decidable P] (hP : ¬ P) (m : NonDetE (State Unit) ε Unit) (σ : State Unit) :
    cewc_Dp (NonDetE.whenE P m) σ (fun _ => True) := by
  unfold NonDetE.whenE; rw [if_neg hP]
  intro y hy
  exact ⟨(), returnOkE_mem hy, trivial⟩

/-- **The all-zero address resolves to slot `(rC, [false])` of the root CNode.** -/
theorem cewc_resolve {σ : State Unit} (hC : capOpt (σ.kheap rC.bv) [false] = some (.threadCap rT.bv)) :
    cewc_Dp (resolveAddressBits (Z := Unit) (rootCnCap, toBl (0 : Data))) σ (fun r => r.1 = (rC.bv, [false])) := by
  unfold resolveAddressBits resolveAddressBits'
  rw [cewt_bl0]
  rw [dif_neg (by decide)]
  refine cewc_Dp_bind (cewc_Dp_whenF (by simp) _ _) fun _ _ => ?_
  refine cewc_Dp_bind (cewc_Dp_whenF (by simp) _ _) fun _ _ => ?_
  refine cewc_Dp_bind (cewc_Dp_ret _ _) fun offset hoff => ?_
  have e1 : offset = [false] := hoff.trans (by decide)
  subst e1
  rw [dif_neg (by simp)]
  refine cewc_Dp_bind (cewc_Dp_liftE (P := fun c => c = .threadCap rT.bv) ?_) fun nextCap hn => ?_
  · intro y hy
    have := cewt_cap_thread hC y hy
    exact ⟨(Prod.mk.inj this).2, (Prod.mk.inj this).1⟩
  · subst hn
    rw [if_neg (by decide)]
    intro y hy
    exact ⟨_, returnOkE_mem hy, rfl⟩

/-- **The root's lookup of the all-zero address returns its thread cap and slot `(rC, [false])`.** -/
theorem cewc_lcs {σ : State Unit} (hL : cewt_L σ) :
    cewc_Dp (capFaultOnFailure (ofBl (toBl (0 : Data))) false (lookupCapAndSlot σ.curThread (toBl (0 : Data))) :
      FMonad Unit (Cap × CslotPtr)) σ (fun r => r = (.threadCap rT.bv, (rC.bv, [false]))) := by
  refine cewc_Dp_handle ?_
  unfold lookupCapAndSlot lookupSlotForThread
  refine cewc_Dp_bind (P := fun p : CslotPtr × CapRef => p.1 = (rC.bv, [false]))
    (cewc_Dp_bind (Q := fun p : CslotPtr × CapRef => p.1 = (rC.bv, [false]))
      (cewc_Dp_liftE (P := fun tcb => tcb = cewt_rootFip) ?_) fun tcb htcb => ?_) fun p hp => ?_
  · intro y hy
    have hk : σ.kheap σ.curThread = some (.tcb cewt_rootFip) := by rw [hL.1]; exact hL.2.1
    have h1 := (cewf_getsThe (show getTcb σ.curThread σ = some cewt_rootFip by simp [getTcb, readObject, hk]) y).1 hy
    have e := Set.mem_singleton_iff.1 h1
    exact ⟨by rw [e], by rw [e]⟩
  · subst htcb
    exact cewc_resolve hL.2.2
  · obtain ⟨slot, cr⟩ := p
    have hs : slot = (rC.bv, [false]) := hp
    subst hs
    refine cewc_Dp_bind (cewc_Dp_liftE (P := fun c => c = .threadCap rT.bv) ?_) fun c hc => ?_
    · intro y hy
      have := cewt_cap_thread hL.2.2 y hy
      exact ⟨(Prod.mk.inj this).2, (Prod.mk.inj this).1⟩
    · subst hc
      intro y hy
      exact ⟨_, returnOkE_mem hy, rfl⟩

/-! ## The decode of label 0 at a thread cap is `illegalOperation` -/

/-- Every outcome of `m` at `σ` is the error `e`, state unchanged. -/
def cewc_Err {ε α : Type} (m : NonDetE (State Unit) ε α) (σ : State Unit) (e : ε) : Prop :=
  ∀ y ∈ (m σ).1, y = (Except.error e, σ)

theorem cewc_Err_throw {ε α : Type} (e : ε) (σ : State Unit) : cewc_Err (NonDetE.throwError e : NonDetE (State Unit) ε α) σ e :=
  fun _ hy => throwE_mem hy

theorem cewc_Err_bind {ε α β : Type} {m : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β} {σ : State Unit} {e : ε}
    (hm : cewc_Err m σ e) : cewc_Err (m >>= f) σ e := by
  intro y hy
  rcases bindE_mem hy with ⟨a, s', h1, -⟩ | ⟨e', s', h1, h2⟩
  · exact absurd (Prod.mk.inj (hm _ h1)).1 (by simp)
  · have := hm _ h1
    obtain ⟨he, hs⟩ := Prod.mk.inj this
    have : e' = e := Except.error.inj he
    subst this; subst hs
    exact h2

theorem cewc_dec_err (args : List Data) (ci : CapRef) (sl : CslotPtr) (ex : List (Cap × CslotPtr)) (buf : Option ObjRef) (p : ObjRef)
    (σ : State Unit) :
    cewc_Err (fl4DecodeInvocation (Z := Unit) false 0 args ci sl (.threadCap p) ex buf) σ SyscallError.illegalOperation := by
  show cewc_Err (fl4DecodeTcbInvocation _ _ _ _ _ _) σ _
  unfold fl4DecodeTcbInvocation
  rw [if_neg (by rw [cewt_gen0]; decide), cewt_ext0]
  show cewc_Err (NonDetE.liftME _ _) σ _
  unfold NonDetE.liftME
  refine cewc_Err_bind ?_
  unfold decodeTcbInvocation
  rw [cewt_gen0]
  exact cewc_Err_throw _ _

/-! ## The error reply -/

/-- The root TCB after the error reply: `badge := 0`, the message-info register := `⟨0, 0, 0, 3⟩`. -/
def cewc_rootRep : Tcb :=
  setReg (setReg cewt_rootFip badge_register 0) msg_info_register (messageInfoToData ⟨natToLen (min 4 ([] : List Word).length), 0, 0, 3⟩)

/-- The state after the error reply. -/
def cewc_rep (σ : State Unit) : State Unit := updK σ rT.bv (.tcb cewc_rootRep)

theorem cewc_reply {σ : State Unit} (hk : σ.kheap rT.bv = some (.tcb cewt_rootFip)) :
    fl4ReplyFromKernelError (Z := Unit) true rT.bv (msgFromSyscallError .illegalOperation) σ = ({((), cewc_rep σ)}, False) := by
  have e1 : msgFromSyscallError .illegalOperation = (3, []) := rfl
  have hb : ipcBufOf true cewt_rootFip = none := by
    unfold ipcBufOf; simp [cewt_rootFip, rootTcbV, idleTcbV, initArchTcb]
  rw [e1]
  unfold fl4ReplyFromKernelError
  rw [if_pos rfl]
  dsimp only
  rw [Notif.nd_pure_bind', Notif.nd_bind_one (lookupIpcBuffer_eq hk true), hb]
  dsimp only
  rw [Notif.nd_bind_one (asUser_setRegister_eq _ _ hk)]
  have hk1 : (updK σ rT.bv (.tcb (setReg cewt_rootFip badge_register 0))).kheap rT.bv =
      some (.tcb (setReg cewt_rootFip badge_register 0)) := by simp
  rw [Notif.nd_bind_one (setMrs_eqN hk1 []), mrStateN_nil hk1]
  try dsimp only
  unfold setMessageInfo
  rw [asUser_setRegister_eq _ _ hk1]
  simp only [cewc_rep, cewc_rootRep, updK, Function.update_idem]

/-! ## The invocation -/

theorem cewc_inv_call {σ : State Unit} (hN : cewi_NK σ) (hL : cewt_L σ) :
    ∀ y ∈ ((fl4HandleInvocationR true true true true false (toBl (0 : Data)) : PMonad Unit Unit) σ).1,
      y = (Except.ok (), cewc_rep σ) := by
  intro y hy
  have hk : σ.kheap rT.bv = some (.tcb cewt_rootFip) := hL.2.1
  unfold fl4HandleInvocationR at hy
  rcases bindE_mem hy with ⟨thread, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h1; simp at e'
  obtain ⟨a1, s1', g1, e1⟩ := liftE_mem h1
  have e1a : a1 = σ.curThread ∧ s1' = σ := by
    have : (a1, s1') = (σ.curThread, σ) := g1
    exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
  have et : thread = σ.curThread := (Except.ok.inj (Prod.mk.inj e1).1).trans e1a.1
  have es1 : s1 = σ := (Prod.mk.inj e1).2.trans e1a.2
  rw [et, es1] at h2
  clear h1 g1 e1 e1a et es1
  rcases bindE_mem h2 with ⟨info, s2, h3, h4⟩ | ⟨e, s2, h3, h4⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h3; simp at e'
  obtain ⟨ia, s2', gi, ei⟩ := liftE_mem h3
  have es2 : s2 = σ := (Prod.mk.inj ei).2.trans ((roGetMessageInfo σ.curThread).ro σ _ gi)
  have hinfo : info = ia := Except.ok.inj (Prod.mk.inj ei).1
  have hi0 : info = cewt_INFO0 := by
    rw [hinfo]
    rw [hL.1] at gi
    exact cewt_mi hL.2.1 gi
  have hlab : info.miLabel = 0 := by rw [hi0]; exact cewt_info0.1
  rw [es2] at h4
  clear h2 h3 es2 ei gi
  unfold syscall at h4
  rcases bindE_mem h4 with ⟨rf, s3, h5, h6⟩ | ⟨e, s3, h5, h6⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h5; simp at e'
  obtain ⟨rf', s3', g5, e5⟩ := liftE_mem h5
  have erf : rf = rf' := Except.ok.inj (Prod.mk.inj e5).1
  have es3 : s3 = s3' := (Prod.mk.inj e5).2
  rw [← erf, ← es3] at g5
  clear h4 h5 e5 erf es3
  have L0 : IsROE (do
      let (cap, slot) ← capFaultOnFailure (ofBl (toBl (0 : Data))) false <| lookupCapAndSlot σ.curThread (toBl (0 : Data))
      let buffer ← NonDetE.liftE <| lookupIpcBuffer false σ.curThread
      let extracaps ← lookupExtraCaps σ.curThread buffer info
      NonDetE.returnOk (slot, cap, extracaps, buffer) :
      FMonad Unit (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)) := by
    have : IsRO (lookupIpcBuffer false σ.curThread : SMonad Unit (Option ObjRef)) := lookupIpcBuffer_ro _ _
    roe
  have es3 : s3 = σ := L0.ro σ _ g5
  rw [es3] at h6 g5
  clear es3
  cases rf with
  | error f =>
    subst hi0
    exact absurd g5 (cewt_look hL f σ)
  | ok a =>
    obtain ⟨slot, cap, extracaps, buffer⟩ := a
    have hK : cap = .threadCap rT.bv := by
      rcases bindE_mem g5 with ⟨⟨c1, sl1⟩, t1, k1, k2⟩ | ⟨e, t1, k1, k2⟩
      swap
      · cases (Prod.mk.inj k2).1
      have et1 : t1 = σ := (roeCapFault (ofBl (toBl (0 : Data))) false (lookupCapAndSlot σ.curThread (toBl (0 : Data)))).ro σ _ k1
      rw [et1] at k1 k2
      obtain ⟨r, hr, hp⟩ := cewc_lcs hL _ k1
      have hc1 : (c1, sl1) = (.threadCap rT.bv, (rC.bv, [false])) := by
        have := (Prod.mk.inj hr).1
        exact (Except.ok.inj this).trans hp
      rcases bindE_mem k2 with ⟨buf, t2, k3, k4⟩ | ⟨e, t2, k3, k4⟩
      swap
      · cases (Prod.mk.inj k4).1
      have et2 : t2 = σ := by
        obtain ⟨b, s', g, e⟩ := liftE_mem k3
        exact (Prod.mk.inj e).2.trans ((lookupIpcBuffer_ro false σ.curThread).ro σ _ g)
      rw [et2] at k4
      rcases bindE_mem k4 with ⟨ex, t3, k5, k6⟩ | ⟨e, t3, k5, k6⟩
      swap
      · cases (Prod.mk.inj k6).1
      have er := returnOkE_mem k6
      have er1 := Except.ok.inj (Prod.mk.inj er).1
      have : cap = c1 := (Prod.mk.inj (Prod.mk.inj er1).2).1
      rw [this]
      exact (Prod.mk.inj hc1).1
    subst hK
    dsimp only at h6
    rcases bindE_mem h6 with ⟨re, s4, h7, h8⟩ | ⟨e, s4, h7, h8⟩
    swap
    · obtain ⟨_, _, _, e'⟩ := liftE_mem h7; simp at e'
    obtain ⟨re', s4', g7, e7⟩ := liftE_mem h7
    have ere : re = re' := Except.ok.inj (Prod.mk.inj e7).1
    have es4 : s4 = s4' := (Prod.mk.inj e7).2
    rw [← ere, ← es4] at g7
    clear h6 h7 e7 ere es4
    rcases bindE_mem g7 with ⟨args, t1, k1, k2⟩ | ⟨e, t1, k1, k2⟩
    swap
    · obtain ⟨_, _, _, e'⟩ := liftE_mem k1; simp at e'
    have et1 : t1 = σ := by
      obtain ⟨b, s', g, e⟩ := liftE_mem k1
      exact (Prod.mk.inj e).2.trans ((getMrs_ro σ.curThread buffer info).ro σ _ g)
    rw [et1] at k2
    rw [hlab] at k2
    have he0 := cewc_dec_err args (toBl (0 : Data)) slot extracaps buffer rT.bv σ _ k2
    have he0' : re = Except.error SyscallError.illegalOperation := (Prod.mk.inj he0).1
    have hs0' : s4 = σ := (Prod.mk.inj he0).2
    cases re with
    | ok oper => cases he0'
    | error err =>
      have eerr : err = SyscallError.illegalOperation := Except.error.inj he0'
      subst eerr
      obtain ⟨a, s', g, e⟩ := liftE_mem h8
      have g' : (a, s') ∈ ((fl4ReplyFromKernelError (Z := Unit) true σ.curThread (msgFromSyscallError .illegalOperation) :
          SMonad Unit Unit) s4).1 := by simpa [NonDet.when] using g
      rw [hs0', hL.1, cewc_reply hk] at g'
      have g'' := Set.mem_singleton_iff.1 g'
      rw [e, (Prod.mk.inj g'').1, (Prod.mk.inj g'').2]

theorem cewc_body {σ : State Unit} (hN : cewi_NK σ) (hL : cewt_L σ) :
    ∀ y ∈ ((fl4HandleSyscall (Z := Unit) true .sysCall : PMonad Unit Unit) σ).1, y = (Except.ok (), cewc_rep σ) := by
  intro y hy
  unfold fl4HandleSyscall at hy
  rcases bindE_mem hy with ⟨d, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨a, s', g, e⟩ := liftE_mem h1
    obtain ⟨hd, hs⟩ := cewt_capreg hL g
    have hd' : d = toBl (0 : Data) := (Except.ok.inj (Prod.mk.inj e).1).trans hd
    have es1 : s1 = σ := (Prod.mk.inj e).2.trans hs
    rw [es1] at h2
    subst hd'
    exact cewc_inv_call hN hL y h2
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h1; simp at e'

end

end Fl4Proofs.P4
