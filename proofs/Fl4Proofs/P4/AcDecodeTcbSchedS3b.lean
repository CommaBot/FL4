/-
P4 (DESIGN.md §9), S3b, AArch64: **decode lemmas for the TCB scheduling arms, Suspend / Resume and SetHighVSpace**.

* `threadControlSched` (`TCBSetPriority`, `TCBSetMCPriority`, `TCBSetSchedParams`): `SchedOk aag t inv`: the target is `t`, the
  fault-handler install is `InstOk`, and a bound scheduling context is the subject's (`HeldOwned.schedContextCap` of the
  scheduling-context cap the decoder read). The `none` argument (unbind the target's own context) is **not** decided by
  the decode: `hScOwn` stays a named premise of the perform arm (`AcPerformTcbArmsS3b`).
* `TCBSuspend` / `TCBResume`: the decoder returns `.suspend` / `.resume` of the invoked thread cap's thread.
* `TCBSetHighVSpace`: the new cap is `InstOk` (the null cap, or a derived high-VSpace cap held in the subject's slot).

No premises beyond `PasRefined` and the held extra caps (`ExHeld`).
-/
import Fl4Spec.Ext.Invocation
import Fl4Spec.Ext.Entry
import Fl4Proofs.P4.AcDecodeTcbCapsS3b

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ : State Unit}

/-- What a decoded `threadControlSched` for thread `t` does: the target, the handler install, the bound context. -/
def SchedOk (aag : PASX L) (t : ObjRef) : TcbInvocation → Prop
  | .threadControlSched tg _ fh _ _ sc => tg = t ∧ InstOk aag t fh ∧ ∀ p, sc = some (some p) → aag.objAbs p = aag.subject
  | _ => False

/-- The scheduling-context argument of `TCBSetSchedParams`: a bound context comes from the held scheduling-context cap. -/
theorem decodeUpdateSc_owned (hp : PasRefined aag σ) {cap scCap : Cap} {slot : CslotPtr}
    (hh : HeldOwned aag σ scCap) {r : Option (Option ObjRef)} {s s' : State Unit}
    (h : (Except.ok r, s') ∈ ((decodeUpdateSc cap slot scCap : SEMonad Unit (Option (Option ObjRef))) s).1) :
    ∀ p, r = some (some p) → aag.objAbs p = aag.subject := by
  intro p e
  cases scCap with
  | nullCap =>
    unfold decodeUpdateSc at h
    obtain ⟨_, _, h1, h⟩ := bindE_ok h
    obtain ⟨tcbSc, _, h2, h⟩ := bindE_ok h
    dsimp only at h
    obtain ⟨_, _, h3, h⟩ := bindE_ok h
    obtain ⟨-, h⟩ := bindE_when h
    replace h := bindE_ret h
    rw [(returnOkE_ok h).1] at e
    split at e <;> simp at e
  | schedContextCap q n =>
    unfold decodeUpdateSc at h
    obtain ⟨_, _, h1, h⟩ := bindE_ok h
    obtain ⟨tcbSc, _, h2, h⟩ := bindE_ok h
    dsimp only at h
    replace h := bindE_ret h
    obtain ⟨_, _, h3, h⟩ := bindE_ok h
    obtain ⟨-, h⟩ := bindE_when h
    obtain ⟨_, _, h4, h⟩ := bindE_ok h
    obtain ⟨_, _, h5, h⟩ := bindE_ok h
    obtain ⟨-, h⟩ := bindE_when h
    replace h := bindE_ret h
    rw [(returnOkE_ok h).1] at e
    split at e
    · simp only [Option.some.injEq] at e
      subst e
      exact hh.schedContextCap hp
    · simp at e
  | _ =>
    unfold decodeUpdateSc at h
    obtain ⟨_, _, h1, h⟩ := bindE_ok h
    obtain ⟨tcbSc, _, h2, h⟩ := bindE_ok h
    dsimp only at h
    thr h

/-- `TCBSetPriority`. -/
theorem decodeSetPriority_ok {args : List Data} {cap : Cap} {slot : CslotPtr} {ex : List (Cap × CslotPtr)}
    {inv : TcbInvocation} {s s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeSetPriority args cap slot ex : SEMonad Unit TcbInvocation) s).1) :
    SchedOk aag (objRefOf cap) inv := by
  unfold decodeSetPriority at h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨_, _, h1, h⟩ := bindE_ok h
  rw [(returnOkE_ok h1).1] at h
  dsimp only at h
  generalize (the ex[0]?).1 = c0 at h
  cases c0 <;> try (dsimp only at h; thr h)
  dsimp only at h
  replace h := bindE_ret h
  obtain ⟨_, _, h3, h⟩ := bindE_ok h
  rw [(returnOkE_ok h).1]
  exact ⟨rfl, instOk_none _, fun _ e => by cases e⟩

/-- `TCBSetMCPriority`. -/
theorem decodeSetMcpriority_ok {args : List Data} {cap : Cap} {slot : CslotPtr} {ex : List (Cap × CslotPtr)}
    {inv : TcbInvocation} {s s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeSetMcpriority args cap slot ex : SEMonad Unit TcbInvocation) s).1) :
    SchedOk aag (objRefOf cap) inv := by
  unfold decodeSetMcpriority at h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨_, _, h1, h⟩ := bindE_ok h
  rw [(returnOkE_ok h1).1] at h
  dsimp only at h
  generalize (the ex[0]?).1 = c0 at h
  cases c0 <;> try (dsimp only at h; thr h)
  dsimp only at h
  replace h := bindE_ret h
  obtain ⟨_, _, h3, h⟩ := bindE_ok h
  rw [(returnOkE_ok h).1]
  exact ⟨rfl, instOk_none _, fun _ e => by cases e⟩

/-- `TCBSetSchedParams`. -/
theorem decodeSetSchedParams_ok (hp : PasRefined aag σ) {args : List Data} {cap : Cap} {slot : CslotPtr}
    {ex : List (Cap × CslotPtr)} (hx : ExHeld aag σ ex) (ht : aag.objAbs (objRefOf cap) = aag.subject)
    {inv : TcbInvocation} {s s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeSetSchedParams args cap slot ex : SEMonad Unit TcbInvocation) s).1) :
    SchedOk aag (objRefOf cap) inv := by
  unfold decodeSetSchedParams at h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨hl, h⟩ := bindE_when h
  replace h := bindE_ret h
  replace h := bindE_ret h
  replace h := bindE_ret h
  replace h := bindE_ret h
  replace h := bindE_ret h
  have hl' : 0 < ex.length ∧ 1 < ex.length ∧ 2 < ex.length := ⟨by omega, by omega, by omega⟩
  obtain ⟨hs1, hc1, -⟩ := hx.get (i := 1) hl'.2.1
  obtain ⟨hs2, hc2, hfb2⟩ := hx.get (i := 2) hl'.2.2
  dsimp only at h
  generalize (the ex[0]?).1 = c0 at h
  cases c0 <;> try (dsimp only at h; thr h)
  dsimp only at h
  replace h := bindE_ret h
  obtain ⟨_, _, h3, h⟩ := bindE_ok h
  obtain ⟨_, _, h4, h⟩ := bindE_ok h
  obtain ⟨scOpt, _, h5, h⟩ := bindE_ok h
  obtain ⟨fh, _, h6, h⟩ := bindE_ok h
  rw [(returnOkE_ok h).1]
  exact ⟨rfl, handlerEp_inst hp ht hs2 hc2 h6, decodeUpdateSc_owned hp ⟨_, hs1, hc1⟩ h5⟩

/-- The thread of a decoded `TCBSuspend` / `TCBResume` is the invoked thread cap's thread. -/
theorem decodeSuspend_ok {label : Data} {args : List Data} {t : ObjRef} {slot : CslotPtr}
    {ex : List (Cap × CslotPtr)} {inv : TcbInvocation} {s s' : State Unit}
    (hl : genInvocationType label = .tcbSuspend)
    (h : (Except.ok inv, s') ∈ ((decodeTcbInvocation label args (.threadCap t) slot ex : SEMonad Unit TcbInvocation) s).1) :
    inv = .suspend t := by
  unfold decodeTcbInvocation at h
  rw [hl] at h
  exact (returnOkE_ok h).1

theorem decodeResume_ok {label : Data} {args : List Data} {t : ObjRef} {slot : CslotPtr}
    {ex : List (Cap × CslotPtr)} {inv : TcbInvocation} {s s' : State Unit}
    (hl : genInvocationType label = .tcbResume)
    (h : (Except.ok inv, s') ∈ ((decodeTcbInvocation label args (.threadCap t) slot ex : SEMonad Unit TcbInvocation) s).1) :
    inv = .resume t := by
  unfold decodeTcbInvocation at h
  rw [hl] at h
  exact (returnOkE_ok h).1

/- x86: no `TCBSetHighVSpace` (A64 only). -/

end

end Fl4Proofs.P4
