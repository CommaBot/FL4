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
import Fl4ProofsA64.P4.AcDecodeTcbCapsS3b

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ : State Unit}

/-- What a decoded `threadControlSched` for thread `t` does: the target, the handler install, the bound context. -/
def SchedOk (aag : PASA L) (t : ObjRef) : TcbInvocation → Prop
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

/-- A copy of an architecture cap is not a Reply cap. -/
theorem deriveCap_arch_noReply {slot : CslotPtr} {a : ArchCap} {nc : Cap} {s s' : State Unit}
    (h : (Except.ok nc, s') ∈ ((deriveCap slot (.archObjectCap a) : SEMonad Unit Cap) s).1) :
    ∀ r r', nc ≠ .replyCap r r' := by
  have ret : ∀ {d : Cap}, (Except.ok nc, s') ∈ ((NonDetE.returnOk d : SEMonad Unit Cap) s).1 → nc = d :=
    fun hd => (returnOkE_ok hd).1
  intro r r' e
  unfold deriveCap at h
  simp only at h
  unfold archDeriveCap at h
  cases a with
  | pageTableCap q ty m =>
    cases m with
    | none => thr h
    | some m => rw [ret h] at e; cases e
  | ext x =>
    cases x with
    | stage2VSpaceCap q m =>
      simp only [ExtArchCap.deriveWith] at h
      by_cases hm : m.isSome
      · rw [if_pos hm] at h; rw [ret h] at e; cases e
      · rw [if_neg hm] at h; thr h
    | highVSpaceCap q m =>
      simp only [ExtArchCap.deriveWith] at h
      by_cases hm : m.isSome
      · rw [if_pos hm] at h; rw [ret h] at e; cases e
      · rw [if_neg hm] at h; thr h
    | stage2FrameCap q R' sz' d m =>
      simp only [ExtArchCap.deriveWith] at h
      rw [ret h] at e; cases e
  | _ => rw [ret h] at e; cases e

/-- **`TCBSetHighVSpace`**: the target is the invoked thread and the new cap is `InstOk` (the null cap, or a copy of a
held high-VSpace cap whose root is the one its ASID names). -/
theorem decodeSetHighVSpace_ok (hp : PasRefined aag σ) {target : ObjRef} (ht : aag.objAbs target = aag.subject)
    {slot : CslotPtr} {ex : List (Cap × CslotPtr)} (hx : ExHeld aag σ ex) {i : SetHighVSpaceInvocation}
    {s s' : State Unit}
    (h : (Except.ok i, s') ∈ ((decodeSetHighVSpace target slot ex : SEMonad Unit SetHighVSpaceInvocation) s).1) :
    i.target = target ∧ InstOk aag target (some (i.newCap, i.srcSlot)) := by
  unfold decodeSetHighVSpace at h
  rcases ex with _ | ⟨⟨c, src⟩, rest⟩
  · thr h
  obtain ⟨hs, hc, hfb⟩ := hx _ (List.mem_cons_self ..)
  dsimp only at hs hc hfb
  cases c with
  | nullCap =>
    dsimp only at h
    rw [(returnOkE_ok h).1]
    exact ⟨rfl, instOk_one hp ht hs hc (AuthDerived.refl _) (fun r r' e => by cases e) (fun p R sz dev md e => by cases e)⟩
  | archObjectCap a =>
    cases a with
    | ext x =>
      cases x with
      | highVSpaceCap q m =>
        cases m with
        | none => dsimp only at h; thr h
        | some asid =>
          dsimp only at h
          obtain ⟨_, _, h1, h⟩ := bindE_ok h
          obtain ⟨-, h⟩ := bindE_unless h
          obtain ⟨nc, _, h5, h⟩ := bindE_ok h
          rw [(returnOkE_ok h).1]
          exact ⟨rfl, instOk_one hp ht hs hc (deriveCap_derived h5).1 (deriveCap_arch_noReply h5)
            (frameBound_derive hfb h5)⟩
      | _ => dsimp only at h; thr h
    | _ => dsimp only at h; thr h
  | _ => dsimp only at h; thr h

end

end Fl4ProofsA64.P4
