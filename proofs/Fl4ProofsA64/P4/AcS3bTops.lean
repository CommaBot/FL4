/-
P4 (DESIGN.md §9), S3b, AArch64: **decode + perform tops** of S2c's arms: for each arm whose decode lemma is in
`P4/AcDecodeS2c`, the perform step keeps `Integrity ∧ PasRefined` from the *decoded* invocation, the authority
premises of the S2c theorems being discharged from the decode output (held caps ⇒ `HeldOwned`).
Hooks that remain, named in the statements: `hsb`/`hAux`/`hyield…` (SchedContext), `hnw` (fpuTransfer), `hmayChange`.
-/
import Fl4ProofsA64.P4.AcDecodeS2c
import Fl4ProofsA64.P4.AcVcpuFlush
import Fl4ProofsA64.P4.AcDomDis
import Fl4ProofsA64.P4.AcScYield
import Fl4ProofsA64.P4.AcTcbFl4
import Fl4ProofsA64.P4.AcSc

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- **`DomainSetSet`**: decode + perform. `hFlush` is `vcpuFlushIfCurrent_piv` (no hook). -/
theorem invokeDomain_decoded (hmq : aag.mayEditReadyQueues) (hm : aag.mayChangeDomains) {σ : State Z}
    {args : List Data} {ex : List (Cap × CslotPtr)} {inv : DomainInvocation} {s' : State Z}
    (hp : PasRefined aag σ) (hx : ∀ c ∈ ex, HeldOwned aag σ c.1)
    (hdec : (Except.ok inv, s') ∈ ((decodeDomainSet args ex : SEMonad Z DomainInvocation) σ).1)
    {y : Unit × State Z} (hy : y ∈ ((invokeDomain inv : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, ptr, d, hinv, hown⟩ := decodeDomainSet_owned hp hx hdec
  subst hinv
  exact invokeDomain_of_mayChange hmq hp.wf hm _ (fun t d' e => by
    simp only [DomainInvocation.invokeDomainSet.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact ⟨hown, vcpuFlushIfCurrent_piv hown⟩) σ hp y hy

/-- **`TCBBindNotification`**: decode + perform (the `schedBind`-free S2c step with `hr`, `hrs`, `hrt` from the held
notification cap). -/
theorem invokeTcb_bindNotification_decoded {σ : State Z} {cap : Cap} {ex : List (Cap × CslotPtr)}
    {inv : TcbInvocation} {s' : State Z} (hp : PasRefined aag σ) (hcap : HeldOwned aag σ cap)
    (hx : ∀ c ∈ ex, HeldOwned aag σ c.1)
    (hdec : (Except.ok inv, s') ∈ ((decodeBindNotification cap ex : SEMonad Z TcbInvocation) σ).1)
    {t n : ObjRef} (hinv : inv = .notificationControl t (some n)) {y : Unit × State Z}
    (hy : y ∈ ((bindNotification t n : SMonad Z Unit) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, t', n', hi, hs, hr, hrs, hrt⟩ := decodeBindNotification_owned hp hcap hx hdec
  rw [hinv] at hi
  simp only [TcbInvocation.notificationControl.injEq, Option.some.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  exact bindNotification_step hp hs hr hrs hrt hy

/-- **`TCBUnbindNotification`**: decode + perform. -/
theorem invokeTcb_unbindNotification_decoded {σ : State Z} {cap : Cap} {inv : TcbInvocation} {s' : State Z}
    (hp : PasRefined aag σ) (hcap : HeldOwned aag σ cap)
    (hdec : (Except.ok inv, s') ∈ ((decodeUnbindNotification cap : SEMonad Z TcbInvocation) σ).1)
    {t : ObjRef} (hinv : inv = .notificationControl t none) {y : Unit × State Z}
    (hy : y ∈ ((unbindNotification t : SMonad Z Unit) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, t', hi, hs⟩ := decodeUnbindNotification_owned hcap hp hdec
  rw [hinv] at hi
  simp only [TcbInvocation.notificationControl.injEq, and_true] at hi
  subst hi
  exact unbindNotification_step hp hs hy

/-- **`SchedControl_ConfigureFlags`**: decode + perform. -/
theorem invokeSchedControl_decoded (hmq : aag.mayEditReadyQueues) {σ : State Z} {label : Data} {args : List Data}
    {ex : List Cap} {inv : SchedControlInvocation} {s' : State Z} (hp : PasRefined aag σ)
    (hx : ∀ c ∈ ex, HeldOwned aag σ c)
    (hdec : (Except.ok inv, s') ∈ ((decodeFl4SchedControlInvocation label args ex : SEMonad Z SchedControlInvocation) σ).1)
    {y : Unit × State Z} (hy : y ∈ ((invokeSchedControlConfigureFlags inv : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, p, b, pr, m, bd, fl, hi, hown⟩ := decodeFl4SchedControlInvocation_owned hp hx hdec
  subst hi
  exact invokeSchedControlConfigureFlags_piv hmq hown b pr m bd fl σ hp y hy

/-- **Scheduling-context invocations**: decode + perform. Named hooks: `hsb` (bind-notification `schedBind` edge, open
Architect question), `hAux` (`ScAux`), and the yield arm's `hpre`/`hrescur` (c4). -/
theorem invokeSchedContext_decoded (hmq : aag.mayEditReadyQueues) {σ : State Z} {label : Data} {sc : ObjRef}
    {ex : List Cap} {inv : SchedContextInvocation} {s' : State Z} (hp : PasRefined aag σ)
    (hs : aag.objAbs sc = aag.subject) (hx : ∀ c ∈ ex, HeldOwned aag σ c) (hAux : ScAux aag sc σ)
    (hsb : ∀ n b r, Cap.notificationCap n b r ∈ ex → (aag.objAbs n, Auth.schedBind, aag.objAbs sc) ∈ aag.policy)
    (hcur : aag.objAbs σ.curThread = aag.subject)
    (hpre : ∀ sc', inv = .invokeSchedContextYieldTo sc' → YieldPre aag sc' σ)
    (hrescur : ∀ sc', inv = .invokeSchedContextYieldTo sc' → ∀ σ' (y : Unit × State Z),
      y ∈ ((schedContextResume sc' : SMonad Z Unit) σ').1 → y.2.curThread = σ'.curThread)
    (hdec : (Except.ok inv, s') ∈ ((decodeSchedContextInvocation label sc ex : SEMonad Z SchedContextInvocation) σ).1)
    {y : List Data × State Z} (hy : y ∈ ((invokeSchedContext inv : SMonad Z (List Data)) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, ha⟩ := decodeSchedContextInvocation_auth hp hs hx hAux hsb hdec
  exact invokeSchedContext_full hmq hp ha hcur hpre hrescur hy

/-- **`TCBReadFpu`/`TCBWriteFpu`**: decode + perform (the `hfr` premise from the decode; `hnw` the no-wrap hook). -/
theorem invokeFl4Tcb_fpuTransfer_decoded {σ : State Z} {toFrame : Bool} {args : List Data} {t : ObjRef}
    {ex : List (Cap × CslotPtr)} {inv : Fl4TcbInvocation} {s' : State Z} (hp : PasRefined aag σ)
    (ht : aag.objAbs t = aag.subject) (hx : ∀ c ∈ ex, HeldOwned aag σ c.1)
    (hnw : ∀ c ∈ ex, ∀ a, c.1 = .archObjectCap a → a.isFrameCap = true →
      a.acapObj.toNat + 2 ^ pageBitsForSize a.acapFsize ≤ 2 ^ 64)
    (hdec : (Except.ok inv, s') ∈ ((decodeFl4FpuTransfer toFrame args t ex : SEMonad Z Fl4TcbInvocation) σ).1)
    {y : Except Unit (List Data) × State Z} (hy : y ∈ ((invokeFl4Tcb inv : PMonad Z (List Data)) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, fr, hi, hfr⟩ := decodeFl4FpuTransfer_hfr hp hx hnw hdec
  subst hi
  exact invokeFl4Tcb_fpuTransfer_pive ht toFrame fr hfr σ hp y hy

end

end Fl4ProofsA64.P4
