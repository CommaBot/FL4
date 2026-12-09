/-
P4 (DESIGN.md §9), confidentiality **C8-A1 S1a: from the decoder's outcome to the C7 arm preconditions** (`c7Pre`, `ConfHandleInvC7`).

Each theorem takes a successful decode of the arm's decoder and gives the arm's precondition at the (unchanged) state (`SchedContext`: `ScAllPre`, which `c7Pre` returns for it). What the decoder and the held capabilities establish is derived; what they do not is a named
single-state premise (`ScLeft`): [S] refill / sporadic facts, `NoSwitch`, the pending yield-from case, and object existence the decoder never reads. No [J]/[W], no `∀ σ` hook.
-/
import Fl4ProofsA64.P4.ConfHandleInvC7
import Fl4ProofsA64.P4.ConfDecodeSc
import Fl4ProofsA64.P4.ConfInvPreempt

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical
noncomputable section
variable {L : Type}

/-- What the decoder does not establish, per scheduling-context invocation. -/
def ScLeft (aag : PASA L) (σ : State DetExt) : SchedContextInvocation → Prop
  | .invokeSchedContextConsumed sc => ∃ c m, σ.kheap sc = some (.schedContext c m)
  | .invokeSchedContextBind sc (.threadCap _) => NoSwitch σ ∧ ∀ c m, σ.kheap sc = some (.schedContext c m) →
      c.scSporadic = false ∧ c.scRefills ≠ [] ∧ refillReady σ.curTime (refillHd c) = true ∧ refillSufficient 0 (refillHd c) = true
  | .invokeSchedContextBind _ _ => True
  | .invokeSchedContextUnbindObject _ (.threadCap tt) => NoSwitch σ ∧ ∃ x, σ.kheap tt = some (.tcb x)
  | .invokeSchedContextUnbindObject _ (.notificationCap n _ _) => ∃ y, σ.kheap n = some (.notification y)
  | .invokeSchedContextUnbindObject _ _ => True
  | .invokeSchedContextUnbind sc => UnbPre aag sc σ
  | .invokeSchedContextYieldTo sc =>
      (YtNone sc σ ∧ NoSwitch σ ∧ ∀ c m, σ.kheap sc = some (.schedContext c m) →
        c.scRefills ≠ [] ∧ refillReady σ.curTime (refillHd c) = true ∧ refillSufficient 0 (refillHd c) = true) ∨
      ∃ yf, aag.objAbs yf = aag.subject ∧ YfPre sc yf σ ∧
        ∀ c m x, σ.kheap sc = some (.schedContext c m) → σ.kheap yf = some (.tcb x) → YtPre aag sc (cyS σ sc yf c m x)

theorem bindPre_of_decode (aag : PASA L) {σ s' : State DetExt} {scPtr : ObjRef} {ex : List Cap} (hr : ScDecRd aag σ scPtr ex) {iv : SchedContextInvocation}
    (h : (Except.ok iv, s') ∈ ((decodeSchedContextBind scPtr ex : SEMonad DetExt SchedContextInvocation) σ).1) (hl : ScLeft aag σ iv) :
    s' = σ ∧ ScAllPre aag iv σ := by
  unfold decodeSchedContextBind at h
  obtain ⟨hlen, h⟩ := bindE_when h
  have h := bindE_ret h
  have hcm : the ex.head? ∈ ex := the_head_mem hlen
  obtain ⟨hth, hnt⟩ := hr.cap _ hcm
  obtain ⟨sc, s1, hg, hk⟩ := bindE_ok h
  clear h
  obtain ⟨m, hs, e1⟩ := getSchedContext_mem (liftE_okD hg)
  have e1' : s1 = σ := e1
  rw [e1'] at hk
  generalize the ex.head? = cap at hk hth hnt
  cases cap <;> dsimp only at hk
  case threadCap tt =>
    obtain ⟨-, k1⟩ := bindE_when hk
    obtain ⟨o, s2, h2, k2⟩ := bindE_ok k1
    obtain ⟨x, hx, e2⟩ := threadGet_memF (liftE_okD h2)
    obtain ⟨eo, es2⟩ := Prod.mk.inj e2
    rw [es2] at k2
    obtain ⟨ho, k3⟩ := bindE_when k2
    obtain ⟨st, s3, h3, k4⟩ := bindE_ok k3
    obtain ⟨t3, -, e3⟩ := threadGet_memF (liftE_okD h3)
    rw [(Prod.mk.inj e3).2] at k4
    obtain ⟨rel, s4, h4, k5⟩ := bindE_ok k4
    have e4 : s4 = σ := (getsThe_mem' (show (rel, s4) ∈ ((NonDet.getsThe (readScReleased scPtr) : SMonad DetExt Bool) σ).1 from liftE_okD h4)).2
    rw [e4] at k5
    obtain ⟨-, k6⟩ := bindE_when k5
    obtain ⟨ei, es⟩ := returnOkE_ok k6
    subst ei
    obtain ⟨hq, hf⟩ := hl
    obtain ⟨f1, f2, f3, f4⟩ := hf sc m hs
    exact ⟨es, hth tt rfl, hr.sc, x, sc, m, hx, hs, by rw [eo] at ho; exact not_not.1 ho, f1, f2, f3, f4, hq⟩
  case notificationCap n b rr =>
    obtain ⟨-, k1⟩ := bindE_when hk
    obtain ⟨o, s2, h2, k2⟩ := bindE_ok k1
    obtain ⟨y, hy, e2⟩ := getNtfnObjRef_mem (liftE_okD h2)
    rw [(Prod.mk.inj e2).2] at k2
    obtain ⟨-, k3⟩ := bindE_when k2
    obtain ⟨ei, es⟩ := returnOkE_ok k3
    subst ei
    exact ⟨es, hnt n b rr rfl, hr.sc, ⟨sc, m, hs⟩, y, hy⟩
  all_goals
    obtain ⟨_, _, h1, -⟩ := bindE_ok hk
    cases (Prod.mk.inj (throwE_mem h1)).1

theorem unbindObjPre_of_decode (aag : PASA L) {σ s' : State DetExt} {scPtr : ObjRef} {ex : List Cap} (hr : ScDecRd aag σ scPtr ex) {iv : SchedContextInvocation}
    (h : (Except.ok iv, s') ∈ ((decodeSchedContextUnbindObject scPtr ex : SEMonad DetExt SchedContextInvocation) σ).1) (hl : ScLeft aag σ iv) :
    s' = σ ∧ ScAllPre aag iv σ := by
  unfold decodeSchedContextUnbindObject at h
  obtain ⟨hlen, h1⟩ := bindE_when h
  have hk := bindE_ret h1
  obtain ⟨hth, hnt⟩ := hr.cap _ (the_head_mem hlen)
  generalize the ex.head? = cap at hk hth hnt
  cases cap <;> dsimp only at hk
  case threadCap tt =>
    obtain ⟨o, s2, h2, k2⟩ := bindE_ok hk
    obtain ⟨c, m, hs, e2⟩ := getScObjRef_memC (liftE_okD h2)
    obtain ⟨eo, es2⟩ := Prod.mk.inj e2
    rw [es2] at k2
    obtain ⟨ho, k3⟩ := bindE_when k2
    obtain ⟨ct, s3, h3, k4⟩ := bindE_ok k3
    rw [(Prod.mk.inj (show (ct, s3) = (σ.curThread, σ) from liftE_okD h3)).2] at k4
    obtain ⟨-, k5⟩ := bindE_when k4
    obtain ⟨ei, es⟩ := returnOkE_ok k5
    subst ei
    obtain ⟨hq, x, hx⟩ := hl
    exact ⟨es, hr.sc, c, m, tt, x, hs, by rw [eo] at ho; exact not_not.1 ho, hx, hth tt rfl, hq⟩
  case notificationCap n b rr =>
    obtain ⟨o, s2, h2, k2⟩ := bindE_ok hk
    obtain ⟨c, m, hs, e2⟩ := getScObjRef_memC (liftE_okD h2)
    obtain ⟨eo, es2⟩ := Prod.mk.inj e2
    rw [es2] at k2
    obtain ⟨ho, k3⟩ := bindE_when k2
    obtain ⟨ei, es⟩ := returnOkE_ok k3
    subst ei
    obtain ⟨y, hy⟩ := hl
    have en : c.scNtfn = some n := by rw [eo] at ho; exact not_not.1 ho
    exact ⟨es, hr.sc, c, m, hs, fun n' h' => by rw [en] at h'; cases h'; exact ⟨hnt n b rr rfl, y, hy⟩⟩
  all_goals
    obtain ⟨_, _, h1, -⟩ := bindE_ok hk
    cases (Prod.mk.inj (throwE_mem h1)).1

theorem yieldToPre_of_decode (aag : PASA L) {σ s' : State DetExt} (hp : PasRefined aag σ) {scPtr : ObjRef} {ex : List Cap} (hr : ScDecRd aag σ scPtr ex)
    {iv : SchedContextInvocation} (h : (Except.ok iv, s') ∈ ((decodeSchedContextYieldTo scPtr : SEMonad DetExt SchedContextInvocation) σ).1) (hl : ScLeft aag σ iv) :
    s' = σ ∧ ScAllPre aag iv σ := by
  unfold decodeSchedContextYieldTo at h
  obtain ⟨o, s1, h1, k1⟩ := bindE_ok h
  obtain ⟨c, m, hs, e1⟩ := getScObjRef_memC (liftE_okD h1)
  obtain ⟨eo, es1⟩ := Prod.mk.inj e1
  rw [es1] at k1
  obtain ⟨hne, k2⟩ := bindE_when k1
  obtain ⟨ct, s2, h2, k3⟩ := bindE_ok k2
  obtain ⟨ect, es2⟩ := Prod.mk.inj (show (ct, s2) = (σ.curThread, σ) from liftE_okD h2)
  rw [es2] at k3
  obtain ⟨hnc, k4⟩ := bindE_when k3
  obtain ⟨pr, s3, h3, k5⟩ := bindE_ok k4
  obtain ⟨xt, hxt, e3⟩ := threadGet_memF (liftE_okD h3)
  rw [(Prod.mk.inj e3).2] at k5
  obtain ⟨mcp, s4, h4, k6⟩ := bindE_ok k5
  obtain ⟨xc, hxc, e4⟩ := threadGet_memF (liftE_okD h4)
  rw [(Prod.mk.inj e4).2] at k6
  obtain ⟨-, k7⟩ := bindE_when k6
  obtain ⟨yt, s5, h5, k8⟩ := bindE_ok k7
  obtain ⟨t5, -, e5⟩ := threadGet_memF (liftE_okD h5)
  rw [(Prod.mk.inj e5).2] at k8
  obtain ⟨-, k9⟩ := bindE_when k8
  obtain ⟨ei, es⟩ := returnOkE_ok k9
  subst ei
  refine ⟨es, hr.sc, ?_⟩
  rcases hl with ⟨hn, hq, hf⟩ | hpend
  swap
  · exact Or.inr hpend
  obtain ⟨tp, htp⟩ := Option.ne_none_iff_exists'.1 (show c.scTcb ≠ none by rw [← eo]; exact hne)
  have et : the o = tp := by rw [eo, htp]; rfl
  rw [et] at hxt
  rw [ect] at hxc
  have htr : aag.canRead tp := hr.bound c m tp hs htp
  obtain ⟨f1, f2, f3⟩ := hf c m hs
  have hct : σ.curThread ≠ tp := fun e => hnc (by rw [eo, htp, ect, e])
  exact Or.inl ⟨hn, c, m, tp, xt, xc, hs, htp, hxt, hxc, htr, fun q e => hp.canRead_scZ hxt e htr, hr.cur, hct, hq, f1, f2, f3⟩

/-- **A decoded scheduling-context invocation satisfies its arm's precondition** (all five arms). -/
theorem scAllPre_of_decode (aag : PASA L) {σ s' : State DetExt} (hp : PasRefined aag σ) {scPtr : ObjRef} {ex : List Cap} (hr : ScDecRd aag σ scPtr ex)
    {label : Data} {iv : SchedContextInvocation}
    (h : (Except.ok iv, s') ∈ ((decodeSchedContextInvocation label scPtr ex : SEMonad DetExt SchedContextInvocation) σ).1) (hl : ScLeft aag σ iv) :
    s' = σ ∧ ScAllPre aag iv σ := by
  unfold decodeSchedContextInvocation at h
  generalize genInvocationType label = g at h
  cases g <;> dsimp only at h
  case schedContextConsumed =>
    obtain ⟨ei, es⟩ := returnOkE_ok h
    subst ei; exact ⟨es, hr.sc, hl⟩
  case schedContextBind => exact bindPre_of_decode aag hr h hl
  case schedContextUnbindObject => exact unbindObjPre_of_decode aag hr h hl
  case schedContextUnbind =>
    obtain ⟨c, s1, h1, k1⟩ := bindE_ok h
    obtain ⟨m, -, e1⟩ := getSchedContext_mem (liftE_okD h1)
    rw [show s1 = σ from e1] at k1
    obtain ⟨ct, s2, h2, k2⟩ := bindE_ok k1
    rw [(Prod.mk.inj (show (ct, s2) = (σ.curThread, σ) from liftE_okD h2)).2] at k2
    obtain ⟨-, k3⟩ := bindE_when k2
    obtain ⟨ei, es⟩ := returnOkE_ok k3
    subst ei; exact ⟨es, hr.sc, hl⟩
  case schedContextYieldTo => exact yieldToPre_of_decode aag hp hr h hl
  all_goals cases (Prod.mk.inj (throwE_mem h)).1

/-- **A decoded `SchedControlConfigureFlags`**: the context is readable from the held cap; [S] `CfgPre` and `TailPre` stay premises. -/
theorem ctlPre_of_decode (aag : PASA L) (l : L) {σ s' : State DetExt} (hp : PasRefined aag σ) {label : Data} {args : List Data} {ex : List Cap}
    (hex : ∀ c ∈ ex, ∃ ptr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState σ ptr = some c) {p : ObjRef} {b per : Ticks} {mr : Nat} {badge : Badge} {flag : Data}
    (h : (Except.ok (.invokeSchedControlConfigureFlags p b per mr badge flag), s') ∈ ((decodeSchedControlInvocationFlags label args ex : SEMonad DetExt SchedControlInvocation) σ).1)
    (hl : CfgPre aag p σ ∧ ∀ sc n, σ.kheap p = some (.schedContext sc n) → ∀ z ∈ ((do cfgPre p sc; cfgRefill p sc b per mr : SMonad DetExt Unit) σ).1, TailPre aag l p sc z.2) :
    s' = σ ∧ ∃ P, c7Pre aag l (.invokeSchedControl (.invokeSchedControlConfigureFlags p b per mr badge flag)) = some P ∧ P σ := by
  unfold decodeSchedControlInvocationFlags at h
  obtain ⟨-, h⟩ := bindE_unless h
  obtain ⟨hlen, h⟩ := bindE_when h
  obtain ⟨-, h⟩ := bindE_when h
  have h := bindE_ret h
  obtain ⟨-, h⟩ := bindE_when h
  have h := bindE_ret h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨-, h⟩ := bindE_when h
  have h := bindE_ret h
  obtain ⟨hsc, h⟩ := bindE_when h
  have h := bindE_ret h
  obtain ⟨u, s1, h1, h⟩ := bindE_ok h
  have es1 : s1 = σ := (Prod.mk.inj (show (u, s1) = ((), σ) from (liftE_okD h1).2)).2
  rw [es1] at h
  have h := bindE_ret h
  obtain ⟨-, h⟩ := bindE_when h
  have h := bindE_ret h
  have h := bindE_ret h
  obtain ⟨ei, es⟩ := returnOkE_ok h
  have ep : p = objRefOf (the ex.head?) := by injection ei
  obtain ⟨ptr, hown, hcs⟩ := hex _ (the_head_mem hlen)
  have hpr : aag.canRead p := by
    rw [ep]
    generalize the ex.head? = cap at hsc hcs
    cases cap <;> simp [isSchedContextCap] at hsc
    exact heldSc_read hp hown hcs
  exact ⟨es, _, rfl, hpr, hl⟩

/-- **A decoded `DomainSet`**: the target and its context are readable from the held cap; [S] it is a TCB, `NoSwitch`, no current VCPU. -/
theorem domSetPre_of_decode (aag : PASA L) (l : L) {σ s' : State DetExt} (hp : PasRefined aag σ) {args : List Data} {ex : List (Cap × CslotPtr)}
    (hex : ∀ ec ∈ ex, aag.objAbs ec.2.1 = aag.subject ∧ capsOfState σ ec.2 = some ec.1) {p : ObjRef} {d : Domain}
    (h : (Except.ok (.invokeDomainSet p d), s') ∈ ((decodeDomainSet args ex : SEMonad DetExt DomainInvocation) σ).1)
    (hl : NoSwitch σ ∧ σ.archState.armCurrentVcpu = none ∧ ∃ x, σ.kheap p = some (.tcb x)) :
    s' = σ ∧ ∃ P, c7Pre aag l (.invokeDomain (.invokeDomainSet p d)) = some P ∧ P σ := by
  unfold decodeDomainSet at h
  obtain ⟨dom, s1, h1, h⟩ := bindE_ok h
  have es1 : s1 = σ := by
    cases args with
    | nil => cases (Prod.mk.inj (throwE_mem h1)).1
    | cons a rest =>
      obtain ⟨-, h2⟩ := bindE_when h1
      exact (returnOkE_ok h2).2
  rw [es1] at h
  obtain ⟨hlen, h⟩ := bindE_when h
  obtain ⟨hown, hcs⟩ := hex _ (the_head_mem hlen)
  generalize the ex.head? = ec at h hown hcs
  obtain ⟨cap, slot⟩ := ec
  cases cap <;> dsimp only at h hcs
  case threadCap t =>
    obtain ⟨ei, es⟩ := returnOkE_ok h
    have et : p = t := by injection ei
    have htr : aag.canRead p := et ▸ heldThread_read hp hown hcs
    obtain ⟨hq, hv, x, hx⟩ := hl
    exact ⟨es, _, rfl, htr, ⟨x, hx, fun sc e => hp.canRead_scZ hx e htr⟩, hq, hv⟩
  all_goals cases (Prod.mk.inj (throwE_mem h)).1

/-- **A decoded architecture IRQ control** (`decodeIrqControl_auth`, `archIrqPre_of_auth`). -/
theorem archIrqPre_of_decode (aag : PASA L) (l : L) {σ s' : State DetExt} (hp : PasRefined aag σ) {label : Data} {args : List Data} {src : CslotPtr} {cps : List Cap}
    (hsrc : aag.objAbs src.1 = aag.subject ∧ capsOfState σ src = some .irqControlCap) (hx : ∀ c ∈ cps, HeldOwned aag σ c) {i : ArchIrqControlInvocation}
    (h : (Except.ok (.archIRQControl i), s') ∈ ((decodeIrqControlInvocation label args src cps : SEMonad DetExt IrqControlInvocation) σ).1) :
    s' = σ ∧ ∃ P, c7Pre aag l (.invokeIRQControl (.archIRQControl i)) = some P ∧ P σ := by
  obtain ⟨es, ha⟩ := decodeIrqControl_auth hp hsrc hx h
  exact ⟨es, _, rfl, archIrqPre_of_auth hp ha⟩

end
end Fl4ProofsA64.P4
