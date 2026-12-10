/-
P4 (DESIGN.md §9), confidentiality **C4 `performInvocation`, the full assembly**: `ConfInvTop` with the `[W] FfArm` hook retired (`c : FfCtx`) and the TCB arms wired.

`ConfInvTop` cannot import `ConfInvFfArm` / `ConfInvTcb*Top` (they import it), so this file layers on it: `TopCov2` / `TopPre2` / `performInvocation_rr2` override only `invokeTCB`; every other arm is
`performInvocation_rr` with `hF := ffArm_of c`.

**Covered here (new):** `suspend`, `resume`, `notificationControl`, `setTLSBase`, `readRegisters` (no suspend), `writeRegisters` (no resume), `copyRegisters` (no suspend / resume), `threadControlCaps`,
`threadControlSched` (both `fh = none` and `fh = some`). The ownership / readability premises of each arm are in `TcbOkF` and are part of the precondition (as `CnodeOk`).

**Still `[W] hW`:** `invokeTCB (setFlags ..)`, the register invocations with the suspend / resume flag set, `invokeUntyped`, `invokeSchedContext`, `invokeSchedControl`, `invokeArchObject`,
`archIRQControl`, `invokeDomainSet`. (The untyped `reset = false` arm is not wired here: `retypeBody_rr` needs the arch-object split.)
-/
import Fl4ProofsA64.P4.ConfInvTop
import Fl4ProofsA64.P4.ConfInvFfArm
import Fl4ProofsA64.P4.ConfInvTcbTop
import Fl4ProofsA64.P4.ConfInvTcbCapsTop
import Fl4ProofsA64.P4.ConfInvTcbSchedTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- The TCB invocations with a proved arm. -/
def TcbCovF : TcbInvocation → Prop
  | .setFlags _ _ _ => False
  | .writeRegisters _ true _ _ => False
  | .readRegisters _ true _ _ => False
  | .copyRegisters _ _ true _ _ _ _ => False
  | .copyRegisters _ _ _ true _ _ _ => False
  | _ => True

/-- The static premises (ownership, readability, source labels) of a covered TCB arm. -/
def TcbOkF (aag : PASA L) : TcbInvocation → Prop
  | .suspend t => aag.canRead t
  | .resume t => aag.canRead t
  | .notificationControl t _ => aag.objAbs t = aag.subject
  | .setTLSBase t _ => aag.objAbs t = aag.subject
  | .readRegisters t _ _ _ => aag.objAbs t = aag.subject
  | .writeRegisters t _ _ _ => aag.objAbs t = aag.subject
  | .copyRegisters d src _ _ _ _ _ => aag.objAbs d = aag.subject ∧ aag.objAbs src = aag.subject ∧ src ≠ d
  | .threadControlCaps target slot fh th cr vr buffer =>
      aag.objAbs target = aag.subject ∧ aag.canRead target ∧ aag.canRead slot.1 ∧ CapsSrc aag target fh ∧ CapsSrc aag target th ∧
        CapsSrc aag target cr ∧ CapsSrc aag target vr ∧ CapsFrameSrc aag target buffer
  | .threadControlSched target slot fh _ _ _ =>
      aag.objAbs target = aag.subject ∧ aag.canRead target ∧
        (match fh with
          | none => True
          | some (_, src) => aag.canRead src.1 ∧ aag.canRead slot.1 ∧ aag.objAbs src.1 = aag.objAbs target)
  | .setFlags _ _ _ => True

/-- The unary precondition of a TCB arm: its static premises and its state precondition. -/
def TcbPreF (aag : PASA L) (K : State DetExt → Prop) (W : State DetExt → Prop) : TcbInvocation → State DetExt → Prop
  | .suspend t => fun s => TcbOkF aag (.suspend t) ∧ SuspStart aag t s
  | .resume t => fun s => TcbOkF aag (.resume t) ∧ RestStart aag t s
  | .notificationControl t n => fun _ => TcbOkF aag (.notificationControl t n)
  | .setTLSBase t v => fun s => TcbOkF aag (.setTLSBase t v) ∧ (∃ x, s.kheap t = some (.tcb x)) ∧ NoSwitch s
  | .readRegisters t false n ar => fun s => TcbOkF aag (.readRegisters t false n ar) ∧ ∃ x, s.kheap t = some (.tcb x)
  | .writeRegisters t false vs ar => fun s => TcbOkF aag (.writeRegisters t false vs ar) ∧ (∃ x, s.kheap t = some (.tcb x)) ∧ NoSwitch s
  | .copyRegisters d src false false tf ti ar => fun s =>
      TcbOkF aag (.copyRegisters d src false false tf ti ar) ∧ (∃ x, s.kheap src = some (.tcb x)) ∧ (∃ x, s.kheap d = some (.tcb x)) ∧ NoSwitch s
  | .threadControlCaps target slot fh th cr vr buffer => fun s =>
      TcbOkF aag (.threadControlCaps target slot fh th cr vr buffer) ∧ CapsPre aag K target slot fh th cr vr buffer s
  | .threadControlSched target slot none mcp prio sc => fun s =>
      TcbOkF aag (.threadControlSched target slot none mcp prio sc) ∧ SchedPre aag target prio sc s
  | .threadControlSched target slot (some (c, src)) mcp prio sc => fun s =>
      TcbOkF aag (.threadControlSched target slot (some (c, src)) mcp prio sc) ∧ FhPre aag K target slot c src prio sc s
  | _ => fun s => W s

/-- `TopCov` with the TCB arms. -/
def TopCov2 (aag : PASA L) : Invocation → Prop
  | .invokeTCB i => TcbCovF i
  | inv => TopCov aag inv

/-- `TopPre` with the TCB arms (`W` for the uncovered TCB invocations). -/
def TopPre2 (aag : PASA L) (K : State DetExt → Prop) (W : Invocation → State DetExt → Prop) (block call canDonate : Bool) : Invocation → State DetExt → Prop
  | .invokeTCB i => TcbPreF aag K (W (.invokeTCB i)) i
  | inv => TopPre aag K W block call canDonate inv

theorem perfArm_mono {aag : PASA L} {l : L} {P Q : State DetExt → Prop} {m : PMonad DetExt (List Data)}
    (hPQ : ∀ s, P s → Q s) (h : PerfArm aag l Q m) : PerfArm aag l P m :=
  fun s t hI hA hs ht => h s t hI hA (hPQ s hs) (hPQ t ht)

theorem perfArm_ok {aag : PASA L} {l : L} {ok : Prop} {P : State DetExt → Prop} {m : PMonad DetExt (List Data)}
    (h : ok → PerfArm aag l P m) : PerfArm aag l (fun s => ok ∧ P s) m :=
  fun s t hI hA hs ht => h hs.1 s t hI hA hs.2 ht.2

/-- **The TCB arms of `performInvocation`**: the covered invocations under `TcbPreF`; the rest under `W`. -/
theorem perf_tcbTop (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (block call canDonate : Bool) (i : TcbInvocation)
    (W : State DetExt → Prop) (hW : ¬ TcbCovF i → PerfArm aag l W (performInvocation block call canDonate (.invokeTCB i))) :
    PerfArm aag l (TcbPreF aag K W i) (performInvocation block call canDonate (.invokeTCB i)) := by
  cases i with
  | suspend t => exact perfArm_ok fun h => perf_tcb_suspend aag l block call canDonate (t := t) h
  | resume t => exact perfArm_ok fun h => perf_tcb_resume aag l block call canDonate (t := t) h
  | notificationControl t n => exact fun s u hI hA hs hu => perf_tcb_ntfn aag l block call canDonate (t := t) hs n s u hI hA trivial trivial
  | setTLSBase t v => exact perfArm_ok fun h => perf_tcb_tls aag l block call canDonate (t := t) v h
  | readRegisters t b n ar =>
    cases b with
    | false => exact perfArm_ok fun h => perf_tcb_read aag l block call canDonate (t := t) n ar h
    | true => exact hW (fun h => h)
  | writeRegisters t b vs ar =>
    cases b with
    | false => exact perfArm_ok fun h => perf_tcb_write aag l block call canDonate (t := t) vs ar h
    | true => exact hW (fun h => h)
  | copyRegisters d src ss rt tf ti ar =>
    cases ss <;> cases rt
    · exact perfArm_ok fun h => perf_tcb_copy aag l block call canDonate (d := d) (src := src) tf ti ar h.1 h.2.1 h.2.2
    all_goals exact hW (fun h => h)
  | threadControlCaps target slot fh th cr vr buffer =>
    exact perfArm_ok fun ⟨hown, hr, hslot, h3, h4, h0, h1, hb⟩ => perf_tcb_caps aag l ctx block call canDonate hown hr hslot h3 h4 h0 h1 hb
  | threadControlSched target slot fh mcp prio sc =>
    cases fh with
    | none => exact perfArm_ok fun ⟨hown, hr, _⟩ => perf_tcb_sched_none aag l block call canDonate hown hr
    | some p =>
      obtain ⟨c, src⟩ := p
      exact perfArm_ok fun ⟨hown, hr, hsrc, hslot, hlab⟩ => perf_tcb_sched_some aag l ctx block call canDonate hown hr hsrc hslot hlab
  | setFlags t c f => exact hW (fun h => h)

/-- **`performInvocation` respects the equivalence**, `ConfInvTop` with `hF` replaced by the concrete context `c : FfCtx` and the TCB arms wired. -/
theorem performInvocation_rr2 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K)
    (W : Invocation → State DetExt → Prop) (block call canDonate : Bool)
    (hW : ∀ inv, ¬ TopCov2 aag inv → PerfArm aag l (W inv) (performInvocation block call canDonate inv)) :
    ∀ inv, PerfArm aag l (TopPre2 aag K W block call canDonate inv) (performInvocation block call canDonate inv) := by
  let W' : Invocation → State DetExt → Prop := fun inv => match inv with | .invokeTCB _ => fun _ => False | inv => W inv
  have hW' : ∀ inv, ¬ TopCov aag inv → PerfArm aag l (W' inv) (performInvocation block call canDonate inv) := by
    intro inv hn
    cases inv with
    | invokeTCB i => exact fun s t _ _ hs => hs.elim
    | _ => exact hW _ hn
  intro inv
  cases inv with
  | invokeTCB i => exact perf_tcbTop aag l ctx block call canDonate i _ (fun h => hW _ h)
  | _ => exact perfArm_mono (by intro s h; first | exact h | (rename_i j; cases j <;> exact h)) (performInvocation_rr aag l ctx (ffArm_of c) W' block call canDonate hW' _)

end

end Fl4ProofsA64.P4
