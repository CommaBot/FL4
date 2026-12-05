/-
P3 (aarch64, A64-P3 Stage 3, D8 step 3): **spec frames of the MCS invocations**: `SPresInst` instances for the
scheduling-context invocation bodies (`invokeSchedContext`, bind / unbind / yield-to / consumed) and the SchedControl
configure body. No premise.
-/
import Fl4ProofsA64.P3.SpecFrameSchedA
import Fl4ProofsA64.P3.SpecFrameIpcA
import Fl4ProofsA64.P3.Stage3IpcFootA
import Fl4ProofsA64.P3.ScConsumeMsgA
import Fl4ProofsA64.P3.ScDonA
import Fl4ProofsA64.P3.Stage3PartialA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec
noncomputable section

instance (p : ObjRef) : SPresInst (maybeAddEmptyTail (Z := Unit) p) := ⟨by unfold maybeAddEmptyTail; spres⟩
instance (p : ObjRef) (n : Nat) (b pr : Ticks) : SPresInst (refillNew (Z := Unit) p n b pr) :=
  ⟨by unfold refillNew; spres⟩
instance (p : ObjRef) (a b : Ticks) (n : Nat) : SPresInst (refillUpdate (Z := Unit) p a b n) :=
  ⟨by unfold refillUpdate; spres⟩
instance (p t : ObjRef) : SPresInst (schedContextBindTcb (Z := Unit) p t) := ⟨by unfold schedContextBindTcb; spres⟩
instance (p n : ObjRef) : SPresInst (schedContextBindNtfn (Z := Unit) p n) := ⟨by unfold schedContextBindNtfn; spres⟩
instance (p : ObjRef) : SPresInst (schedContextUnbindNtfn (Z := Unit) p) := ⟨by unfold schedContextUnbindNtfn; spres⟩
instance (p : ObjRef) : SPresInst (schedContextUnbindReply (Z := Unit) p) := ⟨by unfold schedContextUnbindReply; spres⟩
instance (p : ObjRef) : SPresInst (schedContextUnbindTcb (Z := Unit) p) := ⟨by unfold schedContextUnbindTcb; spres⟩
instance (p : ObjRef) : SPresInst (schedContextUnbindAllTcbs (Z := Unit) p) :=
  ⟨by unfold schedContextUnbindAllTcbs; spres⟩
instance (p : ObjRef) : SPresInst (returnConsumed (Z := Unit) p) := ⟨by unfold returnConsumed; spres⟩
instance (p : ObjRef) : SPresInst (schedContextUpdateConsumed (Z := Unit) p) :=
  ⟨by unfold schedContextUpdateConsumed; spres⟩
instance (p t : ObjRef) : SPresInst (setConsumed (Z := Unit) p t) := ⟨by unfold setConsumed; spres⟩
instance (p : ObjRef) : SPresInst (completeYieldTo (Z := Unit) p) := ⟨by unfold completeYieldTo; spres⟩
instance (p : ObjRef) : SPresInst (schedContextYieldTo (Z := Unit) p) := ⟨by unfold schedContextYieldTo; spres⟩
instance (p : ObjRef) : SPresInst (fl4SchedContextResume (Z := Unit) p) :=
  ⟨by unfold fl4SchedContextResume; spres⟩

theorem invokeSchedContext_presA (iv : SchedContextInvocation) : SPresA (invokeSchedContext (Z := Unit) iv) := by
  unfold invokeSchedContext
  cases iv with
  | invokeSchedContextConsumed p => exact (inferInstance : SPresInst (returnConsumed (Z := Unit) p)).pres
  | invokeSchedContextBind p cap => cases cap <;> first | (spres) | exact PresR.fail
  | invokeSchedContextUnbindObject p cap => cases cap <;> first | (spres) | exact PresR.fail
  | invokeSchedContextUnbind p => spres
  | invokeSchedContextYieldTo p => exact (inferInstance : SPresInst (schedContextYieldTo (Z := Unit) p)).pres

theorem invokeFl4SchedControlConfigureFlags_presA (iv : SchedControlInvocation) :
    SPresA (invokeFl4SchedControlConfigureFlags (Z := Unit) iv) := by
  unfold invokeFl4SchedControlConfigureFlags
  cases iv; spres


/-! ## The concrete words of the MCS invocation footprints are Stage-3 write-set words -/

section conc
open fl4_core_a64 Fl4ProofsA64.P1
local notation "wa" => core.num.U64.wrapping_add
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem stA_stepNA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {σ : State Unit} {s : S}
    (hP : TcbPlaced Z.T) {t : U64} (ht : t ∈ Z.T) : SchedStepNWA (st := st) N E Rp Z m σ s (stA t) :=
  Or.inl (Or.inr (Fl4ProofsA64.P3.Endp.tcbStepWA_of_off hP ht 3328 (by omega) (by omega) (by omega) (by omega)
    (Fl4ProofsA64.P3.Endp.val_st (hP t ht))))

theorem tcbWord_stepNA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {σ : State Unit} {s : S}
    (hP : TcbPlaced Z.T) {t : U64} (ht : t ∈ Z.T) (K : U64) (hK : K.val < 4096) (h1 : 224 ≤ K.val)
    (h3 : K.val ≠ 3664) (h4 : K.val ≠ 3672) : SchedStepNWA (st := st) N E Rp Z m σ s (wa t K) :=
  Or.inl (Or.inr (Fl4ProofsA64.P3.Endp.tcbStepWA_of_off hP ht K.val h1 hK h3 h4
    (by have := (hP t ht).fits; rw [wa_valm]; omega)))

theorem yieldA_stepNA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {σ : State Unit} {s : S}
    (hP : TcbPlaced Z.T) {t : U64} (ht : t ∈ Z.T) : SchedStepNWA (st := st) N E Rp Z m σ s (yieldA t) :=
  tcbWord_stepNA hP ht 3472#u64 (by decide) (by decide) (by decide) (by decide)

theorem consumedRegs_stepNA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {σ : State Unit} {s : S}
    (hP : TcbPlaced Z.T) {t : U64} (ht : t ∈ Z.T) {b : U64} (h : ScConsumedRegsA t b) :
    SchedStepNWA (st := st) N E Rp Z m σ s b := by
  rcases h with rfl | rfl | rfl <;> exact tcbWord_stepNA hP ht _ (by decide) (by decide) (by decide) (by decide)

theorem nScSc_stepNA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {σ : State Unit} {s : S}
    {n : U64} (hn : n ∈ N) (hfit : n.val + 64 ≤ 2 ^ 64) : SchedStepNWA (st := st) N E Rp Z m σ s (nScSc n) := by
  refine Or.inr (Or.inl ⟨n, hn, ?_, ?_⟩) <;> unfold nScSc <;> rw [wa_valm] <;>
    (have : (layout.ntfn.SC).val = 32 := by unfold layout.ntfn.SC; rfl) <;> omega

theorem rNextA_stepNA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {σ : State Unit} {s : S}
    {r : U64} (hr : r ∈ Rp) (hfit : r.val + 32 ≤ 2 ^ 64) : SchedStepNWA (st := st) N E Rp Z m σ s (rNextA r) := by
  refine Or.inr (Or.inr (Or.inr ⟨r, hr, ?_, ?_⟩)) <;> unfold rNextA <;> rw [wa_valm] <;>
    (have : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl) <;> omega

end conc

/-! ## Spec frames of the label bodies, and the `PartFrA` packaging -/

theorem frame_of_runA {α : Type} {m : SMonad Unit α} (hm : SPresA m) {σ σ' : State Unit} {a : α}
    (h : m σ = ({(a, σ')}, False)) : SchedFrameA σ σ' :=
  hm σ (a, σ') (by rw [h]; exact rfl)

/-- Restart then an SC invocation (bind / unbind-object / unbind / ntfn variants; the result data is arbitrary). -/
theorem mcs_restart_invoke_frameA {iv : SchedContextInvocation} {ct : ObjRef} {σ σ1 σ' : State Unit} {d : List Data}
    (hR : setThreadState (Z := Unit) ct .restart σ = ({((), σ1)}, False))
    (hI : invokeSchedContext (Z := Unit) iv σ1 = ({(d, σ')}, False)) : SchedFrameA σ σ' :=
  PreO.trans (frame_of_runA (inferInstance : SPresInst (setThreadState (Z := Unit) ct .restart)).pres hR)
    (frame_of_runA (invokeSchedContext_presA iv) hI)

/-- Restart, `schedContextYieldTo` and the optional reply / running tail of YieldTo. -/
theorem mcs_yield_frameA {sc ct : ObjRef} {call : Bool} {σ σ0 σ1 σ' : State Unit} {data : List Data}
    (hR : setThreadState (Z := Unit) ct .restart σ = ({((), σ0)}, False))
    (hI : invokeSchedContext (Z := Unit) (.invokeSchedContextYieldTo sc) σ0 = ({(data, σ1)}, False))
    (hT : (data = [] ∧ σ' = σ1) ∨ ∃ tm, data = wordsFromTime tm ∧
      (do NonDet.when (call = true) (replyFromKernel ct (0, data))
          setThreadState ct .running : SMonad Unit Unit) σ1 = ({((), σ')}, False)) :
    SchedFrameA σ σ' := by
  have h01 := mcs_restart_invoke_frameA hR hI
  rcases hT with ⟨-, rfl⟩ | ⟨tm, rfl, h⟩
  · exact h01
  · refine PreO.trans h01 (frame_of_runA ?_ h)
    spres

theorem mcs_cfg_frameA {iv : SchedControlInvocation} {ct : ObjRef} {σ σ1 τ : State Unit}
    (hR : setThreadState (Z := Unit) ct .restart σ = ({((), σ1)}, False))
    (hI : invokeFl4SchedControlConfigureFlags (Z := Unit) iv σ1 = ({((), τ)}, False)) : SchedFrameA σ τ :=
  PreO.trans (frame_of_runA (inferInstance : SPresInst (setThreadState (Z := Unit) ct .restart)).pres hR)
    (frame_of_runA (invokeFl4SchedControlConfigureFlags_presA iv) hI)

section pkg
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The `PartFrA` package of an MCS label**: the label's extra written words `X` are Stage-3 write-set words. -/
theorem mcs_partA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {s s' : S} {σ σ' : State Unit}
    {X : U64 → Prop} (hX : ∀ b, X b → SchedStepNWA (st := st) N E Rp Z m σ s b)
    (w : WritesIn st s s' (fun b => MWrA (st := st) Z m σ s b ∨ X b)) (F : SchedFrameA σ σ') :
    PartFrA (st := st) N E Rp Z m s s' σ σ' :=
  ⟨w.mono fun b hb => hb.elim (fun h => Or.inl (Or.inl h)) (hX b), F⟩

end pkg

end
end Fl4ProofsA64.P3.Sched
