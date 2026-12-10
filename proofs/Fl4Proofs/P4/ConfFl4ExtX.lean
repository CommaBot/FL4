/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the deterministic FL4 extension arms**: `X64PML4Flush`, set / unset breakpoint,
`writeFpu` (frame to FPU image, not modelled) and `setTimer` (changes only the reprogram flag, which no equivalence observes).
Premises: **[P]** `X86HwP` (the flush); **[S]** the flushed ASID is the subject's, the caller is readable, and `setBreakpoint` only
without an IPC buffer (its fifth argument would be read from memory). **Excluded** (their results are nondeterministic in the spec):
`getBreakpoint`, `configureSingleStepping`, `readFpu`, `testAndClearAccessed`, the TDX calls, FL4's `setFlags`. No [J]/[W].
-/
import Fl4Spec.Ext.Invocation
import Fl4Proofs.P4.ConfDecodeVsX
import Fl4Proofs.P4.ConfDecodeScX
import Fl4Proofs.P4.ConfVsUnmapBX
import Fl4Proofs.P4.ConfIpcXferX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- **`decodePml4Flush`** of a PML4 cap whose ASID is the subject's. -/
theorem decodePml4Flush_sim (aag : PASX L) (l : L) {s t : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (p : ObjRef) (m : Option Asid) (ha : ∀ a, m = some a → aag.asidAbs a = aag.subject) :
    NdSimE (decodePml4Flush (.pml4Cap p m) : SEMonad DetExt Fl4Pml4Invocation) s t := by
  unfold decodePml4Flush
  cases m with
  | none => exact NdSimE.throwError _ s t
  | some a =>
    refine NdSimE.bind (xda_lef false (findVspaceForAsid_sim aag hp hI hA (ha a rfl))) (fun _ _ => ?_)
    exact NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s t) (fun _ _ => NdSimE.returnOk _ s t)

/-- **`performPml4Flush`**. -/
theorem performPml4Flush_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (i : Fl4Pml4Invocation) : ERun aag l (performPml4Flush i : SMonad DetExt Unit) s t := by
  cases i with
  | flush p a => exact flushAll_rr hI hA p a

/-- A message register of a readable caller that is read from the registers, or is past them with no buffer. -/
theorem xflx_arg {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hc : aag.canRead s.curThread) (buf : Option ObjRef) (i : Nat) (hb : buf = none ∨ i < msg_registers.length) :
    NdSimE (fl4Arg buf i : SEMonad DetExt Data) s t := by
  unfold fl4Arg
  refine NdSimE.bind (NdSimE.liftE (xdb_gets hI.curThread)) (fun c hm => NdSimE.liftE ?_)
  have ec : c = s.curThread := by
    obtain ⟨c', s', h, e⟩ := liftE_mem hm
    have h' : (c', s') = (s.curThread, s) := h
    exact (Except.ok.inj (Prod.mk.inj e).1).trans (Prod.mk.inj h').1
  have hk : s.kheap c = t.kheap c := by rw [ec]; exact xix_kheap_eq hI hA (Or.inl hc)
  unfold fl4GetMr
  refine NdSim.bind (threadGet_sim hk) (fun ctx _ => ?_)
  split_ifs with h
  · exact NdSim.pure _ s t
  · rcases hb with rfl | h'
    · exact NdSim.pure _ s t
    · exact absurd h' h

/-- **The breakpoint decoders.** -/
theorem decodeFl4UnsetBreakpoint_sim {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hc : aag.canRead s.curThread) (buf : Option ObjRef) (tp : ObjRef) :
    NdSimE (decodeFl4UnsetBreakpoint buf tp : SEMonad DetExt Fl4TcbInvocation) s t := by
  unfold decodeFl4UnsetBreakpoint fl4CheckBpNum
  refine NdSimE.bind (xflx_arg hI hA hc buf 0 (Or.inr (by decide))) (fun _ _ => ?_)
  exact NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s t) (fun _ _ => NdSimE.returnOk _ s t)

theorem decodeFl4SetBreakpoint_sim {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hc : aag.canRead s.curThread) (tp : ObjRef) :
    NdSimE (decodeFl4SetBreakpoint none tp : SEMonad DetExt Fl4TcbInvocation) s t := by
  unfold decodeFl4SetBreakpoint fl4CheckBpNum
  have arg : ∀ i, NdSimE (fl4Arg none i : SEMonad DetExt Data) s t := fun i => xflx_arg hI hA hc none i (Or.inl rfl)
  refine NdSimE.bind (arg 0) (fun _ _ => NdSimE.bind (arg 1) (fun _ _ => NdSimE.bind (arg 2) (fun _ _ =>
    NdSimE.bind (arg 3) (fun _ _ => NdSimE.bind (arg 4) (fun _ _ => ?_)))))
  repeat' (first
    | exact NdSimE.returnOk _ s t
    | exact NdSimE.throwError _ s t
    | (refine NdSimE.bind ?_ (fun _ _ => ?_))
    | (refine NdSimE.whenE (fun _ => ?_))
    | (refine NdSimE.ite (fun _ => ?_) (fun _ => ?_)))

/-- **`writeFpu` and `setTimer` decode** from the message and the extra caps alone. -/
theorem decodeFl4FpuTransfer_sim {s t : State DetExt} (toFrame : Bool) (args : List Data) (tp : ObjRef)
    (ex : List (Cap × CslotPtr)) : NdSimE (decodeFl4FpuTransfer toFrame args tp ex : SEMonad DetExt Fl4TcbInvocation) s t := by
  unfold decodeFl4FpuTransfer
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s t) (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s t) (fun _ _ => ?_)
  split
  · refine NdSimE.ite (fun _ => NdSimE.throwError _ s t) (fun _ => ?_)
    exact NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s t) (fun _ _ => NdSimE.returnOk _ s t)
  · exact NdSimE.throwError _ s t

theorem decodeFl4SetTimer_sim {s t : State DetExt} (args : List Data) (tp : ObjRef) :
    NdSimE (decodeFl4SetTimer args tp : SEMonad DetExt Fl4TcbInvocation) s t := by
  unfold decodeFl4SetTimer
  exact NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s t) (fun _ _ => NdSimE.returnOk _ s t)

/-- The invocations this file covers that change no observed state. -/
def XflxQuiet : Fl4TcbInvocation → Prop
  | .setBreakpoint .. => True
  | .unsetBreakpoint .. => True
  | .fpuTransfer _ toFrame _ => toFrame = false
  | .setTimer .. => True
  | _ => False

/-- **Their perform.** -/
theorem invokeFl4Tcb_quiet_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (i : Fl4TcbInvocation) (h : XflxQuiet i) :
    ERun aag l (invokeFl4Tcb i : PMonad DetExt (List Data)) s t := by
  have ret : ERun aag l (NonDetE.returnOk [] : PMonad DetExt (List Data)) s t := fun x hx y hy => by
    rw [returnOkE_mem hx, returnOkE_mem hy]; exact ⟨rfl, hI, hA⟩
  cases i with
  | setBreakpoint => exact ret
  | unsetBreakpoint => exact ret
  | fpuTransfer tp toFrame frame =>
    subst h
    exact ret
  | setTimer tp d b =>
    intro x hx y hy
    unfold invokeFl4Tcb at hx hy
    obtain ⟨a, sa, ha, rfl⟩ := liftE_mem hx
    obtain ⟨c, tc, hc, rfl⟩ := liftE_mem hy
    have run : ∀ (σ : State DetExt) (w : List Data) (σ' : State DetExt),
        (w, σ') ∈ ((do
          let b ← NonDet.select (Set.univ : Set Bool)
          NonDet.modify fun σ => { σ with reprogramTimer := σ.reprogramTimer || b }
          return [] : SMonad DetExt (List Data)) σ).1 → w = [] ∧ ∃ v, σ' = { σ with reprogramTimer := v } := by
      intro σ w σ' hm
      obtain ⟨⟨v, s1⟩, h1, h2⟩ := bind_mem hm
      obtain ⟨-, e1⟩ := h1
      obtain ⟨⟨u, s2⟩, h3, h4⟩ := bind_mem h2
      obtain ⟨-, e3⟩ := Prod.mk.inj (show (u, s2) = ((), { s1 with reprogramTimer := s1.reprogramTimer || v }) from h3)
      obtain ⟨ew, es⟩ := Prod.mk.inj (pure_mem h4)
      exact ⟨ew, _, by rw [es, e3, show s1 = σ from e1]⟩
    obtain ⟨ea, v, esa⟩ := run s a sa ha
    obtain ⟨ec, w, etc⟩ := run t c tc hc
    refine ⟨show (Except.ok a : Except Unit (List Data)) = Except.ok c by rw [ea, ec], ?_⟩
    change ReadsEquivX aag sa tc ∧ AffectsEquivX aag l sa tc
    rw [esa, etc]
    exact ⟨{ hI with states := fun d hd => { hI.states d hd with } }, fun hl => { hA hl with }⟩
  | _ => exact h.elim

end

end Fl4Proofs.P4
