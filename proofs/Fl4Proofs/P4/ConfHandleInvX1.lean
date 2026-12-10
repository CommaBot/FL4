/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: `handleInvocation`, the state writes and the three arms** (A64 `ConfHandleInv`):
`setThreadState thread .restart`, the last step (`getThreadState`; on `restart`, the reply and back to `running`), the fault arm and the
error arm. Premises: [S] `TailOkX` (the calling thread has a TCB with a readable scheduling context; if it is still `restart` and replies,
it has no IPC buffer); [S] `FaultArmPreX` (a blocking fault has the shape of `xfw_handleFault_rr`: a handler already waiting); [S]
`RfkPreX` (an error reply to a thread without an IPC buffer). No [J]/[P]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfSyscallFrontX
import Fl4Proofs.P4.ConfInvScYieldX2
import Fl4Proofs.P4.ConfTopBudgetX3
import Fl4Proofs.P4.ConfIpcFaultX3

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- [S] What the writes of `handleInvocation` need of the calling thread in one state. -/
def TailOkX (aag : PASX L) (calling : Bool) (thread : ObjRef) (σ : State DetExt) : Prop :=
  ∃ x, σ.kheap thread = some (.tcb x) ∧ (∀ sc, x.tcbSchedContext = some sc → aag.canRead sc) ∧
    (x.tcbState = .restart → calling = true → x.tcbIpcframe = .nullCap)

theorem restart_rrX {aag : PASX L} {l : L} {calling : Bool} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {thread : ObjRef} (hr : aag.canRead thread) (hs : TailOkX aag calling thread s) :
    ERun aag l (setThreadState thread .restart : SMonad DetExt Unit) s t := fun x hx y hy => by
  obtain ⟨xs, hk, hsc, -⟩ := hs
  exact ⟨rfl, setThreadState_rrbX aag l hI hA hr hk hsc .restart hx hy⟩

/-- The last step of `handleInvocation`. -/
def hiTailX (thread : ObjRef) (calling : Bool) (reply : List Data) : SMonad DetExt Unit := do
  let state ← getThreadState thread
  match state with
  | .restart => do
    NonDet.when calling <|
      replyFromKernel thread (0, reply)
    setThreadState thread .running
  | _ => return ()

theorem tail_rrX {aag : PASX L} {l : L} {calling : Bool} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {thread : ObjRef} (hr : aag.canRead thread) (hs : TailOkX aag calling thread s) (reply : List Data) :
    ERun aag l (hiTailX thread calling reply) s t := fun a ha b hb => by
  obtain ⟨x, hk, hsc, hbuf⟩ := hs
  have hk' : t.kheap thread = some (.tcb x) := by rw [← kheap_obsX hI hA (Or.inl hr)]; exact hk
  refine ⟨rfl, ?_⟩
  unfold hiTailX at ha hb
  rw [nd_bind_one (show (getThreadState thread : SMonad DetExt ThreadState) s = ({(x.tcbState, s)}, False) from threadGet_eq _ hk)] at ha
  rw [nd_bind_one (show (getThreadState thread : SMonad DetExt ThreadState) t = ({(x.tcbState, t)}, False) from threadGet_eq _ hk')] at hb
  by_cases hst : x.tcbState = .restart
  swap
  · have idle : ∀ (σ : State DetExt) (z : Unit × State DetExt), z ∈ ((match x.tcbState with
        | .restart => do
          NonDet.when calling <| replyFromKernel thread (0, reply)
          setThreadState thread .running
        | _ => pure () : SMonad DetExt Unit) σ).1 → z.2 = σ := fun σ z hz => by
      revert hz hst
      cases x.tcbState <;> intro hst hz <;> first | exact absurd rfl hst | (rw [Set.mem_singleton_iff.mp hz])
    rw [idle s a ha, idle t b hb]; exact ⟨hI, hA⟩
  rw [hst] at ha hb
  dsimp only at ha hb
  unfold NonDet.when at ha hb
  cases hc : calling with
  | false =>
    rw [hc, if_neg (by simp), nd_bind_one (show (NonDet.pure () : SMonad DetExt Unit) s = ({((), s)}, False) from rfl)] at ha
    rw [hc, if_neg (by simp), nd_bind_one (show (NonDet.pure () : SMonad DetExt Unit) t = ({((), t)}, False) from rfl)] at hb
    exact setThreadState_rrbX aag l hI hA hr hk hsc .running ha hb
  | true =>
    have nb := hbuf hst hc
    rw [hc, if_pos rfl, nd_bind_one (replyFromKernel_eqX hk nb 0 reply)] at ha
    rw [hc, if_pos rfl, nd_bind_one (replyFromKernel_eqX hk' nb 0 reply)] at hb
    have e := rfkSX_equiv hI hA thread x 0 reply
    have k3 : (rfkSX s thread x 0 reply).kheap thread = some (.tcb (rfkT3 x 0 reply)) := by simp [rfkSX]
    exact setThreadState_rrbX aag l e.1 e.2 hr k3 (fun sc h => hsc sc h) .running ha hb

/-- [S] A fault of a blocking call is delivered to a handler already waiting. -/
def FaultArmPreX (aag : PASX L) (blocking : Bool) (thread : ObjRef) (f : Fault) (s t : State DetExt) : Prop :=
  blocking = true → ∃ e d r b R, aag.canRead e ∧ XfwHead thread e d r b R f s ∧ XfwHead thread e d r b R f t

theorem faultArm_rrX {aag : PASX L} {l : L} {blocking : Bool} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {thread : ObjRef} (hr : aag.canRead thread) (f : Fault) (h : FaultArmPreX aag blocking thread f s t) :
    ERun aag l (NonDet.when blocking (handleFault thread f) : SMonad DetExt Unit) s t := fun a ha b hb => by
  refine ⟨rfl, ?_⟩
  unfold NonDet.when at ha hb
  cases hc : blocking with
  | false =>
    rw [hc, if_neg (by simp)] at ha hb
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]; exact ⟨hI, hA⟩
  | true =>
    rw [hc, if_pos rfl] at ha hb
    obtain ⟨e, d, r, bg, R, he, h1, h2⟩ := h hc
    exact (xfw_handleFault_rr aag l thread e d r bg R f hr he s t hI hA h1 h2 a ha b hb).2

theorem errArm_rrX {aag : PASX L} {l : L} {calling : Bool} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {thread : ObjRef} (hr : aag.canRead thread) (err : SyscallError)
    (hs : calling = true → RfkPreX thread s ∧ RfkPreX thread t) :
    ERun aag l (NonDet.when calling (replyFromKernel thread (msgFromSyscallError err)) : SMonad DetExt Unit) s t := fun a ha b hb => by
  refine ⟨rfl, ?_⟩
  unfold NonDet.when at ha hb
  cases hc : calling with
  | false =>
    rw [hc, if_neg (by simp)] at ha hb
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]; exact ⟨hI, hA⟩
  | true =>
    rw [hc, if_pos rfl] at ha hb
    obtain ⟨h1, h2⟩ := hs hc
    exact replyFromKernel_rr aag l hr (msgFromSyscallError err).1 (msgFromSyscallError err).2 hI hA h1 h2 ha hb

end

end Fl4Proofs.P4
