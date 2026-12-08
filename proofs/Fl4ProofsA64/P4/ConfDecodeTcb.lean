/-
P4 (DESIGN.md §9), confidentiality **C4 decode, TCB invocations** (l4v `decode_tcb_invocation_reads_respects` and its sub-decoders):
`decodeTcbInvocation label args (threadCap t) slot excs` and the sixteen decoders it dispatches to behave identically in two `ReadsEquiv`-related
states (`NdSimE`).

What they read, and why it agrees (`TcbDec`):
* the invoked thread `t` (its `bound notification`, scheduling context, thread state, CSpace / VSpace root slots): readable (`tgt`; the invoked thread cap confers `control`: `heldThread_read`);
* the authorising thread of `SetPriority` / `SetMCPriority` / `SetSchedParams` (a thread cap among the extra caps: held, `control`) and the current thread (`cur`);
* the extra caps' slots (`deriveCap`'s `ensureNoChildren`): owned (`exs`: the extra caps are read from the subject's slots);
* `decodeBindNotification` reads the notification: the cap must carry the read right (checked before the read), which confers `receive` (`heldNtfn_read`);
* `decodeUpdateSc` reads the scheduling context (a held SC cap confers `control`: `heldSc_read`);
* `decodeCvSpace` (and so `SetSpace`, `Configure`) reads `slotCapLongRunningDelete` of the thread's CSpace / VSpace root, which asks **`isFinalCap`**: a scan of every slot, so the answer can depend on other labels' slots. **Named premise `fin`** [S]: finality of a cap held in a readable slot is the same in both states (l4v's `silc_inv`, dropped from `PolicyWfNI`, `ConfPolicy` header: the C4 open obligation, here stated where it is used).

Premises: `exs`, `tgt`, `cur` (owned / held, derivable from `PasRefined` in `ConfDecodeTop`), `fin` [S]. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfDecodeSc

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

structure TcbDec (aag : PASA L) (s s' : State Unit) (t : ObjRef) (excs : List (Cap × CslotPtr)) : Prop where
  exs : ∀ ec ∈ excs, aag.objAbs ec.2.1 = aag.subject ∧ capsOfState s ec.2 = some ec.1
  tgt : aag.canRead t
  cur : aag.canRead s.curThread
  fin : ∀ ptr c, aag.canRead ptr.1 → capsOfState s ptr = some c → (isFinalCap' c s ↔ isFinalCap' c s')

theorem match_thread {c : Cap} {e : SyscallError} {a : ObjRef} {s : State Unit}
    (hm : (Except.ok a, s) ∈ ((ExceptT.run (match c with | .threadCap p => NonDetE.returnOk p | _ => NonDetE.throwError e :
      SEMonad Unit ObjRef)) s).1) : c = .threadCap a := by
  cases c <;> first
    | (have h := throwE_mem hm; simp at h)
    | (have h := returnOkE_mem hm
       have h2 := Except.ok.inj (Prod.mk.inj h).1
       subst h2; rfl)

theorem checkPrio_sim (aag : PASA L) (l : L) {s s' : State Unit} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (newPrio : Data) {auth : ObjRef} (hauth : aag.canRead auth) : NdSimE (checkPrio newPrio auth : SEMonad Unit Unit) s s' := by
  unfold checkPrio
  refine NdSimE.bind (NdSimE.liftE (threadGet_sim (kheap_eq_of_obs hI hA (Or.inl hauth)))) (fun _ _ => ?_)
  nd_fin

end

end Fl4ProofsA64.P4
