/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2e decode, TCB invocations (1/2)** (port of AArch64 `ConfDecodeTcb`): register access,
priority and IPC buffer decoders. `TcbDec`: the extra caps held in subject slots, the invoked thread and the current thread readable, and
[S] `FinalAgree` (used in part 2 by the decoders that ask `slotCapLongRunningDelete`, a scan of every slot). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfDecodeScX
import Fl4Proofs.P4.ConfDecodeCnUtX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

structure TcbDec (aag : PASX L) (s s' : State DetExt) (t : ObjRef) (excs : List (Cap × CslotPtr)) : Prop where
  exs : ∀ ec ∈ excs, aag.objAbs ec.2.1 = aag.subject ∧ capsOfState s ec.2 = some ec.1
  tgt : aag.canRead t
  cur : aag.canRead s.curThread
  fin : FinalAgree aag s s'

theorem match_thread {c : Cap} {e : SyscallError} {a : ObjRef} {s : State DetExt}
    (hm : (Except.ok a, s) ∈ ((ExceptT.run (match c with | .threadCap p => NonDetE.returnOk p | _ => NonDetE.throwError e :
      SEMonad DetExt ObjRef)) s).1) : c = .threadCap a := by
  cases c <;> first
    | (have h := throwE_mem hm; simp at h)
    | (have h := returnOkE_mem hm
       have h2 := Except.ok.inj (Prod.mk.inj h).1
       subst h2; rfl)

theorem checkPrio_sim (aag : PASX L) (l : L) {s s' : State DetExt} (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    (newPrio : Data) {auth : ObjRef} (hauth : aag.canRead auth) : NdSimE (checkPrio newPrio auth : SEMonad DetExt Unit) s s' := by
  unfold checkPrio
  refine NdSimE.bind (NdSimE.liftE (threadGet_sim (xcl_kheap hI hA (Or.inl hauth)))) (fun _ _ => ?_)
  exact NdSimE.whenE fun _ => NdSimE.throwError _ s s'


variable {aag : PASX L} {l : L} {s s' : State DetExt} {t : ObjRef} {excs : List (Cap × CslotPtr)}

theorem decodeReadRegisters_sim (hI : ReadsEquivX aag s s') (data : List Data) :
    NdSimE (decodeReadRegisters data (.threadCap t) : SEMonad DetExt TcbInvocation) s s' := by
  unfold decodeReadRegisters
  rcases data with _ | ⟨f, _ | ⟨n, rest⟩⟩ <;> try exact NdSimE.throwError _ s s'
  refine NdSimE.bind (rangeCheck_sim _ _ _) (fun _ _ => ?_)
  xnd_ret
  refine NdSimE.bind (NdSimE.liftE (xdb_gets hI.curThread)) (fun _ _ => ?_)
  xnd_when
  exact NdSimE.returnOk _ s s'

theorem decodeWriteRegisters_sim (hI : ReadsEquivX aag s s') (data : List Data) :
    NdSimE (decodeWriteRegisters data (.threadCap t) : SEMonad DetExt TcbInvocation) s s' := by
  unfold decodeWriteRegisters
  rcases data with _ | ⟨f, _ | ⟨n, rest⟩⟩ <;> try exact NdSimE.throwError _ s s'
  xnd_when
  xnd_ret
  refine NdSimE.bind (NdSimE.liftE (xdb_gets hI.curThread)) (fun _ _ => ?_)
  xnd_when
  exact NdSimE.returnOk _ s s'

theorem decodeCopyRegisters_sim (data : List Data) (extraCaps : List Cap) :
    NdSimE (decodeCopyRegisters data (.threadCap t) extraCaps : SEMonad DetExt TcbInvocation) s s' := by
  unfold decodeCopyRegisters
  rcases data with _ | ⟨f, rest⟩
  · exact NdSimE.throwError _ s s'
  · xnd_ret; xnd_ret; xnd_ret; xnd_ret
    xnd_when
    refine NdSimE.bind ?_ (fun _ _ => ?_)
    · split <;> xnd_fin
    · xnd_ret
      exact NdSimE.returnOk _ s s'

theorem decodeSetPriority_sim (hp : PasRefined aag s) (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    (hr : TcbDec aag s s' t excs) (args : List Data) (slot : CslotPtr) :
    NdSimE (decodeSetPriority args (.threadCap t) slot excs : SEMonad DetExt TcbInvocation) s s' := by
  unfold decodeSetPriority
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm => ?_)
  have hl := (whenE_throw_ok hm).1
  xnd_ret
  have hex := hr.exs _ (the_getElem_mem excs 0 (by omega))
  dsimp only
  generalize (the excs[0]? : Cap × CslotPtr) = ec at hex ⊢
  obtain ⟨c0, sl0⟩ := ec
  dsimp only at hex ⊢
  cases c0
  case threadCap p =>
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun a ha => ?_)
    obtain rfl := Except.ok.inj (Prod.mk.inj (returnOkE_mem ha)).1
    refine NdSimE.bind (checkPrio_sim aag l hI hA _ (heldThread_read hp hex.1 hex.2)) (fun _ _ => ?_)
    exact NdSimE.returnOk _ s s'
  all_goals exact NdSimE.bind (NdSimE.throwError _ s s') (fun _ ha => by have := throwE_mem ha; simp at this)

theorem decodeSetMcpriority_sim (hp : PasRefined aag s) (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    (hr : TcbDec aag s s' t excs) (args : List Data) (slot : CslotPtr) :
    NdSimE (decodeSetMcpriority args (.threadCap t) slot excs : SEMonad DetExt TcbInvocation) s s' := by
  unfold decodeSetMcpriority
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm => ?_)
  have hl := (whenE_throw_ok hm).1
  xnd_ret
  have hex := hr.exs _ (the_getElem_mem excs 0 (by omega))
  dsimp only
  generalize (the excs[0]? : Cap × CslotPtr) = ec at hex ⊢
  obtain ⟨c0, sl0⟩ := ec
  dsimp only at hex ⊢
  cases c0
  case threadCap p =>
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun a ha => ?_)
    obtain rfl := Except.ok.inj (Prod.mk.inj (returnOkE_mem ha)).1
    refine NdSimE.bind (checkPrio_sim aag l hI hA _ (heldThread_read hp hex.1 hex.2)) (fun _ _ => ?_)
    exact NdSimE.returnOk _ s s'
  all_goals exact NdSimE.bind (NdSimE.throwError _ s s') (fun _ ha => by have := throwE_mem ha; simp at this)

theorem checkValidIpcBuffer_sim (v : VSpaceRef) (c : Cap) : NdSimE (checkValidIpcBuffer v c : SEMonad DetExt Unit) s s' := by
  unfold checkValidIpcBuffer
  split <;> first
    | exact NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => NdSimE.returnOk _ s s')
    | exact NdSimE.throwError _ s s'

theorem xdt_liftM {S α β : Type} {m : NonDet S α} {s s' : S} (f : α → β) (h : NdSim m s s') : NdSim (NonDet.liftM f m) s s' := by
  unfold NonDet.liftM
  exact NdSim.bind h (fun _ _ => NdSim.pure _ s s')

theorem checkHandlerEp_sim (pos : Nat) (h : Cap × CslotPtr) : NdSimE (checkHandlerEp pos h : SEMonad DetExt (Cap × CslotPtr)) s s' := by
  unfold checkHandlerEp
  refine NdSimE.bind (NdSimE.unlessE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  exact NdSimE.returnOk _ s s'

theorem TcbDec.sub {ex' : List (Cap × CslotPtr)} (hr : TcbDec aag s s' t excs) (h : ∀ x ∈ ex', x ∈ excs) : TcbDec aag s s' t ex' :=
  { hr with exs := fun ec hec => hr.exs ec (h ec hec) }

theorem decodeSetIpcBuffer_sim (hp : PasRefined aag s) (hp' : PasRefined aag s') (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    (hr : TcbDec aag s s' t excs) (args : List Data) (slot : CslotPtr) :
    NdSimE (decodeSetIpcBuffer args (.threadCap t) slot excs : SEMonad DetExt TcbInvocation) s s' := by
  unfold decodeSetIpcBuffer
  xnd_when
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm => ?_)
  have hl := (whenE_throw_ok hm).1
  xnd_ret
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun r hr0 => ?_)
  obtain rfl := Except.ok.inj (Prod.mk.inj (returnOkE_mem hr0)).1
  have hex := hr.exs _ (the_getElem_mem excs 0 (by omega))
  generalize (the excs[0]? : Cap × CslotPtr) = b at hex ⊢
  obtain ⟨bcap, bslot⟩ := b
  dsimp only
  refine NdSimE.bind ?_ (fun _ _ => ?_)
  · refine NdSimE.ite (fun _ => NdSimE.returnOk _ s s') (fun _ => ?_)
    refine NdSimE.bind (deriveCap_sim aag hp hp' hI hex.1 bcap) (fun _ _ => ?_)
    refine NdSimE.bind (checkValidIpcBuffer_sim _ _) (fun _ _ => ?_)
    exact NdSimE.returnOk _ s s'
  · exact NdSimE.returnOk _ s s'

end

end Fl4Proofs.P4
