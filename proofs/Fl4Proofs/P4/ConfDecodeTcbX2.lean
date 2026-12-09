/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2e decode, TCB invocations (2/2)** (l4v `decode_tcb_invocation_reads_respects`):
`SetSpace` / `Configure`, notification binding, scheduling parameters and the dispatch. [S] `FinalAgree` (in `TcbDec`): finality of a cap
held in a readable slot is the same in both runs. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfDecodeTcbX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

variable {aag : PASX L} {l : L} {s s' : State DetExt} {t : ObjRef} {excs : List (Cap × CslotPtr)}

theorem slotCapLongRunningDelete_sim (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s') {slot : CslotPtr} (hread : aag.canRead slot.1)
    (hfin : ∀ c, capsOfState s slot = some c → (isFinalCap' c s ↔ isFinalCap' c s')) :
    NdSim (slotCapLongRunningDelete slot : SMonad DetExt Bool) s s' := by
  unfold slotCapLongRunningDelete
  refine NdSim.bind (NdSim.ofGetCap slot (xcl_kheap hI hA (Or.inl hread))) (fun cap hc => ?_)
  have hcs := (getCap_memC hc).1
  cases cap <;> first
    | exact NdSim.pure _ s s'
    | exact NdSim.bind (xdb_gets (f := fun st : State DetExt => decide (isFinalCap' _ st))
        ((decide_eq_decide).mpr (hfin _ hcs))) (fun _ _ => NdSim.pure _ s s')

theorem decodeCvSpace_sim (hp : PasRefined aag s) (hp' : PasRefined aag s') (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    (hr : TcbDec aag s s' t excs) (args : List Data) (slot : CslotPtr) :
    NdSimE (decodeCvSpace args (.threadCap t) slot excs : SEMonad DetExt TcbInvocation) s s' := by
  unfold decodeCvSpace
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm => ?_)
  have hl := (whenE_throw_ok hm).1
  xnd_sub; xnd_sub; xnd_sub; xnd_sub
  have hx0 := hr.exs _ (the_getElem_mem excs 0 (by omega))
  have hx1 := hr.exs _ (the_getElem_mem excs 1 (by omega))
  generalize (the excs[0]? : Cap × CslotPtr) = a0 at hx0 ⊢
  generalize (the excs[1]? : Cap × CslotPtr) = a1 at hx1 ⊢
  have hcr := slotCapLongRunningDelete_sim hI hA (slot := getTcbCtablePtr t) hr.tgt (fun c hc => hr.fin _ c hr.tgt hc)
  have hvr := slotCapLongRunningDelete_sim hI hA (slot := getTcbVtablePtr t) hr.tgt (fun c hc => hr.fin _ c hr.tgt hc)
  refine NdSimE.bind (NdSimE.liftE (xdt_liftM not hcr)) (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.liftE (xdt_liftM not hvr)) (fun _ _ => ?_)
  xnd_unless
  xnd_sub; xnd_sub
  refine NdSimE.bind (deriveCap_sim aag hp hp' hI hx0.1 _) (fun _ _ => ?_)
  xnd_unless
  xnd_sub
  xnd_sub; xnd_sub
  refine NdSimE.bind (deriveCap_sim aag hp hp' hI hx1.1 _) (fun _ _ => ?_)
  xnd_unless
  xnd_sub
  exact NdSimE.returnOk _ s s'

theorem decodeSetSpace_sim (hp : PasRefined aag s) (hp' : PasRefined aag s') (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    (hr : TcbDec aag s s' t excs) (args : List Data) (slot : CslotPtr) :
    NdSimE (decodeSetSpace args (.threadCap t) slot excs : SEMonad DetExt TcbInvocation) s s' := by
  unfold decodeSetSpace
  xnd_when
  refine NdSimE.bind (decodeCvSpace_sim hp hp' hI hA (hr.sub fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)) _ _) (fun _ _ => ?_)
  xnd_sub
  refine NdSimE.bind (checkHandlerEp_sim _ _) (fun _ _ => ?_)
  exact NdSimE.returnOk _ s s'

theorem decodeTcbConfigure_sim (hp : PasRefined aag s) (hp' : PasRefined aag s') (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    (hr : TcbDec aag s s' t excs) (args : List Data) (slot : CslotPtr) :
    NdSimE (decodeTcbConfigure args (.threadCap t) slot excs : SEMonad DetExt TcbInvocation) s s' := by
  unfold decodeTcbConfigure
  xnd_when
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm => ?_)
  have hl := (whenE_throw_ok hm).1
  xnd_sub; xnd_sub
  have hx := hr.exs _ (the_getElem_mem excs 2 (by omega))
  have hbm := the_getElem_mem excs 2 (by omega)
  generalize (the excs[2]? : Cap × CslotPtr) = b at hx hbm ⊢
  refine NdSimE.bind (decodeSetIpcBuffer_sim hp hp' hI hA (hr.sub (ex' := [b]) fun x hx' => by simp at hx'; subst hx'; exact hbm) _ _) (fun _ _ => ?_)
  refine NdSimE.bind (decodeCvSpace_sim hp hp' hI hA (hr.sub fun x hx' => List.mem_of_mem_take hx') _ _) (fun _ _ => ?_)
  exact NdSimE.returnOk _ s s'

theorem decodeSetTimeoutEp_sim (hr : TcbDec aag s s' t excs) (slot : CslotPtr) :
    NdSimE (decodeSetTimeoutEp (.threadCap t) slot excs : SEMonad DetExt TcbInvocation) s s' := by
  unfold decodeSetTimeoutEp
  xnd_when
  xnd_sub
  refine NdSimE.bind (checkHandlerEp_sim _ _) (fun _ _ => ?_)
  exact NdSimE.returnOk _ s s'

theorem decodeUnbindNotification_sim (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s') (hr : TcbDec aag s s' t excs) :
    NdSimE (decodeUnbindNotification (.threadCap t) : SEMonad DetExt TcbInvocation) s s' := by
  unfold decodeUnbindNotification
  refine NdSimE.bind (NdSimE.liftE (threadGet_sim (xcl_kheap hI hA (Or.inl hr.tgt)))) (fun n0 _ => ?_)
  dsimp only
  cases n0
  · exact NdSimE.bind (NdSimE.throwError _ s s') (fun _ ha => by have := throwE_mem ha; simp at this)
  · exact NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => NdSimE.returnOk _ s s')

theorem decodeSetTlsBase_sim (args : List Data) (cap : Cap) :
    NdSimE (decodeSetTlsBase args cap : SEMonad DetExt TcbInvocation) s s' := by
  unfold decodeSetTlsBase
  xnd_when
  exact NdSimE.returnOk _ s s'

theorem decodeSetFlags_sim (args : List Data) (cap : Cap) :
    NdSimE (decodeSetFlags args cap : SEMonad DetExt TcbInvocation) s s' := by
  unfold decodeSetFlags
  xnd_when
  exact NdSimE.returnOk _ s s'


theorem getNotification_sim {s s' : State DetExt} {p : ObjRef} (h : s.kheap p = s'.kheap p) :
    NdSim (getNotification p : SMonad DetExt Notification) s s' := by
  unfold getNotification getSimpleKo
  refine NdSim.bind (NdSim.ofGetObject p h) (fun kobj _ => NdSim.bind (NdSim.assert _ s s') (fun _ _ => ?_))
  split <;> first | exact NdSim.pure _ s s' | exact NdSim.fail s s'

theorem match_ntfn {c : Cap} {e : SyscallError} {pr : ObjRef × CapRights} {s : State DetExt}
    (hm : (Except.ok pr, s) ∈ ((ExceptT.run (match c with | .notificationCap ptr _ r => NonDetE.returnOk (ptr, r) | _ => NonDetE.throwError e :
      SEMonad DetExt (ObjRef × CapRights))) s).1) : ∃ ptr b r, c = .notificationCap ptr b r := by
  cases c <;> first
    | (have h := throwE_mem hm; simp at h)
    | exact ⟨_, _, _, rfl⟩

theorem decodeBindNotification_sim (hp : PasRefined aag s) (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    (hr : TcbDec aag s s' t excs) :
    NdSimE (decodeBindNotification (.threadCap t) excs : SEMonad DetExt TcbInvocation) s s' := by
  unfold decodeBindNotification
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm => ?_)
  have hl := (whenE_throw_ok hm).1
  refine NdSimE.bind (NdSimE.liftE (threadGet_sim (xcl_kheap hI hA (Or.inl hr.tgt)))) (fun n0 _ => ?_)
  dsimp only
  cases n0
  case some v => exact NdSimE.bind (NdSimE.throwError _ s s') (fun _ ha => by have := throwE_mem ha; simp at this)
  case none =>
  xnd_sub
  have hex := hr.exs _ (the_head_mem hl)
  generalize (the excs.head? : Cap × CslotPtr) = ec at hex ⊢
  obtain ⟨c0, sl0⟩ := ec
  dsimp only at hex ⊢
  cases c0
  case notificationCap ptr b r =>
    xnd_sub
    xnd_when
    refine NdSimE.bind (NdSimE.liftE (getNotification_sim (xcl_kheap hI hA (Or.inl (heldNtfn_read hp hex.1 hex.2))))) (fun _ _ => ?_)
    split <;> first
      | exact NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => NdSimE.returnOk _ s s')
      | exact NdSimE.bind (NdSimE.throwError _ s s') (fun _ _ => NdSimE.returnOk _ s s')
  all_goals exact NdSimE.bind (NdSimE.throwError _ s s') (fun _ ha => by have := throwE_mem ha; simp at this)

set_option maxHeartbeats 800000 in
theorem decodeUpdateSc_sim (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s') (hr : TcbDec aag s s' t excs) (slot : CslotPtr) {scCap : Cap}
    (hsc : ∀ p b, scCap = .schedContextCap p b → aag.canRead p) :
    NdSimE (decodeUpdateSc (.threadCap t) slot scCap : SEMonad DetExt (Option (Option ObjRef))) s s' := by
  unfold decodeUpdateSc
  xnd_sub
  have ht := xcl_kheap hI hA (Or.inl hr.tgt)
  refine NdSimE.bind (NdSimE.liftE (threadGet_sim ht)) (fun _ _ => ?_)
  try dsimp only
  cases scCap
  case nullCap =>
    refine NdSimE.bind (NdSimE.liftE (xdb_gets hI.curThread)) (fun _ _ => ?_)
    xnd_when
    exact NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => NdSimE.returnOk _ s s')
  case schedContextCap p b =>
    have hp0 := xcl_kheap hI hA (Or.inl (hsc p b rfl))
    xnd_sub
    refine NdSimE.bind (NdSimE.liftE (getScObjRef_sim hp0)) (fun _ _ => ?_)
    xnd_when
    refine NdSimE.bind (NdSimE.liftE (xdt_liftM _ (threadGet_sim ht))) (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.liftE (getScReleased_sim hp0 hI.curTime)) (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    exact NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => NdSimE.returnOk _ s s')
  all_goals exact NdSimE.bind (NdSimE.throwError _ s s') (fun _ _ => NdSimE.returnOk _ s s')

theorem decodeSetSchedParams_sim (hp : PasRefined aag s) (hp' : PasRefined aag s') (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    (hr : TcbDec aag s s' t excs) (args : List Data) (slot : CslotPtr) :
    NdSimE (decodeSetSchedParams args (.threadCap t) slot excs : SEMonad DetExt TcbInvocation) s s' := by
  unfold decodeSetSchedParams
  xnd_when
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm => ?_)
  have hl := (whenE_throw_ok hm).1
  xnd_sub; xnd_sub; xnd_sub; xnd_sub; xnd_sub
  have hx0 := hr.exs _ (the_getElem_mem excs 0 (by omega))
  have hx1 := hr.exs _ (the_getElem_mem excs 1 (by omega))
  generalize (the excs[0]? : Cap × CslotPtr) = a0 at hx0 ⊢
  generalize (the excs[1]? : Cap × CslotPtr) = a1 at hx1 ⊢
  obtain ⟨c0, sl0⟩ := a0
  obtain ⟨c1, sl1⟩ := a1
  dsimp only at hx0 hx1 ⊢
  cases c0
  case threadCap p =>
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun a ha => ?_)
    obtain rfl := Except.ok.inj (Prod.mk.inj (returnOkE_mem ha)).1
    have hpr := heldThread_read hp hx0.1 hx0.2
    refine NdSimE.bind (checkPrio_sim aag l hI hA _ hpr) (fun _ _ => ?_)
    refine NdSimE.bind (checkPrio_sim aag l hI hA _ hpr) (fun _ _ => ?_)
    refine NdSimE.bind (decodeUpdateSc_sim hI hA hr _ (fun q b h => heldSc_read hp hx1.1 (h ▸ hx1.2))) (fun _ _ => ?_)
    refine NdSimE.bind (checkHandlerEp_sim _ _) (fun _ _ => ?_)
    exact NdSimE.returnOk _ s s'
  all_goals exact NdSimE.bind (NdSimE.throwError _ s s') (fun _ ha => by have := throwE_mem ha; simp at this)

set_option maxHeartbeats 1600000 in
theorem decodeTcbInvocation_sim (hp : PasRefined aag s) (hp' : PasRefined aag s') (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    (hr : TcbDec aag s s' t excs) (label : Data) (args : List Data) (slot : CslotPtr) :
    NdSimE (decodeTcbInvocation label args (.threadCap t) slot excs : SEMonad DetExt TcbInvocation) s s' := by
  unfold decodeTcbInvocation
  split
  · exact decodeReadRegisters_sim hI _
  · exact decodeWriteRegisters_sim hI _
  · exact decodeCopyRegisters_sim _ _
  · exact NdSimE.returnOk _ s s'
  · exact NdSimE.returnOk _ s s'
  · exact decodeTcbConfigure_sim hp hp' hI hA hr _ _
  · exact decodeSetPriority_sim hp hI hA hr _ _
  · exact decodeSetMcpriority_sim hp hI hA hr _ _
  · exact decodeSetSchedParams_sim hp hp' hI hA hr _ _
  · exact decodeSetTimeoutEp_sim hr _
  · exact decodeSetIpcBuffer_sim hp hp' hI hA hr _ _
  · exact decodeSetSpace_sim hp hp' hI hA hr _ _
  · exact decodeBindNotification_sim hp hI hA hr
  · exact decodeUnbindNotification_sim hI hA hr
  · exact decodeSetTlsBase_sim _ _
  · exact decodeSetFlags_sim _ _
  · exact NdSimE.throwError _ s s'

end

end Fl4Proofs.P4
