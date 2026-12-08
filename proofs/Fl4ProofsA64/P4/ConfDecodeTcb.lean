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
  exact NdSimE.whenE fun _ => NdSimE.throwError _ s s'


variable {aag : PASA L} {l : L} {s s' : State Unit} {t : ObjRef} {excs : List (Cap × CslotPtr)}

theorem decodeReadRegisters_sim (hI : ReadsEquiv aag s s') (data : List Data) :
    NdSimE (decodeReadRegisters data (.threadCap t) : SEMonad Unit TcbInvocation) s s' := by
  unfold decodeReadRegisters
  rcases data with _ | ⟨f, _ | ⟨n, rest⟩⟩ <;> try exact NdSimE.throwError _ s s'
  refine NdSimE.bind (rangeCheck_sim _ _ _) (fun _ _ => ?_)
  nd_ret
  refine NdSimE.bind (NdSimE.liftE (NdSim.gets hI.curThread)) (fun _ _ => ?_)
  nd_when
  exact NdSimE.returnOk _ s s'

theorem decodeWriteRegisters_sim (hI : ReadsEquiv aag s s') (data : List Data) :
    NdSimE (decodeWriteRegisters data (.threadCap t) : SEMonad Unit TcbInvocation) s s' := by
  unfold decodeWriteRegisters
  rcases data with _ | ⟨f, _ | ⟨n, rest⟩⟩ <;> try exact NdSimE.throwError _ s s'
  nd_when
  nd_ret
  refine NdSimE.bind (NdSimE.liftE (NdSim.gets hI.curThread)) (fun _ _ => ?_)
  nd_when
  exact NdSimE.returnOk _ s s'

theorem decodeCopyRegisters_sim (data : List Data) (extraCaps : List Cap) :
    NdSimE (decodeCopyRegisters data (.threadCap t) extraCaps : SEMonad Unit TcbInvocation) s s' := by
  unfold decodeCopyRegisters
  rcases data with _ | ⟨f, rest⟩
  · exact NdSimE.throwError _ s s'
  · nd_ret; nd_ret; nd_ret; nd_ret
    nd_when
    refine NdSimE.bind ?_ (fun _ _ => ?_)
    · split <;> nd_fin
    · nd_ret
      exact NdSimE.returnOk _ s s'

theorem decodeSetPriority_sim (hp : PasRefined aag s) (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hr : TcbDec aag s s' t excs) (args : List Data) (slot : CslotPtr) :
    NdSimE (decodeSetPriority args (.threadCap t) slot excs : SEMonad Unit TcbInvocation) s s' := by
  unfold decodeSetPriority
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm => ?_)
  have hl := (whenE_throw_ok hm).1
  nd_ret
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

theorem decodeSetMcpriority_sim (hp : PasRefined aag s) (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hr : TcbDec aag s s' t excs) (args : List Data) (slot : CslotPtr) :
    NdSimE (decodeSetMcpriority args (.threadCap t) slot excs : SEMonad Unit TcbInvocation) s s' := by
  unfold decodeSetMcpriority
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm => ?_)
  have hl := (whenE_throw_ok hm).1
  nd_ret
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

theorem checkValidIpcBuffer_sim (v : VSpaceRef) (c : Cap) : NdSimE (checkValidIpcBuffer v c : SEMonad Unit Unit) s s' := by
  unfold checkValidIpcBuffer
  split <;> first | exact NdSimE.whenE fun _ => NdSimE.throwError _ s s' | exact NdSimE.throwError _ s s'

theorem checkHandlerEp_sim (pos : Nat) (h : Cap × CslotPtr) : NdSimE (checkHandlerEp pos h : SEMonad Unit (Cap × CslotPtr)) s s' := by
  unfold checkHandlerEp
  refine NdSimE.bind (NdSimE.unlessE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  exact NdSimE.returnOk _ s s'

theorem TcbDec.sub {ex' : List (Cap × CslotPtr)} (hr : TcbDec aag s s' t excs) (h : ∀ x ∈ ex', x ∈ excs) : TcbDec aag s s' t ex' :=
  { hr with exs := fun ec hec => hr.exs ec (h ec hec) }

theorem decodeSetIpcBuffer_sim (hp : PasRefined aag s) (hp' : PasRefined aag s') (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hr : TcbDec aag s s' t excs) (args : List Data) (slot : CslotPtr) :
    NdSimE (decodeSetIpcBuffer args (.threadCap t) slot excs : SEMonad Unit TcbInvocation) s s' := by
  unfold decodeSetIpcBuffer
  nd_when
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm => ?_)
  have hl := (whenE_throw_ok hm).1
  nd_ret
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun r hr0 => ?_)
  obtain rfl := Except.ok.inj (Prod.mk.inj (returnOkE_mem hr0)).1
  have hex := hr.exs _ (the_getElem_mem excs 0 (by omega))
  generalize (the excs[0]? : Cap × CslotPtr) = b at hex ⊢
  obtain ⟨bcap, bslot⟩ := b
  dsimp only
  refine NdSimE.bind ?_ (fun _ _ => ?_)
  · refine NdSimE.ite (fun _ => NdSimE.returnOk _ s s') (fun _ => ?_)
    refine NdSimE.bind (deriveCap_sim aag l hp hp' hI hex.1 bcap) (fun _ _ => ?_)
    refine NdSimE.bind (checkValidIpcBuffer_sim _ _) (fun _ _ => ?_)
    exact NdSimE.returnOk _ s s'
  · exact NdSimE.returnOk _ s s'


theorem slotCapLongRunningDelete_sim (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') {slot : CslotPtr} (hread : aag.canRead slot.1)
    (hfin : ∀ c, capsOfState s slot = some c → (isFinalCap' c s ↔ isFinalCap' c s')) :
    NdSim (slotCapLongRunningDelete slot : SMonad Unit Bool) s s' := by
  unfold slotCapLongRunningDelete
  refine NdSim.bind (NdSim.ofGetCap slot (kheap_eq_of_obs hI hA (Or.inl hread))) (fun cap hc => ?_)
  have hcs := (getCap_memC hc).1
  cases cap <;> first
    | exact NdSim.pure _ s s'
    | exact NdSim.bind (NdSim.gets (f := fun st : State Unit => decide (isFinalCap' _ st))
        ((decide_eq_decide).mpr (hfin _ hcs))) (fun _ _ => NdSim.pure _ s s')

theorem decodeCvSpace_sim (hp : PasRefined aag s) (hp' : PasRefined aag s') (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hr : TcbDec aag s s' t excs) (args : List Data) (slot : CslotPtr) :
    NdSimE (decodeCvSpace args (.threadCap t) slot excs : SEMonad Unit TcbInvocation) s s' := by
  unfold decodeCvSpace
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm => ?_)
  have hl := (whenE_throw_ok hm).1
  nd_sub; nd_sub; nd_sub; nd_sub
  have hx0 := hr.exs _ (the_getElem_mem excs 0 (by omega))
  have hx1 := hr.exs _ (the_getElem_mem excs 1 (by omega))
  generalize (the excs[0]? : Cap × CslotPtr) = a0 at hx0 ⊢
  generalize (the excs[1]? : Cap × CslotPtr) = a1 at hx1 ⊢
  have hcr := slotCapLongRunningDelete_sim hI hA (slot := getTcbCtablePtr t) hr.tgt (fun c hc => hr.fin _ c hr.tgt hc)
  have hvr := slotCapLongRunningDelete_sim hI hA (slot := getTcbVtablePtr t) hr.tgt (fun c hc => hr.fin _ c hr.tgt hc)
  refine NdSimE.bind (NdSimE.liftE (NdSim.liftM not hcr)) (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.liftE (NdSim.liftM not hvr)) (fun _ _ => ?_)
  nd_unless
  nd_sub; nd_sub
  refine NdSimE.bind (deriveCap_sim aag l hp hp' hI hx0.1 _) (fun _ _ => ?_)
  nd_unless
  nd_sub
  nd_sub; nd_sub
  refine NdSimE.bind (deriveCap_sim aag l hp hp' hI hx1.1 _) (fun _ _ => ?_)
  nd_unless
  nd_sub
  exact NdSimE.returnOk _ s s'

theorem decodeSetSpace_sim (hp : PasRefined aag s) (hp' : PasRefined aag s') (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hr : TcbDec aag s s' t excs) (args : List Data) (slot : CslotPtr) :
    NdSimE (decodeSetSpace args (.threadCap t) slot excs : SEMonad Unit TcbInvocation) s s' := by
  unfold decodeSetSpace
  nd_when
  refine NdSimE.bind (decodeCvSpace_sim hp hp' hI hA (hr.sub fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)) _ _) (fun _ _ => ?_)
  nd_sub
  refine NdSimE.bind (checkHandlerEp_sim _ _) (fun _ _ => ?_)
  exact NdSimE.returnOk _ s s'

theorem decodeTcbConfigure_sim (hp : PasRefined aag s) (hp' : PasRefined aag s') (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hr : TcbDec aag s s' t excs) (args : List Data) (slot : CslotPtr) :
    NdSimE (decodeTcbConfigure args (.threadCap t) slot excs : SEMonad Unit TcbInvocation) s s' := by
  unfold decodeTcbConfigure
  nd_when
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm => ?_)
  have hl := (whenE_throw_ok hm).1
  nd_sub; nd_sub
  have hx := hr.exs _ (the_getElem_mem excs 2 (by omega))
  have hbm := the_getElem_mem excs 2 (by omega)
  generalize (the excs[2]? : Cap × CslotPtr) = b at hx hbm ⊢
  refine NdSimE.bind (decodeSetIpcBuffer_sim hp hp' hI hA (hr.sub (ex' := [b]) fun x hx' => by simp at hx'; subst hx'; exact hbm) _ _) (fun _ _ => ?_)
  refine NdSimE.bind (decodeCvSpace_sim hp hp' hI hA (hr.sub fun x hx' => List.mem_of_mem_take hx') _ _) (fun _ _ => ?_)
  exact NdSimE.returnOk _ s s'

theorem decodeSetTimeoutEp_sim (hr : TcbDec aag s s' t excs) (slot : CslotPtr) :
    NdSimE (decodeSetTimeoutEp (.threadCap t) slot excs : SEMonad Unit TcbInvocation) s s' := by
  unfold decodeSetTimeoutEp
  nd_when
  nd_sub
  refine NdSimE.bind (checkHandlerEp_sim _ _) (fun _ _ => ?_)
  exact NdSimE.returnOk _ s s'

theorem decodeUnbindNotification_sim (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') (hr : TcbDec aag s s' t excs) :
    NdSimE (decodeUnbindNotification (.threadCap t) : SEMonad Unit TcbInvocation) s s' := by
  unfold decodeUnbindNotification
  refine NdSimE.bind (NdSimE.liftE (threadGet_sim (kheap_eq_of_obs hI hA (Or.inl hr.tgt)))) (fun n0 _ => ?_)
  dsimp only
  cases n0
  · exact NdSimE.bind (NdSimE.throwError _ s s') (fun _ ha => by have := throwE_mem ha; simp at this)
  · exact NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => NdSimE.returnOk _ s s')

theorem decodeSetTlsBase_sim (args : List Data) (cap : Cap) :
    NdSimE (decodeSetTlsBase args cap : SEMonad Unit TcbInvocation) s s' := by
  unfold decodeSetTlsBase
  nd_when
  exact NdSimE.returnOk _ s s'

theorem decodeSetFlags_sim (args : List Data) (cap : Cap) :
    NdSimE (decodeSetFlags args cap : SEMonad Unit TcbInvocation) s s' := by
  unfold decodeSetFlags
  nd_when
  exact NdSimE.returnOk _ s s'


theorem getNotification_sim {s s' : State Unit} {p : ObjRef} (h : s.kheap p = s'.kheap p) :
    NdSim (getNotification p : SMonad Unit Notification) s s' := by
  unfold getNotification getSimpleKo
  refine NdSim.bind (NdSim.ofGetObject p h) (fun kobj _ => NdSim.bind (NdSim.assert _ s s') (fun _ _ => ?_))
  split <;> first | exact NdSim.pure _ s s' | exact NdSim.fail s s'

theorem match_ntfn {c : Cap} {e : SyscallError} {pr : ObjRef × CapRights} {s : State Unit}
    (hm : (Except.ok pr, s) ∈ ((ExceptT.run (match c with | .notificationCap ptr _ r => NonDetE.returnOk (ptr, r) | _ => NonDetE.throwError e :
      SEMonad Unit (ObjRef × CapRights))) s).1) : ∃ ptr b r, c = .notificationCap ptr b r := by
  cases c <;> first
    | (have h := throwE_mem hm; simp at h)
    | exact ⟨_, _, _, rfl⟩

theorem decodeBindNotification_sim (hp : PasRefined aag s) (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hr : TcbDec aag s s' t excs) :
    NdSimE (decodeBindNotification (.threadCap t) excs : SEMonad Unit TcbInvocation) s s' := by
  unfold decodeBindNotification
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm => ?_)
  have hl := (whenE_throw_ok hm).1
  refine NdSimE.bind (NdSimE.liftE (threadGet_sim (kheap_eq_of_obs hI hA (Or.inl hr.tgt)))) (fun n0 _ => ?_)
  dsimp only
  cases n0
  case some v => exact NdSimE.bind (NdSimE.throwError _ s s') (fun _ ha => by have := throwE_mem ha; simp at this)
  case none =>
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
  have hex := hr.exs _ (the_head_mem hl)
  generalize (the excs.head? : Cap × CslotPtr) = ec at hex ⊢
  obtain ⟨c0, sl0⟩ := ec
  dsimp only at hex ⊢
  refine NdSimE.bind ?_ (fun pr hpr => ?_)
  · cases c0 <;> first | exact NdSimE.returnOk _ s s' | exact NdSimE.throwError _ s s'
  obtain ⟨ptr, b, r, hc⟩ := match_ntfn hpr
  subst hc
  nd_when
  refine NdSimE.bind (NdSimE.liftE (getNotification_sim (kheap_eq_of_obs hI hA (Or.inl (heldNtfn_read hp hex.1 hex.2))))) (fun _ _ => ?_)
  dsimp only
  split <;> first
    | exact NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => NdSimE.returnOk _ s s')
    | exact NdSimE.bind (NdSimE.throwError _ s s') (fun _ _ => NdSimE.returnOk _ s s')

set_option maxHeartbeats 800000 in
theorem decodeUpdateSc_sim (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') (hr : TcbDec aag s s' t excs) (slot : CslotPtr) {scCap : Cap}
    (hsc : ∀ p b, scCap = .schedContextCap p b → aag.canRead p) :
    NdSimE (decodeUpdateSc (.threadCap t) slot scCap : SEMonad Unit (Option (Option ObjRef))) s s' := by
  unfold decodeUpdateSc
  nd_sub
  have ht := kheap_eq_of_obs hI hA (Or.inl hr.tgt)
  refine NdSimE.bind (NdSimE.liftE (threadGet_sim ht)) (fun _ _ => ?_)
  dsimp only
  cases scCap
  case nullCap =>
    refine NdSimE.bind (NdSimE.liftE (NdSim.gets hI.curThread)) (fun _ _ => ?_)
    nd_when
    exact NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => NdSimE.returnOk _ s s')
  case schedContextCap p b =>
    have hp0 := kheap_eq_of_obs hI hA (Or.inl (hsc p b rfl))
    nd_sub
    refine NdSimE.bind (NdSimE.liftE (getScObjRef_sim hp0)) (fun _ _ => ?_)
    nd_when
    refine NdSimE.bind (NdSimE.liftE (NdSim.liftM _ (threadGet_sim ht))) (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.liftE (getScReleased_sim hp0 hI.curTime)) (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    exact NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => NdSimE.returnOk _ s s')
  all_goals exact NdSimE.bind (NdSimE.throwError _ s s') (fun _ _ => NdSimE.returnOk _ s s')

theorem decodeSetSchedParams_sim (hp : PasRefined aag s) (hp' : PasRefined aag s') (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hr : TcbDec aag s s' t excs) (args : List Data) (slot : CslotPtr) :
    NdSimE (decodeSetSchedParams args (.threadCap t) slot excs : SEMonad Unit TcbInvocation) s s' := by
  unfold decodeSetSchedParams
  nd_when
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm => ?_)
  have hl := (whenE_throw_ok hm).1
  nd_sub; nd_sub; nd_sub; nd_sub; nd_sub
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

theorem decodeTcbInvocation_sim (hp : PasRefined aag s) (hp' : PasRefined aag s') (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hr : TcbDec aag s s' t excs) (label : Data) (args : List Data) (slot : CslotPtr) :
    NdSimE (decodeTcbInvocation label args (.threadCap t) slot excs : SEMonad Unit TcbInvocation) s s' := by
  unfold decodeTcbInvocation
  split <;> first
    | exact decodeReadRegisters_sim hI _
    | exact decodeWriteRegisters_sim hI _
    | exact decodeCopyRegisters_sim _ _
    | exact decodeTcbConfigure_sim hp hp' hI hA hr _ _
    | exact decodeSetPriority_sim hp hI hA hr _ _
    | exact decodeSetMcpriority_sim hp hI hA hr _ _
    | exact decodeSetSchedParams_sim hp hp' hI hA hr _ _
    | exact decodeSetTimeoutEp_sim hr _
    | exact decodeSetIpcBuffer_sim hp hp' hI hA hr _ _
    | exact decodeSetSpace_sim hp hp' hI hA hr _ _
    | exact decodeBindNotification_sim hp hI hA hr
    | exact decodeUnbindNotification_sim hI hA hr
    | exact decodeSetTlsBase_sim _ _
    | exact decodeSetFlags_sim _ _
    | exact NdSimE.returnOk _ s s'
    | exact NdSimE.throwError _ s s'

end

end Fl4ProofsA64.P4
