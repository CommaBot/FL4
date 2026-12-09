/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: the front of a system call** (A64 `ConfSysFront`): `getCapReg`, `getMessageInfo`, the
fault phase of `handleInvocation` (cap lookup, IPC buffer, extra caps) and its decode phase (`getMrs`, `decodeInvocation`).
Premises, single-state: [S] `FrontPreX` (`PasRefined`, the thread is current, owned by the subject, and has **no IPC buffer**, so the
message is the register part and there are no extra caps); [S] `DecTop` for the decoder. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfLookupX
import Fl4Proofs.P4.ConfDecodeTopX
import Fl4Proofs.P3.EpXferSpec
import Fl4Proofs.P4.ConfRelQueueX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- [S] The calling thread: owned, current, with no IPC buffer. -/
structure FrontPreX (aag : PASX L) (thread : ObjRef) (σ : State DetExt) : Prop where
  refined : PasRefined aag σ
  cur : σ.curThread = thread
  own : aag.objAbs thread = aag.subject
  tcb : ∃ x, σ.kheap thread = some (.tcb x) ∧ ipcBufOf false x = none

/-- Two runs with one outcome each, the same value and no state change. -/
theorem sing_rrX {α : Type} {aag : PASX L} {l : L} {m : SMonad DetExt α} {s t : State DetExt} {a : α} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hs : m s = ({(a, s)}, False)) (ht : m t = ({(a, t)}, False)) : ERun aag l m s t := fun x hx y hy => by
  rw [hs] at hx; rw [ht] at hy
  obtain rfl := Set.mem_singleton_iff.mp hx
  obtain rfl := Set.mem_singleton_iff.mp hy
  exact ⟨rfl, hI, hA⟩

/-- The two runs hold the same TCB of the calling thread. -/
theorem front_tcbX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {thread : ObjRef}
    (h : FrontPreX aag thread s) : ∃ x, s.kheap thread = some (.tcb x) ∧ t.kheap thread = some (.tcb x) ∧ ipcBufOf false x = none := by
  obtain ⟨x, hk, hb⟩ := h.tcb
  exact ⟨x, hk, by rw [← kheap_obsX hI hA (Or.inl (canRead_of_owned h.own))]; exact hk, hb⟩

theorem getCapReg_eqX {σ : State DetExt} {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (r : Register) :
    (getCapReg r : SMonad DetExt CapRef) σ = ({(dataToCptr (x.tcbArch.tcbContext.userRegs r), σ)}, False) := by
  unfold getCapReg
  rw [nd_bind_one (show (NonDet.gets fun s : State DetExt => s.curThread : SMonad DetExt ObjRef) σ = ({(σ.curThread, σ)}, False) from rfl)]
  show (asUser σ.curThread (getRegister r) >>= fun y => (pure (dataToCptr y) : SMonad DetExt CapRef)) σ = _
  rw [nd_bind_one (asUser_getRegister_eq hk _)]
  rfl

theorem getCapReg_rrX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {thread : ObjRef}
    (h : FrontPreX aag thread s) (r : Register) : ERun aag l (getCapReg r : SMonad DetExt CapRef) s t := by
  obtain ⟨x, hk, hk', -⟩ := front_tcbX hI hA h
  have c : t.curThread = thread := by rw [← hI.curThread]; exact h.cur
  exact sing_rrX hI hA (getCapReg_eqX (x := x) (by rw [h.cur]; exact hk) r) (getCapReg_eqX (x := x) (by rw [c]; exact hk') r)

theorem getMessageInfo_rrX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {thread : ObjRef} (h : FrontPreX aag thread s) : ERun aag l (getMessageInfo thread : SMonad DetExt MessageInfo) s t := by
  obtain ⟨x, hk, hk', -⟩ := front_tcbX hI hA h
  exact sing_rrX hI hA (getMessageInfo_eq hk) (getMessageInfo_eq hk')

/-! ### The fault phase -/

/-- The first phase of `handleInvocation`. -/
def frontX (thread : ObjRef) (cptr : CapRef) (info : MessageInfo) :
    FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef) := do
  let (cap, slot) ← capFaultOnFailure (ofBl cptr) false <| lookupCapAndSlot thread cptr
  let buffer ← NonDetE.liftE <| lookupIpcBuffer false thread
  let extracaps ← lookupExtraCaps thread buffer info
  NonDetE.returnOk (slot, cap, extracaps, buffer)

theorem extraCaps_noneX (thread : ObjRef) (info : MessageInfo) :
    (lookupExtraCaps thread none info : FMonad DetExt (List (Cap × CslotPtr))) = NonDetE.returnOk [] := by
  funext σ
  unfold lookupExtraCaps
  show (NonDet.bind (NonDet.bind (NonDet.pure []) fun a => NonDet.pure (Except.ok a)) _) σ = _
  rw [nd_bind_one' (show (NonDet.bind (NonDet.pure ([] : List CapRef)) fun a => NonDet.pure (Except.ok a : Except Fault (List CapRef))) σ
    = ({(Except.ok [], σ)}, False) by rw [nd_bind_one' (show (NonDet.pure ([] : List CapRef) : SMonad DetExt (List CapRef)) σ = ({([], σ)}, False) from rfl)]; rfl)]
  rfl

theorem front_simX (aag : PASX L) {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {thread : ObjRef}
    (h : FrontPreX aag thread s) (cptr : CapRef) (info : MessageInfo) : NdSimE (frontX thread cptr info) s t := by
  obtain ⟨x, hk, hk', hb⟩ := front_tcbX hI hA h
  unfold frontX capFaultOnFailure
  refine NdSimE.bind (NdSimE.handleE (lookupCapAndSlot_sim aag l h.refined hI hA h.own cptr) (fun e _ => NdSimE.throwError _ s t))
    (fun p _ => ?_)
  obtain ⟨cap, slot⟩ := p
  have bs : (lookupIpcBuffer false thread : SMonad DetExt (Option ObjRef)) s = ({(none, s)}, False) := by
    rw [lookupIpcBuffer_eq hk false, hb]
  have bt : (lookupIpcBuffer false thread : SMonad DetExt (Option ObjRef)) t = ({(none, t)}, False) := by
    rw [lookupIpcBuffer_eq hk' false, hb]
  have sim : NdSim (lookupIpcBuffer false thread : SMonad DetExt (Option ObjRef)) s t := by
    refine ⟨by rw [bs, bt], fun y hy => ?_, fun y hy => ?_, ?_, ?_⟩
    · rw [bs] at hy; obtain rfl := Set.mem_singleton_iff.mp hy; exact ⟨rfl, by rw [bt]; exact rfl⟩
    · rw [bt] at hy; obtain rfl := Set.mem_singleton_iff.mp hy; exact ⟨rfl, by rw [bs]; exact rfl⟩
    · exact ⟨by rw [bs]; exact Set.subsingleton_singleton, fun _ => by rw [bs]; exact Set.singleton_nonempty _⟩
    · exact ⟨by rw [bt]; exact Set.subsingleton_singleton, fun _ => by rw [bt]; exact Set.singleton_nonempty _⟩
  refine NdSimE.bind (NdSimE.liftE sim) (fun buf hbuf => ?_)
  have e : buf = none := by
    obtain ⟨b', s', h1, h2⟩ := liftE_mem hbuf
    rw [bs] at h1
    have a := (Prod.mk.inj (Set.mem_singleton_iff.mp h1)).1
    exact (Except.ok.inj (Prod.mk.inj h2).1).trans a
  rw [e, extraCaps_noneX]
  exact NdSimE.bind (NdSimE.returnOk _ s t) (fun _ _ => NdSimE.returnOk _ s t)

/-- What an outcome of the fault phase gives. -/
theorem frontX_ok {aag : PASX L} {σ σ' : State DetExt} {thread : ObjRef} (h : FrontPreX aag thread σ) {cptr : CapRef} {info : MessageInfo}
    {slot : CslotPtr} {cap : Cap} {ex : List (Cap × CslotPtr)} {buf : Option ObjRef}
    (hr : (Except.ok (slot, cap, ex, buf), σ') ∈ ((frontX thread cptr info : FMonad DetExt _) σ).1) :
    σ' = σ ∧ aag.objAbs slot.1 = aag.subject ∧ capsOfState σ slot = some cap ∧ ex = [] ∧ buf = none ∧
      (Except.ok (cap, slot), σ) ∈ ((lookupCapAndSlot thread cptr : LFMonad DetExt (Cap × CslotPtr)) σ).1 := by
  obtain ⟨x, hk, hb⟩ := h.tcb
  unfold frontX at hr
  rcases bindE_mem hr with ⟨⟨cp, sl⟩, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  swap
  · cases (Prod.mk.inj h2).1
  have hlk := capFault_ok_mem h1
  obtain ⟨e1, own, cs, -⟩ := lookupCapAndSlot_owned h.refined h.own hlk
  rw [e1] at h2 hlk
  dsimp only at h2
  rcases bindE_mem h2 with ⟨b0, s2, h3, h4⟩ | ⟨e, s2, h3, h4⟩
  swap
  · cases (Prod.mk.inj h4).1
  obtain ⟨b1, s3, h5, e5⟩ := liftE_mem h3
  rw [lookupIpcBuffer_eq hk false, hb] at h5
  have a := Prod.mk.inj (Set.mem_singleton_iff.mp h5)
  obtain ⟨hb0, hs2⟩ := Prod.mk.inj e5
  have eb : b0 = none := (Except.ok.inj hb0).trans a.1
  have es : s2 = σ := hs2.trans a.2
  rw [eb, es, extraCaps_noneX] at h4
  rcases bindE_mem h4 with ⟨ex0, s4, h6, h7⟩ | ⟨e, s4, h6, h7⟩
  swap
  · cases (Prod.mk.inj h7).1
  have e6 := returnOkE_mem h6
  obtain ⟨hx0, hs4⟩ := Prod.mk.inj e6
  have e7 := returnOkE_mem h7
  obtain ⟨hv, hs'⟩ := Prod.mk.inj e7
  have v := Except.ok.inj hv
  simp only [Prod.mk.injEq] at v
  obtain ⟨v1, v2, v3, v4⟩ := v
  subst v1 v2
  exact ⟨hs'.trans hs4, own, cs, v3.trans (Except.ok.inj hx0), v4, hlk⟩

/-! ### The decode phase -/

/-- The second phase of `handleInvocation`. -/
def decStepX (firstPhase : Bool) (cptr : CapRef) (thread : ObjRef) (info : MessageInfo) :
    CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef → SEMonad DetExt Invocation :=
  fun (slot, cap, extracaps, buffer) => do
    let args ← NonDetE.liftE <| getMrs thread buffer info
    decodeInvocation firstPhase info.miLabel args cptr slot cap extracaps buffer

theorem getMrs_noneX {σ : State DetExt} {thread : ObjRef} {x : Tcb} (hk : σ.kheap thread = some (.tcb x)) (info : MessageInfo) :
    (getMrs thread none info : SMonad DetExt (List Message)) σ
      = ({((msg_registers.map ((archTcbGetRegisters ∘ Tcb.tcbArch) x) ++ []).take (unat info.miLength), σ)}, False) := by
  unfold getMrs
  rw [nd_bind_one (threadGet_eq _ hk), nd_pure_bind']
  dsimp only
  rw [nd_pure_bind']
  rfl

theorem decStep_rrX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {thread : ObjRef}
    (h : FrontPreX aag thread s) (ht : PasRefined aag t) (fp : Bool) (cptr : CapRef) (info : MessageInfo) (slot : CslotPtr) (cap : Cap)
    (hr : DecTop aag s t info.miLabel slot cap []) :
    ERun aag l (decStepX fp cptr thread info (slot, cap, [], none) : SEMonad DetExt Invocation) s t := by
  obtain ⟨x, hk, hk', -⟩ := front_tcbX hI hA h
  unfold decStepX
  dsimp only
  refine err_bind (liftE_rr (sing_rrX hI hA (getMrs_noneX hk info) (getMrs_noneX hk' info))) (fun args s1 t1 g1 g2 _ _ => ?_)
  have same : ∀ {σ σ1 : State DetExt}, σ.kheap thread = some (.tcb x) →
      (Except.ok args, σ1) ∈ ((NonDetE.liftE (getMrs thread none info) : SEMonad DetExt (List Message)) σ).1 → σ1 = σ := fun hσ g => by
    obtain ⟨a, s', ha, e⟩ := liftE_mem g
    rw [getMrs_noneX hσ] at ha
    exact (Prod.mk.inj e).2.trans (Prod.mk.inj (Set.mem_singleton_iff.mp ha)).2
  rw [same hk g1, same hk' g2]
  exact decodeInvocation_rr aag l h.refined ht hI hA fp info.miLabel args cptr slot cap [] none hr

end

end Fl4Proofs.P4
