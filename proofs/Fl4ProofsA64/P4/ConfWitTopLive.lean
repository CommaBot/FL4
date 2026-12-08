/-
P4 (DESIGN.md §9), confidentiality **C6 witness: the live `callKernel (.syscallEvent .sysNBSend)` pair** (`ConfWitTopSys`, `ConfWitHandleInv`).

As `ConfWitTopSys.callKernel_nbsend_witness`, but the thread's CSpace root is the CNode `4` whose slot `[false]` holds an endpoint cap on the idle endpoint `2`, so `handleInvocation` really
looks the cap up, decodes `invokeEndpoint` and performs the (non-blocking, empty) send; `RdCtx` / `FfCtx` are the `RdK` contexts (`rdCtx_rdK'` / `ffCtx_rdK'` for any `PolicyWfNI aag`), not `⊥`.
-/
import Fl4ProofsA64.P4.ConfWitTopSys
import Fl4ProofsA64.P4.ConfWitHandleInv
import Fl4ProofsA64.P4.ConfInvCancelBadged

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

/-- The thread's CSpace root: the CNode `4`. -/
def cU : Cap := .cnodeCap 4 1 gU

def uL (D : Word64) : State DetExt :=
  { u0 D with
    kheap := fun p => if p = 1 then some (.tcb (tLc cU)) else if p = 2 then some (.endpoint .idleEP)
      else if p = 4 then some (.cnode 1 csF) else if p = 7 then some (.schedContext scT 0) else none }

/-- The live witness state: the common state with the hidden notification `3`, the clock `updateTimeStamp` reads. -/
def lT (D : Word64) (o : Notification) : State DetExt := tmF (updK (uL D) 3 (.notification o))

theorem lT_k (D : Word64) (o : Notification) : (lT D o).kheap 1 = some (.tcb (tLc cU)) ∧ (lT D o).kheap 2 = some (.endpoint .idleEP) ∧
    (lT D o).kheap 4 = some (.cnode 1 csF) ∧ (lT D o).kheap 7 = some (.schedContext scT 0) := by simp [lT, tmF, uL, u0, updK_kheap]

theorem lT_TmS (D : Word64) (hD : D ≠ 0) (o : Notification) : TmS cU (lT D o) := ⟨(lT_k D o).2.2.2, (lT_k D o).1, rfl, rfl, rfl, rfl, hD, rfl, rfl⟩

theorem lT_pair (D : Word64) (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv wAagS (lT D o) (lT D o') ∧ AffectsEquiv wAagS ExL.lo (lT D o) (lT D o') ∧ lT D o ≠ lT D o' :=
  ⟨((ReadsEquiv.refl wAagS (uL D)).write_unobs (NonArch.notification o) (NonArch.notification o') not_read3).tmF,
    ((AffectsEquiv.refl wAagS ExL.lo (uL D)).write_unobs (NonArch.notification o) (NonArch.notification o')
      (fun h => not_read3 (by have := gD_reads (d := wAagS.objAbs 3) h.2; simp [wAagS] at this))).tmF,
    fun h => hne (by
      have := congrArg (fun σ : State DetExt => σ.kheap 3) h
      simp [lT, tmF, uL, u0, updK_kheap] at this
      exact this)⟩

/-! ### The five objects, the caps, `PasRefined` -/

abbrev LoS (x : ObjRef) : Prop := x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 7

theorem lo_S {p : ObjRef} (hp : LoS p) : wAagS.objAbs p = ExL.lo := if_neg (by rcases hp with rfl | rfl | rfl | rfl <;> decide)

theorem lT_obj {D : Word64} {o : Notification} {p : ObjRef} {ko : KernelObject} (hk : (lT D o).kheap p = some ko) :
    (p = 1 ∧ ko = .tcb (tLc cU)) ∨ (p = 2 ∧ ko = .endpoint .idleEP) ∨ (p = 3 ∧ ko = .notification o) ∨ (p = 4 ∧ ko = .cnode 1 csF) ∨
      (p = 7 ∧ ko = .schedContext scT 0) := by
  simp only [lT, tmF, uL, u0, updK_kheap, Function.update_apply] at hk
  split_ifs at hk <;> simp_all

def tL (st : ThreadState) : Tcb := { tLc cU with tcbState := st }

/-- The live heap with the thread `1` in state `st` (`running` before the call, `restart` inside it). -/
def lR (D : Word64) (o : Notification) (st : ThreadState) : State DetExt := updK (lT D o) 1 (.tcb (tL st))

theorem lR_run (D : Word64) (o : Notification) : lR D o .running = lT D o := updK_same (lT_k D o).1

theorem lR_obj {D : Word64} {o : Notification} {st : ThreadState} {p : ObjRef} {ko : KernelObject} (hk : (lR D o st).kheap p = some ko) :
    (p = 1 ∧ ko = .tcb (tL st)) ∨ (p = 2 ∧ ko = .endpoint .idleEP) ∨ (p = 3 ∧ ko = .notification o) ∨ (p = 4 ∧ ko = .cnode 1 csF) ∨
      (p = 7 ∧ ko = .schedContext scT 0) := by
  by_cases hp : p = 1
  · subst hp
    simp [lR, updK_kheap] at hk
    exact Or.inl ⟨rfl, hk.symm⟩
  · have e : (lR D o st).kheap p = (lT D o).kheap p := by simp only [lR, updK_kheap]; exact Function.update_of_ne hp _ _
    rw [e] at hk
    rcases lT_obj hk with ⟨h, -⟩ | h | h | h | h
    · exact absurd h hp
    all_goals tauto

theorem lR_tcb {D : Word64} {o : Notification} {st : ThreadState} {p : ObjRef} {x : Tcb} (hk : (lR D o st).kheap p = some (.tcb x)) : p = 1 ∧ x = tL st := by
  rcases lR_obj hk with ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
  · exact ⟨rfl, KernelObject.tcb.inj e⟩
  all_goals cases e

theorem lR_caps {D : Word64} {o : Notification} {st : ThreadState} {sl : CslotPtr} {c : Cap} (h : capsOfState (lR D o st) sl = some c) :
    (sl.1 = 1 ∨ sl.1 = 4) ∧ (c = .nullCap ∨ c = cU ∨ c = capU) := by
  unfold capsOfState at h
  rcases hk : (lR D o st).kheap sl.1 with _ | ko
  · rw [hk] at h; cases h
  · rw [hk] at h
    rcases lR_obj hk with ⟨e1, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨e1, rfl⟩ | ⟨-, rfl⟩
    · simp only [capOf, tcbCnodeMap, Function.update_apply] at h
      split_ifs at h <;> simp_all [tL, tLc, tLo, tcbF, defaultTcb, ExtTcb.default]
    · simp [capOf] at h
    · simp [capOf] at h
    · simp only [capOf, csF] at h
      split_ifs at h <;> simp_all [capU]
    · simp [capOf] at h

theorem lR_objs {D : Word64} {o : Notification} {st : ThreadState} (hst : st = .running ∨ st = .restart) (ho : o.ntfnSc = none) {x y : ObjRef} {a : Auth} (h : StateObjsToPolicy (lR D o st) x a y) : LoS x ∧ LoS y := by
  have tc : ∀ t (z : Tcb), tcbOf (lR D o st) t = some z → t = 1 ∧ z = tL st := fun t z hz => lR_tcb (kheap_of_tcbOf hz)
  have na : ∀ {p : ObjRef} {ko : KernelObject}, (lR D o st).kheap p = some ko → (∀ z, ko ≠ .archObj z) ∧ (∀ z, ko ≠ .reply z) := fun hk => by
    rcases lR_obj hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  have cdn : ∀ sl sl', (lR D o st).cdt sl' ≠ some sl := fun sl sl' hc => by
    have e : (lR D o st).cdt sl' = none := rfl
    rw [e] at hc; cases hc
  rcases h with ⟨ptr, cap, oref, a, h1, h2, -⟩ | ⟨ptr, cap, oref, h1, h2⟩ | ⟨oref, oref', sx, a, h1, h2⟩ | ⟨oref, oref', a, ⟨z, hz, hb⟩, -⟩ | ⟨sl, sl', hc⟩ |
    ⟨sl, sl', hc⟩ | ⟨t, v, ⟨z, hz, hv⟩⟩ | ⟨v, t, ⟨vc, hk, -⟩⟩ | ⟨t, v, ⟨z, hz, hv⟩⟩ | ⟨v, t, ⟨vc, hk, -⟩⟩ | ⟨sc, t, ⟨z, n, hk, hs⟩⟩ | ⟨t, sc, ⟨z, hz, hs⟩⟩ |
    ⟨n, sc, ⟨z, hk, hs⟩⟩ | ⟨ptr, r, t, a, ⟨r', hc, -⟩⟩ | ⟨sc, r, ⟨z, n, hk, hr⟩⟩ | ⟨r, t, ⟨z, hk, -⟩⟩ | ⟨p, p', a, ⟨sh, ko, -, hk, he⟩⟩ | ⟨sc, t, ⟨z, n, hk, hs⟩⟩
  · obtain ⟨hp, hc⟩ := lR_caps h1
    rcases hc with rfl | rfl | rfl
    · simp [objRefsAc, objRefs] at h2
    all_goals simp [objRefsAc, objRefs, cU, capU] at h2
    all_goals subst h2
    all_goals refine ⟨by rcases hp with e | e <;> simp [LoS, e], by simp [LoS]⟩
  · obtain ⟨-, hc⟩ := lR_caps h1
    rcases hc with rfl | rfl | rfl <;> simp [untypedRange, cU, capU] at h2
  · unfold tcbStates at h1
    rcases hq : tcbOf (lR D o st) x with _ | z
    · simp [hq] at h1
    · obtain ⟨-, rfl⟩ := tc _ _ hq
      obtain rfl : (tL st).tcbState = sx := by simpa [hq] using h1
      rcases hst with rfl | rfl <;> simp [tcbStToAuth, tL, tLc, tLo, tcbF, defaultTcb] at h2
  · obtain ⟨-, rfl⟩ := tc _ _ hz; simp [tL, tLc, tLo, tcbF, defaultTcb] at hb
  · exact absurd hc (cdn _ _)
  · exact absurd hc (cdn _ _)
  · obtain ⟨-, rfl⟩ := tc _ _ hz; simp [tL, tLc, tLo, tcbF, defaultTcb, defaultArchTcb] at hv
  · exact absurd rfl ((na hk).1 _)
  · obtain ⟨-, rfl⟩ := tc _ _ hz; simp [tL, tLc, tLo, tcbF, defaultTcb, ExtTcb.default] at hv
  · exact absurd rfl ((na hk).1 _)
  · rcases lR_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨rfl, e⟩ <;> cases e
    simp [scT] at hs; exact ⟨by simp [LoS], by simp [LoS, ← hs]⟩
  · obtain ⟨rfl, rfl⟩ := tc _ _ hz
    simp [tL, tLc, tLo, tcbF, defaultTcb] at hs; exact ⟨by simp [LoS, ← hs], by simp [LoS]⟩
  · rcases lR_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    rw [ho] at hs; cases hs
  · obtain ⟨-, hc'⟩ := lR_caps hc
    rcases hc' with e | e | e <;> simp [cU, capU] at e
  · rcases lR_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    simp [scT] at hr
  · exact absurd rfl ((na hk).2 _)
  · rcases lR_obj hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [VsEdge, PoolEnt, PteIn] at he
  · rcases lR_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    simp [scT] at hs

theorem lR_refined (D : Word64) (o : Notification) (st : ThreadState) (hst : st = .running ∨ st = .restart) (ho : o.ntfnSc = none) : PasRefined wAagS (lR D o st) where
  wf := wAagS_wfNI.wfAll ExL.lo (Or.inl ⟨1, lo_obj (Or.inl rfl)⟩)
  irqMap i := by show wAagS.objAbs 100 = wAagS.irqAbs i; simp [wAagS, wAag]; decide
  domMap p t hk := by
    obtain ⟨rfl, rfl⟩ := lR_tcb (D := D) (o := o) (st := st) hk
    rw [lo_obj (Or.inl rfl)]
    show ExL.lo ∈ wAagS.domainAbs loD
    simp [wAagS, lo_ne_hi]
  objs x a y h := by
    obtain ⟨hx, hy⟩ := lR_objs hst ho h
    rw [lo_S hx, lo_S hy]
    show (ExL.lo, a, ExL.lo) ∈ gD
    rfl
  asids l a l' h := by
    rcases h with ⟨ptr, a, asid, h1, -⟩ | ⟨asid, pp, h1, -⟩ | ⟨asid, pp, root, h1, -⟩
    · rcases (lR_caps h1).2 with e | e | e <;> simp [cU, capU] at e
    all_goals cases h1
  irqs l a l' h := by
    rcases h with ⟨ptr, cap, irq, h1, h2⟩
    rcases (lR_caps h1).2 with rfl | rfl | rfl <;> simp [capIrqsControlled, cU, capU] at h2
  replyCapLabel sl r rr h := by rcases (lR_caps h).2 with e | e | e <;> simp [cU, capU] at e
  recvReplyLabel t x ep r pl hk hs := by
    obtain ⟨-, rfl⟩ := lR_tcb (D := D) (o := o) (st := st) hk
    rcases hst with rfl | rfl <;> cases hs
  replyGrantLabel sl r rr h _ := by rcases (lR_caps h).2 with e | e | e <;> simp [cU, capU] at e

/-! ### The generalised contexts -/

theorem rdCtx_rdK' {aag : PASA ExL} (wf : PolicyWfNI aag) (l : ExL) : RdCtx aag l (fun σ => RdK aag (trunc σ)) where
  wf := wf
  good c σ y hy hp hk hpre := rdCtx_good_of_hFnArch (finOk_rdK _) (finStable_rdK _) hFnArch c σ y hy hp hk hpre
  fin cap σ slot hp hk hh hc ho x hx := rdCtx_fin_of_hFnArch (finOk_rdK _) hFnArch cap σ slot hp hk hh hc ho x hx
  setCap σ c slot x hp hk hz hc ho hx := rdCtx_setCap_of_trunc (finStable_rdK _) σ c slot x hp hk hz hc ho hx
  pp σ y hp hk hy := rdCtx_pp_of_trunc (finStable_rdK _) σ y hp hk hy
  silc σ q cap hk hc _ := by
    intro q' cap' hq' hint
    have hm : (cap', σ) ∈ ((getCap q' : SMonad DetExt Cap) σ).1 := by rw [hq']; exact Set.mem_singleton _
    have hq2 : capsOfState σ q' = some cap' := (getCap_memC hm).1
    rcases hk.1 q' cap' hq2 with rfl | ⟨-, hr⟩
    · exfalso; apply hint
      have h0 : genObjRefs Cap.nullCap = ∅ := by
        ext x; simp [genObjRefs, objRefs, capIrqs, capIrqOpt, archGenRefs, archCapSetMap]
      rw [h0]; exact Set.inter_empty _
    · exact hr
  curSc σ hk := hk.2
  fc s t cap fin slot hI hAf ps pt ks kt ho hcap x hx y hy := by
    have himp : ¬ ImpureFin cap fin := by
      rcases ks.1 slot cap hcap with rfl | ⟨⟨p, b, n, rfl⟩, -⟩ <;> simp [ImpureFin, ArmCap, ArchCapP]
    obtain ⟨v, hv⟩ := finaliseCap_pure himp
    have ex := hv s x hx
    have ey := hv t y hy
    subst ex ey
    exact ⟨rfl, hI, hAf⟩

/-- `FfCtx` on the narrow `RdK` states of any policy (`ConfWitTopFull.ffCtx_rdK`). -/
theorem ffCtx_rdK' {aag : PASA ExL} : FfCtx aag (fun σ => RdK aag (trunc σ)) where
  ep σ hk q r b g h _ := by rcases hk.1 q _ h with e | ⟨⟨p, b', n, e⟩, _⟩ <;> cases e
  ntfn σ hk q n b rs h _ := by rcases hk.1 q _ h with e | ⟨⟨p, b', n', e⟩, _⟩ <;> cases e
  reply σ hk q r rs h _ := by rcases hk.1 q _ h with e | ⟨⟨p, b', n', e⟩, _⟩ <;> cases e

/-! ### The live evaluation of `handleInvocation` -/

abbrev mL : MessageInfo := dataToMessageInfo ((tLc cU).tcbArch.tcbContext.userRegs msg_info_register)
abbrev aL : CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef := (slotU, capU, [], none)

theorem hr_L {σ : State DetExt} (hk1 : σ.kheap 1 = some (.tcb (tLc cU))) :
    (lookupSlotForThread (Z := DetExt) 1 (dataToCptr 0)).run σ = ({(.ok (slotU, []), σ)}, False) := by
  rw [lookupSlotForThread_eqD hk1]
  show (resolveAddressBits' (Z := DetExt) (.cnodeCap 4 1 gU, dataToCptr 0)).run σ = _
  rw [resolve_leafD (by simp [gU]) (by decide) (by decide) (by decide)]
  have : (4, (((dataToCptr 0).drop gU.length).take 1)) = slotU := by decide
  rw [this]

theorem hgc_L {σ : State DetExt} (hk4 : σ.kheap 4 = some (.cnode 1 csF)) : getCap (Z := DetExt) slotU σ = ({(capU, σ)}, False) :=
  getCap_cnodeD hk4 csF_wf (by simp [csF, capU])

theorem capsU_L {σ : State DetExt} (hk4 : σ.kheap 4 = some (.cnode 1 csF)) : capsOfState σ slotU = some capU := by
  unfold capsOfState
  show (match σ.kheap 4 with | some ko => capOf ko [false] | none => none) = _
  rw [hk4]; simp [capOf, csF, capU]

theorem lcs_L {σ : State DetExt} (hk1 : σ.kheap 1 = some (.tcb (tLc cU))) (hk4 : σ.kheap 4 = some (.cnode 1 csF)) :
    (lookupCapAndSlot (Z := DetExt) 1 cp0 : LFMonad DetExt (Cap × CslotPtr)).run σ = ({(Except.ok (capU, slotU), σ)}, False) := by
  unfold lookupCapAndSlot
  rw [run_bind_okA (hr_L hk1)]
  dsimp only
  rw [run_bind_okA (run_liftEA (hgc_L hk4))]
  rfl

theorem front_L {σ : State DetExt} (hk1 : σ.kheap 1 = some (.tcb (tLc cU))) (hk4 : σ.kheap 4 = some (.cnode 1 csF)) :
    (frontM 1 cp0 mL : FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)).run σ = ({(.ok aL, σ)}, False) := by
  have hl1 := lcs_okD (ofBl (dataToCptr 0)) (hr_L hk1) (hgc_L hk4)
  have hb : lookupIpcBuffer (Z := DetExt) false 1 σ = ({(none, σ)}, False) := by
    rw [lookupIpcBuffer_eqAD hk1 false]; simp [ipcBufOfA, tLc, tLo, tcbF, defaultTcb]
  have hg : getExtraCptrs (Z := DetExt) none mL σ = ({([], σ)}, False) := rfl
  have hl : (lookupExtraCaps (Z := DetExt) 1 none mL).run σ = ({(.ok [], σ)}, False) := by
    unfold lookupExtraCaps
    rw [run_bind_okA (run_liftEA hg)]
    rfl
  unfold frontM
  rw [run_bind_okA hl1]
  try dsimp only
  rw [run_bind_okA (run_liftEA hb)]
  try dsimp only
  rw [run_bind_okA hl]
  rfl

theorem dec_L {σ : State DetExt} (hk1 : σ.kheap 1 = some (.tcb (tLc cU))) :
    (decStep false cp0 1 mL aL : SEMonad DetExt Invocation).run σ = ({(.ok operE, σ)}, False) := by
  have hal : ∀ sb, (none : Option ObjRef) = some sb → ∀ k, k < 128 → (bufAddrA sb k).toNat % 8 = 0 := fun sb h => nomatch h
  unfold decStep
  rw [run_bind_okA (run_liftEA (getMrs_eqAD hk1 none hal mL))]
  try dsimp only
  unfold decodeInvocation
  simp only [aL, capU, operE, rwF]
  rw [if_pos (by simp [AllowSend])]
  have h : ∀ i, i = operE → ExceptT.run (NonDetE.returnOk i : SEMonad DetExt Invocation) σ = ({(.ok operE, σ)}, False) := fun i hi => by
    subst hi; rfl
  apply h
  simp [operE, rwF]

theorem sch_L {σ : State DetExt} (h : TmS cU σ) {st : ThreadState} (hst : st = .running ∨ st = .restart) :
    schedulable 1 (updK σ 1 (.tcb (tL st))) = true := by
  have h1 : (updK σ 1 (.tcb (tL st))).kheap 1 = some (.tcb (tL st)) := by simp [updK_kheap]
  have h7 : (updK σ 1 (.tcb (tL st))).kheap 7 = some (.schedContext scT 0) := by simpa [updK_kheap] using h.k7
  have hq : (updK σ 1 (.tcb (tL st))).releaseQueue = [] := h.rq
  have h7' : σ.kheap 7#64 = some (.schedContext scT 0) := h.k7
  simp only [schedulable, optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, Fl4SpecA64.tcbOf, scsOf, scsOfKh, Fl4SpecA64.scOf, h1, hq]
  rcases hst with rfl | rfl <;> simp [runnable, scActive, activeSc, scT, tL, tLc, tLo, tcbF, h7, h7']

theorem stsAct_id {σ : State DetExt} {t : ObjRef} (h : schedulable t σ = true) : stsAct σ t = σ := by
  unfold stsAct; rw [if_neg (fun hh => hh.2.2 h)]

theorem tail_L {σ : State DetExt} (h : TmS cU σ) : (hiTail 1 false [] : SMonad DetExt Unit) (updK σ 1 (.tcb (tL .restart))) = ({((), σ)}, False) := by
  have hr1 : (updK σ 1 (.tcb (tL .restart))).kheap 1 = some (.tcb (tL .restart)) := by simp [updK_kheap]
  have e : updK (updK σ 1 (.tcb (tL .restart))) 1 (.tcb {tL .restart with tcbState := .running}) = σ := by
    rw [updK_updK]; exact updK_same h.k1
  have s3 : schedulable 1 σ = true := by have := ts_sched h; rwa [h.cur] at this
  unfold hiTail getThreadState
  rw [nd_bind_one (threadGet_eqAD _ hr1)]
  show (Fl4Spec.NonDet.when false (replyFromKernel 1 (0, [])) >>= fun _ => setThreadState 1 .running) _ = _
  rw [show (Fl4Spec.NonDet.when false (replyFromKernel (Z := DetExt) 1 (0, []))) = pure () from rfl, nd_pure_bind']
  rw [setThreadState_eq .running hr1, e, stsAct_id s3]

theorem hi_L {σ : State DetExt} (h : TmS cU σ) (hk2 : σ.kheap 2 = some (.endpoint .idleEP)) (hk4 : σ.kheap 4 = some (.cnode 1 csF)) :
    (handleInvocation false false false false cp0 : PMonad DetExt Unit).run σ = ({(.ok (), σ)}, False) := by
  have e1 : stsAct (updK σ 1 (.tcb {tLc cU with tcbState := .restart})) 1 = updK σ 1 (.tcb (tL .restart)) := stsAct_id (sch_L h (Or.inr rfl))
  have hk2' : (updK σ 1 (.tcb (tL .restart))).kheap 2 = some (.endpoint .idleEP) := by simpa [updK_kheap] using hk2
  rw [handleInvocation_eq]
  rw [run_bind_okA (run_liftEA (rfl : (NonDet.gets fun s : State DetExt => s.curThread) σ = ({(σ.curThread, σ)}, False)))]
  try dsimp only
  rw [h.cur]
  rw [run_bind_okA (runWP (by rw [getMessageInfo_eqAD h.k1] : getMessageInfo (Z := DetExt) 1 σ = ({(mL, σ)}, False)))]
  try dsimp only
  unfold syscall
  rw [run_bind_okA (runWP (m := ExceptT.run (frontM 1 cp0 mL)) (front_L h.k1 hk4))]
  try dsimp only
  rw [run_bind_okA (runWP (m := ExceptT.run (decStep false cp0 1 mL aL)) (dec_L h.k1))]
  try dsimp only
  unfold finM
  rw [run_bind_okD (runWP (setThreadState_eq .restart h.k1))]
  try dsimp only
  rw [e1]
  rw [run_bind_okA (perf_ep_eval hk2')]
  exact runWP (tail_L h)

/-! ### The single-state premises on the live states -/

/-- The facts the live premises read off a state of the family (`σ` the state after `updateTimeStamp`, `σr` the one inside the call, with the thread in state `restart`). -/
structure LiveS (σ : State DetExt) : Prop where
  tm : TmS cU σ
  k2 : σ.kheap 2 = some (.endpoint .idleEP)
  k4 : σ.kheap 4 = some (.cnode 1 csF)
  tcbs : ∀ p x, σ.kheap p = some (.tcb x) → p = 1 ∧ x = tLc cU
  refR : PasRefined wAagS σ
  refS : PasRefined wAagS (updK σ 1 (.tcb (tL .restart)))
  caps : ∀ sl c, capsOfState σ sl = some c → (sl.1 = 1 ∨ sl.1 = 4) ∧ (c = .nullCap ∨ c = cU ∨ c = capU)
  capsR : ∀ sl c, capsOfState (updK σ 1 (.tcb (tL .restart))) sl = some c → (sl.1 = 1 ∨ sl.1 = 4) ∧ (c = .nullCap ∨ c = cU ∨ c = capU)
  tkS : TcbOk wAagS σ
  tkR : TcbOk wAagS (updK σ 1 (.tcb (tL .restart)))

theorem tk_L {σ : State DetExt} (hk7 : σ.kheap 7 = some (.schedContext scT 0)) (ht : ∀ p x, σ.kheap p = some (.tcb x) → p = 1 ∧ ∃ st, x = tL st) :
    TcbOk wAagS σ := fun p x sc hp hs => by
  obtain ⟨-, st, rfl⟩ := ht p x hp
  obtain rfl : sc = 7 := (Option.some.inj hs).symm
  exact ⟨fun _ => canRead_lo (Or.inr rfl), scT, 0, hk7, rfl⟩

theorem qcap_L {σ : State DetExt} (hc : ∀ sl c, capsOfState σ sl = some c → (sl.1 = 1 ∨ sl.1 = 4) ∧ (c = .nullCap ∨ c = cU ∨ c = capU))
    (hk2 : σ.kheap 2 = some (.endpoint .idleEP)) : AcInvQcapA σ where
  epCap sl p b r _ h1 := by
    rcases (hc _ _ h1).2 with h | h | h
    · cases h
    · cases h
    · obtain ⟨rfl, -, -⟩ := Cap.endpointCap.inj h
      exact ⟨.idleEP, hk2, fun u hu => by simp [Endpoint.epQueue] at hu⟩
  ntfnCap sl p b r _ h1 := by rcases (hc _ _ h1).2 with h | h | h <;> simp [cU, capU] at h
  replyCap sl r rr _ h1 := by rcases (hc _ _ h1).2 with h | h | h <;> simp [cU, capU] at h

theorem liveS (D : Word64) (hD : MIN_BUDGET < D) (o : Notification) (ho : o.ntfnSc = none) : LiveS (tsF (lT D o)) := by
  have hD0 : D ≠ 0 := fun h0 => by rw [h0] at hD; simp [BitVec.lt_def] at hD
  have tm := tsF_TmS (lT_TmS D hD0 o) hD rfl
  have tcb1 : ∀ {st : ThreadState} {p : ObjRef} {x : Tcb}, (lR D o st).kheap p = some (.tcb x) → p = 1 ∧ x = tL st := fun hk => lR_tcb hk
  have tcbs : ∀ p x, (tsF (lT D o)).kheap p = some (.tcb x) → p = 1 ∧ x = tLc cU := fun p x hk => lR_tcb (st := .running) (by rw [lR_run]; exact hk)
  have cd : ∀ s s', (tsF (lT D o)).cdt s' = some s → False := fun s s' hc => by have e : (tsF (lT D o)).cdt s' = none := rfl; rw [e] at hc; cases hc
  have hk7 : (updK (tsF (lT D o)) 1 (.tcb (tL .restart))).kheap 7 = some (.schedContext scT 0) := (lT_k D o).2.2.2
  exact
    { tm := tm, k2 := (lT_k D o).2.1, k4 := (lT_k D o).2.2.1, tcbs := tcbs
      refR := by
        have := lR_refined D o .running (Or.inl rfl) ho
        rw [lR_run] at this
        exact this.of_sameHeap rfl rfl rfl (fun s s' hc => cd s s' hc |>.elim)
      refS := (lR_refined D o .restart (Or.inr rfl) ho).of_sameHeap rfl rfl rfl (fun s s' hc => cd s s' hc |>.elim)
      caps := fun sl c hc => lR_caps (st := .running) (by rw [lR_run]; exact hc)
      capsR := fun sl c hc => lR_caps (st := .restart) hc
      tkS := tk_L (lT_k D o).2.2.2 (fun p x hk => ⟨(tcbs p x hk).1, .running, (tcbs p x hk).2⟩)
      tkR := tk_L hk7 (fun p x hk => ⟨(tcb1 (st := .restart) hk).1, .restart, (tcb1 (st := .restart) hk).2⟩) }

theorem top_L {σ : State DetExt} (L : LiveS σ) : TopInv wAagS σ where
  refined := L.refR
  inv := qcap_L L.caps L.k2
  own := by rw [L.tm.cur]; exact lo_obj (Or.inl rfl)
  curTcb := ⟨tLc cU, by rw [L.tm.cur]; exact L.tm.k1⟩
  swOk := swOk_of_rct L.tm.act

abbrev Kd' : State DetExt → Prop := fun σ => RdK wAagS (trunc σ)

/-- `hKe` of `rr7` / `rr8` on `Kd'`: vacuous, `RdK` admits only null caps and Zombies, so no endpoint cap. -/
theorem hKe_of_Kd : ∀ σ : State DetExt, Kd' σ → ∀ (q : CslotPtr) (r : ObjRef) (b : Badge) (g : CapRights), capsOfState σ q = some (.endpointCap r b g) →
    wAagS.objAbs q.1 = wAagS.subject → wAagS.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv wAagS r σ z.epQueue := fun σ hK q r b g hc _ => by
  rcases hK.1 q (.endpointCap r b g) hc with h | ⟨⟨_, _, _, h⟩, -⟩ <;> cases h

theorem restartS_L {σ : State DetExt} (L : LiveS σ) : restartS σ 1 (tLc cU) = updK σ 1 (.tcb (tL .restart)) := stsAct_id (sch_L L.tm (Or.inr rfl))

theorem finS_L {σ : State DetExt} (L : LiveS σ) : FinS wAagS Kd' (fun _ _ => False) false false false 1 operE σ := by
  have hk1 : (updK σ 1 (.tcb (tL .restart))).kheap 1 = some (.tcb (tL .restart)) := by simp [updK_kheap]
  have hk2 : (updK σ 1 (.tcb (tL .restart))).kheap 2 = some (.endpoint .idleEP) := by simpa [updK_kheap] using L.k2
  have hk4 : (updK σ 1 (.tcb (tL .restart))).kheap 4 = some (.cnode 1 csF) := by simpa [updK_kheap] using L.k4
  have own : wAagS.objAbs 1 = wAagS.subject := lo_obj (Or.inl rfl)
  refine ⟨tLc cU, L.tm.k1, L.tkS, own, ⟨?_, ?_⟩⟩
  · rw [restartS_L L]
    show EpArmPre wAagS 2 false false false false false (updK σ 1 (.tcb (tL .restart)))
    unfold EpArmPre
    have hcur : (updK σ 1 (.tcb (tL .restart))).curThread = 1 := L.tm.cur
    rw [hcur]
    refine ⟨own, rwF, by simp [rwF], ⟨L.refS, qcap_L L.capsR hk2, ⟨slotU, 0, ?_, Or.inr ⟨1, csF, hk4, csF_wf⟩, lo_S (by simp [LoS, slotU])⟩, ⟨tL .restart, hk1⟩⟩, ?_⟩
    · exact capsU_L hk4
    · rw [if_neg (by decide)]
      exact Or.inr (Or.inr ⟨rfl, ⟨.idleEP, hk2⟩, fun q hq => by rw [hk2] at hq; cases hq; exact Or.inl rfl⟩)
  · intro y hy r hr
    rw [restartS_L L] at hy
    have e : (performInvocation false false false operE : PMonad DetExt (List Data)) (updK σ 1 (.tcb (tL .restart))) =
        ({(.ok [], updK σ 1 (.tcb (tL .restart)))}, False) := perf_ep_eval hk2
    rw [e] at hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    obtain rfl : ([] : List Data) = r := Except.ok.inj hr
    exact ⟨L.tkR, tL .restart, hk1, fun p hp q hq => by simp [mrPairs] at hq⟩

theorem cptr_L {σ : State DetExt} (L : LiveS σ) {cptr : CapRef} (hm : (cptr, σ) ∈ ((getCapReg cap_register : SMonad DetExt CapRef) σ).1) : cptr = cp0 := by
  rw [capReg_ev L.tm.k1 L.tm.cur] at hm
  exact (Prod.mk.inj (Set.mem_singleton_iff.mp hm)).1

theorem hiTop_L {σ : State DetExt} (L : LiveS σ) : HiTop wAagS Kd' (fun _ _ => False) false false false false cp0 σ := by
  have hk : σ.kheap σ.curThread = some (.tcb (tLc cU)) := by rw [L.tm.cur]; exact L.tm.k1
  have nobuf : ∀ b, ipcBufOfA false (tLc cU) = some b → False := fun b hb => by simp [ipcBufOfA, tLc, tLo, tcbF, defaultTcb] at hb
  refine ⟨mL, ?_⟩
  exact
    { cur := rfl
      di :=
        { refined := L.refR, qcap := qcap_L L.caps L.k2, own := by rw [L.tm.cur]; exact lo_obj (Or.inl rfl), thread := ⟨tLc cU, hk⟩
          send := fun ep R cg cgr hcp _ => by
            obtain ⟨sl, b, hcap, -, -⟩ := hcp.cap
            rcases (L.caps _ _ hcap).2 with h | h | h
            · cases h
            · cases h
            · obtain ⟨rfl, -, -⟩ := Cap.endpointCap.inj h
              rw [if_neg (by decide)]
              exact Or.inr (Or.inr ⟨rfl, ⟨.idleEP, L.k2⟩, fun q hq => by rw [L.k2] at hq; cases hq; exact Or.inl rfl⟩)
          ntfn := fun sl n b R hh _ => by rcases (L.caps _ _ hh.cap).2 with h | h | h <;> simp [cU, capU] at h
          reply := fun sl r R hh => by rcases (L.caps _ _ hh.cap).2 with h | h | h <;> simp [cU, capU] at h
          noSwitch := fun p hp => by rw [L.tm.act] at hp; cases hp }
      tk := L.tkS
      tcb := ⟨tLc cU, hk, rfl, fun b hb => (nobuf b hb).elim⟩
      bound := fun sl sc scp sc' n t hh _ _ => by rcases (L.caps _ _ hh.cap).2 with h | h | h <;> simp [cU, capU] at h
      flt := fun f hf => by
        rw [L.tm.cur] at hf
        have hf2 : (Except.error f, σ) ∈ ((frontM 1 cp0 mL : FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)).run σ).1 := hf
        rw [front_L L.tm.k1 L.k4] at hf2
        cases (Prod.mk.inj (Set.mem_singleton_iff.mp hf2)).1
      err := fun e => ⟨tLc cU, hk, fun p hp => (nobuf p hp).elim⟩
      fin := fun a oper hf hd => by
        rw [L.tm.cur] at hf hd ⊢
        have hf2 : (Except.ok a, σ) ∈ ((frontM 1 cp0 mL : FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)).run σ).1 := hf
        rw [front_L L.tm.k1 L.k4] at hf2
        obtain rfl : a = aL := Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.mp hf2)).1
        have hd2 : (Except.ok oper, σ) ∈ ((decStep false cp0 1 mL aL : SEMonad DetExt Invocation).run σ).1 := hd
        rw [dec_L L.tm.k1] at hd2
        obtain rfl : oper = operE := Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.mp hd2)).1
        exact finS_L L }

theorem dr_L {σ τ : State DetExt} (L : LiveS σ) : DecRel wAagS σ.curThread cp0 σ τ where
  fin sl th hcp := by rcases (L.caps _ _ hcp).2 with h | h | h <;> simp [cU, capU] at h
  arch slot cap hl label args ci a ex hcap _ := by
    rw [L.tm.cur] at hl
    have hl2 : (Except.ok (cap, slot), σ) ∈ ((lookupCapAndSlot (Z := DetExt) 1 cp0 : LFMonad DetExt (Cap × CslotPtr)).run σ).1 := hl
    rw [lcs_L L.tm.k1 L.k4] at hl2
    have hc := Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.mp hl2)).1
    rw [hcap] at hc
    simp [capU] at hc

theorem inv_L {σ τ : State DetExt} (Ls : LiveS σ) (Lt : LiveS τ) : InvPre wAagS ExL.lo Kd' (fun _ _ => False) false false false false cap_register σ τ :=
  ⟨top_L Ls, fun cptr hm => by
    obtain rfl := cptr_L Ls hm
    exact ⟨hiTop_L Ls, hiTop_L Lt, dr_L Ls⟩⟩

/-! ### The witness -/

theorem chq_L (D : Word64) (hD : MIN_BUDGET < D) (o : Notification) (ho : o.ntfnSc = none) : ChQ wAagS ExL.lo (tsF (lT D o)) where
  dom := (awInv_of (liveS D hD o ho).tm (liveS D hD o ho).tcbs).dom
  qdom d p t hq := absurd hq (by simp [tsF, clkSet, lT, tmF, uL, u0, updK])
  sw := ⟨rfl, fun a x hk => by obtain ⟨rfl, rfl⟩ := (liveS D hD o ho).tcbs a x hk; exact rfl⟩
  fpu x hx := by cases hx
  idle := silent_idle

theorem lT_ref (D : Word64) (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (lT D o) := by
  have := lR_refined D o .running (Or.inl rfl) ho
  rwa [lR_run] at this

theorem callKernel_live_witness_D (D : Word64) (hD : MIN_BUDGET < D) (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PolicyWfNI wAagS ∧ ReadsEquiv wAagS (lT D o) (lT D o') ∧ AffectsEquiv wAagS ExL.lo (lT D o) (lT D o') ∧ lT D o ≠ lT D o' ∧
    ∃ a ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (lT D o)).1,
    ∃ b ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (lT D o')).1,
      ReadsEquiv wAagS a.2 b.2 ∧ AffectsEquiv wAagS ExL.lo a.2 b.2 ∧ a.2 ≠ b.2 := by
  obtain ⟨hI, hA, hn⟩ := lT_pair D o o' hne
  have hD0 : D ≠ 0 := fun h0 => by rw [h0] at hD; simp [BitVec.lt_def] at hD
  have h := lT_TmS D hD0 o
  have h' := lT_TmS D hD0 o'
  have L := liveS D hD o ho
  have L' := liveS D hD o' ho'
  have hE : ERun wAagS ExL.lo (handleEvent (.syscallEvent .sysNBSend) : PMonad DetExt Unit) (lT D o) (lT D o') :=
    syscallEvent_rr wAagS ExL.lo (rdCtx_rdK' wAagS_wfNI _) ffCtx_rdK' (hw_bot _) hI hA .sysNBSend (cbr_T L.tm L.tcbs)
      (fun u hu => by rw [L.tm.cons] at hu; rw [ts_cm L'.tm u hu]; exact ts_post L'.tm L'.tcbs)
      (fun r hr r' hr' _ => by
        rw [(ts_cbr L.tm r).1 hr, (ts_cbr L'.tm r').1 hr']
        exact inv_L L L')
  obtain ⟨m1, m2, hI', hA'⟩ := callKernel_gen h h' hD hD rfl rfl L.tcbs L'.tcbs (hi_L L.tm L.k2 L.k4) (hi_L L'.tm L'.k2 L'.k4)
    (chq_L D hD o ho) (chq_L D hD o' ho') rfl rfl rfl hE
  refine ⟨wAagS_wfNI, hI, hA, hn, _, m1, _, m2, hI', hA', fun he => hne ?_⟩
  have := congrArg (fun σ : State DetExt => σ.kheap 3) he
  simp [tsF, clkSet, lT, tmF, uL, u0, updK_kheap] at this
  exact this

/-- **The live witness at the concrete domain time `maxTime`**: both states are `PasRefined`, the CNode `4` holds the live endpoint cap `capU` (so `handleInvocation` decodes and performs `invokeEndpoint`),
and the two `callKernel (.syscallEvent .sysNBSend)` runs have outcomes that are `ReadsEquiv` / `AffectsEquiv` and differ. -/
theorem callKernel_live_witness (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PasRefined wAagS (lT maxTime o) ∧ PasRefined wAagS (lT maxTime o') ∧ capsOfState (lT maxTime o) slotU = some capU ∧
    PolicyWfNI wAagS ∧ ReadsEquiv wAagS (lT maxTime o) (lT maxTime o') ∧ AffectsEquiv wAagS ExL.lo (lT maxTime o) (lT maxTime o') ∧ lT maxTime o ≠ lT maxTime o' ∧
    ∃ a ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (lT maxTime o)).1,
    ∃ b ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (lT maxTime o')).1,
      ReadsEquiv wAagS a.2 b.2 ∧ AffectsEquiv wAagS ExL.lo a.2 b.2 ∧ a.2 ≠ b.2 :=
  ⟨lT_ref _ o ho, lT_ref _ o' ho', capsU_L (lT_k _ o).2.2.1, callKernel_live_witness_D maxTime minBudgetS_lt o o' ho ho' hne⟩

end

end Fl4ProofsA64.P4
