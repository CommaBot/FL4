/-
P4 (DESIGN.md §9), confidentiality **C9 top-level witness of a C8 arm** (`ConfWitTopC8`): `callKernel (.syscallEvent .sysNBSend)` whose invocation is `performPageGetAddress`
(`archPerformInvocation`, the `pageGetAddr` arm of `handleInvocation_rr8`), through `handleInvocation_rr8_arch`.

The family `pTg D o` is the live family of `ConfWitTopLive` with the CNode `4` holding a **frame cap** in `[false]` (no endpoint) and the thread's message-info register set to
`ARMPageGetAddress` (`mPg`; `TmM`'s `m`).
-/
import Fl4ProofsA64.P4.ConfWitTopLive
import Fl4ProofsA64.P4.ConfDecRelArch
import Fl4ProofsA64.P4.ConfHandleInvC8

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

/-- The frame object of the cap: unmapped small page. -/
def fa : ObjRef := 8192
def capP : Cap := .archObjectCap (.frameCap fa ∅ .armSmallPage false none)
def csP : CnodeContents := fun l => if l = [false] then some capP else if l = [true] then some .nullCap else none
/-- `ARMPageGetAddress`, no message words. -/
def labW : Data := BitVec.ofNat 64 (InvocationLabel.archInvocationLabel .armPageGetAddress).fromEnum
def mPg : Word := messageInfoToData ⟨0, 0, 0, labW⟩

theorem csP_wf : wellFormedCnodeN 1 csP := by
  ext l
  show csP l ≠ none ↔ l.length = 1
  unfold csP
  match l with
  | [] => simp
  | [false] => simp
  | [true] => simp
  | _ :: _ :: _ => simp

def uP (D : Word64) : State DetExt :=
  { u0 D with
    kheap := fun p => if p = 1 then some (.tcb (tLc cU mPg)) else if p = 2 then some (.endpoint .idleEP)
      else if p = 4 then some (.cnode 1 csP) else if p = 7 then some (.schedContext scT 0) else none }

/-- The live witness state: the common state with the hidden notification `3`, the clock `updateTimeStamp` reads. -/
def pTg (D : Word64) (o : Notification) : State DetExt := tmF (updK (uP D) 3 (.notification o))

theorem pTg_k (D : Word64) (o : Notification) : (pTg D o).kheap 1 = some (.tcb (tLc cU mPg)) ∧ (pTg D o).kheap 2 = some (.endpoint .idleEP) ∧
    (pTg D o).kheap 4 = some (.cnode 1 csP) ∧ (pTg D o).kheap 7 = some (.schedContext scT 0) := by simp [pTg, tmF, uP, u0, updK_kheap]

theorem pTg_TmS (D : Word64) (hD : D ≠ 0) (o : Notification) : TmM cU (pTg D o) mPg := ⟨(pTg_k D o).2.2.2, (pTg_k D o).1, rfl, rfl, rfl, rfl, hD, rfl, rfl⟩

theorem pTg_pair (D : Word64) (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv wAagS (pTg D o) (pTg D o') ∧ AffectsEquiv wAagS ExL.lo (pTg D o) (pTg D o') ∧ pTg D o ≠ pTg D o' :=
  ⟨((ReadsEquiv.refl wAagS (uP D)).write_unobs (NonArch.notification o) (NonArch.notification o') not_read3).tmF,
    ((AffectsEquiv.refl wAagS ExL.lo (uP D)).write_unobs (NonArch.notification o) (NonArch.notification o')
      (fun h => not_read3 (by have := gD_reads (d := wAagS.objAbs 3) h.2; simp [wAagS] at this))).tmF,
    fun h => hne (by
      have := congrArg (fun σ : State DetExt => σ.kheap 3) h
      simp [pTg, tmF, uP, u0, updK_kheap] at this
      exact this)⟩

/-! ### The five objects, the caps, `PasRefined` -/

abbrev LoP (x : ObjRef) : Prop := x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 7 ∨ (fa.toNat ≤ x.toNat ∧ x.toNat < fa.toNat + 4096)

theorem lo_P {p : ObjRef} (hp : LoP p) : wAagS.objAbs p = ExL.lo := if_neg (by
  rcases hp with rfl | rfl | rfl | rfl | h
  · decide
  · decide
  · decide
  · decide
  · rintro (rfl | rfl | rfl | rfl) <;> exact absurd h (by decide +kernel))

theorem pTg_obj {D : Word64} {o : Notification} {p : ObjRef} {ko : KernelObject} (hk : (pTg D o).kheap p = some ko) :
    (p = 1 ∧ ko = .tcb (tLc cU mPg)) ∨ (p = 2 ∧ ko = .endpoint .idleEP) ∨ (p = 3 ∧ ko = .notification o) ∨ (p = 4 ∧ ko = .cnode 1 csP) ∨
      (p = 7 ∧ ko = .schedContext scT 0) := by
  simp only [pTg, tmF, uP, u0, updK_kheap, Function.update_apply] at hk
  split_ifs at hk <;> simp_all

def tPg (st : ThreadState) : Tcb := { tLc cU mPg with tcbState := st }

/-- The live heap with the thread `1` in state `st` (`running` before the call, `restart` inside it). -/
def pR (D : Word64) (o : Notification) (st : ThreadState) : State DetExt := updK (pTg D o) 1 (.tcb (tPg st))

theorem pR_run (D : Word64) (o : Notification) : pR D o .running = pTg D o := updK_same (pTg_k D o).1

theorem pR_obj {D : Word64} {o : Notification} {st : ThreadState} {p : ObjRef} {ko : KernelObject} (hk : (pR D o st).kheap p = some ko) :
    (p = 1 ∧ ko = .tcb (tPg st)) ∨ (p = 2 ∧ ko = .endpoint .idleEP) ∨ (p = 3 ∧ ko = .notification o) ∨ (p = 4 ∧ ko = .cnode 1 csP) ∨
      (p = 7 ∧ ko = .schedContext scT 0) := by
  by_cases hp : p = 1
  · subst hp
    simp [pR, updK_kheap] at hk
    exact Or.inl ⟨rfl, hk.symm⟩
  · have e : (pR D o st).kheap p = (pTg D o).kheap p := by simp only [pR, updK_kheap]; exact Function.update_of_ne hp _ _
    rw [e] at hk
    rcases pTg_obj hk with ⟨h, -⟩ | h | h | h | h
    · exact absurd h hp
    all_goals tauto

theorem pR_tcb {D : Word64} {o : Notification} {st : ThreadState} {p : ObjRef} {x : Tcb} (hk : (pR D o st).kheap p = some (.tcb x)) : p = 1 ∧ x = tPg st := by
  rcases pR_obj hk with ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
  · exact ⟨rfl, KernelObject.tcb.inj e⟩
  all_goals cases e

theorem pR_caps {D : Word64} {o : Notification} {st : ThreadState} {sl : CslotPtr} {c : Cap} (h : capsOfState (pR D o st) sl = some c) :
    (sl.1 = 1 ∨ sl.1 = 4) ∧ (c = .nullCap ∨ c = cU ∨ c = capP) := by
  unfold capsOfState at h
  rcases hk : (pR D o st).kheap sl.1 with _ | ko
  · rw [hk] at h; cases h
  · rw [hk] at h
    rcases pR_obj hk with ⟨e1, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨e1, rfl⟩ | ⟨-, rfl⟩
    · simp only [capOf, tcbCnodeMap, Function.update_apply] at h
      split_ifs at h <;> simp_all [tPg, tLc, tLo, tcbF, defaultTcb, ExtTcb.default]
    · simp [capOf] at h
    · simp [capOf] at h
    · simp only [capOf, csP] at h
      split_ifs at h <;> simp_all [capP]
    · simp [capOf] at h

theorem pR_objs {D : Word64} {o : Notification} {st : ThreadState} (hst : st = .running ∨ st = .restart) (ho : o.ntfnSc = none) {x y : ObjRef} {a : Auth} (h : StateObjsToPolicy (pR D o st) x a y) : LoP x ∧ LoP y := by
  have tc : ∀ t (z : Tcb), tcbOf (pR D o st) t = some z → t = 1 ∧ z = tPg st := fun t z hz => pR_tcb (kheap_of_tcbOf hz)
  have na : ∀ {p : ObjRef} {ko : KernelObject}, (pR D o st).kheap p = some ko → (∀ z, ko ≠ .archObj z) ∧ (∀ z, ko ≠ .reply z) := fun hk => by
    rcases pR_obj hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  have cdn : ∀ sl sl', (pR D o st).cdt sl' ≠ some sl := fun sl sl' hc => by
    have e : (pR D o st).cdt sl' = none := rfl
    rw [e] at hc; cases hc
  rcases h with ⟨ptr, cap, oref, a, h1, h2, -⟩ | ⟨ptr, cap, oref, h1, h2⟩ | ⟨oref, oref', sx, a, h1, h2⟩ | ⟨oref, oref', a, ⟨z, hz, hb⟩, -⟩ | ⟨sl, sl', hc⟩ |
    ⟨sl, sl', hc⟩ | ⟨t, v, ⟨z, hz, hv⟩⟩ | ⟨v, t, ⟨vc, hk, -⟩⟩ | ⟨t, v, ⟨z, hz, hv⟩⟩ | ⟨v, t, ⟨vc, hk, -⟩⟩ | ⟨sc, t, ⟨z, n, hk, hs⟩⟩ | ⟨t, sc, ⟨z, hz, hs⟩⟩ |
    ⟨n, sc, ⟨z, hk, hs⟩⟩ | ⟨ptr, r, t, a, ⟨r', hc, -⟩⟩ | ⟨sc, r, ⟨z, n, hk, hr⟩⟩ | ⟨r, t, ⟨z, hk, -⟩⟩ | ⟨p, p', a, ⟨sh, ko, -, hk, he⟩⟩ | ⟨sc, t, ⟨z, n, hk, hs⟩⟩
  · obtain ⟨hp, hc⟩ := pR_caps h1
    rcases hc with rfl | rfl | rfl
    · simp [objRefsAc, objRefs] at h2
    · simp [objRefsAc, objRefs, cU] at h2
      subst h2
      exact ⟨by rcases hp with e | e <;> simp [LoP, e], by simp [LoP]⟩
    · have h3 : fa.toNat ≤ y.toNat ∧ y.toNat < fa.toNat + 4096 := by simpa [objRefsAc, archObjRefsAc, ptrRange, capP, pageBitsForSize, pageBits] using h2
      exact ⟨by rcases hp with e | e <;> simp [LoP, e], Or.inr (Or.inr (Or.inr (Or.inr h3)))⟩
  · obtain ⟨-, hc⟩ := pR_caps h1
    rcases hc with rfl | rfl | rfl <;> simp [untypedRange, cU, capP] at h2
  · unfold tcbStates at h1
    rcases hq : tcbOf (pR D o st) x with _ | z
    · simp [hq] at h1
    · obtain ⟨-, rfl⟩ := tc _ _ hq
      obtain rfl : (tPg st).tcbState = sx := by simpa [hq] using h1
      rcases hst with rfl | rfl <;> simp [tcbStToAuth, tPg, tLc, tLo, tcbF, defaultTcb] at h2
  · obtain ⟨-, rfl⟩ := tc _ _ hz; simp [tPg, tLc, tLo, tcbF, defaultTcb] at hb
  · exact absurd hc (cdn _ _)
  · exact absurd hc (cdn _ _)
  · obtain ⟨-, rfl⟩ := tc _ _ hz; simp [tPg, tLc, tLo, tcbF, defaultTcb, defaultArchTcb] at hv
  · exact absurd rfl ((na hk).1 _)
  · obtain ⟨-, rfl⟩ := tc _ _ hz; simp [tPg, tLc, tLo, tcbF, defaultTcb, ExtTcb.default] at hv
  · exact absurd rfl ((na hk).1 _)
  · rcases pR_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨rfl, e⟩ <;> cases e
    simp [scT] at hs; exact ⟨by simp [LoP], by simp [LoP, ← hs]⟩
  · obtain ⟨rfl, rfl⟩ := tc _ _ hz
    simp [tPg, tLc, tLo, tcbF, defaultTcb] at hs; exact ⟨by simp [LoP, ← hs], by simp [LoP]⟩
  · rcases pR_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    rw [ho] at hs; cases hs
  · obtain ⟨-, hc'⟩ := pR_caps hc
    rcases hc' with e | e | e <;> simp [cU, capP] at e
  · rcases pR_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    simp [scT] at hr
  · exact absurd rfl ((na hk).2 _)
  · rcases pR_obj hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [VsEdge, PoolEnt, PteIn] at he
  · rcases pR_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    simp [scT] at hs

theorem pR_refined (D : Word64) (o : Notification) (st : ThreadState) (hst : st = .running ∨ st = .restart) (ho : o.ntfnSc = none) : PasRefined wAagS (pR D o st) where
  wf := wAagS_wfNI.wfAll ExL.lo (Or.inl ⟨1, lo_obj (Or.inl rfl)⟩)
  irqMap i := by show wAagS.objAbs 100 = wAagS.irqAbs i; simp [wAagS, wAag]; decide
  domMap p t hk := by
    obtain ⟨rfl, rfl⟩ := pR_tcb (D := D) (o := o) (st := st) hk
    rw [lo_obj (Or.inl rfl)]
    show ExL.lo ∈ wAagS.domainAbs loD
    simp [wAagS, lo_ne_hi]
  objs x a y h := by
    obtain ⟨hx, hy⟩ := pR_objs hst ho h
    rw [lo_P hx, lo_P hy]
    show (ExL.lo, a, ExL.lo) ∈ gD
    rfl
  asids l a l' h := by
    rcases h with ⟨ptr, a, asid, h1, h2⟩ | ⟨asid, pp, h1, -⟩ | ⟨asid, pp, root, h1, -⟩
    · rcases (pR_caps h1).2 with e | e | e <;> simp [cU, capP] at e <;> (subst e; simp [acapAsid] at h2)
    all_goals cases h1
  irqs l a l' h := by
    rcases h with ⟨ptr, cap, irq, h1, h2⟩
    rcases (pR_caps h1).2 with rfl | rfl | rfl <;> simp [capIrqsControlled, cU, capP] at h2
  replyCapLabel sl r rr h := by rcases (pR_caps h).2 with e | e | e <;> simp [cU, capP] at e
  recvReplyLabel t x ep r pl hk hs := by
    obtain ⟨-, rfl⟩ := pR_tcb (D := D) (o := o) (st := st) hk
    rcases hst with rfl | rfl <;> cases hs
  replyGrantLabel sl r rr h _ := by rcases (pR_caps h).2 with e | e | e <;> simp [cU, capP] at e


/-! ### The evaluation of `handleInvocation` on the frame cap -/

def operG : Invocation := .invokeArchObject (.invokePage (.pageGetAddr fa))
abbrev aG : CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef := (slotU, capP, [], none)
abbrev mLg : MessageInfo := dataToMessageInfo ((tLc cU mPg).tcbArch.tcbContext.userRegs msg_info_register)

theorem mLg_label : mLg.miLabel = labW := by
  show (dataToMessageInfo mPg).miLabel = labW
  decide +kernel

theorem hr_g {σ : State DetExt} (hk1 : σ.kheap 1 = some (.tcb (tLc cU mPg))) :
    (lookupSlotForThread (Z := DetExt) 1 (dataToCptr 0)).run σ = ({(.ok (slotU, []), σ)}, False) := by
  rw [lookupSlotForThread_eqD hk1]
  show (resolveAddressBits' (Z := DetExt) (.cnodeCap 4 1 gU, dataToCptr 0)).run σ = _
  rw [resolve_leafD (by simp [gU]) (by decide) (by decide) (by decide)]
  have : (4, (((dataToCptr 0).drop gU.length).take 1)) = slotU := by decide
  rw [this]

theorem hgc_g {σ : State DetExt} (hk4 : σ.kheap 4 = some (.cnode 1 csP)) : getCap (Z := DetExt) slotU σ = ({(capP, σ)}, False) :=
  getCap_cnodeD hk4 csP_wf (by simp [csP, capP])

theorem lcs_g {σ : State DetExt} (hk1 : σ.kheap 1 = some (.tcb (tLc cU mPg))) (hk4 : σ.kheap 4 = some (.cnode 1 csP)) :
    (lookupCapAndSlot (Z := DetExt) 1 cp0 : LFMonad DetExt (Cap × CslotPtr)).run σ = ({(Except.ok (capP, slotU), σ)}, False) := by
  unfold lookupCapAndSlot
  rw [run_bind_okA (hr_g hk1)]
  dsimp only
  rw [run_bind_okA (run_liftEA (hgc_g hk4))]
  rfl

theorem front_g {σ : State DetExt} (hk1 : σ.kheap 1 = some (.tcb (tLc cU mPg))) (hk4 : σ.kheap 4 = some (.cnode 1 csP)) :
    (frontM 1 cp0 mLg : FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)).run σ = ({(.ok aG, σ)}, False) := by
  have hl1 := lcs_okD (ofBl (dataToCptr 0)) (hr_g hk1) (hgc_g hk4)
  have hb : lookupIpcBuffer (Z := DetExt) false 1 σ = ({(none, σ)}, False) := by
    rw [lookupIpcBuffer_eqAD hk1 false]; simp [ipcBufOfA, tLc, tLo, tcbF, defaultTcb]
  have hg : getExtraCptrs (Z := DetExt) none mLg σ = ({([], σ)}, False) := rfl
  have hl : (lookupExtraCaps (Z := DetExt) 1 none mLg).run σ = ({(.ok [], σ)}, False) := by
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

theorem dec_g {σ : State DetExt} (hk1 : σ.kheap 1 = some (.tcb (tLc cU mPg))) :
    (decStep false cp0 1 mLg aG : SEMonad DetExt Invocation).run σ = ({(.ok operG, σ)}, False) := by
  have hal : ∀ sb, (none : Option ObjRef) = some sb → ∀ k, k < 128 → (bufAddrA sb k).toNat % 8 = 0 := fun sb h => nomatch h
  have ht := Fl4ProofsA64.P3.invocationType_fromEnumA (InvocationLabel.archInvocationLabel .armPageGetAddress)
  unfold decStep
  rw [run_bind_okA (run_liftEA (getMrs_eqAD hk1 none hal mLg))]
  try dsimp only
  rw [mLg_label]
  unfold decodeInvocation
  simp only [aG, capP, operG]
  unfold archDecodeInvocation decodeFrameInvocation
  rw [labW, ht]
  simp
  unfold NonDetE.liftME
  rw [run_bind_okA (Fl4ProofsA64.P3.run_returnOkD _ _)]
  rfl

theorem perf_pg_eval {σ : State DetExt} :
    (performInvocation false false false operG : PMonad DetExt (List Data)).run σ = ({(.ok [addrFromPPtr fa], σ)}, False) := by
  show (NonDetE.liftE (performPageInvocation (.pageGetAddr fa)) : PMonad DetExt (List Data)).run σ = _
  exact run_liftEA rfl

theorem sch_g {σ : State DetExt} (h : TmM cU σ mPg) {st : ThreadState} (hst : st = .running ∨ st = .restart) :
    schedulable 1 (updK σ 1 (.tcb (tPg st))) = true := by
  have h1 : (updK σ 1 (.tcb (tPg st))).kheap 1 = some (.tcb (tPg st)) := by simp [updK_kheap]
  have h7 : (updK σ 1 (.tcb (tPg st))).kheap 7 = some (.schedContext scT 0) := by simpa [updK_kheap] using h.k7
  have hq : (updK σ 1 (.tcb (tPg st))).releaseQueue = [] := h.rq
  have h7' : σ.kheap 7#64 = some (.schedContext scT 0) := h.k7
  simp only [schedulable, optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, Fl4SpecA64.tcbOf, scsOf, scsOfKh, Fl4SpecA64.scOf, h1, hq]
  rcases hst with rfl | rfl <;> simp [runnable, scActive, activeSc, scT, tPg, tLc, tLo, tcbF, h7, h7']

theorem hi_g {σ : State DetExt} (h : TmM cU σ mPg) (hk4 : σ.kheap 4 = some (.cnode 1 csP)) :
    (handleInvocation false false false false cp0 : PMonad DetExt Unit).run σ = ({(.ok (), σ)}, False) := by
  have e1 : stsAct (updK σ 1 (.tcb {tLc cU mPg with tcbState := .restart})) 1 = updK σ 1 (.tcb (tPg .restart)) := stsAct_id (sch_g h (Or.inr rfl))
  have hr1 : (updK σ 1 (.tcb (tPg .restart))).kheap 1 = some (.tcb (tPg .restart)) := by simp [updK_kheap]
  have e : updK (updK σ 1 (.tcb (tPg .restart))) 1 (.tcb {tPg .restart with tcbState := .running}) = σ := by
    rw [updK_updK]; exact updK_same h.k1
  have s3 : schedulable 1 σ = true := by have := ts_sched h; rwa [h.cur] at this
  have tail : (hiTail 1 false [addrFromPPtr fa] : SMonad DetExt Unit) (updK σ 1 (.tcb (tPg .restart))) = ({((), σ)}, False) := by
    unfold hiTail getThreadState
    rw [nd_bind_one (threadGet_eqAD _ hr1)]
    show (Fl4Spec.NonDet.when false (replyFromKernel 1 (0, [addrFromPPtr fa])) >>= fun _ => setThreadState 1 .running) _ = _
    rw [show (Fl4Spec.NonDet.when false (replyFromKernel (Z := DetExt) 1 (0, [addrFromPPtr fa]))) = pure () from rfl, nd_pure_bind']
    rw [setThreadState_eq .running hr1, e, stsAct_id s3]
  rw [handleInvocation_eq]
  rw [run_bind_okA (run_liftEA (rfl : (NonDet.gets fun s : State DetExt => s.curThread) σ = ({(σ.curThread, σ)}, False)))]
  try dsimp only
  rw [h.cur]
  rw [run_bind_okA (runWP (by rw [getMessageInfo_eqAD h.k1] : getMessageInfo (Z := DetExt) 1 σ = ({(mLg, σ)}, False)))]
  try dsimp only
  unfold syscall
  rw [run_bind_okA (runWP (m := ExceptT.run (frontM 1 cp0 mLg)) (front_g h.k1 hk4))]
  try dsimp only
  rw [run_bind_okA (runWP (m := ExceptT.run (decStep false cp0 1 mLg aG)) (dec_g h.k1))]
  try dsimp only
  unfold finM
  rw [run_bind_okD (runWP (setThreadState_eq .restart h.k1))]
  try dsimp only
  rw [e1]
  rw [run_bind_okA (perf_pg_eval (σ := updK σ 1 (.tcb (tPg .restart))))]
  exact runWP tail

/-! ### The single-state premises on the family -/

structure PgS (σ : State DetExt) : Prop where
  tm : TmM cU σ mPg
  k4 : σ.kheap 4 = some (.cnode 1 csP)
  tcbs : ∀ p x, σ.kheap p = some (.tcb x) → p = 1 ∧ x = tLc cU mPg
  refR : PasRefined wAagS σ
  refS : PasRefined wAagS (updK σ 1 (.tcb (tPg .restart)))
  caps : ∀ sl c, capsOfState σ sl = some c → (sl.1 = 1 ∨ sl.1 = 4) ∧ (c = .nullCap ∨ c = cU ∨ c = capP)
  capsR : ∀ sl c, capsOfState (updK σ 1 (.tcb (tPg .restart))) sl = some c → (sl.1 = 1 ∨ sl.1 = 4) ∧ (c = .nullCap ∨ c = cU ∨ c = capP)
  tkS : TcbOk wAagS σ
  tkR : TcbOk wAagS (updK σ 1 (.tcb (tPg .restart)))

theorem tk_g {σ : State DetExt} (hk7 : σ.kheap 7 = some (.schedContext scT 0)) (ht : ∀ p x, σ.kheap p = some (.tcb x) → p = 1 ∧ ∃ st, x = tPg st) :
    TcbOk wAagS σ := fun p x sc hp hs => by
  obtain ⟨-, st, rfl⟩ := ht p x hp
  obtain rfl : sc = 7 := (Option.some.inj hs).symm
  exact ⟨fun _ => canRead_lo (Or.inr rfl), scT, 0, hk7, rfl⟩

theorem qcap_g {σ : State DetExt} (hc : ∀ sl c, capsOfState σ sl = some c → (sl.1 = 1 ∨ sl.1 = 4) ∧ (c = .nullCap ∨ c = cU ∨ c = capP)) : AcInvQcapA σ where
  epCap sl p b r _ h1 := by rcases (hc _ _ h1).2 with h | h | h <;> simp [cU, capP] at h
  ntfnCap sl p b r _ h1 := by rcases (hc _ _ h1).2 with h | h | h <;> simp [cU, capP] at h
  replyCap sl r rr _ h1 := by rcases (hc _ _ h1).2 with h | h | h <;> simp [cU, capP] at h

theorem pgS (D : Word64) (hD : MIN_BUDGET < D) (o : Notification) (ho : o.ntfnSc = none) : PgS (tsF (pTg D o)) := by
  have hD0 : D ≠ 0 := fun h0 => by rw [h0] at hD; simp [BitVec.lt_def] at hD
  have tm := tsF_TmS (pTg_TmS D hD0 o) hD rfl
  have tcb1 : ∀ {st : ThreadState} {p : ObjRef} {x : Tcb}, (pR D o st).kheap p = some (.tcb x) → p = 1 ∧ x = tPg st := fun hk => pR_tcb hk
  have tcbs : ∀ p x, (tsF (pTg D o)).kheap p = some (.tcb x) → p = 1 ∧ x = tLc cU mPg := fun p x hk => pR_tcb (st := .running) (by rw [pR_run]; exact hk)
  have cd : ∀ s s', (tsF (pTg D o)).cdt s' = some s → False := fun s s' hc => by have e : (tsF (pTg D o)).cdt s' = none := rfl; rw [e] at hc; cases hc
  have hk7 : (updK (tsF (pTg D o)) 1 (.tcb (tPg .restart))).kheap 7 = some (.schedContext scT 0) := (pTg_k D o).2.2.2
  exact
    { tm := tm, k4 := (pTg_k D o).2.2.1, tcbs := tcbs
      refR := by
        have := pR_refined D o .running (Or.inl rfl) ho
        rw [pR_run] at this
        exact this.of_sameHeap rfl rfl rfl (fun s s' hc => cd s s' hc |>.elim)
      refS := (pR_refined D o .restart (Or.inr rfl) ho).of_sameHeap rfl rfl rfl (fun s s' hc => cd s s' hc |>.elim)
      caps := fun sl c hc => pR_caps (st := .running) (by rw [pR_run]; exact hc)
      capsR := fun sl c hc => pR_caps (st := .restart) hc
      tkS := tk_g (pTg_k D o).2.2.2 (fun p x hk => ⟨(tcbs p x hk).1, .running, (tcbs p x hk).2⟩)
      tkR := tk_g hk7 (fun p x hk => ⟨(tcb1 (st := .restart) hk).1, .restart, (tcb1 (st := .restart) hk).2⟩) }

theorem top_g {σ : State DetExt} (L : PgS σ) : TopInv wAagS σ where
  refined := L.refR
  inv := qcap_g L.caps
  own := by rw [L.tm.cur]; exact lo_obj (Or.inl rfl)
  curTcb := ⟨tLc cU mPg, by rw [L.tm.cur]; exact L.tm.k1⟩
  swOk := swOk_of_rct L.tm.act

/-! ### The arm precondition, the single-state premises and the witness -/

def Wbotg : Invocation → State DetExt → Prop := fun _ _ => False
def idS : EightTuple Word → EightTuple Word := fun a => a
abbrev Wfull : Invocation → State DetExt → Prop := Wrst wAagS Kd' (Warch wAagS Kd' (Wc7 wAagS ExL.lo (Wc8 idS Wbotg)))

theorem hw8_g : Hw8 wAagS ExL.lo idS Wbotg := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hs => hs.elim

/-- `pageGetAddr` is covered by no layer but `Wc8`'s `True`. -/
theorem topPre_g (σ : State DetExt) : TopPre4 wAagS Kd' Wfull false false false operG σ := by
  first
  | simp [TopPre4, TopPre3, TopPre2, TopPre, Wfull, Wrst, Warch, Wc7, Wc8, c7Pre, c8Pre, IsRst, IsArchRt, operG]
  | (refine ⟨fun h => nomatch h, fun _ => ?_⟩; refine ⟨fun h => nomatch h, fun _ => ?_⟩; trivial)

theorem asid_none (D : Word64) (o : Notification) : ∀ h, (tsF (pTg D o)).archState.armAsidTable h = none := fun h => by
  first
  | rfl
  | simp [tsF, clkSet, pTg, tmF, uP, u0, wtS, fixF, emb, wuS]
  | exact (jS_witSt (fBase_ok nIdle (ntfn_ok (Or.inl rfl)))).asid h

theorem restartS_g {σ : State DetExt} (L : PgS σ) : restartS σ 1 (tLc cU mPg) = updK σ 1 (.tcb (tPg .restart)) := stsAct_id (sch_g L.tm (Or.inr rfl))

theorem finS_g {σ : State DetExt} (L : PgS σ) : FinSP wAagS (TopPre4 wAagS Kd' Wfull false false false) false false false 1 operG σ := by
  have hk1 : (updK σ 1 (.tcb (tPg .restart))).kheap 1 = some (.tcb (tPg .restart)) := by simp [updK_kheap]
  refine ⟨tLc cU mPg, L.tm.k1, L.tkS, lo_obj (Or.inl rfl), ⟨?_, ?_⟩⟩
  · rw [restartS_g L]; exact topPre_g _
  · intro y hy r hr
    rw [restartS_g L] at hy
    have e : (performInvocation false false false operG : PMonad DetExt (List Data)) (updK σ 1 (.tcb (tPg .restart))) =
        ({(.ok [addrFromPPtr fa], updK σ 1 (.tcb (tPg .restart)))}, False) := perf_pg_eval
    rw [e] at hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    obtain rfl : [addrFromPPtr fa] = r := Except.ok.inj hr
    exact ⟨L.tkR, tPg .restart, hk1, fun p hp q hq => by simp [ipcBufOfA, tPg, tLc, tLo, tcbF, defaultTcb] at hp⟩

theorem cptr_g {σ : State DetExt} (L : PgS σ) {cptr : CapRef} (hm : (cptr, σ) ∈ ((getCapReg cap_register : SMonad DetExt CapRef) σ).1) : cptr = cp0 := by
  rw [capReg_ev L.tm.k1 L.tm.cur] at hm
  exact (Prod.mk.inj (Set.mem_singleton_iff.mp hm)).1

theorem hiTop_g {σ : State DetExt} (L : PgS σ) : HiTopP wAagS Kd' (TopPre4 wAagS Kd' Wfull false false false) false false false false cp0 σ := by
  have hk : σ.kheap σ.curThread = some (.tcb (tLc cU mPg)) := by rw [L.tm.cur]; exact L.tm.k1
  have nobuf : ∀ b, ipcBufOfA false (tLc cU mPg) = some b → False := fun b hb => by simp [ipcBufOfA, tLc, tLo, tcbF, defaultTcb] at hb
  refine ⟨mLg, ?_⟩
  exact
    { cur := rfl
      di :=
        { refined := L.refR, qcap := qcap_g L.caps, own := by rw [L.tm.cur]; exact lo_obj (Or.inl rfl), thread := ⟨tLc cU mPg, hk⟩
          send := fun ep R cg cgr hcp _ => by
            obtain ⟨sl, b, hcap, -, -⟩ := hcp.cap
            rcases (L.caps _ _ hcap).2 with h | h | h <;> simp [cU, capP] at h
          ntfn := fun sl n b R hh _ => by rcases (L.caps _ _ hh.cap).2 with h | h | h <;> simp [cU, capP] at h
          reply := fun sl r R hh => by rcases (L.caps _ _ hh.cap).2 with h | h | h <;> simp [cU, capP] at h
          noSwitch := fun p hp => by rw [L.tm.act] at hp; cases hp }
      tk := L.tkS
      tcb := ⟨tLc cU mPg, hk, rfl, fun b hb => (nobuf b hb).elim⟩
      bound := fun sl sc scp sc' n t hh _ _ => by rcases (L.caps _ _ hh.cap).2 with h | h | h <;> simp [cU, capP] at h
      flt := fun f hf => by
        rw [L.tm.cur] at hf
        have hf2 : (Except.error f, σ) ∈ ((frontM 1 cp0 mLg : FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)).run σ).1 := hf
        rw [front_g L.tm.k1 L.k4] at hf2
        cases (Prod.mk.inj (Set.mem_singleton_iff.mp hf2)).1
      err := fun e => ⟨tLc cU mPg, hk, fun p hp => (nobuf p hp).elim⟩
      fin := fun a oper hf hd => by
        rw [L.tm.cur] at hf hd ⊢
        have hf2 : (Except.ok a, σ) ∈ ((frontM 1 cp0 mLg : FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)).run σ).1 := hf
        rw [front_g L.tm.k1 L.k4] at hf2
        obtain rfl : a = aG := Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.mp hf2)).1
        have hd2 : (Except.ok oper, σ) ∈ ((decStep false cp0 1 mLg aG : SEMonad DetExt Invocation).run σ).1 := hd
        rw [dec_g L.tm.k1] at hd2
        obtain rfl : oper = operG := Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.mp hd2)).1
        exact finS_g L }

theorem archRd_g {σ τ : State DetExt} (L : PgS σ) (hr : RootAlignedA σ) : ArchRd wAagS σ τ where
  root := hr
  fin sl th hc := by rcases (L.caps _ _ hc).2 with h | h | h <;> simp [cU, capP] at h
  pt sl p md hc := by rcases (L.caps _ _ hc).2 with h | h | h <;> simp [cU, capP] at h

theorem chq_g (D : Word64) (hD : MIN_BUDGET < D) (o : Notification) (ho : o.ntfnSc = none) : ChQ wAagS ExL.lo (tsF (pTg D o)) where
  dom := (awInv_of (pgS D hD o ho).tm (pgS D hD o ho).tcbs).dom
  qdom d p t hq := absurd hq (by simp [tsF, clkSet, pTg, tmF, uP, u0, updK])
  sw := ⟨rfl, fun a x hk => by obtain ⟨rfl, rfl⟩ := (pgS D hD o ho).tcbs a x hk; exact rfl⟩
  fpu x hx := by cases hx
  idle := silent_idle

theorem pTg_ref (D : Word64) (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (pTg D o) := by
  have := pR_refined D o .running (Or.inl rfl) ho
  rwa [pR_run] at this

/-- **`callKernel (.syscallEvent .sysNBSend)` on a live frame cap runs `performPageGetAddress`** (the `pageGetAddr` arm of `handleInvocation_rr8`, with `DecRel` from `decRel_of_arch`): both
states are `PasRefined`, the CNode slot holds the frame cap, and the two runs have outcomes that are `ReadsEquiv` / `AffectsEquiv` and differ. [P] `hcb3`. -/
theorem callKernel_pg_witness (hcb3 : 3 ≤ resetChunkBits) (D : Word64) (hD : MIN_BUDGET < D) (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PolicyWfNI wAagS ∧ PasRefined wAagS (pTg D o) ∧ PasRefined wAagS (pTg D o') ∧ capsOfState (pTg D o) slotU = some capP ∧
    ReadsEquiv wAagS (pTg D o) (pTg D o') ∧ AffectsEquiv wAagS ExL.lo (pTg D o) (pTg D o') ∧ pTg D o ≠ pTg D o' ∧
    ∃ a ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (pTg D o)).1,
    ∃ b ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (pTg D o')).1,
      ReadsEquiv wAagS a.2 b.2 ∧ AffectsEquiv wAagS ExL.lo a.2 b.2 ∧ a.2 ≠ b.2 := by
  obtain ⟨hI, hA, hn⟩ := pTg_pair D o o' hne
  have hD0 : D ≠ 0 := fun h0 => by rw [h0] at hD; simp [BitVec.lt_def] at hD
  have h := pTg_TmS D hD0 o
  have h' := pTg_TmS D hD0 o'
  have L := pgS D hD o ho
  have L' := pgS D hD o' ho'
  have hr : RootAlignedA (tsF (pTg D o)) := fun hi pl ko r hh => by rw [asid_none D o hi] at hh; cases hh
  have hE : ERun wAagS ExL.lo (handleEvent (.syscallEvent .sysNBSend) : PMonad DetExt Unit) (pTg D o) (pTg D o') :=
    syscallEvent_rr8 wAagS ExL.lo (rdCtx_rdK' wAagS_wfNI _) ffCtx_rdK' hcb3 hKe_of_Kd idS hw8_g hI hA .sysNBSend (cbr_T L.tm L.tcbs)
      (fun u hu => by rw [L.tm.cons] at hu; rw [ts_cm L'.tm u hu]; exact ts_post L'.tm L'.tcbs)
      (fun r hr' r' hr'' _ => by
        rw [(ts_cbr L.tm r).1 hr', (ts_cbr L'.tm r').1 hr'']
        exact invPreQ_of_arch ExL.lo hI.ts (hA.ts rfl) (archRd_g L hr) (top_g L)
          (fun cptr hm => by obtain rfl := cptr_g L hm; exact ⟨hiTop_g L, hiTop_g L'⟩))
  obtain ⟨m1, m2, hI', hA'⟩ := callKernel_gen h h' hD hD rfl rfl L.tcbs L'.tcbs (hi_g L.tm L.k4) (hi_g L'.tm L'.k4)
    (chq_g D hD o ho) (chq_g D hD o' ho') rfl rfl rfl hE
  refine ⟨wAagS_wfNI, pTg_ref D o ho, pTg_ref D o' ho', ?_, hI, hA, hn, _, m1, _, m2, hI', hA', fun he => hne ?_⟩
  · unfold capsOfState
    show (match (pTg D o).kheap 4 with | some ko => capOf ko [false] | none => none) = _
    rw [(pTg_k D o).2.2.1]; simp [capOf, csP]
  · have := congrArg (fun σ : State DetExt => σ.kheap 3) he
    simp [tsF, clkSet, pTg, tmF, uP, u0, updK_kheap] at this
    exact this

end

end Fl4ProofsA64.P4
