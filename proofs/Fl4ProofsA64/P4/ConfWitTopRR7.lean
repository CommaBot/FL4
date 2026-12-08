/-
P4 (DESIGN.md §9), confidentiality **C8-A1 S1b, `ConfWitTopRR7`**: a concrete witness of `handleInvocation_rr7` on the `SchedContextConsumed` arm.

Thread `1` (current, context `7`) invokes the context cap on `7` held in slot `[false]` of its CSpace root, the CNode `4`; the two runs differ only in the hidden notification `3`. `rr7_consumed_witness`:
its premises hold on the pair, both runs have the outcome, the results are related and the states differ. `RdCtx` / `FfCtx` are the `RdK` contexts (`K := Kd'`, not `⊥`), but `hKe` is vacuous on `Kd'` (`RdK`
admits no endpoint cap), and the witness states themselves are not `Kd'` states (they hold a context cap): no premise of this arm asks `K` of them. `W := False`. [P] `hcb3 : 3 ≤ resetChunkBits` (opaque).
-/
import Fl4ProofsA64.P4.ConfHandleInvC7
import Fl4ProofsA64.P4.ConfWitTopLive

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical
noncomputable section

/-- The message info of `SchedContextConsumed`: only the label. -/
def regC : Data := (BitVec.ofNat 64 (InvocationLabel.fromEnum (.genInvocationLabel .schedContextConsumed))) <<< 12
def capS : Cap := .schedContextCap 7 7
def csS : CnodeContents := Function.update csF [false] (some capS)
def tS (st : ThreadState) : Tcb := { setReg (tLc cU) msg_info_register regC with tcbState := st }

def rB : State DetExt :=
  { u0 1 with kheap := fun p => if p = 1 then some (.tcb (tS .running)) else if p = 4 then some (.cnode 1 csS) else if p = 7 then some (.schedContext scT 0) else none }

def rS (st : ThreadState) (o : Notification) : State DetExt := updK (updK rB 3 (.notification o)) 1 (.tcb (tS st))

theorem csS_wf : wellFormedCnodeN 1 csS := by
  ext l
  have h : csS l ≠ none ↔ csF l ≠ none := by
    unfold csS; rw [Function.update_apply]; split_ifs with e
    · subst e; simp [csF]
    · rfl
  exact h.trans (Set.ext_iff.1 csF_wf l)

theorem rS_k (st : ThreadState) (o : Notification) : (rS st o).kheap 1 = some (.tcb (tS st)) ∧ (rS st o).kheap 4 = some (.cnode 1 csS) ∧
    (rS st o).kheap 7 = some (.schedContext scT 0) ∧ (rS st o).kheap 3 = some (.notification o) := by simp [rS, rB, updK_kheap]

theorem rS_pair (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv wAagS (rS .running o) (rS .running o') ∧ AffectsEquiv wAagS ExL.lo (rS .running o) (rS .running o') ∧ rS .running o ≠ rS .running o' := by
  have w : ReadsEquiv wAagS (updK rB 3 (.notification o)) (updK rB 3 (.notification o')) ∧
      AffectsEquiv wAagS ExL.lo (updK rB 3 (.notification o)) (updK rB 3 (.notification o')) :=
    ⟨(ReadsEquiv.refl wAagS rB).write_unobs (NonArch.notification o) (NonArch.notification o') not_read3,
      (AffectsEquiv.refl wAagS ExL.lo rB).write_unobs (NonArch.notification o) (NonArch.notification o')
        (fun h => not_read3 (by have := gD_reads (d := wAagS.objAbs 3) h.2; simp [wAagS] at this))⟩
  refine ⟨w.1.write_same 1 (NonArch.tcb _), w.2.write_same 1 (NonArch.tcb _), fun h => hne ?_⟩
  have := congrArg (fun σ : State DetExt => σ.kheap 3) h
  simp only [(rS_k .running o).2.2.2, (rS_k .running o').2.2.2] at this
  cases this; rfl

/-! ### `PasRefined` -/
abbrev LoR (x : ObjRef) : Prop := x = 1 ∨ x = 4 ∨ x = 7
theorem lo_R {p : ObjRef} (hp : LoR p) : wAagS.objAbs p = ExL.lo := if_neg (by rcases hp with rfl | rfl | rfl <;> decide)
theorem rS_obj {st : ThreadState} {o : Notification} {p : ObjRef} {ko : KernelObject} (hk : (rS st o).kheap p = some ko) :
    (p = 1 ∧ ko = .tcb (tS st)) ∨ (p = 3 ∧ ko = .notification o) ∨ (p = 4 ∧ ko = .cnode 1 csS) ∨ (p = 7 ∧ ko = .schedContext scT 0) := by
  simp only [rS, rB, updK_kheap, Function.update_apply] at hk
  split_ifs at hk <;> simp_all
theorem rS_tcb {st : ThreadState} {o : Notification} {p : ObjRef} {x : Tcb} (hk : (rS st o).kheap p = some (.tcb x)) : p = 1 ∧ x = tS st := by
  rcases rS_obj hk with ⟨h, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
  exact ⟨h, rfl⟩
theorem rS_caps {st : ThreadState} {o : Notification} {sl : CslotPtr} {c : Cap} (h : capsOfState (rS st o) sl = some c) :
    (sl.1 = 1 ∨ sl.1 = 4) ∧ (c = .nullCap ∨ c = cU ∨ c = capS) := by
  unfold capsOfState at h
  rcases hk : (rS st o).kheap sl.1 with _ | ko
  · rw [hk] at h; cases h
  · rw [hk] at h
    rcases rS_obj hk with ⟨e1, rfl⟩ | ⟨-, rfl⟩ | ⟨e1, rfl⟩ | ⟨-, rfl⟩
    · simp only [capOf, tcbCnodeMap, Function.update_apply] at h
      split_ifs at h <;> simp_all [tS, setReg, tLc, tLo, tcbF, defaultTcb, ExtTcb.default]
    · simp [capOf] at h
    · simp only [capOf, csS, csF, Function.update_apply] at h
      split_ifs at h <;> simp_all
    · simp [capOf] at h
theorem rS_objs {st : ThreadState} {o : Notification} (hst : st = .running ∨ st = .restart) (ho : o.ntfnSc = none) {x y : ObjRef} {a : Auth}
    (h : StateObjsToPolicy (rS st o) x a y) : LoR x ∧ LoR y := by
  have tc : ∀ t (z : Tcb), tcbOf (rS st o) t = some z → t = 1 ∧ z = tS st := fun t z hz => rS_tcb (kheap_of_tcbOf hz)
  have na : ∀ {p : ObjRef} {ko : KernelObject}, (rS st o).kheap p = some ko → (∀ z, ko ≠ .archObj z) ∧ (∀ z, ko ≠ .reply z) := fun hk => by
    rcases rS_obj hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  have cdn : ∀ sl sl', (rS st o).cdt sl' ≠ some sl := fun sl sl' hc => by
    have e : (rS st o).cdt sl' = none := rfl
    rw [e] at hc; cases hc
  rcases h with ⟨ptr, cap, oref, a, h1, h2, -⟩ | ⟨ptr, cap, oref, h1, h2⟩ | ⟨oref, oref', sx, a, h1, h2⟩ | ⟨oref, oref', a, ⟨z, hz, hb⟩, -⟩ | ⟨sl, sl', hc⟩ |
    ⟨sl, sl', hc⟩ | ⟨t, v, ⟨z, hz, hv⟩⟩ | ⟨v, t, ⟨vc, hk, -⟩⟩ | ⟨t, v, ⟨z, hz, hv⟩⟩ | ⟨v, t, ⟨vc, hk, -⟩⟩ | ⟨sc, t, ⟨z, n, hk, hs⟩⟩ | ⟨t, sc, ⟨z, hz, hs⟩⟩ |
    ⟨n, sc, ⟨z, hk, hs⟩⟩ | ⟨ptr, r, t, a, ⟨r', hc, -⟩⟩ | ⟨sc, r, ⟨z, n, hk, hr⟩⟩ | ⟨r, t, ⟨z, hk, -⟩⟩ | ⟨p, p', a, ⟨sh, ko, -, hk, he⟩⟩ | ⟨sc, t, ⟨z, n, hk, hs⟩⟩
  · obtain ⟨hp, hc⟩ := rS_caps h1
    rcases hc with rfl | rfl | rfl
    · simp [objRefsAc, objRefs] at h2
    all_goals simp [objRefsAc, objRefs, cU, capS] at h2
    all_goals subst h2
    all_goals refine ⟨by rcases hp with e | e <;> simp [LoR, e], by simp [LoR]⟩
  · obtain ⟨-, hc⟩ := rS_caps h1
    rcases hc with rfl | rfl | rfl <;> simp [untypedRange, cU, capS] at h2
  · unfold tcbStates at h1
    rcases hq : tcbOf (rS st o) x with _ | z
    · simp [hq] at h1
    · obtain ⟨-, rfl⟩ := tc _ _ hq
      obtain rfl : (tS st).tcbState = sx := by simpa [hq] using h1
      rcases hst with rfl | rfl <;> simp [tcbStToAuth, tS, setReg, tLc, tLo, tcbF, defaultTcb] at h2
  · obtain ⟨-, rfl⟩ := tc _ _ hz; simp [tS, setReg, tLc, tLo, tcbF, defaultTcb] at hb
  · exact absurd hc (cdn _ _)
  · exact absurd hc (cdn _ _)
  · obtain ⟨-, rfl⟩ := tc _ _ hz; simp [tS, setReg, tLc, tLo, tcbF, defaultTcb, defaultArchTcb, archTcbContextSet] at hv
  · exact absurd rfl ((na hk).1 _)
  · obtain ⟨-, rfl⟩ := tc _ _ hz; simp [tS, setReg, tLc, tLo, tcbF, defaultTcb, ExtTcb.default] at hv
  · exact absurd rfl ((na hk).1 _)
  · rcases rS_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨rfl, e⟩ <;> cases e
    simp [scT] at hs; exact ⟨by simp [LoR], by simp [LoR, ← hs]⟩
  · obtain ⟨rfl, rfl⟩ := tc _ _ hz
    simp [tS, setReg, tLc, tLo, tcbF, defaultTcb] at hs; exact ⟨by simp [LoR, ← hs], by simp [LoR]⟩
  · rcases rS_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    rw [ho] at hs; cases hs
  · obtain ⟨-, hc'⟩ := rS_caps hc
    rcases hc' with e | e | e <;> simp [cU, capS] at e
  · rcases rS_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    simp [scT] at hr
  · exact absurd rfl ((na hk).2 _)
  · rcases rS_obj hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [VsEdge, PoolEnt, PteIn] at he
  · rcases rS_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    simp [scT] at hs
theorem rS_refined (st : ThreadState) (o : Notification) (hst : st = .running ∨ st = .restart) (ho : o.ntfnSc = none) : PasRefined wAagS (rS st o) where
  wf := wAagS_wfNI.wfAll ExL.lo (Or.inl ⟨1, lo_R (Or.inl rfl)⟩)
  irqMap i := by show wAagS.objAbs 100 = wAagS.irqAbs i; simp [wAagS, wAag]; decide
  domMap p t hk := by
    obtain ⟨rfl, rfl⟩ := rS_tcb (st := st) (o := o) hk
    rw [lo_R (Or.inl rfl)]
    show ExL.lo ∈ wAagS.domainAbs loD
    simp [wAagS, lo_ne_hi]
  objs x a y h := by
    obtain ⟨hx, hy⟩ := rS_objs hst ho h
    rw [lo_R hx, lo_R hy]
    show (ExL.lo, a, ExL.lo) ∈ gD
    rfl
  asids l a l' h := by
    rcases h with ⟨ptr, a, asid, h1, -⟩ | ⟨asid, pp, h1, -⟩ | ⟨asid, pp, root, h1, -⟩
    · rcases (rS_caps h1).2 with e | e | e <;> simp [cU, capS] at e
    all_goals cases h1
  irqs l a l' h := by
    rcases h with ⟨ptr, cap, irq, h1, h2⟩
    rcases (rS_caps h1).2 with rfl | rfl | rfl <;> simp [capIrqsControlled, cU, capS] at h2
  replyCapLabel sl r rr h := by rcases (rS_caps h).2 with e | e | e <;> simp [cU, capS] at e
  recvReplyLabel t x ep r pl hk hs := by
    obtain ⟨-, rfl⟩ := rS_tcb (st := st) (o := o) hk
    rcases hst with rfl | rfl <;> cases hs
  replyGrantLabel sl r rr h _ := by rcases (rS_caps h).2 with e | e | e <;> simp [cU, capS] at e

/-! ### The call -/
abbrev mS : MessageInfo := dataToMessageInfo ((tS .running).tcbArch.tcbContext.userRegs msg_info_register)
abbrev aSc : CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef := (slotU, capS, [], none)
abbrev ivS : Invocation := .invokeSchedContext (.invokeSchedContextConsumed 7)
def scC : SchedContext := scConsumedUpdate (fun _ => (consV scT).2) scT
/-- Inside the call (thread `restart`) after the arm, and at the end. -/
def rPc (o : Notification) : State DetExt := updK (rS .restart o) 7 (.schedContext scC 0)
def rF (o : Notification) : State DetExt := updK (rPc o) 1 (.tcb (tS .running))
theorem front_S {σ : State DetExt} (hk1 : σ.kheap 1 = some (.tcb (tS .running))) (hk4 : σ.kheap 4 = some (.cnode 1 csS)) :
    (frontM 1 cp0 mS : FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)).run σ = ({(.ok aSc, σ)}, False) := by
  have hr : (lookupSlotForThread (Z := DetExt) 1 (dataToCptr 0)).run σ = ({(.ok (slotU, []), σ)}, False) := by
    rw [lookupSlotForThread_eqD hk1]
    show (resolveAddressBits' (Z := DetExt) (.cnodeCap 4 1 gU, dataToCptr 0)).run σ = _
    rw [resolve_leafD (by simp [gU]) (by decide) (by decide) (by decide)]
    have : (4, (((dataToCptr 0).drop gU.length).take 1)) = slotU := by decide
    rw [this]
  have hl1 := lcs_okD (ofBl (dataToCptr 0)) hr (getCap_cnodeD hk4 csS_wf (show csS [false] = some capS by simp [csS]))
  have hb : lookupIpcBuffer (Z := DetExt) false 1 σ = ({(none, σ)}, False) := by
    rw [lookupIpcBuffer_eqAD hk1 false]; simp [ipcBufOfA, tS, setReg, tLc, tLo, tcbF, defaultTcb]
  have hg : getExtraCptrs (Z := DetExt) none mS σ = ({([], σ)}, False) := rfl
  have hl : (lookupExtraCaps (Z := DetExt) 1 none mS).run σ = ({(.ok [], σ)}, False) := by
    unfold lookupExtraCaps; rw [run_bind_okA (run_liftEA hg)]; rfl
  unfold frontM
  rw [run_bind_okA hl1]; try dsimp only
  rw [run_bind_okA (run_liftEA hb)]; try dsimp only
  rw [run_bind_okA hl]; rfl
theorem label_S : genInvocationType mS.miLabel = .schedContextConsumed := by
  have h : dataToNat mS.miLabel = InvocationLabel.fromEnum (.genInvocationLabel .schedContextConsumed) := by decide
  unfold genInvocationType invocationType
  rw [if_pos ⟨_, h.symm⟩, h]
  rfl
theorem dec_S {σ : State DetExt} (hk1 : σ.kheap 1 = some (.tcb (tS .running))) :
    (decStep false cp0 1 mS aSc : SEMonad DetExt Invocation).run σ = ({(.ok ivS, σ)}, False) := by
  have hal : ∀ sb, (none : Option ObjRef) = some sb → ∀ k, k < 128 → (bufAddrA sb k).toNat % 8 = 0 := fun sb h => nomatch h
  unfold decStep
  rw [run_bind_okA (run_liftEA (getMrs_eqAD hk1 none hal mS))]; try dsimp only
  unfold decodeInvocation
  simp only [aSc, capS, Bool.false_eq_true, if_false]
  unfold decodeSchedContextInvocation
  rw [label_S]; dsimp only
  unfold NonDetE.liftME
  rw [run_bind_okA (show (NonDetE.returnOk (SchedContextInvocation.invokeSchedContextConsumed 7) : SEMonad DetExt SchedContextInvocation).run σ =
    ({(.ok (.invokeSchedContextConsumed 7), σ)}, False) from rfl)]
  rfl
theorem sch_S {σ : State DetExt} {st : ThreadState} {c : SchedContext} (hst : st = .running ∨ st = .restart) (h1 : σ.kheap 1 = some (.tcb (tS st)))
    (h7 : σ.kheap 7 = some (.schedContext c 0)) (hm : c.scRefillMax = scT.scRefillMax) (hq : σ.releaseQueue = []) : stsAct σ 1 = σ := by
  have hS : schedulable 1 σ = true := by
    unfold schedulable; refine decide_eq_true ?_
    simp only [optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, scsOf, scsOfKh, Fl4SpecA64.tcbOf, Fl4SpecA64.scOf]
    rw [h1]; dsimp only; rw [show (tS st).tcbSchedContext = some 7 from rfl]; dsimp only; rw [h7]; dsimp only
    exact ⟨by rcases hst with rfl | rfl <;> rfl, by unfold scActive; rw [hm]; decide, by rw [hq]; exact List.not_mem_nil⟩
  unfold stsAct; rw [if_neg (fun hh => hh.2.2 hS)]
theorem rS_restart (o : Notification) : updK (rS .running o) 1 (.tcb {tS .running with tcbState := .restart}) = rS .restart o := by
  unfold rS; rw [updK_updK]; rfl
theorem perf_S (o : Notification) : (performInvocation false false false ivS : PMonad DetExt (List Data)) (rS .restart o) =
    ({(.ok (wordsFromTime (consV scT).1), rPc o)}, False) :=
  runWP (show (returnConsumed (Z := DetExt) 7) (rS .restart o) = ({(wordsFromTime (consV scT).1, rPc o)}, False) from
    returnConsumed_eq (rS_k .restart o).2.2.1)
theorem hi_S (o : Notification) : (handleInvocation false false false false cp0 : PMonad DetExt Unit).run (rS .running o) = ({(.ok (), rF o)}, False) := by
  have k := rS_k .running o
  have e1 : stsAct (rS .restart o) 1 = rS .restart o := sch_S (Or.inr rfl) (rS_k .restart o).1 (rS_k .restart o).2.2.1 rfl rfl
  have p1 : (rPc o).kheap 1 = some (.tcb (tS .restart)) := by rw [rPc, updK_kheap, Function.update_of_ne (by decide)]; exact (rS_k .restart o).1
  have e2 : stsAct (rF o) 1 = rF o := sch_S (c := scC) (Or.inl rfl) (by simp [rF, updK_kheap]) (by simp [rF, rPc, updK_kheap]) rfl rfl
  have tail : (hiTail 1 false (wordsFromTime (consV scT).1) : SMonad DetExt Unit) (rPc o) = ({((), rF o)}, False) := by
    unfold hiTail getThreadState
    rw [nd_bind_one (threadGet_eqAD _ p1)]
    show (Fl4Spec.NonDet.when false (replyFromKernel 1 (0, wordsFromTime (consV scT).1)) >>= fun _ => setThreadState 1 .running) _ = _
    rw [show (Fl4Spec.NonDet.when false (replyFromKernel (Z := DetExt) 1 (0, wordsFromTime (consV scT).1))) = pure () from rfl, nd_pure_bind']
    rw [setThreadState_eq .running p1]
    exact congrArg (fun z => (({((), z)} : Set (Unit × State DetExt)), False)) e2
  rw [handleInvocation_eq]
  rw [run_bind_okA (run_liftEA (rfl : (NonDet.gets fun s : State DetExt => s.curThread) (rS .running o) = ({((rS .running o).curThread, rS .running o)}, False)))]
  try dsimp only
  rw [show (rS .running o).curThread = 1 from rfl]
  rw [run_bind_okA (runWP (by rw [getMessageInfo_eqAD k.1] : getMessageInfo (Z := DetExt) 1 (rS .running o) = ({(mS, rS .running o)}, False)))]
  try dsimp only
  unfold syscall
  rw [run_bind_okA (runWP (m := ExceptT.run (frontM 1 cp0 mS)) (front_S k.1 k.2.1))]; try dsimp only
  rw [run_bind_okA (runWP (m := ExceptT.run (decStep false cp0 1 mS aSc)) (dec_S k.1))]; try dsimp only
  unfold finM
  rw [run_bind_okD (runWP (setThreadState_eq .restart k.1))]; try dsimp only
  rw [rS_restart, e1]
  rw [run_bind_okD (m := performInvocation false false false ivS) (perf_S o)]
  exact runWP tail

/-! ### The premises of `rr7` -/
abbrev PreS : Invocation → State DetExt → Prop :=
  TopPre4 wAagS Kd' (Wrst wAagS Kd' (Warch wAagS Kd' (Wc7 wAagS ExL.lo fun _ _ => False))) false false false
theorem tk_S {σ : State DetExt} {st : ThreadState} {c : SchedContext} (ht : ∀ p x, σ.kheap p = some (.tcb x) → p = 1 ∧ x = tS st)
    (h7 : σ.kheap 7 = some (.schedContext c 0)) (hc : c.scSporadic = false) : TcbOk wAagS σ := fun p x sc hp hs => by
  obtain ⟨-, rfl⟩ := ht p x hp
  obtain rfl : (7 : ObjRef) = sc := Option.some.inj hs
  exact ⟨fun _ => canRead_lo (Or.inr rfl), c, 0, h7, hc⟩
theorem rP_tcb (o : Notification) : ∀ p x, (rPc o).kheap p = some (.tcb x) → p = 1 ∧ x = tS .restart := fun p x h => by
  by_cases hp : p = 7
  · subst hp; simp [rPc, updK_kheap] at h
  · rw [rPc, updK_kheap, Function.update_of_ne hp] at h; exact rS_tcb h
theorem hiTop_S (o : Notification) (ho : o.ntfnSc = none) : HiTopP wAagS Kd' PreS false false false false cp0 (rS .running o) := by
  have k := rS_k .running o
  have kr := rS_k .restart o
  have hk : (rS .running o).kheap (rS .running o).curThread = some (.tcb (tS .running)) := k.1
  have own : wAagS.objAbs 1 = wAagS.subject := lo_R (Or.inl rfl)
  have nobuf : ∀ b, ipcBufOfA false (tS .running) = some b → False := fun b hb => by simp [ipcBufOfA, tS, setReg, tLc, tLo, tcbF, defaultTcb] at hb
  have nc : ∀ sl c, capsOfState (rS .running o) sl = some c → c = .nullCap ∨ c = cU ∨ c = capS := fun sl c h => (rS_caps h).2
  have e1 : restartS (rS .running o) 1 (tS .running) = rS .restart o := by
    show stsAct (updK (rS .running o) 1 (.tcb {tS .running with tcbState := .restart})) 1 = _
    rw [rS_restart]; exact sch_S (Or.inr rfl) kr.1 kr.2.2.1 rfl rfl
  refine ⟨mS, ?_⟩
  exact
    { cur := rfl
      di :=
        { refined := rS_refined .running o (Or.inl rfl) ho
          qcap :=
            { epCap := fun sl p b r _ h => by rcases nc _ _ h with h | h | h <;> simp [cU, capS] at h
              ntfnCap := fun sl p b r _ h => by rcases nc _ _ h with h | h | h <;> simp [cU, capS] at h
              replyCap := fun sl r rr _ h => by rcases nc _ _ h with h | h | h <;> simp [cU, capS] at h }
          own := own, thread := ⟨_, hk⟩
          send := fun ep R cg cgr hcp _ => by
            obtain ⟨sl, b, hcap, -, -⟩ := hcp.cap
            rcases nc _ _ hcap with h | h | h <;> simp [cU, capS] at h
          ntfn := fun sl n b R hh _ => by rcases nc _ _ hh.cap with h | h | h <;> simp [cU, capS] at h
          reply := fun sl r R hh => by rcases nc _ _ hh.cap with h | h | h <;> simp [cU, capS] at h
          noSwitch := fun p hp => by have e : (rS .running o).schedulerAction = .resumeCurThread := rfl; rw [e] at hp; cases hp }
      tk := tk_S (fun p x h => rS_tcb h) k.2.2.1 rfl
      tcb := ⟨_, hk, rfl, fun b hb => (nobuf b hb).elim⟩
      bound := fun sl sc scp sc' n t hh h1 h2 => by
        rcases nc _ _ hh.cap with h | h | h <;> simp [cU, capS] at h
        obtain ⟨e7, -⟩ := h
        rw [e7] at h1; have e8 := h1.symm.trans k.2.2.1; cases e8
        obtain rfl : (1 : ObjRef) = t := Option.some.inj h2
        exact canRead_lo (Or.inl rfl)
      flt := fun f hf => by
        have hf2 : (Except.error f, rS .running o) ∈ ((frontM 1 cp0 mS : FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)).run (rS .running o)).1 := hf
        rw [front_S k.1 k.2.1] at hf2
        cases (Prod.mk.inj (Set.mem_singleton_iff.mp hf2)).1
      err := fun e => ⟨_, hk, fun p hp => (nobuf p hp).elim⟩
      fin := fun a oper hf hd => by
        have hf2 : (Except.ok a, rS .running o) ∈ ((frontM 1 cp0 mS : FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)).run (rS .running o)).1 := hf
        rw [front_S k.1 k.2.1] at hf2
        obtain rfl : a = aSc := Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.mp hf2)).1
        have hd2 : (Except.ok oper, rS .running o) ∈ ((decStep false cp0 1 mS aSc : SEMonad DetExt Invocation).run (rS .running o)).1 := hd
        rw [dec_S k.1] at hd2
        obtain rfl : oper = ivS := Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.mp hd2)).1
        refine ⟨_, k.1, tk_S (fun p x h => rS_tcb h) k.2.2.1 rfl, own, ⟨?_, fun y hy r hr => ?_⟩⟩
        · show PreS ivS (restartS (rS .running o) 1 (tS .running))
          rw [e1]
          exact ⟨fun h => h.elim, fun _ => ⟨fun h => h.elim, fun _ => ⟨canRead_lo (Or.inr rfl), scT, 0, kr.2.2.1⟩⟩⟩
        · change y ∈ ((performInvocation false false false ivS : PMonad DetExt (List Data)) (restartS (rS .running o) 1 (tS .running))).1 at hy
          rw [e1, perf_S] at hy
          obtain rfl := Set.mem_singleton_iff.mp hy
          have p1 : (rPc o).kheap 1 = some (.tcb (tS .restart)) := by rw [rPc, updK_kheap, Function.update_of_ne (by decide)]; exact kr.1
          exact ⟨tk_S (c := scC) (rP_tcb o) (by simp [rPc, updK_kheap]) rfl, tS .restart, p1, fun p hp => (nobuf p hp).elim⟩ }
theorem dr_S (o : Notification) (τ : State DetExt) : DecRel wAagS (rS .running o).curThread cp0 (rS .running o) τ where
  fin sl th h := by rcases (rS_caps h).2 with h | h | h <;> simp [cU, capS] at h
  arch slot cap hl label args ci a ex hcap _ := by
    have hl2 : (Except.ok (cap, slot), rS .running o) ∈ ((lookupCapAndSlot (Z := DetExt) 1 cp0 : LFMonad DetExt (Cap × CslotPtr)).run (rS .running o)).1 := hl
    have k := rS_k .running o
    have hr : (lookupSlotForThread (Z := DetExt) 1 (dataToCptr 0)).run (rS .running o) = ({(.ok (slotU, []), rS .running o)}, False) := by
      rw [lookupSlotForThread_eqD k.1]
      show (resolveAddressBits' (Z := DetExt) (.cnodeCap 4 1 gU, dataToCptr 0)).run _ = _
      rw [resolve_leafD (by simp [gU]) (by decide) (by decide) (by decide)]
      have : (4, (((dataToCptr 0).drop gU.length).take 1)) = slotU := by decide
      rw [this]
    have e : (lookupCapAndSlot (Z := DetExt) 1 cp0).run (rS .running o) = ({(Except.ok (capS, slotU), rS .running o)}, False) := by
      unfold lookupCapAndSlot
      rw [run_bind_okA hr]; dsimp only
      rw [run_bind_okA (run_liftEA (show getCap (Z := DetExt) slotU (rS .running o) = ({(capS, rS .running o)}, False) from
        getCap_cnodeD k.2.1 csS_wf (show csS [false] = some capS by simp [csS])))]
      rfl
    rw [e] at hl2
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.mp hl2)).1)
    simp [capS] at hcap
/-- `rr7`'s `hKe` on `Kd'`: vacuous, `RdK` admits no endpoint cap. -/
theorem hKe_S : ∀ σ : State DetExt, Kd' σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → wAagS.objAbs q.1 = wAagS.subject →
    wAagS.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv wAagS r σ z.epQueue := fun σ hK q r b g hc _ => by
  rcases hK.1 q (.endpointCap r b g) hc with h | ⟨⟨_, _, _, h⟩, -⟩ <;> cases h
/-- **`handleInvocation_rr7`, witnessed** on `SchedContextConsumed`: every premise holds on the two states, both runs have the outcome, the results are related and the states differ. -/
theorem rr7_consumed_witness (hcb3 : 3 ≤ resetChunkBits) (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PolicyWfNI wAagS ∧ PasRefined wAagS (rS .running o) ∧ PasRefined wAagS (rS .running o') ∧
    ∃ x y : Except Unit Unit × State DetExt,
      x ∈ ((handleInvocation false false false false cp0 : PMonad DetExt Unit) (rS .running o)).1 ∧
      y ∈ ((handleInvocation false false false false cp0 : PMonad DetExt Unit) (rS .running o')).1 ∧
      x.1 = y.1 ∧ ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  have run : ∀ o, ((Except.ok () : Except Unit Unit), rF o) ∈ ((handleInvocation false false false false cp0 : PMonad DetExt Unit) (rS .running o)).1 := fun o => by
    show _ ∈ ((handleInvocation false false false false cp0 : PMonad DetExt Unit).run (rS .running o)).1
    rw [hi_S]; exact Set.mem_singleton _
  have k3 : ∀ o, (rF o).kheap 3 = some (.notification o) := fun o => by
    rw [rF, updK_kheap, Function.update_of_ne (by decide), rPc, updK_kheap, Function.update_of_ne (by decide)]; exact (rS_k .restart o).2.2.2
  have r := handleInvocation_rr7 wAagS ExL.lo (K := Kd') (rdCtx_rdK' wAagS_wfNI ExL.lo) ffCtx_rdK' hcb3 hKe_S (fun _ _ => False) false false false false cp0
    (fun _ _ _ _ _ _ _ _ _ h => h.elim) (rS_pair o o' hne).1 (rS_pair o o' hne).2.1 (dr_S o _) (hiTop_S o ho) (hiTop_S o' ho') _ (run o) _ (run o')
  refine ⟨wAagS_wfNI, rS_refined _ o (Or.inl rfl) ho, rS_refined _ o' (Or.inl rfl) ho', _, _, run o, run o', r.1, r.2.1, r.2.2, fun h => hne ?_⟩
  have h' : (rF o).kheap 3 = (rF o').kheap 3 := congrArg (fun σ : State DetExt => σ.kheap 3) h
  rw [k3, k3] at h'; cases h'; rfl
end
end Fl4ProofsA64.P4
