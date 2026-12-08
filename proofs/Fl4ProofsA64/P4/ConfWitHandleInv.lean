/-
P4 (DESIGN.md §9), confidentiality **C5 witness: `handleInvocation_rr` on the `vS` pair** (`ConfHandleInv`).

Part 1: the `State Z` forms of the look-up evaluations of `ConfWitUnwrap` / `FrontEndExtraA` (`State Unit` there): `getCap` of a CNode slot, the leaf of `resolveAddressBits'`, `lookupSlotForThread`, the looked-up cap, the extra cptrs. No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfHandleInv
import Fl4ProofsA64.P4.ConfWitFfArm
import Fl4ProofsA64.P4.ConfWitUnwrap
import Fl4ProofsA64.P4.ConfWitTopFull
import Fl4ProofsA64.P4.ConfWitCancel

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {Z : Type} [StateExt Z]

theorem getCap_cnodeD {σ : State Z} {o : ObjRef} {sz : Nat} {cs : CnodeContents} {l : List Bool} {c : Cap}
    (hk : σ.kheap o = some (.cnode sz cs)) (hw : wellFormedCnodeN sz cs) (hc : cs l = some c) :
    getCap (Z := Z) (o, l) σ = ({(c, σ)}, False) := by
  have ho : getObject (Z := Z) o σ = ({(.cnode sz cs, σ)}, False) := by
    show Fl4Spec.NonDet.assertOpt (σ.kheap o) σ = _
    rw [hk]; rfl
  unfold getCap
  dsimp only
  rw [nd_bind_one ho]
  show (Fl4Spec.NonDet.assert (wellFormedCnodeN sz cs) >>= fun _ => (pure cs : SMonad Z _) >>= fun caps => Fl4Spec.NonDet.assertOpt (caps l)) σ = _
  rw [nd_bind_singleA (assert_trueA hw σ), nd_pure_bind']
  show Fl4Spec.NonDet.assertOpt (cs l) σ = _
  rw [hc]; rfl

theorem resolve_leafD {σ : State Z} {o : ObjRef} {r : Nat} {g cref : List Bool} (hne : r + g.length ≠ 0) (hg : g <+: cref)
    (hl : r + g.length ≤ cref.length) (hr : cref.drop (r + g.length) = []) :
    (resolveAddressBits' (Z := Z) (.cnodeCap o r g, cref)).run σ =
      ({(.ok ((o, (cref.drop g.length).take r), []), σ)}, False) := by
  unfold resolveAddressBits'
  simp only [dif_neg hne]
  have h1 : (NonDetE.whenE (¬ g <+: cref) (NonDetE.throwError (LookupFailure.guardMismatch cref.length g)) :
      LFMonad Z Unit).run σ = ({(.ok (), σ)}, False) := by
    unfold NonDetE.whenE; rw [if_neg (not_not.mpr hg)]; rfl
  have h2 : (NonDetE.whenE (cref.length < r + g.length) (NonDetE.throwError (LookupFailure.depthMismatch cref.length (r + g.length))) :
      LFMonad Z Unit).run σ = ({(.ok (), σ)}, False) := by
    unfold NonDetE.whenE; rw [if_neg (not_lt.mpr hl)]; rfl
  rw [run_bind_okA h1, run_bind_okA h2]
  try dsimp only
  rw [run_bind_okA (rfl : (NonDetE.returnOk ((cref.drop g.length).take r) : LFMonad Z _).run σ = _)]
  try dsimp only
  rw [dif_pos hr]
  rfl

theorem lookupSlotForThread_eqD {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (cref : CapRef) : (lookupSlotForThread (Z := Z) t cref).run σ = (resolveAddressBits' (Z := Z) (x.tcbCtable, cref)).run σ := by
  unfold lookupSlotForThread resolveAddressBits
  rw [run_bind_okA (run_liftEA (getTcb_oneAD hk))]

theorem lcs_okD {σ : State Z} {t : ObjRef} {cptr : CapRef} {sl : CslotPtr} {rest : CapRef} {a : Cap} (x : ObjRef)
    (h : (lookupSlotForThread (Z := Z) t cptr).run σ = ({(.ok (sl, rest), σ)}, False))
    (hg : getCap (Z := Z) sl σ = ({(a, σ)}, False)) :
    (capFaultOnFailure (Z := Z) x false (lookupCapAndSlot t cptr)).run σ = ({(.ok (a, sl), σ)}, False) := by
  unfold capFaultOnFailure
  apply run_handleE_okA
  unfold lookupCapAndSlot
  rw [run_bind_okA h]
  dsimp only
  rw [run_bind_okA (run_liftEA hg)]; rfl

theorem getExtraCptrs_someD {σ : State Z} {sb : Word} {mi : MessageInfo} (h3 : unat mi.miExtraCaps ≤ 3)
    (hal : ∀ k, k < 128 → (bufAddrA sb k).toNat % 8 = 0) :
    getExtraCptrs (Z := Z) (some sb) mi σ =
      ({(xCptrsA σ.machineState.underlyingMemory sb (unat mi.miExtraCaps), σ)}, False) := by
  unfold getExtraCptrs
  dsimp only
  rw [show bufferCptrIndex + unat mi.miExtraCaps - bufferCptrIndex = unat mi.miExtraCaps by omega]
  unfold Fl4Spec.NonDet.liftM
  rw [nd_bind_singleA' (mapM_loadAD sb _ σ fun k hk => hal k (by
    simp [List.mem_range'] at hk; unfold bufferCptrIndex msgMaxLength at hk; omega))]
  simp [xCptrsA, bufferCptrIndex, msgMaxLength, Fl4Spec.NonDet.pure]



/-! ### The states `hSS o = emb (vS o)` and the front phase on them -/

/-- `vS o` with the invoking thread `1` as the current one (`exS`'s `curThread` is an arbitrary element). -/
def vC (o : Notification) : State Unit := { vS o with curThread := 1 }

theorem vC_kheap (o : Notification) (x : ObjRef) : (vC o).kheap x = uK o x := rfl

def hSS (o : Notification) : State DetExt := emb (vC o)

theorem hSS_k1 (o : Notification) : (hSS o).kheap 1 = some (.tcb tU) := by simp [hSS, emb_kheap, vC_kheap, uK]
theorem hSS_k2 (o : Notification) : (hSS o).kheap 2 = some (.endpoint .idleEP) := by simp [hSS, emb_kheap, vC_kheap, uK]
theorem hSS_k4 (o : Notification) : (hSS o).kheap 4 = some (.cnode 1 csF) := by simp [hSS, emb_kheap, vC_kheap, uK]
theorem hSS_mem (o : Notification) (q : Word) : (hSS o).machineState.underlyingMemory q = 0 := rfl

abbrev cp0 : CapRef := dataToCptr 0
abbrev mi0 : MessageInfo := ⟨6, 1, 0, 7⟩

theorem hSS_hr (o : Notification) : (lookupSlotForThread (Z := DetExt) 1 (dataToCptr 0)).run (hSS o) = ({(.ok (slotU, []), hSS o)}, False) := by
  rw [lookupSlotForThread_eqD (hSS_k1 o)]
  show (resolveAddressBits' (Z := DetExt) (.cnodeCap 4 1 gU, dataToCptr 0)).run (hSS o) = _
  rw [resolve_leafD (by simp [gU]) (by decide) (by decide) (by decide)]
  have : (4, (((dataToCptr 0).drop gU.length).take 1)) = slotU := by decide
  rw [this]

theorem hSS_hgc (o : Notification) : getCap (Z := DetExt) slotU (hSS o) = ({(capU, hSS o)}, False) :=
  getCap_cnodeD (hSS_k4 o) csF_wf (by simp [csF, capU])

theorem lcs_run (o : Notification) : (lookupCapAndSlot (Z := DetExt) 1 cp0 : LFMonad DetExt (Cap × CslotPtr)).run (hSS o) = ({(Except.ok (capU, slotU), hSS o)}, False) := by
  unfold lookupCapAndSlot
  rw [run_bind_okA (hSS_hr o)]
  dsimp only
  rw [run_bind_okA (run_liftEA (hSS_hgc o))]
  rfl

theorem lcs_main (o : Notification) : (lookupCapAndSlot (Z := DetExt) 1 cp0 : LFMonad DetExt (Cap × CslotPtr)) (hSS o) = ({(Except.ok (capU, slotU), hSS o)}, False) := lcs_run o

theorem front_eval (o : Notification) :
    (frontM 1 cp0 mi0 : FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)).run (hSS o) =
      ({(.ok (slotU, capU, [(capU, slotU)], some 4096), hSS o)}, False) := by
  have hk1 := hSS_k1 o
  have hk4 := hSS_k4 o
  have h0 : ∀ p, loadWordAtA (hSS o).machineState.underlyingMemory p = 0 := by
    intro p
    unfold loadWordAtA
    have hz : ∀ q, (hSS o).machineState.underlyingMemory q = 0 := fun q => rfl
    simp only [hz]
    decide
  have hg : getExtraCptrs (Z := DetExt) (some 4096) mi0 (hSS o) = ({([dataToCptr 0], hSS o)}, False) := by
    rw [getExtraCptrs_someD (by decide) (fun k hk' => by exact bufAddr_align (by decide) k hk')]
    simp [xCptrsA, h0]
  have hr := hSS_hr o
  have hgc := hSS_hgc o
  have hl1 := lcs_okD (ofBl (dataToCptr 0)) hr hgc
  have hm : (Fl4Spec.NonDetE.mapME (fun cptr => capFaultOnFailure (Z := DetExt) (ofBl cptr) false (lookupCapAndSlot 1 cptr))
      [dataToCptr 0]).run (hSS o) = ({(.ok [(capU, slotU)], hSS o)}, False) := mapME_cons_okA hl1 rfl
  have hl : (lookupExtraCaps (Z := DetExt) 1 (some 4096) mi0).run (hSS o) = ({(.ok [(capU, slotU)], hSS o)}, False) := by
    unfold lookupExtraCaps
    rw [run_bind_okA (run_liftEA hg)]
    exact hm
  have hb : lookupIpcBuffer (Z := DetExt) false 1 (hSS o) = ({(some 4096, hSS o)}, False) := by
    rw [lookupIpcBuffer_eqAD hk1 false, ipcBuf_U]
  unfold frontM
  rw [run_bind_okA hl1]
  try dsimp only
  rw [run_bind_okA (run_liftEA hb)]
  try dsimp only
  rw [run_bind_okA hl]
  rfl

/-! ### The single-state premises on `hSS o` -/

abbrev aagWD : PASA ExL := wAag gD ExL.lo

theorem vC_witSt {o : Notification} (ho : o.ntfnSc = none) : WitSt (vC o) :=
  ⟨(vS_witSt ho).cdt, (vS_witSt ho).irq, (vS_witSt ho).asid, (vS_witSt ho).shape⟩

theorem hSS_refined (o : Notification) (ho : o.ntfnSc = none) : PasRefined aagWD (hSS o) := pasRefined_emb.2 (wit_refinedD (vC_witSt ho))
theorem hSS_own : aagWD.objAbs 1 = aagWD.subject := by simp [wAag]
theorem hSS_cur (o : Notification) : (hSS o).curThread = 1 := rfl

theorem hSS_noSwitch (o : Notification) : NoSwitch (hSS o) := fun p h => by
  have e : (hSS o).schedulerAction = .resumeCurThread := rfl
  rw [e] at h; cases h

theorem vC_witQ (o : Notification) : WitQ (vC o) where
  queue e q hk u hu := by
    rw [vC_kheap] at hk
    unfold uK at hk
    split_ifs at hk <;> first | (cases hk; simp [Endpoint.epQueue] at hu; done) | cases hk
  capEp p n cs l e b R hk hc := by
    rw [vC_kheap] at hk
    unfold uK at hk
    split_ifs at hk <;> first | (cases hk; unfold csF at hc; split_ifs at hc <;> first | (cases hc; exact ⟨.idleEP, by simp [vC_kheap, uK]⟩) | cases hc) | cases hk

theorem hSS_invQ (o : Notification) (ho : o.ntfnSc = none) : AcInvQcapA (hSS o) := by
  have h := (vC_witSt ho).invQ (vC_witQ o)
  exact ⟨h.epCap, h.ntfnCap, h.replyCap⟩

theorem hSS_caps_ne {o : Notification} {sl : CslotPtr} {c : Cap} (h : capsOfState (hSS o) sl = some c) :
    (sl = slotU ∧ c = capU) ∨ c = .nullCap ∨ c = frS ∨ c = frR ∨ c = .cnodeCap 4 1 gU := vSD_caps h

theorem mrPairs_five {ms : List Word} (h : ms.length ≤ 5) : ∀ q ∈ mrPairs ms, q.1 = 5 := by
  intro q hq
  unfold mrPairs at hq
  have hl : (ms.drop 4).length ≤ 1 := by simp; omega
  rcases hd : ms.drop 4 with _ | ⟨w, _ | ⟨w', rest⟩⟩
  · rw [hd] at hq; simp at hq
  · rw [hd] at hq
    have : (List.range' 5 116).zip [w] = [(5, w)] := rfl
    rw [this] at hq
    simp at hq; rw [hq]
  · rw [hd] at hl; simp at hl

theorem msgErr_len (e : SyscallError) : (msgFromSyscallError e).2.length ≤ 5 := by
  cases e with
  | failedLookup s lf => cases lf <;> simp [msgFromSyscallError, msgFromLookupFailure]
  | _ => simp [msgFromSyscallError]

theorem hSS_err (o : Notification) (e : SyscallError) : RfkPre 1 (msgFromSyscallError e).2 (hSS o) := by
  refine ⟨tU, hSS_k1 o, fun p hp q hq => ?_⟩
  have h5 := mrPairs_five (msgErr_len e) q hq
  have hp' : p = 4096 := by
    have : ipcBufOfA true tU = some 4096 := by simp [ipcBufOfA, tU, frS]
    rw [this] at hp; exact (Option.some.inj hp).symm
  subst hp'
  rw [h5]
  refine ⟨by decide, ?_⟩
  refine ⟨.armSmallPage, ?_⟩
  have h : bufAddr 4096 5 &&& ~~~(mask (pageBitsForSize .armSmallPage)) = 4096 := by decide
  rw [h]
  simp [hSS, emb_kheap, vC_kheap, uK]

/-! ### The state after `setThreadState 1 .restart`, and the invocation on it -/

abbrev tU' : Tcb := { tU with tcbState := .restart }

def r1U (o : Notification) : State Unit := stsAct (updK (vC o) 1 (.tcb tU')) 1

theorem stsAct_emb (σ : State Unit) (t : ObjRef) : stsAct (emb σ) t = emb (stsAct σ t) := by
  unfold stsAct
  have hs : schedulable t (emb σ) = schedulable t σ := rfl
  by_cases h : t = σ.curThread ∧ σ.schedulerAction = .resumeCurThread ∧ ¬ schedulable t σ = true
  · rw [if_pos (show t = (emb σ).curThread ∧ (emb σ).schedulerAction = .resumeCurThread ∧ ¬ schedulable t (emb σ) = true from h), if_pos h]
    rfl
  · rw [if_neg (show ¬ (t = (emb σ).curThread ∧ (emb σ).schedulerAction = .resumeCurThread ∧ ¬ schedulable t (emb σ) = true) from fun h' => h h')]
    rw [if_neg h]

theorem restartS_eq (o : Notification) : restartS (hSS o) 1 tU = emb (r1U o) := by
  unfold restartS r1U hSS
  rw [show updK (emb (vC o)) 1 (.tcb { tU with tcbState := .restart }) = emb (updK (vC o) 1 (.tcb tU')) from rfl, stsAct_emb]

theorem r1U_kheap (o : Notification) : (r1U o).kheap = Function.update (vC o).kheap 1 (some (.tcb tU')) := by
  unfold r1U; rw [stsAct_kheap]; simp [updK]

theorem r1U_cur (o : Notification) : (emb (r1U o)).curThread = 1 := by
  unfold r1U stsAct; split_ifs <;> rfl

theorem vC_ep {o : Notification} {e : ObjRef} {q : Endpoint} (hk : (vC o).kheap e = some (.endpoint q)) : q = .idleEP := by
  rw [vC_kheap] at hk
  unfold uK at hk
  split_ifs at hk <;> first | (cases hk; rfl) | cases hk

theorem r1U_witSt (o : Notification) (ho : o.ntfnSc = none) : WitSt (r1U o) :=
  ((vC_witSt ho).upd 1 (Or.inr (Or.inl ⟨tU', rfl, by decide,
    witTcb_state tU_wit (fun o a h => by simp [tcbStToAuth] at h) (fun _ _ _ h => nomatch h)⟩))).stsAct' 1

theorem r1U_witQ (o : Notification) : WitQ (r1U o) where
  queue e q hk u hu := by
    rw [r1U_kheap] at hk
    by_cases he : e = 1
    · subst he; simp at hk
    · rw [Function.update_of_ne he] at hk
      rw [vC_ep hk] at hu
      simp [Endpoint.epQueue] at hu
  capEp p n cs l e b R hk hc := by
    rw [r1U_kheap] at hk
    by_cases hp : p = 1
    · subst hp; simp at hk
    · rw [Function.update_of_ne hp] at hk
      obtain ⟨q, hq⟩ := (vC_witQ o).capEp p n cs l e b R hk hc
      refine ⟨q, ?_⟩
      rw [r1U_kheap]
      have he : e ≠ 1 := fun h => by subst h; simp [vC_kheap, uK] at hq
      rw [Function.update_of_ne he]; exact hq

theorem r1_refined (o : Notification) (ho : o.ntfnSc = none) : PasRefined aagWD (emb (r1U o)) := pasRefined_emb.2 (wit_refinedD (r1U_witSt o ho))
theorem r1_invQ (o : Notification) (ho : o.ntfnSc = none) : AcInvQcapA (emb (r1U o)) := by
  have h := (r1U_witSt o ho).invQ (r1U_witQ o)
  exact ⟨h.epCap, h.ntfnCap, h.replyCap⟩
theorem r1_k1 (o : Notification) : (emb (r1U o)).kheap 1 = some (.tcb tU') := by simp [emb_kheap, r1U_kheap]
theorem r1_k2 (o : Notification) : (emb (r1U o)).kheap 2 = some (.endpoint .idleEP) := by
  simp [emb_kheap, r1U_kheap, Function.update_of_ne (show (2 : ObjRef) ≠ 1 by decide), vC_kheap, uK]
theorem r1_k4 (o : Notification) : (emb (r1U o)).kheap 4 = some (.cnode 1 csF) := by
  simp [emb_kheap, r1U_kheap, Function.update_of_ne (show (4 : ObjRef) ≠ 1 by decide), vC_kheap, uK]

theorem r1_epCapPre (o : Notification) (ho : o.ntfnSc = none) : EpCapPre aagWD 1 2 rwF (emb (r1U o)) :=
  ⟨r1_refined o ho, r1_invQ o ho,
    ⟨slotU, 0, by unfold capsOfState; show (match (emb (r1U o)).kheap 4 with | some ko => capOf ko [false] | none => none) = _; rw [r1_k4 o]; simp [capOf, csF, capU], Or.inr ⟨1, csF, r1_k4 o, csF_wf⟩, by simp [wAag, slotU]⟩,
    ⟨tU', r1_k1 o⟩⟩

theorem r1_noRecv (o : Notification) : NoReceiver 2 (emb (r1U o)) := fun q hq => by
  rw [r1_k2 o] at hq; cases hq; exact Or.inl rfl

theorem r1_tcbOk (o : Notification) : TcbOk aagWD (emb (r1U o)) :=
  TcbOk.of_kheap (tcbOk_updK_tcb (σ := emb (vC o)) (vSD_tcbOk aagWD o) (t := 1) (x := tU) (x' := tU') (by simp [emb_kheap, vC_kheap, uK]) rfl)
    (by simp [emb_kheap, r1U_kheap, updK])

theorem perf_ep_eval {σ : State DetExt} (hk : σ.kheap 2 = some (.endpoint .idleEP)) :
    (performInvocation false false false (.invokeEndpoint 2 0 false false) : PMonad DetExt (List Data)).run σ = ({(.ok [], σ)}, False) := by
  have hs : (sendIpc false false 0 false false false σ.curThread 2 : SMonad DetExt Unit) σ = ({((), σ)}, False) := by
    unfold sendIpc
    rw [nd_bind_one (getEndpoint_eq hk)]
    rfl
  have hi : (do let thread ← NonDet.gets (fun s : State DetExt => s.curThread)
                sendIpc false false 0 false false false thread 2
                return ([] : List Data) : SMonad DetExt (List Data)) σ = ({([], σ)}, False) := by
    rw [nd_bind_one (show (NonDet.gets (fun s : State DetExt => s.curThread)) σ = ({(σ.curThread, σ)}, False) from rfl), nd_bind_one hs]
    rfl
  exact run_liftEA hi

/-! ### `HiPre`, `DecRel` and `FinS` on `hSS o` -/

abbrev Kd : State DetExt → Prop := fun σ => RdK aagWD (trunc σ)
abbrev Wd : Invocation → State DetExt → Prop := fun _ _ => False
abbrev operE : Invocation := .invokeEndpoint 2 0 false false
abbrev a0 : CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef := (slotU, capU, [(capU, slotU)], some 4096)

theorem front_eq (o : Notification) : (frontM 1 cp0 mi0 : FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)) (hSS o) =
    ({(Except.ok a0, hSS o)}, False) := front_eval o

theorem front_mem {o : Notification} {a : CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef}
    (h : (Except.ok a, hSS o) ∈ ((frontM 1 cp0 mi0 : FMonad DetExt _) (hSS o)).1) : a = a0 := by
  rw [front_eq o] at h
  exact Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.mp h)).1

theorem front_no_err {o : Notification} {f : Fault} :
    (Except.error f, hSS o) ∉ ((frontM 1 cp0 mi0 : FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)) (hSS o)).1 := by
  intro h
  rw [front_eq o] at h
  cases (Prod.mk.inj (Set.mem_singleton_iff.mp h)).1

theorem dec_mem {o : Notification} {oper : Invocation} (h : (Except.ok oper, hSS o) ∈ ((decStep false cp0 1 mi0 a0) (hSS o)).1) : oper = operE := by
  have hk := hSS_k1 o
  have hal : ∀ sb, some (4096 : ObjRef) = some sb → ∀ k, k < 128 → (bufAddrA sb k).toNat % 8 = 0 := fun sb hsb k hk' => by
    cases hsb; exact bufAddr_align (by decide) k hk'
  unfold decStep at h
  rcases bindE_mem h with ⟨args, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨a', s', hm, e'⟩ := liftE_mem h1
    rw [getMrs_eqAD hk (some 4096) hal] at hm
    obtain ⟨-, e2⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hm)
    obtain ⟨-, e3⟩ := Prod.mk.inj (show (Except.ok args, s1) = (Except.ok a', s') from e')
    have e4 : s1 = hSS o := e3.trans e2
    subst e4
    obtain ⟨-, e5⟩ := decode_endpoint (s := hSS o) h2
    rw [e5]
    simp [operE, rwF]
  · obtain ⟨a', s', -, e'⟩ := liftE_mem h1
    cases (Prod.mk.inj e').1

theorem fin_pre (o : Notification) (ho : o.ntfnSc = none) : FinS aagWD Kd Wd false false false 1 operE (hSS o) := by
  refine ⟨tU, hSS_k1 o, TcbOk.of_kheap (vSD_tcbOk aagWD o) rfl, hSS_own, ⟨?_, ?_⟩⟩
  · rw [restartS_eq]
    show EpArmPre aagWD 2 false false false false false (emb (r1U o))
    unfold EpArmPre
    rw [r1U_cur o]
    refine ⟨hSS_own, rwF, by simp [rwF], r1_epCapPre o ho, ?_⟩
    rw [if_neg (by decide)]
    exact Or.inr (Or.inr ⟨rfl, ⟨.idleEP, r1_k2 o⟩, r1_noRecv o⟩)
  · intro y hy r hr
    rw [restartS_eq] at hy
    have e : (performInvocation false false false operE : PMonad DetExt (List Data)) (emb (r1U o)) = ({(.ok [], emb (r1U o))}, False) :=
      perf_ep_eval (r1_k2 o)
    rw [e] at hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    have hr' : ([] : List Data) = r := Except.ok.inj hr
    subst hr'
    exact ⟨r1_tcbOk o, tU', r1_k1 o, fun p hp q hq => by simp [mrPairs] at hq⟩

theorem hSS_hiPre (o : Notification) (ho : o.ntfnSc = none) : HiPre aagWD Kd Wd false false false false cp0 1 mi0 (hSS o) where
  cur := rfl
  di :=
    { refined := hSS_refined o ho
      qcap := hSS_invQ o ho
      own := by rw [hSS_cur]; exact hSS_own
      thread := ⟨tU, by rw [hSS_cur]; exact hSS_k1 o⟩
      send := fun ep R cg cgr hc hw => by
        obtain ⟨sl, b, hcap, -, -⟩ := hc.cap
        rcases hSS_caps_ne hcap with ⟨-, h⟩ | h | h | h | h
        · obtain ⟨rfl, -, -⟩ := Cap.endpointCap.inj h
          rw [if_neg (by decide)]
          exact Or.inr (Or.inr ⟨rfl, ⟨.idleEP, hSS_k2 o⟩, fun q hq => by rw [hSS_k2 o] at hq; cases hq; exact Or.inl rfl⟩)
        all_goals cases h
      ntfn := fun sl n b R hh _ => by rcases hSS_caps_ne hh.cap with ⟨-, h⟩ | h | h | h | h <;> cases h
      reply := fun sl r R hh => by rcases hSS_caps_ne hh.cap with ⟨-, h⟩ | h | h | h | h <;> cases h
      noSwitch := hSS_noSwitch o }
  tk := TcbOk.of_kheap (vSD_tcbOk aagWD o) rfl
  tcb := ⟨tU, hSS_k1 o, by rw [tU_regs, wMsg1_mi], fun b hb => by
    rw [ipcBuf_U] at hb
    obtain rfl : (4096 : ObjRef) = b := Option.some.inj hb
    have h2 : 2 ^ msgAlignBits = 1024 := by rw [msgAlignBits_eq]; norm_num
    refine ⟨by rw [h2]; decide, by rw [h2]; decide, fun a ha => gD_canRead (fun e => ?_)⟩
    subst e
    have := ha.1
    revert this
    decide⟩
  bound := fun sl sc scp sc' n t hh _ _ => by rcases hSS_caps_ne hh.cap with ⟨-, h⟩ | h | h | h | h <;> cases h
  flt := fun f hf => absurd hf front_no_err
  err := fun e => hSS_err o e
  fin := fun a oper hf hd => by
    have ha := front_mem hf
    subst ha
    have := dec_mem hd
    subst this
    exact fin_pre o ho

theorem hSS_decRel (o o' : Notification) : DecRel aagWD 1 cp0 (hSS o) (hSS o') where
  fin := fun sl th hc => by rcases hSS_caps_ne hc with ⟨-, h⟩ | h | h | h | h <;> cases h
  arch := fun slot cap hl label args ci a ex hcap _ => by
    have hm : (Except.ok (cap, slot), hSS o) ∈ ((lookupCapAndSlot (Z := DetExt) 1 cp0 : LFMonad DetExt (Cap × CslotPtr)) (hSS o)).1 := hl
    rw [lcs_main o] at hm
    have hc := Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.mp hm)).1
    rw [hcap] at hc
    simp [capU] at hc

/-! ### The two outcomes and the witness theorem -/

def finS (o : Notification) : State DetExt := stsAct (updK (emb (r1U o)) 1 (.tcb { tU' with tcbState := .running })) 1

theorem runWP {α : Type} {m : SMonad DetExt α} {s s' : State DetExt} {a : α} (h : m s = ({(a, s')}, False)) :
    (withoutPreemption m : PMonad DetExt α).run s = ({(.ok a, s')}, False) := by
  unfold withoutPreemption NonDetE.liftE
  rw [ExceptT.run_lift]
  show (m >>= _) s = _
  rw [nd_bind_one h]; rfl

theorem dec_eval (o : Notification) : (decStep false cp0 1 mi0 a0 : SEMonad DetExt Invocation).run (hSS o) = ({(.ok operE, hSS o)}, False) := by
  have hal : ∀ sb, some (4096 : ObjRef) = some sb → ∀ k, k < 128 → (bufAddrA sb k).toNat % 8 = 0 := fun sb hsb k hk' => by
    cases hsb; exact bufAddr_align (by decide) k hk'
  unfold decStep
  rw [run_bind_okA (run_liftEA (getMrs_eqAD (hSS_k1 o) (some 4096) hal mi0))]
  try dsimp only
  unfold decodeInvocation
  simp only [a0, capU, operE, rwF]
  rw [if_pos (by simp [AllowSend])]
  have h : ∀ i, i = operE → ExceptT.run (NonDetE.returnOk i : SEMonad DetExt Invocation) (hSS o) = ({(.ok operE, hSS o)}, False) := fun i hi => by
    subst hi; rfl
  apply h
  simp [operE, rwF]

theorem tail_eval (o : Notification) : (hiTail 1 false [] : SMonad DetExt Unit) (emb (r1U o)) = ({((), finS o)}, False) := by
  unfold hiTail getThreadState
  rw [nd_bind_one (threadGet_eqAD _ (r1_k1 o))]
  show (Fl4Spec.NonDet.when false (replyFromKernel 1 (0, [])) >>= fun _ => setThreadState 1 .running) (emb (r1U o)) = _
  rw [show (Fl4Spec.NonDet.when false (replyFromKernel (Z := DetExt) 1 (0, []))) = pure () from rfl, nd_pure_bind']
  rw [setThreadState_eq .running (r1_k1 o)]
  rfl

theorem hi_eval (o : Notification) : (handleInvocation false false false false cp0 : PMonad DetExt Unit).run (hSS o) = ({(.ok (), finS o)}, False) := by
  rw [handleInvocation_eq]
  rw [run_bind_okA (run_liftEA (rfl : (NonDet.gets fun s : State DetExt => s.curThread) (hSS o) = ({(1, hSS o)}, False)))]
  try dsimp only
  rw [hSS_cur o]
  rw [run_bind_okA (runWP (by rw [getMessageInfo_eqAD (hSS_k1 o), tU_regs, wMsg1_mi] : getMessageInfo (Z := DetExt) 1 (hSS o) = ({(mi0, hSS o)}, False)))]
  try dsimp only
  unfold syscall
  rw [run_bind_okA (runWP (m := ExceptT.run (frontM 1 cp0 mi0)) (front_eq o))]
  try dsimp only
  rw [run_bind_okA (runWP (m := ExceptT.run (decStep false cp0 1 mi0 a0)) (dec_eval o))]
  try dsimp only
  unfold finM
  rw [run_bind_okD (runWP (setThreadState_eq .restart (hSS_k1 o)))]
  try dsimp only
  rw [show stsAct (updK (hSS o) 1 (.tcb { tU with tcbState := .restart })) 1 = emb (r1U o) from restartS_eq o]
  rw [run_bind_okA (perf_ep_eval (r1_k2 o))]
  exact runWP (tail_eval o)


theorem finS_k0 (o : Notification) : (finS o).kheap 0 = some (.notification o) := by
  unfold finS
  rw [stsAct_kheap]
  simp [updK, emb_kheap, r1U_kheap, Function.update_of_ne (show (0 : ObjRef) ≠ 1 by decide), vC_kheap, uK]

theorem vC_n0 (o o' : Notification) : vC o' = updK (vC o) 0 (.notification o') := by
  unfold vC; rw [vS_n0 o o']; rfl

theorem hSS_n0 (o o' : Notification) : hSS o' = updK (hSS o) 0 (.notification o') := by
  unfold hSS; rw [vC_n0 o o']; rfl

theorem hSS_pair (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv aagWD (hSS o) (hSS o') ∧ AffectsEquiv aagWD ExL.lo (hSS o) (hSS o') ∧ hSS o ≠ hSS o' := by
  have e1 : hSS o = updK (hSS o) 0 (.notification o) := by rw [← hSS_n0 o o]
  refine ⟨?_, ?_, fun h => hne ?_⟩
  · have := (ReadsEquiv.refl aagWD (hSS o)).write_unobs (NonArch.notification o) (NonArch.notification o') gD_hidden
    rw [← e1, ← hSS_n0 o o'] at this
    exact this
  · have h2 : AffectsEquiv aagWD ExL.lo (hSS o) (hSS o) := fun _ => StatesEquivForLabels.refl _ _ _
    have := h2.write_unobs (NonArch.notification o) (NonArch.notification o') fun h => gD_hidden h.2
    rw [← e1, ← hSS_n0 o o'] at this
    exact this
  · have := congrArg (fun σ : State DetExt => σ.kheap 0) h
    simp [hSS, emb_kheap, vC_kheap, uK] at this
    exact this

/-- **`handleInvocation_rr` on a real two-run pair** (the A2-wit witness): the non-blocking `Send` on the endpoint `2` through `frontM` / `decodeInvocation` / `performInvocation_rr2` and the restart tail,
with `K = RdK ∘ trunc`, `ctx = rdCtx_rdK`, `c = ffCtx_rdK`, `W = ⊥` and no free hook; the two runs differ in the hidden notification `0`. -/
theorem handleInvocation_wit (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PasRefined aagWD (hSS o) ∧ PasRefined aagWD (hSS o') ∧ hSS o ≠ hSS o' ∧ ReadsEquiv aagWD (hSS o) (hSS o') ∧ AffectsEquiv aagWD ExL.lo (hSS o) (hSS o') ∧
    ∃ x ∈ ((handleInvocation false false false false cp0 : PMonad DetExt Unit) (hSS o)).1,
    ∃ y ∈ ((handleInvocation false false false false cp0 : PMonad DetExt Unit) (hSS o')).1,
      x.1 = y.1 ∧ ReadsEquiv aagWD x.2 y.2 ∧ AffectsEquiv aagWD ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨hI, hA, hn⟩ := hSS_pair o o' hne
  have key := handleInvocation_rr aagWD ExL.lo (rdCtx_rdK ExL.lo) ffCtx_rdK Wd false false false false cp0 (fun _ _ s t _ _ hs => hs.elim)
    hI hA (hSS_decRel o o') ⟨mi0, hSS_hiPre o ho⟩ ⟨mi0, hSS_hiPre o' ho'⟩
  have mem : ∀ p : Notification, (Except.ok (), finS p) ∈ ((handleInvocation false false false false cp0 : PMonad DetExt Unit) (hSS p)).1 := fun p => by
    show _ ∈ ((handleInvocation false false false false cp0 : PMonad DetExt Unit).run (hSS p)).1
    rw [hi_eval p]; exact Set.mem_singleton _
  refine ⟨hSS_refined o ho, hSS_refined o' ho', hn, hI, hA, _, mem o, _, mem o', ?_⟩
  obtain ⟨k1, k2, k3⟩ := key _ (mem o) _ (mem o')
  refine ⟨k1, k2, k3, fun h => hne ?_⟩
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [finS_k0] at this
  exact (KernelObject.notification.inj (Option.some.inj this))

end

end Fl4ProofsA64.P4
