/-
P4 (DESIGN.md §9), confidentiality **C3w, phase 2: the extra-cap witness with an unwrapped endpoint cap.**

On the states of `ConfWitBuf`, the sender (thread `1`) has a CSpace root `cnodeCap 4 1 (replicate 63 false)` (E1's `WitTcb.c1`: a CNode root), the CNode `4` holds
the endpoint cap `endpointCap 2 0 rwF` in slot `[false]` (`csF`), the message has one extra cap (`miExtraCaps = 1`), and the sender's buffer word 122
(the cptr) is `0` (the machine memory is zero). `doIpcTransfer 1 (some 2) 0 true 5` then looks the cap up (`lookupExtraCaps`, concretely: `resolve_leaf`,
`getCap_cnode`) and **unwraps it into the receiver's buffer word 122** (`doIpcTransfer_extra_eq`, the loop's unwrap branch). Both states `PasRefined`,
both outcomes `PasRefined`, the runs differ in the hidden notification `0`, the outcomes still differ and are `ReadsEquiv`. No premises.
-/
import Fl4ProofsA64.P4.ConfWitBuf

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

theorem getCap_cnode {σ : State Unit} {o : ObjRef} {sz : Nat} {cs : CnodeContents} {l : List Bool} {c : Cap}
    (hk : σ.kheap o = some (.cnode sz cs)) (hw : wellFormedCnodeN sz cs) (hc : cs l = some c) :
    getCap (Z := Unit) (o, l) σ = ({(c, σ)}, False) := by
  have ho : getObject (Z := Unit) o σ = ({(.cnode sz cs, σ)}, False) := by
    show Fl4Spec.NonDet.assertOpt (σ.kheap o) σ = _
    rw [hk]; rfl
  unfold getCap
  dsimp only
  rw [nd_bind_one ho]
  show (Fl4Spec.NonDet.assert (wellFormedCnodeN sz cs) >>= fun _ => (pure cs : SMonad Unit _) >>= fun caps => Fl4Spec.NonDet.assertOpt (caps l)) σ = _
  rw [nd_bind_singleA (assert_trueA hw σ), nd_pure_bind']
  show Fl4Spec.NonDet.assertOpt (cs l) σ = _
  rw [hc]; rfl

theorem resolve_leaf {σ : State Unit} {o : ObjRef} {r : Nat} {g cref : List Bool} (hne : r + g.length ≠ 0) (hg : g <+: cref)
    (hl : r + g.length ≤ cref.length) (hr : cref.drop (r + g.length) = []) :
    (resolveAddressBits' (Z := Unit) (.cnodeCap o r g, cref)).run σ =
      ({(.ok ((o, (cref.drop g.length).take r), []), σ)}, False) := by
  unfold resolveAddressBits'
  simp only [dif_neg hne]
  have h1 : (NonDetE.whenE (¬ g <+: cref) (NonDetE.throwError (LookupFailure.guardMismatch cref.length g)) :
      LFMonad Unit Unit).run σ = ({(.ok (), σ)}, False) := by
    unfold NonDetE.whenE; rw [if_neg (not_not.mpr hg)]; rfl
  have h2 : (NonDetE.whenE (cref.length < r + g.length) (NonDetE.throwError (LookupFailure.depthMismatch cref.length (r + g.length))) :
      LFMonad Unit Unit).run σ = ({(.ok (), σ)}, False) := by
    unfold NonDetE.whenE; rw [if_neg (not_lt.mpr hl)]; rfl
  rw [run_bind_okA h1, run_bind_okA h2]
  try dsimp only
  rw [run_bind_okA (rfl : (NonDetE.returnOk ((cref.drop g.length).take r) : LFMonad Unit _).run σ = _)]
  try dsimp only
  rw [dif_pos hr]
  rfl

/-! ### The states -/

def wMsg1 : Word := messageInfoToData ⟨6, 1, 0, 7⟩
def gU : List Bool := List.replicate 63 false
def capU : Cap := .endpointCap 2 0 rwF
def slotU : CslotPtr := (4, [false])

/-- The sender: as `tW frS`, with one extra cap in the message and the CNode `4` as CSpace root. -/
def tU : Tcb := { (setReg (tcbF .running none) msg_info_register wMsg1) with
  tcbIpcframe := frS, tcbIpcBuffer := 0, tcbCtable := .cnodeCap 4 1 gU }

theorem tU_regs : tU.tcbArch.tcbContext.userRegs msg_info_register = wMsg1 := by
  simp [tU, setReg, setRegUc, archTcbContextSet, archTcbContextGet, Function.update_self]

theorem wMsg1_mi : dataToMessageInfo wMsg1 = ⟨6, 1, 0, 7⟩ := by
  unfold wMsg1; first | rfl | decide

theorem nLen_tU : nLen tU = 6 := by unfold nLen; rw [tU_regs, wMsg1_mi]

theorem tU_wit : WitTcb tU :=
  { c1 := Or.inr ⟨4, 1, gU, rfl, by decide⟩, c2 := rfl, c3 := frS_wit, c4 := rfl, c5 := rfl, c6 := rfl, c7 := rfl,
    sc := (fun _ h => nomatch h), vcpu := rfl, run := rfl, dom := rfl, st := stAuth_none (Or.inl rfl),
    rr := fun _ _ _ h => (by cases h), bn := fun _ h => (by cases h), buf := Nat.zero_mod _ }

def uK (n0 : Notification) : ObjRef → Option KernelObject := fun x =>
  if x = 0 then some (.notification n0) else if x = 1 then some (.tcb tU) else if x = 2 then some (.endpoint .idleEP)
  else if x = 4 then some (.cnode 1 csF) else if x = 5 then some (.tcb (tW frR))
  else if x = 4096 then some (.archObj (.dataPage false .armSmallPage))
  else if x = 8192 then some (.archObj (.dataPage false .armSmallPage)) else none

/-- As `bS`, with zero machine memory. -/
def uS (n0 : Notification) : State Unit :=
  { exS with kheap := uK n0, cdt := (fun _ => none), interruptIrqNode := (fun _ => 100), machineState := { exS.machineState with underlyingMemory := fun _ => 0 } }

theorem uS_kheap (n0 : Notification) (x : ObjRef) : (uS n0).kheap x = uK n0 x := rfl

theorem uS_witSt {n0 : Notification} (h : n0.ntfnSc = none) : WitSt (uS n0) where
  cdt := fun _ => rfl
  irq := fun _ => rfl
  asid := fun _ => rfl
  shape := fun p ko hk => by
    rw [uS_kheap] at hk
    unfold uK at hk
    split_ifs at hk with h0 h1 h2 h4 h5 h6 h7
    · cases hk; exact Or.inl ⟨_, rfl, h⟩
    · cases hk; exact Or.inr (Or.inl ⟨_, rfl, by rw [h1]; decide, tU_wit⟩)
    · cases hk; exact Or.inr (Or.inr (Or.inl ⟨_, rfl, by rw [h2]; decide⟩))
    · cases hk
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, csF, rfl, by rw [h4]; decide, fun l c hc => ?_⟩))))
      unfold csF at hc
      split_ifs at hc
      · cases hc; exact Or.inr (Or.inl ⟨2, 0, rwF, rfl, by decide⟩)
      · cases hc; exact Or.inl rfl
    · cases hk; exact Or.inr (Or.inl ⟨_, rfl, by rw [h5]; decide, wTcb frR_wit⟩)
    · cases hk; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, by rw [h6]; decide⟩)))))
    · cases hk; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, by rw [h7]; decide⟩)))))

theorem uS_n0 (o o' : Notification) : uS o' = updK (uS o) 0 (.notification o') := by
  have hk : uK o' = Function.update (uK o) 0 (some (.notification o')) := by
    funext x
    simp only [uK, Function.update_apply]
    split_ifs <;> simp_all
  have e : uS o' = { uS o with kheap := uK o' } := rfl
  rw [e, hk]
  rfl

theorem uS_pair (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv (wAag gF ExL.lo) (uS o) (uS o') ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (uS o) (uS o') ∧ uS o ≠ uS o' := by
  rw [uS_n0 o o, uS_n0 o o']
  refine ⟨?_, ?_, fun h => hne ?_⟩
  · exact (ReadsEquiv.refl (wAag gF ExL.lo) (uS o)).write_unobs (NonArch.notification o) (NonArch.notification o') gF_hidden
  · have h2 : AffectsEquiv (wAag gF ExL.lo) ExL.lo (uS o) (uS o) := fun _ => StatesEquivForLabels.refl _ _ _
    exact h2.write_unobs (NonArch.notification o) (NonArch.notification o') fun h => gF_hidden h.2
  · have := congrArg (fun σ : State Unit => σ.kheap 0) h
    simp [updK, uS_kheap, uK] at this
    exact this

/-! ### The extra-cap lookup, computed -/

theorem ipcBuf_U : ipcBufOfA false tU = some 4096 := by simp [ipcBufOfA, tU, frS]

theorem uS_hcl (n0 : Notification) :
    Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Unit) 1 (some 4096) (dataToMessageInfo (tU.tcbArch.tcbContext.userRegs msg_info_register)))
      (fun _ => pure []) (uS n0) = ({([(capU, slotU)], uS n0)}, False) := by
  have hk : (uS n0).kheap 1 = some (.tcb tU) := by rw [uS_kheap]; simp [uK]
  have hk4 : (uS n0).kheap 4 = some (.cnode 1 csF) := by rw [uS_kheap]; simp [uK]
  rw [tU_regs, wMsg1_mi]
  have h0 : ∀ p, loadWordAtA (uS n0).machineState.underlyingMemory p = 0 := by
    intro p
    unfold loadWordAtA
    have hz : ∀ q, (uS n0).machineState.underlyingMemory q = 0 := fun q => rfl
    simp only [hz]
    decide
  have hg : getExtraCptrs (Z := Unit) (some 4096) ⟨6, 1, 0, 7⟩ (uS n0) = ({([dataToCptr 0], uS n0)}, False) := by
    rw [getExtraCptrs_someA (by decide) (fun k hk' => by exact bufAddr_align (by decide) k hk')]
    simp [xCptrsA, h0]
  have hr : (lookupSlotForThread (Z := Unit) 1 (dataToCptr 0)).run (uS n0) = ({(.ok (slotU, []), uS n0)}, False) := by
    rw [lookupSlotForThread_eqA hk]
    show (resolveAddressBits' (Z := Unit) (.cnodeCap 4 1 gU, dataToCptr 0)).run (uS n0) = _
    rw [resolve_leaf (by simp [gU]) (by decide) (by decide) (by decide)]
    have : (4, (((dataToCptr 0).drop gU.length).take 1)) = slotU := by decide
    rw [this]
  have hgc : getCap (Z := Unit) slotU (uS n0) = ({(capU, uS n0)}, False) :=
    getCap_cnode hk4 csF_wf (by simp [csF, capU])
  have hl1 := lcs_okA (ofBl (dataToCptr 0)) hr hgc
  have hm : (Fl4Spec.NonDetE.mapME (fun cptr => capFaultOnFailure (Z := Unit) (ofBl cptr) false (lookupCapAndSlot 1 cptr))
      [dataToCptr 0]).run (uS n0) = ({(.ok [(capU, slotU)], uS n0)}, False) :=
    mapME_cons_okA hl1 rfl
  have hl : (lookupExtraCaps (Z := Unit) 1 (some 4096) ⟨6, 1, 0, 7⟩).run (uS n0) = ({(.ok [(capU, slotU)], uS n0)}, False) := by
    unfold lookupExtraCaps
    rw [run_bind_okA (run_liftEA hg)]
    exact hm
  unfold Fl4Spec.NonDetE.catch
  rw [nd_bind_one' hl]
  rfl

/-! ### The preconditions and the outcome -/

theorem uS_inFrame (n0 : Notification) {a : Word} (hb : a &&& ~~~(mask (pageBitsForSize .armSmallPage)) = 8192) :
    inUserFrame a (uS n0) := by
  refine ⟨.armSmallPage, ?_⟩
  rw [hb, uS_kheap]; simp [uK]

theorem uS_hbuf (n0 : Notification) : ∀ x ∈ bufIdxA (nLen tU),
    (bufAddr 4096 x).toNat % 8 = 0 ∧ (bufAddr 8192 x).toNat % 8 = 0 ∧ inUserFrame (bufAddr 8192 x) (uS n0) := by
  intro x hx
  rw [nLen_tU] at hx
  have e : bufIdxA 6 = [5, 6] := rfl
  rw [e] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact ⟨by decide, by decide, uS_inFrame n0 (by decide)⟩

theorem uS_hbw (n0 : Notification) : ∀ i, i < 1 → (bufAddr 8192 (bufferCptrIndex + 0 + i)).toNat % 8 = 0 ∧
    inUserFrame (bufAddr 8192 (bufferCptrIndex + 0 + i)) (uS n0) := by
  intro i hi
  have : i = 0 := by omega
  subst this
  exact ⟨by decide, uS_inFrame n0 (by decide)⟩

theorem uS_bufRead (n0 : Notification) : BufRead (wAag gF ExL.lo) 1 5 (uS n0) := by
  intro xs xr rb hks hkr hrb
  have e1 : xs = tU := by rw [uS_kheap] at hks; simp [uK] at hks; first | exact hks.symm | exact hks
  have e2 : xr = tW frR := by rw [uS_kheap] at hkr; simp [uK] at hkr; first | exact hkr.symm | exact hkr
  subst e1 e2
  rw [ipcBuf_R] at hrb
  obtain rfl := (Option.some.inj hrb).symm
  have h2 : 2 ^ msgAlignBits = 1024 := by rw [msgAlignBits_eq]; norm_num
  refine ⟨⟨by rw [h2]; decide, by rw [h2]; decide, bS_canRead (by decide)⟩, fun sb hsb => ?_⟩
  rw [ipcBuf_U] at hsb
  obtain rfl := (Option.some.inj hsb).symm
  exact ⟨by rw [h2]; decide, bS_canRead (by decide)⟩

theorem uS_xpre (n0 : Notification) : XPre 1 5 (uS n0) := by
  have hk1 : (uS n0).kheap 1 = some (.tcb tU) := by rw [uS_kheap]; simp [uK]
  have hk5 : (uS n0).kheap 5 = some (.tcb (tW frR)) := by rw [uS_kheap]; simp [uK]
  refine ⟨by decide, tU, tW frR, 8192, 4096, hk1, hk5, rfl, ipcBuf_R, ipcBuf_U, (by rw [msgAlignBits_eq]; decide),
    uS_hbuf n0, by rw [uS_hcl n0]; simp, fun caps hc => ?_⟩
  rw [uS_hcl n0] at hc
  have e : caps = [(capU, slotU)] := (Prod.mk.inj (Set.singleton_eq_singleton_iff.mp (Prod.mk.inj hc).1)).1.symm
  subst e
  exact fun i hi => (uS_hbw n0 i hi).2

theorem uS_outcome (n0 : Notification) :
    doIpcTransfer (Z := Unit) 1 (some 2) 0 true 5 (uS n0) =
      ({((), extraStep (uS n0) 5 tU (tW frR) 8192 4096 [(capU, slotU)] 0)}, False) := by
  have hk1 : (uS n0).kheap 1 = some (.tcb tU) := by rw [uS_kheap]; simp [uK]
  have hk5 : (uS n0).kheap 5 = some (.tcb (tW frR)) := by rw [uS_kheap]; simp [uK]
  have hkc : (copySt (uS n0) 5 tU (tW frR) 8192).kheap 5 = some (.tcb (xcTcb tU (tW frR))) := by
    unfold copySt
    rw [ipcBuf_U]
    simp [setUm, updK_kheap, Function.update_self]
  have hct : ∀ o r g, (xcTcb tU (tW frR)).tcbCtable ≠ .cnodeCap o r g := fun o r g h => by
    have e : (xcTcb tU (tW frR)).tcbCtable = .nullCap := copyRegs_ctable (tW frR) _ _
    rw [e] at h; cases h
  exact doIpcTransfer_extra_eq (some 2) 0 (by decide) hk1 hk5 rfl ipcBuf_R ipcBuf_U (uS_hbuf n0) (uS_hcl n0)
    (fun c hc => by
      obtain rfl := List.mem_singleton.mp hc
      simp [capU, isEpCap, objRefOf])
    (uS_hbw n0) (getReceiveSlots_null hkc hct (by decide))

theorem extraStep_k0_u (n0 : Notification) :
    (extraStep (uS n0) 5 tU (tW frR) 8192 4096 [(capU, slotU)] 0).kheap 0 = some (.notification n0) := by
  unfold extraStep copySt
  rw [ipcBuf_U]
  simp [setUm, updK_kheap, Function.update_of_ne, uS_kheap, uK]

/-- **The phase-2 witness: a `PasRefined` state whose message carries an endpoint cap that `doIpcTransfer` looks up in the sender's CNode and unwraps
into the receiver's buffer.** The outcomes are `PasRefined`, `ReadsEquiv` and different. -/
theorem unwrap_witness :
    PasRefined (wAag gF ExL.lo) (uS bNi) ∧ PasRefined (wAag gF ExL.lo) (uS bNa) ∧ XPre 1 5 (uS bNi) ∧ XPre 1 5 (uS bNa) ∧
    BufRead (wAag gF ExL.lo) 1 5 (uS bNi) ∧ BufRead (wAag gF ExL.lo) 1 5 (uS bNa) ∧
    ReadsEquiv (wAag gF ExL.lo) (uS bNi) (uS bNa) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (uS bNi) (uS bNa) ∧ uS bNi ≠ uS bNa ∧
    doIpcTransfer (Z := Unit) 1 (some 2) 0 true 5 (uS bNi) =
      ({((), extraStep (uS bNi) 5 tU (tW frR) 8192 4096 [(capU, slotU)] 0)}, False) ∧
    doIpcTransfer (Z := Unit) 1 (some 2) 0 true 5 (uS bNa) =
      ({((), extraStep (uS bNa) 5 tU (tW frR) 8192 4096 [(capU, slotU)] 0)}, False) ∧
    PasRefined (wAag gF ExL.lo) (extraStep (uS bNi) 5 tU (tW frR) 8192 4096 [(capU, slotU)] 0) ∧
    PasRefined (wAag gF ExL.lo) (extraStep (uS bNa) 5 tU (tW frR) 8192 4096 [(capU, slotU)] 0) ∧
    ReadsEquiv (wAag gF ExL.lo) (extraStep (uS bNi) 5 tU (tW frR) 8192 4096 [(capU, slotU)] 0)
      (extraStep (uS bNa) 5 tU (tW frR) 8192 4096 [(capU, slotU)] 0) ∧
    AffectsEquiv (wAag gF ExL.lo) ExL.lo (extraStep (uS bNi) 5 tU (tW frR) 8192 4096 [(capU, slotU)] 0)
      (extraStep (uS bNa) 5 tU (tW frR) 8192 4096 [(capU, slotU)] 0) ∧
    extraStep (uS bNi) 5 tU (tW frR) 8192 4096 [(capU, slotU)] 0 ≠ extraStep (uS bNa) 5 tU (tW frR) 8192 4096 [(capU, slotU)] 0 := by
  have hI : bNi ≠ bNa := fun h => by have := congrArg Notification.ntfnObj h; simp [bNi, bNa] at this
  obtain ⟨hR, hA, hne⟩ := uS_pair bNi bNa hI
  have h2 : 2 ^ msgAlignBits = 1024 := by rw [msgAlignBits_eq]; norm_num
  have hk : ∀ n0, (uS n0).kheap 5 = some (.tcb (tW frR)) := fun n0 => by rw [uS_kheap]; simp [uK]
  have hnz : unat (dataToMessageInfo (tU.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps ≠ 0 := by
    rw [tU_regs, wMsg1_mi]; decide
  have hT : ∀ n0 : Notification, n0.ntfnSc = none → TransferPre (wAag gF ExL.lo) 1 5 true (uS n0) := fun n0 h =>
    Or.inr (Or.inr (Or.inl ⟨rfl, wit_refined (uS_witSt h), uS_xpre n0, uS_bufRead n0, tU, by rw [uS_kheap]; simp [uK], hnz⟩))
  -- the transfer theorem applied to the two runs gives the outcomes' equivalence
  have hrr := doIpcTransfer_reads_respects (wAag gF ExL.lo) ExL.lo 1 5 (some 2) 0 true (lo_owned (by decide)) (lo_owned (by decide))
    (uS bNi) (uS bNa) hR hA (hT bNi rfl) (hT bNa rfl) ((), _) (by rw [uS_outcome bNi]; exact Set.mem_singleton _)
    ((), _) (by rw [uS_outcome bNa]; exact Set.mem_singleton _)
  refine ⟨wit_refined (uS_witSt rfl), wit_refined (uS_witSt rfl), uS_xpre _, uS_xpre _, uS_bufRead _, uS_bufRead _, hR, hA, hne, uS_outcome bNi, uS_outcome bNa,
    wit_refined (WitSt.of_extraStep (uS_witSt rfl) ipcBuf_U (hk _)), wit_refined (WitSt.of_extraStep (uS_witSt rfl) ipcBuf_U (hk _)),
    hrr.2.1, hrr.2.2, ?_⟩
  intro h
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  simp only [extraStep_k0_u] at this
  exact hI (by simpa using this)

end

end Fl4ProofsA64.P4
