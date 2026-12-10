/-
P4 (DESIGN.md §9), confidentiality **C3w, the buffered-transfer witness, phase 1 (`caps = []`)**.

A concrete `PasRefined` pair of states of E1's witness family (`WitSt`: IPC buffer frame caps and `dataPage` objects, `ConfWitRefined`):
two threads of the subject's label `lo` (`1` the sender, `5` the receiver, each with a read-write user frame cap as IPC buffer, frames at
`4096` and `8192`, the receiver without a CSpace root) and the notification `0` of the hidden label `hi`; the message has length 6, so
the buffer words 5 and 6 are copied. The two runs differ in the notification `0` only. Shown: both states are `PasRefined`; the
preconditions `XPre` and `BufRead` of `doIpcTransfer_all_reads_respects` hold in both (`BufPre`/`XPre` are satisfiable); `doIpcTransfer` has the
one outcome `extraStep` (it exists: `getReceiveSlots` is computed, `getReceiveSlots_null`); both outcomes are `PasRefined`, `ReadsEquiv`, and different.
No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitFam
import Fl4ProofsA64.P4.ConfExtraAll
import Fl4ProofsA64.P4.ConfFaultTransfer

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

/-! ### `getReceiveSlots` of a receiver without a CSpace root -/

theorem lookupSlotForThread_null {σ : State Unit} {thread : ObjRef} {x : Tcb} (hk : σ.kheap thread = some (.tcb x))
    (hn : ∀ o r g, x.tcbCtable ≠ .cnodeCap o r g) (cref : CapRef) :
    (lookupSlotForThread (Z := Unit) thread cref).run σ = ({(.error .invalidRoot, σ)}, False) := by
  unfold lookupSlotForThread
  rw [run_bind_okA (run_liftEA (Fl4ProofsA64.P3.Notif.getTcb_eq hk))]
  unfold resolveAddressBits
  rw [resolve_nonCnode hn]
  rfl

theorem emptyOnFailure_err {α F : Type} {m : Fl4Spec.NonDetE (State Unit) F (List α)} {σ : State Unit} {e : F}
    (h : m.run σ = ({(.error e, σ)}, False)) : emptyOnFailure (Z := Unit) m σ = ({([], σ)}, False) := by
  unfold emptyOnFailure Fl4Spec.NonDetE.catch
  rw [nd_bind_one' h]
  rfl

theorem getReceiveSlots_null {σ : State Unit} {thread rb : ObjRef} {x : Tcb} (hk : σ.kheap thread = some (.tcb x))
    (hn : ∀ o r g, x.tcbCtable ≠ .cnodeCap o r g) (hal : (bufAddr rb 0).toNat % 8 = 0) :
    getReceiveSlots (Z := Unit) thread (some rb) σ = ({([], σ)}, False) := by
  simp only [getReceiveSlots]
  rw [nd_bind_one (loadCapTransfer_eqA (fun k hk' => bufAddr_align hal k hk'))]
  have hu : ∀ c, (unifyFailure (Z := Unit) (lookupCap (Z := Unit) thread c)).run σ = ({(.error (), σ)}, False) := by
    intro c
    have h1 : (lookupCap (Z := Unit) thread c).run σ = ({(.error .invalidRoot, σ)}, False) := by
      unfold lookupCap; exact run_bind_errorA (lookupSlotForThread_null hk hn _) _
    unfold unifyFailure; rw [run_handleE_errA h1]; rfl
  exact emptyOnFailure_err (run_bind_errorA (hu _) _)

/-! ### The states -/

def bNi : Notification := ⟨.idleNtfn, none, none⟩
def bNa : Notification := ⟨.activeNtfn 5, none, none⟩

def wMsg : Word := messageInfoToData ⟨6, 0, 0, 7⟩

def frS : Cap := .archObjectCap (.frameCap 4096 vmReadWrite .armSmallPage false none)
def frR : Cap := .archObjectCap (.frameCap 8192 vmReadWrite .armSmallPage false none)

/-- A witness thread: running, message info `wMsg` (length 6, no extra caps), IPC buffer frame `fr` at offset `0`, no CSpace root. -/
def tW (fr : Cap) : Tcb := { (setReg (tcbF .running none) msg_info_register wMsg) with tcbIpcframe := fr, tcbIpcBuffer := 0 }

theorem tW_regs (fr : Cap) : (tW fr).tcbArch.tcbContext.userRegs msg_info_register = wMsg := by
  simp [tW, setReg, setRegUc, archTcbContextSet, archTcbContextGet, Function.update_self]

theorem wMsg_mi : dataToMessageInfo wMsg = ⟨6, 0, 0, 7⟩ := by
  unfold wMsg; first | rfl | decide

theorem nLen_tW (fr : Cap) : nLen (tW fr) = 6 := by
  unfold nLen; rw [tW_regs, wMsg_mi]

theorem frS_wit : WitFrame frS :=
  Or.inr ⟨4096, vmReadWrite, .armSmallPage, rfl, by decide, by decide, fun _ h => h⟩

theorem frR_wit : WitFrame frR :=
  Or.inr ⟨8192, vmReadWrite, .armSmallPage, rfl, by decide, by decide, fun _ h => h⟩

theorem wTcb {fr : Cap} (hf : WitFrame fr) : WitTcb (tW fr) :=
  { c1 := Or.inl rfl, c2 := rfl, c3 := hf, c4 := rfl, c5 := rfl, c6 := rfl, c7 := rfl, sc := (fun _ h => nomatch h), vcpu := rfl, run := rfl, dom := rfl,
    st := stAuth_none (Or.inl rfl), rr := fun _ _ _ h => (by cases h), bn := fun _ h => (by cases h), buf := Nat.zero_mod _ }

def bK (n0 : Notification) : ObjRef → Option KernelObject := fun x =>
  if x = 0 then some (.notification n0) else if x = 1 then some (.tcb (tW frS)) else if x = 5 then some (.tcb (tW frR))
  else if x = 4096 then some (.archObj (.dataPage false .armSmallPage))
  else if x = 8192 then some (.archObj (.dataPage false .armSmallPage)) else none

def bS (n0 : Notification) : State Unit :=
  { exS with kheap := bK n0, cdt := fun _ => none, interruptIrqNode := fun _ => 100 }

theorem bS_kheap (n0 : Notification) (x : ObjRef) : (bS n0).kheap x = bK n0 x := rfl

theorem bS_witSt {n0 : Notification} (h : n0.ntfnSc = none) : WitSt (bS n0) where
  cdt := fun _ => rfl
  irq := fun _ => rfl
  asid := fun _ => rfl
  shape := fun p ko hk => by
    rw [bS_kheap] at hk
    unfold bK at hk
    split_ifs at hk with h0 h1 h5 h4 h8
    · cases hk; exact Or.inl ⟨_, rfl, h⟩
    · cases hk; exact Or.inr (Or.inl ⟨_, rfl, by rw [h1]; decide, wTcb frS_wit⟩)
    · cases hk; exact Or.inr (Or.inl ⟨_, rfl, by rw [h5]; decide, wTcb frR_wit⟩)
    · cases hk; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, by rw [h4]; decide⟩)))))
    · cases hk; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, by rw [h8]; decide⟩)))))

theorem bS_refined {n0 : Notification} (h : n0.ntfnSc = none) : PasRefined (wAag gF ExL.lo) (bS n0) := wit_refined (bS_witSt h)

theorem bS_n0 (o o' : Notification) : bS o' = updK (bS o) 0 (.notification o') := by
  have hk : bK o' = Function.update (bK o) 0 (some (.notification o')) := by
    funext x
    simp only [bK, Function.update_apply]
    split_ifs <;> simp_all
  have e : bS o' = { bS o with kheap := bK o' } := rfl
  rw [e, hk]
  rfl

theorem bS_pair (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv (wAag gF ExL.lo) (bS o) (bS o') ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (bS o) (bS o') ∧ bS o ≠ bS o' := by
  rw [bS_n0 o o, bS_n0 o o']
  refine ⟨?_, ?_, fun h => hne ?_⟩
  · exact (ReadsEquiv.refl (wAag gF ExL.lo) (bS o)).write_unobs (NonArch.notification o) (NonArch.notification o') gF_hidden
  · have h2 : AffectsEquiv (wAag gF ExL.lo) ExL.lo (bS o) (bS o) := fun _ => StatesEquivForLabels.refl _ _ _
    exact h2.write_unobs (NonArch.notification o) (NonArch.notification o') fun h => gF_hidden h.2
  · have := congrArg (fun σ : State Unit => σ.kheap 0) h
    simp [updK, bS_kheap, bK] at this
    exact this

/-! ### The preconditions -/

theorem tW_ctable (fr : Cap) : ∀ o r g, (tW fr).tcbCtable ≠ .cnodeCap o r g := fun _ _ _ h => nomatch h

theorem ipcBuf_S : ipcBufOfA false (tW frS) = some 4096 := by simp [ipcBufOfA, tW, frS]
theorem ipcBuf_R : ipcBufOfA true (tW frR) = some 8192 := by simp [ipcBufOfA, tW, frR]

theorem bufIdx_tW (fr : Cap) : bufIdxA (nLen (tW fr)) = [5, 6] := by rw [nLen_tW]; rfl

theorem lookup_zero {σ : State Unit} {snd : ObjRef} {sb : ObjRef} {mi : MessageInfo} (h : unat mi.miExtraCaps = 0) :
    Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Unit) snd (some sb) mi) (fun _ => pure []) σ = ({([], σ)}, False) := by
  have hr : List.range' bufferCptrIndex (bufferCptrIndex + unat mi.miExtraCaps - bufferCptrIndex) = [] := by rw [h]; simp
  have hg : getExtraCptrs (Z := Unit) (some sb) mi σ = ({([], σ)}, False) := by
    show NonDet.liftM (List.map dataToCptr) (NonDet.mapM (loadWordOffs (Z := Unit) sb)
      (List.range' bufferCptrIndex (bufferCptrIndex + unat mi.miExtraCaps - bufferCptrIndex))) σ = _
    rw [hr]
    have : NonDet.liftM (List.map dataToCptr) (NonDet.mapM (loadWordOffs (Z := Unit) sb) ([] : List Nat)) =
        (NonDet.pure [] : SMonad Unit (List CapRef)) := by
      unfold NonDet.liftM NonDet.mapM; exact funext (nd_pure_bind' _ _)
    rw [this]; rfl
  have hl : (lookupExtraCaps (Z := Unit) snd (some sb) mi).run σ = ({(.ok [], σ)}, False) := by
    unfold lookupExtraCaps
    rw [run_bind_okA (run_liftEA hg)]
    rfl
  unfold Fl4Spec.NonDetE.catch
  rw [nd_bind_one' hl]
  rfl

theorem bS_inFrame (n0 : Notification) {a : Word} (hb : a &&& ~~~(mask (pageBitsForSize .armSmallPage)) = 8192 ∨
    a &&& ~~~(mask (pageBitsForSize .armSmallPage)) = 4096) : inUserFrame a (bS n0) := by
  refine ⟨.armSmallPage, ?_⟩
  rcases hb with hb | hb <;> rw [hb, bS_kheap] <;> simp [bK]

theorem bS_hbuf (n0 : Notification) : ∀ x ∈ bufIdxA (nLen (tW frS)),
    (bufAddr 4096 x).toNat % 8 = 0 ∧ (bufAddr 8192 x).toNat % 8 = 0 ∧ inUserFrame (bufAddr 8192 x) (bS n0) := by
  intro x hx
  rw [bufIdx_tW] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> refine ⟨by decide, by decide, bS_inFrame n0 (Or.inl (by decide))⟩

theorem bS_xpre (n0 : Notification) : XPre 1 5 (bS n0) := by
  have hz : unat (dataToMessageInfo ((tW frS).tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0 := by
    rw [tW_regs, wMsg_mi]; rfl
  refine ⟨by decide, tW frS, tW frR, 8192, 4096, rfl, rfl, rfl, ipcBuf_R, ipcBuf_S, (by rw [msgAlignBits_eq]; decide), ?_, ?_, ?_⟩
  · exact bS_hbuf n0
  · rw [lookup_zero hz]; simp
  · intro caps hc
    rw [lookup_zero hz] at hc
    have e : caps = [] :=
      (Prod.mk.inj (Set.singleton_eq_singleton_iff.mp (Prod.mk.inj hc).1)).1.symm
    rw [e]
    intro i hi
    simp at hi

theorem ptrRange_ne_zero {p : Word} {bits : Nat} (hp : 0 < p.toNat) {a : Word} (ha : a ∈ ptrRange p bits) : a ≠ 0 := by
  intro h0
  have := ha.1
  rw [h0] at this
  simp at this
  omega

theorem bS_canRead {p : Word} {bits : Nat} (hp : 0 < p.toNat) : ∀ a ∈ ptrRange p bits, (wAag gF ExL.lo).canRead a := by
  intro a ha
  apply canRead_of_owned
  show (if a = 0 then _ else _) = _
  rw [if_neg (ptrRange_ne_zero hp ha)]
  rfl

theorem lo_owned {p : ObjRef} (hp : p ≠ 0) : (wAag gF ExL.lo).objAbs p = (wAag gF ExL.lo).subject := by
  show (if p = 0 then _ else _) = _
  rw [if_neg hp]; rfl

theorem bS_bufRead (n0 : Notification) : BufRead (wAag gF ExL.lo) 1 5 (bS n0) := by
  intro xs xr rb hks hkr hrb
  have e1 : xs = tW frS := by rw [bS_kheap] at hks; simp [bK] at hks; first | exact hks.symm | exact hks
  have e2 : xr = tW frR := by rw [bS_kheap] at hkr; simp [bK] at hkr; first | exact hkr.symm | exact hkr
  subst e1 e2
  rw [ipcBuf_R] at hrb
  obtain rfl := (Option.some.inj hrb).symm
  have h2 : 2 ^ msgAlignBits = 1024 := by rw [msgAlignBits_eq]; norm_num
  refine ⟨⟨by rw [h2]; decide, by rw [h2]; decide, bS_canRead (by decide)⟩, fun sb hsb => ?_⟩
  rw [ipcBuf_S] at hsb
  obtain rfl := (Option.some.inj hsb).symm
  exact ⟨by rw [h2]; decide, bS_canRead (by decide)⟩

/-! ### The outcome -/

theorem wtSetReg {x : Tcb} (w : WitTcb x) (r : Register) (v : Word) : WitTcb (setReg x r v) :=
  ⟨w.c1, w.c2, w.c3, w.c4, w.c5, w.c6, w.c7, w.sc, w.vcpu, w.run, w.dom, w.st, w.rr, w.bn, w.buf⟩

theorem wtCopy {x : Tcb} (w : WitTcb x) (vals : Register → Word) : ∀ rs : List Register, WitTcb (copyRegsTcbA x vals rs)
  | [] => w
  | r :: rs => wtCopy (wtSetReg w r (vals r)) vals rs

theorem copyRegs_ctable (x : Tcb) (vals : Register → Word) : ∀ rs : List Register, (copyRegsTcbA x vals rs).tcbCtable = x.tcbCtable
  | [] => rfl
  | r :: rs => copyRegs_ctable (setReg x r (vals r)) vals rs

theorem wSetUm {τ : State Unit} (S : WitSt τ) (um : Word → Word8) : WitSt (setUm τ um) := S.of_eq rfl rfl rfl rfl

theorem WitSt.of_extraStep {σ : State Unit} (S : WitSt σ) {rcv : ObjRef} {xs xr : Tcb} {rb sb : ObjRef}
    {caps : List (Cap × CslotPtr)} {badge : Badge} (hsb : ipcBufOfA false xs = some sb) (hr : σ.kheap rcv = some (.tcb xr)) :
    WitSt (extraStep σ rcv xs xr rb sb caps badge) := by
  have hw := S.tcb rcv xr hr
  have hc : WitTcb (xcTcb xs xr) := wtCopy hw.2 _ _
  have S1 : WitSt (updK σ rcv (.tcb (xcTcb xs xr))) := S.upd rcv (Or.inr (Or.inl ⟨_, rfl, hw.1, hc⟩))
  simp only [extraStep, copySt, hsb]
  exact (wSetUm (wSetUm S1 _) _).upd rcv (Or.inr (Or.inl ⟨_, rfl, hw.1, wtSetReg (wtSetReg hc _ _) _ _⟩))

theorem bS_slots (n0 : Notification) :
    getReceiveSlots (Z := Unit) 5 (some 8192) (copySt (bS n0) 5 (tW frS) (tW frR) 8192) =
      ({([], copySt (bS n0) 5 (tW frS) (tW frR) 8192)}, False) := by
  have hkc : (copySt (bS n0) 5 (tW frS) (tW frR) 8192).kheap 5 = some (.tcb (xcTcb (tW frS) (tW frR))) := by
    unfold copySt
    rw [ipcBuf_S]
    simp [setUm, updK_kheap, Function.update_self]
  have hct : ∀ o r g, (xcTcb (tW frS) (tW frR)).tcbCtable ≠ .cnodeCap o r g := fun o r g h => by
    have e : (xcTcb (tW frS) (tW frR)).tcbCtable = .nullCap := copyRegs_ctable (tW frR) _ _
    rw [e] at h; cases h
  exact getReceiveSlots_null hkc hct (by decide)

theorem bS_miExtra : unat (dataToMessageInfo ((tW frS).tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0 := by
  rw [tW_regs, wMsg_mi]; rfl

/-- `BufPre` (the buffered transfer without extra caps) is satisfiable. -/
theorem bS_bufPre (n0 : Notification) : BufPre 1 5 true (bS n0) := by
  refine ⟨by decide, tW frS, tW frR, 8192, rfl, rfl, rfl, ipcBuf_R, Or.inr (Or.inr bS_miExtra), fun sb hsb => ?_, by rw [bS_slots n0]; simp⟩
  rw [ipcBuf_S] at hsb
  obtain rfl := (Option.some.inj hsb).symm
  exact bS_hbuf n0

theorem bS_outcome (n0 : Notification) :
    doIpcTransfer (Z := Unit) 1 (some 2) 0 true 5 (bS n0) = ({((), extraStep (bS n0) 5 (tW frS) (tW frR) 8192 4096 [] 0)}, False) :=
  doIpcTransfer_extra_eq (some 2) 0 (by decide) rfl rfl rfl ipcBuf_R ipcBuf_S (bS_hbuf n0)
    (lookup_zero (by rw [tW_regs, wMsg_mi]; rfl)) (fun c hc => nomatch hc) (fun i hi => absurd hi (by simp)) (bS_slots n0)

theorem extraStep_k0 (n0 : Notification) :
    (extraStep (bS n0) 5 (tW frS) (tW frR) 8192 4096 [] 0).kheap 0 = some (.notification n0) := by
  unfold extraStep copySt
  rw [ipcBuf_S]
  simp [setUm, updK_kheap, Function.update_of_ne, bS_kheap, bK]

/-- **The phase-1 witness (`caps = []`): the buffered transfer on a `PasRefined` pair, outcomes `PasRefined`, the runs different.** -/
theorem buf_witness :
    PasRefined (wAag gF ExL.lo) (bS bNi) ∧ PasRefined (wAag gF ExL.lo) (bS bNa) ∧
    XPre 1 5 (bS bNi) ∧ XPre 1 5 (bS bNa) ∧ BufRead (wAag gF ExL.lo) 1 5 (bS bNi) ∧ BufRead (wAag gF ExL.lo) 1 5 (bS bNa) ∧
    ReadsEquiv (wAag gF ExL.lo) (bS bNi) (bS bNa) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (bS bNi) (bS bNa) ∧ bS bNi ≠ bS bNa ∧
    ∃ z z', doIpcTransfer (Z := Unit) 1 (some 2) 0 true 5 (bS bNi) = ({((), z)}, False) ∧
      doIpcTransfer (Z := Unit) 1 (some 2) 0 true 5 (bS bNa) = ({((), z')}, False) ∧
      PasRefined (wAag gF ExL.lo) z ∧ PasRefined (wAag gF ExL.lo) z' ∧ ReadsEquiv (wAag gF ExL.lo) z z' ∧
      AffectsEquiv (wAag gF ExL.lo) ExL.lo z z' ∧ z ≠ z' := by
  have hI : bNi ≠ bNa := fun h => by have := congrArg Notification.ntfnObj h; simp [bNi, bNa] at this
  obtain ⟨hR, hA, hne⟩ := bS_pair bNi bNa hI
  have h2 : 2 ^ msgAlignBits = 1024 := by rw [msgAlignBits_eq]; norm_num
  have hT : ∀ n0 : Notification, n0.ntfnSc = none → TransferPre (wAag gF ExL.lo) 1 5 true (bS n0) :=
    fun n0 h => Or.inr (Or.inl ⟨bS_refined h, bS_bufPre n0, bS_bufRead n0⟩)
  -- the transfer theorem applied to the two runs gives the outcomes' equivalence
  have hrr : ReadsEquiv (wAag gF ExL.lo) (extraStep (bS bNi) 5 (tW frS) (tW frR) 8192 4096 [] 0)
      (extraStep (bS bNa) 5 (tW frS) (tW frR) 8192 4096 [] 0) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo
      (extraStep (bS bNi) 5 (tW frS) (tW frR) 8192 4096 [] 0) (extraStep (bS bNa) 5 (tW frS) (tW frR) 8192 4096 [] 0) :=
    (doIpcTransfer_reads_respects (wAag gF ExL.lo) ExL.lo 1 5 (some 2) 0 true (lo_owned (by decide)) (lo_owned (by decide))
      (bS bNi) (bS bNa) hR hA (hT bNi rfl) (hT bNa rfl) ((), _) (by rw [bS_outcome bNi]; exact Set.mem_singleton _)
      ((), _) (by rw [bS_outcome bNa]; exact Set.mem_singleton _)).2
  refine ⟨bS_refined rfl, bS_refined rfl, bS_xpre _, bS_xpre _, bS_bufRead _, bS_bufRead _, hR, hA, hne,
    _, _, bS_outcome bNi, bS_outcome bNa, ?_, ?_, ?_, ?_, ?_⟩
  · exact wit_refined (WitSt.of_extraStep (bS_witSt rfl) ipcBuf_S rfl)
  · exact wit_refined (WitSt.of_extraStep (bS_witSt rfl) ipcBuf_S rfl)
  · exact hrr.1
  · exact hrr.2
  · intro h
    have := congrArg (fun σ : State Unit => σ.kheap 0) h
    simp only [extraStep_k0] at this
    exact hI (by simpa using this)

end

end Fl4ProofsA64.P4
