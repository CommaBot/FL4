import Fl4Proofs.P3.VmEntryS3Start
import Fl4Proofs.P3.JBootQ1Spec

/-!
P3 (line mmuAD, Stage 3): **a spec-level non-vacuity witness of the Stage-3 start record's spec fields** (not of
`VEAnyX ∧ S3Pre`: no concrete store is built here, and `StartS3.air` / `StartS3.core` are not witnessed).

`σw` is jboot's root-thread state `JBootQ.σ1` with a radix-3 root CNode holding the root's thread and SC caps, a RAM
Untyped cap, a SchedControl cap and a thread cap to a second TCB that is `runningVM` (no scheduling context).
* `startSpec_witness`: `SInvXV`, current ≠ idle, `SpecIoPorts`, `SpecUtZ`, `DevRangeS`, `GpmOutV`, `UtInv''`, `RV`,
  `IdleVtS` hold together at `σw`, with the two caps in the current thread's CSpace and the `runningVM` TCB.
* `σw_not_sinvX`: the native `SInvX` is false at `σw`.
No premise. New file.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3.JBootQ.XVWit
open Fl4Proofs.P3.JBoot
open fl4_core Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.Sched Fl4Proofs.P3.Notif

noncomputable section

set_option maxHeartbeats 1000000

/-- The guest TCB's address `kernelBase + 0xB000`. -/
def gT : U64 := 18446744071562113024#u64
/-- The Untyped region's base `kernelBase + 0xC000`. -/
def uB : U64 := 18446744071562117120#u64

theorem gT_toNat : gT.bv.toNat = 18446744071562113024 := rfl
theorem uB_toNat : uB.bv.toNat = 18446744071562117120 := rfl

abbrev cnW : Cap := .cnodeCap rC.bv 3 []
abbrev utW : Cap := .untypedCap false uB.bv 12 0

def rootTcbW : Tcb := { rootTcbV with tcbCtable := cnW }
def guestTcbV : Tcb := { idleTcbV with tcbState := .runningVM, tcbSchedContext := none }

def wCs : CnodeContents := fun l =>
  if l = [false, false, false] then some (.threadCap rT.bv)
  else if l = [false, false, true] then some (.schedContextCap rS.bv 0)
  else if l = [false, true, false] then some utW
  else if l = [false, true, true] then some .schedControlCap
  else if l = [true, false, false] then some (.threadCap gT.bv)
  else if l.length = 3 then some .nullCap else none

def khW : KHeap :=
  Function.update (Function.update (Function.update (Function.update fInitKheap rT.bv (some (.tcb rootTcbW)))
    rS.bv (some (.schedContext rootScV 0))) rC.bv (some (.cnode 3 wCs))) gT.bv (some (.tcb guestTcbV))

def σw : State Unit := { σ1 with kheap := khW, isOriginalCap := fun sl => decide (sl = (rC.bv, [false, true, false])) }

theorem σw_kheap : σw.kheap = khW := rfl

/-! ## The heap -/

theorem ne_TS : rT.bv ≠ rS.bv := by decide
theorem ne_TC : rT.bv ≠ rC.bv := by decide
theorem ne_TG : rT.bv ≠ gT.bv := by decide
theorem ne_SC : rS.bv ≠ rC.bv := by decide
theorem ne_SG : rS.bv ≠ gT.bv := by decide
theorem ne_CG : rC.bv ≠ gT.bv := by decide

theorem kh_rT : khW rT.bv = some (.tcb rootTcbW) := by
  unfold khW
  rw [Function.update_of_ne ne_TG, Function.update_of_ne ne_TC, Function.update_of_ne ne_TS, Function.update_self]
theorem kh_rS : khW rS.bv = some (.schedContext rootScV 0) := by
  unfold khW; rw [Function.update_of_ne ne_SG, Function.update_of_ne ne_SC, Function.update_self]
theorem kh_rC : khW rC.bv = some (.cnode 3 wCs) := by
  unfold khW; rw [Function.update_of_ne ne_CG, Function.update_self]
theorem kh_gT : khW gT.bv = some (.tcb guestTcbV) := by
  unfold khW; rw [Function.update_self]
theorem kh_old {x : ObjRef} (h1 : x ≠ rT.bv) (h2 : x ≠ rS.bv) (h3 : x ≠ rC.bv) (h4 : x ≠ gT.bv) :
    khW x = fInitKheap x := by
  unfold khW
  rw [Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]

theorem kh_some {p : ObjRef} {o : KernelObject} (h : khW p = some o) :
    (p = rT.bv ∧ o = .tcb rootTcbW) ∨ (p = rS.bv ∧ o = .schedContext rootScV 0) ∨
      (p = rC.bv ∧ o = .cnode 3 wCs) ∨ (p = gT.bv ∧ o = .tcb guestTcbV) ∨ fInitKheap p = some o := by
  by_cases e1 : p = rT.bv
  · subst e1; rw [kh_rT] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
  by_cases e2 : p = rS.bv
  · subst e2; rw [kh_rS] at h; cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  by_cases e3 : p = rC.bv
  · subst e3; rw [kh_rC] at h; cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  by_cases e4 : p = gT.bv
  · subst e4; rw [kh_gT] at h; cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  rw [kh_old e1 e2 e3 e4] at h
  exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem kh_tcb_of {p : ObjRef} {x : Tcb} (h : khW p = some (.tcb x)) :
    (p = rT.bv ∧ x = rootTcbW) ∨ (p = gT.bv ∧ x = guestTcbV) ∨ (p = idleThreadPtr ∧ x = idleTcbV) := by
  rcases kh_some h with ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨rfl, e⟩ | h'
  · cases e; exact Or.inl ⟨rfl, rfl⟩
  · cases e
  · cases e
  · cases e; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr (bootHeap_fInit.tcb_of h'))

theorem kh_sc_of {p : ObjRef} {y : SchedContext} {n : Nat} (h : khW p = some (.schedContext y n)) :
    (p = rS.bv ∧ y = rootScV ∧ n = 0) ∨ (p = idleScPtr ∧ y = idleScV ∧ n = 0) := by
  rcases kh_some h with ⟨-, e⟩ | ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | h'
  · cases e
  · cases e; exact Or.inl ⟨rfl, rfl, rfl⟩
  · cases e
  · cases e
  · exact Or.inr (bootHeap_fInit.sc_of h')

theorem kh_no_ep {p : ObjRef} {x : Endpoint} (h : khW p = some (.endpoint x)) : False := by
  rcases kh_some h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | h'
  · cases e
  · cases e
  · cases e
  · cases e
  · exact bootHeap_fInit.no_ep h'

theorem kh_no_ntfn {p : ObjRef} {x : Notification} (h : khW p = some (.notification x)) : False := by
  rcases kh_some h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | h'
  · cases e
  · cases e
  · cases e
  · cases e
  · exact bootHeap_fInit.no_ntfn h'

theorem kh_idleT : khW idleThreadPtr = some (.tcb idleTcbV) := by
  rw [kh_old (by decide) (by decide) (by decide) (by decide)]; exact bootHeap_fInit.tcb
theorem kh_idleS : khW idleScPtr = some (.schedContext idleScV 0) := by
  rw [kh_old (by decide) (by decide) (by decide) (by decide)]; exact bootHeap_fInit.sc

/-! ## The caps -/

theorem wCs_wf : wellFormedCnodeN 3 wCs := by
  unfold wellFormedCnodeN dom
  ext l
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h
    unfold wCs at h
    split_ifs at h with h1 h2 h3 h4 h5 h6
    · subst h1; rfl
    · subst h2; rfl
    · subst h3; rfl
    · subst h4; rfl
    · subst h5; rfl
    · exact h6
    · exact absurd h (by simp)
  · intro hl
    unfold wCs
    split_ifs <;> simp

theorem capView_wC : SInvU.capView (.cnode 3 wCs) = wCs := by simp [SInvU.capView, wCs_wf]
theorem capOpt_wC (l : CnodeIndex) : capOpt (some (.cnode 3 wCs)) l = wCs l := by simp [capOpt, wCs_wf]

theorem wCs_cases {l : CnodeIndex} {c : Cap} (h : wCs l = some c) :
    (c = .nullCap ∧ l.length = 3) ∨ (l = [false, false, false] ∧ c = .threadCap rT.bv) ∨
      (l = [false, false, true] ∧ c = .schedContextCap rS.bv 0) ∨ (l = [false, true, false] ∧ c = utW) ∨
      (l = [false, true, true] ∧ c = .schedControlCap) ∨ (l = [true, false, false] ∧ c = .threadCap gT.bv) := by
  unfold wCs at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  · cases h; exact Or.inr (Or.inl ⟨h1, rfl⟩)
  · cases h; exact Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩))
  · cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))
  · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩))))
  · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, rfl⟩))))
  · cases h; exact Or.inl ⟨rfl, h6⟩

theorem rootW_map {l : CnodeIndex} {c : Cap} (h : tcbCnodeMap rootTcbW l = some c) :
    (l = tcbCnodeIndex 0 ∧ c = cnW) ∨ c = .nullCap := by
  unfold tcbCnodeMap at h
  simp only [Function.update_apply] at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 <;> (try cases h) <;> (try exact Or.inr rfl)
  exact Or.inl ⟨h6, rfl⟩

theorem guest_map {l : CnodeIndex} {c : Cap} (h : tcbCnodeMap guestTcbV l = some c) : c = .nullCap := by
  unfold tcbCnodeMap at h
  simp only [Function.update_apply] at h
  split_ifs at h <;> (try cases h) <;> rfl

/-- **The spec caps of `σw` by slot.** -/
theorem capAtW {sl : CslotPtr} {c : Cap} (h : SInvU.capAt σw sl = some c) :
    c = .nullCap ∨ (sl = (rT.bv, tcbCnodeIndex 0) ∧ c = cnW) ∨
      (sl = (rC.bv, [false, false, false]) ∧ c = .threadCap rT.bv) ∨
      (sl = (rC.bv, [false, false, true]) ∧ c = .schedContextCap rS.bv 0) ∨
      (sl = (rC.bv, [false, true, false]) ∧ c = utW) ∨
      (sl = (rC.bv, [false, true, true]) ∧ c = .schedControlCap) ∨
      (sl = (rC.bv, [true, false, false]) ∧ c = .threadCap gT.bv) := by
  obtain ⟨p, i⟩ := sl
  unfold SInvU.capAt at h
  rw [σw_kheap] at h
  split at h
  · rename_i o ho
    rcases kh_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h'
    · rcases rootW_map h with ⟨rfl, rfl⟩ | rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl rfl
    · cases h
    · rw [capView_wC] at h
      rcases wCs_cases h with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      all_goals simp
    · exact Or.inl (guest_map h)
    · left
      have hb := bootHeap_fInit.capAt (N := fIrqNode) (sl := (p, i)) (c := c)
      apply hb
      unfold SInvU.capAt
      show (match fInitKheap p with | some o => SInvU.capView o i | none => none) = some c
      rw [h']; exact h
  · cases h

theorem capW {sl : CslotPtr} {c : Cap} (h : SInvU.capAt σw sl = some c) :
    c = .nullCap ∨ c = cnW ∨ c = .threadCap rT.bv ∨ c = .schedContextCap rS.bv 0 ∨ c = utW ∨
      c = .schedControlCap ∨ c = .threadCap gT.bv := by
  rcases capAtW h with e | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> simp [e]

theorem capOptW {p : ObjRef} {cref : CnodeIndex} {c : Cap} (h : capOpt (σw.kheap p) cref = some c) :
    SInvU.capAt σw (p, cref) = some c := (SInvUZ.capAt_capOpt σw (p, cref)).trans h

theorem capAt_slot {l : CnodeIndex} {c : Cap} (h : wCs l = some c) : SInvU.capAt σw (rC.bv, l) = some c := by
  have e : SInvU.capAt σw (rC.bv, l) = SInvU.capView (.cnode 3 wCs) l := by
    unfold SInvU.capAt; rw [σw_kheap, kh_rC]
  rw [e, capView_wC]; exact h

/-- The only untyped cap. -/
theorem ut_only {sl : CslotPtr} {d : Bool} {b : ObjRef} {n f : Nat}
    (h : SInvU.capAt σw sl = some (.untypedCap d b n f)) :
    sl = (rC.bv, [false, true, false]) ∧ d = false ∧ b = uB.bv ∧ n = 12 ∧ f = 0 := by
  rcases capAtW h with e | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨hs, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
  exact ⟨hs, rfl, rfl, rfl, rfl⟩

/-! ## The Untyped region -/

theorem delR_toNat {x : ObjRef} (h : x ∈ SInvU.delR uB.bv 12) :
    18446744071562117120 ≤ x.toNat ∧ x.toNat ≤ 18446744071562121215 := by
  obtain ⟨h1, h2⟩ := h
  have e : (uB.bv + 2 ^ 12 - 1 : BitVec 64).toNat = 18446744071562121215 := by decide
  rw [BitVec.le_def] at h1 h2
  rw [e] at h2
  rw [uB_toNat] at h1
  exact ⟨h1, h2⟩

theorem irq_not_region {x : ObjRef} (hx : x ∈ SInvU.delR uB.bv 12) (irq : Irq) : fIrqNode irq ≠ x :=
  fIrqNode_ne (by have := delR_toNat hx; omega) irq

theorem not_region {x : ObjRef} (h : x.toNat < 18446744071562117120) : x ∉ SInvU.delR uB.bv 12 :=
  fun hx => by have := delR_toNat hx; omega

/-- Every object of `σw` lies outside the Untyped region's range of addresses. -/
theorem obj_out {p : ObjRef} {o : KernelObject} (h : khW p = some o) :
    p.toNat < 18446744071562117120 ∨ 18446744071562121215 < p.toNat := by
  by_contra hc
  have hx : 18446744071562117120 ≤ p.toNat ∧ p.toNat ≤ 18446744071562121215 := by omega
  have ne : ∀ q : ObjRef, q.toNat < 18446744071562117120 → p ≠ q := fun q hq e => by subst e; omega
  have h1 := ne rT.bv (by rw [rT_toNat]; omega)
  have h2 := ne rS.bv (by rw [rS_toNat]; omega)
  have h3 := ne rC.bv (by rw [rC_toNat]; omega)
  have h4 := ne gT.bv (by rw [gT_toNat]; omega)
  rw [kh_old h1 h2 h3 h4, fInitKheap_none (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
    (ne _ (by decide)) (ne _ (by decide)) (fIrqNode_ne (by omega))] at h
  cases h

theorem cov_cases {sl : CslotPtr} {c : Cap} (h : SInvU.capAt σw sl = some c) {r : ObjRef} (hr : r ∈ SInvU.covR c) :
    r = rT.bv ∨ r = rS.bv ∨ r = rC.bv ∨ r = gT.bv ∨ r ∈ SInvU.delR uB.bv 12 := by
  rcases capW h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inr (Or.inr (Or.inr (Or.inr hr)))
    | (simp [SInvU.covR, SInvU.capRng, objRefs] at hr <;> simp [hr])

theorem objRefsW {sl : CslotPtr} {c : Cap} (h : SInvU.capAt σw sl = some c) {r : ObjRef} (hr : r ∈ objRefs c) :
    r = rT.bv ∨ r = rS.bv ∨ r = rC.bv ∨ r = gT.bv := by
  rcases capW h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [objRefs] at hr <;> simp [hr]

theorem irqOutW (N : Irq → ObjRef)
    (hN : ∀ irq, N irq ≠ rT.bv ∧ N irq ≠ rS.bv ∧ N irq ≠ rC.bv ∧ N irq ≠ gT.bv ∧ N irq ∉ SInvU.delR uB.bv 12) :
    SInvU.IrqOutV N (SInvU.uV σw) := by
  intro irq s c hs hr
  rcases cov_cases hs hr with e | e | e | e | e
  · exact (hN irq).1 e
  · exact (hN irq).2.1 e
  · exact (hN irq).2.2.1 e
  · exact (hN irq).2.2.2.1 e
  · exact (hN irq).2.2.2.2 e

theorem gT_irq (irq : Irq) : fIrqNode irq ≠ gT.bv := fIrqNode_ne (by rw [gT_toNat]; omega) irq

theorem irq_out (irq : Irq) : fIrqNode irq ≠ rT.bv ∧ fIrqNode irq ≠ rS.bv ∧ fIrqNode irq ≠ rC.bv ∧
    fIrqNode irq ≠ gT.bv ∧ fIrqNode irq ∉ SInvU.delR uB.bv 12 :=
  ⟨rT_irq irq, rS_irq irq, rC_irq irq, gT_irq irq, fun h => irq_not_region h irq rfl⟩

theorem idleT_out : idleThreadPtr ≠ rT.bv ∧ idleThreadPtr ≠ rS.bv ∧ idleThreadPtr ≠ rC.bv ∧
    idleThreadPtr ≠ gT.bv ∧ idleThreadPtr ∉ SInvU.delR uB.bv 12 :=
  ⟨by decide, by decide, by decide, by decide, not_region (by decide)⟩

/-! ## `SInvAV` -/

theorem tiW {Q : Tcb → Prop} (h0 : SInv.TI Q (initASt (Z := Unit))) (h1 : Q rootTcbW) (h2 : Q guestTcbV) :
    SInv.TI Q σw := by
  intro p x hp
  rcases kh_tcb_of hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact h1
  · exact h2
  · exact h0 _ _ initA_idleT

theorem w_vfh : SInv.VfhAll σw := tiW SInv.boot_vfhAll (Or.inr rfl) (Or.inr rfl)

theorem w_cnDom : SInv.CnDom σw := by
  intro sl c hc p r g e
  subst e
  rcases capAtW (capOptW hc) with e | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
  intro l hl
  rw [σw_kheap, kh_rC, capOpt_wC]
  unfold wCs
  split_ifs <;> simp

theorem w_fts : SInv.FaultTcbsS σw := tiW SInv.boot_faultTcbsS (fun h => absurd rfl h) (fun h => absurd rfl h)

theorem w_nqb : SInv.NQB σw := by
  rintro t ⟨n, x, hn, -⟩
  exact (kh_no_ntfn hn).elim

theorem w_specGlob : SInvG.SpecGlobS σw ∧ SInvG.IdleOutV σw := by
  refine ⟨⟨fun irq a ha => ?_, fun p cref a ha _ irq hr => ?_, fun p cref a ha _ hr => ?_⟩, ?_⟩
  · left
    rcases capAtW ha with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact e
    · exact absurd (congrArg Prod.fst e) (rT_irq irq)
    all_goals exact absurd (congrArg Prod.fst e) (rC_irq irq)
  · rcases objRefsW ha hr with e | e | e | e
    · exact rT_irq irq e
    · exact rS_irq irq e
    · exact rC_irq irq e
    · exact gT_irq irq e
  · rcases objRefsW ha hr with e | e | e | e <;> exact absurd e (by decide)
  · exact irqOutW _ (fun _ => idleT_out)

theorem w_dom : DomListOK σw := SInvDom.domListOK_of_dlV (σ := σ1) (σ' := σw) rfl σ1_dom
theorem w_vim : SInvV.ValidIrqMasks σw := fun _ _ => rfl

theorem w_vih : SInvV.ValidIrqHandlers σw := by
  intro p cref irq hc
  rcases capW (capOptW hc) with e | e | e | e | e | e | e <;> cases e

theorem w_vmt : SInvV.ValidMachineTime σw := σ1_vmt

theorem w_cdt (x : CslotPtr) : (SInvU.uV σw).2.2.1 x = none := by
  simp [SInvU.uV, σw, σ1, fInitASt, initASt, initCdt]

theorem w_utInv : SInvU.UtInv σw := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro sl d b n f hc p hp hm
    obtain ⟨-, -, rfl, rfl, rfl⟩ := ut_only hc
    have hs : (khW p).isSome = true := hp
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hs
    have hm' : uB.bv.toNat + 0 ≤ p.toNat ∧ p.toNat < uB.bv.toNat + 2 ^ 12 := hm
    rw [uB_toNat] at hm'
    rcases obj_out ho with h | h <;> omega
  · intro sl d b n f hc
    obtain ⟨-, -, rfl, rfl, rfl⟩ := ut_only hc
    refine ⟨by decide, by rw [uB_toNat], by omega⟩
  · intro s1 s2 d1 b1 n1 f1 d2 b2 n2 f2 hne h1 h2
    exact absurd ((ut_only h1).1.trans (ut_only h2).1.symm) hne
  · intro s1 s2 d1 b1 n1 f1 d2 b2 n2 f2 hne h1 h2
    exact absurd ((ut_only h1).1.trans (ut_only h2).1.symm) hne
  · intro sl d b n f hc
    obtain ⟨rfl, -⟩ := ut_only hc
    show decide _ = true
    simp

theorem w_utInv' : SInvU.UtInv' σw := by
  refine ⟨w_utInv, fun c p h => ?_, fun x hx => ?_⟩
  · rw [w_cdt] at h; cases h
  · obtain ⟨c, hc⟩ := SInvU.tg_first hx
    rw [w_cdt] at hc; cases hc

/-- No cap's object references lie in the Untyped region. -/
theorem rng_out {sl : CslotPtr} {c : Cap} (h : SInvU.capAt σw sl = some c) {r : ObjRef} (hr : r ∈ SInvU.capRng c) :
    r.toNat < 18446744071562117120 := by
  rcases capW h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SInvU.capRng, objRefs] at hr <;> subst hr <;>
    decide

theorem w_utNV : SInvU.UtNV (SInvU.uV σw) := by
  have hc : ∀ sl c, (SInvU.uV σw).2.1 sl = some c → SInvU.capAt σw sl = some c := fun _ _ h => h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u dev b n fi hu s c r hs hr hd
    obtain ⟨-, -, rfl, rfl, -⟩ := ut_only (hc _ _ hu)
    exact absurd hd (not_region (rng_out (hc _ _ hs) hr))
  · rintro p c hp hne ⟨u, dev, b, n, fi, hu, hm⟩
    obtain ⟨-, -, rfl, rfl, -⟩ := ut_only (hc _ _ hu)
    rcases capAtW (hc _ _ hp) with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact absurd e hne
    all_goals
      subst e
      exact absurd hm (not_region (by dsimp only; decide))
  · intro u dev b n fi hu s c r hs hr hm
    obtain ⟨-, -, rfl, rfl, rfl⟩ := ut_only (hc _ _ hu)
    have hm' : uB.bv.toNat + 0 ≤ r.toNat ∧ r.toNat < uB.bv.toNat + 2 ^ 12 := hm
    rw [uB_toNat] at hm'
    have := rng_out (hc _ _ hs) hr
    omega
  · intro s c s' c' r hs hs' hr hr'
    rcases capW (hc _ _ hs) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases capW (hc _ _ hs') with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [SInvU.capRng, SInvU.sRefs, objRefs] at hr hr' <;> (try subst hr) <;>
      first | rfl | (exact absurd hr' (by decide)) | (exact absurd hr'.symm (by decide)) |
        (rw [hr] at hr'; exact absurd hr' (by decide))
  · intro s c r hs hr i c' hc' hne
    rcases capW (hc _ _ hs) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SInvU.sRefs] at hr <;> subst hr
    · rcases capAtW (hc _ _ hc') with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact absurd e hne
      · exact absurd (congrArg Prod.fst e) (by dsimp only; decide)
      all_goals cases e; rfl
    · rcases capAtW (hc _ _ hc') with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact absurd e hne
      · cases e; exact ⟨0, by decide, rfl⟩
      all_goals exact absurd (congrArg Prod.fst e) (by dsimp only; decide)
    · rcases capAtW (hc _ _ hc') with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact absurd e hne
      all_goals exact absurd (congrArg Prod.fst e) (by dsimp only; decide)
  · intro s r b n hs; rcases capW (hc _ _ hs) with e | e | e | e | e | e | e <;> cases e
  · intro s c hs b hb
    rcases capW (hc _ _ hs) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SInvU.shp] at hb
    omega

theorem w_utInv'' : SInvU.UtInv'' σw := ⟨w_utInv', w_utNV⟩

theorem w_utInv3 : SInvU.UtInv3 σw := ⟨w_utInv'', irqOutW _ irq_out⟩

theorem w_ntfnQB : SInv.NtfnQB σw := fun _ _ _ hn _ => (kh_no_ntfn hn).elim
theorem w_epQB : SInv.EpQB σw := fun _ _ _ hn _ => (kh_no_ep hn).elim

theorem w_thr : SInvU.capAt σw (rC.bv, [false, false, false]) = some (.threadCap rT.bv) := capAt_slot rfl
theorem w_scc : SInvU.capAt σw (rC.bv, [false, false, true]) = some (.schedContextCap rS.bv 0) := capAt_slot rfl
theorem w_ut : SInvU.capAt σw (rC.bv, [false, true, false]) = some utW := capAt_slot rfl
theorem w_sctl : SInvU.capAt σw (rC.bv, [false, true, true]) = some .schedControlCap := capAt_slot rfl
theorem w_gthr : SInvU.capAt σw (rC.bv, [true, false, false]) = some (.threadCap gT.bv) := capAt_slot rfl

theorem w_ifLiveT : SInv.IfLiveT σw := by
  intro t y ht hl
  rcases kh_tcb_of ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨_, w_thr⟩
  · exact ⟨_, w_gthr⟩
  · exact False.elim hl

theorem w_validIdle : SInvI.ValidIdle σw := by
  unfold SInvI.ValidIdle SInvI.VI SInvI.VIT
  refine ⟨rfl, rfl, fun e => absurd e Bool.false_ne_true, ⟨_, kh_idleT⟩, ⟨_, 0, kh_idleS⟩, ?_⟩
  intro p o hp
  change SInvI.ObjOK idleThreadPtr idleScPtr idleThreadPtr p o
  rcases kh_some hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h'
  · refine ⟨fun e => absurd e (by decide), fun _ => ?_, fun e => absurd e (by decide)⟩
    simp only [rootTcbW, rootTcbV, ne_eq, Option.some.injEq]; decide
  · refine ⟨fun e => absurd e (by decide), fun _ => ?_⟩
    simp only [rootScV, ne_eq, Option.some.injEq]; decide
  · trivial
  · refine ⟨fun e => absurd e (by decide), fun _ => ?_, fun e => absurd e (by decide)⟩
    simp [guestTcbV]
  · exact (BootHeap.validIdle (N := fIrqNode) bootHeap_fInit).2.2.2.2.2 _ _ h'

theorem w_ft : SInvF.FT σw := fun t ht => by
  simp [σw, σ1, fInitASt, initASt, initArchState] at ht

theorem w_scLiveT : SInvL.ScLiveT (SInvL.idleP σw) σw := by
  intro p o hp hl h1 h2
  rcases kh_some hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h'
  · exact ⟨_, _, w_thr, rfl⟩
  · exact ⟨_, _, w_scc, rfl⟩
  · exact hl.elim
  · exact absurd rfl hl
  · exfalso
    rcases bootHeap_fInit.obj _ _ h' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
    all_goals exact hl

theorem w_idleScOutV : SInvL.IdleScOutV σw :=
  irqOutW _ (fun _ => ⟨by show idleScPtr ≠ _; decide, by show idleScPtr ≠ _; decide, by show idleScPtr ≠ _; decide,
    by show idleScPtr ≠ _; decide, not_region (by show idleScPtr.toNat < _; decide)⟩)

theorem w_ntfnScB : SInvL.NtfnScB σw := fun _ _ _ hn _ => (kh_no_ntfn hn).elim

theorem w_scInv : SInvB.ScInv σw := by
  refine ⟨⟨fun u xu c hu hc => ?_, fun p y n u hp hu => ?_⟩, fun p y n hp => ?_⟩
  · rcases kh_tcb_of hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hc; exact ⟨rootScV, 0, kh_rS, rfl, idleSc_rne⟩
    · cases hc
    · cases hc; exact ⟨idleScV, 0, kh_idleS, rfl, idleSc_rne⟩
  · rcases kh_sc_of hp with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · cases hu; exact ⟨rootTcbW, kh_rT, rfl⟩
    · cases hu; exact ⟨idleTcbV, kh_idleT, rfl⟩
  · rcases kh_sc_of hp with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · exact idleSc_rne
    · exact idleSc_rne

theorem w_scKindR : SInvL.ScKindR σw := by
  intro s r b s' c' h1 h2 hr
  have h1' : SInvU.capAt σw s = some (.schedContextCap r b) := h1
  rcases capW h1' with e | e | e | e | e | e | e <;> cases e
  rcases capW h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SInvU.capRng, objRefs] at hr
  all_goals first | exact ⟨0, rfl⟩ | exact absurd hr (by decide)

theorem w_curScT : SInvQ.CurScT σw := by
  intro x hx
  have hx' : khW rT.bv = some (.tcb x) := hx
  rw [kh_rT] at hx'; cases hx'; rfl

theorem w_sinvAV : SInvAll.SInvAV σw where
  vfh := w_vfh
  cnDom := w_cnDom
  fts := w_fts
  nqb := w_nqb
  sg := w_specGlob.1
  idleOut := w_specGlob.2
  dom := w_dom
  vim := w_vim
  vih := w_vih
  vmt := w_vmt
  ut := w_utInv3
  nq := w_ntfnQB
  epq := w_epQB
  live := w_ifLiveT
  vi := w_validIdle
  ft := w_ft
  sl := ⟨⟨w_scLiveT, w_idleScOutV, w_ntfnScB, w_scInv⟩, w_scKindR⟩
  cs := w_curScT

/-! ## The rest of `SInvXV` -/

theorem w_ctExit : SInvAll.CtExit σw := ⟨_, kh_rT, Or.inl rfl⟩

theorem w_onlyIdle : SInvAll.OnlyIdle σw := by
  intro t x ht hs
  rcases kh_tcb_of ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hs
  · cases hs
  · rfl

theorem w_ex : SInvQ.EX σw :=
  ⟨⟨⟨fun _ _ _ h => (List.not_mem_nil h).elim, trivial⟩,
      ⟨fun _ h => by simp [σw, σ1, fInitASt, initASt] at h, fun _ h => by simp [σw, σ1, fInitASt, initASt] at h,
        fun _ _ _ h => List.not_mem_nil h⟩⟩,
    ⟨fun _ _ h => by simp [σw, σ1, fInitASt, initASt] at h,
      ⟨fun _ h => by simp [σw, σ1, fInitASt, initASt] at h, w_curScT⟩⟩⟩

theorem w_rb (k : Bool) : SInvQ.RBk k σw := by
  refine ⟨⟨⟨fun _ _ _ h => by simp [σw, σ1, fInitASt, initASt] at h,
      fun _ h => by simp [σw, σ1, fInitASt, initASt] at h⟩,
    fun _ => ⟨fun _ _ h => by simp [σw, σ1, fInitASt, initASt] at h,
      ⟨fun h => by simp [σw, σ1, fInitASt, initASt] at h, fun h => by simp [σw, σ1, fInitASt, initASt] at h⟩⟩,
    fun _ h => by simp [σw, σ1, fInitASt, initASt] at h⟩,
    fun _ => Or.inl ⟨rootTcbW, kh_rT, rfl⟩⟩

theorem w_t4 : SInvQ.T4 σw :=
  ⟨SInvQ.boot_t4.1, rfl, tiW SInvQ.boot_t4.2.2
    (by have h := SInvQ.boot_t4.2.2 idleThreadPtr idleTcbV initA_idleT; exact h)
    (by have h := SInvQ.boot_t4.2.2 idleThreadPtr idleTcbV initA_idleT; exact h)⟩

theorem w_bsa : Sched.BlockedScActive σw := by
  refine ⟨fun p y n t x hp hyt hx hq => ?_, fun p y n hp hr => ?_⟩
  · rcases kh_sc_of hp with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · exact idleSc_active
    · exact idleSc_active
  · rcases kh_sc_of hp with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · exact idleSc_active
    · exact idleSc_active

theorem w_vb : SInvR.B8n.VB σw := by
  intro t hs hne _
  obtain ⟨x, c, -, -, hx, hc, hr, -, -, -⟩ := Sched.schedulable_inv hs
  rcases kh_tcb_of hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd rfl hne
  · simp [guestTcbV] at hc
  · simp [idleTcbV, runnable] at hr

theorem w_rdy : SInvR.Rdy σw := by
  refine ⟨fun d p t h => by simp [σw, σ1, fInitASt, initASt] at h,
    fun t h => by simp [σw, σ1, fInitASt, initASt] at h,
    fun t x c hx hb _ => ?_, fun p y n hy ha => ?_, fun t h => by simp [σw, σ1, fInitASt, initASt] at h,
    fun y n hy => ?_⟩
  · exfalso
    rcases kh_tcb_of hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have e : rootTcbW.tcbState = .running := rfl
      rcases hb with ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> rw [e] at h <;> cases h
    · have e : guestTcbV.tcbState = .runningVM := rfl
      rcases hb with ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> rw [e] at h <;> cases h
    · have e : idleTcbV.tcbState = .idleThreadState := rfl
      rcases hb with ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> rw [e] at h <;> cases h
  · rcases kh_sc_of hy with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · exact idleSc_rvs
    · exact idleSc_rvs
  · have hy' : khW idleScPtr = some (.schedContext y n) := hy
    rw [kh_idleS] at hy'; cases hy'
    exact SInvR.boot_rdy.2.2.2.2.2 _ _ initA_idleS

theorem w_offReady : Sched.OffReady σw := by
  intro y n hy
  have hy' : khW rS.bv = some (.schedContext y n) := hy
  rw [kh_rS] at hy'; cases hy'
  exact SInvV.boot_offReady idleScV 0 initA_idleS

theorem w_cAx : SInvR.CAx σw := fun _ => ⟨rootTcbW, rS.bv, rootScV, 0, kh_rT, rfl, kh_rS, idleSc_active⟩

theorem w_rpos : SInvE.RPos σw := by
  intro p y n hy
  rcases kh_sc_of hy with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact SInvE.boot_rpos idleScPtr idleScV 0 initA_idleS
  · exact SInvE.boot_rpos idleScPtr idleScV 0 initA_idleS

theorem w_sinvXV : SInvR.G4.SInvXV σw :=
  ⟨⟨⟨⟨⟨⟨⟨⟨w_sinvAV, w_ctExit⟩, w_onlyIdle⟩, w_ex, w_rb true, w_t4⟩, rfl⟩, w_bsa⟩, w_vb⟩,
    w_rdy, w_offReady, w_cAx⟩, w_rpos⟩

/-! ## The other spec fields of `StartS3` -/

theorem w_ports : SpecIoPorts σw := by
  intro sl f l o h
  obtain ⟨p, i⟩ := sl
  have hc := capOptW ((getCap_pair_iff σw p i _).1 h)
  rcases capW hc with e | e | e | e | e | e | e <;> cases e

theorem w_utZ : SInvR.G5.SpecUtZ σw := fun _ _ _ _ _ _ _ _ => rfl

theorem w_devRange : SInvDV.DevRangeS σw := by
  intro p cref b n f hc
  cases (ut_only (capOptW hc)).2.1

theorem w_gpmOut : SInvGp.GpmOutV σw :=
  irqOutW _ (fun _ => ⟨by show initGlobalPml4 ≠ _; decide, by show initGlobalPml4 ≠ _; decide,
    by show initGlobalPml4 ≠ _; decide, by show initGlobalPml4 ≠ _; decide,
    not_region (by show initGlobalPml4.toNat < _; decide)⟩)

theorem w_rv : SInvR.RV σw := fun p y n hy ha => w_rdy.2.2.2.1 p y n hy ha

theorem w_idleVtS : SInvIV.IdleVtS σw := by
  intro a ha
  rcases capAtW (sl := (σw.idleThread, tcbCnodeIndex 1)) ha with
    e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · exact e
  all_goals exact absurd (congrArg Prod.fst e) (by dsimp only; decide)

theorem w_nonIdle : σw.curThread ≠ σw.idleThread := σ1_nonIdle

/-- **The spec fields of `StartS3` hold together at a state with an Untyped cap and a SchedControl cap in the current
thread's CSpace and a `runningVM` TCB** (module docstring). -/
theorem startSpec_witness :
    (SInvR.G4.SInvXV σw ∧ σw.curThread ≠ σw.idleThread ∧ SpecIoPorts σw ∧ SInvR.G5.SpecUtZ σw ∧
      SInvDV.DevRangeS σw ∧ SInvGp.GpmOutV σw ∧ SInvU.UtInv'' σw ∧ SInvR.RV σw ∧ SInvIV.IdleVtS σw) ∧
    (∃ x, σw.kheap σw.curThread = some (.tcb x) ∧ x.tcbCtable = cnW) ∧
    SInvU.capAt σw (rC.bv, [false, true, false]) = some utW ∧
    SInvU.capAt σw (rC.bv, [false, true, true]) = some .schedControlCap ∧
    (∃ t x, σw.kheap t = some (.tcb x) ∧ x.tcbState = .runningVM) :=
  ⟨⟨w_sinvXV, w_nonIdle, w_ports, w_utZ, w_devRange, w_gpmOut, w_utInv'', w_rv, w_idleVtS⟩,
    ⟨rootTcbW, kh_rT, rfl⟩, w_ut, w_sctl, ⟨gT.bv, guestTcbV, kh_gT, rfl⟩⟩

/-- The native bundle is false at `σw`: it carries `NativeScopeS`. -/
theorem σw_not_sinvX : ¬ SInvR.G4.SInvX σw :=
  fun h => h.sb.1.1.ns gT.bv guestTcbV kh_gT rfl

end

end Fl4Proofs.P3.JBootQ.XVWit
