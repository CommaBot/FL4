/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2a, `performAsidControlInvocation`** (l4v `perform_asid_control_invocation_reads_respects`;
port of AArch64 `ConfArchAsidCtl`).

`makePool`: `deleteObjects` of the frame (`deleteObjects_rr`), the parent untyped cap marked full, `retypeRegion` of one ASID pool (both runs
write the same default object), `capInsert`, then the same entry written into `x64AsidTable`. The table write keeps `EquivAsidX` because the
pool object at `frame` is the same in both runs when it happens (the frame is readable). Hypotheses: parent slot, destination slot and frame
readable, one label for the two slots, `CdtLab` in both runs. No premise on the ASID range or the old table. No new [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfUtArchX
import Fl4Proofs.P4.ConfIrqX
import Fl4Proofs.P4.ConfAsidPoolX
import Fl4Proofs.P4.AcVsMake

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- `x64AsidTable` with entry `i` set to `v`. -/
def asidTblU (σ : State DetExt) (base : Asid) (v : ObjRef) : State DetExt :=
  { σ with archState := { σ.archState with
      x64AsidTable := Function.update σ.archState.x64AsidTable (asidHighBitsOf base) (some v) } }

theorem sef_asidTblU {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) (base : Asid) {f : ObjRef} (hf : s.kheap f = t.kheap f) :
    StatesEquivForX P Q R S T (asidTblU s base f) (asidTblU t base f) := by
  have hpool : asidPoolOfX s f = asidPoolOfX t f := by unfold asidPoolOfX; rw [hf]
  refine { h with asids := fun a hne hr => ?_ }
  obtain ⟨h1, h2⟩ := h.asids a hne hr
  by_cases e : asidHighBitsOf a = asidHighBitsOf base
  · have es : (asidTblU s base f).archState.x64AsidTable (asidHighBitsOf a) = some f := by
      show Function.update _ _ _ _ = _
      rw [e, Function.update_self]
    have et : (asidTblU t base f).archState.x64AsidTable (asidHighBitsOf a) = some f := by
      show Function.update _ _ _ _ = _
      rw [e, Function.update_self]
    refine ⟨es.trans et.symm, fun p hp => ?_⟩
    obtain rfl : f = p := Option.some.inj (es.symm.trans hp)
    show ((∃ q, asidPoolOfX s f = some q) ↔ (∃ q, asidPoolOfX t f = some q)) ∧
      ∀ q q', asidPoolOfX s f = some q → asidPoolOfX t f = some q' → q (asidLowBitsOf a) = q' (asidLowBitsOf a)
    rw [hpool]
    exact ⟨Iff.rfl, fun _ _ hx hy => by rw [hx] at hy; cases hy; rfl⟩
  · have es : (asidTblU s base f).archState.x64AsidTable (asidHighBitsOf a) = s.archState.x64AsidTable (asidHighBitsOf a) :=
      Function.update_of_ne e _ _
    have et : (asidTblU t base f).archState.x64AsidTable (asidHighBitsOf a) = t.archState.x64AsidTable (asidHighBitsOf a) :=
      Function.update_of_ne e _ _
    refine ⟨by rw [es, et]; exact h1, fun p hp => ?_⟩
    rw [es] at hp
    exact h2 p hp

/-- The two table writes: both runs set the same entry, and the pool object is the same. -/
theorem asidTbl_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (base : Asid) {f : ObjRef} (hf : aag.canRead f) :
    ReadsEquivX aag (asidTblU s base f) (asidTblU t base f) ∧ AffectsEquivX aag l (asidTblU s base f) (asidTblU t base f) := by
  have e : s.kheap f = t.kheap f := xcl_kheap hI hA (Or.inl hf)
  exact ⟨{ hI with states := fun d hd => sef_asidTblU (hI.states d hd) base e }, fun hc => sef_asidTblU (hA hc) base e⟩

/-- `x64AsidTable[high base] := frame` as the specification writes it. -/
theorem asidTail_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (base : Asid) {frame : ObjRef} (hf : aag.canRead frame) :
    ERun aag l (do
      NonDet.assert (asidLowBitsOf base = 0)
      let asidTable ← NonDet.gets fun s : State DetExt => s.archState.x64AsidTable
      let asidTable' ← pure (Function.update asidTable (asidHighBitsOf base) (some frame))
      NonDet.modify fun s => { s with archState := { s.archState with x64AsidTable := asidTable' } } : SMonad DetExt Unit) s t := by
  intro x hx y hy
  obtain ⟨⟨u1, s1⟩, h1, hx1⟩ := bind_mem hx
  obtain ⟨⟨v1, t1⟩, g1, hy1⟩ := bind_mem hy
  have e1 : s1 = s := (Prod.mk.inj h1.2).2
  have f1 : t1 = t := (Prod.mk.inj g1.2).2
  subst e1 f1
  obtain ⟨y2, h2, hx2⟩ := bind_mem hx1
  obtain ⟨z2, g2, hy2⟩ := bind_mem hy1
  have e2 : y2 = (s1.archState.x64AsidTable, s1) := h2
  have f2 : z2 = (t1.archState.x64AsidTable, t1) := g2
  subst e2 f2
  obtain ⟨y3, h3, hx3⟩ := bind_mem hx2
  obtain ⟨z3, g3, hy3⟩ := bind_mem hy2
  have e3 := pure_mem h3
  have f3 := pure_mem g3
  subst e3 f3
  have ex : x = ((), asidTblU s1 base frame) := hx3
  have ey : y = ((), asidTblU t1 base frame) := hy3
  subst ex ey
  exact ⟨rfl, asidTbl_rr hI hA base hf⟩

/-- One new ASID pool at `frame`, the same object in both runs. -/
theorem retypePool_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (frame : ObjRef) :
    ERun aag l (retypeRegion frame 1 0 (.archObject .asidPoolObj) false : SMonad DetExt (List ObjRef)) s t := by
  intro x hx y hy
  have hty : (ApiObjectType.archObject .asidPoolObj) ≠ .untyped := by intro h; cases h
  obtain ⟨ex, hx'⟩ := retypeRegion_mem hx
  obtain ⟨ey, hy'⟩ := retypeRegion_mem hy
  rcases hx' with ⟨hu, -⟩ | ⟨-, e⟩
  · exact absurd hu hty
  rcases hy' with ⟨hu, -⟩ | ⟨-, f⟩
  · exact absurd hu hty
  have hd : defaultObject (.archObject .asidPoolObj) false 0 t.curDomain =
      defaultObject (.archObject .asidPoolObj) false 0 s.curDomain := rfl
  rw [hd] at f
  refine ⟨ex.trans ey.symm, ?_⟩
  rw [e, f]
  exact rgSt_equiv_any hI hA _ _

/-- **`perform_asid_control_invocation_reads_respects`** (`makePool`). -/
theorem asidControl_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (frame : ObjRef) {slot parent : CslotPtr} (base : Asid) (hp : aag.canRead parent.1) (hs : aag.canRead slot.1)
    (hf : aag.canRead frame) (hlab : aag.objAbs parent.1 = aag.objAbs slot.1) (cs : CdtLab aag s) (ct : CdtLab aag t) :
    ERun aag l (performAsidControlInvocation (.makePool frame slot parent base) : SMonad DetExt Unit) s t := by
  unfold performAsidControlInvocation
  refine rr_bind (fun x hx y hy => ⟨rfl, deleteObjects_rr hI hA frame _ hx hy⟩) (fun _ s1 t1 h1 g1 I1 A1 => ?_)
  obtain ⟨ms, e1⟩ := deleteObjects_mem h1
  obtain ⟨ms', f1⟩ := deleteObjects_mem g1
  have c1 : CdtLab aag s1 := cdtLab_of cs (by dsimp only at e1; rw [e1]; rfl)
  have d1 : CdtLab aag t1 := cdtLab_of ct (by dsimp only at f1; rw [f1]; rfl)
  refine rr_bind (getCapRR I1 A1 hp) (fun pcap s2 t2 h2 g2 I2 A2 => ?_)
  have c2 : CdtLab aag s2 := cdtLab_of c1 (congrArg (fun σ : State DetExt => σ.cdt) (getCap_memC h2).2)
  have d2 : CdtLab aag t2 := cdtLab_of d1 (congrArg (fun σ : State DetExt => σ.cdt) (getCap_memC g2).2)
  refine rr_bind (setCapRR I2 A2 _ hp) (fun _ s3 t3 h3 g3 I3 A3 => ?_)
  have c3 : CdtLab aag s3 := cdtLab_of c2 (setCap_cdt h3).1
  have d3 : CdtLab aag t3 := cdtLab_of d2 (setCap_cdt g3).1
  refine rr_bind (retypePool_rr I3 A3 frame) (fun _ s4 t4 h4 g4 I4 A4 => ?_)
  have rcdt : ∀ {σ τ : State DetExt} {r : List ObjRef},
      (r, τ) ∈ ((retypeRegion frame 1 0 (.archObject .asidPoolObj) false : SMonad DetExt (List ObjRef)) σ).1 → τ.cdt = σ.cdt := by
    intro σ τ r h
    rcases (retypeRegion_mem h).2 with ⟨-, e⟩ | ⟨-, e⟩
    · exact congrArg (fun σ : State DetExt => σ.cdt) e
    · exact (congrArg (fun σ : State DetExt => σ.cdt) e).trans rfl
  have c4 : CdtLab aag s4 := cdtLab_of c3 (rcdt h4)
  have d4 : CdtLab aag t4 := cdtLab_of d3 (rcdt g4)
  refine rr_bind (capIns_rr I4 A4 _ hp hs hlab c4 d4) (fun _ s5 t5 _ _ I5 A5 => ?_)
  exact asidTail_rr I5 A5 base hf

end

end Fl4Proofs.P4
