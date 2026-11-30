/-
P3 (line mmuAD, gen 42b55, the Architect's ruling 01:50Z, step 1): **the deletion loop's finalisation step at the record
`VmEptDelSt`, the VM caps** — P3/DelW's `FinObjHypWRcZG finaliseCapVF` post, per cap kind, at the record's loop
invariant `WVE` (the ruling's `W`).

The record's pieces (new definitions):
* **`WVE`** (the ruled `W`): `∃ V X XL Vv Ac Lst D, VmEptDelSt … (Z.mv G Vv) … ∧ ksb = kb`.
* **`RzVE`** (the ruled `Rz`): P3/XTopJointWJL's `RzJ` and the thread's VCPU word `0` (P3/VmDelRec `zombie`'s `hRz`).
* **`RdVE`** (the ruled `Rd`): P3/XTopJointWJLEmpty's `RdLX`, the `Ept` emptying facts **`RdEptVE`** (P3/EptDelRoot's
  `EptCore.ofEmpty` `hxl` / `hxr`, at the slot) and the `Vcpu` emptying facts **`RdVcpuVE`**. `Rd`'s arguments are the
  state and the slot only (DelW's `Rd : S → A → State → MdbGhost → U64 → Prop`), so the `Vcpu` facts are stated
  without the loop's VCPU set: a slot's `Vcpu v` cap with `v` still on FL4's VCPU list (`VListed`) has a twin in
  another slot (a non-final cap: `delVcpuStep`'s `hxv` at `V' = V`), and every other slot's `Vcpu w` cap has `w` on
  the list (with the VCPU list `VList V'` this is `delVcpuStep`'s `hdc` at `V' = V \ {v}`, and it names the slot of an
  unlinked VCPU). The VCPU window's `hdead` / `hxv` facts are the window's (step 5).
* **`FinPostVE`**: `FinObjHypWRcZG finaliseCapVF`'s post at `WVE` / `RdVE` / `RzVE`, with the loop invariant `WVE`
  after in place of `WF WVE Wx` (every cap here keeps `WVE`; DelW's `WF.of` with the bundle's `wx` gives `WF`).

The steps:
* **`fa_finaliseCapVF_arch`**: `finaliseCapVF` of an arch cap but a `vcpuCap` keeps `archF` (P3/XTopJointFinVsSpec:
  `fa_finaliseCap_arch`, `guestUnmap` and `ioPortRevoke` by P3/VmDelFinSpec's `fk_guestUnmap` / `fk_ioPortRevoke` at
  `fa_setObject`), so **`ppr0_finaliseCapVF_arch`**: `PPR0` kept (`PPK.of_arFr`).
* **`VmEptDelSt.finLift`** (the shared lifter): from a finalisation with remainder `Null`, a spec outcome of
  `finaliseCapVF`, `VmEptState` after at the same ghost, the slots and `ksb` kept, `PPR0` after, the cap naming no
  container, with no VSpace key and apart from `H`'s non-`other` objects, and the slot's `Ept` / `Vcpu` facts:
  `FinPostVE`. `NoSwitch` by `ak_finaliseCapVF_ns`, `SpecGlob` by `SpecGlob.finVF`, `DState` from the `JAtZB` after,
  the MDB step `MdbStep.refl … |>.same_right`, `RdLX` by `JAtZB.rdOf`, `RdVcpuVE`'s second half by `VcpuCore.extv` and
  `VList.hL`.
* **`VmEptDelSt.finEptL`**: an `EptFinShape` cap (an `Ept` cap, an EPT-mapped or unmapped frame cap; the EPT root
  included), by P3/EptFinAll's `VmEptState.finEptK`.
* **`VmEptDelSt.finIoL`**: an IO-port cap, by P3/EptFinIo's `VmEptState.finIoPort` (the cap's ranges from the slot's
  `CapRel`).

Premises: `ArchRefines` [P], `ARKeep` [P], and for a device frame `MRKeepD` [P] with `P0.StoreTotal` / `P0.ArchTotal`
(as P3/EptFinAll's `delFrame`). No named premise added. New file (root import after P3/VmDelFinSpec).

(gen 42b56) **`VmEptDelSt.finLiftR`**: `finLift` with the slot's `RdLX` after given and any VSpace sets after (for
P3/VmDelFinNat's native caps); `finLift` is it with `JAtZB.rdOf`, statement unchanged.

(gen 42b59, the Architect's ruling 04:32Z) **`RdThrVE`** (a thread cap at the slot has a twin), `RdVE`'s fourth
conjunct; `finLiftR` takes it for the cap (`hT`), `finLift` discharges it (a thread cap names its TCB, `hn`).

(gen 42b58) **`FinPostVG`**: `FinPostVE`'s body at any loop-invariant clause `Wr rem x` after; `FinPostVE` is it at
`WVE` (def body now that instance, unfolding to the same proposition), P3/VmDelFinWx's `FinPostVX` at `WF WVE WxVE`.
-/
import Fl4Proofs.P3.VmDelPP
import Fl4Proofs.P3.VmDelFinSpec
import Fl4Proofs.P3.EptFinAll
import Fl4Proofs.P3.EptDelIo
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

/-! ## The spec side: an arch cap's finalisation keeps `PPR0` -/

section
open Fl4Spec Fl4Proofs.P3.Vs

/-- **`finaliseCapVF` of an arch cap but a `vcpuCap` keeps `archF`** (module docstring). -/
theorem fa_finaliseCapVF_arch (ac : ArchCap) (hv : ∀ v, ac ≠ .vcpuCap v) (b : Bool) :
    Vs.FK archF (finaliseCapVF (Z := Unit) (.archObjectCap ac) b) := by
  by_cases hh : FinaliseHooked (.archObjectCap ac)
  swap
  · rw [VirtF13.finaliseCapVF_eq _ b hh]; exact fa_finaliseCap_arch ac b
  cases ac with
  | vcpuCap v => exact (hv v rfl).elim
  | eptCap p l m =>
    rcases m with _ | ⟨a, g⟩
    · cases hh
    · show Vs.FK archF (if b ∧ l ≠ 0 then (do
          guestUnmap a g p l true
          return (Cap.nullCap, Cap.nullCap)) else finaliseCap (.archObjectCap (.eptCap p l (some (a, g)))) b)
      split
      · exact dk_bind (fk_guestUnmap fa_setObject _ _ _ _ _) fun _ => dk_pure _
      · exact fa_finaliseCap_arch _ b
  | pageCap d p ri mt sz m =>
    rcases m with _ | ⟨a, g⟩ <;> cases mt <;> try cases hh
    show Vs.FK archF (do
      NonDet.when (a ≠ 0) <| guestUnmap a g p (pageBitsForSize sz) false
      return (Cap.nullCap, Cap.nullCap))
    exact dk_bind (dk_when _ (fk_guestUnmap fa_setObject _ _ _ _ _)) fun _ => dk_pure _
  | ioPortCap f l o =>
    show Vs.FK archF (ioPortRevoke (.ioPortCap f l o) >>= fun _ => finaliseCap (.archObjectCap (.ioPortCap f l o)) b)
    exact dk_bind (fk_ioPortRevoke fa_setObject _) fun _ => fa_finaliseCap_arch _ b
  | _ => cases hh

/-- **`finaliseCapVF` of an arch cap but a `vcpuCap` keeps `PPR0`** (module docstring). -/
theorem ppr0_finaliseCapVF_arch {ac : ArchCap} (hv : ∀ v, ac ≠ .vcpuCap v) {b : Bool} {σ : State Unit}
    {x : (Cap × Cap) × State Unit} (hx : x ∈ (finaliseCapVF (Z := Unit) (.archObjectCap ac) b σ).1) (hP : PPR0 σ) :
    PPR0 x.2 :=
  hP.of_ppk (PPK.of_arFr (ArFr.of_eq (fa_finaliseCapVF_arch ac hv b σ x hx)))

end

/-! ## The record's loop invariant and slot facts -/

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)

open Classical Fl4Proofs.P3.Vs

/-- **The deletion loop's invariant at the record** (the ruling's `W`; module docstring). -/
def WVE (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs : Set U64) (kb : U64) (s : S) (a : A)
    (σ : Fl4Spec.State Unit) (G : MdbGhost) : Prop :=
  ∃ (V X : Set U64) (XL : U64 → Nat) (Vv : XVs) (Ac : Set U64) (Lst : U64 → List U64) (D : Set U64),
    VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ ∧ L.ksb s = kb

/-- **The finalisation's slot fact for the zombie write at the record** (the ruling's `Rz`: `RzJ` and the thread's
VCPU word `0`, P3/VmDelRec `zombie`'s `hRz`). -/
abbrev RzVE (H : P1.Heap) (Cs : Set U64) : S → A → Fl4Spec.State Unit → MdbGhost → U64 → Prop :=
  fun s a σ G x => RzJ (L := L) (A := A) H Cs s a σ G x ∧
    ∀ q, capV (L.mem s) x = .Thread q → L.mem s (tVcpuA q) = 0#u64

/-- **The `Ept` emptying facts at a slot** (P3/EptDelRoot's `EptCore.ofEmpty` `hxl` / `hxr`; module docstring). -/
abbrev RdEptVE (th : TypedHeap) : S → A → Fl4Spec.State Unit → MdbGhost → U64 → Prop := fun s _ σ _ x =>
  (∀ p l asid va, capV (L.mem s) x = .Ept p l true asid va → l.val ≠ 0 →
    (∀ hi lo gpa l', gpa.toNat < 2 ^ 47 → l' ≠ 0 → ¬ GPath σ hi lo gpa l' p.bv) ∨
    ∃ y, IsSlot th y ∧ y ≠ x ∧ ∃ (lv' : U64) (mm : Bool) (a' v' : U64), capV (L.mem s) y = .Ept p lv' mm a' v') ∧
  (∀ p l asid va, capV (L.mem s) x = .Ept p l true asid va → l.val = 0 →
    (∀ hi lo e, PoolAt σ hi lo e → e &&& 1 = 1 → Fl4Spec.asidEntryRoot e ≠ p.bv) ∨
    ∃ y, IsSlot th y ∧ y ≠ x ∧ ∃ (lv' : U64) (mm : Bool) (a' v' : U64), capV (L.mem s) y = .Ept p lv' mm a' v')

/-- **The `Vcpu` emptying facts at a slot** (module docstring): a listed VCPU's cap at `x` has a twin elsewhere, and
every other slot's VCPU is listed. -/
abbrev RdVcpuVE (th : TypedHeap) : S → A → Fl4Spec.State Unit → MdbGhost → U64 → Prop := fun s _ _ _ x =>
  (∀ v, capV (L.mem s) x = .Vcpu v → P1.VListed st s v →
    ∃ y, IsSlot th y ∧ y ≠ x ∧ capV (L.mem s) y = .Vcpu v) ∧
  (∀ y, IsSlot th y → y ≠ x → ∀ w, capV (L.mem s) y = .Vcpu w → P1.VListed st s w)

/-- **The `Thread` emptying fact at a slot** (gen 42b59, the Architect's ruling 04:32Z): a thread cap at `x` has a twin
in another slot (P3/EptDelRoot's `VcpuCore.ofSetWT` `hxt`: `VcpuCore.tcap` after the emptying of a non-final thread
cap). -/
abbrev RdThrVE (th : TypedHeap) : S → A → Fl4Spec.State Unit → MdbGhost → U64 → Prop := fun s _ _ _ x =>
  ∀ t, capV (L.mem s) x = .Thread t → ∃ y ≠ x, IsSlot th y ∧ capV (L.mem s) y = .Thread t

/-- **The deletion loop's readiness at the record** (the ruling's `Rd`; module docstring; gen 42b59: `RdThrVE` the
fourth conjunct). -/
abbrev RdVE (th : TypedHeap) (H : P1.Heap) (vx : Set U64) : S → A → Fl4Spec.State Unit → MdbGhost → U64 → Prop :=
  fun s a σ G x => RdLX (L := L) (A := A) th H vx s a σ G x ∧ RdEptVE (L := L) (A := A) th s a σ G x ∧
    RdVcpuVE (L := L) (A := A) th s a σ G x ∧ RdThrVE (L := L) (A := A) th s a σ G x

variable {AR : A → Fl4Spec.Cr3 → Prop}

/-- **`FinObjHypWRcZG finaliseCapVF`'s post at the record, at a loop-invariant clause `Wr` after** (gen 42b58: the
shared body of `FinPostVE` and P3/VmDelFinWx's `FinPostVX`; `Wr rem x` is the invariant after a finalisation with
remainder `rem` at the slot `x`). -/
abbrev FinPostVG (Wr : capability.Cap → U64 → S → A → Fl4Spec.State Unit → MdbGhost → Prop) (Z : XSets)
    (H : P1.Heap) (Cs : Set U64)
    (s : S) (σ : Fl4Spec.State Unit) (G : MdbGhost) (sl : Fl4Spec.CslotPtr) (c : capability.Cap)
    (r : (capability.Cap × capability.Cap) × S × A) : Prop :=
  r.1.1 = finRem c (decide (Fl4Spec.isFinalCap' (absCap c) σ)) ∧ CleanCap r.1.2 ∧ CapWf r.1.2 ∧
    ∃ σ' G', ((absCap r.1.1, absCap r.1.2), σ') ∈
        (Fl4Spec.finaliseCapVF (Z := Unit) (absCap c) (decide (Fl4Spec.isFinalCap' (absCap c) σ)) σ).1 ∧
      DState (L := L) Z.th r.2.1 σ' G' ∧ capV (L.mem r.2.1) (cslotAddr sl) = c ∧
      (∀ y, IsSlot Z.th y → y ≠ cslotAddr sl → capV (L.mem r.2.1) y = capV (L.mem s) y ∨
        (capV (L.mem r.2.1) y = .Null ∧ isZb (capV (L.mem s) y) = false)) ∧
      MdbStep (L.mem s) G (L.mem r.2.1) G' ∧ Wr r.1.1 (cslotAddr sl) r.2.1 r.2.2 σ' G' ∧
      (RmOK r.1.1 (cslotAddr sl) → RdVE (L := L) (A := A) Z.th H Z.vx r.2.1 r.2.2 σ' G' (cslotAddr sl)) ∧
      (∀ p zt n, r.1.1 = .Zombie p zt n → RzVE (L := L) (A := A) H Cs r.2.1 r.2.2 σ' G' (cslotAddr sl))

/-- **`FinObjHypWRcZG finaliseCapVF`'s post at the record, `WVE` after** (module docstring; gen 42b58: `FinPostVG` at
`WVE`). -/
abbrev FinPostVE (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs : Set U64) (kb : U64)
    (s : S) (σ : Fl4Spec.State Unit) (G : MdbGhost) (sl : Fl4Spec.CslotPtr) (c : capability.Cap)
    (r : (capability.Cap × capability.Cap) × S × A) : Prop :=
  FinPostVG (L := L) (fun _ _ => WVE (L := L) arI AR Z H Cs kb) Z H Cs s σ G sl c r

end

/-! ## The shared lifter and the VM caps -/

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P1

set_option maxHeartbeats 4000000 in
/-- **The shared lifter, the slot's `RdLX` after given** (gen 42b56; module docstring), at any VSpace sets after. -/
theorem VmEptDelSt.finLiftR {G : MdbGhost} {Vv : XVs} {kb : U64}
    (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) (hkb : L.ksb s = kb)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl) {c : capability.Cap}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok c)
    (hrm : finRem c (decide (Fl4Spec.isFinalCap' (absCap c) σ)) = .Null)
    {r : (capability.Cap × capability.Cap) × S × A} (hr1 : r.1.1 = .Null) (hcl : CleanCap r.1.2)
    (hwf : CapWf r.1.2) {σ' : Fl4Spec.State Unit} {V' X' : Set U64} {XL' : U64 → Nat} {Ac' : Set U64}
    {Lst' : U64 → List U64} {D' : Set U64} {Vv' : XVs}
    (hm : ((absCap r.1.1, absCap r.1.2), σ') ∈
      (Fl4Spec.finaliseCapVF (Z := Unit) (absCap c) (decide (Fl4Spec.isFinalCap' (absCap c) σ)) σ).1)
    (J' : VmEptState (L := L) arI V' X' XL' AR (Z.mv G Vv') H Cs Ac' Lst' D' r.2.1 r.2.2 σ')
    (hSS : SlotsSame Z.th (L.mem s) (L.mem r.2.1)) (hks : L.ksb r.2.1 = L.ksb s) (hpp : PPR0 σ')
    (hRd : RdLX (L := L) (A := A) Z.th H Z.vx r.2.1 r.2.2 σ' G (cslotAddr sl))
    (hE : RdEptVE (L := L) (A := A) Z.th r.2.1 r.2.2 σ' G (cslotAddr sl))
    (hV : ∀ v, c = .Vcpu v → P1.VListed st r.2.1 v →
      ∃ y, IsSlot Z.th y ∧ y ≠ cslotAddr sl ∧ capV (L.mem r.2.1) y = .Vcpu v)
    (hT : ∀ t, c = .Thread t → ∃ y ≠ cslotAddr sl, IsSlot Z.th y ∧ capV (L.mem r.2.1) y = .Thread t) :
    FinPostVE (L := L) arI AR Z H Cs kb s σ G sl c r := by
  have B := J.st.1.1
  have B' := J'.1.1
  have hDS : DState (L := L) Z.th s σ G := ⟨B.xtop.rel.2.1, B.del, B.xtop.rel.2.2.1⟩
  have hcv1 : capV (L.mem r.2.1) (cslotAddr sl) = c := by
    rw [hSS.capV hAs.isSlot]; exact capV_of_capAt hc
  refine ⟨hr1.trans hrm.symm, hcl, hwf, σ', G, hm, ⟨B'.xtop.rel.2.1, B'.del, B'.xtop.rel.2.2.1⟩, hcv1,
    fun y hy _ => Or.inl (hSS.capV hy), (MdbStep.refl hDS.1.2.2.1).same_right hDS.1.2.2.1 hSS,
    ⟨V', X', XL', Vv', Ac', Lst', D', ⟨J', ak_finaliseCapVF_ns hm J.ns, SpecGlob.finVF hm J.sg, hpp⟩, hks.trans hkb⟩,
    fun _ => ⟨hRd, hE, ⟨fun v hv hl => hV v (hcv1.symm.trans hv) hl, fun y hy _ w hw => ?_⟩,
      fun t ht => hT t (hcv1.symm.trans ht)⟩,
    fun p zt n e => by rw [hr1] at e; cases e⟩
  have h := J'.1.2.extv.cap y hy
  rw [hw] at h
  exact (J'.1.2.vl.hL w).2 h

/-- **The shared lifter** (module docstring; `finLiftR` with `RdLX` by `JAtZB.rdOf`). -/
theorem VmEptDelSt.finLift {G : MdbGhost} {Vv : XVs} {kb : U64}
    (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) (hkb : L.ksb s = kb)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl) {c : capability.Cap}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok c) (hap0 : physF c = false ∨ FrApartH H c)
    (hn : ∀ q, ¬ RefsObj q c) (hk : VKey c = none)
    (hrm : finRem c (decide (Fl4Spec.isFinalCap' (absCap c) σ)) = .Null)
    {r : (capability.Cap × capability.Cap) × S × A} (hr1 : r.1.1 = .Null) (hcl : CleanCap r.1.2)
    (hwf : CapWf r.1.2) {σ' : Fl4Spec.State Unit} {V' X' : Set U64} {XL' : U64 → Nat} {Ac' : Set U64}
    {Lst' : U64 → List U64} {D' : Set U64}
    (hm : ((absCap r.1.1, absCap r.1.2), σ') ∈
      (Fl4Spec.finaliseCapVF (Z := Unit) (absCap c) (decide (Fl4Spec.isFinalCap' (absCap c) σ)) σ).1)
    (J' : VmEptState (L := L) arI V' X' XL' AR (Z.mv G Vv) H Cs Ac' Lst' D' r.2.1 r.2.2 σ')
    (hSS : SlotsSame Z.th (L.mem s) (L.mem r.2.1)) (hks : L.ksb r.2.1 = L.ksb s) (hpp : PPR0 σ')
    (hE : RdEptVE (L := L) (A := A) Z.th r.2.1 r.2.2 σ' G (cslotAddr sl))
    (hV : ∀ v, c = .Vcpu v → P1.VListed st r.2.1 v →
      ∃ y, IsSlot Z.th y ∧ y ≠ cslotAddr sl ∧ capV (L.mem r.2.1) y = .Vcpu v) :
    FinPostVE (L := L) arI AR Z H Cs kb s σ G sl c r :=
  J.finLiftR arI hkb hAs hc hrm hr1 hcl hwf hm J' hSS hks hpp
    (J'.1.1.rdOf (by rw [hSS.capV hAs.isSlot]; exact capV_of_capAt hc) hap0 hn hk) hE hV
    (fun t ht => absurd (show RefsObj t c by rw [ht]; exact rfl) (hn t))

set_option maxHeartbeats 4000000 in
/-- **An EPT-related cap's finalisation at the record** (module docstring): `MRKeepD` [P] with `P0.StoreTotal` /
`P0.ArchTotal` (`hD`) for a final device frame's `retire_dma_frame`, as P3/EptFinAll's `delFrame`. -/
theorem VmEptDelSt.finEptL [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR)
    (hD : P0.StoreTotal st ∧ P0.ArchTotal arI ∧ MRKeepD arI AR) {G : MdbGhost} {Vv : XVs} {kb : U64}
    (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) (hkb : L.ksb s = kb)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl) {c : capability.Cap} (hSh : EptFinShape c)
    (hc : capAt (L.mem s) (cslotAddr sl) = ok c) :
    objects.finalise_cap st arI s a c (decide (Fl4Spec.isFinalCap' (absCap c) σ)) false ⦃ r =>
      FinPostVE (L := L) arI AR Z H Cs kb s σ G sl c r ⦄ := by
  refine WP.spec_mono (J.st.finEptK hA hAs hSh hc _ (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ => hD)) ?_
  rintro r ⟨h1, σ1, hfc, J1, hSS, hks, hxl, hxr⟩
  have hcv1 : capV (L.mem r.2.1) (cslotAddr sl) = c := by
    rw [hSS.capV hAs.isSlot]; exact capV_of_capAt hc
  have hap0 : physF c = false ∨ FrApartH H c := by
    have h := J1.1.1.cobj hAs.isSlot
    rw [hcv1] at h
    cases hSh with
    | ept => exact Or.inr h.2
    | frameEpt => exact Or.inr h
    | frameOff => exact Or.inr h
  have hpp : PPR0 σ1 := by
    cases hSh <;> exact ppr0_finaliseCapVF_arch (fun _ h => by cases h) hfc J.pp
  have hr1 : r.1.1 = .Null := by rw [h1]
  have hr2 : r.1.2 = .Null := by rw [h1]
  refine J.finLift arI hkb hAs hc hap0 (fun q h => by cases hSh <;> exact h) (by cases hSh <;> rfl)
    (by cases hSh <;> rfl) hr1 (by rw [hr2]; trivial) (by rw [hr2]; trivial) (by rw [hr1, hr2]; exact hfc) J1 hSS
    hks hpp ⟨fun p l a' v h hl => hxl p l a' v (hcv1.symm.trans h) hl,
      fun p l a' v h hl => hxr p l a' v (hcv1.symm.trans h) hl⟩ (fun v h => by cases hSh <;> cases h)

set_option maxHeartbeats 4000000 in
/-- **An IO-port cap's finalisation at the record** (module docstring). -/
theorem VmEptDelSt.finIoL (hK : ARKeep arI AR) {G : MdbGhost} {Vv : XVs} {kb : U64}
    (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) (hkb : L.ksb s = kb)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl) {f l w : U64}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.IoPort f l w)) :
    objects.finalise_cap st arI s a (.IoPort f l w) (decide (Fl4Spec.isFinalCap' (absCap (.IoPort f l w)) σ)) false
      ⦃ r => FinPostVE (L := L) arI AR Z H Cs kb s σ G sl (.IoPort f l w) r ⦄ := by
  obtain ⟨c0, ac, hc0, hca, -⟩ := J.st.1.1.xtop.rel.2.1.1.abs_cap hAs
  rw [hc] at hc0
  obtain rfl := eq_of_ok_eq hc0
  obtain ⟨hf16, hl16, hfl⟩ : CapWf (.IoPort f l w) := hca.1
  refine WP.spec_mono (J.st.finIoPort hK hfl hl16 _) ?_
  rintro r ⟨h1, σ', Ac', Lst', hm, J', hSS, hks⟩
  have hcv1 : capV (L.mem r.2.1) (cslotAddr sl) = .IoPort f l w := by
    rw [hSS.capV hAs.isSlot]; exact capV_of_capAt hc
  have hr1 : r.1.1 = .Null := by rw [h1]
  have hr2 : r.1.2 = if decide (Fl4Spec.isFinalCap' (absCap (.IoPort f l w)) σ) then .IoPort f l w else .Null := by
    rw [h1]
  refine J.finLift arI hkb hAs hc (Or.inl (physF_ioPort f l w)) (fun q h => h) rfl rfl hr1
    (by rw [hr2]; split <;> trivial) (by rw [hr2]; split; exacts [⟨hf16, hl16, hfl⟩, trivial]) hm J' hSS hks
    (ppr0_finaliseCapVF_arch (fun _ h => by cases h) hm J.pp)
    ⟨(fun _ _ _ _ h _ => by rw [hcv1] at h; cases h), (fun _ _ _ _ h _ => by rw [hcv1] at h; cases h)⟩
    (fun v h => by cases h)

end

end

end Fl4Proofs.P3
