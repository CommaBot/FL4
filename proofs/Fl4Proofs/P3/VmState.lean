/-
P3 (line mmuAD, gen 42a): **the flat VM-epoch records `VcpuCore` and `VmState`** (architect contract mmuAD 42, item 2),
the bridge from `JAtZV3`, and the records' frame lemmas.

* **`VcpuCore V Z H s σ`** — one flat record of the VCPU facts, no nesting, no `X` (42b1 split): `extv : JExtVcpu`
  (the VCPU half of virt gen 26's `JExtV2`: `Vcpu` caps into `V`, `bnd` / `back` / `nz`; stale IO-port owners allowed), `vo : VOnly`, `vr : VRel`, `rngOne : RngOne` (virt gen
  28: kept by every `MdbStep`, true at boot, implies `VcpuOneChain` and, with `MdbInv`, `VcpuChunked` — so the
  contract's `chunked` field is the theorem **`VmState.chunked`**, not a field, per the coordinator's gen-28 note), and
  the four facts `JAtZV3` already carries that a VM step reads (`rvm : RunVmB`, `vm : JVm`, `vl : VList`,
  `vb : VBind`), so that `VmState` plus `IoOwnV` gives `JAtZV3` back (`VmState.toV3`) and every `JAtZV3` top applies.
* **`abbrev VmState := JAtZB ∧ VcpuCore`** — the base is `JAtZB` (`JAtZ` without its `ext : JExt` field), not `JAtZ`:
  `JAtZ.ext` says no slot holds a VCPU / EPT cap (`JExt`), false as soon as `V ≠ ∅` (P3/JAtZV's docstring), so
  `JAtZ ∧ VcpuCore` would only hold at `V = ∅`.
* **The split (mmuAD 42b1, architect)**: `JExtV2 V X` = `JExtVcpu V` (here, `VcpuCore.extv`) ∧ `JExtEpt X` (`Ept` caps
  into `X`; `EptCore.exte`, P3/EptCore): **`jextV2_iff`**, via `vtxCap2_split`;
  `JExtVcpu.toV2u` (= `JExtV2 V univ`, so `JExtV2`'s step lemmas apply), `JExtEpt.of_eq`, `JExtEpt.of_jext`.
  `JExtV2` itself is unchanged.
* Bridge: **`JAtZV3.toVm`** (`JAtZV3` + `RngOne` ⇒ `VmState`; `JExtV.toV2`, `jextV2_iff`),
  `JAtZV3.eptExt`, **`VmState.toV3`** (`VmState` + `JExtEpt X` + `IoOwnV` ⇒ `JAtZV3`; `jExtV_iff_v2`, `jextV2_iff`), **`vmState_iff`** (both together). `RngOne` is
  what `JAtZV3` lacks: the bridge takes it as a hypothesis, [J] at its users (virt gen 28: `RngOne`, `rngOne_empty` at boot and `mdbStep_rngOne` per step). `IoOwnV` is what `VmState`
  lacks (false after a final VCPU delete with an owned IO-port cap left, P3/JExtV2 `not_jextV_of_stale`).
* `VmState.chunked`, `VmState.oneChain` (from `rngOne` and the base's `MdbLinks` / `MdbInv`).
* Frames, each record its own: `JAtZB.oobjV` / `JAtZB.kVv` (P3/JAtZBSched's `JAtZV.oobj_v` / P3/JAtZBSched2's
  `JAtZV.kV` with the base and `JVm` for `JAtZV`, proofs verbatim), **`VcpuCore.ofBS`** (a native step that may
  change the spec heap: `JAtZV.ofBS` + `JAtZV2.ofBS` + `JAtZV3.ofBS`'s argument with `JExtV2.of_eq`,
  `rngOne_congr` — slots are kept by `OObj` writes, `XTopAt.slotsSame_of`), **`VcpuCore.ofB`**
  (spec heap unchanged), **`VcpuCore.ofTK`** (an SC-code step, `TFoot` writes, `ScTKw`), and the `VmState`
  wrappers `VmState.ofBS` / `ofB` / `ofTK` / `archV`.

Gen 42b12 (the Architect's goal-4 fact (a)): `JExtEpt` gains the field `vtop : EptVTop` (a mapped `Ept` slot cap's
guest address is below `2^47`), which `JExtV2` does not carry. Statements changed (this module's own): `structure
JExtEpt` (+ `vtop`), `jextV2_iff` (`JExtV2 ∧ EptVTop ↔ JExtVcpu ∧ JExtEpt`), `JAtZV3.eptExt` (+ `hv : EptVTop`),
`vmState_iff` (`EptVTop` on the `JAtZV3` side). New: `EptVTop`, `JExtV2.vcpu`. `JExtVcpu.toV2u`, `JExtEpt.of_eq` /
`of_jext`, `JAtZV3.toVm`, `VmState.toV3` keep their statements.

Gen 42b13 (the Architect's `hz0` decision, option (i)): `JExtEpt` gains the field `anz : EptANz` (a mapped `Ept`
slot cap's ASID is nonzero), next to `vtop`. Statements changed (this module's own): `structure JExtEpt` (+ `anz`),
`jextV2_iff` (`JExtV2 ∧ EptVTop ∧ EptANz ↔ …`), `JAtZV3.eptExt` (+ `hz : EptANz`), `vmState_iff` (`EptANz` on the
`JAtZV3` side). New: `EptANz`.

Gen 42b15 (the Architect's decision on gen 42b14's stop): `EptVTop` extended in place (def body only, second
conjunct) to EPT-mapped frame caps (`Frame … true true a v → v < 2^47`); no new field, no new premise. Users take
`.vtop.1` for `Ept` caps, `.vtop.2` for frames. No statement up to `:=` changed in this module.

Gen 42b33 (the Architect's ruling 2): `VcpuCore` gains the field **`vcap : VCappedM V Z.th (L.mem s)`** (P3/VirtVCapped:
every VCPU of `V` has a `Vcpu` cap in a slot; FL4: the VT-x retype inserts the cap of each VCPU it lists, copies keep
a cap, and the deletion of the last cap runs `vcpu::finalise`, which unlinks the VCPU from the list, vcpu.rs
l. 737-753), so P3/VirtResetV's `vcpu_out_of_reset` puts every VCPU of `V` off the region of a childless untyped.
Statements changed (this module's own): `structure VcpuCore` (+ `vcap`), `JAtZV3.toVm` (+ `hVC`), `vmState_iff`
(`VCappedM` on the `JAtZV3` side). `VcpuCore.ofBS` / `ofB` / `ofTK` keep their statements (slots kept).

Gen 42b35 (the Architect's ruling (A1) on mmuAD Finding A): `VcpuCore` gains the field **`tcap : TCappedM V Z.th
(L.mem s)`** (a bound VCPU's TCB has a `Thread` cap in a slot; mirrors `vcap`), so the TCB of a bound VCPU lies off
the region of a childless untyped. New: `TCappedM`, `TCappedM.of_caps` / `of_update` / `of_chains`. Statements
changed (this module's own): `structure VcpuCore` (+ `tcap`), `JAtZV3.toVm` (+ `hTC`), `vmState_iff` (`TCappedM` on
the `JAtZV3` side; `VtxFrX` on the `VmState` side). `VcpuCore.ofBS` keeps its statement.
Ruling on Finding B: **`EptCapX`** (def body) loses its frame clause (`X ≠ ∅` for an EPT-mapped frame cap), as
P3/JExtV2's `VtxCap2`; readers here: `vtxCap2_split`, `eptCapX_univ` (case removed), `JExtEpt.of_jext` (its `vtop`
frame half from `JExt.nat` directly), **`VmState.toV3`** (+ `hF : VtxFrX X`, the clause `JAtZV3`'s `JExtV` still
asks, P3/JExtV2's `jExtV_iff_v2`).

Gen 42b42 (the Architect's ruling (B)): `VcpuCapV`, `EptCapX`, `vtxCap2_split`, `eptCapX_univ`, `JExtVcpu`,
`JExtV2.vcpu`, `JExtVcpu.toV2u` moved to P3/JAtZV3 (for `VmBase`), `JAtZB.oobjV` / `JAtZB.kVv` to P3/JAtZBSched /
P3/JAtZBSched2 (`JAtZV.oobj_v` / `JAtZV.kV` their corollaries); `VcpuCore.ofBS`'s proof is P3/JAtZV3's
`VmBase.ofBS` plus the four other fields. No statement changed.

Gen 42b51 (the Architect's ruling item 0, option (b)): **`VcpuCore` loses its field `noIoTcb : NoIoTcb`** (no TCB slot
holds an owned IO-port cap). It is false after the deletion loop's `cap_swap_for_delete` (a deleted thread's CTable
slot receives a CNode's slot-0 cap, possibly an owned `IoPort`), also at a preempted kernel exit (gen 42b50's
finding), and no reader of `VcpuCore` consumes it: every use was its own preservation; the only consumer of `NoIoTcb`,
P3/JExtV2's `JExtV2.toTcb`, is used by P3/VirtJExtV2Del / VirtJExtV2Cap, which take it as their own [J] premise and
never read a `VcpuCore`. Statements changed (this module's own): `structure VcpuCore` (− `noIoTcb`), `JAtZV3.toVm`
(− `hN`), `vmState_iff` (`NoIoTcb` off the `JAtZV3` side).

No named premise in this module (the bridge's `RngOne` / `IoOwnV` are hypotheses of the bridge theorems).
No JAtZV4 / V5 shell. gen 42b1 changed this module's own statements (VcpuCore / VmState lose `X`; the bridges take
`JExtEpt X`); no statement outside mmuAD 42a–42b0 changed.
-/
import Fl4Proofs.P3.JAtZV3
import Fl4Proofs.P3.JExtV2Bind
import Fl4Proofs.P3.VirtRngOne
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

/-! ## The split of `JExtV2 V X` (architect, 42b1): `JExtVcpu V` ⟂ `JExtEpt X` -/

/-- **A mapped `Ept` slot cap's guest address is below `2^47`, and so is an EPT-mapped frame cap's** (gen 42b12, the
Architect's goal-4 fact (a), a field of `JExtEpt`; gen 42b15, the Architect's decision: extended in place to
EPT-mapped frame caps, the second conjunct). FL4 writes a mapped `Ept` cap only in the table map (`vaddr: gpa` after
the `gpa < LIMIT` test, ept.rs l. 290-310, `LIMIT = 2^47`) and the pool assign (`vaddr: 0`, vspace.rs l. 1246); a
`Frame { mapped: true, is_ept: true }` cap only in `ept::map_frame` (`vaddr: gpa` after the `gpa >= LIMIT` test,
ept.rs l. 134, l. 173-184; unmap writes `vaddr: 0`); `derive_cap` copies both verbatim (objects.rs l. 219-224), and
Copy / Mint / DeriveSubframe only produce unmapped frames. -/
def EptVTop (th : TypedHeap) (m : U64 → U64) : Prop :=
  (∀ y, IsSlot th y → ∀ p l a v, capV m y = .Ept p l true a v → v.val < 2 ^ 47) ∧
  (∀ y, IsSlot th y → ∀ p sz r d a v, capV m y = .Frame p sz r d true true a v → v.val < 2 ^ 47)

/-- **A mapped `Ept` slot cap's ASID is nonzero** (gen 42b13, the Architect's `hz0` decision (i), a field of
`JExtEpt`): FL4 writes a mapped `Ept` cap only in the pool assign (`asid = base + i` with `base + i ≠ 0`, the
free-entry search of vspace.rs l. 1238) and the table map (the asid of the mapped root cap `extra[0]`, ept.rs
l. 290-310); `derive_cap` copies it verbatim (objects.rs l. 219-224). -/
def EptANz (th : TypedHeap) (m : U64 → U64) : Prop :=
  ∀ y, IsSlot th y → ∀ p l a v, capV m y = .Ept p l true a v → a ≠ 0#u64

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st]

/-- **The EPT half of `JExtV2`** (`EptCore`'s field): `Ept` slot caps point into `X`, mapped ones' guest address and
ASID bounds. No `V`. -/
structure JExtEpt (X : Set U64) (th : TypedHeap) (s : S) : Prop where
  cap : ∀ y, IsSlot th y → EptCapX X (capV (L.mem s) y)
  vtop : EptVTop th (L.mem s)
  anz : EptANz th (L.mem s)

variable {V X : Set U64} {th : TypedHeap} {s s' : S}

/-- **`JExtV2 V X` with `EptVTop` ↔ `JExtVcpu V ∧ JExtEpt X`** (for the old bridges `JAtZV3.toVm` / `VmState.toV3`;
gen 42b12: `JExtEpt` carries `EptVTop`, which `JExtV2` does not). -/
theorem jextV2_iff : JExtV2 (L := L) V X th s ∧ EptVTop th (L.mem s) ∧ EptANz th (L.mem s) ↔
    JExtVcpu (L := L) V th s ∧ JExtEpt (L := L) X th s :=
  ⟨fun ⟨E, hv, hz⟩ => ⟨E.vcpu, ⟨fun y hy => (vtxCap2_split.1 (E.cap y hy)).2, hv, hz⟩⟩,
    fun ⟨E, F⟩ => ⟨⟨fun y hy => vtxCap2_split.2 ⟨E.cap y hy, F.cap y hy⟩, E.bnd, E.back, E.nz⟩, F.vtop, F.anz⟩⟩

/-- `JExtEpt` with the slot caps unchanged. -/
theorem JExtEpt.of_eq (F : JExtEpt (L := L) X th s)
    (hc : ∀ y, IsSlot th y → capV (L.mem s') y = capV (L.mem s) y) : JExtEpt (L := L) X th s' :=
  ⟨fun y hy => by rw [hc y hy]; exact F.cap y hy, ⟨fun y hy p l a v h => F.vtop.1 y hy p l a v (by rw [← hc y hy]; exact h),
    fun y hy p sz r d a v h => F.vtop.2 y hy p sz r d a v (by rw [← hc y hy]; exact h)⟩,
    fun y hy p l a v h => F.anz y hy p l a v (by rw [← hc y hy]; exact h)⟩

/-- No slot holds an `Ept` cap or an EPT-mapped frame cap at a native state (`JExt`). -/
theorem JExtEpt.of_jext (E : JExt (L := L) th s) : JExtEpt (L := L) ∅ th s :=
  ⟨fun y hy => (vtxCap2_split.1 ((JExtV2.of_jext E).cap y hy)).2, ⟨fun y hy p l a v hc => by
    have h := (vtxCap2_split.1 ((JExtV2.of_jext E).cap y hy)).2
    rw [hc] at h
    exact (show p ∈ (∅ : Set U64) from h).elim, fun y hy p sz r d a v hc => by
    have h := E.nat y hy
    rw [hc] at h
    exact (h ⟨rfl, rfl⟩).elim⟩, fun y hy p l a v hc => by
    have h := (vtxCap2_split.1 ((JExtV2.of_jext E).cap y hy)).2
    rw [hc] at h
    exact (show p ∈ (∅ : Set U64) from h).elim⟩

end

/-- **A bound VCPU's TCB has a `Thread` cap in a slot** (gen 42b35, the Architect's ruling (A1), `VcpuCore.tcap`;
mirrors `VirtVCapped.VCappedM`): for every VCPU of `V` whose TCB word is nonzero, some slot of the typed heap holds
`Thread` of that word. FL4: the bind (VCPUSetTCB) holds the TCB's cap, copies keep a cap, and the deletion of the
last `Thread` cap runs `tcb_finalise` → `vcpu::detach` (objects.rs l. 361, vcpu.rs l. 723-736), which zeroes both
words. -/
def TCappedM (V : Set U64) (th : TypedHeap) (mem : U64 → U64) : Prop :=
  ∀ v ∈ V, mem (vTcbA v) ≠ 0#u64 → ∃ y, IsSlot th y ∧ capV mem y = .Thread (mem (vTcbA v))

/-- **`TCappedM`'s generic obligation**: the TCB words of the VCPUs kept (or zero after), every old `Thread` slot cap
kept by some slot. -/
theorem TCappedM.of_caps {V V' : Set U64} {th th' : TypedHeap} {m m' : U64 → U64} (h : TCappedM V th m)
    (hw : ∀ v ∈ V', m' (vTcbA v) ≠ 0#u64 → v ∈ V ∧ m' (vTcbA v) = m (vTcbA v))
    (hk : ∀ y, IsSlot th y → ∀ t, capV m y = .Thread t → ∃ y', IsSlot th' y' ∧ capV m' y' = .Thread t) :
    TCappedM V' th' m' := fun v hv hn => by
  obtain ⟨hv0, e⟩ := hw v hv hn
  rw [e] at hn ⊢
  obtain ⟨y, hy, hc⟩ := h v hv0 hn
  exact hk y hy _ hc

/-- **An in-place cap update** of slot `x` whose old cap is no `Thread` cap, the VCPUs' TCB words kept. -/
theorem TCappedM.of_update {V : Set U64} {th : TypedHeap} {m m' : U64 → U64} {x : U64} (h : TCappedM V th m)
    (hw : ∀ v ∈ V, m' (vTcbA v) = m (vTcbA v))
    (hx : ∀ t, capV m x ≠ .Thread t) (hk : ∀ y, IsSlot th y → y ≠ x → capV m' y = capV m y) :
    TCappedM V th m' :=
  TCappedM.of_caps h (fun v hv _ => ⟨hv, hw v hv⟩) fun y hy t hc => by
    have hyx : y ≠ x := by rintro rfl; exact hx t hc
    exact ⟨y, hy, (hk y hy hyx).trans hc⟩

/-- **`TCappedM` across an MDB step keeping every non-untyped MDB cap** (the retype's `RetExp.keep`). -/
theorem TCappedM.of_chains {V V' : Set U64} {th th' : TypedHeap} {m m' : U64 → U64} {G G' : MdbGhost}
    (hM : MdbLinks th m G) (hM' : MdbLinks th' m' G') (h : TCappedM V th m)
    (hw : ∀ v ∈ V', m' (vTcbA v) ≠ 0#u64 → v ∈ V ∧ m' (vTcbA v) = m (vTcbA v))
    (hk : ∀ y ∈ G.chains.flatten, isUt (capV m y) = false → y ∈ G'.chains.flatten ∧ capV m' y = capV m y) :
    TCappedM V' th' m' :=
  TCappedM.of_caps h hw fun y hy t hc => by
    obtain ⟨hy', e⟩ := hk y ((hM.members y).2 ⟨hy, capV m y, capAt_capV m y, by rw [hc]; exact fun h => by cases h⟩)
      (by rw [hc]; rfl)
    exact ⟨y, ((hM'.members y).1 hy').1, e.trans hc⟩

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)

/-- **The VCPU facts of the VM epoch, one flat record** (module docstring). -/
structure VcpuCore (V : Set U64) (Z : XSets) (H : P1.Heap) (s : S) (σ : Fl4Spec.State Unit) : Prop where
  extv : JExtVcpu (L := L) V Z.th s
  vo : VOnly V σ
  vr : VRel V σ (L.mem s)
  rngOne : VirtRngOne.RngOne (L.mem s) Z.G
  rvm : RunVmB (L := L) Z.th s
  vm : JVm (L := L) V H s σ
  vl : VList st V Z.th s
  vb : VBind V σ (L.mem s)
  vcap : VirtVCapped.VCappedM V Z.th (L.mem s)
  tcap : TCappedM V Z.th (L.mem s)

/-- **The VM-epoch state: the native base without `JExt`, and the VCPU record** (module docstring). -/
abbrev VmState (V : Set U64) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs Ac : Set U64)
    (Lst : U64 → List U64) (D : Set U64) (s : S) (a : A) (σ : Fl4Spec.State Unit) : Prop :=
  JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ ∧ VcpuCore (L := L) V Z H s σ

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64}

/-! ## The bridge -/

/-- **`JAtZV3` with `RngOne` is a `VmState`** (module docstring; `X` goes to `JExtEpt`). -/
theorem JAtZV3.toVm (J : JAtZV3 (L := L) arI V X AR Z H Cs Ac Lst D s a σ)
    (hR : VirtRngOne.RngOne (L.mem s) Z.G) (hVC : VirtVCapped.VCappedM V Z.th (L.mem s))
    (hTC : TCappedM V Z.th (L.mem s)) :
    VmState (L := L) arI V AR Z H Cs Ac Lst D s a σ :=
  ⟨J.z2.zv.base, J.z2.zv.extv.toV2.vcpu, J.vo, J.vr, hR, J.z2.zv.rvm, J.z2.zv.vm, J.z2.zv.vl,
    J.z2.vb, hVC, hTC⟩

/-- The EPT half of `JAtZV3`'s cap typing (gen 42b12: with `EptVTop`, which `JAtZV3` does not carry). -/
theorem JAtZV3.eptExt (J : JAtZV3 (L := L) arI V X AR Z H Cs Ac Lst D s a σ) (hv : EptVTop Z.th (L.mem s))
    (hz : EptANz Z.th (L.mem s)) : JExtEpt (L := L) X Z.th s :=
  (jextV2_iff.1 ⟨J.z2.zv.extv.toV2, hv, hz⟩).2

/-- **A `VmState` with the EPT cap typing `JExtEpt X` and every IO-port owner word 0 or listed is a `JAtZV3`**
(module docstring). -/
theorem VmState.toV3 (J : VmState (L := L) arI V AR Z H Cs Ac Lst D s a σ) (hX : JExtEpt (L := L) X Z.th s)
    (hI : IoOwnV V Z.th (L.mem s)) (hF : VtxFrX X Z.th (L.mem s)) :
    JAtZV3 (L := L) arI V X AR Z H Cs Ac Lst D s a σ :=
  ⟨⟨⟨J.1, jExtV_iff_v2.2 ⟨(jextV2_iff.2 ⟨J.2.extv, hX⟩).1, hI, hF⟩, J.2.rvm, J.2.vm, J.2.vl⟩, J.2.vb⟩, J.2.vo, J.2.vr⟩

/-- **The bridge both ways.** -/
theorem vmState_iff :
    (JAtZV3 (L := L) arI V X AR Z H Cs Ac Lst D s a σ ∧ VirtRngOne.RngOne (L.mem s) Z.G ∧
        EptVTop Z.th (L.mem s) ∧ EptANz Z.th (L.mem s) ∧ VirtVCapped.VCappedM V Z.th (L.mem s) ∧
        TCappedM V Z.th (L.mem s)) ↔
      (VmState (L := L) arI V AR Z H Cs Ac Lst D s a σ ∧ JExtEpt (L := L) X Z.th s ∧ IoOwnV V Z.th (L.mem s) ∧
        VtxFrX X Z.th (L.mem s)) :=
  ⟨fun ⟨J, hR, hv, hz, hVC, hTC⟩ => ⟨J.toVm hR hVC hTC, J.eptExt hv hz, (jExtV_iff_v2.1 J.z2.zv.extv).2⟩,
    fun ⟨J, hX, hI, hF⟩ => ⟨J.toV3 hX hI hF, J.2.rngOne, hX.vtop, hX.anz, J.2.vcap, J.2.tcap⟩⟩

/-- `VcpuOneChain` at a `VmState` (`vcpuOneChain_of_rngOne`). -/
theorem VmState.oneChain (J : VmState (L := L) arI V AR Z H Cs Ac Lst D s a σ) :
    VirtVChunkIns.VcpuOneChain Z.G (L.mem s) := by
  obtain ⟨-, ⟨-, -, hM, -, -⟩, -⟩ := J.1.xtop.rel
  exact VirtRngOne.vcpuOneChain_of_rngOne hM.tree.nodup J.2.rngOne

/-- **`VcpuChunked` at a `VmState`** (the contract's `chunked`, from `rngOne` and the base's `MdbInv`). -/
theorem VmState.chunked (J : VmState (L := L) arI V AR Z H Cs Ac Lst D s a σ) :
    VirtVChunk.VcpuChunked Z.G (L.mem s) := by
  obtain ⟨-, ⟨-, -, hM, -, hI⟩, -⟩ := J.1.xtop.rel
  exact VirtRngOne.vcpuChunked_of_rngOne hM hI J.2.rngOne

/-! ## Frames -/

section
open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched

end

section
open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

set_option maxHeartbeats 4000000 in
/-- **`VcpuCore` across a native step that may change the spec heap** (module docstring; the arguments of
`JAtZV.ofBS`, `JAtZV2.ofBS`, `JAtZV3.ofBS`; gen 42b42: P3/JAtZV3's `VmBase.ofBS` and the four other fields; gen 42b46:
the slots kept and the writes' VCPU apartness for `hO`, the end at any `Z.mv Z.G V'` — `VmBase.ofBSS`; `VcpuCore.ofBS`
its corollary). -/
theorem VcpuCore.ofBSS (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A} {σ' : Fl4Spec.State Unit} {V' : XVs}
    (B' : JAtZB (L := L) arI AR (Z.mv Z.G V') H Cs Ac' Lst' D' s' a' σ') {W : U64 → Prop} (hw : P1.WritesIn st s s' W)
    (hSS : SlotsSame Z.th (L.mem s) (L.mem s'))
    (nV : ∀ u ∈ V, ∀ b, W b → b.val < u.val ∨ u.val + 32768 ≤ b.val) (hh : ∀ b, W b → b ≠ P1.vHeadA st s)
    (hv : VKeep (L := L) Z.th s s')
    (hvk : ∀ u ∈ V, σ'.kheap u.bv = σ.kheap u.bv)
    (hsz : ∀ o ko', σ'.kheap o = some ko' → ∃ ko, σ.kheap o = some ko ∧ Fl4Spec.objBits ko' = Fl4Spec.objBits ko)
    (hrv : ∀ o x', σ'.kheap o = some (.tcb x') → x'.tcbState = .runningVM →
      ∃ x, σ.kheap o = some (.tcb x) ∧ x.tcbState = .runningVM)
    (hnv : ∀ p (vs : Fl4Spec.VcpuState), σ'.kheap p = some (.archObj (.vcpu vs)) →
      σ.kheap p = some (.archObj (.vcpu vs))) :
    VcpuCore (L := L) V (Z.mv Z.G V') H s' σ' := by
  have J' := VmBase.ofBSS ⟨B, C.extv, C.rvm, C.vm, C.vl, C.vb, C.vo, C.vr⟩ B' hw hSS nV hh hv hvk hsz hrv hnv
  have kV := B.kVn C.vm hw nV
  obtain ⟨-, ⟨-, -, hM, -, -⟩, -⟩ := B.xtop.rel
  have hsl : ∀ x ∈ Z.G.chains.flatten, IsSlot Z.th x := fun x h => ((hM.members x).1 h).1
  exact ⟨J'.extv, J'.vo, J'.vr,
    VirtRngOne.rngOne_congr C.rngOne fun z hz _ => by rw [hSS.capV (hsl z hz)]; exact NoA.refl _,
    J'.rvm, J'.vm, J'.vl, J'.vb, fun v hv => by
      obtain ⟨y, hy, hc⟩ := C.vcap v hv
      exact ⟨y, hy, (hSS.capV hy).trans hc⟩,
    C.tcap.of_caps (fun v hv _ => ⟨hv, kV v hv⟩) fun y hy _ hc => ⟨y, hy, (hSS.capV hy).trans hc⟩⟩

set_option maxHeartbeats 4000000 in
/-- **`VcpuCore` across a native step that may change the spec heap** (module docstring; the arguments of
`JAtZV.ofBS`, `JAtZV2.ofBS`, `JAtZV3.ofBS`; gen 42b42: P3/JAtZV3's `VmBase.ofBS` and the four other fields). -/
theorem VcpuCore.ofBS (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (B' : JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' s' a' σ') {W : U64 → Prop} (hw : P1.WritesIn st s s' W)
    (hO : ∀ b, W b → OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ b) (hh : ∀ b, W b → b ≠ P1.vHeadA st s)
    (hv : VKeep (L := L) Z.th s s')
    (hvk : ∀ u ∈ V, σ'.kheap u.bv = σ.kheap u.bv)
    (hsz : ∀ o ko', σ'.kheap o = some ko' → ∃ ko, σ.kheap o = some ko ∧ Fl4Spec.objBits ko' = Fl4Spec.objBits ko)
    (hrv : ∀ o x', σ'.kheap o = some (.tcb x') → x'.tcbState = .runningVM →
      ∃ x, σ.kheap o = some (.tcb x) ∧ x.tcbState = .runningVM)
    (hnv : ∀ p (vs : Fl4Spec.VcpuState), σ'.kheap p = some (.archObj (.vcpu vs)) →
      σ.kheap p = some (.archObj (.vcpu vs))) :
    VcpuCore (L := L) V Z H s' σ' :=
  C.ofBSS (V' := Z.vs) B B' hw (B.xtop.slotsSame_of hw hO) (fun u hu b hb => B.oobjV C.vm hu (hO b hb)) hh hv hvk hsz
    hrv hnv

/-- **`VcpuCore` across a native step keeping the spec heap.** -/
theorem VcpuCore.ofB (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (B' : JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' s' a' σ') {W : U64 → Prop} (hw : P1.WritesIn st s s' W)
    (hO : ∀ b, W b → OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ b) (hh : ∀ b, W b → b ≠ P1.vHeadA st s)
    (hv : VKeep (L := L) Z.th s s') (hke : σ'.kheap = σ.kheap) :
    VcpuCore (L := L) V Z H s' σ' :=
  C.ofBS B B' hw hO hh hv (fun u _ => by rw [hke]) (fun o ko' ho => ⟨ko', by rw [← hke]; exact ho, rfl⟩)
    (fun o x' ho hx => ⟨x', by rw [← hke]; exact ho, hx⟩) (fun p vs hp => by rw [← hke]; exact hp)

/-- **`VcpuCore` across an SC-code step** (`TFoot` writes, `ScTKw`; as `JAtZV2.ofTK` / `JAtZV3.ofTK`). -/
theorem VcpuCore.ofTK (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (B' : JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' s' a' σ')
    (hw : P1.WritesIn st s s' (Sched.TFoot st Z.T Z.N Z.C Z.c s σ)) (hK : Sched.ScTKw (fun _ => False) σ σ') :
    VcpuCore (L := L) V Z H s' σ' := by
  have hS := B.xtop.fin.1.1.1
  obtain ⟨h1, h2, h3⟩ := zv_tk hK
  exact C.ofBS B B' hw (fun b hb => Sched.tfoot_oobj hS hb) (fun b hb => B.tfoot_nh hb) (VKeep.of_tfoot hS B.thT hw)
    (fun u hu => by obtain ⟨y, hy⟩ := C.vm.spec u hu; exact h1 _ _ hy) h2 h3 (zv_tk_v hK)

/-- `VmState` across a native step that may change the spec heap (`VcpuCore.ofBS`). -/
theorem VmState.ofBS (J : VmState (L := L) arI V AR Z H Cs Ac Lst D s a σ)
    {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (B' : JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' s' a' σ') {W : U64 → Prop} (hw : P1.WritesIn st s s' W)
    (hO : ∀ b, W b → OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ b) (hh : ∀ b, W b → b ≠ P1.vHeadA st s)
    (hv : VKeep (L := L) Z.th s s')
    (hvk : ∀ u ∈ V, σ'.kheap u.bv = σ.kheap u.bv)
    (hsz : ∀ o ko', σ'.kheap o = some ko' → ∃ ko, σ.kheap o = some ko ∧ Fl4Spec.objBits ko' = Fl4Spec.objBits ko)
    (hrv : ∀ o x', σ'.kheap o = some (.tcb x') → x'.tcbState = .runningVM →
      ∃ x, σ.kheap o = some (.tcb x) ∧ x.tcbState = .runningVM)
    (hnv : ∀ p (vs : Fl4Spec.VcpuState), σ'.kheap p = some (.archObj (.vcpu vs)) →
      σ.kheap p = some (.archObj (.vcpu vs))) :
    VmState (L := L) arI V AR Z H Cs Ac' Lst' D' s' a' σ' :=
  ⟨B', J.2.ofBS J.1 B' hw hO hh hv hvk hsz hrv hnv⟩

/-- `VmState` across a native step keeping the spec heap (`VcpuCore.ofB`). -/
theorem VmState.ofB (J : VmState (L := L) arI V AR Z H Cs Ac Lst D s a σ)
    {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (B' : JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' s' a' σ') {W : U64 → Prop} (hw : P1.WritesIn st s s' W)
    (hO : ∀ b, W b → OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ b) (hh : ∀ b, W b → b ≠ P1.vHeadA st s)
    (hv : VKeep (L := L) Z.th s s') (hke : σ'.kheap = σ.kheap) :
    VmState (L := L) arI V AR Z H Cs Ac' Lst' D' s' a' σ' :=
  ⟨B', J.2.ofB J.1 B' hw hO hh hv hke⟩

/-- `VmState` across an SC-code step (`VcpuCore.ofTK`). -/
theorem VmState.ofTK (J : VmState (L := L) arI V AR Z H Cs Ac Lst D s a σ)
    {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (B' : JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' s' a' σ')
    (hw : P1.WritesIn st s s' (Sched.TFoot st Z.T Z.N Z.C Z.c s σ)) (hK : Sched.ScTKw (fun _ => False) σ σ') :
    VmState (L := L) arI V AR Z H Cs Ac' Lst' D' s' a' σ' :=
  ⟨B', J.2.ofTK J.1 B' hw hK⟩

/-- `VmState` with another arch state relating to the same CR3 (`JAtZB.archV`). -/
theorem VmState.archV (J : VmState (L := L) arI V AR Z H Cs Ac Lst D s a σ) {a' : A}
    (hAR : AR a' σ.archState.x64CurrentCr3) : VmState (L := L) arI V AR Z H Cs Ac Lst D s a' σ :=
  ⟨J.1.archV hAR, J.2⟩

end

end

end

end Fl4Proofs.P3
