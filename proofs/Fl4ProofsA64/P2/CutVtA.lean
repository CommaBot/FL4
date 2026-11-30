/-
# P2 (AArch64 integration): **the VM-timer and VM-entry-ready paths at the integration's premises** (`CutVtA`)

P2-A64X gen 10 (the Architect's CutVtA plan). P2-A64VT's `vt_localPathG` (`P2/VtLP.lean`) and `vre_localPathG`
(`P2/VreLP.lean`) are stated for `ownV` directly (no cut), with VT-specific premises. Here they are restated over what
the A64 top already carries:

* **`E2E.LocalPath.restrict`**: a local path with its entry states narrowed to `Q ⊆ Pre` (`Q` kept by aligned user
  writes); same body, sets and obligations.
* **`vfar_ntfnA`** (x86_64 `vfar_ntfn`, `P2/E2EVHeap.lean`): a notification's `TAIL_STATE` is `VFar`, from P1's `BXI`.
* **`VtEntB`** (gen 11): `VBase` + `hub` [P] + `aff` [J] (S1a) + `tbP` [J] (S1a, the ASID pools' words the entry's
  table names); **`VtEntB.toA h`** derives the rest of `VtEntA` at `h : LayVb`:
  - `ntw` (**`LayVb.ntw`**: `LayP.region_ntfn` at the typing state, `i.Nt = i.H.ntfns`);
  - `sl` (**`LayVb.sl`**: S1b's `stLay_Ub` at the typing state, same kernel base `VBase.kb`; this core's node by
    `VBase.nodeReg`);
  - `ly` (**`LayVb.ly`**: S1b's `lowW_of_P1` / `asidTab_of_P1` / `ubLow` / `ubTab` / `tslots_of_P1` at the typing
    state, `ntw`, the pools' half by `tbP`);
  - `iqV` (the IRQ's state word, `ksb + 224 + 8 irq`, is in no VCPU) from P1's VCPU typing at the layout's typing
    state (`VcTy.ks`; `VcOK.fit`), with `VxLay.vA` and `IrqLayC.iq`'s alignment (`vlj_down`);
  - `nfar` from the entry's `BXI` (`vfar_ntfnA`; the bound notification is in `Nt`, `XInv`'s `bnd`) and `Nt` typed
    in the heap.
* **`LayVb`** [J] (S1a; named `LayVt` in gens 10–11, gen 12 folded with `E2EFl4VXS`'s gen-7 `LayVb'` under this
  name, so the whole `vq` slot asks one layout premise): the bridge layout of a typing state whose heap is the index
  heap `i.H` (so `Nt = H.ntfns` types P1's notifications in `i.H`; gen 11: also `i.Sg = i.H.frame`, as `LayIxb`);
  **`LayVb.facts`**: `VxLay`, `LayIxb`,
  `hNt`, `VcTy.ks`, `VcOK.fit`.
* (gen 11) **`LayVb.wrB`** / **`LayVb.wrT`**: `VBase` / `VtEntB` survive an aligned user write (the word is a `UsrW`
  word by `LayIxb.usrW`; S1b's `bxi_wrU`, `usr_node`, `usr_tcb`, `usr_scCore`), so `hEU` is discharged.
* **`VtPremVB`** / **`vt_localPathX`**: `vt_localPathG` with `hLay` / `hNt` from `LayVb`, `hEU` by `LayVb.wrT`,
  **`hlk`** from **`rd : LkKernelReadsA`** [P] (`kd_of_kernelReads_Ub` at `LayVb`'s `LayIxb`), `MasksWr` the top's,
  entry states `VtEntB`;
  **`VrePremVB`** / **`vre_localPathX`**: `vre_localPathG` likewise (`hLay` from `LayVb`, `hEU` by `LayVb.wrB`,
  `hlk` from `rd`), entry states narrowed to `VBase` (`ntw` by `LayVb.ntw`).

**gen 14** (the Architect's ruling of 04:17Z / 04:32Z): **`EpochA`** [J] (S1a), the epoch contract (`BootVb`'s
body, the typing state linked to the epoch's memory; `ScAff` from `EntryInvA.bxi`, the ASID table off the VCPUs by
**`EpochA.tabV`**); **`TbPA`**; `VtEntB` restated in place as `VBase` + `hub` (no `aff` / `tbP`); **`VtEntB.epoch`**
(`aff` / `tbP` at a `VtEntB` state with `GateEpA … EpochA`), **`VtEntB.toA'`** (gen 11's `toA` with `aff` / `tbP`
passed), `VtEntB.toA` (through `epoch`), **`LayVb.wrA`** (`VtEntA` across a user write, `hEU`), `LayVb.wrT` for the
narrowed `VtEntB`; `VtPremVB.hmA` at `VtEntA` states; `vt_localPathX`'s entry set `VtEntB ∧ GateEpA … EpochA K`.

Premises of `vt_localPathX` (no [W]): `hm` [P] (`MasksWr`, the top's), `hA`, `RegionOKV` / `UserOKV` (the map
instance's `ROK`); `VtPremVB`: `lv : LayVb` [J] (S1a), `hmA` [J], `rd` [P] (`LkKernelReadsA`); entry states
`VtEntB`: `VBase`'s, `hub` [P] (PR #134) (gen 14: `aff` / `tbP` from `GateEpA … EpochA`, the execution's). Discharged: `iqV`, `nfar`, `hLay`, `hNt`,
`hlk` (gen 10); `ntw`, `sl`, `ly` (but its pools' half, `tbP`), `hEU` (gen 11). `vre_localPathX`: `lv` [J], `rd` [P];
entry states `VBase`.
-/
import Fl4ProofsA64.P2.VtLP
import Fl4ProofsA64.P2.E2EFl4VX
import Fl4ProofsA64.P2.KernDetA
import Fl4ProofsA64.P2.S1bIrq
import Fl4ProofsA64.P2.VcpuLayJ
open Aeneas Aeneas.Std Result

set_option autoImplicit false

/-! ## Narrowing a local path's entry states -/

namespace Fl4ProofsA64.P2.E2E
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl
open Fl4Proofs.P2.Serial (Owner ClsOwner)

variable {own : (U64 → U64) → U64 → Owner U64 U64} {cls : U64 → U64 → U64}
  {ko : U64 → ClsOwner U64} {User : U64 → Prop}

/-- **`P` with its entry states narrowed to `Q`** (module docstring). -/
def LocalPath.restrict (P : LocalPath own cls ko User) (Q : P.S → Prop) (hQ : ∀ s, Q s → P.Pre s)
    (hQu : ∀ s b v, Q s → User b → Aligned b → Q (P.L.wr s b v)) : LocalPath own cls ko User where
  S := P.S
  A := P.A
  X := P.X
  st := P.st
  L := P.L
  ar := P.ar
  F := P.F
  p := P.p
  Acc := P.Acc
  Locks := P.Locks
  Pre := Q
  RS := P.RS
  WS := P.WS
  DS := P.DS
  isProg st' hn s hs a := P.isProg st' hn s (let ⟨s0, h0, hA⟩ := hs; ⟨s0, hQ s0 h0, hA⟩) a
  obl := by
    letI := P.L
    exact
      { acc := fun s a r h => P.obl.acc s a r (hQ s h)
        dec_alt := fun s a r h => P.obl.dec_alt s a r (hQ s h)
        read_own := fun s x h => P.obl.read_own s x (hQ s h)
        write_own := fun s x h => P.obl.write_own s x (hQ s h)
        aligned := fun s x h => P.obl.aligned s x (hQ s h)
        move := fun s a r h => P.obl.move s a r (hQ s h) }
  side := by
    letI := P.L
    exact
      { read_aligned := fun s s' a r h => P.side.read_aligned s s' a r (hQ s h)
        rs_aligned := fun s x h => P.side.rs_aligned s x (hQ s h)
        ko_aligned := P.side.ko_aligned
        user_free := fun s b v h hb ha => ⟨hQu s b v h hb ha, (P.side.user_free s b v (hQ s h) hb ha).2⟩ }
  once s s' a r h := P.once s s' a r (hQ s h)
  total := P.total
  masks := P.masks

end Fl4ProofsA64.P2.E2E

/-! ## `iqV` and `nfar` -/

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P1.W7.R.ST (VcW)
open Fl4ProofsA64.P2.OwnMap (KLayout region fld)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV InVcpu)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {irq : U64} {s : S}

/-- **A notification's `TAIL_STATE` is `VFar`** (x86_64 `vfar_ntfn`): outside the TCBs and nodes (`EpsWit`'s
placement), apart from the SCs (`ObjsOK.ntOSc`). -/
theorem vfar_ntfnA (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) {n : U64} (hn : n ∈ Nt)
    (hnH : H n = some .ntfn) :
    VFar st T Cs Scs Z s (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) := by
  obtain ⟨⟨Q, R, hq⟩, -, hX, -, -⟩ := hI
  obtain ⟨E, EQ, w1, -, -, -, -, ty⟩ := hq.eps
  have hE : n ∈ E := (ty.2.2.1 n).2 (Or.inr hnH)
  obtain ⟨hP, hON, -⟩ := w1 n hE
  have hO := hX.1
  obtain ⟨hal, hfit⟩ := hO.ntP n hn
  have e8 : layout.ntfn.TAIL_STATE.val = 8 := by simp [layout.ntfn.TAIL_STATE]
  have hb : (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE).val = n.val + 8 := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, e8]; omega
  have p12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  refine ⟨⟨?_, fun t ht => ?_, fun c hc => ?_⟩, fun c hc hin => ?_⟩
  · show (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE).val % 8 = 0
    rw [hb]; omega
  · rw [hb, p12]
    rcases hP.disj t ht with h | h
    · rw [p12] at h; exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · rw [hb]
    rcases hON.1 c hc with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · have h := hO.ntOSc n hn c hc
    unfold InSC at hin
    rw [hb] at hin
    omega

variable (st) in
/-- **The ASID pools' words the entry's table names** (`IrqLayC.tab` / `tabU`'s second halves): aligned, in region
`.none`, no user words. Gen 11–13's `VtEntB.tbP` [J]; gen 14: derived at the VM-timer entry from the epoch contract
(`VtEntB.epoch`). -/
def TbPA (K : KLayoutV) (s : S) : Prop :=
  ∀ hi : U64, hi.val < 128 → ∀ lo : U64, lo.val < 512 → L.mem s (atAF (L.ksb s) hi) ≠ 0#u64 →
    (Aligned (peAF (L.mem s (atAF (L.ksb s) hi)) lo) ∧
      region K.toKLayout (peAF (L.mem s (atAF (L.ksb s) hi)) lo) = .none) ∧
      peAF (L.mem s (atAF (L.ksb s) hi)) lo ∉ K.user

variable (st) in
/-- **The VM-timer entry facts a start asserts** (gen 11: `VtEntA` less every fact `LayVb` gives; gen 14, the
Architect's ruling of 04:17Z item (b): restated in place without `aff` and `tbP`, which the VM-timer path's entry set
now takes from the epoch, `GateEpA … EpochA`, by `VtEntB.epoch`): `VBase` and `hub` [P]. -/
structure VtEntB (K : KLayoutV) (T Cs Ω : Set U64) (H : Heap) (Sg Rp Scs Nt : Set U64) (Z : U64 → Nat)
    (Ac : Set U64) (irq : U64) (s : S) : Prop extends VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s where
  /-- [P] the current thread has no bound VCPU (FL4 PR #134; `VtEntA.hub`). -/
  hub : CurUnbound K.vcpuOf (L.curW s)

/-- `VtEntA` gives `VtEntB`. -/
theorem VtEntA.toB (E : VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s) :
    VtEntB st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s :=
  ⟨E.toVBase, E.hub⟩

/-- `VtEntA` gives `TbPA` (`IrqLayC.tab` / `tabU`). -/
theorem VtEntA.tbP (E : VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s) : TbPA st K s :=
  fun hi hhi lo hlo h0 => ⟨(E.ly.tab hi hhi).2 lo hlo h0, (E.ly.tabU hi hhi).2 lo hlo h0⟩

end

end Fl4ProofsA64.P2.PathObl

/-! ## The premise records and the corollaries -/

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P1.W7.R.ST (VcW)
open Fl4ProofsA64.P2.S1b (LayIxb UbA EntryInvA PlaceA layoutVA vxLay_Ub LkKernelReadsA kd_of_kernelReads_Ub)
open Fl4ProofsA64.P2.OwnMap (fld oAFFINITY)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV vmapV)

noncomputable section

/-- The VM-timer interrupt: the `ARMVCPURun` index (P1's sets, the locks) and the run's arguments. -/
structure VtArgA (S : Type) : Type where
  x : VxArgA S
  irq : U64
  pl : localtimer.TimerIrqPlan
  n : U64

/-- `arm_vm_entry_ready`: the `ARMVCPURun` index and the notification argument. -/
structure VreArgA (S : Type) : Type where
  x : VxArgA S
  n : U64

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)

/-- **[J] (S1a) the layout is the bridge layout at `i.Ub` of a typing state whose heap is `i.H`** (gen 7's `LayVb'` with
the heap fixed to the index's: P1's sets `i.Nt` / `i.T` / `i.Sg` / `i.Scs` / `i.Z` are `i.H`'s; gen 11: `i.Sg`, as
`LayIxb`'s). -/
def LayVb (i : VxArgA S) (K : KLayoutV) : Prop :=
  ∃ (s : S) (U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (n : Nat) (m : U64 → U64),
    K = layoutVA i.H (L.ksb s) n i.OS i.Ub i.Vc m ∧ EntryInvA st i.H i.Cs i.OS U Ac Pp Tb Lv s ∧
      PlaceA st i.H i.OS U Pp s ∧ UbA st i.H i.Cs i.OS i.Vc Pp i.Ub s ∧ (∀ c : U64, c ∈ i.Cs ↔ c.val < n) ∧
      n ≤ 128 ∧ i.Nt = i.H.ntfns ∧ i.T = i.H.tcbs ∧ i.Scs = i.H.scs ∧ i.Z = i.H.scBits ∧ i.Sg = i.H.frame

/-- **[J] (S1a) the epoch contract `EpochA K e`** (P2-A64X gen 14, the Architect's ruling of 04:17Z; the serial-state
contract asked at boot, `EpochA K0 s0.mem`, and after every serial entry, `Fl4StepVA.ser`): `K` is the bridge layout
at `Ub` of a typing state `σ` (`EntryInvA ∧ PlaceA ∧ UbA`, its VCPUs 4 KiB `other` heap objects: gen 6's `BootVb`)
**linked to the epoch's memory `e`** (every aligned non-user word of `σ` holds `e`'s value). The ruling's two
further conjuncts are theorems of this record, so not asked: P1's `ScAff` at `σ` is `EntryInvA.bxi`'s (`BXI` →
`XInv` → `ScExtra.aff`; A64-S1A's `BXI.scAff`), and the ASID table's 128 words (`[ksb + 772352, ksb + 773376)`,
`atAF`) are in no VCPU by `PlaceA.ksIn` with the VCPU conjunct (`EpochA.tabV`; A64-S1A's `vcAtAF`). -/
def EpochA (K : KLayoutV) (e : U64 → U64) : Prop :=
  ∃ (σ : S) (H : Heap) (Cs OS U Ac Pp Tb Vc Ub : Set U64) (Lv : U64 → Nat) (n : Nat) (m : U64 → U64),
    K = layoutVA H (L.ksb σ) n OS Ub Vc m ∧ EntryInvA st H Cs OS U Ac Pp Tb Lv σ ∧ PlaceA st H OS U Pp σ ∧
      UbA st H Cs OS Vc Pp Ub σ ∧ (∀ c : U64, c ∈ Cs ↔ c.val < n) ∧ n ≤ 128 ∧ (∀ v ∈ Vc, H v = some (.other 12)) ∧
      ∀ x, Aligned x → x ∉ K.user → L.mem σ x = e x

variable {st} in
/-- **The ASID table is in no VCPU** at a typing state whose VCPUs are 4 KiB `other` heap objects (`EpochA`'s
VCPU conjunct): an `other` object lies off the kernel-state block, in its globals or in the 1 KiB table
(`PlaceA.ksIn`), so no 4 KiB one meets a table word. -/
theorem EpochA.tabV {σ : S} {H : Heap} {Cs OS U Ac Pp Tb Vc : Set U64} {Lv : U64 → Nat}
    (E : EntryInvA st H Cs OS U Ac Pp Tb Lv σ) (P : PlaceA st H OS U Pp σ) (hVH : ∀ v ∈ Vc, H v = some (.other 12))
    {hi : U64} (hhi : hi.val < 128) : ∀ v ∈ Vc, ¬ OwnMap.InW v 4096 (atAF (L.ksb σ) hi) := by
  intro v hv ⟨h1, h2⟩
  have ha := S1b.atAF_val E.ksw hhi
  have p12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  have hk := P.ksIn v 12 (hVH v hv)
  rw [p12] at hk
  omega

variable {st}

/-- **What `LayVb` gives** (module docstring): `VxLay` (`vxLay_Ub`), a `LayIxb` (`LayIxb.of`), `Nt` typed in `i.H`,
and P1's VCPU typing at the layout's base (`VcTy.ks`, `VcOK.fit`). -/
theorem LayVb.facts {i : VxArgA S} {K : KLayoutV} (h : LayVb st i K) :
    VxLay K ∧ LayIxb st K.toKLayout i.T i.Cs i.H i.Sg i.Scs i.Z ∧ (∀ q ∈ i.Nt, i.H q = some .ntfn) ∧
      (∀ b, VcW K.vcpus b → ∀ o : U64, o.val < 223488 → core.num.U64.wrapping_add K.ksb o ≠ b) ∧
      ∀ v ∈ K.vcpus, v.val + 4096 ≤ 2 ^ 64 := by
  obtain ⟨s, U, Ac, Pp, Tb, Lv, n, m, rfl, E, P, W, hcs, hn, hN, hT, hS, hZ, hG⟩ := h
  refine ⟨vxLay_Ub E P W hcs hn m, ?_, fun q hq => by rw [hN] at hq; exact hq, W.vty.ks, W.vc.fit⟩
  rw [hT, hS, hZ, hG]
  exact Fl4ProofsA64.P2.S1b.LayIxb.of E P W hcs hn

section ent
open Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (region fld_val)
variable {i : VxArgA S} {K : KLayoutV}

/-- **`VrePre.ntw` from `LayVb`**: a notification's 64 bytes are words of its region (`LayP.region_ntfn` at the
typing state, `i.Nt = i.H.ntfns`). -/
theorem LayVb.ntw (h : LayVb st i K) :
    ∀ p ∈ i.Nt, ∀ k : U64, k.val < 64 → region K.toKLayout (core.num.U64.wrapping_add p k) = .ntfn p := by
  obtain ⟨s0, U, Ac, Pp, Tb, Lv, n, m, rfl, E, P, W, hcs, hn, hN, -⟩ := h
  intro p hp k hk
  rw [hN] at hp
  have hl := S1b.layP_Ub E P W hcs hn (Sl := i.OS) fun _ h => h
  have hf := E.heap.fits p _ hp
  simp only [HKind.bits] at hf
  have hv' : (core.num.U64.wrapping_add p k).val = p.val + k.val := fld_val (by omega)
  exact hl.region_ntfn hp ⟨by omega, by omega⟩

/-- **`VtEntA.sl` (`StLay`) from `LayVb`** at a `VBase` state: this core's node by `VBase.nodeReg`, the rest
(`stLay_Ub` at the typing state) reads only the kernel base (`VBase.kb`). -/
theorem LayVb.sl (h : LayVb st i K) {s : S}
    (B : VBase st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac s) : StLay K.toKLayout st i.T i.Scs i.Z s := by
  have nd := B.nodeReg
  have kb := B.kb
  obtain ⟨s0, U, Ac, Pp, Tb, Lv, n, m, rfl, E, P, W, hcs, hn, -, hT, hS, hZ, -⟩ := h
  have ek : L.ksb s = L.ksb s0 := kb.symm
  have v := S1b.stLay_Ub E P W hcs hn
  rw [hT, hS, hZ]
  exact ⟨nd, v.tcb, v.sc, (by rw [ek]; exact v.dom), (by rw [ek]; exact v.dtm), (by rw [ek]; exact v.domA),
    (by rw [ek]; exact v.dtmA), v.user, (by rw [ek]; exact v.domU), (by rw [ek]; exact v.dtmU)⟩

/-- **`VtEntA.ly` (`IrqLayC`) from `LayVb`** at a `VBase` state with `tbP`: the IRQ state, kernel-root and ASID-table
words by S1b's `lowW_of_P1` / `asidTab_of_P1` / `ubLow` / `ubTab` at the typing state (same kernel base), the
notifications by `LayVb.ntw`, the current thread's slot words by `tslots_of_P1` (`i.T = i.H.tcbs`), the pools'
words by `tbP`. -/
theorem LayVb.ly (h : LayVb st i K) {irq : U64} {s : S}
    (B : VBase st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac s)
    (tbP : ∀ hi : U64, hi.val < 128 → ∀ lo : U64, lo.val < 512 → L.mem s (atAF (L.ksb s) hi) ≠ 0#u64 →
      (Aligned (peAF (L.mem s (atAF (L.ksb s) hi)) lo) ∧
        region K.toKLayout (peAF (L.mem s (atAF (L.ksb s) hi)) lo) = .none) ∧
        peAF (L.mem s (atAF (L.ksb s) hi)) lo ∉ K.user) :
    IrqLayC K.toKLayout st i.Nt irq s := by
  have hcT := B.cT
  have kb := B.kb
  have hNw := h.ntw
  obtain ⟨s0, U, Ac, Pp, Tb, Lv, n, m, rfl, E, P, W, hcs, hn, -, hT, -, -, -⟩ := h
  have ek : L.ksb s = L.ksb s0 := kb.symm
  have ekr : krA (L := L) s = krA (L := L) s0 := by unfold krA; rw [ek]
  have hkr : layout.ks.KERNEL_ROOT.val = 48 := by simp [layout.ks.KERNEL_ROOT]
  have wkr := S1b.lowW_of_P1 E.nil P.nil hcs hn (o := layout.ks.KERNEL_ROOT) (by omega) (by omega)
  have tA := S1b.asidTab_of_P1 (Sl := i.OS) (U := ∅) E.nil P.nil hcs hn fun _ h => h
  have hcH : i.H (L.curW s) = some .tcb := by rw [hT] at hcT; exact hcT
  have hl := S1b.layP_Ub E P W hcs hn (Sl := i.OS) fun _ h => h
  refine
    { iq := fun hb j hj => ?_
      kr := (by rw [ekr]; exact ⟨wkr.1, wkr.2.1⟩)
      tab := fun hi hhi => ⟨(by rw [ek]; exact ⟨(tA hi hhi).2, (tA hi hhi).1⟩),
        fun lo hlo h0 => (tbP hi hhi lo hlo h0).1⟩
      ntw := hNw
      cs := fun k hk h16 => ?_
      iqU := fun hb j hj => ?_
      krU := (by rw [ekr]; exact S1b.ubLow W (o := layout.ks.KERNEL_ROOT) (by omega) (by omega))
      tabU := fun hi hhi => ⟨(by rw [ek]; exact S1b.ubTab E P W hhi), fun lo hlo h0 => (tbP hi hhi lo hlo h0).2⟩ }
  · have := S1b.state_off_val hb hj
    have w := S1b.lowW_of_P1 E.nil P.nil hcs hn (o := j) (by omega) (by omega)
    rw [ek]
    exact ⟨w.1, w.2.1⟩
  · let i' : U64 := ⟨BitVec.ofNat 64 (k.val / 32)⟩
    have hiv : i'.val = k.val / 32 := by
      show (BitVec.ofNat 64 (k.val / 32)).toNat = _
      simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨hsv, -, hf⟩ := S1b.slotIdx_in E hcH (i := i') (by omega)
    obtain ⟨hsl, hts⟩ := S1b.tslots_of_P1 (n := n) E P hcH (i := i') (by omega)
    have hkv : (core.num.U64.wrapping_add (L.curW s) k).val = (L.curW s).val + k.val := fld_val (by omega)
    exact ⟨slotIdx (L.curW s) i', hl.slj_region_slot hsl ⟨by omega, by omega⟩, hts, by omega⟩
  · have := S1b.state_off_val hb hj
    rw [ek]
    exact S1b.ubLow W (by omega) (by omega)

/-- **`VBase` across an aligned user write** at `LayVb` (`VtPremVB.hEU` / `VrePremVB.hEU`'s base, gen 11): the
written word is a `UsrW` word (`LayIxb.usrW`); `bxi` by `bxi_wrU`, every other field reads node, TCB or SC words
(`usr_node`, `usr_tcb`, `usr_scCore`). -/
theorem LayVb.wrB (h : LayVb st i K) {s : S} (B : VBase st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac s)
    {b : U64} (hb : b ∈ K.user) (v : U64) :
    VBase st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac (L.wr s b v) ∧
      UsrW st i.T i.Cs i.H i.Sg i.Scs i.Z s b := by
  have hU : UsrW st i.T i.Cs i.H i.Sg i.Scs i.Z s b := h.facts.2.1.usrW B.kb.symm hb
  have h0 := B.bxi.1.choose_spec.choose_spec
  have hTP : TcbPlaced i.T := h0.tcbs
  obtain ⟨ec, es⟩ := S1b.cur_wrU B.bxi hU v
  have etm : L.mem (L.wr s b v) (tmA (L := L) (L.wr s b v)) = L.mem s (tmA (L := L) s) := by
    show L.mem _ (L.nodeAt _ (L.cpu _) _) = _
    rw [nodeAt_wr, L.cpu_wr]
    exact S1b.usr_node hU (h0.nodes _ h0.cur) h0.cur (by simp [layout.node.TIMER_MIN])
      (by simp [layout.node.TIMER_MIN]) v
  refine ⟨
    { bxi := S1b.bxi_wrU B.bxi hU v
      lay := B.lay
      kb := by rw [L.ksb_wr]; exact B.kb
      nc := by rw [L.cpu_wr]; exact B.nc
      hT := B.hT
      curAff := ?_
      csc := by rw [es]; exact B.csc
      hSc := B.hSc
      cscCore := ?_
      tmc := ?_ }, hU⟩
  · have e : L.mem (L.wr s b v) (affA (L.curW s)) = L.mem s (affA (L.curW s)) :=
      S1b.usr_tcb hU hTP h0.curT (o := 3520#u64) (by simp) (by simp) v
    rw [ec, L.cpu_wr, e]; exact B.curAff
  · rw [es, L.cpu_wr, S1b.usr_scCore hU B.bxi.2.2.1.1 B.bxi.2.2.1.2.2.cur v]; exact B.cscCore
  · intro h1
    rw [etm] at h1 ⊢
    have hm : L.mem s (tmA (L := L) s) ∈ i.T := (B.bxi.2.2.1.2.2.tm.min _ h0.cur).resolve_left h1
    have ed : L.mem (L.wr s b v) (tdA (L.mem s (tmA (L := L) s))) = L.mem s (tdA (L.mem s (tmA (L := L) s))) :=
      S1b.usr_tcb hU hTP hm (o := 3528#u64) (by simp) (by simp) v
    have eh : L.mem (L.wr s b v) (thA (L.mem s (tmA (L := L) s))) = L.mem s (thA (L.mem s (tmA (L := L) s))) :=
      S1b.usr_tcb hU hTP hm (o := 3568#u64) (by simp) (by simp) v
    rw [ed, eh, L.cpu_wr]; exact B.tmc h1

/-- **`VtEntB` across an aligned user write** at `LayVb` (gen 11; gen 14: `VBase` + `hub`): `LayVb.wrB`, `hub` by
the kept current thread. -/
theorem LayVb.wrT (h : LayVb st i K) {irq : U64} {s : S}
    (E : VtEntB st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac irq s) {b : U64} (hb : b ∈ K.user) (v : U64) :
    VtEntB st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac irq (L.wr s b v) := by
  obtain ⟨B', hU⟩ := h.wrB E.toVBase hb v
  exact ⟨B', by unfold CurUnbound; rw [(S1b.cur_wrU E.bxi hU v).1]; exact E.hub⟩

/-- **`VtEntB` with `aff` and `tbP` gives `VtEntA` at `LayVb`** (module docstring; gen 14: `aff` / `tbP` passed in,
from the epoch by `VtEntB.epoch` or kept across a user write by `LayVb.wrA`): `ntw` / `sl` / `ly` by `LayVb.ntw` /
`.sl` / `.ly`, `iqV` from `VcTy.ks` / `VcOK.fit` at the layout's base (`vlj_down`), `nfar` from `BXI`
(`vfar_ntfnA`) and `Nt` typed in `i.H`. -/
theorem _root_.Fl4ProofsA64.P2.PathObl.VtEntB.toA' (h : LayVb st i K) {irq : U64} {s : S}
    (E : VtEntB st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac irq s) (aff : ScAff st i.T s)
    (tbP : TbPA st K s) : VtEntA st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac irq s where
  toVrePre := ⟨E.toVBase, h.ntw⟩
  hub := E.hub
  sl := h.sl E.toVBase
  ly := h.ly E.toVBase tbP
  aff := aff
  iqV := by
    rintro hb j hj ⟨v, hv, h1, h2⟩
    obtain ⟨q1, -⟩ := (h.ly (irq := irq) E.toVBase tbP).iq hb j hj
    have hvA : v.val % 8 = 0 := E.lay.vA v hv
    obtain ⟨a, ha, hW⟩ := vlj_down hv (h.facts.2.2.2.2 v hv) hvA h1 h2
    have hiv := S1b.state_off_val hb hj
    have q1' : (core.num.U64.wrapping_add (L.ksb s) j).val % 8 = 0 := q1
    have e : a = core.num.U64.wrapping_add (L.ksb s) j := UScalar.eq_of_val_eq (by omega)
    exact h.facts.2.2.2.1 a hW j (by omega) (by rw [E.kb, e])
  nfar := fun hb =>
    have hn := E.bxi.2.2.1.2.2.bnd _ E.toVBase.cT hb
    vfar_ntfnA E.bxi hn (h.facts.2.2.1 _ hn)

/-- **`VtEntA` across an aligned user write** at `LayVb` (`vt_localPathG`'s `hEU`; gen 11's `wrT` proof): `VtEntB` by
`LayVb.wrT`, `aff` as S1b's `irqEnt_wrU`, `tbP` by the kept ASID-table words (aligned, no user words: `IrqLayC`). -/
theorem LayVb.wrA (h : LayVb st i K) {irq : U64} {s : S}
    (E : VtEntA st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac irq s) {b : U64} (hb : b ∈ K.user)
    (hba : Aligned b) (v : U64) : VtEntA st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac irq (L.wr s b v) := by
  obtain ⟨-, hU⟩ := h.wrB E.toVBase hb v
  have Y := E.ly
  have h0 := E.bxi.1.choose_spec.choose_spec
  have hTP : TcbPlaced i.T := h0.tcbs
  have et : ∀ hi : U64, hi.val < 128 →
      L.mem (L.wr s b v) (atAF (L.ksb s) hi) = L.mem s (atAF (L.ksb s) hi) := fun hi hhi =>
    mem_wr_ne' hba (Y.tab hi hhi).1.1 fun e => (Y.tabU hi hhi).1 (e ▸ hb)
  refine VtEntB.toA' h (h.wrT E.toB hb v) (fun t ht h1 => ?_) (fun hi hhi lo hlo h0' => ?_)
  · have hS : L.mem (L.wr s b v) (scA t) = L.mem s (scA t) :=
      S1b.usr_tcb hU hTP ht (o := 3464#u64) (by simp) (by simp) v
    rw [hS] at h1 ⊢
    rw [S1b.usr_scCore hU E.bxi.2.2.1.1 (E.bxi.2.2.1.2.2.bound t ht h1).1 v,
      show L.mem (L.wr s b v) (affA t) = L.mem s (affA t) from
        S1b.usr_tcb hU hTP ht (o := 3520#u64) (by simp) (by simp) v]
    exact E.aff t ht h1
  · rw [L.ksb_wr, et hi hhi] at h0' ⊢
    exact E.tbP hi hhi lo hlo h0'

/-- **`aff` and `tbP` at a VM-timer entry from the epoch** (gen 14, item (b)): at a `VtEntB` state `s` with
`GateEpA … EpochA K` (an epoch start `e` with `EpochA K e`, `s` agreeing with `e` on its aligned non-user gate
words), `s` agrees with the epoch's typing state `τ` on the TCBs' `SC` / `AFFINITY` (`GateField`), the SCs' `CORE`
(rule 5) and the ASID table's words (region `.none`, in no VCPU: `EpochA.tabV`), all aligned and no user words
(`LayVb.sl`'s `StLay`, S1b's `asidTab_of_P1` / `ubTab`). So `aff` is `ScAff` at `τ` (`EntryInvA.bxi`), and `tbP` is
S1b's `asidPool_of_P1` / `ubPool` at `τ` (same kernel base, `VBase.kb`).

P2-A64X gen 22 (`epochG`): stated over the agreement on those words only (the gate words of a region other than
`.none`, and the ASID table's), so a PTE-excluding agreement (`GateEpPA`, `P2/CutVtP.lean`) gives it too;
`VtEntB.epoch` is its `GateEpA` instance (statement unchanged). -/
theorem _root_.Fl4ProofsA64.P2.PathObl.VtEntB.epochG (hK : RegionOKV K) (h : LayVb st i K) {irq : U64} {s : S}
    (E : VtEntB st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac irq s)
    (G : ∃ e, EpochA st K e ∧ ∀ x, ownV K e x = .gate → Aligned x → x ∉ K.user →
      (region K.toKLayout x ≠ .none ∨ ∃ hi : U64, hi.val < 128 ∧ x = atAF (L.ksb s) hi) → L.mem s x = e x) :
    ScAff st i.T s ∧ TbPA st K s := by
  obtain ⟨e, ⟨τ, H, Cs, OS, U, Ac, Pp, Tb, Vc, Ub, Lv, n, m, hKe, EI, PL, UB, hcs, hn, hVH, hag⟩, hg⟩ := G
  have hsa : ScAff st H.tcbs τ := EI.bxi.2.2.1.2.2.aff
  have hex : ∀ hi : U64, hi.val < 128 → ¬ ∃ v, OwnMapV.InVcpu K v (atAF (L.ksb τ) hi) := by
    rintro hi hhi ⟨v, hv, hw⟩
    rw [hKe] at hv
    exact EpochA.tabV EI PL hVH hhi v hv hw
  have Y := h.sl E.toVBase
  have hTP : TcbPlaced i.T := E.bxi.1.choose_spec.choose_spec.tcbs
  have ag : ∀ x, ownV K e x = .gate → Aligned x → x ∉ K.user →
      (region K.toKLayout x ≠ .none ∨ ∃ hi : U64, hi.val < 128 ∧ x = atAF (L.ksb s) hi) → L.mem s x = L.mem τ x :=
    fun x hx ha hu hw => (hg x hx ha hu hw).trans (hag x ha hu).symm
  have tg : ∀ t ∈ i.T, ∀ k : U64, k.val < 4096 → 256 ≤ k.val → k.val % 8 = 0 → OwnMap.GateField k.val →
      ¬ OwnMapV.GuestOff k.val →
      L.mem s (core.num.U64.wrapping_add t k) = L.mem τ (core.num.U64.wrapping_add t k) := by
    intro t ht k h1 h2 h8 hgF hgO
    have hr : region K.toKLayout (core.num.U64.wrapping_add t k) = .tcb t := Y.tcb t ht k h2 h1
    have hv : (core.num.U64.wrapping_add t k).val - t.val = k.val := by rw [field_val (hTP t ht) h1]; omega
    refine ag _ ?_ (field_aligned (hTP t ht) h1 h8) (Y.nu (by rw [hr]; intro c; cases c))
      (Or.inl (by rw [hr]; intro c; cases c))
    have hns : ¬ OwnMapV.Special K (core.num.U64.wrapping_add t k) := by
      rintro (⟨v, hv'⟩ | ⟨t', hr', -, ho⟩)
      · rw [hK.none v _ hv'] at hr; cases hr
      · rw [hr] at hr'; cases hr'; rw [hv] at ho; exact hgO ho
    rw [OwnMapV.ownV_off hns]
    simp only [OwnMap.own, hr, OwnMap.tcbOwner]
    rw [hv, if_pos hgF]
  have eSc : ∀ t ∈ i.T, L.mem s (scA t) = L.mem τ (scA t) := fun t ht =>
    tg t ht 3464#u64 (by simp) (by simp) (by simp) (by simp [OwnMap.GateField])
      (by simp [OwnMapV.GuestOff, OwnMapV.FpOff])
  have eAf : ∀ t ∈ i.T, L.mem s (affA t) = L.mem τ (affA t) := fun t ht =>
    tg t ht 3520#u64 (by simp) (by simp) (by simp) (by simp [OwnMap.GateField])
      (by simp [OwnMapV.GuestOff, OwnMapV.FpOff])
  have eCo : ∀ c ∈ i.Scs, L.mem s (scCoreA c) = L.mem τ (scCoreA c) := by
    intro c hc
    obtain ⟨hP, hz⟩ := E.bxi.2.2.1.1.sc _ hc
    obtain ⟨h8, h128, -⟩ := sc_lo hP hz
    have hv := sc_word_val hP hz (o := layout.sc.CORE) (by simp [layout.sc.CORE])
    have hcv : layout.sc.CORE.val = 16 := by simp [layout.sc.CORE]
    have e16 : (scCoreA c).val = c.val + 16 := by unfold scCoreA; rw [hv, hcv]
    have hr : region K.toKLayout (scCoreA c) = .sc c := Y.sc c hc _ ⟨by omega, by omega⟩
    refine ag _ ?_ (by unfold Aligned; rw [e16]; omega) (Y.nu (by rw [hr]; intro c; cases c))
      (Or.inl (by rw [hr]; intro c; cases c))
    have hns : ¬ OwnMapV.Special K (scCoreA c) := by
      rintro (⟨v, hv'⟩ | ⟨t', hr', -⟩)
      · rw [hK.none v _ hv'] at hr; cases hr
      · rw [hr] at hr'; cases hr'
    rw [OwnMapV.ownV_off hns]
    simp only [OwnMap.own, hr, e16, ite_true]
  have hT : ∀ t ∈ i.T, t ∈ H.tcbs := fun t ht => by
    have := E.hT t ht; rw [hKe] at this; exact this
  have kb : L.ksb s = L.ksb τ := by have := E.kb; rw [hKe] at this; exact this.symm
  have tA := S1b.asidTab_of_P1 (Sl := OS) (U := ∅) EI.nil PL.nil hcs hn fun _ h => h
  have eT : ∀ hi : U64, hi.val < 128 → L.mem s (atAF (L.ksb s) hi) = L.mem τ (atAF (L.ksb τ) hi) := by
    intro hi hhi
    rw [kb]
    have hr : region K.toKLayout (atAF (L.ksb τ) hi) = .none := by rw [hKe]; exact (tA hi hhi).1
    refine ag _ ?_ (tA hi hhi).2 (by rw [hKe]; exact S1b.ubTab EI PL UB hhi)
      (Or.inr ⟨hi, hhi, by rw [kb]⟩)
    have hns : ¬ OwnMapV.Special K (atAF (L.ksb τ) hi) := by
      rintro (hv | ⟨t', hr', -⟩)
      · exact hex hi hhi hv
      · rw [hr] at hr'; cases hr'
    rw [OwnMapV.ownV_off hns]
    simp only [OwnMap.own, hr]
  refine ⟨fun t ht h1 => ?_, fun hi hhi lo hlo h1 => ?_⟩
  · have hc : L.mem s (scA t) ∈ i.Scs := (E.bxi.2.2.1.2.2.bound t ht h1).1
    rw [eCo _ hc, eSc t ht, eAf t ht]
    exact hsa t (hT t ht) (by rw [← eSc t ht]; exact h1)
  · rw [eT hi hhi] at h1 ⊢
    obtain ⟨a1, a2, -⟩ := S1b.asidPool_of_P1 (Sl := OS) (U := ∅) EI.nil PL.nil hcs hn (fun _ h => h) hi hhi h1 lo hlo
    exact ⟨⟨a1, by rw [hKe]; exact a2⟩, by rw [hKe]; exact S1b.ubPool EI PL UB hhi h1 hlo⟩

/-- **`aff` and `tbP` at a VM-timer entry from the epoch** (gen 14; gen 22: `epochG`'s `GateEpA` instance). -/
theorem _root_.Fl4ProofsA64.P2.PathObl.VtEntB.epoch (hK : RegionOKV K) (h : LayVb st i K) {irq : U64} {s : S}
    (E : VtEntB st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac irq s)
    (G : GateEpA st vmapV (EpochA st) K s) : ScAff st i.T s ∧ TbPA st K s :=
  let ⟨e, hq, hg⟩ := G
  E.epochG hK h ⟨e, hq, fun x hx ha hu _ => hg x hx ha hu⟩

/-- **`VtEntB` with the epoch gives `VtEntA` at `LayVb`** (gen 14): `VtEntB.toA'` with `aff` / `tbP` from
`VtEntB.epoch`. -/
theorem _root_.Fl4ProofsA64.P2.PathObl.VtEntB.toA (hK : RegionOKV K) (h : LayVb st i K) {irq : U64} {s : S}
    (E : VtEntB st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac irq s)
    (G : GateEpA st vmapV (EpochA st) K s) : VtEntA st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac irq s :=
  let ⟨a, t⟩ := E.epoch hK h G
  E.toA' h a t

end ent

variable (st)

/-- **The VM-timer path's premises at `(K, m)`** (module docstring; gen 11: `hEU` discharged, `LayVb.wrT`). -/
structure VtPremVB (j : VtArgA S) (K : KLayoutV) (m : U64 → U64) : Prop where
  /-- [J] (S1a) the layout is the bridge layout of a typing state with heap `j.x.H` (`LayVb`). -/
  lv : LayVb st j.x K
  /-- [J] the snapshot's `AFFINITY` words (`vt_localPathG`'s `hmA`; gen 14: at its `VtEntA` states, gen 13's at the
  then `VtEntB` states implied it; the map instance's snapshot, as `VxPremVB.hmA` / `RrPremVB.hmA`). -/
  hmA : ∀ s, VtEntA st K j.x.T j.x.Cs j.x.Ω j.x.H j.x.Sg j.x.Rp j.x.Scs j.x.Nt j.x.Z j.x.Ac j.irq s →
    ∀ d, K.heap d = some .tcb → m (fld d oAFFINITY) = L.mem s (fld d oAFFINITY)
  /-- [P] the lock map reads only aligned kernel words (the shared `LkKernelReadsA`; `hlk` from it). -/
  rd : LkKernelReadsA (L := L) K.toKLayout j.x.Locks

/-- **`arm_vm_entry_ready`'s premises at `(K, m)`** (module docstring; gen 11: `hEU` discharged, `LayVb.wrB`). -/
structure VrePremVB (j : VreArgA S) (K : KLayoutV) (m : U64 → U64) : Prop where
  /-- [J] (S1a) `LayVb`. -/
  lv : LayVb st j.x K
  /-- [P] `LkKernelReadsA`. -/
  rd : LkKernelReadsA (L := L) K.toKLayout j.x.Locks

variable {st}
variable (hm : E2E.MasksWr st) (hA : P0.ArchTotal ar)

/-- **The VM-timer run as a local path at the integration's premises** (module docstring): `vt_localPathG` with
`hLay` / `hNt` / `hlk` from `VtPremVB`, `hEU` from `LayVb.wrA`, entry states narrowed to `VtEntB ∧ GateEpA … EpochA
K` (gen 14: `VtEntB.toA`, `aff` / `tbP` from the epoch; kept by user writes, `LayVb.wrT`, `gateEpA_userWr`). -/
def vt_localPathX {j : VtArgA S} {K : KLayoutV} {m : U64 → U64} (hK : RegionOKV K) (hU : UserOKV K)
    (h : VtPremVB st j K m) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) :=
  have F := h.lv.facts
  (vt_localPathG (st := st) (T := j.x.T) (Cs := j.x.Cs) (Ω := j.x.Ω) (H := j.x.H) (Sg := j.x.Sg) (Rp := j.x.Rp)
      (Scs := j.x.Scs) (Nt := j.x.Nt) (Z := j.x.Z) (Ac := j.x.Ac) (Locks := j.x.Locks)
      ar hm hA hK hU F.1 F.2.2.1 m j.irq j.pl j.n h.hmA
      (fun _ _ v E hb hba => h.lv.wrA E hb hba v)
      (fun s _ v hb hba => (kd_of_kernelReads_Ub F.2.1 h.rd s).wr hb hba v)).restrict
    (fun s => VtEntB (L := L) st K j.x.T j.x.Cs j.x.Ω j.x.H j.x.Sg j.x.Rp j.x.Scs j.x.Nt j.x.Z j.x.Ac j.irq s ∧
      GateEpA st vmapV (EpochA st) K s)
    (fun _ E => E.1.toA hK h.lv E.2) (fun _ _ v E hb hba => ⟨h.lv.wrT E.1 hb v, gateEpA_userWr E.2 hb hba⟩)

/-- **`arm_vm_entry_ready` as a local path at the integration's premises** (`vre_localPathG`, `hLay` / `hlk` from
`VrePremVB`, `hEU` from `LayVb.wrB`; gen 11: entry states narrowed to `VBase`, `ntw` by `LayVb.ntw`). -/
def vre_localPathX {j : VreArgA S} {K : KLayoutV} {m : U64 → U64} (hK : RegionOKV K) (hU : UserOKV K)
    (h : VrePremVB st j K m) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) :=
  have F := h.lv.facts
  (vre_localPathG (st := st) (T := j.x.T) (Cs := j.x.Cs) (Ω := j.x.Ω) (H := j.x.H) (Sg := j.x.Sg) (Rp := j.x.Rp)
      (Scs := j.x.Scs) (Nt := j.x.Nt) (Z := j.x.Z) (Ac := j.x.Ac) (Locks := j.x.Locks)
      ar j.n hK hU F.1 hm m (fun _ _ v E hb _ => ⟨(h.lv.wrB E.toVBase hb v).1, h.lv.ntw⟩)
      (fun s _ v hb hba => (kd_of_kernelReads_Ub F.2.1 h.rd s).wr hb hba v)).restrict
    (VBase (L := L) st K j.x.T j.x.Cs j.x.Ω j.x.H j.x.Sg j.x.Rp j.x.Scs j.x.Nt j.x.Z j.x.Ac)
    (fun _ B => ⟨B, h.lv.ntw⟩) (fun _ _ v B hb _ => (h.lv.wrB B hb v).1)

end

end

end Fl4ProofsA64.P2.E2EVA
