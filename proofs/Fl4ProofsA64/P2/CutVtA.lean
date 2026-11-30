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

Premises of `vt_localPathX` (no [W]): `hm` [P] (`MasksWr`, the top's), `hA`, `RegionOKV` / `UserOKV` (the map
instance's `ROK`); `VtPremVB`: `lv : LayVb` [J] (S1a), `hmA` [J], `rd` [P] (`LkKernelReadsA`); entry states
`VtEntB`: `VBase`'s, `hub` [P] (PR #134), `aff` [J] (S1a), `tbP` [J] (S1a). Discharged: `iqV`, `nfar`, `hLay`, `hNt`,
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
/-- **The VM-timer entry facts the integration still asks** (gen 11: `VtEntA` less every fact `LayVb` gives; module
docstring): `VBase`, `hub` [P], `aff` [J] (S1a) and `tbP` [J] (S1a). -/
structure VtEntB (K : KLayoutV) (T Cs Ω : Set U64) (H : Heap) (Sg Rp Scs Nt : Set U64) (Z : U64 → Nat)
    (Ac : Set U64) (irq : U64) (s : S) : Prop extends VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s where
  /-- [P] the current thread has no bound VCPU (FL4 PR #134; `VtEntA.hub`). -/
  hub : CurUnbound K.vcpuOf (L.curW s)
  /-- [J] (S1a) p2j `AffSc` (`VtEntA.aff`; S1b's J5, a fact of P1's state at the entry). -/
  aff : ∀ t ∈ T, L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.mem s (affA t)
  /-- [J] (S1a) the ASID pools' words the entry's table names (`IrqLayC.tab` / `tabU`'s second halves): aligned, in
  region `.none`, no user words (S1b's `poolW_of_P1` / `ubPool` at a typing state: `EntryInvA.vs` / `PlaceA.pool` /
  `UbA.pool` at the entry). Not derivable here (gen 12): of `poolW_of_P1`'s inputs only `EntryInvA.vs.tbl` (a
  non-zero table word names a pool of `Pp`) reads memory, and it reads the table words `atAF ksb hi` at the state it
  holds at; `LayVb`'s typing state is an existential witness tied to `s` only by the kernel base (`VBase.kb`), and
  `hmA` relates the snapshot to `s` only on TCB `AFFINITY` words, so nothing here equates `s`'s table words with
  the typing state's. That no local path writes the table or a pool word is a fact about the run from the typing
  state to `s` (S1a: `VsTy` at every entry state). -/
  tbP : ∀ hi : U64, hi.val < 128 → ∀ lo : U64, lo.val < 512 → L.mem s (atAF (L.ksb s) hi) ≠ 0#u64 →
    (Aligned (peAF (L.mem s (atAF (L.ksb s) hi)) lo) ∧
      region K.toKLayout (peAF (L.mem s (atAF (L.ksb s) hi)) lo) = .none) ∧
      peAF (L.mem s (atAF (L.ksb s) hi)) lo ∉ K.user

/-- `VtEntA` gives `VtEntB`. -/
theorem VtEntA.toB (E : VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s) :
    VtEntB st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s :=
  ⟨E.toVBase, E.hub, E.aff, fun hi hhi lo hlo h0 =>
    ⟨(E.ly.tab hi hhi).2 lo hlo h0, (E.ly.tabU hi hhi).2 lo hlo h0⟩⟩

end

end Fl4ProofsA64.P2.PathObl

/-! ## The premise records and the corollaries -/

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P1.W7.R.ST (VcW)
open Fl4ProofsA64.P2.S1b (LayIxb UbA EntryInvA PlaceA layoutVA vxLay_Ub LkKernelReadsA kd_of_kernelReads_Ub)
open Fl4ProofsA64.P2.OwnMap (fld oAFFINITY)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV)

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
**linked to the epoch's memory `e`** (every aligned non-user word of `σ` holds `e`'s value), with P1's `ScAff` at
`σ` (the bound SCs' `CORE` words are their threads' `AFFINITY`) and the ASID table's 128 words
(`[ksb + 772352, ksb + 773376)`, `atAF`) in no VCPU of `K` (P1's `VcTy.ks` covers the block below `223488` only). -/
def EpochA (K : KLayoutV) (e : U64 → U64) : Prop :=
  ∃ (σ : S) (H : Heap) (Cs OS U Ac Pp Tb Vc Ub : Set U64) (Lv : U64 → Nat) (n : Nat) (m : U64 → U64),
    K = layoutVA H (L.ksb σ) n OS Ub Vc m ∧ EntryInvA st H Cs OS U Ac Pp Tb Lv σ ∧ PlaceA st H OS U Pp σ ∧
      UbA st H Cs OS Vc Pp Ub σ ∧ (∀ c : U64, c ∈ Cs ↔ c.val < n) ∧ n ≤ 128 ∧ (∀ v ∈ Vc, H v = some (.other 12)) ∧
      (∀ x, Aligned x → x ∉ K.user → L.mem σ x = e x) ∧ ScAff st H.tcbs σ ∧
      ∀ hi : U64, hi.val < 128 → ¬ ∃ v, OwnMapV.InVcpu K v (atAF (L.ksb σ) hi)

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

/-- **`VtEntB` across an aligned user write** at `LayVb` (`VtPremVB.hEU` [J] discharged, gen 11): `LayVb.wrB`, `hub`
by the kept current thread, `aff` as S1b's `irqEnt_wrU`, `tbP` by the kept ASID-table words (aligned, no user
words: `LayVb.ly`). -/
theorem LayVb.wrT (h : LayVb st i K) {irq : U64} {s : S}
    (E : VtEntB st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac irq s) {b : U64} (hb : b ∈ K.user)
    (hba : Aligned b) (v : U64) : VtEntB st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac irq (L.wr s b v) := by
  obtain ⟨B', hU⟩ := h.wrB E.toVBase hb v
  have Y := h.ly (irq := irq) E.toVBase E.tbP
  have h0 := E.bxi.1.choose_spec.choose_spec
  have hTP : TcbPlaced i.T := h0.tcbs
  have ec := (S1b.cur_wrU E.bxi hU v).1
  have et : ∀ hi : U64, hi.val < 128 →
      L.mem (L.wr s b v) (atAF (L.ksb s) hi) = L.mem s (atAF (L.ksb s) hi) := fun hi hhi =>
    mem_wr_ne' hba (Y.tab hi hhi).1.1 fun e => (Y.tabU hi hhi).1 (e ▸ hb)
  refine ⟨B', (by unfold CurUnbound; rw [ec]; exact E.hub), fun t ht h1 => ?_, fun hi hhi lo hlo h0' => ?_⟩
  · have hS : L.mem (L.wr s b v) (scA t) = L.mem s (scA t) :=
      S1b.usr_tcb hU hTP ht (o := 3464#u64) (by simp) (by simp) v
    rw [hS] at h1 ⊢
    rw [S1b.usr_scCore hU E.bxi.2.2.1.1 (E.bxi.2.2.1.2.2.bound t ht h1).1 v,
      show L.mem (L.wr s b v) (affA t) = L.mem s (affA t) from
        S1b.usr_tcb hU hTP ht (o := 3520#u64) (by simp) (by simp) v]
    exact E.aff t ht h1
  · rw [L.ksb_wr, et hi hhi] at h0' ⊢
    exact E.tbP hi hhi lo hlo h0'

/-- **`VtEntB` gives `VtEntA` at `LayVb`** (module docstring): `ntw` / `sl` / `ly` by `LayVb.ntw` / `.sl` / `.ly`,
`iqV` from `VcTy.ks` / `VcOK.fit` at the layout's base (`vlj_down`), `nfar` from `BXI` (`vfar_ntfnA`) and `Nt` typed
in `i.H`. -/
theorem _root_.Fl4ProofsA64.P2.PathObl.VtEntB.toA (h : LayVb st i K) {irq : U64} {s : S}
    (E : VtEntB st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac irq s) :
    VtEntA st K i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac irq s where
  toVrePre := ⟨E.toVBase, h.ntw⟩
  hub := E.hub
  sl := h.sl E.toVBase
  ly := h.ly E.toVBase E.tbP
  aff := E.aff
  iqV := by
    rintro hb j hj ⟨v, hv, h1, h2⟩
    obtain ⟨q1, -⟩ := (h.ly (irq := irq) E.toVBase E.tbP).iq hb j hj
    have hvA : v.val % 8 = 0 := E.lay.vA v hv
    obtain ⟨a, ha, hW⟩ := vlj_down hv (h.facts.2.2.2.2 v hv) hvA h1 h2
    have hiv := S1b.state_off_val hb hj
    have q1' : (core.num.U64.wrapping_add (L.ksb s) j).val % 8 = 0 := q1
    have e : a = core.num.U64.wrapping_add (L.ksb s) j := UScalar.eq_of_val_eq (by omega)
    exact h.facts.2.2.2.1 a hW j (by omega) (by rw [E.kb, e])
  nfar := fun hb =>
    have hn := E.bxi.2.2.1.2.2.bnd _ E.toVBase.cT hb
    vfar_ntfnA E.bxi hn (h.facts.2.2.1 _ hn)

end ent

variable (st)

/-- **The VM-timer path's premises at `(K, m)`** (module docstring; gen 11: `hEU` discharged, `LayVb.wrT`). -/
structure VtPremVB (j : VtArgA S) (K : KLayoutV) (m : U64 → U64) : Prop where
  /-- [J] (S1a) the layout is the bridge layout of a typing state with heap `j.x.H` (`LayVb`). -/
  lv : LayVb st j.x K
  /-- [J] the snapshot's `AFFINITY` words (`vt_localPathG`'s `hmA`, at `VtEntB` states; the map instance's snapshot,
  as `VxPremVB'.hmA` / `RrPremVB.hmA`). -/
  hmA : ∀ s, VtEntB st K j.x.T j.x.Cs j.x.Ω j.x.H j.x.Sg j.x.Rp j.x.Scs j.x.Nt j.x.Z j.x.Ac j.irq s →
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
`hLay` / `hNt` / `hlk` from `VtPremVB`, `hEU` from `LayVb.wrT`, entry states narrowed to `VtEntB` (`VtEntB.toA`). -/
def vt_localPathX {j : VtArgA S} {K : KLayoutV} {m : U64 → U64} (hK : RegionOKV K) (hU : UserOKV K)
    (h : VtPremVB st j K m) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) :=
  have F := h.lv.facts
  (vt_localPathG (st := st) (T := j.x.T) (Cs := j.x.Cs) (Ω := j.x.Ω) (H := j.x.H) (Sg := j.x.Sg) (Rp := j.x.Rp)
      (Scs := j.x.Scs) (Nt := j.x.Nt) (Z := j.x.Z) (Ac := j.x.Ac) (Locks := j.x.Locks)
      ar hm hA hK hU F.1 F.2.2.1 m j.irq j.pl j.n (fun s E => h.hmA s E.toB)
      (fun _ _ v E hb hba => (h.lv.wrT E.toB hb hba v).toA h.lv)
      (fun s _ v hb hba => (kd_of_kernelReads_Ub F.2.1 h.rd s).wr hb hba v)).restrict
    (VtEntB (L := L) st K j.x.T j.x.Cs j.x.Ω j.x.H j.x.Sg j.x.Rp j.x.Scs j.x.Nt j.x.Z j.x.Ac j.irq)
    (fun _ E => E.toA h.lv) (fun _ _ v E hb hba => h.lv.wrT E hb hba v)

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
