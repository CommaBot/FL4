/-
# P2 (AArch64, A64-P3 gen 4, stage S1b): the stage-1 top at the bridge layout

P2-A64E's top `serializable_fl4_localA` (`P2/E2EFl4A.lean`, the `own` family `fl4LocA`: VM fault, `TCB_SetTimer`,
timer interrupt) with its layout premises taken from FL4 memory: the S1a interface `EntryInvA` and the placement
facts `PlaceA` [J] (`P2/S1bLay.lean`) at the boot state and at every slot start.

* **`LayW st K`**: `K` is the bridge layout `layoutA H (L.ksb s) n OS U` of some state `s` where `EntryInvA ∧
  PlaceA` hold (with `hcs`, `hn` as in `P2/S1bLay.lean`); `LayW.lay`: `RegionOK`, `UserOK`, `VmLayA`, `RegionOKX`
  and "user words lie in no region" of such a `K`; `LayW.nodeNU`: this core's node words are no user words.
* **`asidOff_ut`** / **`userUt_of_P1`**: `AsidOff (OmegaA H ksb) H.frame` and `VmFootHyps.user` at the state after
  the entry's `update_timestamp` (its two writes are node words, below the ASID table: the 128 nodes end at
  `ks + 772352`, `hn`); **`tabRd_of_P1`**: `VmPre.tab` (the ASID table and pool words are read-set words:
  region `.none`, aligned, no user words).
* **`vmPre_of_P1`**: the VM-fault path's `VmPre` at `layoutA` and `Ω = OmegaA` from `EntryInvA ∧ PlaceA`: the layout
  fields (`lay kb nc hT hSc hEp hRp`), `bxi`, `tab` and `hyp.asid` / `hyp.user` discharged; the non-layout entry
  facts stay hypotheses (`curAff`, `glue`, `csc`, `cscCore`, `tmc`, `lk`, `hyt`, `rv`, and `hyp`'s `bxi` / `nb` /
  `cap` / `buf` at the post-`update_timestamp` state).
* **`vmFSlotS`**, **`stSlotS`**: the VM-fault and `TCB_SetTimer` slots with the layout fields of their premise
  records (`VmFPremA.lay`, `StPremA.nu`) replaced by `LayW`; **`fl4LocS`**: `fl4LocA` with these two slots
  (the timer-interrupt slot's record `IrqPremA` has no layout field and is unchanged).
* **`serializable_fl4_localS`**: the corollary of `serializable_fl4_localGA` over `fl4LocS` whose boot layout facts
  (`RegionOK K0`, `UserOK K0`) are replaced by `EntryInvA ∧ PlaceA` at a boot state `σ0` with `K0 = layoutA …`.
* Starting the slots from `EntryInvA ∧ PlaceA`: `vmFSlotS_startAt` (with `vmPre_of_P1`), `stSlotS_startAt`
  (`stEnt_of_P1`), `irqSlotA_startAtP1` (`irqEnt_of_P1`).
* **`sl_localPathA2`** (the syscall slot, not yet in `fl4LocA`): P2-A64S gen 6's `sl_localPathG2` at `layoutA`, its
  layout premises from `slLay_of_P1` and its `hNk` [J] (`SlNUK` at every `Pre` state) from `slNUK_of_P1`
  (`slNUK_at`), given `EntryInvA ∧ PlaceA` over the layout's ghosts at every `Pre` state (`hEP`, S1a: every entry
  keeps them; same kernel-state base).

Remaining premises (none new; each an existing one of `E2EFl4A`): global `hA`, `hm` [P]; of the execution `Init`,
`ArmInv`, `Maps K0 s0`, per step `Fl4Step` (`arm`, `start` [P], `ser` [J]: at a serial exit `RegionOK K' ∧
UserOK K'` follow from `LayW st K'`, `ser_of_LayW`, the ghost maps `Maps K' s'` are the glue's, `keep`), `NoLoc s`;
per slot the non-layout fields (`VmFPremA.mA` / `uf` [J], `StPremA.eu` [J] / `lk` [P], `IrqPremA` whole: `eu` [J],
`lk` [P], `F` / `Fm` [W]), and at each start the non-layout entry facts listed above (J2 / J5, S1a).
-/
import Fl4ProofsA64.P2.S1bSlots
import Fl4ProofsA64.P2.E2EFl4A
import Fl4ProofsA64.P2.SlOnceT2
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.S1b
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout RegionOK region)
open Fl4ProofsA64.P2.PathObl (RegionOKX VmLayA AsidOff VmPre VmFootHyps VmGlue VmRS TabRd tmA)
open Fl4ProofsA64.P2 (StLay StEnt StEntK StPre IrqEnt IrqEntM rperm_none)

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {H : Heap} {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {s : S} {n : Nat}

/-! ## The ASID words after `update_timestamp` -/

/-- The ASID-table words lie past this core's node. -/
theorem tab_ne_node (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n)
    (hn : n ≤ 128) {hi : U64} (hhi : hi.val < 128) {o : U64} (ho : o.val < 4288) :
    atAF (L.ksb s) hi ≠ L.nodeAt s (L.cpu s) o := by
  obtain ⟨Q, R, q⟩ := E.sq
  have hc := (hcs _).1 q.cur
  have h1 := atAF_val E.ksw hhi
  have h2 := nodeAt_val (q.nodes _ q.cur) ho
  simp only [LawfulStore.nodeBase] at h2
  intro e
  rw [e] at h1
  omega

/-- The ASID-table words keep their values across `update_timestamp`'s two node writes. -/
theorem tab_ut (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n)
    (hn : n ≤ 128) (m : U64) {hi : U64} (hhi : hi.val < 128) :
    L.mem (utW (L := L) s m) (atAF (L.ksb s) hi) = L.mem s (atAF (L.ksb s) hi) := by
  obtain ⟨Q, R, q⟩ := E.sq
  have h1 := atAF_val E.ksw hhi
  have h8 := E.ksb8
  exact utW_mem (q.nodes _ q.cur) m (by unfold Aligned; omega)
    (tab_ne_node E hcs hn hhi (by simp [layout.node.CUR_TIME]))
    (tab_ne_node E hcs hn hhi (by simp [layout.node.CONSUMED]))

/-- **`AsidOff` at `OmegaA` after `update_timestamp`** [J] (J7, `VmPre.hyp`'s `asid`) discharged. -/
theorem asidOff_ut (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (m : U64) :
    AsidOff (L := L) (OmegaA H (L.ksb s)) H.frame (utW (L := L) s m) := by
  intro hi hhi
  rw [utW_ksb, tab_ut E hcs hn m hhi]
  exact asidOff_of_P1 E P hi hhi

/-- The user words after `update_timestamp` (`VmPre.hyp`'s `user` at `OmegaA`). -/
theorem userUt_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s) (m : U64) :
    ∀ b ∈ U, OutsideObjs st H.tcbs Cs (utW (L := L) s m) b ∧ b ∉ OmegaA H (L.ksb s) := fun b hb =>
  ⟨(userOmA_of_P1 E P b hb).1.ksb (utW_ksb _ _), (userOmA_of_P1 E P b hb).2⟩

/-- **`VmPre.tab`** [J] (J7) discharged at `layoutA`: the ASID table's words and the named pools' words are
read-set words (aligned, no user words, region `.none`, so gate-owned). -/
theorem tabRd_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (Locks : S → U64 → Prop) :
    TabRd (L := L) (VmRS (st := st) (layoutA H (L.ksb s) n OS U) Locks s) s := by
  have hT := asidTab_of_P1 (Sl := OS) E P hcs hn fun _ h => h
  have hP := asidPool_of_P1 (Sl := OS) E P hcs hn fun _ h => h
  obtain ⟨-, nT, -⟩ := slNUK_of_P1 E P
  intro hi hhi
  refine ⟨⟨(hT hi hhi).2, nT hi hhi, rperm_none (hT hi hhi).1 _⟩, fun lo hlo h0 => ?_⟩
  obtain ⟨a, r, u⟩ := hP hi hhi h0 lo hlo
  exact ⟨a, u, rperm_none r _⟩

/-! ## The VM-fault path's entry record -/

variable {A : Type} (ar : machine.Arch A)

/-- **`VmPre` at the bridge layout** (module docstring): its layout fields, `bxi` (at `OmegaA`), `tab` and
`hyp.asid` / `hyp.user` from `EntryInvA ∧ PlaceA`; the other fields are the hypotheses, `hyp` given the two
discharged fields. -/
theorem vmPre_of_P1 (hA : P0.ArchTotal ar) (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) {Locks : S → U64 → Prop}
    (curAff : L.mem s (affA (L.curW s)) = L.cpu s) (glue : VmGlue st ar Locks s) (csc : L.cscW s ∈ Ac)
    (cscCore : L.mem s (scCoreA (L.cscW s)) = L.cpu s)
    (tmc : L.mem s (tmA (L := L) s) ≠ 0#u64 → L.mem s (tdA (L.mem s (tmA (L := L) s))) ≠ 0#u64 ∧
      OwnMap.treeCore (L.mem s (thA (L.mem s (tmA (L := L) s)))) = L.cpu s)
    (hyp : ∀ a s1 a1, sched.update_timestamp st ar s a = ok (s1, a1) →
      AsidOff (L := L) (OmegaA H (L.ksb s)) H.frame s1 →
      (∀ b ∈ U, OutsideObjs st H.tcbs Cs s1 b ∧ b ∉ OmegaA H (L.ksb s)) →
      VmFootHyps st H.tcbs Cs (OmegaA H (L.ksb s)) U H.frame H.replies H.scs H.ntfns Ac H H.scBits s1)
    (lk : ∀ a s1 a1 ptr badge dest r, sched.update_timestamp st ar s a = ok (s1, a1) →
      FaultChecks st s1 (L.curW s1) ptr badge dest r → Locks s ptr ∧ Locks s r)
    (hyt : ∀ a s1 a1 ptr badge dest r, sched.update_timestamp st ar s a = ok (s1, a1) →
      FaultChecks st s1 (L.curW s1) ptr badge dest r → L.mem s (yieldA dest) = 0#u64)
    (rv : RunVcpuInv st H.tcbs s) :
    VmPre st ar (layoutA H (L.ksb s) n OS U) H.tcbs Cs (OmegaA H (L.ksb s)) U H H.frame H.replies H.scs H.ntfns
      H.scBits Ac Locks s := by
  obtain ⟨lay, -, nc, hT, hSc, hEp, hRp⟩ := vmLay_of_P1 E P hcs hn
  obtain ⟨Q, R, q⟩ := E.sq
  refine ⟨bxiA_of_P1 E P hcs hn, lay, rfl, nc, hT, curAff, glue, csc, hSc, cscCore, tmc, hEp,
    fun a s1 a1 eu => ?_, lk, hRp, hyt, tabRd_of_P1 E P hcs hn Locks, rv⟩
  have eu0 := eu
  obtain ⟨⟨m, a2⟩, hm, -⟩ := spec_ex_fd (hA.now a)
  rw [update_timestamp_ok ar (q.nodes _ q.cur) hm] at eu
  obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj_ff eu)
  exact hyp a _ a1 eu0 (asidOff_ut E P hcs hn m) (userUt_of_P1 E P m)

end

/-! ## The bridge-layout witness -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- **`K` is the bridge layout of a state with `EntryInvA ∧ PlaceA`** (module docstring). -/
def LayW (K : KLayout) : Prop :=
  ∃ (s : S) (H : Heap) (Cs OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (n : Nat),
    K = layoutA H (L.ksb s) n OS U ∧ EntryInvA st H Cs OS U Ac Pp Tb Lv s ∧ PlaceA st H OS U Pp s ∧
      (∀ c : U64, c ∈ Cs ↔ c.val < n) ∧ n ≤ 128

theorem LayW.of {H : Heap} {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {s : S} {n : Nat}
    (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) : LayW st (layoutA H (L.ksb s) n OS U) :=
  ⟨s, H, Cs, OS, U, Ac, Pp, Tb, Lv, n, rfl, E, P, hcs, hn⟩

/-- **The layout facts of a bridge layout**: `RegionOK`, `UserOK`, `VmLayA`, `RegionOKX`, and user words lie in no
region. -/
theorem LayW.lay {K : KLayout} (h : LayW st K) :
    RegionOK K ∧ Fl4ProofsA64.P2.E2E.UserOK K ∧ VmLayA K ∧ RegionOKX K ∧ ∀ b ∈ K.user, region K b = .none := by
  obtain ⟨s, H, Cs, OS, U, Ac, Pp, Tb, Lv, n, rfl, E, P, hcs, hn⟩ := h
  exact ⟨(serLay_of_P1 E P hcs hn).1, (serLay_of_P1 E P hcs hn).2, vmLayA_of_P1 E P hcs hn,
    regionOKX_of_P1 E P hcs hn, userNone_of_P1 E P hcs hn fun _ h => h⟩

/-- **The layout half of `Fl4Step.ser`** [J] (J4) at a serial exit whose layout is a bridge layout. -/
theorem ser_of_LayW {K : KLayout} (h : LayW st K) : RegionOK K ∧ Fl4ProofsA64.P2.E2E.UserOK K :=
  ⟨h.lay.1, h.lay.2.1⟩

/-- **This core's node words are no user words** at a bridge layout, wherever `StLay` holds (`StPremA.nu` [J]). -/
theorem LayW.nodeNU {K : KLayout} (h : LayW st K) {T Scs : Set U64} {Z : U64 → Nat} {s : S}
    (hl : StLay K st T Scs Z s) : ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ∉ K.user := fun o ho hu => by
  have e := h.lay.2.2.2.2 _ hu
  rw [hl.nd o ho] at e
  cases e

end

/-! ## The syscall path with `SlNUK` discharged -/

section sl
open Fl4ProofsA64.P2.PathObl (SlNUK SlPreB SlEntJ SlHereJ SlAccK SlRS SlWS SlDS sl_localPathG2)
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **`SlNUK`** [J] at a state with `EntryInvA ∧ PlaceA`, for a bridge layout with that state's kernel-state base. -/
theorem slNUK_at {H : Heap} {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {s : S}
    (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s) {ksb : U64} (hk : L.ksb s = ksb)
    (n : Nat) : SlNUK (L := L) (layoutA H ksb n OS U) s := by
  subst hk
  obtain ⟨a, b, c⟩ := slNUK_of_P1 E P
  exact ⟨a, b, c⟩

/-- **The syscall local path at the bridge layout, `ReadOnce` discharged** (`sl_localPathG2` with its layout
premises from `slLay_of_P1` at `s0` and `hNk` from `slNUK_at`); `hEP`: every `Pre` state has `EntryInvA ∧ PlaceA`
over the layout's ghosts `H`, `OS`, `U` and the kernel-state base of `s0` (S1a). The path premises (`hPE`, `hEj`,
`hHj`, `hAk`, `huf`) as in `sl_localPathG2`. -/
noncomputable def sl_localPathA2 (ar : machine.Arch A) (hSt : P0.StoreTotal st) (hA : P0.ArchTotal ar)
    {H : Heap} {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {s0 : S} {n : Nat}
    {Locks : S → U64 → Prop} {m0 : U64 → U64} {k : I64} {found : U64 × U64} {Ω Sg : Set U64}
    (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s0) (Pl : PlaceA st H OS U Pp s0)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (hm : Fl4ProofsA64.P2.E2E.MasksWr st) (a0 : A)
    {P : S → Prop}
    (hPE : ∀ s, P s → SlPreB (st := st) ar (layoutA H (L.ksb s0) n OS U) Locks m0 k found H.tcbs Cs Ω U Sg
      H.replies H.scs H.ntfns Ac H H.scBits s)
    (hEj : ∀ s, P s → SlEntJ (st := st) (layoutA H (L.ksb s0) n OS U) Locks found s)
    (hHj : ∀ s, P s → SlHereJ (st := st) (layoutA H (L.ksb s0) n OS U) H.scBits H.scs found s)
    (hAk : ∀ s, P s → SlAccK (st := st) ar (layoutA H (L.ksb s0) n OS U) Locks found s)
    (huf : ∀ s b v, P s → b ∈ (layoutA H (L.ksb s0) n OS U).user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        SlRS (st := st) (layoutA H (L.ksb s0) n OS U) Locks (L.wr s b v) =
          SlRS (st := st) (layoutA H (L.ksb s0) n OS U) Locks s ∧
        SlWS (st := st) (layoutA H (L.ksb s0) n OS U) Locks (L.wr s b v) =
          SlWS (st := st) (layoutA H (L.ksb s0) n OS U) Locks s ∧
        SlDS (L := L) (L.wr s b v) = SlDS (L := L) s)
    (hEP : ∀ s, P s → L.ksb s = L.ksb s0 ∧ ∃ (Ac' Pp' Tb' : Set U64) (Lv' : U64 → Nat),
      EntryInvA st H Cs OS U Ac' Pp' Tb' Lv' s ∧ PlaceA st H OS U Pp' s) :
    Fl4ProofsA64.P2.E2E.LocalPath (OwnMap.own (layoutA H (L.ksb s0) n OS U))
      (OwnMap.cls (layoutA H (L.ksb s0) n OS U)) (OwnMap.ko (layoutA H (L.ksb s0) n OS U) m0)
      (· ∈ (layoutA H (L.ksb s0) n OS U).user) :=
  sl_localPathG2 ar hSt hA (slLay_of_P1 E Pl hcs hn).1 (slLay_of_P1 E Pl hcs hn).2.1
    (slLay_of_P1 E Pl hcs hn).2.2.1 hm (slLay_of_P1 E Pl hcs hn).2.2.2.1 (slLay_of_P1 E Pl hcs hn).2.2.2.2 a0
    hPE hEj hHj hAk huf fun s hs => by
      obtain ⟨hk, _Ac, _Pp, _Tb, _Lv, E', P'⟩ := hEP s hs
      exact slNUK_at E' P' hk n

end sl

/-! ## The slots and the top -/

section fam
open Fl4ProofsA64.P2.E2EA
open Fl4Proofs.P2.Serial (Cfg Init ArmInv NoLoc RunAll)
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **The VM-fault slot at bridge layouts**: `VmFPremA` with its layout field `lay` supplied by `LayW` (the
record's other fields `mA`, `uf` [J] as there). -/
def vmFSlotS : SlotA (VmFArgA S) where
  Prem i K m := LayW st K ∧ (VmLayA K → VmFPremA st ar i K m)
  path i K m hK hU h := (vmFSlotA st ar hA hm).path i K m hK hU (h.2 h.1.lay.2.2.1)

/-- **The `TCB_SetTimer` slot at bridge layouts**: `StPremA` with its layout field `nu` supplied by `LayW`
(`eu` [J], `lk` [P] as there). -/
def stSlotS : SlotA (StArgA S) where
  Prem i K m := LayW st K ∧
    ((∀ s, StEnt K st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.target s → ∀ o : U64, o.val < 4288 →
      L.nodeAt s (L.cpu s) o ∉ K.user) → StPremA st i K m)
  path i K m hK hU h := (stSlotA st ar hA hm).path i K m hK hU (h.2 fun _ hE => h.1.nodeNU hE.lay)

/-- **FL4's local-path family at bridge layouts** (`fl4LocA` with `vmFSlotS`, `stSlotS`). -/
def fl4LocS : Fl4LocA (VmFArgA S) Empty Empty (StArgA S) (IrqArgA S) Empty where
  vmF := vmFSlotS st ar hA hm
  vmR := SlotA.none
  io := SlotA.none
  st := stSlotS st ar hA hm
  irq := irqSlotA st ar hA hm
  sl := SlotA.none

/-- **FL4 (AArch64) end to end at the bridge layout** (module docstring): `serializable_fl4_localGA` over
`fl4LocS`, the boot layout `K0 = layoutA …` of a boot state `σ0` with `EntryInvA ∧ PlaceA` (for `RegionOK K0`,
`UserOK K0`). -/
theorem serializable_fl4_localS {s0 s : Cfg U64 U64 U64 U64} {K : KLayout} {σ0 : S} {H : Heap}
    {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {n : Nat}
    (h0 : Init s0) (hA0 : ArmInv s0) (E0 : EntryInvA st H Cs OS U Ac Pp Tb Lv σ0) (Pl0 : PlaceA st H OS U Pp σ0)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (hM0 : E2E.Maps (layoutA H (L.ksb σ0) n OS U) s0)
    (h : E2E.Exec ((fl4LocS st ar hA hm).paths (fl4DfltA st ar hm)) s0 (layoutA H (L.ksb σ0) n OS U) s K)
    (hq : NoLoc s) : RunAll s.log s0.mem s.mem :=
  serializable_fl4_localGA _ _ h0 hA0 (serLay_of_P1 E0 Pl0 hcs hn).1 (serLay_of_P1 E0 Pl0 hcs hn).2 hM0 h hq

/-- **Starting the VM-fault slot from `EntryInvA ∧ PlaceA`** at `σ` (`VmPre` from `vmPre_of_P1`). -/
theorem vmFSlotS_startAt {i : VmFArgA S} {H : Heap} {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {n : Nat}
    {m : U64 → U64} {σ : S} (E : EntryInvA st H Cs OS U Ac Pp Tb Lv σ) (P : PlaceA st H OS U Pp σ)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128)
    {hK : RegionOK (layoutA H (L.ksb σ) n OS U)} {hU : E2E.UserOK (layoutA H (L.ksb σ) n OS U)}
    (hr : VmLayA (layoutA H (L.ksb σ) n OS U) → VmFPremA st ar i (layoutA H (L.ksb σ) n OS U) m)
    (a : A) (hP : VmPre st ar (layoutA H (L.ksb σ) n OS U) i.T i.Cs i.Ω i.U i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac
      i.Locks σ)
    {c : U64} {hs : U64 → Prop} {μ : U64 → U64} (hc : L.cpu σ = c) (hl : i.Locks σ = hs)
    (hμ : ∀ x, Aligned x → x ∉ (layoutA H (L.ksb σ) n OS U).user → L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((fl4LocS st ar hA hm).paths (fl4DfltA st ar hm) (.vmF i) (layoutA H (L.ksb σ) n OS U) m
      hK hU) c hs μ q :=
  SlotA.startAt (fl4DfltA st ar hm) (vmFSlotS st ar hA hm) (hK := hK) (hU := hU)
    (show LayW st _ ∧ _ from ⟨LayW.of E P hcs hn, hr⟩) σ a hP hc hl hμ

/-- **Starting the `TCB_SetTimer` slot from `EntryInvA ∧ PlaceA`** at `σ` (P1's sets; `StEnt` from `stEnt_of_P1`,
given `pre`, `aff` (J5) and the target). -/
theorem stSlotS_startAt {nn : I64} {target : U64} {H : Heap} {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {n : Nat} {lk : S → U64 → Prop} {m : U64 → U64} {σ : S}
    (E : EntryInvA st H Cs OS U Ac Pp Tb Lv σ) (P : PlaceA st H OS U Pp σ)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128)
    {hK : RegionOK (layoutA H (L.ksb σ) n OS U)} {hU : E2E.UserOK (layoutA H (L.ksb σ) n OS U)}
    (hr : (∀ s, StEnt (layoutA H (L.ksb σ) n OS U) st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits
        Ac target s → ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ∉ (layoutA H (L.ksb σ) n OS U).user) →
      StPremA st ⟨nn, target, H.tcbs, Cs, H.omega, H.frame, H.replies, H.scs, H.ntfns, Ac, H, H.scBits, lk⟩
        (layoutA H (L.ksb σ) n OS U) m)
    (a : A) (hpre : StPre st H.scs σ)
    (haff : ∀ t ∈ H.tcbs, L.mem σ (scA t) ≠ 0#u64 → L.mem σ (scCoreA (L.mem σ (scA t))) = L.mem σ (affA t))
    (htg : target ∈ H.tcbs)
    {c : U64} {hs : U64 → Prop} {μ : U64 → U64} (hc : L.cpu σ = c) (hl : lk σ = hs)
    (hμm : ∀ x, Aligned x → x ∉ (layoutA H (L.ksb σ) n OS U).user → L.mem σ x = m x)
    (hμ : ∀ x, Aligned x → x ∉ (layoutA H (L.ksb σ) n OS U).user → L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((fl4LocS st ar hA hm).paths (fl4DfltA st ar hm)
      (.st ⟨nn, target, H.tcbs, Cs, H.omega, H.frame, H.replies, H.scs, H.ntfns, Ac, H, H.scBits, lk⟩)
      (layoutA H (L.ksb σ) n OS U) m hK hU) c hs μ q :=
  SlotA.startAt (fl4DfltA st ar hm) (stSlotS st ar hA hm) (hK := hK) (hU := hU)
    (show LayW st _ ∧ _ from ⟨LayW.of E P hcs hn, hr⟩) σ a
    (show StEntK _ st _ _ _ _ _ _ _ _ _ _ _ _ σ from ⟨stEnt_of_P1 E P hcs hn hpre haff htg, hμm⟩) hc hl hμ

/-- **Starting the timer-interrupt slot from `EntryInvA ∧ PlaceA`** at `σ` (P1's sets, `Ω = OmegaA`; `IrqEnt` from
`irqEnt_of_P1`, given `rv` (J2) and `aff` (J5)). -/
theorem irqSlotA_startAtP1 {irq : U64} {pl : localtimer.TimerIrqPlan} {H : Heap} {Cs OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {n : Nat} {lk : S → U64 → Prop} {m : U64 → U64} {σ : S}
    (E : EntryInvA st H Cs OS U Ac Pp Tb Lv σ) (P : PlaceA st H OS U Pp σ)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128)
    {hK : RegionOK (layoutA H (L.ksb σ) n OS U)} {hU : E2E.UserOK (layoutA H (L.ksb σ) n OS U)}
    (hr : IrqPremA st ar ⟨irq, pl, H.tcbs, Cs, OmegaA H (L.ksb σ), H.frame, H.replies, H.scs, H.ntfns, Ac, H,
      H.scBits, lk⟩ (layoutA H (L.ksb σ) n OS U) m)
    (a : A) (hrv : L.mem σ (runVcpuA (L.curW σ)) = 0#u64)
    (haff : ∀ t ∈ H.tcbs, L.mem σ (scA t) ≠ 0#u64 → L.mem σ (scCoreA (L.mem σ (scA t))) = L.mem σ (affA t))
    {c : U64} {hs : U64 → Prop} {μ : U64 → U64} (hc : L.cpu σ = c) (hl : lk σ = hs)
    (hμm : ∀ x, Aligned x → x ∉ (layoutA H (L.ksb σ) n OS U).user → L.mem σ x = m x)
    (hμ : ∀ x, Aligned x → x ∉ (layoutA H (L.ksb σ) n OS U).user → L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((fl4LocS st ar hA hm).paths (fl4DfltA st ar hm)
      (.irq ⟨irq, pl, H.tcbs, Cs, OmegaA H (L.ksb σ), H.frame, H.replies, H.scs, H.ntfns, Ac, H, H.scBits, lk⟩)
      (layoutA H (L.ksb σ) n OS U) m hK hU) c hs μ q :=
  SlotA.startAt (fl4DfltA st ar hm) (irqSlotA st ar hA hm) (hK := hK) (hU := hU) hr σ a
    (show IrqEntM _ st _ _ _ _ _ _ _ _ _ _ _ _ σ from ⟨irqEnt_of_P1 E P hcs hn hrv haff, hμm⟩) hc hl hμ

end fam

end

end Fl4ProofsA64.P2.S1b
