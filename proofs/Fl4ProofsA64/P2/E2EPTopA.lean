/-
# P2 (AArch64 integration, P2-A64X gen 22): **the `ownP` top over the nine slots** (`serializable_fl4_localVP`)

The Architect's ruling of 05:59Z, step 3 (route (b)): the AArch64 top restated at `KLayoutP` / `ownP` (`P2/E2EPA.lean`'s
chain), its local paths the nine slots of `serializable_fl4_localVXb` (`P2/E2EFl4VXS.lean`), each cut off the PTE
words and lifted: the six route-C slots (VM fault, VM ReplyRecv, `TCB_SetTimer`, the timer interrupt, syscall_local,
NBWait) by `SlotCPG` (`P2/E2EPCutVA.lean`) with their `*_cutOKP`, the three `vq` slots (`ARMVCPURun` exit, VM timer,
`arm_vm_entry_ready`) by `cutLiftP` with their `AvoidP` (`P2/CutVxP.lean`, `P2/CutVtP.lean`, `P2/CutVqP.lean`).

* **`EpochAP K e`** [J] (A64-S1A + A64-Boot), the epoch contract at `KLayoutP` (`EpochA` extended, the allowed top
  restatement): `EpochA K.toKLayoutV e` and the contract conjuncts, each a [J] obligation for A64-S1A + A64-Boot:
  - `RegionOKP K` (PTE words are region `.none`, in no VCPU; `regionOKP_empty` at `K.ptes = ∅`),
  - `UserOKP K` (PTE words are aligned, no user words; `userOKP_empty`),
  - `KsNoEA (· ∈ K.ptes)` (no PTE word in the kernel-state globals `[ksb, ksb + 223488)`; `ksNoEA_empty`),
  - `TabNoEA (· ∈ K.ptes) K.ksb e` (no ASID-table word, and no pool word of a nonzero table entry at `e`, is a PTE
    word; `tabNoEA` at `K.ptes = ∅` is trivial).
  The contract's PageMap / Delete-with-PTE conjuncts (`K.ptes = ptesR K e`, `VsLayA`, `VcKsA`, `VcTabA`) belong to
  A64I's definitions, which are not on this branch until its gen-12 tip is merged (a later step); none of the nine
  slots reads them, so they join `EpochAP` with the PTE-writing slots. `EpochAP.rok`: `ROKP`.
* **The epoch→entry carry**: `gateEpPA_ks` (`KsNoEA` from the epoch), `ksNoEAt_carry` (its entry form at a state
  whose base is the layout's, `L.ksb s = K.ksb`: `VBase.kb` on the `vq` paths, `LayWbAt.ksb` on the route-C ones),
  `EpochA.tabW` (the ASID table's words at the epoch layout: aligned, no user words, region `.none`, in no VCPU) and
  **`tabNoEA_carry`** (`TabNoEA` at the entry: the table's words are gate words off the PTEs, so the entry agrees with
  the epoch on them, and the pools they name are the epoch's).
* `CutOKG.withC` / `AvoidE.restrictC` / `LocalPath.restrictC`: a cut obligation needing a layout fact `C` holds of
  the path whose entry condition also asks `C` (here `C := KsNoEA`, a fact of the epoch, so a start carries it).
* The slot instances: `vmFSlotP`, `rrSlotP`, `stSlotP`, `irqSlotP`, `slSlotP`, `nbwSlotP` (`SlotCPG`, the
  `fl4LocVB` slot with its `*_cutOKP`, entry condition `VQT` / `VQK` / `VQTK` / `VQ` ∧ `KsNoEA`); **`SlotVqP`**
  (a `vq` slot at the rule-9 layouts: its premise record, its `ownV` path, its `AvoidP` given `KsNoEA`), `.lift`,
  `.sum`; `vxSlotP`, `vtSlotP` (over `GateEpPA (EpochAP st)`, Architect 06:27Z), `vreSlotP`, `vqSlotP`.
* **`fl4LocPB`**: the nine slots as one `PathsPA` family; **`serializable_fl4_localVP`**: `serializable_e2ePA` at
  `EpochAP st`. `serializable_fl4_localVXb` (the `ownV` top) stays as it is.

Premises of `serializable_fl4_localVP`: at the start `Init`, `ArmInv`, `EpochAP st K0 s0.mem` [J], the ghost maps
(`MapsPA`); per core step `Fl4StepPA` (`arm`, `start` [P], `ser` [J] with `EpochAP` at the serial state); per hardware
step `HwStepPA` [P]; per slot its record's (`*PremVB`, `VxPremVB`, `VtPremVB`, `VrePremVB`, unchanged). **No [W].**
New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.CutVxP
import Fl4ProofsA64.P2.CutNbwP
import Fl4ProofsA64.P2.CutSlP
import Fl4ProofsA64.P2.CutRrP
import Fl4ProofsA64.P2.E2EFl4VXS
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2EA
open Fl4ProofsA64.P2.AvoidWA
open Fl4ProofsA64.P2.OwnMap (KLayout region fld own)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV InVcpu vmapV)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP RegionOKP UserOKP ownP ownP_off ko_pte)
open Fl4ProofsA64.P2.E2EPA (GateEpPA ROKP PathsPA MapsPA ExecPA SlotCPG CutOKG AvoidE AvoidP serializable_e2ePA)
open Fl4Proofs.P2.Serial (Owner ClsOwner Cfg Init ArmInv NoLoc RunAll)

noncomputable section
open Classical

/-! ## The epoch contract at `KLayoutP` and its carry to an entry -/

section ep
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **[J] (A64-S1A + A64-Boot) the epoch contract at `KLayoutP`** (module docstring): `EpochA` and the rule-9
conjuncts `RegionOKP`, `UserOKP`, `KsNoEA`, `TabNoEA` at the epoch memory. -/
def EpochAP (K : KLayoutP) (e : U64 → U64) : Prop :=
  EpochA st K.toKLayoutV e ∧ RegionOKP K ∧ UserOKP K ∧ KsNoEA (· ∈ K.ptes) K.toKLayout ∧
    TabNoEA (· ∈ K.ptes) K.ksb e

variable {st}

theorem EpochAP.rok {K : KLayoutP} {e : U64 → U64} (h : EpochAP st K e) : ROKP K := ⟨h.2.1, h.2.2.1⟩

/-- `KsNoEA` at an entry state with the epoch data (it is a fact of the layout). -/
theorem gateEpPA_ks {K : KLayoutP} {s : S} (G : GateEpPA st (EpochAP st) K s) : KsNoEA (· ∈ K.ptes) K.toKLayout :=
  let ⟨_, h, _⟩ := G
  h.2.2.2.1

/-- **`KsNoEAt` at an entry state whose kernel base is the layout's.** -/
theorem ksNoEAt_carry {K : KLayoutP} {s : S} (G : GateEpPA st (EpochAP st) K s) (hkb : K.ksb = L.ksb s) :
    KsNoEAt (· ∈ K.ptes) (L.ksb s) := by
  rw [← hkb]; exact gateEpPA_ks G

/-- **The ASID table's words at an epoch layout** are aligned, no user words, region `.none` and in no VCPU (S1b's
`asidTab_of_P1` / `ubTab` at the epoch's typing state, `EpochA.tabV`). -/
theorem EpochA.tabW {K : KLayoutV} {e : U64 → U64} (h : EpochA st K e) {hi : U64} (hhi : hi.val < 128) :
    Aligned (atAF K.ksb hi) ∧ atAF K.ksb hi ∉ K.user ∧ region K.toKLayout (atAF K.ksb hi) = .none ∧
      ¬ ∃ v, InVcpu K v (atAF K.ksb hi) := by
  obtain ⟨τ, H, Cs, OS, U, Ac, Pp, Tb, Vc, Ub, Lv, n, m, hKe, EI, PL, UB, hcs, hn, hVH, -⟩ := h
  have tA := S1b.asidTab_of_P1 (Sl := OS) (U := ∅) EI.nil PL.nil hcs hn fun _ h => h
  subst hKe
  exact ⟨(tA hi hhi).2, S1b.ubTab EI PL UB hhi, (tA hi hhi).1,
    fun ⟨v, hv, hw⟩ => EpochA.tabV EI PL hVH hhi v hv hw⟩

/-- **`TabNoEA` at an entry state with the epoch data whose kernel base is the layout's** (module docstring). -/
theorem tabNoEA_carry {K : KLayoutP} {s : S} (G : GateEpPA st (EpochAP st) K s) (hkb : K.ksb = L.ksb s) :
    TabNoEA (· ∈ K.ptes) (L.ksb s) (L.mem s) := by
  obtain ⟨e, ⟨hE, -, -, -, hT⟩, hg⟩ := G
  rw [← hkb]
  intro hi hhi
  obtain ⟨ha, hu, hr, hv⟩ := hE.tabW hhi
  have hp := (hT hi hhi).1
  have ag : L.mem s (atAF K.ksb hi) = e (atAF K.ksb hi) := by
    refine hg _ ?_ ha hu
    have hns : ¬ OwnMapV.Special K.toKLayoutV (atAF K.ksb hi) := by
      rintro (hv' | ⟨t', hr', -⟩)
      · exact hv hv'
      · rw [hr] at hr'; cases hr'
    show ownP K e _ = .gate
    rw [ownP_off hp, OwnMapV.ownV_off hns]
    simp only [OwnMap.own, hr]
  exact ⟨hp, fun lo hlo hne => by rw [ag] at hne ⊢; exact (hT hi hhi).2 lo hlo hne⟩

/-- A state of which `K` is the bridge layout has `K`'s kernel base. -/
theorem LayWbAt.ksb {Vc : Set U64} {K : KLayout} {x : S} (h : LayWbAt st Vc K x) : K.ksb = L.ksb x := by
  obtain ⟨H, Cs, OS, U, Ac, Pp, Tb, Lv, n, Ub, rfl, -⟩ := h
  rfl

end ep

/-! ## Obligations needing a layout fact, at an entry condition asking it -/

section withC
variable {ow : (U64 → U64) → U64 → Owner U64 U64} {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64}
  {User : U64 → Prop}

theorem _root_.Fl4ProofsA64.P2.E2EPA.CutOKG.withC {Ex : U64 → Prop} {K : KLayout} {Vc : Set U64}
    {vcpuOf : U64 → U64} {P : E2E.LocalPath (own K) cls ko User} {Qe : P.S → Prop} {C : Prop}
    (h : C → CutOKG Ex K Vc vcpuOf P Qe) : CutOKG Ex K Vc vcpuOf P (fun s => Qe s ∧ C) where
  ds s x hp hq := (h hq.2).ds s x hp hq.1
  acc s a r hp hq := (h hq.2).acc s a r hp hq.1
  dec s a r hp hq := (h hq.2).dec s a r hp hq.1
  prog st' N σ g a := by
    obtain ⟨s, ⟨hp, hq, hc⟩, hA⟩ := g
    exact (h hc).prog st' N σ ⟨s, ⟨hp, hq⟩, hA⟩ a
  vqU s b v hp hq hb ha := ⟨(h hq.2).vqU s b v hp hq.1 hb ha, hq.2⟩

/-- `P` with its entry states narrowed to `Pre ∧ C` for a state-free `C`. -/
def _root_.Fl4ProofsA64.P2.E2E.LocalPath.restrictC (P : E2E.LocalPath ow cls ko User) (C : Prop) :
    E2E.LocalPath ow cls ko User :=
  P.restrict (fun s => P.Pre s ∧ C) (fun _ h => h.1)
    (fun s b v E hb hba => by letI := P.L; exact ⟨(P.side.user_free s b v E.1 hb hba).1, E.2⟩)

theorem _root_.Fl4ProofsA64.P2.E2EPA.AvoidE.restrictC {E : U64 → Prop} {P : E2E.LocalPath ow cls ko User}
    {C : Prop} (h : C → AvoidE E P) : AvoidE E (P.restrictC C) where
  acc s a r hs hq := (h hs.2).acc s a r hs.1 hq
  dec s a r hs hq := (h hs.2).dec s a r hs.1 hq
  prog st' N σ g a := by
    obtain ⟨s, ⟨hp, hc⟩, hA⟩ := g
    exact (h hc).prog st' N σ ⟨s, hp, hA⟩ a

end withC

/-! ## The `vq` slots at the rule-9 layouts -/

/-- **A `vq` slot at the rule-9 layouts** (module docstring): a premise record, an `ownV` path and its `AvoidP`
given `KsNoEA`. -/
structure SlotVqP (ν : Type) : Type 1 where
  Prem : ν → KLayoutV → (U64 → U64) → Prop
  path : ∀ j (K : KLayoutP) m (hK : ROKP K), Prem j K.toKLayoutV m →
    E2E.LocalPath (ownV K.toKLayoutV) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user)
  av : ∀ j (K : KLayoutP) m (hK : ROKP K) (h : Prem j K.toKLayoutV m), KsNoEA (· ∈ K.ptes) K.toKLayout →
    AvoidP K (path j K m hK h)

/-- The slot's paths with `KsNoEA` in their entry condition, PTE-cut and lifted (`cutLiftP`), completed by the empty
path. -/
def SlotVqP.lift {ν : Type} (D : DfltA) (Y : SlotVqP ν) : PathsPA ν :=
  fun j K m hK => if h : Y.Prem j K.toKLayoutV m then
      E2EPA.LocalPath.cutLiftP hK.1 hK.2 (fun x hx => ko_pte hK.1 hx m)
        ((Y.path j K m hK h).restrictC (KsNoEA (· ∈ K.ptes) K.toKLayout)) (AvoidE.restrictC (Y.av j K m hK h))
    else LocalPath.void D (OwnMap.ko_aligned hK.1.base.base hK.2.base.base m)

/-- **Two `vq` slots side by side.** -/
def SlotVqP.sum {ν μ : Type} (X : SlotVqP ν) (Y : SlotVqP μ) : SlotVqP (ν ⊕ μ) where
  Prem j K m := Sum.elim (fun a => X.Prem a K m) (fun b => Y.Prem b K m) j
  path
    | .inl a, K, m, hK, h => X.path a K m hK h
    | .inr b, K, m, hK, h => Y.path b K m hK h
  av
    | .inl a, K, m, hK, h => X.av a K m hK h
    | .inr b, K, m, hK, h => Y.av b K m hK h

/-! ## The nine slots -/

section slots
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- The VM-fault slot of `fl4LocVB`. -/
abbrev vmFXB : SlotCA vmapV (VmFArgA S) :=
  (vmFSlotVA st ar hA hm vmapV).via (VmFPremVB st ar vmapV) (fun _ _ _ h => h.toA hA hm)

/-- **The VM-fault slot at the rule-9 layouts** (`vm_cutOKP`, entry condition `VQT ∧ KsNoEA`). -/
def vmFSlotP : SlotCPG (VmFArgA S) where
  X := vmFXB st ar hA hm
  Qe i K m hK h s := VQT K.toKLayout K.vcpus K.vcpuOf (· ∈ K.ptes)
    ((vmFXB st ar hA hm).path i K.toKLayoutV m hK.v h) s ∧ KsNoEA (· ∈ K.ptes) K.toKLayout
  E i K m hK h := CutOKG.withC fun hks =>
    have h' := h.toA hA hm
    vm_cutOKP ar hK.1 hks hA (vmapV.base _ hK.v) (vmapV.user _ hK.v) h'.base.lay (addr := i.addr) (code := i.code)
      hm h'.base.mA h'.base.uf h'.vc.tt h'.vc.vqU (vmapV.vn _ hK.v)

/-- The VM ReplyRecv slot of `fl4LocVB`. -/
abbrev rrXB : SlotCA vmapV (RrArgA S) :=
  (rrSlotVA st ar hA hm vmapV).via (RrPremVB st ar vmapV) (fun _ _ _ h => h.toA)

/-- **The VM ReplyRecv slot at the rule-9 layouts** (`rr_cutOKP`, `VQT ∧ KsNoEA`). -/
def rrSlotP : SlotCPG (RrArgA S) where
  X := rrXB st ar hA hm
  Qe i K m hK h s := VQT K.toKLayout K.vcpus K.vcpuOf (· ∈ K.ptes)
    ((rrXB st ar hA hm).path i K.toKLayoutV m hK.v h) s ∧ KsNoEA (· ∈ K.ptes) K.toKLayout
  E i K m hK h := CutOKG.withC fun hks =>
    have h' := h.toA
    rr_cutOKP ar hK.1 hks hA (vmapV.base _ hK.v) (vmapV.user _ hK.v) (rptr := i.rptr) (ep := i.ep) hm h'.hmA h'.huf
      ⟨vmapV.vn _ hK.v, h'.vc.tt, h'.vc.vqU⟩

/-- The `TCB_SetTimer` slot of `fl4LocVB`. -/
abbrev stXB : SlotCA vmapV (StArgA S) :=
  (stSlotVA st ar hA hm vmapV).via (StPremVB st vmapV) (fun _ _ _ h => h.toA)

/-- **The `TCB_SetTimer` slot at the rule-9 layouts** (`st_cutOKP`, `VQK ∧ KsNoEA`). -/
def stSlotP : SlotCPG (StArgA S) where
  X := stXB st ar hA hm
  Qe i K m hK h s := VQK K.toKLayout K.vcpus K.vcpuOf (· ∈ K.ptes)
    ((stXB st ar hA hm).path i K.toKLayoutV m hK.v h) s ∧ KsNoEA (· ∈ K.ptes) K.toKLayout
  E i K m hK h := CutOKG.withC fun hks =>
    have h' := h.toA
    st_cutOKP ar i.n hK.1 hks hA (vmapV.base _ hK.v) (vmapV.user _ hK.v) hm h'.base.eu h'.base.lk h'.base.nu
      (vmapV.vn _ hK.v) h'.vc.tt h'.vc.vqU

/-- The timer-interrupt slot of `fl4LocVB`. -/
abbrev irqXB : SlotCA vmapV (IrqArgA S) :=
  (irqSlotVA st ar hA hm vmapV).via (IrqPremVB st vmapV) (fun _ _ _ h => h.toA)

/-- **The timer-interrupt slot at the rule-9 layouts** (`irq_cutOKP`, `VQTK ∧ KsNoEA`). -/
def irqSlotP : SlotCPG (IrqArgA S) where
  X := irqXB st ar hA hm
  Qe i K m hK h s := VQTK K.toKLayout K.vcpus K.vcpuOf (· ∈ K.ptes)
    ((irqXB st ar hA hm).path i K.toKLayoutV m hK.v h) s ∧ KsNoEA (· ∈ K.ptes) K.toKLayout
  E i K m hK h := CutOKG.withC fun hks =>
    have h' := h.toA
    irq_cutOKP ar hK.1 hks hA (vmapV.base _ hK.v) (vmapV.user _ hK.v) hm h'.eu h'.lk h'.pl h'.ol h'.ub h'.sl
      h'.vc.rve (vmapV.vn _ hK.v) h'.vc.vqU

/-- The syscall_local slot of `fl4LocVB`. -/
abbrev slXB : SlotCA vmapV (SlArgA S A) :=
  (slSlotVA st ar hA hm vmapV).via (SlPremVB st ar vmapV) (fun _ _ _ h => h.toA)

/-- **The syscall_local slot at the rule-9 layouts** (`sl_cutOKP`, `VQT ∧ KsNoEA`). -/
def slSlotP : SlotCPG (SlArgA S A) where
  X := slXB st ar hA hm
  Qe i K m hK h s := VQT K.toKLayout K.vcpus K.vcpuOf (· ∈ K.ptes)
    ((slXB st ar hA hm).path i K.toKLayoutV m hK.v h) s ∧ KsNoEA (· ∈ K.ptes) K.toKLayout
  E i K m hK h := CutOKG.withC fun hks =>
    have h' := h.toA
    sl_cutOKP ar hK.1 hK.2 hks h'.hSt hA (vmapV.base _ hK.v) h'.hX (vmapV.user _ hK.v) hm h'.hSe h'.hUu i.a0
      (fun _ e => e.1) (fun _ e => e.2.1) (fun _ e => e.2.2.1) (fun _ e => e.2.2.2) h'.huf h'.vc.nuk
      ⟨vmapV.vn _ hK.v, h'.vc.vu, h'.vc.vqU⟩

/-- The NBWait slot of `fl4LocVB`. -/
abbrev nbwXB : SlotCA vmapV (NbwArgA S) :=
  (nbwSlotVA st ar hA hm vmapV).via (NbwPremVB st vmapV) (fun _ _ _ h => h.toA)

/-- **The NBWait slot at the rule-9 layouts** (`nbw_cutOKP`, `VQ ∧ KsNoEA`). -/
def nbwSlotP : SlotCPG (NbwArgA S) where
  X := nbwXB st ar hA hm
  Qe i K m hK h s := VQ K.toKLayout K.vcpus K.vcpuOf ((nbwXB st ar hA hm).path i K.toKLayoutV m hK.v h) s ∧
    KsNoEA (· ∈ K.ptes) K.toKLayout
  E i K m hK h := CutOKG.withC fun hks =>
    have h' := h.toA
    (nbw_cutOKP ar hK.1 hks hA (vmapV.base _ hK.v) (vmapV.user _ hK.v) h'.hLA i.number i.n hm (fun _ e => e)
      h'.hmA h'.huf ⟨vmapV.vn _ hK.v, h'.vc.vqU⟩).toG

/-- **The `ARMVCPURun` exit slot at the rule-9 layouts** (`vxa_localPathP`, `vxa_avoidP`). -/
def vxSlotP : SlotVqP (VxArgA S) where
  Prem j K m := VxPremVB st ar j K m
  path _ K _ hK h := vxa_localPathP st ar hA hm hK.v h.toA
  av _ _ _ hK h hks := vxa_avoidP st ar hA hm hK.1 hks hK.v h.toA

/-- **The VM-timer slot at the rule-9 layouts** (`vt_localPathP` over `GateEpPA (EpochAP st)`, `vt_avoidP`). -/
def vtSlotP : SlotVqP (VtArgA S) where
  Prem j K m := VtPremVB st j K m
  path _ _ _ hK h := vt_localPathP ar hm hA (EpochAP st) (fun _ _ h => h.1) hK.1 hK.2.base h
  av _ _ _ hK h hks := vt_avoidP ar hm hA (EpochAP st) (fun _ _ h => h.1) hK.1 hks hK.2.base h

/-- **The `arm_vm_entry_ready` slot at the rule-9 layouts** (`vre_localPathX`, `vre_avoidP`). -/
def vreSlotP : SlotVqP (VreArgA S) where
  Prem j K m := VrePremVB st j K m
  path _ _ _ hK h := vre_localPathX ar hm hK.1.base hK.2.base h
  av _ _ _ hK h _ := vre_avoidP ar hm hK.1 hK.1.base hK.2.base h

/-- **The `vq` slots at the rule-9 layouts** (`vqSlotVB`'s three). -/
def vqSlotP : SlotVqP (VxArgA S ⊕ (VtArgA S ⊕ VreArgA S)) :=
  (vxSlotP st ar hA hm).sum ((vtSlotP st ar hA hm).sum (vreSlotP st ar hm))

/-- The index of the nine slots. -/
abbrev LocIdxP (S A : Type) : Type :=
  VmFArgA S ⊕ RrArgA S ⊕ StArgA S ⊕ IrqArgA S ⊕ SlArgA S A ⊕ NbwArgA S ⊕
    (VxArgA S ⊕ (VtArgA S ⊕ VreArgA S))

/-- **The nine slots as one `ownP` family** (module docstring). -/
def fl4LocPB : PathsPA (LocIdxP S A) := fun i =>
  let D := fl4DfltA st ar hm
  match i with
  | .inl i => (vmFSlotP st ar hA hm).lift D i
  | .inr (.inl i) => (rrSlotP st ar hA hm).lift D i
  | .inr (.inr (.inl i)) => (stSlotP st ar hA hm).lift D i
  | .inr (.inr (.inr (.inl i))) => (irqSlotP st ar hA hm).lift D i
  | .inr (.inr (.inr (.inr (.inl i)))) => (slSlotP st ar hA hm).lift D i
  | .inr (.inr (.inr (.inr (.inr (.inl i))))) => (nbwSlotP st ar hA hm).lift D i
  | .inr (.inr (.inr (.inr (.inr (.inr j))))) => (vqSlotP st ar hA hm).lift D j

/-- **FL4 (AArch64) end to end under rules 7, 8 and 9 over the nine slots** (module docstring; Architect 05:59Z,
step 3): where an execution of FL4 at `KLayoutP` / `ownP` with the epoch contract `EpochAP` reaches a state with no
local path in progress, memory is the serial run of the completed entries. Premises: `Init`, `ArmInv`,
`EpochAP st K0 s0.mem` [J], `MapsPA`; the execution's (`Fl4StepPA`: `start` [P], `ser` [J]; `HwStepPA` [P]); the
slots' records. No [W]. -/
theorem serializable_fl4_localVP {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : EpochAP st K0 s0.mem) (hM0 : MapsPA K0 s0)
    (h : ExecPA (EpochAP st) (fl4LocPB st ar hA hm) s0 K0 s K) (hq : NoLoc s) : RunAll s.log s0.mem s.mem :=
  serializable_e2ePA _ h0 hA0 hB0.rok hM0 hB0 h hq

end slots

end

end Fl4ProofsA64.P2.E2EVA
