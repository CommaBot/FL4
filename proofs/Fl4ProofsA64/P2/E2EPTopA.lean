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
  - (gen 24, new) `K.ptes = ptesR K e` (A64I's reachability convention at the epoch memory),
  - (gen 24, new) `VsLayA K Pp Tb Lv σ` with `0 ∉ Tb` at a state `σ` agreeing with `e` on the aligned non-user words
    (A64I's `PmVs` shape at the epoch; A64-S1A takes `σ` = `EpochA`'s typing state).
  `EpochAP.rok`: `ROKP`. A64I's [J]s `VcKsA` / `VcTabA` are lemmas of `EpochA` (`EpochA.vcKs`, `EpochA.vcTab`).
* (gen 24) **A64I's entry facts from the epoch data**: `gateEp_of_gateEpPA` (A64I's `GateEp`, `m1 := e`: a `GateW` word
  is `GateOnly (ownP K) e`; [P] `CurUnbound` from the start), **`pmVs_of_gateEpPA`** (A64I's `PmVs` at the entry: the
  words `VsTy` reads, the ASID-table words, the pools' words and the tables' words below level 3, are gate words off
  the PTEs, so the entry agrees with the epoch's `VsLayA` state on them; `asW_entry`, `vsTy_congrG`),
  `pmPreG_of_gateEpPA`, `prePA_of_gateEpPA`.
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
* (gen 24) **`pmSlotP`** / **`delSlotP`**: A64I's `pm_localPathA` / `inv_localPathPA` (already `ownP` paths: no cut,
  no lift; `hK` / `hU` from `ROKP`) under their records `PmPremP` / `DelPremP` (A64I's integration [J]s `hbuf`, `huf`,
  and `hcdt`, as they are), index `InvArgP`. A64I's `GateEp` stays inside its leaf modules: the slots' starts take
  the epoch data `GateEpPA (EpochAP st)` (`P2/E2EPStartA.lean`).
* (gen 26, Architect 11:50Z) **`huf` of the two PTE slots discharged**: `EpochA.userLay` (the epoch's user-word
  facts, `UserLayA`, `P2/HufPA.lean`), `pmVs_wrUA`, **`pm_hufPA`** (A64I's `PmHufG`), **`del_hufPA`** (`DelPteHufA`),
  from the records' [P] `rd` (`LkKernelReadsA`) and [P] `cs` (the index's cores below 128). The records `PmPremP` /
  `DelPremP` are now structures: `hbuf` [J] (discharged gen 28), `hcdt` [J] (Delete, discharged gen 27), `rd` [P], `cs` [P], `ep` (a pure layout-existence
  witness `∃ e, EpochAP st K e`: no new conjunct, no [J] debt, discharged at every start as `⟨e, hep⟩`).
* (gen 27, Architect 13:04Z) **`hcdt` of the Delete-with-PTE slot discharged**: A64I's `PrePA` carries the entry's
  CDT links `CdtAt` (last conjunct), so `InvCdtJ` at `PrePA` is `invCdtJ_prePA`; the field is removed from
  `DelPremP`. A user write keeps `CdtAt` (**`cdtAt_wrUA`**, in `del_hufPA`); a start derives it from P1's `MdbLk ∧
  NullLk` at the slot set (`P2/E2EPStartA.lean`, `cdtAt_of_mdb`), as Boot proves them at w0 / w1.
* (gen 28, Architect 13:39Z) **`hbuf` of the two PTE slots discharged**: A64I's `PmPreG` / `PrePA` carry the entry's
  IPC-buffer placement `InvBufJ8` (last conjunct), so `hbuf` is **`invBufJ8_pmPreG`** / `invBufJ8_prePA`; the field is
  removed from `PmPremP` and `DelPremP`, which now have **no [J] field**. A user write keeps it (**`invBufJ8_wrUA`**,
  in `pm_hufPA` / `del_hufPA`); a start derives it (**`invBufJ8_of_bufU`**) from the new [J] start fact **`BufU`**
  (`bufU`, A64-S1A: every thread's IPC buffer lies in the user words, P1's `BufOK`).
* **`fl4LocPB`**: the eleven slots (gen 22's nine, gen 24's PageMap and Delete-with-PTE) as one `PathsPA` family; **`serializable_fl4_localVP`**: `serializable_e2ePA` at
  `EpochAP st`. `serializable_fl4_localVXb` (the `ownV` top) stays as it is.

Premises of `serializable_fl4_localVP`: at the start `Init`, `ArmInv`, `EpochAP st K0 s0.mem` [J], the ghost maps
(`MapsPA`); per core step `Fl4StepPA` (`arm`, `start` [P], `ser` [J] with `EpochAP` at the serial state); per hardware
step `HwStepPA` [P]; per slot its record's (`*PremVB`, `VxPremVB`, `VtPremVB`, `VrePremVB`, unchanged; gen 24:
`PmPremP`, `DelPremP`; gen 26: their [J]s are `hbuf` and `hcdt` only, `huf` discharged, with [P] `rd`, [P] `cs` and
the layout-existence witness `ep`; gen 27: `hcdt` discharged, the only [J] left is `hbuf`; gen 28: `hbuf` discharged,
no [J] field left; the starts take the [J] start fact `bufU`). **No [W].** Gen 24: `EpochAP` restated in place (two conjuncts added, last), `LocIdxP` /
`fl4LocPB` extended; the statement text of `serializable_fl4_localVP` is unchanged.
-/
import Fl4ProofsA64.P2.CutVxP
import Fl4ProofsA64.P2.CutNbwP
import Fl4ProofsA64.P2.CutSlP
import Fl4ProofsA64.P2.CutRrP
import Fl4ProofsA64.P2.E2EFl4VXS
import Fl4ProofsA64.P2.InvPmLPG8
import Fl4ProofsA64.P2.InvDelPteLPA
import Fl4ProofsA64.P2.HufPA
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
open Fl4ProofsA64.P2.E2EP (ptesR VsLayA GateEp GateW gateW_of_region GateAgT ptesR_subT page_ne vsW_ptw vsW_atW PmVs
  PmPreG PrePA VcKsA VcTabA PmQF PmEx PmRoot PmHufG DelPteHufA pm_localPathA inv_localPathPA CdtAt invCdtJ_prePA
  invBufJ8_prePA PrePAL CdtAtL DelPteHufAL
  walk_wrUA pmEx_wrUA pmRoot_wrUA invPlanD_mapUA invPlanD_delUA ownP_wrUA gateEp_userWr PmRSU PmWSU PmRS PmWS
  InvRSPA InvWSPA IoRSPV IoRSPA IoWSPA)
open Fl4ProofsA64.P2.S1b (KernDetA LkKernelReadsA)

noncomputable section
open Classical

/-! ## The epoch contract at `KLayoutP` and its carry to an entry -/

section ep
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **[J] (A64-S1A + A64-Boot) the epoch contract at `KLayoutP`** (module docstring): `EpochA` and the rule-9
conjuncts `RegionOKP`, `UserOKP`, `KsNoEA`, `TabNoEA` at the epoch memory; (gen 24) A64I's reachability convention
`K.ptes = ptesR K e` and the VSpace layout `VsLayA` (with no table at `0`, A64I's `PmVs` shape) at a state agreeing
with `e` on the aligned non-user words. -/
def EpochAP (K : KLayoutP) (e : U64 → U64) : Prop :=
  EpochA st K.toKLayoutV e ∧ RegionOKP K ∧ UserOKP K ∧ KsNoEA (· ∈ K.ptes) K.toKLayout ∧
    TabNoEA (· ∈ K.ptes) K.ksb e ∧ K.ptes = ptesR K e ∧
    ∃ (σ : S) (Pp Tb : Set U64) (Lv : U64 → Nat), VsLayA st K Pp Tb Lv σ ∧ 0#u64 ∉ Tb ∧
      ∀ x, Aligned x → x ∉ K.user → L.mem σ x = e x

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
  obtain ⟨e, ⟨hE, -, -, -, hT, -, -⟩, hg⟩ := G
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

/-- **`VcKsA` from the epoch** (A64I's [J] `VcKsA`, a lemma of `EpochA`): P1's VCPU typing at the epoch's typing state
(`UbA.vty.ks`) and the VCPUs' alignment (`vxLay_Ub`'s `vA`). -/
theorem EpochA.vcKs {K : KLayoutV} {e : U64 → U64} (h : EpochA st K e) : VcKsA K := by
  obtain ⟨σ, H, Cs, OS, U, Ac, Pp, Tb, Vc, Ub, Lv, n, m, rfl, E, P, W, hcs, hn, -, -⟩ := h
  exact ⟨W.vty.ks, (S1b.vxLay_Ub E P W hcs hn m).vA⟩

/-- **`VcTabA` from the epoch** (A64I's [J] `VcTabA`, a lemma of `EpochA`): `EpochA.tabW`'s VCPU part. -/
theorem EpochA.vcTab {K : KLayoutV} {e : U64 → U64} (h : EpochA st K e) : VcTabA K :=
  fun _ hhi v hv hw => (h.tabW hhi).2.2.2 ⟨v, hv, hw⟩

/-- **A64I's `GateEp` from the epoch data** (Architect 10:46Z, the bridge; `m1 := e`): the epoch's convention
`K.ptes = ptesR K e`, and a `GateW` word is `GateOnly (ownP K) e` (it is the gate's at every memory), so the entry
agrees with `e` on it. `CurUnbound` is the start's [P] (A64I's `GateEp.ub`). -/
theorem gateEp_of_gateEpPA {Q : KLayoutP → (U64 → U64) → Prop} (hQ : ∀ K e, Q K e → K.ptes = ptesR K e)
    {K : KLayoutP} {s : S} (G : GateEpPA st Q K s) (hub : CurUnbound K.vcpuOf (L.curW s)) : GateEp st K s := by
  obtain ⟨e, hq, hg⟩ := G
  exact ⟨hub, e, hQ K e hq, fun x hx ha hu => hg x (hx e) ha hu⟩

/-- An ASID-table offset `o` of the kernel-state block at `kb` is the table entry `j = (o - 772352) / 8`. -/
theorem asW_entry {kb o : U64} (hk : kb.val + 773376 ≤ 2 ^ 64) (h1 : 772352 ≤ o.val) (h2 : o.val < 773376)
    (h3 : o.val % 8 = 0) :
    ∃ j : U64, j.val < 128 ∧ (core.num.U64.wrapping_add kb o).val = kb.val + 772352 + 8 * j.val ∧
      (atAF kb j).val = (core.num.U64.wrapping_add kb o).val := by
  have hv : (⟨BitVec.ofNat 64 ((o.val - 772352) / 8)⟩ : U64).val = (o.val - 772352) / 8 := by
    show (BitVec.ofNat 64 ((o.val - 772352) / 8)).toNat = _
    simp; omega
  obtain ⟨j, hj⟩ : ∃ j : U64, j.val = (o.val - 772352) / 8 := ⟨_, hv⟩
  have hw : (core.num.U64.wrapping_add kb o).val = kb.val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  refine ⟨j, by omega, by omega, ?_⟩
  rw [hw]
  unfold atAF
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits, hj]; omega

/-- **`VsTy` read off the words it reads**: the ASID-table words, the pools' words and the words of the tables below
level 3 (`desc` reads no leaf table). -/
theorem vsTy_congrG {kb : U64} {Pp Tb : Set U64} {Lv : U64 → Nat} {s s' : S} (h : VsTy st kb Pp Tb Lv s')
    (ha : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 →
      L.mem s (core.num.U64.wrapping_add kb o) = L.mem s' (core.num.U64.wrapping_add kb o))
    (hp : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s (core.num.U64.wrapping_add p o) = L.mem s' (core.num.U64.wrapping_add p o))
    (ht : ∀ p ∈ Tb, Lv p < 3 → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s (core.num.U64.wrapping_add p o) = L.mem s' (core.num.U64.wrapping_add p o)) :
    VsTy st kb Pp Tb Lv s where
  tbl o h1 h2 h3 := by rw [ha o h1 h2 h3]; exact h.tbl o h1 h2 h3
  pool p hp' o h1 h2 := by rw [hp p hp' o h1 h2]; exact h.pool p hp' o h1 h2
  desc p hp' hl o h1 h2 := by rw [ht p hp' hl o h1 h2]; exact h.desc p hp' hl o h1 h2

/-- **A64I's [J] `PmVs` at an entry state from the epoch data** (stop-first check of gen 24: `VsTy` reads only gate
words). The epoch's `VsLayA` conjunct holds at a state `σ` agreeing with `e` on the kernel words; every word `VsTy`
reads (the ASID-table words, the pools' words, the words of the tables below level 3) is region `.none`, no user
word, in no VCPU (`VsLayA.tab` / `.gate`, `VcTabA` from the epoch) and no PTE word (a convention word is a leaf
table's, `ptesR_subT`; pages are disjoint, `page_ne`; the table is no table word, `VsLayA.asw`), hence `GateW`, so the
entry agrees with `e`, hence with `σ`, there. The entry's base is the layout's (`hkb`). -/
theorem pmVs_of_gateEpPA {K : KLayoutP} {s : S} (G : GateEpPA st (EpochAP st) K s) (hkb : K.ksb = L.ksb s) :
    PmVs st K s := by
  obtain ⟨e, ⟨hE, -, -, -, -, hpt, σ, Pp, Tb, Lv, hV, h0, hσ⟩, hg⟩ := G
  have hag : GateAgT st K Pp Tb e σ :=
    ⟨fun b hb _ => hσ b (vsW_ptw hV hb).1 (hV.gate b hb).2.1,
     fun i => hσ _ (vsW_atW (m1 := e) hV i).1.1 (vsW_atW (m1 := e) hV i).1.2.2⟩
  have hleaf : ∀ b ∈ K.ptes, ∃ q ∈ Tb, Lv q = 3 ∧ ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧
      b = core.num.U64.wrapping_add q o := by
    intro b hb; rw [hpt] at hb; exact ptesR_subT hV hag b hb
  have key : ∀ b, region K.toKLayout b = .none → b ∉ K.ptes → (¬ ∃ v, InVcpu K.toKLayoutV v b) →
      Aligned b → b ∉ K.user → L.mem s b = L.mem σ b := fun b hr hp hv ha hu =>
    (hg b (gateW_of_region hr hp hv e) ha hu).trans (hσ b ha hu).symm
  have hpg : ∀ p, p ∈ Pp ∨ p ∈ Tb → (p ∈ Tb → Lv p < 3) → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s (core.num.U64.wrapping_add p o) = L.mem σ (core.num.U64.wrapping_add p o) := by
    intro p hp hl o ho h8
    have hb : PtW (Pp ∪ Tb) (core.num.U64.wrapping_add p o) := ⟨p, hp, o, ho, h8, rfl⟩
    obtain ⟨hr, hu, hv⟩ := hV.gate _ hb
    refine key _ hr ?_ hv (vsW_ptw hV hb).1 hu
    intro hpe
    obtain ⟨q, hq, hq3, o', ho', -, e'⟩ := hleaf _ hpe
    refine page_ne hV hp (Or.inr hq) ?_ ho ho' e'
    rintro rfl
    rcases hp with hp | hp
    · exact hV.pt _ hp hq
    · have := hl hp; omega
  have hks := hV.ksf
  have ha : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 →
      L.mem s (core.num.U64.wrapping_add K.ksb o) = L.mem σ (core.num.U64.wrapping_add K.ksb o) := by
    intro o h1 h2 h3
    obtain ⟨j, hj, hjv, hat⟩ := asW_entry hks.2 h1 h2 h3
    obtain ⟨hr, hu⟩ := hV.tab _ ⟨j, hj, hjv⟩
    refine key _ hr ?_ ?_ ?_ hu
    · intro hpe
      obtain ⟨q, hq, -, o', ho', h8', e'⟩ := hleaf _ hpe
      exact hV.asw _ ⟨q, Or.inr hq, o', ho', h8', e'⟩ ⟨j, hj, hjv⟩
    · rintro ⟨v, hv, h1', h2'⟩
      refine hE.vcTab j hj v hv ?_
      show _ ≤ _ ∧ _ < _
      rw [hat]
      exact ⟨h1', h2'⟩
    · unfold Aligned; rw [hjv]; have := hks.1; omega
  exact ⟨Pp, Tb, Lv,
    { hV with
      ty := vsTy_congrG hV.ty ha (fun p hp => hpg p (Or.inl hp) (fun h => absurd h (hV.pt p hp)))
        (fun p hp hl => hpg p (Or.inr hp) (fun _ => hl))
      ksb := hkb.symm }, h0⟩

/-- **The PageMap path's `PmPreG` at a start with the epoch data** (Architect 10:46Z): A64I's `GateEp` by the bridge,
`PmVs` by `pmVs_of_gateEpPA` (the entry's base from `IoPre.kb`), `VcKsA` / `VcTabA` from `EpochA`; the start gives
the rest (`InvJA`, `PmQF`, `PmEx`, `PmRoot`, and [P] `CurUnbound`; gen 28: the entry's buffer placement `InvBufJ8`,
`invBufJ8_of_bufU`). -/
theorem pmPreG_of_gateEpPA {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP}
    {m : U64 → U64} {s : S} (G : GateEpPA st (EpochAP st) K s) (hJ : InvJA (L := L) K.toKLayout s)
    (hQ : PmQF st Cs Ω Sg Ac Locks p K m s) (hub : CurUnbound K.vcpuOf (L.curW s)) (hEx : PmEx st p s)
    (hRt : PmRoot st p s) (hbj : InvBufJ8 st K.toKLayout s) : PmPreG st Cs Ω Sg Ac Locks p K m s :=
  let ⟨_, hE, _⟩ := G
  ⟨⟨hJ, hQ, gateEp_of_gateEpPA (fun _ _ h => h.2.2.2.2.2.1) G hub⟩, hEx, hRt, pmVs_of_gateEpPA G hQ.1.1.1.kb,
    hE.1.vcKs, hE.1.vcTab, hbj⟩

/-- **The Delete-with-PTE path's `PrePA` at a start with the epoch data**: as `pmPreG_of_gateEpPA`; the start gives
`InvJA`, `InvQFP`, [P] `CurUnbound` and (gen 27) the entry's CDT links `CdtAt` (`cdtAt_of_mdb`, from P1's `MdbLk ∧
NullLk`, `P2/E2EPStartA.lean`), (gen 28) the entry's buffer placement `InvBufJ8` (`invBufJ8_of_bufU`). -/
theorem prePA_of_gateEpPA {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP}
    {m : U64 → U64} {s : S} (G : GateEpPA st (EpochAP st) K s) (hJ : InvJA (L := L) K.toKLayout s)
    (hQ : InvQFP st Cs Ω Sg Ac Locks p K.toKLayout m s) (hub : CurUnbound K.vcpuOf (L.curW s))
    (hcd : CdtAt st K.toKLayout s) (hbj : InvBufJ8 st K.toKLayout s) :
    PrePA st Cs Ω Sg Ac Locks p K m s :=
  let ⟨_, hE, _⟩ := G
  ⟨hJ, hQ, gateEp_of_gateEpPA (fun _ _ h => h.2.2.2.2.2.1) G hub, pmVs_of_gateEpPA G hQ.1.1.1.kb,
    hE.1.vcKs, hE.1.vcTab, hcd, hbj⟩

/-- (P2-Sync gen 5) **The Delete-with-PTE path's `PrePAL` at a start with the epoch data** (`prePA_of_gateEpPA`
with the entry's CDT links at the locked slots, `CdtAtL`). -/
theorem prePAL_of_gateEpPA {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP}
    {m : U64 → U64} {s : S} (G : GateEpPA st (EpochAP st) K s) (hJ : InvJA (L := L) K.toKLayout s)
    (hQ : InvQFP st Cs Ω Sg Ac Locks p K.toKLayout m s) (hub : CurUnbound K.vcpuOf (L.curW s))
    (hcd : CdtAtL st K.toKLayout (Locks s) s) (hbj : InvBufJ8 st K.toKLayout s) :
    PrePAL st Cs Ω Sg Ac Locks p K m s :=
  let ⟨_, hE, _⟩ := G
  ⟨hJ, hQ, gateEp_of_gateEpPA (fun _ _ h => h.2.2.2.2.2.1) G hub, pmVs_of_gateEpPA G hQ.1.1.1.kb,
    hE.1.vcKs, hE.1.vcTab, hcd, hbj⟩

/-- A state of which `K` is the bridge layout has `K`'s kernel base. -/
theorem LayWbAt.ksb {Vc : Set U64} {K : KLayout} {x : S} (h : LayWbAt st Vc K x) : K.ksb = L.ksb x := by
  obtain ⟨H, Cs, OS, U, Ac, Pp, Tb, Lv, n, Ub, rfl, -⟩ := h
  rfl

/-! ### (gen 26) `huf` of the two PTE slots -/

/-- **The epoch's user-word layout facts** (`UserLayA`, `P2/HufPA.lean`): a user word of the bridge layout at `Ub`
is a P1 `UsrW` word over the canonical sets with every core below 128 (`VcTy.usr` at the typing state; a node of a
core `< 128` lies in `[ksb + 223488, ksb + 772352)`, inside the kernel-state block, which `UbA.ksU` keeps `Ub` off),
off the notifications (`UbA.nt`), an `omega` word (`UbA.ub`), off the kernel-state block; at most 128 cores. -/
theorem EpochA.userLay {K : KLayoutV} {e : U64 → U64} (h : EpochA st K e) : UserLayA st K.toKLayout := by
  obtain ⟨σ, H, Cs, OS, U, Ac, Pp, Tb, Vc, Ub, Lv, n, m, rfl, E, P, W, hcs, hn, -, -⟩ := h
  refine ⟨fun b hb X hX => ?_, W.nt, W.ub, W.ksU, hn⟩
  have u := (W.vty.usr b hb).ksb hX
  refine ⟨⟨u.out.1, u.out.2.1, fun c hc => ?_⟩, u.eps, u.sg, u.ks, u.sc⟩
  have hc' : c.val < 128 := hc
  have hX' : L.ksb X = L.ksb σ := hX
  simp only [LawfulStore.nodeBase, hX']
  rcases W.ksU b hb with h | h <;> omega

/-- **`VsLayA` across a user write**: `VsTy` reads only the ASID-table words and the pools' and tables' words
(`vsTy_congrG`), none a user word (`VsLayA.tab`, `vsW_ptw`). -/
theorem pmVs_wrUA {K : KLayoutP} {Pp Tb : Set U64} {Lv : U64 → Nat} {s : S} {b : U64}
    (hV : VsLayA st K Pp Tb Lv s) (hb : b ∈ K.user) (hba : Aligned b) (v : U64) :
    VsLayA st K Pp Tb Lv (L.wr s b v) := by
  have hks := hV.ksf
  have hw : ∀ p, p ∈ Pp ∨ p ∈ Tb → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem (L.wr s b v) (core.num.U64.wrapping_add p o) = L.mem s (core.num.U64.wrapping_add p o) :=
    fun p hp o ho h8 =>
      have w := vsW_ptw hV (⟨p, hp, o, ho, h8, rfl⟩ : PtW (Pp ∪ Tb) (core.num.U64.wrapping_add p o))
      mem_wr_ne' hba w.1 (fun e => w.2.2 (e ▸ hb))
  exact { hV with
    ty := vsTy_congrG hV.ty
      (fun o h1 h2 h3 => by
        obtain ⟨j, hj, hjv, -⟩ := asW_entry hks.2 h1 h2 h3
        exact mem_wr_ne' hba (by unfold Aligned; rw [hjv]; have := hks.1; omega)
          (fun e => (hV.tab _ ⟨j, hj, hjv⟩).2 (e ▸ hb)))
      (fun p hp o h1 h2 => hw p (Or.inl hp) o h1 h2) (fun p hp _ o h1 h2 => hw p (Or.inr hp) o h1 h2)
    ksb := by rw [L.ksb_wr]; exact hV.ksb }

/-- (gen 28) **`InvBufJ8` across a user write**: the current thread is kept (`cur_wrUA`), and the three words its
`lookup_ipc_buffer` reads (`IPC_BUFFER` at TCB+3512, the buffer cap slot at TCB+64 / +72) are TCB words, none of them
the written `UsrW` word (`usr_tcb`), so the lookup answers alike (`lookup_ipc_buffer_same`). -/
theorem invBufJ8_wrUA {Cs Ω Sg Ac : Set U64} {K : KLayout} {s : S} {b : U64} (U : UserLayA st K)
    (P : IoPre st K K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac s)
    (h : InvBufJ8 st K s) (hb : b ∈ K.user) (v : U64) : InvBufJ8 st K (L.wr s b v) := by
  have u := U.usr b hb s P.kb.symm
  have hI : IbSame (L := L) s (L.wr s b v) (L.curW s) := by
    refine ⟨S1b.usr_tcb u P.tp P.cT (o := 3512#u64) (by simp) (by simp) v, ?_, ?_⟩
    · rw [sbWordA_eq]; exact S1b.usr_tcb u P.tp P.cT (o := 64#u64) (by simp) (by simp) v
    · rw [sbWordA8_eq]; exact S1b.usr_tcb u P.tp P.cT (o := 72#u64) (by simp) (by simp) v
  intro b' hl
  rw [(cur_wrUA U P hb v).1, lookup_ipc_buffer_same hI] at hl
  exact h b' hl

variable (st) in
/-- **`bufU`** [J] (A64-S1A, a start fact; P2-A64X gen 28, Architect 13:39Z): the IPC buffer of every thread of `T`
lies in the user words `U`: for each `t ∈ T`, `lookup_ipc_buffer` (as the kernel calls it for a receiver) answers a
buffer whose 128 words are `U` words (P1's `BufOK`, the second half of P1's `BufAt`). A64-S1A discharges it on its own
branch (P1's `lookup_bufIn` places the buffer inside the frame its buffer cap names; that the frames named by the
`OS` buffer caps are user frames, `⊆ Ub`, is the S1A fact). Tagged [J]; not an `EpochAP` conjunct. -/
def BufU (T U : Set U64) (s : S) : Prop :=
  ∀ t ∈ T, msg.lookup_ipc_buffer st s true t ⦃ b => BufOK U b ⦄

/-- (gen 28) **The entry's `InvBufJ8` from [J] `bufU`**: the caller is a thread of the layout, so its buffer's 128
words are user words (`bufU`), and every user word is aligned (a P1 `UsrW` word, `UserLayA.usr`). -/
theorem invBufJ8_of_bufU {K : KLayout} {s : S} (U : UserLayA st K) (hks : L.ksb s = K.ksb)
    (hc : L.curW s ∈ K.heap.tcbs) (hB : BufU st K.heap.tcbs K.user s) : InvBufJ8 st K s := by
  intro b hl hb0 i hi
  have h := hB _ hc
  rw [hl] at h
  have hw := (WP.spec_ok _).1 h hb0 i hi
  exact ⟨(U.usr _ hw s hks).out.1, hw⟩

/-- (gen 28) **`InvBufJ8` at `PmPreG`** (the former [J] `hbuf` of `PmPremP`): `PmPreG`'s last conjunct. -/
theorem invBufJ8_pmPreG {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP}
    {m : U64 → U64} : ∀ s, PmPreG st Cs Ω Sg Ac Locks p K m s → InvBufJ8 st K.toKLayout s :=
  fun _ hE => hE.2.2.2.2.2.2

/-- **A64I's `PmHufG` discharged** (Architect 11:50Z): at a layout with the epoch's `UserLayA`, the index's cores
below 128 ([P] `cs`) and the locks determined off the user words (from [P] `rd`, `kd_of_kernelReadsU`), a user write
keeps `PmPreG` (`IoQ` by `ioQ_wrUA`, the plan by `invPlanD_mapUA`, the lookup by `invLk_wrUA`, `GateEp` by
`gateEp_userWr`, `PmEx` / `PmRoot` / `PmVs` by `pmEx_wrUA` / `pmRoot_wrUA` / `pmVs_wrUA`; `InvJA`, `VcKsA`, `VcTabA`
are state-free; gen 28: `InvBufJ8` by `invBufJ8_wrUA`), the locks, `PmRSU` / `PmWSU` (`ownP` reads no user word) and
`IoDS`. -/
theorem pm_hufPA {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP}
    {μ : U64 → U64} (U : UserLayA st K.toKLayout) (hK : RegionOKP K) (hU : UserOKP K) (hcs : ∀ c ∈ Cs, c.val < 128)
    (kd : ∀ s, KernDetA (L := L) K.user Locks s) : PmHufG st Cs Ω Sg Ac Locks p K μ := by
  intro s b v hE hb hba
  obtain ⟨⟨hJ, ⟨⟨hio, hpd, harm, hlks⟩, hlk0⟩, hG⟩, hEx, hRt, ⟨Pp, Tb, Lv, hV, h0⟩, hks, hvt, hbj⟩ := hE
  have hq : PmQF st Cs Ω Sg Ac Locks p K μ s := ⟨⟨hio, hpd, harm, hlks⟩, hlk0⟩
  have P := hio.1
  have el := (kd s).wr hb hba v
  have ecur := (cur_wrUA U P hb v).1
  obtain ⟨m1, he, hag⟩ := hG.agT hV hvt
  obtain ⟨efind, epe, -⟩ := walk_wrUA hV hag he hb hba v
  have eoP := ownP_wrUA (L := L) (s := s) hK hU hb hba v
  refine ⟨⟨⟨⟨hJ.regionOK, hJ.userOK, hJ.ioLayA, hJ.slots0⟩, ⟨⟨ioQ_wrUA U hcs hio hb v,
      invPlanD_mapUA U hq hEx hb hba v efind epe, ?_, ?_⟩, invLk_wrUA U P hlk0 hb v⟩,
      gateEp_userWr hG hb hba ecur⟩, pmEx_wrUA U P hEx hb v, pmRoot_wrUA P hEx hRt hb hba v efind,
      ⟨Pp, Tb, Lv, pmVs_wrUA hV hb hba v, h0⟩, hks, hvt, invBufJ8_wrUA U P hbj hb v⟩, el, ?_, ?_, ?_⟩
  · intro t info ht hi
    rw [cur_thread_ok, ecur] at ht
    obtain rfl := (ok_inj_ff ht).symm
    rw [msgInfo_wrUA P hb hba v] at hi
    exact harm _ info (cur_thread_ok s) hi
  · intro i x hi hx
    rw [el]
    exact hlks i x hi hx
  · funext y; simp only [PmRSU, PmRS, RPerm, GateOnly, eoP, el, L.cpu_wr]
  · funext y; simp only [PmWSU, PmWS, WPerm, eoP, el, L.cpu_wr]
  · funext y; simp only [IoDS, ecur, L.cpu_wr, nodeAt_wr]

/-- (P2-Sync gen 5) **`CdtAtL` across a user write** (gen 27's `cdtAt_wrUA` at the locked slots `Lk`): a slot's `PREV` / `NEXT` words are no user words
(`IoPre.slotW_nuUA`), so the write keeps them. -/
theorem cdtAtL_wrUA {Lk : U64 → Prop} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout} {s : S} {b : U64}
    (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) (h : CdtAtL st K Lk s) (hb : b ∈ K.user) (hba : Aligned b) (v : U64) :
    CdtAtL st K Lk (L.wr s b v) := by
  intro sl hsl hl
  have h8 := P.lay.slot8 sl hsl
  have hf := P.lay.slotf sl hsl
  have hvP : (core.num.U64.wrapping_add sl layout.cte.PREV).val = sl.val + 16 := by
    simp [core.num.U64.wrapping_add_val_eq, layout.cte.PREV, U64.size_def, U64.numBits]; omega
  have hvN : (core.num.U64.wrapping_add sl layout.cte.NEXT).val = sl.val + 24 := by
    simp [core.num.U64.wrapping_add_val_eq, layout.cte.NEXT, U64.size_def, U64.numBits]; omega
  have eP : L.mem (L.wr s b v) (core.num.U64.wrapping_add sl layout.cte.PREV) =
      L.mem s (core.num.U64.wrapping_add sl layout.cte.PREV) :=
    mem_wr_ne' hba (by unfold Aligned; omega) (fun e => P.slotW_nuUA hsl ⟨by omega, by omega⟩ (e ▸ hb))
  have eN : obj.Slot.next st sl (L.wr s b v) = obj.Slot.next st sl s := by
    have e : L.mem (L.wr s b v) (core.num.U64.wrapping_add sl layout.cte.NEXT) =
        L.mem s (core.num.U64.wrapping_add sl layout.cte.NEXT) :=
      mem_wr_ne' hba (by unfold Aligned; omega) (fun e => P.slotW_nuUA hsl ⟨by omega, by omega⟩ (e ▸ hb))
    simp only [obj.Slot.next, obj.Slot.next_word, lift, bind_ok, L.read_eq, e]
  rw [eP, eN]; exact h sl hsl hl

/-- (gen 27) **`CdtAt` across a user write**: a slot's `PREV` / `NEXT` words are no user words
(`IoPre.slotW_nuUA`), so the write keeps them. -/
theorem cdtAt_wrUA {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout} {s : S} {b : U64}
    (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) (h : CdtAt st K s) (hb : b ∈ K.user) (hba : Aligned b) (v : U64) :
    CdtAt st K (L.wr s b v) :=
  fun sl hsl => cdtAtL_wrUA (Lk := fun _ => True) P h.toL hb hba v sl hsl trivial

/-- (P2-Sync gen 5) **`DelPteHufAL` discharged**, as `del_hufPA` (`CdtAtL` by `cdtAtL_wrUA`, the locks kept).
(Gen 26) **A64I's `DelPteHufA` discharged** (Architect 11:50Z): as `pm_hufPA` for `PrePA` (the plan by
`invPlanD_delUA`: every `small_page_entry` is kept, `walk_wrUA`; gen 27: `CdtAt` by `cdtAt_wrUA`; gen 28: `InvBufJ8` by
`invBufJ8_wrUA`), the sets `InvRSPA` / `InvWSPA` (`own` reads no user word, the current thread kept). -/
theorem del_hufPAL {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP}
    {μ : U64 → U64} (U : UserLayA st K.toKLayout) (hcs : ∀ c ∈ Cs, c.val < 128)
    (kd : ∀ s, KernDetA (L := L) K.user Locks s) : DelPteHufAL st Cs Ω Sg Ac Locks p K μ := by
  intro s b v hE hb hba
  obtain ⟨hJ, ⟨⟨hio, hpd, harm, hlks⟩, hlk0⟩, hG, ⟨Pp, Tb, Lv, hV, h0⟩, hks, hvt, hcd, hbj⟩ := hE
  have hqf : InvQFP st Cs Ω Sg Ac Locks p K.toKLayout μ s := ⟨⟨hio, hpd, harm, hlks⟩, hlk0⟩
  have P := hio.1
  have el := (kd s).wr hb hba v
  have ecur := (cur_wrUA U P hb v).1
  obtain ⟨m1, he, hag⟩ := hG.agT hV hvt
  obtain ⟨-, -, espe⟩ := walk_wrUA hV hag he hb hba v
  have eo : own K.toKLayout (L.mem (L.wr s b v)) = own K.toKLayout (L.mem s) :=
    own_wr_user hJ.regionOK hJ.userOK hb hba
  refine ⟨⟨⟨hJ.regionOK, hJ.userOK, hJ.ioLayA, hJ.slots0⟩, ⟨⟨ioQ_wrUA U hcs hio hb v,
      invPlanD_delUA U hqf hb hba v espe, ?_, ?_⟩, invLk_wrUA U P hlk0 hb v⟩,
      gateEp_userWr hG hb hba ecur, ⟨Pp, Tb, Lv, pmVs_wrUA hV hb hba v, h0⟩, hks, hvt, (by rw [el]; exact cdtAtL_wrUA P hcd hb hba v),
      invBufJ8_wrUA U P hbj hb v⟩, el,
      ?_, ?_, ?_⟩
  · intro t info ht hi
    rw [cur_thread_ok, ecur] at ht
    obtain rfl := (ok_inj_ff ht).symm
    rw [msgInfo_wrUA P hb hba v] at hi
    exact harm _ info (cur_thread_ok s) hi
  · intro i x hi hx
    rw [el]
    exact hlks i x hi hx
  · funext y; simp only [InvRSPA, IoRSPV, IoRSPA, IoRS, NoGuestO, RPerm, GateOnly, eo, el, L.cpu_wr, ecur]
  · funext y; simp only [InvWSPA, IoWSPA, IoWS, WPerm, eo, el, L.cpu_wr]
  · funext y; simp only [IoDS, ecur, L.cpu_wr, nodeAt_wr]

/-- **A64I's `DelPteHufA` discharged** (Architect 11:50Z): as `pm_hufPA` for `PrePA` (the plan by
`invPlanD_delUA`: every `small_page_entry` is kept, `walk_wrUA`; gen 27: `CdtAt` by `cdtAt_wrUA`; gen 28: `InvBufJ8` by
`invBufJ8_wrUA`), the sets `InvRSPA` / `InvWSPA` (`own` reads no user word, the current thread kept). -/
theorem del_hufPA {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP}
    {μ : U64 → U64} (U : UserLayA st K.toKLayout) (hcs : ∀ c ∈ Cs, c.val < 128)
    (kd : ∀ s, KernDetA (L := L) K.user Locks s) : DelPteHufA st Cs Ω Sg Ac Locks p K μ := by
  intro s b v hE hb hba
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, -, a8⟩, r⟩ := del_hufPAL U hcs kd s b v hE.toL hb hba
  exact ⟨⟨a1, a2, a3, a4, a5, a6, cdtAt_wrUA hE.2.1.1.1.1 hE.2.2.2.2.2.2.1 hb hba v, a8⟩, r⟩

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

/-! ## The PageMap and Delete-with-PTE slots (A64I's `ownP` paths, Architect 10:46Z) -/

/-- The arguments of a PageMap or Delete-with-PTE slot: the path's sets, the glue's locks, the syscall number and the
plan. -/
structure InvArgP (S : Type) where
  Cs : Set U64
  Ω : Set U64
  Sg : Set U64
  Ac : Set U64
  Locks : S → U64 → Prop
  number : I64
  p : localinv.Plan

/-- **The PageMap slot's record** at `K` / `m` (gen 26, Architect 11:50Z: `huf` discharged by `pm_hufPA`; in place of
gen 24's `hbuf ∧ huf`; gen 28: `hbuf` discharged, `invBufJ8_pmPreG`, the field removed: **no [J] field**). -/
structure PmPremP (i : InvArgP S) (K : KLayoutP) (m : U64 → U64) : Prop where
  /-- **`rd`** [P] (the shared read-locality every slot carries, `LkKernelReadsA`, `P2/KernDetA.lean`): the lock map
  reads only aligned kernel words. -/
  rd : LkKernelReadsA (L := L) K.toKLayout i.Locks
  /-- **`cs`** [P] (Architect 11:50Z, x86_64's `PmPremX.cs`): the index's cores are below AArch64's `MAX_CPUS` = 128
  (their nodes lie in the kernel-state block, so a user write leaves them alone). -/
  cs : ∀ c ∈ i.Cs, c.val < 128
  /-- **`ep`**: a pure layout-existence witness (Architect 12:20Z), some epoch memory `e` with `EpochAP st K e` at the
  slot's layout, from which the user-word facts are read (`EpochA.userLay`). It adds no conjunct to `EpochAP` and no
  [J] debt: `fl4LocPB` is parameterized only by `K`, and every start discharges it as `⟨e, hep⟩` from its own epoch
  data (`GateEpPA (EpochAP st)`). -/
  ep : ∃ e, EpochAP st K e

/-- **The Delete-with-PTE slot's record** at `K` / `m` (gen 26: `huf` discharged by `del_hufPA`; in place of gen 24's
`hcdt ∧ hbuf ∧ huf`; gen 27: `hcdt` discharged, `invCdtJ_prePA`, the field removed; gen 28: `hbuf` discharged,
`invBufJ8_prePA`, the field removed: **no [J] field**). -/
structure DelPremP (i : InvArgP S) (K : KLayoutP) (m : U64 → U64) : Prop where
  /-- **`rd`** [P] (as `PmPremP.rd`). -/
  rd : LkKernelReadsA (L := L) K.toKLayout i.Locks
  /-- **`cs`** [P] (as `PmPremP.cs`). -/
  cs : ∀ c ∈ i.Cs, c.val < 128
  /-- **`ep`** (as `PmPremP.ep`): a pure layout-existence witness, no conjunct and no [J] debt; every start discharges
  it as `⟨e, hep⟩`. -/
  ep : ∃ e, EpochAP st K e

variable {st} in
/-- The epoch's user-word facts of a PageMap record. -/
theorem PmPremP.ul {i : InvArgP S} {K : KLayoutP} {m : U64 → U64} (h : PmPremP st i K m) :
    UserLayA st K.toKLayout :=
  h.ep.elim fun _ he => he.1.userLay

variable {st} in
/-- The epoch's user-word facts of a Delete-with-PTE record. -/
theorem DelPremP.ul {i : InvArgP S} {K : KLayoutP} {m : U64 → U64} (h : DelPremP st i K m) :
    UserLayA st K.toKLayout :=
  h.ep.elim fun _ he => he.1.userLay

/-- **The PageMap slot** (`pm_localPathA`, already an `ownP` path: no cut, no lift; `hK` / `hU` from `ROKP`; gen 26:
`huf` by `pm_hufPA`; gen 28: `hbuf` by `invBufJ8_pmPreG`), completed by the empty path where its record fails. -/
def pmSlotP : PathsPA (InvArgP S) := fun i K m hK =>
  if h : PmPremP st i K m then pm_localPathA ar hA hK.1 hK.2 i.number i.p hm
    (invBufJ8_pmPreG (Cs := i.Cs) (Ω := i.Ω) (Sg := i.Sg) (Ac := i.Ac) (Locks := i.Locks))
    (pm_hufPA h.ul hK.1 hK.2 h.cs (kd_of_kernelReadsU h.ul h.rd))
  else LocalPath.void (fl4DfltA st ar hm) (OwnMap.ko_aligned hK.1.base.base hK.2.base.base m)

/-- **The Delete-with-PTE slot** (`inv_localPathPA`, an `ownP` path; gen 26: `huf` by `del_hufPA`; gen 27: `hcdt` by
`invCdtJ_prePA`; gen 28: `hbuf` by `invBufJ8_prePA`), completed by the empty path. -/
def delSlotP : PathsPA (InvArgP S) := fun i K m hK =>
  if h : DelPremP st i K m then inv_localPathPA ar hA i.number i.p hm K m hK.1 hK.2 invCdtJ_prePA
    (invBufJ8_prePA (Cs := i.Cs) (Ω := i.Ω) (Sg := i.Sg) (Ac := i.Ac) (Locks := i.Locks))
    (del_hufPA h.ul h.cs (kd_of_kernelReadsU h.ul h.rd))
  else LocalPath.void (fl4DfltA st ar hm) (OwnMap.ko_aligned hK.1.base.base hK.2.base.base m)

/-- The index of the eleven slots (gen 24: PageMap and Delete-with-PTE after `arm_vm_entry_ready`, so that only that
slot's index changes). -/
abbrev LocIdxP (S A : Type) : Type :=
  VmFArgA S ⊕ RrArgA S ⊕ StArgA S ⊕ IrqArgA S ⊕ SlArgA S A ⊕ NbwArgA S ⊕
    (VxArgA S ⊕ (VtArgA S ⊕ (VreArgA S ⊕ (InvArgP S ⊕ InvArgP S))))

/-- **The eleven slots as one `ownP` family** (module docstring). -/
def fl4LocPB : PathsPA (LocIdxP S A) := fun i =>
  let D := fl4DfltA st ar hm
  match i with
  | .inl i => (vmFSlotP st ar hA hm).lift D i
  | .inr (.inl i) => (rrSlotP st ar hA hm).lift D i
  | .inr (.inr (.inl i)) => (stSlotP st ar hA hm).lift D i
  | .inr (.inr (.inr (.inl i))) => (irqSlotP st ar hA hm).lift D i
  | .inr (.inr (.inr (.inr (.inl i)))) => (slSlotP st ar hA hm).lift D i
  | .inr (.inr (.inr (.inr (.inr (.inl i))))) => (nbwSlotP st ar hA hm).lift D i
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))) => (vqSlotP st ar hA hm).lift D (.inl j)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))) => (vqSlotP st ar hA hm).lift D (.inr (.inl j))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))))) => (vqSlotP st ar hA hm).lift D (.inr (.inr j))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))))) => pmSlotP st ar hA hm i
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i))))))))) => delSlotP st ar hA hm i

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
