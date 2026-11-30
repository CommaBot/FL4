/-
# P2 (AArch64, A64-P3 gen 5, stage S1b): the stage-1 top with the user-write frames discharged

`P2/S1bE2E.lean`'s family `fl4LocS` with the `TCB_SetTimer` and timer-interrupt slots' `eu` [J] (their `Pre`
survives an aligned user write at every entry state) proved from `P2/S1bUserWr.lean`'s frames, at indices whose P1
sets are the bridge layout's:

* **`LayIx st K T Cs H Sg Scs Z`**: `K` is the bridge layout `layoutA H (L.ksb σ) n OS U` of a state `σ` with
  `EntryInvA ∧ PlaceA` (`hcs`, `hn`), and the index's sets are P1's (`T = H.tcbs`, `Sg = H.frame`, `Scs = H.scs`,
  `Z = H.scBits`, its cores among `σ`'s); `Ω`, `Rp`, `Nt`, `Ac` are free. `LayIx.layW`, **`LayIx.usrW`** (a user
  word of `K` is a `UsrW` word at every state with `K`'s kernel base), `LayIx.of`.
* **`stEu_of`**, **`irqEu_of`**: `StPremA.eu`, `IrqPremA.eu` at such an index (the kernel base of an entry state
  is `K`'s by `ksb_of_stLayA`).
* **`stSlotU`** (premise: `LayIx` and `lk` [P] only; `eu`, `nu` derived), **`irqSlotU`** (`IrqPremA` given `eu`:
  `lk` [P], `F` / `Fm` [W] remain), **`fl4LocU`** (`vmF` as `vmFSlotS`), **`serializable_fl4_localU`**, and the
  starts **`stSlotU_startAt`**, **`irqSlotU_startAtP1`**.

Remaining premises: those of `serializable_fl4_localS` minus `StPremA.eu` / `nu` and `IrqPremA.eu`; `VmFPremA.uf`
/ `mA` stay (the VM path's `VmPre` carries the glue and the post-`update_timestamp` facts; its `bxi` and `rv` parts
are `bxi_wrU`, `runVcpuInv_wrU`). No existing statement changed.
-/
import Fl4ProofsA64.P2.S1bE2E
import Fl4ProofsA64.P2.S1bUserWr
import Fl4ProofsA64.P2.S1bVcpu
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.S1b
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout RegionOK)
open Fl4ProofsA64.P2 (StEnt StEntK StPre IrqEnt IrqEntM)

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- **The index's P1 sets are the bridge layout's** (module docstring). -/
def LayIx (K : KLayout) (T Cs : Set U64) (H : Heap) (Sg Scs : Set U64) (Z : U64 → Nat) : Prop :=
  ∃ (σ : S) (Cs' OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (n : Nat),
    K = layoutA H (L.ksb σ) n OS U ∧ EntryInvA st H Cs' OS U Ac Pp Tb Lv σ ∧ PlaceA st H OS U Pp σ ∧
      (∀ c : U64, c ∈ Cs' ↔ c.val < n) ∧ n ≤ 128 ∧
      T = H.tcbs ∧ Sg = H.frame ∧ Scs = H.scs ∧ Z = H.scBits ∧ ∀ c ∈ Cs, c ∈ Cs'

variable {K : KLayout} {T Cs Sg Scs : Set U64} {H : Heap} {Z : U64 → Nat}

theorem LayIx.layW (h : LayIx st K T Cs H Sg Scs Z) : LayW st K := by
  obtain ⟨σ, Cs', OS, U, Ac, Pp, Tb, Lv, n, rfl, E, P, hcs, hn, -⟩ := h
  exact LayW.of E P hcs hn

/-- **A user word of the layout is a `UsrW` word** over the index's sets at every state with the layout's kernel
base. -/
theorem LayIx.usrW (h : LayIx st K T Cs H Sg Scs Z) {X : S} (hk : L.ksb X = K.ksb) {b : U64} (hb : b ∈ K.user) :
    UsrW st T Cs H Sg Scs Z X b := by
  obtain ⟨σ, Cs', OS, U, Ac, Pp, Tb, Lv, n, rfl, E, -, -, -, rfl, rfl, rfl, rfl, hC⟩ := h
  exact usrW_of_P1 E hk hC hb

theorem LayIx.of {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {σ : S} {n : Nat}
    (E : EntryInvA st H Cs OS U Ac Pp Tb Lv σ) (P : PlaceA st H OS U Pp σ)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) :
    LayIx st (layoutA H (L.ksb σ) n OS U) H.tcbs Cs H H.frame H.scs H.scBits :=
  ⟨σ, Cs, OS, U, Ac, Pp, Tb, Lv, n, rfl, E, P, hcs, hn, rfl, rfl, rfl, rfl, fun _ h => h⟩

variable {Ω Rp Nt Ac : Set U64}

/-- **`StPremA.eu`** [J] discharged at a bridge-layout index. -/
theorem stEu_of (h : LayIx st K T Cs H Sg Scs Z) {target : U64} :
    ∀ (s : S) b v, StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target s → b ∈ K.user → Aligned b →
      StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target (L.wr s b v) := fun s b v hE hb _ => by
  have h0 := hE.inv.1.choose_spec.choose_spec
  exact stEnt_wrU hE (h.usrW (ksb_of_stLayA hE.lay (h0.nodes _ h0.cur)) hb) v

/-- **`IrqPremA.eu`** [J] discharged at a bridge-layout index. -/
theorem irqEu_of (h : LayIx st K T Cs H Sg Scs Z) {irq : U64} :
    ∀ (s : S) b v, IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq s → b ∈ K.user → Aligned b →
      IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq (L.wr s b v) := fun s b v hE hb _ => by
  have h0 := hE.inv.1.choose_spec.choose_spec
  exact irqEnt_wrU hE (h.usrW (ksb_of_stLayA hE.lay (h0.nodes _ h0.cur)) hb) hb v

end

/-! ## The slots and the top -/

section fam
open Fl4ProofsA64.P2.E2EA
open Fl4Proofs.P2.Serial (Cfg Init ArmInv NoLoc RunAll)
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **The `TCB_SetTimer` slot with `eu` / `nu` derived**: its premise is `LayIx` and the locks' `lk` [P]. -/
def stSlotU : SlotA (StArgA S) where
  Prem i K _ := LayIx st K i.T i.Cs i.H i.Sg i.Scs i.Z ∧ ∀ (s : S) b v, b ∈ K.user → i.lk (L.wr s b v) = i.lk s
  path i K m hK hU h :=
    (stSlotA st ar hA hm).path i K m hK hU ⟨stEu_of h.1, h.2, fun _ hE => h.1.layW.nodeNU hE.lay⟩

/-- **The timer-interrupt slot with `eu` derived**: `IrqPremA` given its `eu` (`lk` [P], `F` / `Fm` [W] as there). -/
def irqSlotU : SlotA (IrqArgA S) where
  Prem i K m := LayIx st K i.T i.Cs i.H i.Sg i.Scs i.Z ∧
    ((∀ (s : S) b v, IrqEnt K st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq s → b ∈ K.user → Aligned b →
      IrqEnt K st i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.irq (L.wr s b v)) → IrqPremA st ar i K m)
  path i K m hK hU h := (irqSlotA st ar hA hm).path i K m hK hU (h.2 (irqEu_of h.1))

/-- **FL4's local-path family with the timer slots' user-write frames discharged** (`fl4LocS` with `stSlotU`,
`irqSlotU`). -/
def fl4LocU : Fl4LocA (VmFArgA S) Empty Empty (StArgA S) (IrqArgA S) Empty where
  vmF := vmFSlotS st ar hA hm
  vmR := SlotA.none
  io := SlotA.none
  st := stSlotU st ar hA hm
  irq := irqSlotU st ar hA hm
  sl := SlotA.none

/-- **FL4 (AArch64) end to end over `fl4LocU`** (module docstring; boot layout facts as `serializable_fl4_localS`). -/
theorem serializable_fl4_localU {s0 s : Cfg U64 U64 U64 U64} {K : KLayout} {σ0 : S} {H : Heap}
    {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {n : Nat}
    (h0 : Init s0) (hA0 : ArmInv s0) (E0 : EntryInvA st H Cs OS U Ac Pp Tb Lv σ0) (Pl0 : PlaceA st H OS U Pp σ0)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (hM0 : E2E.Maps (layoutA H (L.ksb σ0) n OS U) s0)
    (h : E2E.Exec ((fl4LocU st ar hA hm).paths (fl4DfltA st ar hm)) s0 (layoutA H (L.ksb σ0) n OS U) s K)
    (hq : NoLoc s) : RunAll s.log s0.mem s.mem :=
  serializable_fl4_localGA _ _ h0 hA0 (serLay_of_P1 E0 Pl0 hcs hn).1 (serLay_of_P1 E0 Pl0 hcs hn).2 hM0 h hq

/-- **Starting the `TCB_SetTimer` slot of `fl4LocU`** at `σ` (P1's sets; `StEnt` from `stEnt_of_P1`). -/
theorem stSlotU_startAt {nn : I64} {target : U64} {H : Heap} {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {n : Nat} {lk : S → U64 → Prop} {m : U64 → U64} {σ : S}
    (E : EntryInvA st H Cs OS U Ac Pp Tb Lv σ) (P : PlaceA st H OS U Pp σ)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128)
    {hK : RegionOK (layoutA H (L.ksb σ) n OS U)} {hU : E2E.UserOK (layoutA H (L.ksb σ) n OS U)}
    (hlk : ∀ (s : S) b v, b ∈ U → lk (L.wr s b v) = lk s)
    (a : A) (hpre : StPre st H.scs σ)
    (haff : ∀ t ∈ H.tcbs, L.mem σ (scA t) ≠ 0#u64 → L.mem σ (scCoreA (L.mem σ (scA t))) = L.mem σ (affA t))
    (htg : target ∈ H.tcbs)
    {c : U64} {hs : U64 → Prop} {μ : U64 → U64} (hc : L.cpu σ = c) (hl : lk σ = hs)
    (hμm : ∀ x, Aligned x → x ∉ (layoutA H (L.ksb σ) n OS U).user → L.mem σ x = m x)
    (hμ : ∀ x, Aligned x → x ∉ (layoutA H (L.ksb σ) n OS U).user → L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((fl4LocU st ar hA hm).paths (fl4DfltA st ar hm)
      (.st ⟨nn, target, H.tcbs, Cs, H.omega, H.frame, H.replies, H.scs, H.ntfns, Ac, H, H.scBits, lk⟩)
      (layoutA H (L.ksb σ) n OS U) m hK hU) c hs μ q :=
  SlotA.startAt (fl4DfltA st ar hm) (stSlotU st ar hA hm)
    (i := ⟨nn, target, H.tcbs, Cs, H.omega, H.frame, H.replies, H.scs, H.ntfns, Ac, H, H.scBits, lk⟩) (hK := hK) (hU := hU)
    (show LayIx st _ _ _ _ _ _ _ ∧ _ from ⟨LayIx.of E P hcs hn, hlk⟩) σ a
    (show StEntK _ st _ _ _ _ _ _ _ _ _ _ _ _ σ from ⟨stEnt_of_P1 E P hcs hn hpre haff htg, hμm⟩) hc hl hμ

/-- **Starting the timer-interrupt slot of `fl4LocU`** at `σ` (P1's sets, `Ω = OmegaA`; `IrqEnt` from
`irqEnt_of_P1`, given `rv` (J2) and `aff` (J5)). -/
theorem irqSlotU_startAtP1 {irq : U64} {pl : localtimer.TimerIrqPlan} {H : Heap} {Cs OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {n : Nat} {lk : S → U64 → Prop} {m : U64 → U64} {σ : S}
    (E : EntryInvA st H Cs OS U Ac Pp Tb Lv σ) (P : PlaceA st H OS U Pp σ)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128)
    {hK : RegionOK (layoutA H (L.ksb σ) n OS U)} {hU : E2E.UserOK (layoutA H (L.ksb σ) n OS U)}
    (hr : (∀ (s : S) b v, IrqEnt (layoutA H (L.ksb σ) n OS U) st H.tcbs Cs (OmegaA H (L.ksb σ)) H H.frame H.replies
        H.scs H.ntfns H.scBits Ac irq s → b ∈ U → Aligned b →
        IrqEnt (layoutA H (L.ksb σ) n OS U) st H.tcbs Cs (OmegaA H (L.ksb σ)) H H.frame H.replies H.scs H.ntfns
          H.scBits Ac irq (L.wr s b v)) →
      IrqPremA st ar ⟨irq, pl, H.tcbs, Cs, OmegaA H (L.ksb σ), H.frame, H.replies, H.scs, H.ntfns, Ac, H,
        H.scBits, lk⟩ (layoutA H (L.ksb σ) n OS U) m)
    (a : A) (hrv : L.mem σ (runVcpuA (L.curW σ)) = 0#u64)
    (haff : ∀ t ∈ H.tcbs, L.mem σ (scA t) ≠ 0#u64 → L.mem σ (scCoreA (L.mem σ (scA t))) = L.mem σ (affA t))
    {c : U64} {hs : U64 → Prop} {μ : U64 → U64} (hc : L.cpu σ = c) (hl : lk σ = hs)
    (hμm : ∀ x, Aligned x → x ∉ (layoutA H (L.ksb σ) n OS U).user → L.mem σ x = m x)
    (hμ : ∀ x, Aligned x → x ∉ (layoutA H (L.ksb σ) n OS U).user → L.mem σ x = μ x) :
    ∃ q, E2E.StartAt ((fl4LocU st ar hA hm).paths (fl4DfltA st ar hm)
      (.irq ⟨irq, pl, H.tcbs, Cs, OmegaA H (L.ksb σ), H.frame, H.replies, H.scs, H.ntfns, Ac, H, H.scBits, lk⟩)
      (layoutA H (L.ksb σ) n OS U) m hK hU) c hs μ q :=
  SlotA.startAt (fl4DfltA st ar hm) (irqSlotU st ar hA hm)
    (i := ⟨irq, pl, H.tcbs, Cs, OmegaA H (L.ksb σ), H.frame, H.replies, H.scs, H.ntfns, Ac, H, H.scBits, lk⟩)
    (hK := hK) (hU := hU)
    (show LayIx st _ _ _ _ _ _ _ ∧ _ from ⟨LayIx.of E P hcs hn, hr⟩) σ a
    (show IrqEntM _ st _ _ _ _ _ _ _ _ _ _ _ _ σ from ⟨irqEnt_of_P1 E P hcs hn hrv haff, hμm⟩) hc hl hμ

end fam

/-! ## The user set of the VCPU layout (gen 5 finding) -/

section vu
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {H : Heap} {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {s : S} {n : Nat}

/-- **The VCPU layout's user words against the a64 line's `Ub`**: `VcLink`'s convention `K.user = Ub` at
`layoutVA … U …` (user words `U` of the S1a interface, P1's `UserOK`: off `H.omega`) together with the a64 line's
`DelS.ub` shape (`∀ b ∈ Ub, b ∈ H.omega`: P1's user-frame words are `Ω` words) leaves no user word. So stage 2
cannot take `Ub := U` from the a64 line's `VcTy` / `VcOK` (gen-5 handoff, finding). -/
theorem vcLink_U_empty {Vc Ub Nt : Set U64} {m : U64 → U64} (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s)
    (hl : PathObl.VcLink (layoutVA H (L.ksb s) n OS U Vc m) Cs Nt OS Vc Ub) (hub : ∀ b ∈ Ub, b ∈ H.omega) :
    U = ∅ :=
  Set.ext fun b => iff_of_false (fun hb => (E.uw hb).2 (hub b (by rw [← hl.user]; exact hb))) (fun h => by simp at h)

end vu

end

end Fl4ProofsA64.P2.S1b
