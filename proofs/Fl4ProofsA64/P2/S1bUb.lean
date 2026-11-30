/-
# P2 (AArch64, A64-P3 gen 6, stage S1b): the layout bridge at P1's user-frame words `Ub`

The Architect's ruling of 2026-11-30 01:36Z (option A, unified across stage 1 and stage 2): the bridge layout's user
set is **`K.user := Ub`**, the a64 line's real user-memory set (`DelS.ub`: user frames are `other` objects, so
`Ub ⊆ H.omega`), and the VM path's word set is **`OmegaUb H Ub kb = (H.omega \ Ub) ∪ AsidTableW kb`** (the
ruling's `OmegaA`; the x86_64 counterpart is `OmegaU = (H.omega \ BufU) ∪ VsU`, `XTopJointKEntryFF.lean`). The
gen-2–5 bridge (`P2/S1bLay.lean` …) is at the S1a interface's `U` (P1's `UserOK` words, off `H.omega`); this module
re-proves the shared part at `Ub`. `EntryInvA` / `PlaceA` are used for their non-user fields only (their user set is
free: `EntryInvA.nil` / `PlaceA.nil` move them to `∅`, and the region facts of `layoutA … ∅ …` are those of
`layoutA … Ub …`, since `region` does not read `K.user`).

* **`UbA st H Cs OS Vc Pp Ub s`** [J] (S1a): a64's `DelIn.vty` (`VcTy`), `DelS.vc` (`VcOK`) and `DelS.ub` verbatim,
  plus the two new S1a obligations of the ruling: `nt` (`Ub` off the notifications' 64 bytes, a64's `NtOffU H Ub`)
  and `pool` (`Ub` off the ASID pools of `Pp`). What `Ub` is off, and from where: TCBs / nodes (`UsrW.out`),
  endpoints (`UsrW.eps`), **replies** and SCs (`UsrW.sg`: an aligned reply / SC word is a frame word; SCs also
  `UsrW.sc`), **VCPUs** (`VcOK.ubv`), slots (`VcOK.ubos`), the kernel-state block (`DelS.ub` + `PlaceA.ks`:
  `UbA.ksOff`; below 223488 also `UsrW.ks`) — so only `nt` and `pool` are new.
* Layout facts at `layoutA H (L.ksb s) n OS Ub`: `layP_Ub`, `regionOK_Ub`, `userOK_Ub`, `regionOKX_Ub`,
  `userNone_Ub`, `vmLayA_Ub`, `stLay_Ub`, `irqLay_Ub`, `slNUK_Ub`, `slLay_Ub`.
* `OmegaUb`: **`bxiUb_of_P1`** (`BXI.reΩ`: `H.frame ⊆ H.omega \ Ub` by `UsrW.sg`, the globals by `UsrW.ks`),
  **`asidOffUb_of_P1`** (`AsidTableW ⊆ OmegaUb`, the pools in `H.omega \ Ub` by `pool`), **`userOmUb_of_P1`**
  (`VmFootHyps.user` at `OmegaUb`, unweakened: `b ∈ Ub → b ∉ H.omega \ Ub`, and `b ∉ AsidTableW` by `ksOff`),
  `asidOffUb_ut`, `userUtUb`, `tabRd_Ub`, **`vmPre_Ub`** (`VmPre` at `layoutA … Ub`, `Ω = OmegaUb`, `U = Ub`).
* Entry records: `irqEnt_Ub` (`Ω = OmegaUb`), `stEnt_Ub` (`Ω = H.omega`, as gen 4).
* Stage 2 (`layoutVA … Ub …`, `P2/S1bVcpu.lean`): **`vxLay_Ub`**, **`vcLink_Ub`**, **`regionOKV_Ub`** (with `hVH`,
  a64's proposed `VcH` / P2-A64X's `VcHeapA`, same shape), `vcU_Ub` (P2-A64X's `VcU` body), **`vcUF_Ub`** (P2-A64X's
  `VcUF`: `VcEnt` / `VcOut` kept by aligned writes of `Ub` words, at `Pre` states carrying `BXI` and the kernel
  base).
* Witnesses: **`LayWb st Vc K`** (`K` is `layoutA … Ub` of a state with `EntryInvA ∧ PlaceA ∧ UbA`), `LayWb.lay` (the
  same five facts as `LayW.lay`), `LayWb.nodeNU`, `LayWb.vcU`; **`LayIxb`** (index sets P1's), `LayIxb.usrW`,
  **`stEuUb_of`**, **`irqEuUb_of`** (`StPremA.eu`, `IrqPremA.eu` at `Ub`).

Gen 10 (the Architect's ruling of 02:37Z): `PlaceA.ksIn` lets static `other` objects lie in the block, so `Ub ⊆
H.omega` no longer puts `Ub` off it; **`UbA.ksU`** states it explicitly (new S1a obligation 3; `UbA.ksOff` keeps its
statement and now reads `ksU`). **`omegaUb_eq`**: `OmegaUb H Ub kb = H.omega \ Ub` given the table words are `H.omega`
words (`hT`, the ruled static-object model).

Named premises: `UbA` [J] (its fields are S1a facts; `nt`, `pool`, `ksU` new); `omegaUb_eq`'s `hT` [J] (S1a: the ASID
table is a static `other` object of `H`).
-/
import Fl4ProofsA64.P2.S1bE2EU
import Fl4ProofsA64.P2.E2EFl4VA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.S1b
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P1.W7.R.ST (VcOK VcTy VcW InOS)
open Fl4ProofsA64.P2.OwnMap (KLayout region InNode InW fld TcbSlot RegionOK LayP regionOK_of userOK_of)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV RegionOKV)
open Fl4ProofsA64.P2.PathObl (RegionOKX VmLayA AsidOff VmPre VmFootHyps VmGlue VmRS TabRd tmA regionOKX_of SlNUK
  SlSets VxLay VcLink vxLayA_of regionOKVA_of vlj_down vlj_valign)
open Fl4ProofsA64.P2.AvoidWA (InVcA VcEnt VcOut)
open Fl4ProofsA64.P2 (StLay StEnt StPre IrqLay IrqEnt rperm_none)

noncomputable section
open Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-! ## The user-set record and the word set -/

variable (st) in
/-- **P1's user-frame words `Ub`** [J] (S1a; module docstring): a64's `DelIn.vty`, `DelS.vc`, `DelS.ub` verbatim,
and the ruling's two new S1a obligations `nt`, `pool`. -/
structure UbA (H : Heap) (Cs OS Vc Pp Ub : Set U64) (s : S) : Prop where
  /-- a64 `MdbDelIn.DelIn.vty`. -/
  vty : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s
  /-- a64 `MdbLiveK.DelS.vc`. -/
  vc : VcOK H.tcbs H.scs H.scBits OS Vc Ub
  /-- a64 `MdbLiveK.DelS.ub`: user frames are `other` objects. -/
  ub : ∀ b ∈ Ub, b ∈ H.omega
  /-- [J] (new S1a obligation 1) `Ub` is off the notifications' 64 bytes (a64's `NtOffU H Ub`). -/
  nt : ∀ b ∈ Ub, ∀ p, H p = some .ntfn → ¬ (p.val ≤ b.val ∧ b.val < p.val + 64)
  /-- [J] (new S1a obligation 2) `Ub` is off the ASID pools (`PlaceA.poolU`'s shape at `Ub`). -/
  pool : ∀ p ∈ Pp, ∀ b ∈ Ub, ¬ InW p 4096 b
  /-- [J] (gen 10, new S1a obligation 3; the Architect's A64 guardrail of 02:37Z) **`Ub` is off the kernel-state
  block** `[ksb, ksb + 788736)`, stated explicitly: since `PlaceA.ksIn` lets static `other` objects lie in the block,
  `ub` (`Ub ⊆ H.omega`) no longer gives it (user frames are untyped-allocated: a64's `UtEnd.heapKsOff`, the RAM
  untypeds' `KsOffA`; x86_64: `KsApart.buf`). -/
  ksU : ∀ b ∈ Ub, b.val < (L.ksb s).val ∨ (L.ksb s).val + 788736 ≤ b.val

/-- The 128 ASID-table words of the kernel-state block at `kb`. -/
abbrev AsidTableW (kb : U64) : Set U64 := {b | ∃ hi : U64, hi.val < 128 ∧ b = atAF kb hi}

/-- **The VM path's word set at `Ub`** (the ruling's `OmegaA`). -/
def OmegaUb (H : Heap) (Ub : Set U64) (kb : U64) : Set U64 := (H.omega \ Ub) ∪ AsidTableW kb

variable {H : Heap} {Cs OS U Ac Pp Tb Vc Ub : Set U64} {Lv : U64 → Nat} {s : S} {n : Nat}

/-- `EntryInvA` with its user set emptied. -/
theorem EntryInvA.nil (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) : EntryInvA st H Cs OS ∅ Ac Pp Tb Lv s :=
  { E with user := by intro b hb; simp at hb }

/-- `PlaceA` with its user set emptied. -/
theorem PlaceA.nil (P : PlaceA st H OS U Pp s) : PlaceA st H OS ∅ Pp s :=
  { P with
    userKs := by intro b hb; simp at hb
    userNt := by intro b hb; simp at hb
    poolU := by intro p _ b hb; simp at hb }

/-- `region` does not read the user set. -/
theorem region_user (ksb : U64) (Sl U U' : Set U64) (b : U64) :
    region (layoutAS H ksb n Sl U) b = region (layoutAS H ksb n Sl U') b := rfl

/-! ## Where `Ub` lies -/

/-- **`Ub` is off the kernel-state block** (gen 10: `UbA.ksU`, the explicit placement; statement unchanged, `P`
no longer read). -/
theorem UbA.ksOff (W : UbA st H Cs OS Vc Pp Ub s) (P : PlaceA st H OS U Pp s) {b : U64} (hb : b ∈ Ub) :
    b.val < (L.ksb s).val ∨ (L.ksb s).val + 788736 ≤ b.val :=
  W.ksU b hb

/-- A word of the block below the nodes is no `Ub` word (`UsrW.ks`). -/
theorem ubLow (W : UbA st H Cs OS Vc Pp Ub s) {o : U64} (ho : o.val < 223488) (h8 : o.val % 8 = 0) :
    core.num.U64.wrapping_add (L.ksb s) o ∉ Ub := fun hu => (W.vty.usr _ hu).ks o ho h8 rfl

/-- An ASID-table word is no `Ub` word. -/
theorem ubTab (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) {hi : U64} (hhi : hi.val < 128) : atAF (L.ksb s) hi ∉ Ub := fun hu => by
  have hv := atAF_val E.ksw hhi
  rcases W.ksOff P hu with e | e <;> omega

/-- (gen 10) **`OmegaUb = H.omega \ Ub`** (the Architect's ruling of 02:37Z): with `Ub` off the block (`UbA.ksU`)
the ASID-table words are no `Ub` words, so once they are `H.omega` words (`hT` [J]: the table is a static `other`
object of `H`, the ruled model behind `PlaceA.ksIn`; an S1a obligation of the a64 line's `HeapKsOff` fix) the
union adds nothing. -/
theorem omegaUb_eq (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hT : ∀ hi : U64, hi.val < 128 → atAF (L.ksb s) hi ∈ H.omega) :
    OmegaUb H Ub (L.ksb s) = H.omega \ Ub :=
  Set.ext fun b => ⟨fun h => h.elim id fun ⟨hi, hhi, e⟩ => by subst e; exact ⟨hT hi hhi, ubTab E P W hhi⟩, Or.inl⟩

/-- A pool word the table names is no `Ub` word. -/
theorem ubPool (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) {hi : U64} (hhi : hi.val < 128) (h0 : L.mem s (atAF (L.ksb s) hi) ≠ 0#u64)
    {lo : U64} (hlo : lo.val < 512) : peAF (L.mem s (atAF (L.ksb s) hi)) lo ∉ Ub := fun hu => by
  obtain ⟨hp, hpv, -, -⟩ := poolW_of_P1 E P hhi h0 hlo
  exact W.pool _ hp.1 _ hu ⟨by omega, by omega⟩

/-! ## `LayP` and the layout records at `Ub` -/

/-- **`LayP` at `Ub`.** -/
theorem layP_Ub (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128)
    {Sl : Set U64} (hSl : ∀ x ∈ Sl, x ∈ OS) : LayP (layoutAS H (L.ksb s) n Sl Ub) := by
  have h0 := layP_of_P1 E.nil P.nil hcs hn hSl
  refine ⟨E.heap, h0.node, h0.slot, fun x hx p k hp hk hin => ?_, fun x hx p hp hin =>
    W.vc.ubos x hx ⟨p, hSl p hp, hin.1, hin.2⟩⟩
  have hU := W.vty.usr x hx
  rcases hk with rfl | rfl | ⟨z, rfl⟩
  · rcases hU.out.2.1 p hp with h | h
    · exact absurd hin.1 (by omega)
    · have := hin.2; simp only [HKind.bits] at this; omega
  · exact W.nt x hx p hp ⟨hin.1, by have := hin.2; simp only [HKind.bits] at this; omega⟩
  · have hp' : H p = some (.sc z) := hp
    have h := hU.sc p ⟨z, hp'⟩
    rw [Heap.scBits_eq hp'] at h
    exact h ⟨hin.1, by simpa [HKind.bits] using hin.2⟩

theorem regionOK_Ub (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) :
    RegionOK (layoutA H (L.ksb s) n OS Ub) :=
  regionOK_of (layP_Ub E P W hcs hn fun _ h => h)

theorem userOK_Ub (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) :
    Fl4ProofsA64.P2.E2E.UserOK (layoutA H (L.ksb s) n OS Ub) :=
  userOK_of (layP_Ub E P W hcs hn fun _ h => h)

/-- `Ub` is off the endpoints (`UsrW.eps`) and replies (`UsrW.sg`). -/
theorem userEp_Ub (W : UbA st H Cs OS Vc Pp Ub s) {Sl : Set U64} :
    ∀ x ∈ (layoutAS H (L.ksb s) n Sl Ub).user, ∀ p k, (layoutAS H (L.ksb s) n Sl Ub).heap p = some k →
      (k = .ep ∨ k = .reply) → ¬ InW p (2 ^ k.bits) x := by
  intro x hx p k hp hk hin
  have hU := W.vty.usr x hx
  rcases hk with rfl | rfl
  · simp only [HKind.bits] at hin
    rcases hU.eps p (Or.inl hp) with h | h
    · exact absurd hin.1 (by omega)
    · exact absurd hin.2 (by omega)
  · exact hU.sg ⟨hU.out.1, p, .reply, hp, Or.inl rfl, hin.1, hin.2⟩

/-- `Ub` is off the nodes of the layout's cores. -/
theorem userNode_Ub (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) {Sl : Set U64} :
    ∀ x ∈ (layoutAS H (L.ksb s) n Sl Ub).user, ∀ c, ¬ InNode (layoutAS H (L.ksb s) n Sl Ub) c x := by
  intro x hx c ⟨hc, h1, h2⟩
  have := (W.vty.usr x hx).out.2.2 c ((hcs c).2 hc)
  simp only [LawfulStore.nodeBase, layoutAS] at this h1 h2
  omega

/-- **`RegionOKX` at `Ub`** [J] discharged. -/
theorem regionOKX_Ub (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) :
    RegionOKX (layoutA H (L.ksb s) n OS Ub) :=
  regionOKX_of (layP_Ub E P W hcs hn fun _ h => h) (fun t ht i hi => P.tslot t ht i hi) (userEp_Ub W)
    (userNode_Ub W hcs) (ksNone_of_P1 (Sl := OS) (U := ∅) E.nil P.nil hcs hn fun _ h => h)
    (asidTab_of_P1 (Sl := OS) (U := ∅) E.nil P.nil hcs hn fun _ h => h)

/-- **`Ub` words lie in no region.** -/
theorem userNone_Ub (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) :
    ∀ b ∈ Ub, region (layoutA H (L.ksb s) n OS Ub) b = .none := by
  intro b hb
  have h := layP_Ub E P W hcs hn (Sl := OS) fun _ h => h
  have hE := userEp_Ub (n := n) (Sl := OS) W b hb
  have hu := h.user b hb
  unfold region
  rw [dif_neg (fun ⟨c, hc⟩ => userNode_Ub W hcs b hb c hc),
    dif_neg (fun ⟨p, hp, hpb⟩ => h.userSlot b hb p hp hpb), dif_neg (fun ⟨t, ht, htb⟩ => hu t _ ht (Or.inl rfl) htb),
    dif_neg (fun ⟨p, hp, hpb⟩ => hu p _ hp (Or.inr (Or.inl rfl)) hpb), dif_neg, dif_neg]
  · rintro ⟨p, z, hp, hpb⟩
    exact hu p _ hp (Or.inr (Or.inr ⟨z, rfl⟩)) hpb
  · rintro ⟨p, ⟨hp, hpb⟩ | ⟨hp, hpb⟩⟩
    · exact hE p _ hp (Or.inl rfl) hpb
    · exact hE p _ hp (Or.inr rfl) hpb

/-- **`VmLayA` at `Ub`** [J] discharged. -/
theorem vmLayA_Ub (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) :
    VmLayA (layoutA H (L.ksb s) n OS Ub) := by
  have v := vmLayA_of_P1 E.nil P.nil hcs hn
  exact
    { node := v.node, tcbw := v.tcbw, epw := v.epw, rpw := v.rpw, slot8 := v.slot8, tcbA := v.tcbA
      user := fun b hb => ⟨userNone_Ub E P W hcs hn b hb, fun ⟨g1, g2⟩ => by
        simp only [layoutAS] at g1 g2
        rcases W.ksOff P hb with e | e <;> omega⟩
      slotw := v.slotw, slotf := v.slotf, tslot := v.tslot, ks := v.ks, ksf := v.ksf, scw := v.scw }

/-- **`StLay` at `Ub`** [J] discharged. -/
theorem stLay_Ub (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) :
    StLay (layoutA H (L.ksb s) n OS Ub) st H.tcbs H.scs H.scBits s := by
  have v := stLay_of_P1 E.nil P.nil hcs hn fun _ h => h
  have hcd : layout.ks.CUR_DOMAIN.val = 8 := by simp [layout.ks.CUR_DOMAIN]
  have hdt : layout.ks.DOMAIN_TIME.val = 16 := by simp [layout.ks.DOMAIN_TIME]
  exact ⟨v.nd, v.tcb, v.sc, v.dom, v.dtm, v.domA, v.dtmA, userNone_Ub E P W hcs hn,
    ubLow W (by omega) (by omega), ubLow W (by omega) (by omega)⟩

/-- **`IrqLay` at `Ub`** [J] discharged (`rv` as a hypothesis). -/
theorem irqLay_Ub (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) {irq : U64}
    (hrv : L.mem s (runVcpuA (L.curW s)) = 0#u64) : IrqLay (layoutA H (L.ksb s) n OS Ub) st H.ntfns irq s := by
  have v := irqLay_of_P1 (irq := irq) E.nil P.nil hcs hn hrv
  have hkr : layout.ks.KERNEL_ROOT.val = 48 := by simp [layout.ks.KERNEL_ROOT]
  exact
    { iq := v.iq, kr := v.kr, tab := v.tab, ntw := v.ntw, cs := v.cs, hv := v.hv, rv := v.rv
      iqU := fun hb i hi => by
        have := state_off_val hb hi
        exact ubLow W (by omega) (by omega)
      krU := ubLow W (o := layout.ks.KERNEL_ROOT) (by omega) (by omega)
      tabU := fun hi hhi => ⟨ubTab E P W hhi, fun lo hlo h0 => ubPool E P W hhi h0 hlo⟩ }

/-- **`SlNUK` at `Ub`** [J] discharged. -/
theorem slNUK_Ub (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) : SlNUK (L := L) (layoutA H (L.ksb s) n OS Ub) s :=
  ⟨fun b _ h1 h2 hb => by
    simp only [layoutAS] at h1 h2
    rcases W.ksOff P hb with e | e <;> omega,
    fun _ hhi => ubTab E P W hhi, fun _ hhi h0 _ hlo => ubPool E P W hhi h0 hlo⟩

/-- **`sl_localPathG`'s layout premises at `Ub`** (`hK`, `hX`, `hU`, `hSe`, `hUu`). -/
theorem slLay_Ub (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) :
    RegionOK (layoutA H (L.ksb s) n OS Ub) ∧ RegionOKX (layoutA H (L.ksb s) n OS Ub) ∧
      Fl4ProofsA64.P2.E2E.UserOK (layoutA H (L.ksb s) n OS Ub) ∧
      SlSets (layoutA H (L.ksb s) n OS Ub) H.tcbs H.replies H.scs H.ntfns H H.scBits ∧
      (∀ b ∈ Ub, b ∈ (layoutA H (L.ksb s) n OS Ub).user) :=
  ⟨regionOK_Ub E P W hcs hn, regionOKX_Ub E P W hcs hn, userOK_Ub E P W hcs hn, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun _ h => h⟩

/-! ## `OmegaUb`: `BXI`, `AsidOff`, `VmFootHyps.user` -/

/-- **`BXI` at `OmegaUb`** (`BXI.reΩ`; module docstring). -/
theorem bxiUb_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) :
    BXI st H.tcbs Cs (OmegaUb H Ub (L.ksb s)) H H.frame H.replies H.scs H.ntfns H.scBits Ac s :=
  E.bxi.reΩ (V := AsidTableW (L.ksb s))
    (fun _ ha => by
      rcases ha with h | h
      · exact Or.inl h.1
      · exact Or.inr h)
    (fun _ ha => by obtain ⟨hi, hhi, rfl⟩ := ha; exact tabW_out E P hcs hn hhi)
    (fun b hb => Or.inl (Set.mem_diff_of_mem (Heap.frame_omega hb) fun hu => (W.vty.usr b hu).sg hb))
    (fun o ho h8 => Or.inl (Set.mem_diff_of_mem (E.bxi.2.2.2.1.ksΩ o ho h8) (ubLow W ho h8)))

/-- **`AsidOff` at `OmegaUb`, off `H.frame`** [J] (J7) discharged. -/
theorem asidOffUb_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) : AsidOff (L := L) (OmegaUb H Ub (L.ksb s)) H.frame s := by
  intro hi hhi
  obtain ⟨-, hf, hp⟩ := asidOff_of_P1 E P hi hhi
  refine ⟨Or.inr ⟨hi, hhi, rfl⟩, hf, fun h0 lo hlo => ⟨?_, (hp h0 lo hlo).2⟩⟩
  obtain ⟨⟨-, hH⟩, hpv, hpa, hin⟩ := poolW_of_P1 E P hhi h0 hlo
  exact Or.inl (Set.mem_diff_of_mem (omega_of (by unfold Aligned; omega) hH (Or.inr (Or.inr ⟨12, rfl⟩)) hin)
    (ubPool E P W hhi h0 hlo))

/-- **`VmFootHyps.user` at `OmegaUb`**: `Ub` words are outside the TCBs and nodes and off `OmegaUb`. -/
theorem userOmUb_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) :
    ∀ b ∈ Ub, OutsideObjs st H.tcbs Cs s b ∧ b ∉ OmegaUb H Ub (L.ksb s) := by
  intro b hb
  refine ⟨(W.vty.usr b hb).out, ?_⟩
  rintro (h | ⟨hi, hhi, rfl⟩)
  · exact h.2 hb
  · exact ubTab E P W hhi hb

/-- `AsidOff` at `OmegaUb` after `update_timestamp`. -/
theorem asidOffUb_ut (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (m : U64) :
    AsidOff (L := L) (OmegaUb H Ub (L.ksb s)) H.frame (utW (L := L) s m) := by
  intro hi hhi
  rw [utW_ksb, tab_ut E hcs hn m hhi]
  exact asidOffUb_of_P1 E P W hi hhi

/-- `VmFootHyps.user` at `OmegaUb` after `update_timestamp`. -/
theorem userUtUb (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (m : U64) :
    ∀ b ∈ Ub, OutsideObjs st H.tcbs Cs (utW (L := L) s m) b ∧ b ∉ OmegaUb H Ub (L.ksb s) := fun b hb =>
  ⟨(userOmUb_of_P1 E P W b hb).1.ksb (utW_ksb _ _), (userOmUb_of_P1 E P W b hb).2⟩

/-- **`VmPre.tab`** [J] (J7) at `Ub`. -/
theorem tabRd_Ub (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128)
    (Locks : S → U64 → Prop) : TabRd (L := L) (VmRS (st := st) (layoutA H (L.ksb s) n OS Ub) Locks s) s := by
  have hT := asidTab_of_P1 (Sl := OS) E.nil P.nil hcs hn fun _ h => h
  have hP := asidPool_of_P1 (Sl := OS) E.nil P.nil hcs hn fun _ h => h
  intro hi hhi
  refine ⟨⟨(hT hi hhi).2, ubTab E P W hhi,
    rperm_none (K := layoutA H (L.ksb s) n OS Ub) (hT hi hhi).1 _⟩, fun lo hlo h0 => ?_⟩
  obtain ⟨a, r, -⟩ := hP hi hhi h0 lo hlo
  exact ⟨a, ubPool E P W hhi h0 hlo, rperm_none (K := layoutA H (L.ksb s) n OS Ub) r _⟩

/-! ## The entry records at `Ub` -/

variable {A : Type} (ar : machine.Arch A)

/-- **`VmPre` at `layoutA … Ub`, `Ω = OmegaUb`, `U = Ub`**: layout fields, `bxi`, `tab`, `hyp.asid` / `hyp.user`
discharged; the non-layout entry facts are the hypotheses (as `vmPre_of_P1`). -/
theorem vmPre_Ub (hA : P0.ArchTotal ar) (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128)
    {Locks : S → U64 → Prop}
    (curAff : L.mem s (affA (L.curW s)) = L.cpu s) (glue : VmGlue st ar Locks s) (csc : L.cscW s ∈ Ac)
    (cscCore : L.mem s (scCoreA (L.cscW s)) = L.cpu s)
    (tmc : L.mem s (tmA (L := L) s) ≠ 0#u64 → L.mem s (tdA (L.mem s (tmA (L := L) s))) ≠ 0#u64 ∧
      OwnMap.treeCore (L.mem s (thA (L.mem s (tmA (L := L) s)))) = L.cpu s)
    (hyp : ∀ a s1 a1, sched.update_timestamp st ar s a = ok (s1, a1) →
      AsidOff (L := L) (OmegaUb H Ub (L.ksb s)) H.frame s1 →
      (∀ b ∈ Ub, OutsideObjs st H.tcbs Cs s1 b ∧ b ∉ OmegaUb H Ub (L.ksb s)) →
      VmFootHyps st H.tcbs Cs (OmegaUb H Ub (L.ksb s)) Ub H.frame H.replies H.scs H.ntfns Ac H H.scBits s1)
    (lk : ∀ a s1 a1 ptr badge dest r, sched.update_timestamp st ar s a = ok (s1, a1) →
      FaultChecks st s1 (L.curW s1) ptr badge dest r → Locks s ptr ∧ Locks s r)
    (hyt : ∀ a s1 a1 ptr badge dest r, sched.update_timestamp st ar s a = ok (s1, a1) →
      FaultChecks st s1 (L.curW s1) ptr badge dest r → L.mem s (yieldA dest) = 0#u64)
    (rv : RunVcpuInv st H.tcbs s) :
    VmPre st ar (layoutA H (L.ksb s) n OS Ub) H.tcbs Cs (OmegaUb H Ub (L.ksb s)) Ub H H.frame H.replies H.scs
      H.ntfns H.scBits Ac Locks s := by
  obtain ⟨-, -, nc, hT, hSc, hEp, hRp⟩ := vmLay_of_P1 E P hcs hn
  obtain ⟨Q, R, q⟩ := E.sq
  refine ⟨bxiUb_of_P1 E P W hcs hn, vmLayA_Ub E P W hcs hn, rfl, nc, hT, curAff, glue, csc, hSc, cscCore, tmc, hEp,
    fun a s1 a1 eu => ?_, lk, hRp, hyt, tabRd_Ub E P W hcs hn Locks, rv⟩
  have eu0 := eu
  obtain ⟨⟨m, a2⟩, hm, -⟩ := spec_ex_fd (hA.now a)
  rw [update_timestamp_ok ar (q.nodes _ q.cur) hm] at eu
  obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj_ff eu)
  exact hyp a _ a1 eu0 (asidOffUb_ut E P W hcs hn m) (userUtUb E P W m)

/-- **The timer interrupt's entry record at `Ub`** (`Ω = OmegaUb`; `rv` (J2), `aff` (J5) hypotheses). -/
theorem irqEnt_Ub (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) {irq : U64}
    (hrv : L.mem s (runVcpuA (L.curW s)) = 0#u64)
    (haff : ∀ t ∈ H.tcbs, L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.mem s (affA t)) :
    IrqEnt (layoutA H (L.ksb s) n OS Ub) st H.tcbs Cs (OmegaUb H Ub (L.ksb s)) H H.frame H.replies H.scs H.ntfns
      H.scBits Ac irq s :=
  ⟨bxiUb_of_P1 E P W hcs hn, stLay_Ub E P W hcs hn, irqLay_Ub E P W hcs hn hrv, asidOffUb_of_P1 E P W, haff,
    fun _ h => h⟩

/-- **`TCB_SetTimer`'s entry record at `Ub`** (`Ω = H.omega`; `pre`, `aff` (J5), the target hypotheses). -/
theorem stEnt_Ub (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) {target : U64}
    (hpre : StPre st H.scs s)
    (haff : ∀ t ∈ H.tcbs, L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.mem s (affA t))
    (htg : target ∈ H.tcbs) :
    StEnt (layoutA H (L.ksb s) n OS Ub) st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac
      target s :=
  ⟨E.bxi, stLay_Ub E P W hcs hn, hpre, haff, htg⟩

/-! ## Stage 2: the VCPU layout at `Ub` -/

/-- **`VcLink` at `layoutVA … Ub …`** (P2-A64X's `user : K.user = Ub`: by construction). -/
theorem vcLink_Ub (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (m : U64 → U64) :
    VcLink (layoutVA H (L.ksb s) n OS Ub Vc m) Cs H.ntfns OS Vc Ub :=
  vcLink_of_P1 hcs m

/-- **`VxLay` at `layoutVA … Ub …`** [J] discharged, from a64's `VcTy` / `VcOK` (`UbA`). -/
theorem vxLay_Ub (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (m : U64 → U64) :
    VxLay (layoutVA H (L.ksb s) n OS Ub Vc m) :=
  vxLayA_of (vmLayA_Ub E P W hcs hn) E.heap (vcLink_Ub hcs m) W.vc W.vty rfl

/-- **`RegionOKV` at `layoutVA … Ub …`** [J] discharged, given `hVH` (a64's proposed `VcH`; P2-A64X's `VcHeapA`). -/
theorem regionOKV_Ub (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (m : U64 → U64)
    (hVH : ∀ v ∈ Vc, H v = some (.other 12)) : RegionOKV (layoutVA H (L.ksb s) n OS Ub Vc m) :=
  regionOKVA_of (regionOK_Ub E P W hcs hn) (vmLayA_Ub E P W hcs hn) E.heap hVH (vcLink_Ub hcs m) W.vc W.vty E.sq rfl

/-- **P2-A64X's `VcU` at `Ub`**: no `Ub` word is a VCPU word (`VcOK.ubv`). -/
theorem vcU_Ub (W : UbA st H Cs OS Vc Pp Ub s) : ∀ b ∈ Ub, ¬ InVcA Vc b := by
  rintro b hb ⟨v, hv, h1, h2⟩
  obtain ⟨a, ha, hW⟩ := vlj_down hv (W.vc.fit v hv) (vlj_valign W.vty W.vc hv) h1 h2
  have hb8 := (W.vty.usr b hb).out.1
  unfold Aligned at hb8
  have e : a = b := UScalar.eq_of_val_eq (by omega)
  rw [e] at hW
  exact W.vc.ubv b hb hW

/-- **P2-A64X's `VcUF` at `Ub`** [J] discharged: at `Pre` states with the typing state's kernel base and `BXI` over
P1's sets, an aligned write of a `Ub` word keeps `VcEnt` (the TCBs' `VCPU` words, the current thread) and `VcOut`
(the block base, the ASID-table words). -/
theorem vcUF_Ub (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (W : UbA st H Cs OS Vc Pp Ub s) {Vc' : Set U64} {vcpuOf : U64 → U64} {Pre : S → Prop}
    (hPre : ∀ x, Pre x → L.ksb x = L.ksb s ∧ ∃ Ω Rp Nt Ac', BXI st H.tcbs Cs Ω H H.frame Rp H.scs Nt H.scBits Ac' x) :
    E2EVA.VcUF st (layoutA H (L.ksb s) n OS Ub) Vc' vcpuOf Pre := by
  intro x b v hx hE hO hb hba
  obtain ⟨hk, Ω, Rp, Nt, Ac', hB⟩ := hPre x hx
  have hU := usrW_of_vcTy W.vty hk hb
  have h0 := hB.1.choose_spec.choose_spec
  have et : ∀ hi : U64, hi.val < 128 → L.mem (L.wr x b v) (atAF (L.ksb x) hi) = L.mem x (atAF (L.ksb x) hi) := by
    intro hi hhi
    have hv := atAF_val E.ksw hhi
    have h8 := E.ksb8
    rw [hk]
    exact mem_wr_ne' hba (by unfold Aligned; omega) fun e => ubTab E P W hhi (e ▸ hb)
  refine ⟨⟨fun t ht => ?_, ?_⟩, ⟨?_, fun hi hhi => ?_⟩⟩
  · exact (usr_tcb hU h0.tcbs ht (o := 3664#u64) (by simp) (by simp) v).trans (hE.vof t ht)
  · rw [(cur_wrU hB hU v).1]; exact hE.ctub
  · rw [L.ksb_wr]; exact hO.ks
  · rw [L.ksb_wr, et hi hhi]; exact hO.pool hi hhi

end

/-! ## The witnesses -/

section wit
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- **`K` is the bridge layout at `Ub` of a state with `EntryInvA ∧ PlaceA ∧ UbA`** (VCPU set `Vc`). -/
def LayWb (Vc : Set U64) (K : KLayout) : Prop :=
  ∃ (s : S) (H : Heap) (Cs OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (n : Nat) (Ub : Set U64),
    K = layoutA H (L.ksb s) n OS Ub ∧ EntryInvA st H Cs OS U Ac Pp Tb Lv s ∧ PlaceA st H OS U Pp s ∧
      UbA st H Cs OS Vc Pp Ub s ∧ (∀ c : U64, c ∈ Cs ↔ c.val < n) ∧ n ≤ 128

theorem LayWb.of {H : Heap} {Cs OS U Ac Pp Tb Vc Ub : Set U64} {Lv : U64 → Nat} {s : S} {n : Nat}
    (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s) (W : UbA st H Cs OS Vc Pp Ub s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) : LayWb st Vc (layoutA H (L.ksb s) n OS Ub) :=
  ⟨s, H, Cs, OS, U, Ac, Pp, Tb, Lv, n, Ub, rfl, E, P, W, hcs, hn⟩

variable {Vc : Set U64} {K : KLayout}

/-- **The layout facts of a bridge layout at `Ub`** (the five of `LayW.lay`). -/
theorem LayWb.lay (h : LayWb st Vc K) :
    RegionOK K ∧ Fl4ProofsA64.P2.E2E.UserOK K ∧ VmLayA K ∧ RegionOKX K ∧ ∀ b ∈ K.user, region K b = .none := by
  obtain ⟨s, H, Cs, OS, U, Ac, Pp, Tb, Lv, n, Ub, rfl, E, P, W, hcs, hn⟩ := h
  exact ⟨regionOK_Ub E P W hcs hn, userOK_Ub E P W hcs hn, vmLayA_Ub E P W hcs hn, regionOKX_Ub E P W hcs hn,
    userNone_Ub E P W hcs hn⟩

/-- This core's node words are no user words, wherever `StLay` holds (`StPremA.nu`). -/
theorem LayWb.nodeNU (h : LayWb st Vc K) {T Scs : Set U64} {Z : U64 → Nat} {s : S}
    (hl : StLay K st T Scs Z s) : ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ∉ K.user := fun o ho hu => by
  have e := h.lay.2.2.2.2 _ hu
  rw [hl.nd o ho] at e
  cases e

/-- **`VcU` of a bridge layout at `Ub`** (P2-A64X's `vu`). -/
theorem LayWb.vcU (h : LayWb st Vc K) : ∀ b ∈ K.user, ¬ InVcA Vc b := by
  obtain ⟨s, H, Cs, OS, U, Ac, Pp, Tb, Lv, n, Ub, rfl, -, -, W, -, -⟩ := h
  exact vcU_Ub W

variable (st) in
/-- **The index's P1 sets are those of a bridge layout at `Ub`** (`LayIx` at `Ub`). -/
def LayIxb (K : KLayout) (T Cs : Set U64) (H : Heap) (Sg Scs : Set U64) (Z : U64 → Nat) : Prop :=
  ∃ (σ : S) (Cs' OS U Ac Pp Tb Vc Ub : Set U64) (Lv : U64 → Nat) (n : Nat),
    K = layoutA H (L.ksb σ) n OS Ub ∧ EntryInvA st H Cs' OS U Ac Pp Tb Lv σ ∧ PlaceA st H OS U Pp σ ∧
      UbA st H Cs' OS Vc Pp Ub σ ∧ (∀ c : U64, c ∈ Cs' ↔ c.val < n) ∧ n ≤ 128 ∧
      T = H.tcbs ∧ Sg = H.frame ∧ Scs = H.scs ∧ Z = H.scBits ∧ ∀ c ∈ Cs, c ∈ Cs'

variable {T Cs Sg Scs : Set U64} {H : Heap} {Z : U64 → Nat}

theorem LayIxb.of {Cs OS U Ac Pp Tb Vc Ub : Set U64} {Lv : U64 → Nat} {σ : S} {n : Nat}
    (E : EntryInvA st H Cs OS U Ac Pp Tb Lv σ) (P : PlaceA st H OS U Pp σ) (W : UbA st H Cs OS Vc Pp Ub σ)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) :
    LayIxb st (layoutA H (L.ksb σ) n OS Ub) H.tcbs Cs H H.frame H.scs H.scBits :=
  ⟨σ, Cs, OS, U, Ac, Pp, Tb, Vc, Ub, Lv, n, rfl, E, P, W, hcs, hn, rfl, rfl, rfl, rfl, fun _ h => h⟩

/-- **A user word of the layout is a `UsrW` word** at every state with the layout's kernel base (`VcTy.usr`). -/
theorem LayIxb.usrW (h : LayIxb st K T Cs H Sg Scs Z) {X : S} (hk : L.ksb X = K.ksb) {b : U64}
    (hb : b ∈ K.user) : UsrW st T Cs H Sg Scs Z X b := by
  obtain ⟨σ, Cs', OS, U, Ac, Pp, Tb, Vc, Ub, Lv, n, rfl, -, -, W, -, -, rfl, rfl, rfl, rfl, hC⟩ := h
  exact usrW_mono (usrW_of_vcTy W.vty hk hb) hC

variable {Ω Rp Nt Ac : Set U64}

/-- **`StPremA.eu`** [J] discharged at a bridge-layout index at `Ub`. -/
theorem stEuUb_of (h : LayIxb st K T Cs H Sg Scs Z) {target : U64} :
    ∀ (s : S) b v, StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target s → b ∈ K.user → Aligned b →
      StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target (L.wr s b v) := fun s b v hE hb _ => by
  have h0 := hE.inv.1.choose_spec.choose_spec
  exact stEnt_wrU hE (h.usrW (ksb_of_stLayA hE.lay (h0.nodes _ h0.cur)) hb) v

/-- **`IrqPremA.eu`** [J] discharged at a bridge-layout index at `Ub`. -/
theorem irqEuUb_of (h : LayIxb st K T Cs H Sg Scs Z) {irq : U64} :
    ∀ (s : S) b v, IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq s → b ∈ K.user → Aligned b →
      IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq (L.wr s b v) := fun s b v hE hb _ => by
  have h0 := hE.inv.1.choose_spec.choose_spec
  exact irqEnt_wrU hE (h.usrW (ksb_of_stLayA hE.lay (h0.nodes _ h0.cur)) hb) hb v

end wit

end

end Fl4ProofsA64.P2.S1b
