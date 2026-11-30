/-
# P2 (AArch64, A64-P3 gens 2–4, stage S1b): the layout bridge from A64 P1

The A64 P2 paths take their layout facts as [J] premises over a `KLayout` (`RegionOK`, `UserOK`, `RegionOKX`,
`VmLayA`, `StLay`, the table half of `AsidOff`, the layout half of `IrqLay`, P2-A64S gen 5's proposed `SlNUK`). On
x86_64 they come from P3's joint invariant (`OwnMap.layP_of_JAtZ`, `SlJAtZ.*`). Here they come from FL4-memory facts
only: A64 P1's facts at an entry state (`EntryInvA`, the **S1a interface**) and the placement facts A64 P1 does not
carry yet (`PlaceA`, each an S1a obligation, named and tagged below).

* **`EntryInvA`** (the interface the a64 P1 line's reachable entry invariant `SysL ∧ SymL ∧ VcCap ∧ BlkOK ∧ …` plugs
  into; no reachability proof here): `HeapOK H`, `BXI` over P1's heap-set convention (`T = H.tcbs`, `Ω = H.omega`,
  `Sg = H.frame`, …), `OSOK` of the slot set `OS`, P1's `UserOK` of the user words `U`, and `VsTy` (the ASID table's
  nonzero entries are pools of `Pp`). All are existing A64 P1 statements.
* **`PlaceA`** [J] (FL4-memory placement, not yet an A64 P1 invariant; x86_64's sources in each docstring).
* **`layoutAS H ksb n Sl U`**: the layout of these ghosts with slot set `Sl ⊆ OS`. Gen 3 (the Architect's ruling
  of 2026-11-30 00:08Z, option (b): an AArch64 TCB has seven cap slots, `LayP` / `VmLayA` from offset 224):
  **`layoutA`** (`Sl = OS`, the TCBs' seven slots, `SLOT_HIGH_VSPACE` = 6 included) is the one layout of every A64
  local path: `LayP`, `RegionOK`, `UserOK`, `RegionOKX` (gen 4: P2-A64S's `SlLay.RegionOKX` moved to the 224 bound,
  the Architect's ruling of 00:45Z), `VmLayA`, `StLay` and (`P2/S1bIrq.lean`) `IrqLay` hold at it. (Gen 3's
  `layoutA6`, `OS` without slot 6 for the old offset-192 `RegionOKX`, is gone.)
* Bridges: `layP_of_P1`, `regionOK_of_P1`, `userOK_of_P1`, `regionOKX_of_P1`, `vmLayA_of_P1`,
  `stLay_of_P1`, `asidTab_of_P1`, `asidPool_of_P1`, `slNUK_of_P1`.

Gen 10 (the Architect's ruling of 02:37Z, after the a64 line's `bxi_heapKsOff_false`): `PlaceA.ks` takes x86_64's
`JKern.hks` / `JKern.hksIn` shape (`ks`: non-`other` objects off the block; `ksIn`: `other` objects off it or inside
the globals `[ksb, ksb + 223488)` or the ASID table `[ksb + 772352, ksb + 773376)`), so `BXI` at `H.omega` (whose
`ksΩ` makes the globals `other`-object words) and `PlaceA` hold together (`P2/S1bKsWit.lean`). The uses of "no object
in the block" read the non-`other` half (`tabW_out`, `asidTabOff_of_P1`) or the new explicit slot placement
`PlaceA.slotKs` (`none_of_block`, now with the slot premise `hsl`; `ksNone_of_P1`, `asidTab_of_P1`, `lowW_of_P1`,
the last now below the IRQ node, offset 43232, whose slots are `OS` slots).

Hypotheses beside `EntryInvA` / `PlaceA`: the layout's cores are `Cs` numbered from 0 (`hcs`, x86_64's `SlJAtZ.cs`)
and at most 128 (`hn`, [P] AArch64's `layout::MAX_NODES`: the 128 nodes end at `ks::ASID_TABLE` = 772352).
-/
import Fl4ProofsA64.P2.SlJLayA
import Fl4ProofsA64.P2.VmPre
import Fl4ProofsA64.P2.FootTimerSetOwn
import Fl4ProofsA64.P1.QueueVsTy
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.S1b
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P1.W7.R.ST (OSOK)
open Fl4ProofsA64.P2.OwnMap (KLayout region InNode InW fld TcbSlot RegionOK LayP regionOK_of userOK_of
  region_tcb_inv region_slot_inv region_ntfn_inv region_sc_inv fld_val align8)
open Fl4ProofsA64.P2.PathObl (RegionOKX VmLayA AsidOff regionOKX_of slj_region_node slj_slotIdx_val)
open Fl4ProofsA64.P2 (StLay)

noncomputable section
open Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-! ## The interface -/

variable (st) in
/-- **The S1a interface** (module docstring): A64 P1's facts at an entry state over the typed heap `H`, the cores
`Cs`, the slot set `OS`, the user words `U`, the active SCs `Ac` and the VSpace ghosts `Pp`, `Tb`, `Lv`. -/
structure EntryInvA (H : Heap) (Cs OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (s : S) : Prop where
  heap : HeapOK H
  bxi : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
  os : OSOK H.tcbs H.omega H.frame OS
  user : Fl4ProofsA64.P1.UserOK st H.tcbs Cs H.omega H U s
  vs : VsTy st (L.ksb s) Pp Tb Lv s
  /-- The whole kernel-state block (`ks::SIZE` = 788736, the ASID table included) does not wrap: A64 P1's
  `A64Layout.ksw` widened to `ks::SIZE` (the a64 line's Architect ruling of 23:39Z; on this base `ksw` has
  `+ 223488`). -/
  ksw : (L.ksb s).val + 788736 ≤ 2 ^ 64

variable (st) in
/-- **The placement facts A64 P1 does not carry yet** [J] (each an S1a obligation, x86_64's P3 source named). -/
structure PlaceA (H : Heap) (OS U Pp : Set U64) (s : S) : Prop where
  /-- (gen 10, the Architect's ruling of 02:37Z: x86_64's `JKern.hks` shape) No heap object but an `other` one meets
  the kernel-state block `[ksb, ksb + 788736)` (`ks::SIZE`: globals, IRQ state, the 128 nodes, the ASID table)
  (x86_64: `JKern.hks`; a64's `HeapKsOff`, non-`other` half). -/
  ks : ∀ p k, H p = some k → (∀ z, k ≠ .other z) →
    p.val + 2 ^ k.bits ≤ (L.ksb s).val ∨ (L.ksb s).val + 788736 ≤ p.val
  /-- (gen 10, same ruling: x86_64's `JKern.hksIn` shape) An `other` object is off the block or inside one of its two
  static regions: the globals `[ksb, ksb + 223488)` or the ASID table `[ksb + 772352, ksb + 773376)` (both modelled
  as static `other` objects of `H`; the 128 nodes in between stay object-free) (a64's `HeapKsOff`, `other` half). -/
  ksIn : ∀ p z, H p = some (.other z) → p.val + 2 ^ z ≤ (L.ksb s).val ∨ (L.ksb s).val + 788736 ≤ p.val ∨
    ((L.ksb s).val ≤ p.val ∧ p.val + 2 ^ z ≤ (L.ksb s).val + 223488) ∨
    ((L.ksb s).val + 772352 ≤ p.val ∧ p.val + 2 ^ z ≤ (L.ksb s).val + 773376)
  /-- (gen 10) **No slot of `OS` meets the globals below the IRQ node (`[ksb, ksb + 43232)`: the first 224 bytes and
  the IRQ-state table) or the ASID table** — the explicit placement that `ks` no longer gives once `other` objects
  may lie in the block (`OS`'s kernel-global slots are the IRQ node's, `ks::IRQ_NODE` = 43232) (a64's `IrqStApart`,
  `P1/QueueSlotTyIrq.lean`, widened to offset 0 and the table; x86_64: `JAtZ.th_dom`, `TopPlaced.vo`). -/
  slotKs : ∀ x ∈ OS, (x.val + 32 ≤ (L.ksb s).val ∨ (L.ksb s).val + 43232 ≤ x.val) ∧
    (x.val + 32 ≤ (L.ksb s).val + 772352 ∨ (L.ksb s).val + 773376 ≤ x.val)
  /-- Every slot of `OS` is 32-aligned inside one heap object: a TCB (below offset 224) or an `other` object
  (x86_64: `JPlaced.slot_in`; A64 P1's `OSOK` has 8-alignment and word classes only). -/
  slot : ∀ x ∈ OS, x.val % 32 = 0 ∧ ∃ q k, H q = some k ∧ q.val ≤ x.val ∧ x.val + 32 ≤ q.val + 2 ^ k.bits ∧
    (k = .tcb → x.val + 32 ≤ q.val + 224) ∧ (k = .tcb ∨ ∃ z, k = .other z)
  /-- (gen 3: seven slots, `SLOT_HIGH_VSPACE` = 6 included, AArch64 `NUM_SLOTS` = 7) A TCB's slots `0..6` are slots
  of `OS` (x86_64: `JPlaced.tcb`, six slots; a64 gen 104 found a `SysL` form false at the retype end, so this is an
  entry fact). -/
  tslot : ∀ t, H t = some .tcb → ∀ i : U64, i.val < 7 → slotIdx t i ∈ OS
  /-- User words are off the kernel-state block (x86_64: `KsApart.buf`; par/a64-next's `SysL.fo` (`FrOff`) has it
  for frame caps' objects). -/
  userKs : ∀ b ∈ U, b.val < (L.ksb s).val ∨ (L.ksb s).val + 788736 ≤ b.val
  /-- User words are off the notifications' 64 bytes (P1's `UserOK` has the first 16 only). -/
  userNt : ∀ b ∈ U, ∀ p, H p = some .ntfn → ¬ InW p 64 b
  /-- An ASID pool of `Pp` is a 4 KiB `other` object of the heap (x86_64: `VsRel.pool`, `SpecCover.arch`). -/
  pool : ∀ p ∈ Pp, H p = some (.other 12)
  /-- No capability slot starts inside a pool (x86_64: `TopPlaced.vo`). -/
  poolNS : ∀ p ∈ Pp, ∀ x ∈ OS, ¬ InW p 4096 x
  /-- No user word lies in a pool (x86_64: `TopPlaced.disj`). -/
  poolU : ∀ p ∈ Pp, ∀ b ∈ U, ¬ InW p 4096 b

/-- **The layout of the ghosts with slot set `Sl`** (module docstring). -/
def layoutAS (H : Heap) (ksb : U64) (n : Nat) (Sl U : Set U64) : KLayout where
  heap := H
  ksb := ksb
  ncores := n
  slots := Sl
  user := U

/-- **The bridge layout** (gen 3): every slot of `OS`, a TCB's seven slots included. -/
abbrev layoutA (H : Heap) (ksb : U64) (n : Nat) (OS U : Set U64) : KLayout := layoutAS H ksb n OS U

variable {H : Heap} {Cs OS U Ac Pp Tb Sl : Set U64} {Lv : U64 → Nat} {s : S} {n : Nat}

/-! ## Small facts -/

/-- (gen 10) **Where a heap object lies against the block**, both `PlaceA` fields together: off it, or inside one of
its two static regions. -/
theorem PlaceA.ks_node (P : PlaceA st H OS U Pp s) {p : U64} {k : HKind} (hp : H p = some k) :
    p.val + 2 ^ k.bits ≤ (L.ksb s).val ∨ (L.ksb s).val + 788736 ≤ p.val ∨
      ((L.ksb s).val ≤ p.val ∧ p.val + 2 ^ k.bits ≤ (L.ksb s).val + 223488) ∨
      ((L.ksb s).val + 772352 ≤ p.val ∧ p.val + 2 ^ k.bits ≤ (L.ksb s).val + 773376) := by
  by_cases hk : ∀ z, k ≠ .other z
  · rcases P.ks p k hp hk with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · push_neg at hk
    obtain ⟨z, rfl⟩ := hk
    exact P.ksIn p z hp

theorem EntryInvA.sq (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) :
    ∃ Q R, SchedQueuesInv st H.tcbs Cs H.omega H s Q R := E.bxi.1

/-- The kernel-state base is word aligned (`NodePlaced.align` of the current core). -/
theorem EntryInvA.ksb8 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) : (L.ksb s).val % 8 = 0 := by
  obtain ⟨Q, R, q⟩ := E.sq
  have h := (q.nodes _ q.cur).align
  simp only [LawfulStore.nodeBase] at h
  omega

/-- A user word is aligned, off every TCB and node of `Cs`, and no `Ω` word. -/
theorem EntryInvA.uw (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) {b : U64} (hb : b ∈ U) :
    OutsideObjs st H.tcbs Cs s b ∧ b ∉ H.omega := ⟨(E.user b hb).1, (E.user b hb).2.1⟩

/-- An aligned word of a reply, SC or `other` object is an `Ω` word. -/
theorem omega_of {b p : U64} {k : HKind} (hb : Aligned b) (hp : H p = some k)
    (hk : k = .reply ∨ (∃ z, k = .sc z) ∨ (∃ z, k = .other z)) (hin : InW p (2 ^ k.bits) b) : b ∈ H.omega := by
  refine ⟨hb, p, k, hp, ?_, hin⟩
  rcases hk with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

/-! ## `LayP` -/

/-- **`LayP` of the layout from the S1a interface and `PlaceA`**, for any slot set inside `OS`. -/
theorem layP_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (hSl : ∀ x ∈ Sl, x ∈ OS) :
    LayP (layoutAS H (L.ksb s) n Sl U) where
  heap := E.heap
  node c hc p k hp := by
    show p.val + 2 ^ k.bits ≤ (L.ksb s).val + 223488 + c.val * 4288 ∨
      (L.ksb s).val + 223488 + c.val * 4288 + 4288 ≤ p.val
    have hc' : c.val < 128 := by simp only [layoutAS] at hc; omega
    rcases P.ks_node hp with h | h | h
    · left; omega
    · right; omega
    · rcases h with h | h
      · left; omega
      · right; omega
  slot p hp := P.slot p (hSl p hp)
  user x hx p k hp hk hin := by
    obtain ⟨hO, hΩ⟩ := E.uw hx
    rcases hk with rfl | rfl | ⟨z, rfl⟩
    · rcases hO.2.1 p hp with h | h
      · exact absurd hin.1 (by omega)
      · have := hin.2; simp only [HKind.bits] at this; omega
    · exact P.userNt x hx p hp hin
    · exact hΩ (omega_of hO.1 hp (Or.inr (Or.inl ⟨z, rfl⟩)) hin)
  userSlot x hx p hp hin := by
    obtain ⟨hO, hΩ⟩ := E.uw hx
    obtain ⟨hal, hw⟩ := E.os.slot p (hSl p hp)
    have hf := E.os.fit p (hSl p hp)
    obtain ⟨i1, i2⟩ := hin
    have hxv : x.val < 2 ^ 64 := by have := x.hBounds; simpa [U64.size_def, U64.numBits] using this
    let o : U64 := ⟨BitVec.ofNat 64 (x.val - p.val)⟩
    have hov : o.val = x.val - p.val := by
      show (BitVec.ofNat 64 (x.val - p.val)).toNat = _
      simp only [BitVec.toNat_ofNat]; omega
    have hxe : core.num.U64.wrapping_add p o = x := by
      apply UScalar.eq_of_val_eq
      rw [show core.num.U64.wrapping_add p o = fld p o from rfl, fld_val (by omega), hov]; omega
    have hc := hw o (by omega) (by have h1 := hO.1; unfold Aligned at hal h1; omega)
    rw [hxe] at hc
    rcases hc with ⟨t, ht, K, hK, e⟩ | ⟨hx', -⟩
    · have hta := (E.sq.choose_spec.choose_spec.tcbs t ht).fits
      have hev : x.val = t.val + K.val := by
        rw [e, show core.num.U64.wrapping_add t K = fld t K from rfl, fld_val (by omega)]
      rcases hO.2.1 t ht with h | h <;> omega
    · exact hΩ hx'

/-- **`RegionOK` of the layout** [J] discharged (`E2E.Fl4Step.ser`'s / `E2EFl4A`'s `RegionOK K0`). -/
theorem regionOK_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (hSl : ∀ x ∈ Sl, x ∈ OS) :
    RegionOK (layoutAS H (L.ksb s) n Sl U) :=
  regionOK_of (layP_of_P1 E P hcs hn hSl)

/-- **`UserOK` of the layout** [J] discharged. -/
theorem userOK_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (hSl : ∀ x ∈ Sl, x ∈ OS) :
    Fl4ProofsA64.P2.E2E.UserOK (layoutAS H (L.ksb s) n Sl U) :=
  userOK_of (layP_of_P1 E P hcs hn hSl)

/-! ## The layout facts `regionOKX_of` takes -/

theorem slotIdx_in (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) {t i : U64} (ht : H t = some .tcb)
    (hi : i.val < 7) : (slotIdx t i).val = t.val + 32 * i.val ∧ t.val % 4096 = 0 ∧ t.val + 4096 ≤ 2 ^ 64 := by
  have hf := E.heap.fits t _ ht
  have ha := E.heap.align t _ ht
  simp only [HKind.bits] at hf ha
  exact ⟨slj_slotIdx_val (by omega), by omega, by omega⟩

/-- (gen 3) **A TCB's seven slots are slots of `layoutA`, TCB slots.** -/
theorem tslots_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s) {t : U64}
    (ht : H t = some .tcb) {i : U64} (hi : i.val < 7) :
    slotIdx t i ∈ (layoutA H (L.ksb s) n OS U).slots ∧ TcbSlot (layoutA H (L.ksb s) n OS U) (slotIdx t i) := by
  obtain ⟨hv, -, -⟩ := slotIdx_in E ht hi
  exact ⟨P.tslot t ht i hi, t, ht, by rw [hv]; omega, by rw [hv]; omega⟩

/-- User words are off the endpoints and replies. -/
theorem userEp_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) :
    ∀ x ∈ (layoutAS H (L.ksb s) n Sl U).user, ∀ p k, (layoutAS H (L.ksb s) n Sl U).heap p = some k →
      (k = .ep ∨ k = .reply) → ¬ InW p (2 ^ k.bits) x := by
  intro x hx p k hp hk hin
  obtain ⟨hO, hΩ⟩ := E.uw hx
  rcases hk with rfl | rfl
  · have hal := hO.1
    have hep := E.heap.align p _ hp
    simp only [HKind.bits] at hin hep
    unfold Aligned at hal
    rcases (E.user x hx).2.2 p (Or.inl hp) with h | h
    · exact absurd hin.1 (by omega)
    · exact absurd hin.2 (by omega)
  · exact hΩ (omega_of hO.1 hp (Or.inl rfl) hin)

/-- User words are off the nodes of the layout's cores. -/
theorem userNode_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) :
    ∀ x ∈ (layoutAS H (L.ksb s) n Sl U).user, ∀ c, ¬ InNode (layoutAS H (L.ksb s) n Sl U) c x := by
  intro x hx c ⟨hc, h1, h2⟩
  have := (E.uw hx).1.2.2 c ((hcs c).2 hc)
  simp only [LawfulStore.nodeBase, layoutAS] at this h1 h2
  omega

/-- **A word of the kernel-state block outside every node is in no region.** -/
theorem none_of_block (P : PlaceA st H OS U Pp s) (hSl : ∀ x ∈ Sl, x ∈ OS) {b : U64}
    (h1 : (L.ksb s).val ≤ b.val) (h2 : b.val < (L.ksb s).val + 788736)
    (hnd : ∀ c, ¬ InNode (layoutAS H (L.ksb s) n Sl U) c b) (hsl : ∀ x ∈ OS, ¬ InW x 32 b) :
    region (layoutAS H (L.ksb s) n Sl U) b = .none := by
  have hobj : ∀ p k, H p = some k → (∀ z, k ≠ .other z) → ¬ InW p (2 ^ k.bits) b := by
    intro p k hp hk ⟨g1, g2⟩
    rcases P.ks p k hp hk with e | e <;> omega
  unfold region
  rw [dif_neg (fun ⟨c, hc⟩ => hnd c hc), dif_neg (fun ⟨p, hp, hpb⟩ => hsl p (hSl p hp) hpb),
    dif_neg (fun ⟨t, ht, htb⟩ => hobj t _ ht (by intro z e; cases e) htb),
    dif_neg (fun ⟨p, hp, hpb⟩ => hobj p _ hp (by intro z e; cases e) hpb), dif_neg, dif_neg]
  · rintro ⟨p, z, hp, hpb⟩
    exact hobj p _ hp (by intro z' e; cases e) hpb
  · rintro ⟨p, ⟨hp, hpb⟩ | ⟨hp, hpb⟩⟩
    · exact hobj p _ hp (by intro z e; cases e) hpb
    · exact hobj p _ hp (by intro z e; cases e) hpb

/-- The kernel globals of the first 256 bytes are in no region. -/
theorem ksNone_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (hSl : ∀ x ∈ Sl, x ∈ OS) :
    ∀ b, Aligned b → (layoutAS H (L.ksb s) n Sl U).ksb.val ≤ b.val →
      b.val < (layoutAS H (L.ksb s) n Sl U).ksb.val + 256 → region (layoutAS H (L.ksb s) n Sl U) b = .none := by
  intro b _ h1 h2
  simp only [layoutAS] at h1 h2
  exact none_of_block P hSl h1 (by omega) (fun c ⟨_, g1, _⟩ => by simp only [layoutAS] at g1; omega)
    fun x hx ⟨g1, g2⟩ => by rcases (P.slotKs x hx).1 with e | e <;> omega

theorem atAF_val (hf : (L.ksb s).val + 788736 ≤ 2 ^ 64) {hi : U64} (hhi : hi.val < 128) :
    (atAF (L.ksb s) hi).val = (L.ksb s).val + 772352 + 8 * hi.val := by
  unfold atAF
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  omega

/-- **The ASID table is in no region and aligned** (`RegionOKX.asidT`, `IrqLay.tab`'s first half). -/
theorem asidTab_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (hSl : ∀ x ∈ Sl, x ∈ OS) :
    ∀ hi : U64, hi.val < 128 → region (layoutAS H (L.ksb s) n Sl U) (atAF (L.ksb s) hi) = .none ∧
      Aligned (atAF (L.ksb s) hi) := by
  intro hi hhi
  have hv := atAF_val E.ksw hhi
  have h8 := E.ksb8
  refine ⟨none_of_block P hSl (by omega) (by omega) (fun c ⟨hc, _, g2⟩ => ?_)
    (fun x hx ⟨g1, g2⟩ => ?_), by unfold Aligned; omega⟩
  · simp only [layoutAS] at hc g2
    omega
  · rcases (P.slotKs x hx).2 with e | e <;> omega

/-- **`RegionOKX` of `layoutA`** [J] discharged (`sl_localPathG`'s `hX`; gen 4: `RegionOKX` at the 224 bound, so the
syscall path shares `layoutA` with the timer, `TCB_SetTimer` and VM-fault paths). -/
theorem regionOKX_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) : RegionOKX (layoutA H (L.ksb s) n OS U) :=
  regionOKX_of (layP_of_P1 E P hcs hn fun _ h => h) (fun t ht i hi => P.tslot t ht i hi) (userEp_of_P1 E)
    (userNode_of_P1 E hcs) (ksNone_of_P1 E P hcs hn fun _ h => h) (asidTab_of_P1 E P hcs hn fun _ h => h)

/-! ## `VmLayA`, `StLay` -/

/-- **User words are in no region.** -/
theorem userNone_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (hSl : ∀ x ∈ Sl, x ∈ OS) :
    ∀ b ∈ U, region (layoutAS H (L.ksb s) n Sl U) b = .none := by
  intro b hb
  have h := layP_of_P1 E P hcs hn hSl
  have hE := userEp_of_P1 (n := n) (Sl := Sl) E b hb
  have hu := h.user b hb
  unfold region
  rw [dif_neg (fun ⟨c, hc⟩ => userNode_of_P1 E hcs b hb c hc),
    dif_neg (fun ⟨p, hp, hpb⟩ => h.userSlot b hb p hp hpb), dif_neg (fun ⟨t, ht, htb⟩ => hu t _ ht (Or.inl rfl) htb),
    dif_neg (fun ⟨p, hp, hpb⟩ => hu p _ hp (Or.inr (Or.inl rfl)) hpb), dif_neg, dif_neg]
  · rintro ⟨p, z, hp, hpb⟩
    exact hu p _ hp (Or.inr (Or.inr ⟨z, rfl⟩)) hpb
  · rintro ⟨p, ⟨hp, hpb⟩ | ⟨hp, hpb⟩⟩
    · exact hE p _ hp (Or.inl rfl) hpb
    · exact hE p _ hp (Or.inr rfl) hpb

/-- **`VmLayA` of `layoutA`** [J] discharged (`VmFPremA.lay`, `VxLay.base`; gen 3: TCB words from 224, seven
slots). -/
theorem vmLayA_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) : VmLayA (layoutA H (L.ksb s) n OS U) := by
  have h := layP_of_P1 E P hcs hn (Sl := OS) fun _ h => h
  have h8 := E.ksb8
  refine
    { node := fun c b hb => slj_region_node hb
      tcbw := fun t ht off h1 h2 => ?_
      epw := fun p hp b hb => h.slj_region_obj hp (Or.inl rfl) hb
      rpw := fun p hp b hb => h.slj_region_obj hp (Or.inr rfl) hb
      slot8 := fun p hp => by have := (h.slot p hp).1; omega
      tcbA := fun t ht => E.sq.choose_spec.choose_spec.tcbs t ht
      user := fun b hb => ⟨userNone_of_P1 E P hcs hn (fun _ h => h) b hb, ?_⟩
      slotw := fun p hp b hb => h.slj_region_slot hp hb
      slotf := fun p hp => E.os.fit p hp
      tslot := fun t ht i sl hs hi => ?_
      ks := ksNone_of_P1 E P hcs hn fun _ h => h
      ksf := ⟨h8, by have := E.ksw; show (L.ksb s).val + 223488 ≤ 2 ^ 64; omega⟩
      scw := fun p z hp b hb => h.region_sc hp hb }
  · have hv := h.tcb_fld ht h2
    exact h.region_tcb ht ⟨by omega, by omega⟩ (by omega)
  · rintro ⟨g1, g2⟩
    simp only [layoutAS] at g1 g2
    rcases P.userKs b hb with e | e <;> omega
  · obtain rfl : sl = slotIdx t i := Result.ok_injective (hs.symm.trans (tcb_slot_val t i))
    exact tslots_of_P1 E P ht hi

theorem ks_off_val (hf : (L.ksb s).val + 788736 ≤ 2 ^ 64) {o : U64} (ho : o.val < 788736) :
    (core.num.U64.wrapping_add (L.ksb s) o).val = (L.ksb s).val + o.val := by
  simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega

/-- A word of the first 256 bytes of the block: region `.none`, aligned when its offset is, no user word. -/
theorem ksW_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (hSl : ∀ x ∈ Sl, x ∈ OS) {o : U64} (ho : o.val < 256)
    (h8 : o.val % 8 = 0) :
    region (layoutAS H (L.ksb s) n Sl U) (core.num.U64.wrapping_add (L.ksb s) o) = .none ∧
      Aligned (core.num.U64.wrapping_add (L.ksb s) o) ∧ core.num.U64.wrapping_add (L.ksb s) o ∉ U := by
  have hv := ks_off_val E.ksw (o := o) (by omega)
  have hk := E.ksb8
  have ha : Aligned (core.num.U64.wrapping_add (L.ksb s) o) := by unfold Aligned; omega
  refine ⟨ksNone_of_P1 E P hcs hn hSl _ ha (by simp only [layoutAS]; omega) (by simp only [layoutAS]; omega), ha,
    fun hu => ?_⟩
  rcases P.userKs _ hu with e | e <;> omega

/-- **`StLay` of the layout** [J] discharged (`TCB_SetTimer`'s and the timer interrupt's layout facts), over P1's
set convention (`T = H.tcbs`, `Scs = H.scs`, `Z = H.scBits`). -/
theorem stLay_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (hSl : ∀ x ∈ Sl, x ∈ OS) :
    StLay (layoutAS H (L.ksb s) n Sl U) st H.tcbs H.scs H.scBits s := by
  have h := layP_of_P1 E P hcs hn hSl
  obtain ⟨Q, R, q⟩ := E.sq
  have hcd : layout.ks.CUR_DOMAIN.val = 8 := by simp [layout.ks.CUR_DOMAIN]
  have hdt : layout.ks.DOMAIN_TIME.val = 16 := by simp [layout.ks.DOMAIN_TIME]
  have w1 := ksW_of_P1 E P hcs hn hSl (o := layout.ks.CUR_DOMAIN) (by omega) (by omega)
  have w2 := ksW_of_P1 E P hcs hn hSl (o := layout.ks.DOMAIN_TIME) (by omega) (by omega)
  refine ⟨fun o ho => ?_, fun t ht k h1 h2 => ?_, fun p hp b hb => ?_, w1.1, w2.1, w1.2.1, w2.2.1,
    userNone_of_P1 E P hcs hn hSl, w1.2.2, w2.2.2⟩
  · have hv := nodeAt_val (q.nodes _ q.cur) ho
    refine slj_region_node ⟨(hcs _).1 q.cur, ?_, ?_⟩ <;> simp only [layoutAS] <;> rw [hv] <;>
      simp only [LawfulStore.nodeBase] <;> omega
  · have hv := h.tcb_fld ht h2
    exact h.region_tcb ht ⟨by omega, by omega⟩ (by omega)
  · obtain ⟨z, hz⟩ := hp
    rw [Heap.scBits_eq hz] at hb
    exact h.region_sc hz hb

/-! ## The pools -/

/-- A pool the table names: a pool of `Pp`, a 4 KiB `other` object, and its word `lo` inside it. -/
theorem poolW_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s) {hi lo : U64}
    (hhi : hi.val < 128) (h0 : L.mem s (atAF (L.ksb s) hi) ≠ 0#u64) (hlo : lo.val < 512) :
    (L.mem s (atAF (L.ksb s) hi) ∈ Pp ∧ H (L.mem s (atAF (L.ksb s) hi)) = some (.other 12)) ∧
      (peAF (L.mem s (atAF (L.ksb s) hi)) lo).val = (L.mem s (atAF (L.ksb s) hi)).val + 8 * lo.val ∧
      (L.mem s (atAF (L.ksb s) hi)).val % 4096 = 0 ∧
      InW (L.mem s (atAF (L.ksb s) hi)) (2 ^ (HKind.other 12).bits) (peAF (L.mem s (atAF (L.ksb s) hi)) lo) := by
  have hov : (core.num.U64.wrapping_add 772352#u64 (core.num.U64.wrapping_mul hi 8#u64)).val =
      772352 + 8 * hi.val := by
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  have hP : L.mem s (atAF (L.ksb s) hi) ∈ Pp :=
    E.vs.tbl _ (by rw [hov]; omega) (by rw [hov]; omega) (by rw [hov]; omega) h0
  generalize L.mem s (atAF (L.ksb s) hi) = p at hP ⊢
  have hp := P.pool p hP
  have hf := E.heap.fits p _ hp
  have ha := E.heap.align p _ hp
  simp only [HKind.bits] at hf ha
  have hpv : (peAF p lo).val = p.val + 8 * lo.val := by
    unfold peAF
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  exact ⟨⟨hP, hp⟩, hpv, ha, by simp only [HKind.bits]; constructor <;> omega⟩

/-- **A pool word the table names is in no region, aligned and no user word** (`SlAccK.pool`, `IrqLay.tab`'s second
half, `SlNUK.pool`). -/
theorem asidPool_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (hSl : ∀ x ∈ Sl, x ∈ OS) :
    ∀ hi : U64, hi.val < 128 → L.mem s (atAF (L.ksb s) hi) ≠ 0#u64 → ∀ lo : U64, lo.val < 512 →
      Aligned (peAF (L.mem s (atAF (L.ksb s) hi)) lo) ∧
      region (layoutAS H (L.ksb s) n Sl U) (peAF (L.mem s (atAF (L.ksb s) hi)) lo) = .none ∧
      peAF (L.mem s (atAF (L.ksb s) hi)) lo ∉ U := by
  intro hi hhi h0 lo hlo
  have h := layP_of_P1 E P hcs hn hSl
  obtain ⟨hp, hpv, hpa, hin⟩ := poolW_of_P1 E P hhi h0 hlo
  generalize L.mem s (atAF (L.ksb s) hi) = p at hp hpv hpa hin ⊢
  refine ⟨by unfold Aligned; omega, ?_, fun hu => P.poolU p hp.1 _ hu ⟨by omega, by omega⟩⟩
  have hk : ∀ q k, H q = some k → (∀ z, k ≠ .other z) → ¬ InW q (2 ^ k.bits) (peAF p lo) := by
    intro q k hq hk' hq'
    obtain ⟨-, e⟩ := h.uniq hp.2 hq hin hq'
    exact hk' 12 e.symm
  unfold region
  rw [dif_neg (h.no_node hp.2 hin), dif_neg, dif_neg (fun ⟨t, ht, htb⟩ => hk t _ ht (by intro z e; cases e) htb),
    dif_neg (fun ⟨q, hq, hqb⟩ => hk q _ hq (by intro z e; cases e) hqb), dif_neg, dif_neg]
  · rintro ⟨q, z, hq, hqb⟩
    exact hk q _ hq (by intro z' e; cases e) hqb
  · rintro ⟨q, ⟨hq, hqb⟩ | ⟨hq, hqb⟩⟩
    · exact hk q _ hq (by intro z e; cases e) hqb
    · exact hk q _ hq (by intro z e; cases e) hqb
  · rintro ⟨x, hx, b1, b2⟩
    obtain ⟨-, q', k', hq', g1, g2, -, -⟩ := P.slot x (hSl x hx)
    have e' := (h.uniq hq' hp.2 ⟨by omega, by omega⟩ hin).1
    rw [e'] at g1
    exact P.poolNS p hp.1 x (hSl x hx) ⟨g1, by omega⟩

/-- **The table half of `AsidOff`** at an `Ω` holding the table words (x86_64's `OmegaU`: `Heap.omega` with the
VSpace words added), off `Sg = H.frame` (the table lies in no heap object). -/
theorem asidTabOff_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s) {hi : U64}
    (hhi : hi.val < 128) : atAF (L.ksb s) hi ∉ H.frame := by
  rintro ⟨-, p, k, hp, hk, g1, g2⟩
  have hv := atAF_val E.ksw hhi
  have hk' : ∀ z, k ≠ .other z := by
    rintro z rfl
    rcases hk with e | ⟨_, e⟩ | ⟨e, -⟩ <;> cases e
  rcases P.ks p k hp hk' with e | e <;> omega

/-- **P2-A64S gen 5's proposed `SlNUK`** (the region-`.none` kernel words the syscall path reads are no user words),
its three fields, discharged. -/
theorem slNUK_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s) :
    (∀ b, Aligned b → (L.ksb s).val ≤ b.val → b.val < (L.ksb s).val + 256 → b ∉ U) ∧
    (∀ hi : U64, hi.val < 128 → atAF (L.ksb s) hi ∉ U) ∧
    (∀ hi : U64, hi.val < 128 → L.mem s (atAF (L.ksb s) hi) ≠ 0#u64 → ∀ lo : U64, lo.val < 512 →
      peAF (L.mem s (atAF (L.ksb s) hi)) lo ∉ U) := by
  refine ⟨fun b _ h1 h2 hb => ?_, fun hi hhi hb => ?_, fun hi hhi h0 lo hlo hu => ?_⟩
  · rcases P.userKs b hb with e | e <;> omega
  · have hv := atAF_val E.ksw hhi
    rcases P.userKs _ hb with e | e <;> omega
  · obtain ⟨hp, hpv, -, -⟩ := poolW_of_P1 E P hhi h0 hlo
    exact P.poolU _ hp.1 _ hu ⟨by omega, by omega⟩

end

end

end Fl4ProofsA64.P2.S1b
