/-
P3 (aarch64, A64-P3 S3 gen 2, S4 step 2): **frame lemmas for `JAtZAX` and `SInvXA`** — the twins of x86's
`StateRel.of_agree` (P3/UntypedPml4), `SchedRel.memFrame` (P3/VsTop), `SlotsSame` (P3/IpcSlotsSame), `CdtRel.of_same`
(P3/Restart) and the `JAtZB.*_frame*` family (P3/XTopJointStep, XTopJointReadFpu `frameWrJ`), in one place.

**Implementation side.** `FootA Z s` is every word the relation reads at `s`:
* the four words of every slot (`IsSlotA` and the CNode slots by `ofBl` index, `CnSlotA`): cap words `+0` / `+8`
  (`capAtA`), `PREV` `+16` and `NEXT` `+24` (`TreeA`'s `MdbLk`, `revA`);
* every core's node words `CUR_THREAD`, `IDLE_THREAD`, `CUR_SC`, `IDLE_SC`, and the current core's `SCHED_ACTION`,
  `CUR_TIME`;
* every TCB's `STATE`, `SC`, `AFFINITY`, `VCPU` (+3664), `RUN_VCPU` (+3672); every SC's `TCB` (+24); every VCPU's
  `TCB` (+0) and `RUN_CALLER` (+24);
* (gen 3) the IRQ state words of FL4's 5376 IRQs; the current core's `CONSUMED` / `REPROGRAM`, the global
  `CUR_DOMAIN` / `DOMAIN_TIME`, every TCB's `PRIO` / `DOMAIN`, every SC's `REFILL_MAX` (`SchedRestA`). Gen 3 states `FootA` as an inductive, one constructor per kind of
  word, so a new relation field adds a constructor.

`SameA Z s s'` (the kernel base and core kept, the footprint's words equal) gives **`JAtZAX.of_mem`**.
**`JAtZAX.of_writesIn`**: a step that writes only `W` words (A64 P1's `WritesIn`), none of them in the `JAtZAX`, given that the footprint's words are aligned; **`FootA.aligned`** proves that from the
placement (`PlaceA.align` for the slots and TCBs) and three alignment facts of what `JAtZA` does not place (the
nodes, the SCs and the VCPUs: hypotheses; the nodes' from A64 P1's `NodePlaced` at entry level, `P3/EntryA`).

**Gen 5 (ruling 11:09Z item 3, in place): slot vs non-slot footprint.** `FootA` is now the slot words (`slot`) or a
**`FootNA`** word (`nslot`: every non-slot word above); `SameNA` agrees on `FootNA` only, and `SchedRelA.of_mem`,
`IrqRelA.of_mem`, `SchedRestA.of_mem` (and the `SameNA.*` word lemmas, gen 2–3's `SameA.node` … `SameA.tcb2W`) take
it. **`JAtZAX.of_slot`**: `SameNA`, a slot-only spec step (**`SpecSlotA`**: every object kept or a CNode of the same
radix before and after, the globals `SpecGlobA` kept), the CSpace / CDT relations re-established at a new ghost
`G'`, and every slot's cap naming counted objects (`CapObjOkA`) give `JAtZAX` at `{Z with G := G'}`; **one lemma,
`JAtZAX.of_slotWrites`**, lifts every slot-only step (its `WritesIn` set off `FootNA`). `JAtZAX.of_mem` is now its
instance (gen 2's `JAtZA.of_mem`, `VcpuCoreA.of_mem`, `Stage2CoreA.of_mem`, `HighVSpaceCoreA.of_mem` are subsumed
and removed).

**Spec side.** `SpecSameA Z m σ σ'`: the kernel objects at the related names (`RelPA`: `th`'s, `T`'s, the renamed SCs
of `C`, `V`'s, `X`'s and `Y`'s) are kept, no new VCPU / Stage-2 root / high window appears (`ExtObjA`), the CDT and
the original-cap map are kept, and the globals (`SpecGlobA`, gen 5: the current / idle thread, the current SC, the
scheduler action, the clock, the IRQ states and node, the queues, consumed time, reprogram flag, domain and domain
time) are kept: then **`JAtZAX.of_spec`**. `SchedRelA.of_spec` / `SchedRestA.of_spec` (gen 5) take the TCBs and SCs
kept and `SpecGlobA`, `IrqRelA.of_spec` takes `SpecGlobA`. `SchedSameA σ σ'`: every TCB and SC object is kept both
ways, and the current / idle thread, current SC, ready and release queues are kept: then **`SInvXA.of_spec`**
(`SInvXA` reads nothing of `s`; gen 4: given the IRQ node's `SpecIrqA` at `σ'`, a changed statement).

**Gen 8 (ruling 12:48Z item 1, TCB slots).** `SpecSlotA` also allows a TCB that differs only in its cap fields
(`tcbNcA`, the TCB with its seven cap slots erased; `tcbNcA_eq` reads back the fields the relation uses);
`SpecSlotA.keep` / `.back` exclude TCBs too, new `SpecSlotA.tcb`; `SchedRelA.of_spec` / `SchedRestA.of_spec` take
`TcbKeepA` (every TCB of `T` kept up to its caps) instead of the TCBs kept; `SpecGlobA.trans` / `SpecSlotA.trans`
moved here from `MoveA`.

No named premise.
-/
import Fl4ProofsA64.P3.JointA
import Fl4ProofsA64.P3.Stage3SortA
import Fl4ProofsA64.P3.SInvXA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Word arithmetic -/

theorem wa_valm (x k : U64) : (wa x k).val = (x.val + k.val) % 2 ^ 64 := wa_valP x k

theorem wa_al {x k : U64} (hx : Aligned x) (hk : k.val % 8 = 0) : Aligned (wa x k) := by
  unfold Aligned at hx ⊢; rw [wa_valm]; omega

theorem slotAddrA_al {p : U64} (hp : p.val % 8 = 0) (i : BitVec 64) : Aligned (slotAddrA (specPtr p) i) := by
  rw [slotAddrA_sp]
  show (p.bv + i * 32#64).toNat % 8 = 0
  have e : p.bv.toNat = p.val := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, e]
  have : (32#64 : BitVec 64).toNat = 32 := rfl
  rw [this]; omega

theorem mem_of_head' {l : List U64} {a : U64} (h : l.head? = some a) : a ∈ l := by
  cases l with
  | nil => cases h
  | cons b l => cases h; exact List.mem_cons_self

theorem mem_of_getLast' {l : List U64} {a : U64} (h : l.getLast? = some a) : a ∈ l := by
  rw [List.getLast?_eq_getElem?] at h; exact List.mem_iff_getElem?.2 ⟨_, h⟩

/-! ## The implementation footprint -/

/-- A CNode slot as `StateRelA` names it (by an `ofBl` index of the radix's length). -/
def CnSlotA (th : TypedHeapA) (y : U64) : Prop :=
  ∃ p r, th p = some (.cnode r) ∧ ∃ idx : List Bool, idx.length = r ∧ y = slotAddrA (specPtr p) (Fl4SpecA64.ofBl idx)

/-- A slot the relation reads. -/
def SlotWA (th : TypedHeapA) (y : U64) : Prop := IsSlotA th y ∨ CnSlotA th y

/-- An abstract slot of `th` is at a slot the relation reads. -/
theorem absSlot_w {th : TypedHeapA} {sl : Fl4SpecA64.CslotPtr} (h : AbsSlotA th sl) : SlotWA th (cslotAddrA sl) := by
  obtain ⟨p, e1, hc | ⟨ht, i, hi, e2⟩⟩ := h
  · exact Or.inr ⟨p, _, hc, sl.2, rfl, by unfold cslotAddrA; rw [e1]⟩
  · refine Or.inl ⟨p, Or.inr ⟨ht, i, hi, ?_⟩⟩
    unfold cslotAddrA; rw [e1, e2, ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The words the relation reads outside the slots** (gen 5, ruling 11:09Z item 3: `FootA` factored into the slot
words and these). -/
inductive FootNA (Z : XSetsA) (s : S) : U64 → Prop
  | node (c w : U64) : c ∈ Z.Cs → (w = L.nodeAt s c layout.node.CUR_THREAD ∨ w = L.nodeAt s c layout.node.IDLE_THREAD ∨
      w = L.nodeAt s c layout.node.CUR_SC ∨ w = L.nodeAt s c layout.node.IDLE_SC) → FootNA Z s w
  | cur (w : U64) : (w = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION ∨
      w = L.nodeAt s (L.cpu s) layout.node.CUR_TIME) → FootNA Z s w
  | tcb (t w : U64) : t ∈ Z.T → (w = stA t ∨ w = scA t ∨ w = affA t ∨ w = wa t 3664#u64 ∨ w = runVcpuA t) →
      FootNA Z s w
  | sc (c : U64) : c ∈ Z.C → FootNA Z s (wa c 24#u64)
  | vcpu (v w : U64) : v ∈ Z.V → (w = v ∨ w = wa v 24#u64) → FootNA Z s w
  /-- (gen 3) The IRQ state words of FL4's 5376 IRQs (`IrqRelA.st`). -/
  | irq (i : U64) : i.val < 5376 → FootNA Z s (irqWordA (L.ksb s) i)
  /-- (gen 3, `SchedRestA`) The current core's `CONSUMED` / `REPROGRAM`, the global `CUR_DOMAIN` / `DOMAIN_TIME`,
  each TCB's `PRIO` / `DOMAIN` and each SC's `REFILL_MAX`. -/
  | cur2 (w : U64) : (w = L.nodeAt s (L.cpu s) layout.node.CONSUMED ∨
      w = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) → FootNA Z s w
  | glob (w : U64) : (w = wa (L.ksb s) 8#u64 ∨ w = wa (L.ksb s) 16#u64) → FootNA Z s w
  | tcb2 (t w : U64) : t ∈ Z.T → (w = prioA t ∨ w = domA t) → FootNA Z s w
  | sc2 (c : U64) : c ∈ Z.C → FootNA Z s (wa c 72#u64)
  /-- (gen 12, ruling 15:01Z item 3) The VSpace relation's words (`VsFootA`: the ASID table, the pools, the Stage-1
  tables and the windows' level-1 tables), all outside the slots. -/
  | vs (w : U64) : VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) w → FootNA Z s w
  /-- (gen 18, ruling 18:13Z item 4) The Stage-2 / high-window relation's words (`ExtFootE`: the roots' two pages,
  the Stage-2 tables, the windows' level-0 entries 511 and 0..255), all outside the slots. -/
  | ext (w : U64) : ExtFootE Z.X Z.Y Z.T2 w → FootNA Z s w

/-- **The words the relation reads** (module docstring; gen 3: an inductive, one constructor per kind of word, with
the IRQ state words; gen 5: the four words of the slots, or a `FootNA` word). -/
inductive FootA (Z : XSetsA) (s : S) : U64 → Prop
  | slot (y w : U64) : SlotWA Z.th y → (w = y ∨ w = wa y 8#u64 ∨ w = wa y 16#u64 ∨ w = wa y 24#u64) → FootA Z s w
  | nslot (w : U64) : FootNA (L := L) Z s w → FootA Z s w

/-- **Two states that agree on the footprint** (module docstring). -/
structure SameA (Z : XSetsA) (s s' : S) : Prop where
  ksb : L.ksb s' = L.ksb s
  cpu : L.cpu s' = L.cpu s
  mem : ∀ w, FootA (L := L) Z s w → L.mem s' w = L.mem s w

/-- (gen 5) **Two states that agree on the footprint outside the slots.** -/
structure SameNA (Z : XSetsA) (s s' : S) : Prop where
  ksb : L.ksb s' = L.ksb s
  cpu : L.cpu s' = L.cpu s
  mem : ∀ w, FootNA (L := L) Z s w → L.mem s' w = L.mem s w

theorem SameA.toN {Z : XSetsA} {s s' : S} (H : SameA (L := L) Z s s') : SameNA (L := L) Z s s' :=
  ⟨H.ksb, H.cpu, fun w h => H.mem w (.nslot w h)⟩

theorem nodeAt_ksb {s s' : S} (h : L.ksb s' = L.ksb s) (c o : U64) : L.nodeAt s' c o = L.nodeAt s c o := by
  unfold LawfulStore.nodeAt; rw [h]

section same
variable {Z : XSetsA} {s s' : S} (H : SameA (L := L) Z s s')
include H

theorem SameA.slot {y : U64} (hy : SlotWA Z.th y) :
    L.mem s' y = L.mem s y ∧ L.mem s' (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem s' (wa y 16#u64) = L.mem s (wa y 16#u64) ∧ L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64) :=
  ⟨H.mem _ (.slot _ _ hy (Or.inl rfl)), H.mem _ (.slot _ _ hy (Or.inr (Or.inl rfl))),
    H.mem _ (.slot _ _ hy (Or.inr (Or.inr (Or.inl rfl)))), H.mem _ (.slot _ _ hy (Or.inr (Or.inr (Or.inr rfl))))⟩

theorem SameA.cap {y : U64} (hy : SlotWA Z.th y) : capAtA (L.mem s') y = capAtA (L.mem s) y := by
  obtain ⟨e1, e2, -, -⟩ := H.slot hy
  unfold capAtA; rw [e1, e2]

theorem SameA.rev {y : U64} (hy : SlotWA Z.th y) : revA (L.mem s') y = revA (L.mem s) y := by
  obtain ⟨-, -, -, e4⟩ := H.slot hy
  unfold revA; rw [e4]

end same

section sameN
variable {Z : XSetsA} {s s' : S} (H : SameNA (L := L) Z s s')
include H

theorem SameNA.node {c : U64} (hc : c ∈ Z.Cs) :
    L.mem s' (L.nodeAt s' c layout.node.CUR_THREAD) = L.mem s (L.nodeAt s c layout.node.CUR_THREAD) ∧
    L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∧
    L.mem s' (L.nodeAt s' c layout.node.CUR_SC) = L.mem s (L.nodeAt s c layout.node.CUR_SC) ∧
    L.mem s' (L.nodeAt s' c layout.node.IDLE_SC) = L.mem s (L.nodeAt s c layout.node.IDLE_SC) := by
  simp only [nodeAt_ksb H.ksb]
  exact ⟨H.mem _ (.node _ _ hc (Or.inl rfl)), H.mem _ (.node _ _ hc (Or.inr (Or.inl rfl))),
    H.mem _ (.node _ _ hc (Or.inr (Or.inr (Or.inl rfl)))), H.mem _ (.node _ _ hc (Or.inr (Or.inr (Or.inr rfl))))⟩

theorem SameNA.tcbW {t : U64} (ht : t ∈ Z.T) :
    L.mem s' (stA t) = L.mem s (stA t) ∧ L.mem s' (scA t) = L.mem s (scA t) ∧
      L.mem s' (affA t) = L.mem s (affA t) ∧ L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) ∧
      L.mem s' (runVcpuA t) = L.mem s (runVcpuA t) :=
  ⟨H.mem _ (.tcb _ _ ht (Or.inl rfl)), H.mem _ (.tcb _ _ ht (Or.inr (Or.inl rfl))),
    H.mem _ (.tcb _ _ ht (Or.inr (Or.inr (Or.inl rfl)))),
    H.mem _ (.tcb _ _ ht (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    H.mem _ (.tcb _ _ ht (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩

theorem SameNA.scW {c : U64} (hc : c ∈ Z.C) : L.mem s' (wa c 24#u64) = L.mem s (wa c 24#u64) :=
  H.mem _ (.sc _ hc)

theorem SameNA.vcW {v : U64} (hv : v ∈ Z.V) :
    L.mem s' v = L.mem s v ∧ L.mem s' (wa v 24#u64) = L.mem s (wa v 24#u64) :=
  ⟨H.mem _ (.vcpu _ _ hv (Or.inl rfl)), H.mem _ (.vcpu _ _ hv (Or.inr rfl))⟩

theorem SameNA.act : L.actionW s' = L.actionW s := by
  unfold LawfulStore.actionW; rw [H.cpu, nodeAt_ksb H.ksb]
  exact H.mem _ (.cur _ (Or.inl rfl))

theorem SameNA.time : L.curTime s' = L.curTime s := by
  unfold LawfulStore.curTime LawfulStore.nodeA; rw [H.cpu, nodeAt_ksb H.ksb]
  exact H.mem _ (.cur _ (Or.inr rfl))

/-- (gen 3) The IRQ state words. -/
theorem SameNA.irqW {i : U64} (hi : i.val < 5376) :
    L.mem s' (irqWordA (L.ksb s') i) = L.mem s (irqWordA (L.ksb s) i) := by
  rw [H.ksb]; exact H.mem _ (.irq _ hi)

/-- (gen 3) The words `SchedRestA` reads. -/
theorem SameNA.restW :
    L.mem s' (L.nodeAt s' (L.cpu s') layout.node.CONSUMED) = L.mem s (L.nodeAt s (L.cpu s) layout.node.CONSUMED) ∧
    L.mem s' (L.nodeAt s' (L.cpu s') layout.node.REPROGRAM) =
      L.mem s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ∧
    L.mem s' (wa (L.ksb s') 8#u64) = L.mem s (wa (L.ksb s) 8#u64) ∧
    L.mem s' (wa (L.ksb s') 16#u64) = L.mem s (wa (L.ksb s) 16#u64) := by
  rw [H.cpu]; simp only [nodeAt_ksb H.ksb]; rw [H.ksb]
  exact ⟨H.mem _ (.cur2 _ (Or.inl rfl)), H.mem _ (.cur2 _ (Or.inr rfl)), H.mem _ (.glob _ (Or.inl rfl)),
    H.mem _ (.glob _ (Or.inr rfl))⟩

/-- (gen 12) `VsRelA` carried by a state agreeing on the footprint outside the slots. -/
theorem SameNA.vs {X : Set U64} {σ : Fl4SpecA64.State Unit} (h : VsRelA Z.Pp Z.S1 Z.Lv X Z.Y (L.mem s) (L.ksb s) σ) :
    VsRelA Z.Pp Z.S1 Z.Lv X Z.Y (L.mem s') (L.ksb s') σ := by
  rw [H.ksb]; exact h.of_mem fun b hb => H.mem b (.vs b hb)

/-- (gen 18) `ExtVsRelA` carried by a state agreeing on the footprint outside the slots. -/
theorem SameNA.ext {σ : Fl4SpecA64.State Unit} (h : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s) σ) :
    ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') σ :=
  h.of_mem fun b hb => H.mem b (.ext b hb)

/-- (Stage 5) `VsUniqA` carried by a state agreeing on the footprint outside the slots, when the page-table caps are
closed (`PtClosedA`). -/
theorem SameNA.vsu {σ σ' : Fl4SpecA64.State Unit}
    (h : VsUniqA Z.th Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s) (L.ksb s) σ) (hxal : ∀ r ∈ Z.X, 8192 ∣ r.val)
    (hP : PoolKeepA Z.Pp σ σ') (hpt : PtClosedA Z.th Z.S1 Z.T2 (L.mem s) (L.mem s')) :
    VsUniqA Z.th Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') (L.ksb s') σ' := by
  rw [H.ksb]
  exact h.of_frame hxal (fun b hb => H.mem b (hb.elim (.ext b) (.vs b))) hP hpt

theorem SameNA.tcb2W {t : U64} (ht : t ∈ Z.T) :
    L.mem s' (prioA t) = L.mem s (prioA t) ∧ L.mem s' (domA t) = L.mem s (domA t) :=
  ⟨H.mem _ (.tcb2 _ _ ht (Or.inl rfl)), H.mem _ (.tcb2 _ _ ht (Or.inr rfl))⟩

end sameN

/-! ## Memory frames, record by record -/

/-- **`TreeA` kept by equal slot words** (A64 P1's tree reads only the four words of its slots). -/
theorem treeA_of_mem {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s s' : S}
    (h : TreeA st OS G par s)
    (hc : ∀ y ∈ OS, L.mem s' y = L.mem s y ∧ L.mem s' (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem s' (wa y 16#u64) = L.mem s (wa y 16#u64) ∧ L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64)) :
    TreeA st OS G par s' := by
  have cap : ∀ y ∈ OS, capA st s' y = capA st s y := fun y hy => by
    obtain ⟨e1, e2, -, -⟩ := hc y hy
    unfold capA; rw [e1, e2]
  have nx : ∀ y ∈ OS, NxA st s' y = NxA st s y := fun y hy => by
    unfold NxA; rw [(hc y hy).2.2.2]
  have mem : ∀ ch ∈ G, ∀ a ∈ ch, a ∈ OS := fun ch hch a ha =>
    ((h.lk.members a).1 (List.mem_flatten.2 ⟨ch, hch, ha⟩)).1
  refine ⟨⟨h.lk.nodup, h.lk.ne_nil, fun ch hch i a b ha hb => ?_, fun ch hch a ha => ?_, fun ch hch a ha => ?_,
    fun x => ?_⟩, h.tree, h.ut.recap h.parIn fun y hy => by rw [cap y hy]; exact UA.refl _⟩
  · obtain ⟨e1, e2⟩ := h.lk.chain ch hch i a b ha hb
    rw [nx a (mem ch hch a (List.mem_iff_getElem?.2 ⟨_, ha⟩)),
      (hc b (mem ch hch b (List.mem_iff_getElem?.2 ⟨_, hb⟩))).2.2.1]
    exact ⟨e1, e2⟩
  · rw [(hc a (mem ch hch a (mem_of_head' ha))).2.2.1]; exact h.lk.head ch hch a ha
  · rw [nx a (mem ch hch a (mem_of_getLast' ha))]; exact h.lk.last ch hch a ha
  · rw [h.lk.members x]
    constructor
    · rintro ⟨hx, hn⟩; exact ⟨hx, by rw [cap x hx]; exact hn⟩
    · rintro ⟨hx, hn⟩; exact ⟨hx, by rw [← cap x hx]; exact hn⟩

section mem
variable {Z : XSetsA} {s s' : S} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

theorem StateRelA.of_mem (h : StateRelA Z.th (L.mem s) σ) (H : SameA (L := L) Z s s') :
    StateRelA Z.th (L.mem s') σ where
  cnode p r hp := by
    obtain ⟨cs, h1, h2, h3⟩ := h.cnode p r hp
    refine ⟨cs, h1, h2, fun idx hl => ?_⟩
    obtain ⟨ac, e, hr⟩ := h3 idx hl
    exact ⟨ac, e, by rw [H.cap (Or.inr ⟨p, r, hp, idx, hl, rfl⟩)]; exact hr⟩
  tcb t ht := by
    obtain ⟨x, h1, h2⟩ := h.tcb t ht
    refine ⟨x, h1, fun i hi => ?_⟩
    obtain ⟨ac, e, hr⟩ := h2 i hi
    exact ⟨ac, e, by rw [H.cap (Or.inl ⟨t, Or.inr ⟨ht, i, hi, rfl⟩⟩)]; exact hr⟩

theorem CdtRelA.of_mem (h : CdtRelA st Z.th s σ Z.G) (H : SameA (L := L) Z s s') : CdtRelA st Z.th s' σ Z.G :=
  CdtRelA.mkA (treeA_of_mem h.tree fun y hy => H.slot (Or.inl hy)) h.cdt h.cdt_slot
    (fun sl hs => by rw [H.rev (absSlot_w hs)]; exact h.orig sl hs) h.par_slot h.po

/-- (gen 5: from the footprint outside the slots, `SameNA`) -/
theorem SchedRelA.of_mem (h : SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s σ m)
    (H : SameNA (L := L) Z s s') : SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s' σ m where
  core := by rw [H.cpu]; exact h.core
  cpuCs := by rw [H.cpu]; exact h.cpuCs
  curOfW c hc := by rw [(H.node hc).1]; exact h.curOfW c hc
  curScOfW c hc := by rw [(H.node hc).2.2.1]; exact h.curScOfW c hc
  cur := h.cur
  csc := h.csc
  idle := by
    have e := (H.node h.cpuCs).2.1
    unfold LawfulStore.idleW; rw [H.cpu, e]; exact h.idle
  idleOf c hc := by rw [(H.node hc).2.1]; exact h.idleOf c hc
  idleScOf c hc := by rw [(H.node hc).2.2.2]; exact h.idleScOf c hc
  act := by rw [H.act]; exact h.act
  time := by rw [H.time]; exact h.time
  aff t ht := by rw [(H.tcbW ht).2.2.1]; exact h.aff t ht
  affT := h.affT
  tcb t ht := by rw [(H.tcbW ht).1, (H.tcbW ht).2.1]; exact h.tcb t ht
  sc c hc := by rw [H.scW hc]; exact h.sc c hc
  scOff := h.scOff

/-- (gen 3) `IrqRelA` kept by equal IRQ state words (gen 5: `SameNA`). -/
theorem IrqRelA.of_mem (h : IrqRelA (L.mem s) (L.ksb s) σ) (H : SameNA (L := L) Z s s') :
    IrqRelA (L.mem s') (L.ksb s') σ where
  st i hi := by rw [H.irqW hi]; exact h.st i hi
  node i hi := by rw [H.ksb]; exact h.node i hi
  nodeHi i hi := by rw [H.ksb]; exact h.nodeHi i hi

/-- (gen 3) `SchedRestA` kept by equal footprint words (gen 5: `SameNA`). -/
theorem SchedRestA.of_mem (h : SchedRestA (L := L) Z s σ m) (H : SameNA (L := L) Z s s') :
    SchedRestA (L := L) Z s' σ m where
  rq := by rw [H.cpu]; exact h.rq
  rqDom := h.rqDom
  rel := by rw [H.cpu]; exact h.rel
  consumed := by rw [H.restW.1]; exact h.consumed
  repr := by rw [H.restW.2.1]; exact h.repr
  curDom := by rw [H.restW.2.2.1]; exact h.curDom
  domTime := by rw [H.restW.2.2.2]; exact h.domTime
  prio t ht := by rw [(H.tcb2W ht).1, (H.tcb2W ht).2]; exact h.prio t ht
  scMem t ht := by rw [(H.tcbW ht).2.1]; exact h.scMem t ht
  refillMax c hc := by rw [H.mem _ (.sc2 _ hc)]; exact h.refillMax c hc

/-- The TCBs and CNodes of a placed typed heap are 8-aligned. -/
theorem PlaceA.al8 {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {p : U64} {k : ObjKindA} (hp : th p = some k)
    (hk : k = .tcb ∨ ∃ r, k = .cnode r) : p.val % 8 = 0 := by
  have h := hP.align p k hp
  rcases hk with rfl | ⟨r, rfl⟩
  · simp only [ObjKindA.size] at h; omega
  · simp only [ObjKindA.size] at h
    have : 8 ∣ 2 ^ (r + 5) := ⟨2 ^ (r + 2), by rw [show r + 5 = 3 + (r + 2) by omega, pow_add]; rfl⟩
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans this (Nat.dvd_of_mod_eq_zero h))

/-- **The footprint outside the slots is aligned** (gen 5; gen 3's `FootA.aligned` for these words): from `JAtZA`'s
placement, with the nodes' words (A64 P1's `NodePlaced`, `nodeAt_aligned`), the SCs and the VCPUs 8-aligned. -/
theorem FootNA.aligned {AR : A → HwRootA → Prop} {a : A} (J : JAtZA (L := L) AR Z s a σ m)
    (hN : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (L.nodeAt s c o))
    (hC : ∀ c ∈ Z.C, Aligned c) (hV : ∀ v ∈ Z.V, Aligned v) :
    ∀ b, FootNA (L := L) Z s b → Aligned b := by
  have t8 : ∀ t ∈ Z.T, Aligned t := fun t ht => J.place.al8 ((J.thT t).2 ht) (Or.inl rfl)
  have hcs := J.sch.cpuCs
  have hkb : (L.ksb s).val % 32 = 0 := by
    have h0 : (0#u64 : U64).val < 5376 := by simp
    have h1 := J.place.align _ _ (J.place.irq 0#u64 h0)
    rw [irqSlotA_val J.ksFit h0, show ObjKindA.size (.cnode 0) = 32 from rfl,
      show (0#u64 : U64).val = 0 from rfl] at h1
    omega
  intro b hb
  cases hb with
  | node c w hc hw =>
    rcases hw with rfl | rfl | rfl | rfl
    · exact hN c hc _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
    · exact hN c hc _ (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])
    · exact hN c hc _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
    · exact hN c hc _ (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC])
  | cur w hw =>
    rcases hw with rfl | rfl
    · exact hN _ hcs _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
    · exact hN _ hcs _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
  | tcb t w ht hw =>
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact wa_al (t8 _ ht) (by simp [layout.tcb.STATE])
    · exact wa_al (t8 _ ht) (by simp)
    · exact wa_al (t8 _ ht) (by simp)
    · exact wa_al (t8 _ ht) (by simp)
    · exact wa_al (t8 _ ht) (by simp)
  | sc c hc => exact wa_al (hC _ hc) (by simp)
  | vcpu v w hv hw =>
    rcases hw with rfl | rfl
    · exact hV _ hv
    · exact wa_al (hV _ hv) (by simp)
  | irq i hi =>
    show (irqWordA (L.ksb s) i).val % 8 = 0
    rw [irqWordA_val J.ksFit hi]; omega
  | cur2 w hw =>
    rcases hw with rfl | rfl
    · exact hN _ hcs _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
    · exact hN _ hcs _ (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])
  | glob w hw =>
    have hk8 : Aligned (L.ksb s) := by show (L.ksb s).val % 8 = 0; omega
    rcases hw with rfl | rfl
    · exact wa_al hk8 (by simp)
    · exact wa_al hk8 (by simp)
  | tcb2 t w ht hw =>
    rcases hw with rfl | rfl
    · exact wa_al (t8 _ ht) (by simp)
    · exact wa_al (t8 _ ht) (by simp)
  | sc2 c hc => exact wa_al (hC _ hc) (by simp)
  | vs w hw =>
    exact J.vs.foot_alignedA (show (L.ksb s).val % 8 = 0 by omega) _ hw
  | ext w hw => exact J.ext.foot_alignedE J.vs.yal _ hw

/-- **The footprint is aligned** (module docstring; gen 5: the slot words, then `FootNA.aligned`). -/
theorem FootA.aligned {AR : A → HwRootA → Prop} {a : A} (J : JAtZA (L := L) AR Z s a σ m)
    (hN : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (L.nodeAt s c o))
    (hC : ∀ c ∈ Z.C, Aligned c) (hV : ∀ v ∈ Z.V, Aligned v) :
    ∀ b, FootA (L := L) Z s b → Aligned b := by
  have sl8 : ∀ y, SlotWA Z.th y → Aligned y := by
    rintro y (⟨p, ⟨r, hr, i, -, rfl⟩ | ⟨ht, i, -, rfl⟩⟩ | ⟨p, r, hr, idx, -, rfl⟩)
    · exact slotAddrA_al (J.place.al8 hr (Or.inr ⟨r, rfl⟩)) _
    · exact slotAddrA_al (J.place.al8 ht (Or.inl rfl)) _
    · exact slotAddrA_al (J.place.al8 hr (Or.inr ⟨r, rfl⟩)) _
  intro b hb
  cases hb with
  | slot y w hy hw =>
    rcases hw with rfl | rfl | rfl | rfl
    · exact sl8 _ hy
    · exact wa_al (sl8 _ hy) (by simp)
    · exact wa_al (sl8 _ hy) (by simp)
    · exact wa_al (sl8 _ hy) (by simp)
  | nslot _ hw => exact FootNA.aligned J hN hC hV _ hw

end mem

/-! ## Spec frames -/

/-- The spec names of the related objects (module docstring). -/
def RelPA (Z : XSetsA) (m : Fl4SpecA64.McState) (p : Fl4SpecA64.ObjRef) : Prop :=
  (∃ q, Z.th q ≠ none ∧ (specPtr q) = p) ∨ (∃ t ∈ Z.T, (specPtr t) = p) ∨ (∃ c ∈ Z.C, scRenA m c = p) ∨
    (∃ v ∈ Z.V, (specPtr v) = p) ∨ (∃ r ∈ Z.X, (specPtr r) = p) ∨ (∃ r ∈ Z.Y, (specPtr r) = p) ∨
    (∃ q ∈ Z.Pp, specPtr q = p) ∨ (∃ q ∈ Z.S1, specPtr q = p) ∨ (∃ q ∈ Z.T2, specPtr q = p)

/-- A VCPU, a Stage-2 root or a high window (the objects the extension records' `back` fields count). -/
def ExtObjA (ko : Fl4SpecA64.KernelObject) : Prop :=
  (∃ x, ko = .archObj (.vcpu x)) ∨ (∃ es, ko = .archObj (.ext (.stage2Root es))) ∨
    (∃ l1, ko = .archObj (.ext (.highVSpace l1)))

/-- (gen 5) **The spec's scheduler, IRQ and domain globals kept** (gen 3's `SpecSameA` fields, factored out). -/
structure SpecGlobA (σ σ' : Fl4SpecA64.State Unit) : Prop where
  cur : σ'.curThread = σ.curThread
  idle : σ'.idleThread = σ.idleThread
  csc : σ'.curSc = σ.curSc
  act : σ'.schedulerAction = σ.schedulerAction
  time : σ'.curTime = σ.curTime
  /-- (gen 3) The IRQ states and IRQ node are kept. -/
  irqS : σ'.interruptStates = σ.interruptStates
  irqN : σ'.interruptIrqNode = σ.interruptIrqNode
  /-- (gen 3) The queues, consumed time, reprogram flag, domain and domain time are kept. -/
  rq : σ'.readyQueues = σ.readyQueues
  rls : σ'.releaseQueue = σ.releaseQueue
  cons : σ'.consumedTime = σ.consumedTime
  repr : σ'.reprogramTimer = σ.reprogramTimer
  dom : σ'.curDomain = σ.curDomain
  domT : σ'.domainTime = σ.domainTime
  /-- (gen 12, ruling 15:01Z item 3) The ASID table is kept (`VsRelA.table`). -/
  asid : σ'.archState.armAsidTable = σ.archState.armAsidTable
  /-- (record edit #7) The current VCPU is kept. -/
  vcur : σ'.archState.armCurrentVcpu = σ.archState.armCurrentVcpu
  /-- (record edit #8b-B1, `domOK`) The domain-schedule position, start and table are kept. -/
  domk : DomKeepA σ σ'

/-- **A spec update outside the related objects** (module docstring; gen 5: the globals as `SpecGlobA`). -/
structure SpecSameA (Z : XSetsA) (m : Fl4SpecA64.McState) (σ σ' : Fl4SpecA64.State Unit) : Prop
    extends SpecGlobA σ σ' where
  kh : ∀ p, RelPA Z m p → σ'.kheap p = σ.kheap p
  ext : ∀ p ko, σ'.kheap p = some ko → ExtObjA ko → σ.kheap p = some ko
  cdt : σ'.cdt = σ.cdt
  orig : σ'.isOriginalCap = σ.isOriginalCap

/-- (gen 8) **A TCB with its seven cap slots erased**: two TCBs with the same `tcbNcA` differ only in their cap
fields (`tcb_cnode_map`), the fields a slot-only step writes. -/
def tcbNcA (x : Fl4SpecA64.Tcb) : Fl4SpecA64.Tcb :=
  { x with tcbCtable := .nullCap, tcbVtable := .nullCap, tcbIpcframe := .nullCap, tcbFaultHandler := .nullCap,
           tcbTimeoutHandler := .nullCap,
           tcbExt := { x.tcbExt with tcbStage2 := .nullCap, tcbHighVSpace := .nullCap } }

/-- (gen 8) The non-cap fields the relation reads are equal for TCBs equal up to their caps. -/
theorem tcbNcA_eq {x x' : Fl4SpecA64.Tcb} (h : tcbNcA x' = tcbNcA x) :
    x'.tcbState = x.tcbState ∧ x'.tcbSchedContext = x.tcbSchedContext ∧ x'.tcbDomain = x.tcbDomain ∧
      x'.tcbPriority = x.tcbPriority ∧ x'.tcbArch = x.tcbArch ∧ x'.tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu := by
  have e1 := congrArg Fl4SpecA64.Tcb.tcbState h
  have e2 := congrArg Fl4SpecA64.Tcb.tcbSchedContext h
  have e3 := congrArg Fl4SpecA64.Tcb.tcbDomain h
  have e4 := congrArg Fl4SpecA64.Tcb.tcbPriority h
  have e5 := congrArg Fl4SpecA64.Tcb.tcbArch h
  have e6 := congrArg (fun y : Fl4SpecA64.Tcb => y.tcbExt.tcbRunVcpu) h
  exact ⟨e1, e2, e3, e4, e5, e6⟩

/-- (gen 5, ruling 11:09Z item 3; gen 8: TCB slots) **A spec step that changes only cap slots** (and the CDT and
original-cap map): every object is kept, or is a CNode of the same radix before and after, or (gen 8) a TCB before
and after that differs only in its cap fields (`tcbNcA`); the globals are kept. The spec side of a slot-only step
(`empty_slot`, `cap_insert`, `cap_move`, `cap_swap` at CNode and TCB slots). -/
structure SpecSlotA (σ σ' : Fl4SpecA64.State Unit) : Prop extends SpecGlobA σ σ' where
  kh : ∀ p, σ'.kheap p = σ.kheap p ∨
    (∃ r cs cs', σ.kheap p = some (.cnode r cs) ∧ σ'.kheap p = some (.cnode r cs')) ∨
    ∃ x x', σ.kheap p = some (.tcb x) ∧ σ'.kheap p = some (.tcb x') ∧ tcbNcA x' = tcbNcA x

section spec
variable {Z : XSetsA} {s : S} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The key of `SpecGlobA`**: the kept components as one tuple (record-extension convention, `AGENTS.md`, "Proof
records": adding a kept component edits this key, `SpecGlobA.ofKey`, `SpecGlobA.key` and the structure, nothing else). -/
abbrev SpecGlobKeyA (σ : Fl4SpecA64.State Unit) :=
  (σ.curThread, σ.idleThread, σ.curSc, σ.schedulerAction, σ.curTime, σ.interruptStates, σ.interruptIrqNode,
    σ.readyQueues, σ.releaseQueue, σ.consumedTime, σ.reprogramTimer, σ.curDomain, σ.domainTime,
    σ.archState.armAsidTable, σ.archState.armCurrentVcpu, DomKeyA σ)

/-- The one constructor of `SpecGlobA` to use at call sites: `ofKey rfl`, `ofKey (by rw [e])`. -/
theorem SpecGlobA.ofKey {σ σ' : Fl4SpecA64.State Unit} (h : SpecGlobKeyA σ' = SpecGlobKeyA σ) : SpecGlobA σ σ' := by
  simp only [SpecGlobKeyA, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, DomKeepA.ofKey (by simp only [DomKeyA, Prod.mk.injEq]; exact h16)⟩

theorem SpecGlobA.key {σ σ' : Fl4SpecA64.State Unit} (h : SpecGlobA σ σ') : SpecGlobKeyA σ' = SpecGlobKeyA σ := by
  unfold SpecGlobKeyA
  rw [h.cur, h.idle, h.csc, h.act, h.time, h.irqS, h.irqN, h.rq, h.rls, h.cons, h.repr, h.dom, h.domT, h.asid,
    h.vcur, h.domk.key]

theorem SpecGlobA.refl (σ : Fl4SpecA64.State Unit) : SpecGlobA σ σ := SpecGlobA.ofKey rfl

theorem SpecSlotA.refl (σ : Fl4SpecA64.State Unit) : SpecSlotA σ σ := ⟨SpecGlobA.refl σ, fun _ => Or.inl rfl⟩

/-- A non-CNode, non-TCB object is kept by a slot-only spec step (gen 8: and not a TCB). -/
theorem SpecSlotA.keep (H : SpecSlotA σ σ') {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject}
    (h : σ.kheap p = some ko) (hk : ∀ r cs, ko ≠ .cnode r cs) (ht : ∀ x, ko ≠ .tcb x) : σ'.kheap p = some ko := by
  rcases H.kh p with e | ⟨r, cs, cs', e1, -⟩ | ⟨x, x', e1, -⟩
  · rw [e]; exact h
  · rw [h] at e1; exact absurd (Option.some.inj e1) (hk r cs)
  · rw [h] at e1; exact absurd (Option.some.inj e1) (ht x)

/-- A non-CNode, non-TCB object after a slot-only spec step was there before (gen 8: and not a TCB). -/
theorem SpecSlotA.back (H : SpecSlotA σ σ') {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject}
    (h : σ'.kheap p = some ko) (hk : ∀ r cs, ko ≠ .cnode r cs) (ht : ∀ x, ko ≠ .tcb x) : σ.kheap p = some ko := by
  rcases H.kh p with e | ⟨r, cs, cs', -, e2⟩ | ⟨x, x', -, e2, -⟩
  · rw [← e]; exact h
  · rw [h] at e2; exact absurd (Option.some.inj e2) (hk r cs')
  · rw [h] at e2; exact absurd (Option.some.inj e2) (ht x')

/-- (gen 8) A TCB after a slot-only spec step is a TCB equal up to its caps. -/
theorem SpecSlotA.tcb (H : SpecSlotA σ σ') {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    (h : σ.kheap p = some (.tcb x)) : ∃ x', σ'.kheap p = some (.tcb x') ∧ tcbNcA x' = tcbNcA x := by
  rcases H.kh p with e | ⟨r, cs, cs', e1, -⟩ | ⟨y, y', e1, e2, hy⟩
  · exact ⟨x, by rw [e]; exact h, rfl⟩
  · rw [h] at e1; cases e1
  · rw [h] at e1
    obtain rfl : x = y := by injection e1 with e1; injection e1
    exact ⟨y', e2, hy⟩

/-- (record edit #8) **A slot-only spec step keeps the queue invariants' ingredients.** -/
theorem QKeepA.of_slotA (H : SpecSlotA σ σ') : QKeepA σ σ' := by
  refine ⟨fun t x hx => ?_, fun p x' hp => ?_, fun p x' hp => ?_, fun p y k hp => ?_,
    fun p y hp => ⟨y, H.back hp (fun _ _ e => by cases e) (fun _ e => by cases e), id⟩, H.domk⟩
  · rcases H.kh t with e | ⟨r, cs, cs', -, e2⟩ | ⟨x, x', e1, e2, e3⟩
    · exact ⟨x, by rw [← e]; exact hx, rfl⟩
    · rw [hx] at e2; cases e2
    · rw [hx] at e2; cases e2
      exact ⟨x, e1, (tcbNcA_eq e3).2.2.2.1⟩
  · exact ⟨x', H.back hp (fun _ _ e => by cases e) (fun _ e => by cases e), List.Sublist.refl _⟩
  · exact ⟨x', H.back hp (fun _ _ e => by cases e) (fun _ e => by cases e), List.Sublist.refl _⟩
  · exact ⟨y, k, H.back hp (fun _ _ e => by cases e) (fun _ e => by cases e), fun r => ⟨r, id⟩⟩

/-- (VS gen 1, in `P3/VsRelA`; gen 12: moved here with `SpecSlotA`'s TCB case) **`VsRelA` across a slot-only spec
step** (`SpecSlotA`: every object kept, a CNode or a TCB up to its caps before and after) with the ASID table kept. -/
theorem VsRelA.of_specSlot {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {ksb : U64} {mem : U64 → U64}
    {σ σ' : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ)
    (HS : SpecSlotA σ σ') (ht : σ'.archState.armAsidTable = σ.archState.armAsidTable) :
    VsRelA Pp Tb Lv X Y mem ksb σ' :=
  R.of_spec ht fun p hp => by
    rcases HS.kh p with e | ⟨r, cs, cs', h1, -⟩ | ⟨x, x', h1, -⟩
    · exact e
    · exact absurd h1 (R.not_cnode hp)
    · exact absurd h1 (R.not_tcb hp)

/-- (gen 18) **`ExtVsRelA` across a slot-only spec step**: a pool, root or Stage-2 table is no CNode and no TCB. -/
theorem ExtVsRelA.of_specSlot {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y T2 : Set U64} {Sh2 : U64 → Nat}
    {mem mem0 : U64 → U64} {ksb : U64} {σ σ' : Fl4SpecA64.State Unit}
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) (R : VsRelA Pp Tb Lv X Y mem0 ksb σ) (HS : SpecSlotA σ σ') :
    ExtVsRelA Pp Tb X Y T2 Sh2 mem σ' :=
  E.of_spec HS.asid fun q hq => by
    rcases HS.kh (specPtr q) with e | ⟨r, cs, cs', h1, -⟩ | ⟨x, x', h1, -⟩
    · exact e
    · rcases hq with hq | hq
      · exact absurd h1 (R.not_cnode (Or.inl ⟨q, hq, rfl⟩))
      · exact absurd h1 (E.not_cnode hq r cs)
    · rcases hq with hq | hq
      · exact absurd h1 (R.not_tcb (Or.inl ⟨q, hq, rfl⟩))
      · exact absurd h1 (E.not_tcb hq x)

theorem SpecGlobA.trans {σ1 σ2 σ3 : Fl4SpecA64.State Unit} (h1 : SpecGlobA σ1 σ2) (h2 : SpecGlobA σ2 σ3) :
    SpecGlobA σ1 σ3 :=
  SpecGlobA.ofKey (h2.key.trans h1.key)

/-- Slot-only spec steps compose (gen 5, `MoveA`; gen 8: moved here, with the TCB case). -/
theorem SpecSlotA.trans {σ1 σ2 σ3 : Fl4SpecA64.State Unit} (h1 : SpecSlotA σ1 σ2) (h2 : SpecSlotA σ2 σ3) :
    SpecSlotA σ1 σ3 := by
  refine ⟨h1.toSpecGlobA.trans h2.toSpecGlobA, fun p => ?_⟩
  rcases h1.kh p with e1 | ⟨r, c0, c1, f1, f2⟩ | ⟨x0, x1, f1, f2, g1⟩
  · rcases h2.kh p with e2 | ⟨r', c1', c2, e1', e2'⟩ | ⟨y1, y2, e1', e2', g2⟩
    · exact Or.inl (e2.trans e1)
    · exact Or.inr (Or.inl ⟨r', c1', c2, e1.symm.trans e1', e2'⟩)
    · exact Or.inr (Or.inr ⟨y1, y2, e1.symm.trans e1', e2', g2⟩)
  · rcases h2.kh p with e2 | ⟨r', c1', c2, e1', e2'⟩ | ⟨y1, y2, e1', e2', g2⟩
    · exact Or.inr (Or.inl ⟨r, c0, c1, f1, e2.trans f2⟩)
    · rw [f2] at e1'
      obtain rfl : r = r' := by injection e1' with h; injection h
      exact Or.inr (Or.inl ⟨r, c0, c2, f1, e2'⟩)
    · rw [f2] at e1'; cases e1'
  · rcases h2.kh p with e2 | ⟨r', c1', c2, e1', e2'⟩ | ⟨y1, y2, e1', e2', g2⟩
    · exact Or.inr (Or.inr ⟨x0, x1, f1, e2.trans f2, g1⟩)
    · rw [f2] at e1'; cases e1'
    · rw [f2] at e1'
      obtain rfl : x1 = y1 := by injection e1' with h; injection h
      exact Or.inr (Or.inr ⟨x0, y2, f1, e2', g2.trans g1⟩)

/-- (gen 8) The TCBs kept up to their caps (`SchedRelA.of_spec` / `SchedRestA.of_spec`'s hypothesis). -/
def TcbKeepA (T : Set U64) (σ σ' : Fl4SpecA64.State Unit) : Prop :=
  ∀ t ∈ T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ∃ x', σ'.kheap (specPtr t) = some (.tcb x') ∧ tcbNcA x' = tcbNcA x

theorem TcbKeepA.of_eq {T : Set U64} (hT : ∀ t ∈ T, σ'.kheap (specPtr t) = σ.kheap (specPtr t)) : TcbKeepA T σ σ' :=
  fun t ht x e => ⟨x, by rw [hT t ht]; exact e, rfl⟩

/-- The pools and the ASID table kept (`VsUniqA`). -/
theorem SpecSameA.pool (H : SpecSameA Z m σ σ') : PoolKeepA Z.Pp σ σ' :=
  ⟨H.asid, fun p hp => H.kh _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩)))))))⟩

theorem SpecSameA.th (H : SpecSameA Z m σ σ') {q : U64} {k : ObjKindA} (h : Z.th q = some k) :
    σ'.kheap (specPtr q) = σ.kheap (specPtr q) := H.kh _ (Or.inl ⟨q, by rw [h]; exact Option.some_ne_none _, rfl⟩)

theorem SpecSameA.t (H : SpecSameA Z m σ σ') {t : U64} (h : t ∈ Z.T) : σ'.kheap (specPtr t) = σ.kheap (specPtr t) :=
  H.kh _ (Or.inr (Or.inl ⟨t, h, rfl⟩))

theorem SpecSameA.c (H : SpecSameA Z m σ σ') {c : U64} (h : c ∈ Z.C) :
    σ'.kheap (scRenA m c) = σ.kheap (scRenA m c) :=
  H.kh _ (Or.inr (Or.inr (Or.inl ⟨c, h, rfl⟩)))

theorem StateRelA.of_spec (h : StateRelA Z.th (L.mem s) σ) (H : SpecSameA Z m σ σ') :
    StateRelA Z.th (L.mem s) σ' where
  cnode p r hp := by rw [H.th hp]; exact h.cnode p r hp
  tcb t ht := by rw [H.th ht]; exact h.tcb t ht

theorem CdtRelA.of_spec (h : CdtRelA st Z.th s σ Z.G) (H : SpecSameA Z m σ σ') : CdtRelA st Z.th s σ' Z.G where
  tree := h.tree
  cdt := by rw [H.cdt]; exact h.cdt
  cdt_slot := by rw [H.cdt]; exact h.cdt_slot
  orig := by rw [H.orig]; exact h.orig
  par_slot := h.par_slot
  prev := h.prev

/-- (gen 5: from the TCBs and SCs kept and `SpecGlobA`; gen 8: the TCBs kept up to their caps, `TcbKeepA`) -/
theorem SchedRelA.of_spec (h : SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s σ m)
    (hT : TcbKeepA Z.T σ σ') (hC : ∀ c ∈ Z.C, σ'.kheap (scRenA m c) = σ.kheap (scRenA m c))
    (H : SpecGlobA σ σ') : SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s σ' m where
  core := h.core
  cpuCs := h.cpuCs
  curOfW := h.curOfW
  curScOfW := h.curScOfW
  cur := by rw [H.cur]; exact h.cur
  csc := by rw [H.csc]; exact h.csc
  idle := by rw [H.idle]; exact h.idle
  idleOf := h.idleOf
  idleScOf := h.idleScOf
  act := by rw [H.act]; exact h.act
  time := by rw [H.time]; exact h.time
  aff := h.aff
  affT := h.affT
  tcb t ht := by
    obtain ⟨x, e, h1, h2⟩ := h.tcb t ht
    obtain ⟨x', e', hx⟩ := hT t ht x e
    obtain ⟨f1, f2, -⟩ := tcbNcA_eq hx
    exact ⟨x', e', by rw [f1]; exact h1, by rw [f2]; exact h2⟩
  sc c hc := by rw [hC c hc]; exact h.sc c hc
  scOff := h.scOff

/-- (gen 3) `IrqRelA` kept by a spec update that keeps the IRQ states and node (gen 5: `SpecGlobA`). -/
theorem IrqRelA.of_spec {mem : U64 → U64} {kb : U64} (h : IrqRelA mem kb σ) (H : SpecGlobA σ σ') :
    IrqRelA mem kb σ' where
  st := by rw [H.irqS]; exact h.st
  node := by rw [H.irqN]; exact h.node
  nodeHi := by rw [H.irqN]; exact h.nodeHi

/-- (gen 3) `SchedRestA` kept by a spec update keeping the TCBs, SCs and globals (gen 5: as `SchedRelA.of_spec`;
gen 8: `TcbKeepA`). -/
theorem SchedRestA.of_spec (h : SchedRestA (L := L) Z s σ m)
    (hT : TcbKeepA Z.T σ σ') (hC : ∀ c ∈ Z.C, σ'.kheap (scRenA m c) = σ.kheap (scRenA m c))
    (H : SpecGlobA σ σ') : SchedRestA (L := L) Z s σ' m where
  rq := by rw [H.rq]; exact h.rq
  rqDom := by rw [H.rq]; exact h.rqDom
  rel := by rw [H.rls]; exact h.rel
  consumed := by rw [H.cons]; exact h.consumed
  repr := by rw [H.repr]; exact h.repr
  curDom := by rw [H.dom]; exact h.curDom
  domTime := by rw [H.domT]; exact h.domTime
  prio t ht := by
    obtain ⟨x, e, h1, h2, h3⟩ := h.prio t ht
    obtain ⟨x', e', hx⟩ := hT t ht x e
    obtain ⟨-, -, f3, f4, -⟩ := tcbNcA_eq hx
    exact ⟨x', e', by rw [f3]; exact h1, h2, by rw [f4]; exact h3⟩
  scMem := h.scMem
  refillMax c hc := by rw [hC c hc]; exact h.refillMax c hc

/-- **`JAtZAX` kept by a spec update outside the related objects** (module docstring). -/
theorem JAtZAX.of_spec {AR : A → HwRootA → Prop} {a : A} (J : JAtZAX (L := L) AR Z s a σ m)
    (H : SpecSameA Z m σ σ') : JAtZAX (L := L) AR Z s a σ' m := by
  obtain ⟨J, V, X, Y⟩ := J
  have hT : TcbKeepA Z.T σ σ' := TcbKeepA.of_eq fun t ht => H.t ht
  have hC := fun c (hc : c ∈ Z.C) => H.c hc
  have J' : JAtZA (L := L) AR Z s a σ' m :=
    { J with
      st := J.st.of_spec H
      cdt := J.cdt.of_spec H
      sch := J.sch.of_spec hT hC H.toSpecGlobA
      irq := J.irq.of_spec H.toSpecGlobA
      rest := J.rest.of_spec hT hC H.toSpecGlobA
      vs := J.vs.of_spec H.asid fun p hp => H.kh p (by
        rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq, rfl⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq, rfl⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq, rfl⟩))))))
      vsu := J.vsu.of_frame J.ext.xal (fun _ _ => rfl) H.pool (PtClosedA.refl _ _ _ _)
      ext := J.ext.of_spec H.asid fun q hq => H.kh _ (by
        rcases hq with hq | hq | hq
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq, rfl⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hq, rfl⟩)))))))) }
  refine ⟨J', ?_, ?_, ?_⟩
  · exact ⟨fun v hv => by rw [H.kh _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, rfl⟩))))]; exact V.obj v hv,
      fun p x e => V.back p x (H.ext p _ e (Or.inl ⟨x, rfl⟩)), fun t ht => by rw [H.t ht]; exact V.tcb t ht, V.cap⟩
  · exact ⟨fun r hr => by rw [H.kh _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩)))))]; exact X.obj r hr,
      fun p es e => X.back p es (H.ext p _ e (Or.inr (Or.inl ⟨es, rfl⟩))), X.cap⟩
  · exact ⟨fun r hr => by rw [H.kh _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))))))]; exact Y.obj r hr,
      fun p l1 e => Y.back p l1 (H.ext p _ e (Or.inr (Or.inr ⟨l1, rfl⟩))), Y.cap⟩

end spec

/-! ## Slot-word steps (gen 5, ruling 11:09Z item 3) -/

/-- The objects a cap names that the extension records count: a `Vcpu` cap's VCPU is in `V`, an `Ept` cap's root
in `X`, a `HighVSpace` cap's window in `Y`; (gen 9) and a CNode / thread cap names a CNode / TCB of `th`
(`CapValidA`, `JAtZA.cv`). A `Pml4` cap names a depth-0 Stage-1 table (`JAtZA.pml`). -/
def CapObjOkA (Z : XSetsA) (c : capability.Cap) : Prop :=
  (∀ p, c = .Vcpu p → p ∈ Z.V) ∧ (∀ p l mp asid va, c = .Ept p l mp asid va → p ∈ Z.X) ∧
    (∀ p mp asid, c = .HighVSpace p mp asid → p ∈ Z.Y) ∧
    (∀ p mp asid, c = .Pml4 p mp asid → p ∈ Z.S1 ∧ Z.Lv p = 0) ∧ CapValidA Z.th c

theorem CapObjOkA.null (Z : XSetsA) : CapObjOkA Z .Null :=
  ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), trivial⟩

section slotw
variable {Z : XSetsA} {s s' : S} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- (gen 18, ruling 18:13Z item 4) **A mapped plain frame cap's address is a Stage-1 or a window address**
(`VaOkE`, `CapValidA`'s frame arm through `cv`): ExtVsA gen 3's `hVa` of `unmap_frameXE` at `JAtZA`. -/
theorem JAtZA.vaOkE {AR : A → HwRootA → Prop} {a : A} (J : JAtZA (L := L) AR Z s a σ m) {y : U64}
    (hy : IsSlotA Z.th y) {p : U64} {sz : capability.FrameSize} {r : U64} {dev : Bool} {asid va : U64}
    (hc : capAtA (L.mem s) y = .Frame p sz r dev true false asid va) : VaOkE va := by
  have h := J.cv y hy
  rw [hc] at h
  exact h rfl rfl

/-- Every slot's cap names counted objects (the extension records' `cap` fields). -/
theorem JAtZAX.capObj {AR : A → HwRootA → Prop} {a : A} (J : JAtZAX (L := L) AR Z s a σ m) {y : U64}
    (hy : IsSlotA Z.th y) : CapObjOkA Z (capAtA (L.mem s) y) :=
  ⟨J.2.1.cap y hy, J.2.2.1.cap y hy, J.2.2.2.cap y hy, J.1.pml y hy, J.1.cv y hy⟩

/-- **`JAtZAX` across a slot-only step** (gen 5, ruling 11:09Z item 3): the words outside the slots are kept
(`SameNA`), the spec changes only CNode contents, the CDT and the original-cap map (`SpecSlotA`), the CSpace and CDT
relations hold afterwards at the new ghost `G'`, and every slot's cap names counted objects. -/
theorem JAtZAX.of_slotV {AR : A → HwRootA → Prop} {a : A} (J : JAtZAX (L := L) AR Z s a σ m) (G' : MdbGhostA)
    (H : SameNA (L := L) Z s s') (HS : SpecSlotA σ σ') (hst : StateRelA Z.th (L.mem s') σ')
    (hcdt : CdtRelA st Z.th s' σ' G') (hcap : ∀ y, IsSlotA Z.th y → CapObjOkA Z (capAtA (L.mem s') y))
    (hv : VsUniqA Z.th Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') (L.ksb s') σ') :
    JAtZAX (L := L) AR { Z with G := G' } s' a σ' m := by
  obtain ⟨J, V, X, Y⟩ := J
  have hT : TcbKeepA Z.T σ σ' := fun t _ x e => HS.tcb e
  have hC : ∀ c ∈ Z.C, σ'.kheap (scRenA m c) = σ.kheap (scRenA m c) := fun c hc => by
    obtain ⟨y, n, e, -⟩ := J.sch.sc c hc
    rw [e]; exact HS.keep e (fun _ _ h => by cases h) (fun _ h => by cases h)
  have hR := (J.rest.of_mem H).of_spec hT hC HS.toSpecGlobA
  have J' : JAtZA (L := L) AR { Z with G := G' } s' a σ' m :=
    { st := hst
      cdt := hcdt
      sch := (J.sch.of_mem H).of_spec hT hC HS.toSpecGlobA
      ar := J.ar
      place := by rw [H.ksb]; exact J.place
      irq := (J.irq.of_mem H).of_spec HS.toSpecGlobA
      rest := ⟨hR.rq, hR.rqDom, hR.rel, hR.consumed, hR.repr, hR.curDom, hR.domTime, hR.prio, hR.scMem,
        hR.refillMax⟩
      thT := J.thT
      csN := J.csN
      idleT := fun c hc => by rw [(H.node hc).2.1]; exact J.idleT c hc
      idleC := fun c hc => by rw [(H.node hc).2.2.2]; exact J.idleC c hc
      curT := fun c hc => by rw [(H.node hc).1]; exact J.curT c hc
      cscC := fun c hc => by rw [(H.node hc).2.2.1]; exact J.cscC c hc
      ksFit := by rw [H.ksb]; exact J.ksFit
      scOffD := J.scOffD
      cv := fun y hy => (hcap y hy).2.2.2.2
      pml := fun y hy => (hcap y hy).2.2.2.1
      vs := (H.vs J.vs).of_specSlot HS HS.asid
      vsu := hv
      ext := (H.ext J.ext).of_specSlot J.vs HS }
  refine ⟨J', ?_, ?_, ?_⟩
  · refine ⟨fun v hv => ?_, fun p x e => V.back p x (HS.back e (fun _ _ h => by cases h) (fun _ h => by cases h)),
      fun t ht => ?_, fun y hy p e => (hcap y hy).1 p e⟩
    · obtain ⟨x, e, h2⟩ := V.obj v hv
      rw [(H.vcW hv).1, (H.vcW hv).2]
      exact ⟨x, HS.keep e (fun _ _ h => by cases h) (fun _ h => by cases h), h2⟩
    · obtain ⟨x, e, h1, h2⟩ := V.tcb t ht
      obtain ⟨x', e', hx⟩ := HS.tcb e
      obtain ⟨-, -, -, -, f5, f6⟩ := tcbNcA_eq hx
      rw [(H.tcbW ht).2.2.2.1, (H.tcbW ht).2.2.2.2]
      exact ⟨x', e', by rw [f5]; exact h1, by rw [f6]; exact h2⟩
  · refine ⟨fun r hr => ?_, fun p es e => X.back p es (HS.back e (fun _ _ h => by cases h) (fun _ h => by cases h)),
      fun y hy p l mp asid va e => (hcap y hy).2.1 p l mp asid va e⟩
    obtain ⟨es, e⟩ := X.obj r hr
    exact ⟨es, HS.keep e (fun _ _ h => by cases h) (fun _ h => by cases h)⟩
  · refine ⟨fun r hr => ?_, fun p l1 e => Y.back p l1 (HS.back e (fun _ _ h => by cases h) (fun _ h => by cases h)),
      fun y hy p mp asid e => (hcap y hy).2.2.1 p mp asid e⟩
    obtain ⟨l1, e⟩ := Y.obj r hr
    exact ⟨l1, HS.keep e (fun _ _ h => by cases h) (fun _ h => by cases h)⟩

/-- (Stage 5) **`VsUniqA` across a step that keeps `ksb`** (the producers of `JAtZA` that rebuild the VSpace records):
words kept on the two footprints, the pools and ASID table kept, every slot's cap kept or no page-table cap. -/
theorem JAtZA.vsuOf {AR : A → HwRootA → Prop} {a : A} (J : JAtZA (L := L) AR Z s a σ m) {s' : S}
    {σ' : Fl4SpecA64.State Unit} (hks : L.ksb s' = L.ksb s)
    (hmem : ∀ b, ExtFootE Z.X Z.Y Z.T2 b ∨ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → L.mem s' b = L.mem s b)
    (hP : PoolKeepA Z.Pp σ σ') (hpt : PtClosedA Z.th Z.S1 Z.T2 (L.mem s) (L.mem s')) :
    VsUniqA Z.th Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') (L.ksb s') σ' := by
  rw [hks]; exact J.vsu.of_frame J.ext.xal hmem hP hpt

/-- The pools and the ASID table kept by a slot-only spec step. -/
theorem JAtZA.poolSlot {AR : A → HwRootA → Prop} {a : A} (J : JAtZA (L := L) AR Z s a σ m)
    (HS : SpecSlotA σ σ') : PoolKeepA Z.Pp σ σ' :=
  ⟨HS.asid, fun p hp => by
    rcases HS.kh (specPtr p) with e | ⟨r, cs, cs', h1, -⟩ | ⟨x, x', h1, -⟩
    · exact e
    · exact absurd h1 (J.vs.not_cnode (Or.inl ⟨p, hp, rfl⟩))
    · exact absurd h1 (J.vs.not_tcb (Or.inl ⟨p, hp, rfl⟩))⟩

/-- **`JAtZAX.of_slotV` with the page-table caps closed** (`PtClosedA`): the VSpace contract record is carried. -/
theorem JAtZAX.of_slot {AR : A → HwRootA → Prop} {a : A} (J : JAtZAX (L := L) AR Z s a σ m) (G' : MdbGhostA)
    (H : SameNA (L := L) Z s s') (HS : SpecSlotA σ σ') (hst : StateRelA Z.th (L.mem s') σ')
    (hcdt : CdtRelA st Z.th s' σ' G') (hcap : ∀ y, IsSlotA Z.th y → CapObjOkA Z (capAtA (L.mem s') y))
    (hpt : PtClosedA Z.th Z.S1 Z.T2 (L.mem s) (L.mem s')) :
    JAtZAX (L := L) AR { Z with G := G' } s' a σ' m :=
  J.of_slotV G' H HS hst hcdt hcap (H.vsu J.1.vsu J.1.ext.xal (J.1.poolSlot HS) hpt)

/-- **`JAtZAX` kept by a state that agrees on the footprint** (module docstring; gen 5: `JAtZAX.of_slot` with the
spec and the ghost kept). -/
theorem JAtZAX.of_mem {AR : A → HwRootA → Prop} {a : A} (J : JAtZAX (L := L) AR Z s a σ m)
    (H : SameA (L := L) Z s s') : JAtZAX (L := L) AR Z s' a σ m :=
  J.of_slot Z.G H.toN (SpecSlotA.refl σ) (J.1.st.of_mem H) (J.1.cdt.of_mem H) (fun y hy => by
    rw [H.cap (Or.inl hy)]; exact J.capObj hy) (PtClosedA.of_cap fun y hy => Or.inl (H.cap (Or.inl hy)))

/-- **`JAtZAX` across a step writing only words off the footprint** (module docstring; A64 P1's `WritesIn`). -/
theorem JAtZAX.of_writesIn {AR : A → HwRootA → Prop} {a : A} (J : JAtZAX (L := L) AR Z s a σ m) {W : U64 → Prop}
    (hw : WritesIn st s s' W) (hW : ∀ b, W b → ¬ FootA (L := L) Z s b)
    (hal : ∀ b, FootA (L := L) Z s b → Aligned b) : JAtZAX (L := L) AR Z s' a σ m :=
  J.of_mem ⟨hw.1, hw.2.1, fun b hb => hw.2.2 b (hal b hb) fun e => hW b e hb⟩

/-- **`JAtZAX` across a slot-word step** (gen 5, ruling 11:09Z item 3): a step writing only `W` words (A64 P1's
`WritesIn`), none of them outside-the-slots footprint (`FootNA`), with the spec side a `SpecSlotA` step and the
CSpace / CDT relations re-established at the new ghost by the leaf. One lemma for every slot-only step: the
scheduler, IRQ, VCPU, Stage-2 and high-window parts carry over. -/
theorem JAtZAX.of_slotWrites {AR : A → HwRootA → Prop} {a : A} (J : JAtZAX (L := L) AR Z s a σ m)
    {W : U64 → Prop} (hw : WritesIn st s s' W) (hW : ∀ b, W b → ¬ FootNA (L := L) Z s b)
    (hal : ∀ b, FootNA (L := L) Z s b → Aligned b) (G' : MdbGhostA) (HS : SpecSlotA σ σ')
    (hst : StateRelA Z.th (L.mem s') σ') (hcdt : CdtRelA st Z.th s' σ' G')
    (hcap : ∀ y, IsSlotA Z.th y → CapObjOkA Z (capAtA (L.mem s') y))
    (hpt : PtClosedA Z.th Z.S1 Z.T2 (L.mem s) (L.mem s')) :
    JAtZAX (L := L) AR { Z with G := G' } s' a σ' m :=
  J.of_slot G' ⟨hw.1, hw.2.1, fun b hb => hw.2.2 b (hal b hb) fun e => hW b e hb⟩ HS hst hcdt hcap hpt

/-- **`JAtZAX.of_slotWrites` with the VSpace contract record given** (the page-table map's cap write, which is not
`PtClosedA`). -/
theorem JAtZAX.of_slotWritesV {AR : A → HwRootA → Prop} {a : A} (J : JAtZAX (L := L) AR Z s a σ m)
    {W : U64 → Prop} (hw : WritesIn st s s' W) (hW : ∀ b, W b → ¬ FootNA (L := L) Z s b)
    (hal : ∀ b, FootNA (L := L) Z s b → Aligned b) (G' : MdbGhostA) (HS : SpecSlotA σ σ')
    (hst : StateRelA Z.th (L.mem s') σ') (hcdt : CdtRelA st Z.th s' σ' G')
    (hcap : ∀ y, IsSlotA Z.th y → CapObjOkA Z (capAtA (L.mem s') y))
    (hv : VsUniqA Z.th Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') (L.ksb s') σ') :
    JAtZAX (L := L) AR { Z with G := G' } s' a σ' m :=
  J.of_slotV G' ⟨hw.1, hw.2.1, fun b hb => hw.2.2 b (hal b hb) fun e => hW b e hb⟩ HS hst hcdt hcap hv

end slotw


end

/-! ## The spec invariant's frame -/

/-- A TCB or an SC. -/
def SchedObjA (ko : Fl4SpecA64.KernelObject) : Prop := (∃ x, ko = .tcb x) ∨ ∃ y k, ko = .schedContext y k

/-- **A spec update that keeps every TCB and SC and the scheduler's names and queues** (module docstring). -/
structure SchedSameA (σ σ' : Fl4SpecA64.State Unit) : Prop where
  kh : ∀ p ko, SchedObjA ko → (σ'.kheap p = some ko ↔ σ.kheap p = some ko)
  cur : σ'.curThread = σ.curThread
  idle : σ'.idleThread = σ.idleThread
  csc : σ'.curSc = σ.curSc
  rq : σ'.readyQueues = σ.readyQueues
  rls : σ'.releaseQueue = σ.releaseQueue
  /-- (record edit #8b-C2, item 11) The time and the consumed time are kept. -/
  time : σ'.curTime = σ.curTime
  cons : σ'.consumedTime = σ.consumedTime

theorem SchedSameA.tcb {σ σ' : Fl4SpecA64.State Unit} (H : SchedSameA σ σ') {p : Fl4SpecA64.ObjRef}
    {x : Fl4SpecA64.Tcb} : σ'.kheap p = some (.tcb x) ↔ σ.kheap p = some (.tcb x) := H.kh p _ (Or.inl ⟨x, rfl⟩)

theorem SchedSameA.sc {σ σ' : Fl4SpecA64.State Unit} (H : SchedSameA σ σ') {p : Fl4SpecA64.ObjRef}
    {y : Fl4SpecA64.SchedContext} {k : Nat} :
    σ'.kheap p = some (.schedContext y k) ↔ σ.kheap p = some (.schedContext y k) := H.kh p _ (Or.inr ⟨y, k, rfl⟩)

/-- **`SInvXA` kept by a spec update that keeps every TCB and SC** (module docstring; gen 4: given the IRQ node's
`SpecIrqA` after). -/
theorem SInvXA.of_spec {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat} (h : SInvXA σ m n)
    (H : SchedSameA σ σ') (hac : σ'.schedulerAction = σ.schedulerAction) (hI : SpecIrqA σ') : SInvXA σ' m n where
  mc := h.mc
  view := by unfold Fl4SpecA64.McView; rw [H.idle]; exact h.view
  curTcb := by obtain ⟨x, e⟩ := h.curTcb; exact ⟨x, by rw [H.cur]; exact H.tcb.2 e⟩
  idleTcb := by obtain ⟨x, e, e2⟩ := h.idleTcb; exact ⟨x, by rw [H.idle]; exact H.tcb.2 e, e2⟩
  onlyIdle t x e e2 := h.onlyIdle t x (H.tcb.1 e) e2
  idleSc := by
    obtain ⟨x, y, k, e1, e2, e3, e4⟩ := h.idleSc
    exact ⟨x, y, k, by rw [H.idle]; exact H.tcb.2 e1, e2, H.sc.2 e3, by rw [H.idle]; exact e4⟩
  curSc := by obtain ⟨y, k, e⟩ := h.curSc; exact ⟨y, k, by rw [H.csc]; exact H.sc.2 e⟩
  ctQ ha d p := by rw [H.cur, H.rq]; exact h.ctQ (hac.symm.trans ha) d p
  idleQ d p := by rw [H.rq]; exact h.idleQ d p
  rq d p t ht := by
    rw [H.rq] at ht
    obtain ⟨x, e, e2⟩ := h.rq d p t ht
    exact ⟨x, H.tcb.2 e, e2⟩
  rls t ht := by
    rw [H.rls] at ht
    obtain ⟨x, e⟩ := h.rls t ht
    exact ⟨x, H.tcb.2 e⟩
  rpos p y k e a := h.rpos p y k (H.sc.1 e) a
  zc := (CurFactsA.back (σ := σ) (σ' := σ') ⟨h.zc, h.rlsRun, h.curScReady⟩ (fun t ht => by rw [H.rls] at ht; exact ht) H.cons H.csc H.time
    (fun t x' e => ⟨x', H.tcb.1 e, rfl⟩) (fun t x e _ => ⟨x, H.tcb.2 e, id⟩)
    (fun y k e => ⟨y, H.sc.1 e, fun a => ⟨a, id⟩⟩)).1
  rlsRun := (CurFactsA.back (σ := σ) (σ' := σ') ⟨h.zc, h.rlsRun, h.curScReady⟩ (fun t ht => by rw [H.rls] at ht; exact ht) H.cons H.csc H.time
    (fun t x' e => ⟨x', H.tcb.1 e, rfl⟩) (fun t x e _ => ⟨x, H.tcb.2 e, id⟩)
    (fun y k e => ⟨y, H.sc.1 e, fun a => ⟨a, id⟩⟩)).2.1
  faultSt t x e f := h.faultSt t x (H.tcb.1 e) f
  curScReady := (CurFactsA.back (σ := σ) (σ' := σ') ⟨h.zc, h.rlsRun, h.curScReady⟩ (fun t ht => by rw [H.rls] at ht; exact ht) H.cons H.csc H.time
    (fun t x' e => ⟨x', H.tcb.1 e, rfl⟩) (fun t x e _ => ⟨x, H.tcb.2 e, id⟩)
    (fun y k e => ⟨y, H.sc.1 e, fun a => ⟨a, id⟩⟩)).2.2
  irqN := hI

end

end Fl4ProofsA64.P3
