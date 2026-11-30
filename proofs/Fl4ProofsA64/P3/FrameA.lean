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

`SameA Z s s'` (the kernel base and core kept, the footprint's words equal) gives **`JAtZAX.of_mem`**, record by
record (`StateRelA.of_mem`, `CdtRelA.of_mem` via `TreeA.of_mem`, `SchedRelA.of_mem`, `JAtZA.of_mem`, the extension
records). **`JAtZAX.of_writesIn`**: a step that writes only `W` words (A64 P1's `WritesIn`), none of them in the
footprint, keeps `JAtZAX`, given that the footprint's words are aligned; **`FootA.aligned`** proves that from the
placement (`PlaceA.align` for the slots and TCBs) and three alignment facts of what `JAtZA` does not place (the
nodes, the SCs and the VCPUs: hypotheses; the nodes' from A64 P1's `NodePlaced` at entry level, `P3/EntryA`).

**Spec side.** `SpecSameA Z m σ σ'`: the kernel objects at the related names (`RelPA`: `th`'s, `T`'s, the renamed SCs
of `C`, `V`'s, `X`'s and `Y`'s) are kept, no new VCPU / Stage-2 root / high window appears (`ExtObjA`), and the CDT,
the original-cap map, the current / idle thread, the current SC, the scheduler action, the clock and (gen 3) the IRQ
states and node, the queues, consumed time, reprogram flag, domain and domain time are kept: then
**`JAtZAX.of_spec`**. `SchedSameA σ σ'`: every TCB and SC object is kept both ways, and the current / idle thread,
current SC, ready and release queues are kept: then **`SInvXA.of_spec`** (`SInvXA` reads nothing of `s`; gen 4: given
the IRQ node's `SpecIrqA` at `σ'`, a changed statement).

No named premise. New definitions and lemmas only.
-/
import Fl4ProofsA64.P3.JointA
import Fl4ProofsA64.P3.SInvXA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Word arithmetic -/

theorem wa_valm (x k : U64) : (wa x k).val = (x.val + k.val) % 2 ^ 64 := by
  simp only [core.num.U64.wrapping_add_val_eq, UScalar.size_UScalarTyU64, U64.size_def, U64.numBits,
    UScalarTy.U64_numBits_eq]

theorem wa_al {x k : U64} (hx : Aligned x) (hk : k.val % 8 = 0) : Aligned (wa x k) := by
  unfold Aligned at hx ⊢; rw [wa_valm]; omega

theorem slotAddrA_al {p : U64} (hp : p.val % 8 = 0) (i : BitVec 64) : Aligned (slotAddrA p.bv i) := by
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
  ∃ p r, th p = some (.cnode r) ∧ ∃ idx : List Bool, idx.length = r ∧ y = slotAddrA p.bv (Fl4SpecA64.ofBl idx)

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

/-- **The words the relation reads** (module docstring; gen 3: an inductive, one constructor per kind of word, with
the IRQ state words). -/
inductive FootA (Z : XSetsA) (s : S) : U64 → Prop
  | slot (y w : U64) : SlotWA Z.th y → (w = y ∨ w = wa y 8#u64 ∨ w = wa y 16#u64 ∨ w = wa y 24#u64) → FootA Z s w
  | node (c w : U64) : c ∈ Z.Cs → (w = L.nodeAt s c layout.node.CUR_THREAD ∨ w = L.nodeAt s c layout.node.IDLE_THREAD ∨
      w = L.nodeAt s c layout.node.CUR_SC ∨ w = L.nodeAt s c layout.node.IDLE_SC) → FootA Z s w
  | cur (w : U64) : (w = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION ∨
      w = L.nodeAt s (L.cpu s) layout.node.CUR_TIME) → FootA Z s w
  | tcb (t w : U64) : t ∈ Z.T → (w = stA t ∨ w = scA t ∨ w = affA t ∨ w = wa t 3664#u64 ∨ w = runVcpuA t) →
      FootA Z s w
  | sc (c : U64) : c ∈ Z.C → FootA Z s (wa c 24#u64)
  | vcpu (v w : U64) : v ∈ Z.V → (w = v ∨ w = wa v 24#u64) → FootA Z s w
  /-- (gen 3) The IRQ state words of FL4's 5376 IRQs (`IrqRelA.st`). -/
  | irq (i : U64) : i.val < 5376 → FootA Z s (irqWordA (L.ksb s) i)
  /-- (gen 3, `SchedRestA`) The current core's `CONSUMED` / `REPROGRAM`, the global `CUR_DOMAIN` / `DOMAIN_TIME`,
  each TCB's `PRIO` / `DOMAIN` and each SC's `REFILL_MAX`. -/
  | cur2 (w : U64) : (w = L.nodeAt s (L.cpu s) layout.node.CONSUMED ∨
      w = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) → FootA Z s w
  | glob (w : U64) : (w = wa (L.ksb s) 8#u64 ∨ w = wa (L.ksb s) 16#u64) → FootA Z s w
  | tcb2 (t w : U64) : t ∈ Z.T → (w = prioA t ∨ w = domA t) → FootA Z s w
  | sc2 (c : U64) : c ∈ Z.C → FootA Z s (wa c 72#u64)

/-- **Two states that agree on the footprint** (module docstring). -/
structure SameA (Z : XSetsA) (s s' : S) : Prop where
  ksb : L.ksb s' = L.ksb s
  cpu : L.cpu s' = L.cpu s
  mem : ∀ w, FootA (L := L) Z s w → L.mem s' w = L.mem s w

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

theorem SameA.node {c : U64} (hc : c ∈ Z.Cs) :
    L.mem s' (L.nodeAt s' c layout.node.CUR_THREAD) = L.mem s (L.nodeAt s c layout.node.CUR_THREAD) ∧
    L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∧
    L.mem s' (L.nodeAt s' c layout.node.CUR_SC) = L.mem s (L.nodeAt s c layout.node.CUR_SC) ∧
    L.mem s' (L.nodeAt s' c layout.node.IDLE_SC) = L.mem s (L.nodeAt s c layout.node.IDLE_SC) := by
  simp only [nodeAt_ksb H.ksb]
  exact ⟨H.mem _ (.node _ _ hc (Or.inl rfl)), H.mem _ (.node _ _ hc (Or.inr (Or.inl rfl))),
    H.mem _ (.node _ _ hc (Or.inr (Or.inr (Or.inl rfl)))), H.mem _ (.node _ _ hc (Or.inr (Or.inr (Or.inr rfl))))⟩

theorem SameA.tcbW {t : U64} (ht : t ∈ Z.T) :
    L.mem s' (stA t) = L.mem s (stA t) ∧ L.mem s' (scA t) = L.mem s (scA t) ∧
      L.mem s' (affA t) = L.mem s (affA t) ∧ L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) ∧
      L.mem s' (runVcpuA t) = L.mem s (runVcpuA t) :=
  ⟨H.mem _ (.tcb _ _ ht (Or.inl rfl)), H.mem _ (.tcb _ _ ht (Or.inr (Or.inl rfl))),
    H.mem _ (.tcb _ _ ht (Or.inr (Or.inr (Or.inl rfl)))),
    H.mem _ (.tcb _ _ ht (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    H.mem _ (.tcb _ _ ht (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩

theorem SameA.scW {c : U64} (hc : c ∈ Z.C) : L.mem s' (wa c 24#u64) = L.mem s (wa c 24#u64) :=
  H.mem _ (.sc _ hc)

theorem SameA.vcW {v : U64} (hv : v ∈ Z.V) : L.mem s' v = L.mem s v ∧ L.mem s' (wa v 24#u64) = L.mem s (wa v 24#u64) :=
  ⟨H.mem _ (.vcpu _ _ hv (Or.inl rfl)), H.mem _ (.vcpu _ _ hv (Or.inr rfl))⟩

theorem SameA.act : L.actionW s' = L.actionW s := by
  unfold LawfulStore.actionW; rw [H.cpu, nodeAt_ksb H.ksb]
  exact H.mem _ (.cur _ (Or.inl rfl))

theorem SameA.time : L.curTime s' = L.curTime s := by
  unfold LawfulStore.curTime LawfulStore.nodeA; rw [H.cpu, nodeAt_ksb H.ksb]
  exact H.mem _ (.cur _ (Or.inr rfl))

/-- (gen 3) The IRQ state words. -/
theorem SameA.irqW {i : U64} (hi : i.val < 5376) :
    L.mem s' (irqWordA (L.ksb s') i) = L.mem s (irqWordA (L.ksb s) i) := by
  rw [H.ksb]; exact H.mem _ (.irq _ hi)

/-- (gen 3) The words `SchedRestA` reads. -/
theorem SameA.restW :
    L.mem s' (L.nodeAt s' (L.cpu s') layout.node.CONSUMED) = L.mem s (L.nodeAt s (L.cpu s) layout.node.CONSUMED) ∧
    L.mem s' (L.nodeAt s' (L.cpu s') layout.node.REPROGRAM) =
      L.mem s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ∧
    L.mem s' (wa (L.ksb s') 8#u64) = L.mem s (wa (L.ksb s) 8#u64) ∧
    L.mem s' (wa (L.ksb s') 16#u64) = L.mem s (wa (L.ksb s) 16#u64) := by
  rw [H.cpu]; simp only [nodeAt_ksb H.ksb]; rw [H.ksb]
  exact ⟨H.mem _ (.cur2 _ (Or.inl rfl)), H.mem _ (.cur2 _ (Or.inr rfl)), H.mem _ (.glob _ (Or.inl rfl)),
    H.mem _ (.glob _ (Or.inr rfl))⟩

theorem SameA.tcb2W {t : U64} (ht : t ∈ Z.T) :
    L.mem s' (prioA t) = L.mem s (prioA t) ∧ L.mem s' (domA t) = L.mem s (domA t) :=
  ⟨H.mem _ (.tcb2 _ _ ht (Or.inl rfl)), H.mem _ (.tcb2 _ _ ht (Or.inr rfl))⟩

end same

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

theorem CdtRelA.of_mem (h : CdtRelA st Z.th s σ Z.G) (H : SameA (L := L) Z s s') : CdtRelA st Z.th s' σ Z.G where
  tree := treeA_of_mem h.tree fun y hy => H.slot (Or.inl hy)
  cdt := h.cdt
  cdt_slot := h.cdt_slot
  orig sl hs := by rw [H.rev (absSlot_w hs)]; exact h.orig sl hs
  par_slot := h.par_slot

theorem SchedRelA.of_mem (h : SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s σ m) (H : SameA (L := L) Z s s') :
    SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s' σ m where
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

/-- (gen 3) `IrqRelA` kept by equal IRQ state words. -/
theorem IrqRelA.of_mem (h : IrqRelA (L.mem s) (L.ksb s) σ) (H : SameA (L := L) Z s s') :
    IrqRelA (L.mem s') (L.ksb s') σ where
  st i hi := by rw [H.irqW hi]; exact h.st i hi
  node i hi := by rw [H.ksb]; exact h.node i hi

/-- (gen 3) `SchedRestA` kept by equal footprint words. -/
theorem SchedRestA.of_mem (h : SchedRestA (L := L) Z s σ m) (H : SameA (L := L) Z s s') :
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

theorem JAtZA.of_mem {AR : A → HwRootA → Prop} {a : A} (J : JAtZA (L := L) AR Z s a σ m)
    (H : SameA (L := L) Z s s') : JAtZA (L := L) AR Z s' a σ m where
  st := J.st.of_mem H
  cdt := J.cdt.of_mem H
  sch := J.sch.of_mem H
  ar := J.ar
  place := by rw [H.ksb]; exact J.place
  thT := J.thT
  csN := J.csN
  idleT c hc := by rw [(H.node hc).2.1]; exact J.idleT c hc
  idleC c hc := by rw [(H.node hc).2.2.2]; exact J.idleC c hc
  curT c hc := by rw [(H.node hc).1]; exact J.curT c hc
  cscC c hc := by rw [(H.node hc).2.2.1]; exact J.cscC c hc
  ksFit := by rw [H.ksb]; exact J.ksFit
  scOffD := J.scOffD
  irq := J.irq.of_mem H
  rest := J.rest.of_mem H

theorem VcpuCoreA.of_mem (h : VcpuCoreA (L := L) Z s σ) (H : SameA (L := L) Z s s') : VcpuCoreA (L := L) Z s' σ where
  obj v hv := by rw [(H.vcW hv).1, (H.vcW hv).2]; exact h.obj v hv
  back := h.back
  tcb t ht := by rw [(H.tcbW ht).2.2.2.1, (H.tcbW ht).2.2.2.2]; exact h.tcb t ht
  cap y hy p e := h.cap y hy p (by rw [← H.cap (Or.inl hy)]; exact e)

theorem Stage2CoreA.of_mem (h : Stage2CoreA (L := L) Z s σ) (H : SameA (L := L) Z s s') :
    Stage2CoreA (L := L) Z s' σ where
  obj := h.obj
  back := h.back
  cap y hy p l mp asid va e := h.cap y hy p l mp asid va (by rw [← H.cap (Or.inl hy)]; exact e)

theorem HighVSpaceCoreA.of_mem (h : HighVSpaceCoreA (L := L) Z s σ) (H : SameA (L := L) Z s s') :
    HighVSpaceCoreA (L := L) Z s' σ where
  obj := h.obj
  back := h.back
  cap y hy p mp asid e := h.cap y hy p mp asid (by rw [← H.cap (Or.inl hy)]; exact e)

/-- **`JAtZAX` kept by a state that agrees on the footprint** (module docstring). -/
theorem JAtZAX.of_mem {AR : A → HwRootA → Prop} {a : A} (J : JAtZAX (L := L) AR Z s a σ m)
    (H : SameA (L := L) Z s s') : JAtZAX (L := L) AR Z s' a σ m :=
  ⟨J.1.of_mem H, J.2.1.of_mem H, J.2.2.1.of_mem H, J.2.2.2.of_mem H⟩

/-- **`JAtZAX` across a step writing only words off the footprint** (module docstring; A64 P1's `WritesIn`). -/
theorem JAtZAX.of_writesIn {AR : A → HwRootA → Prop} {a : A} (J : JAtZAX (L := L) AR Z s a σ m) {W : U64 → Prop}
    (hw : WritesIn st s s' W) (hW : ∀ b, W b → ¬ FootA (L := L) Z s b)
    (hal : ∀ b, FootA (L := L) Z s b → Aligned b) : JAtZAX (L := L) AR Z s' a σ m :=
  J.of_mem ⟨hw.1, hw.2.1, fun b hb => hw.2.2 b (hal b hb) fun e => hW b e hb⟩

/-- **The footprint is aligned** (module docstring): from `JAtZA`'s placement, with the nodes' words (A64 P1's
`NodePlaced`, `nodeAt_aligned`), the SCs and the VCPUs 8-aligned. -/
theorem FootA.aligned {AR : A → HwRootA → Prop} {a : A} (J : JAtZA (L := L) AR Z s a σ m)
    (hN : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (L.nodeAt s c o))
    (hC : ∀ c ∈ Z.C, Aligned c) (hV : ∀ v ∈ Z.V, Aligned v) :
    ∀ b, FootA (L := L) Z s b → Aligned b := by
  have th8 : ∀ p k, Z.th p = some k → (k = .tcb ∨ ∃ r, k = .cnode r) → p.val % 8 = 0 := by
    intro p k hp hk'
    have h := J.place.align p k hp
    rcases hk' with rfl | ⟨r, rfl⟩
    · simp only [ObjKindA.size] at h; omega
    · simp only [ObjKindA.size] at h
      have : 8 ∣ 2 ^ (r + 5) := ⟨2 ^ (r + 2), by rw [show r + 5 = 3 + (r + 2) by omega, pow_add]; rfl⟩
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans this (Nat.dvd_of_mod_eq_zero h))
  have t8 : ∀ t ∈ Z.T, Aligned t := fun t ht => th8 t _ ((J.thT t).2 ht) (Or.inl rfl)
  have sl8 : ∀ y, SlotWA Z.th y → Aligned y := by
    rintro y (⟨p, ⟨r, hr, i, -, rfl⟩ | ⟨ht, i, -, rfl⟩⟩ | ⟨p, r, hr, idx, -, rfl⟩)
    · exact slotAddrA_al (th8 p _ hr (Or.inr ⟨r, rfl⟩)) _
    · exact slotAddrA_al (th8 p _ ht (Or.inl rfl)) _
    · exact slotAddrA_al (th8 p _ hr (Or.inr ⟨r, rfl⟩)) _
  have hcs := J.sch.cpuCs
  have hkb : (L.ksb s).val % 32 = 0 := by
    have h0 : (0#u64 : U64).val < 5376 := by simp
    have h1 := J.place.align _ _ (J.place.irq 0#u64 h0)
    rw [irqSlotA_val J.ksFit h0, show ObjKindA.size (.cnode 0) = 32 from rfl,
      show (0#u64 : U64).val = 0 from rfl] at h1
    omega
  intro b hb
  cases hb with
  | slot y w hy hw =>
    rcases hw with rfl | rfl | rfl | rfl
    · exact sl8 _ hy
    · exact wa_al (sl8 _ hy) (by simp)
    · exact wa_al (sl8 _ hy) (by simp)
    · exact wa_al (sl8 _ hy) (by simp)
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

end mem

/-! ## Spec frames -/

/-- The spec names of the related objects (module docstring). -/
def RelPA (Z : XSetsA) (m : Fl4SpecA64.McState) (p : Fl4SpecA64.ObjRef) : Prop :=
  (∃ q, Z.th q ≠ none ∧ q.bv = p) ∨ (∃ t ∈ Z.T, t.bv = p) ∨ (∃ c ∈ Z.C, scRenA m c = p) ∨
    (∃ v ∈ Z.V, v.bv = p) ∨ (∃ r ∈ Z.X, r.bv = p) ∨ (∃ r ∈ Z.Y, r.bv = p)

/-- A VCPU, a Stage-2 root or a high window (the objects the extension records' `back` fields count). -/
def ExtObjA (ko : Fl4SpecA64.KernelObject) : Prop :=
  (∃ x, ko = .archObj (.vcpu x)) ∨ (∃ es, ko = .archObj (.ext (.stage2Root es))) ∨
    (∃ l1, ko = .archObj (.ext (.highVSpace l1)))

/-- **A spec update outside the related objects** (module docstring). -/
structure SpecSameA (Z : XSetsA) (m : Fl4SpecA64.McState) (σ σ' : Fl4SpecA64.State Unit) : Prop where
  kh : ∀ p, RelPA Z m p → σ'.kheap p = σ.kheap p
  ext : ∀ p ko, σ'.kheap p = some ko → ExtObjA ko → σ.kheap p = some ko
  cdt : σ'.cdt = σ.cdt
  orig : σ'.isOriginalCap = σ.isOriginalCap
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

section spec
variable {Z : XSetsA} {s : S} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

theorem SpecSameA.th (H : SpecSameA Z m σ σ') {q : U64} {k : ObjKindA} (h : Z.th q = some k) :
    σ'.kheap q.bv = σ.kheap q.bv := H.kh _ (Or.inl ⟨q, by rw [h]; exact Option.some_ne_none _, rfl⟩)

theorem SpecSameA.t (H : SpecSameA Z m σ σ') {t : U64} (h : t ∈ Z.T) : σ'.kheap t.bv = σ.kheap t.bv :=
  H.kh _ (Or.inr (Or.inl ⟨t, h, rfl⟩))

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

theorem SchedRelA.of_spec (h : SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s σ m) (H : SpecSameA Z m σ σ') :
    SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s σ' m where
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
  tcb t ht := by rw [H.t ht]; exact h.tcb t ht
  sc c hc := by rw [H.kh _ (Or.inr (Or.inr (Or.inl ⟨c, hc, rfl⟩)))]; exact h.sc c hc
  scOff := h.scOff

/-- (gen 3) `IrqRelA` kept by a spec update that keeps the IRQ states and node. -/
theorem IrqRelA.of_spec {mem : U64 → U64} {kb : U64} (h : IrqRelA mem kb σ) (H : SpecSameA Z m σ σ') :
    IrqRelA mem kb σ' where
  st := by rw [H.irqS]; exact h.st
  node := by rw [H.irqN]; exact h.node

/-- (gen 3) `SchedRestA` kept by a spec update outside the related objects. -/
theorem SchedRestA.of_spec (h : SchedRestA (L := L) Z s σ m) (H : SpecSameA Z m σ σ') :
    SchedRestA (L := L) Z s σ' m where
  rq := by rw [H.rq]; exact h.rq
  rqDom := by rw [H.rq]; exact h.rqDom
  rel := by rw [H.rls]; exact h.rel
  consumed := by rw [H.cons]; exact h.consumed
  repr := by rw [H.repr]; exact h.repr
  curDom := by rw [H.dom]; exact h.curDom
  domTime := by rw [H.domT]; exact h.domTime
  prio t ht := by rw [H.t ht]; exact h.prio t ht
  scMem := h.scMem
  refillMax c hc := by rw [H.kh _ (Or.inr (Or.inr (Or.inl ⟨c, hc, rfl⟩)))]; exact h.refillMax c hc

/-- **`JAtZAX` kept by a spec update outside the related objects** (module docstring). -/
theorem JAtZAX.of_spec {AR : A → HwRootA → Prop} {a : A} (J : JAtZAX (L := L) AR Z s a σ m)
    (H : SpecSameA Z m σ σ') : JAtZAX (L := L) AR Z s a σ' m := by
  obtain ⟨J, V, X, Y⟩ := J
  have J' : JAtZA (L := L) AR Z s a σ' m :=
    { J with
      st := J.st.of_spec H
      cdt := J.cdt.of_spec H
      sch := J.sch.of_spec H
      irq := J.irq.of_spec H
      rest := J.rest.of_spec H }
  refine ⟨J', ?_, ?_, ?_⟩
  · exact ⟨fun v hv => by rw [H.kh _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, rfl⟩))))]; exact V.obj v hv,
      fun p x e => V.back p x (H.ext p _ e (Or.inl ⟨x, rfl⟩)), fun t ht => by rw [H.t ht]; exact V.tcb t ht, V.cap⟩
  · exact ⟨fun r hr => by rw [H.kh _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩)))))]; exact X.obj r hr,
      fun p es e => X.back p es (H.ext p _ e (Or.inr (Or.inl ⟨es, rfl⟩))), X.cap⟩
  · exact ⟨fun r hr => by rw [H.kh _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩)))))]; exact Y.obj r hr,
      fun p l1 e => Y.back p l1 (H.ext p _ e (Or.inr (Or.inr ⟨l1, rfl⟩))), Y.cap⟩

end spec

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

theorem SchedSameA.tcb {σ σ' : Fl4SpecA64.State Unit} (H : SchedSameA σ σ') {p : Fl4SpecA64.ObjRef}
    {x : Fl4SpecA64.Tcb} : σ'.kheap p = some (.tcb x) ↔ σ.kheap p = some (.tcb x) := H.kh p _ (Or.inl ⟨x, rfl⟩)

theorem SchedSameA.sc {σ σ' : Fl4SpecA64.State Unit} (H : SchedSameA σ σ') {p : Fl4SpecA64.ObjRef}
    {y : Fl4SpecA64.SchedContext} {k : Nat} :
    σ'.kheap p = some (.schedContext y k) ↔ σ.kheap p = some (.schedContext y k) := H.kh p _ (Or.inr ⟨y, k, rfl⟩)

/-- **`SInvXA` kept by a spec update that keeps every TCB and SC** (module docstring; gen 4: given the IRQ node's
`SpecIrqA` after). -/
theorem SInvXA.of_spec {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat} (h : SInvXA σ m n)
    (H : SchedSameA σ σ') (hI : SpecIrqA σ') : SInvXA σ' m n where
  mc := h.mc
  view := by unfold Fl4SpecA64.McView; rw [H.idle]; exact h.view
  curTcb := by obtain ⟨x, e⟩ := h.curTcb; exact ⟨x, by rw [H.cur]; exact H.tcb.2 e⟩
  idleTcb := by obtain ⟨x, e, e2⟩ := h.idleTcb; exact ⟨x, by rw [H.idle]; exact H.tcb.2 e, e2⟩
  onlyIdle t x e e2 := h.onlyIdle t x (H.tcb.1 e) e2
  idleSc := by
    obtain ⟨x, y, k, e1, e2, e3, e4⟩ := h.idleSc
    exact ⟨x, y, k, by rw [H.idle]; exact H.tcb.2 e1, e2, H.sc.2 e3, by rw [H.idle]; exact e4⟩
  curSc := by obtain ⟨y, k, e⟩ := h.curSc; exact ⟨y, k, by rw [H.csc]; exact H.sc.2 e⟩
  ctQ d p := by rw [H.cur, H.rq]; exact h.ctQ d p
  idleQ d p := by rw [H.rq]; exact h.idleQ d p
  rq d p t ht := by
    rw [H.rq] at ht
    obtain ⟨x, e, e2⟩ := h.rq d p t ht
    exact ⟨x, H.tcb.2 e, e2⟩
  rls t ht := by
    rw [H.rls] at ht
    obtain ⟨x, e⟩ := h.rls t ht
    exact ⟨x, H.tcb.2 e⟩
  rpos p y k e := h.rpos p y k (H.sc.1 e)
  irqN := hI

end

end Fl4ProofsA64.P3
