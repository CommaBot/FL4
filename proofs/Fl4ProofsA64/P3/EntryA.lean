/-
P3 (aarch64, A64-P3 S3 gen 2, S4 step 1): **the entry-level combination `SysInvA ∧ JAtZAX`** (Architect's ruling
08:46Z item 5) and the bridges from A64 P1's facts to the `JAtZA` clauses that mirror them.

* **`SysInvA st H Cs OS U Ac Pp Tb Lv ia ie s`**: A64 P1's invariants at an entry state, unchanged: `ent` (S1b's
  `EntryInvA`, which holds `BXI` as `ent.bxi`, `HeapOK`, `OSOK`, `UserOK`, `VsTy`, `ksw`) and `sysl` (A64 P1's
  syscall-level `SysL`: `SysZ` with the MDB tree, `LiveNamed`, `ValidReplies`, `A64Layout`, …).
* **`JEntA AR Z H OS … s a σ m`** (x86 `JAtZB` with its `zH` / `P1Inv` beside it): `sys : SysInvA` at the
  relation's cores `Z.Cs`, `j : JAtZAX`, `tcbs : H.tcbs = Z.T` and (gen 3, ruling 09:59Z item 1) `scs : H.scs = Z.C`
  (the P1 heap's TCBs and SCs are the relation's; `JEntA.scAl`: the SCs are aligned), `sq` (gen 3, the queue
  ghosts) and **`ap`** (gen 7, ruling 12:26Z item 1: **`SlotApA`**, the slot apartness facts, folded in as a field:
  `irqSt` and the VCPU facts do not follow from `SysInvA` at a general state — `OSOK` / `HeapOK` do not place `OS`
  slots off the kernel-state block or off `Z.V`, and S1b's `PlaceA` is not part of the entry relation).

Bridges (each a `JAtZA` / `FrameA` clause from the P1 fact that mirrors it; x86: `JAtZB.zH`, `JKern.*` from `P1Inv`):
* `bxi_cpuCs`, `bxi_curT`, `bxi_idleT` — `SchedRelA.cpuCs`, `JAtZA.curT` / `idleT` at the current core, from
  `SchedQueuesInv` (`cur`, `curT`, `idleT`);
* `bxi_nodes` — the nodes' words aligned (`FootA.aligned`'s `hN`), from `SchedQueuesInv.nodes` (`NodePlaced`);
* `ent_ksFit` — `JAtZA.ksFit`, from `EntryInvA.ksw`;
* `sysl_tree` — A64 P1's MDB tree at `OS` (`SysL.sys.stz`'s `MdbST`), and **`cdtTree_of`** — `CdtRelA.tree` (A64 P1's
  `TreeA` at the slots of `th`, ruling item 4) from it by `TreeA.sub`, when `th`'s slots are in `OS` and `OS`'s other
  slots are null (the IRQ node's slots, until the IRQ relation names them: S4);
* `place_of` — `PlaceA` from `HeapOK` (alignment, fit, apartness) and S1b's `PlaceA.ks` / an apartness, when every
  object of `th` but an IRQ-node slot is an object of `H` of the same size (gen 3: the IRQ-node slots placed from
  the block's alignment and fit);
* `JEntA.writesIn` — `JAtZAX` across a P1 step writing off the footprint (`JAtZAX.of_writesIn`), the nodes' alignment
  from `BXI`, the SCs' from `JEntA.scs` (gen 3).

(gen 13, ruling 15:58Z item 1) **`JEntA` gains `pp` (`Z.Pp = Pp`), `s1` (`Z.S1 ⊆ Tb`), `ko` (A64 P1's `HeapKsOff`)
and `ptH` (`PtHA H (Z.Pp ∪ Z.S1)`: every pool / Stage-1 table page inside an `other` object of `H`, the generalised
`PtH` of A64-S1A)**, so the VS leaves' placement hypotheses discharge from `JEntA`: **`JEntA.vsLeafA`** gives `hK`
(`Aligned ksb`, from `JAtZA.ksbAl`) and `hT` / `hA` (no Stage-1 table or pool entry is an ASID-table word,
`ptHA_not_asW`). `JAtZA` / `JAtZAX` unchanged.

No named premise. New definitions and lemmas only.
-/
import Fl4ProofsA64.P3.FrameA
import Fl4ProofsA64.P2.S1bLay
import Fl4ProofsA64.P1.MdbLiveC
import Fl4ProofsA64.P1.MdbRstZ
import Fl4ProofsA64.P1.S1aPlace
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

variable (st) in
/-- **A64 P1's invariants at an entry state** (module docstring). -/
structure SysInvA (H : Heap) (Cs OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (s : S) : Prop where
  ent : Fl4ProofsA64.P2.S1b.EntryInvA st H Cs OS U Ac Pp Tb Lv s
  sysl : SysL st H Cs OS ia ie s

/-- **The slot apartness facts at an entry state** (gen 5 as a [J] premise of `P3/SlotJA`; gen 7, ruling 12:26Z
item 1: a field of `JEntA`, so no longer a premise): `OS` slots are off every SC (`ScApart`, A64 P1's `DelS.sca`)
and off the IRQ-state words (`IrqStApart`, `DelS.irqSt`); the VCPUs of `Z.V` are aligned and their `TCB` /
`RUN_CALLER` words lie in no `OS` slot and in no TCB's slot words (`VcOK.os`, `VcTy.w`). x86 carries the same facts
inside its relation (`JAtZ` / `TopPlaced`). -/
structure SlotApA (Z : XSetsA) (H : Heap) (OS : Set U64) (kb : U64) : Prop where
  sca : ScApart H.scs H.scBits OS
  irqSt : IrqStApart OS kb
  vcAl : ∀ v ∈ Z.V, Aligned v
  vc : ∀ v ∈ Z.V, ∀ b, (b = v ∨ b = core.num.U64.wrapping_add v 24#u64) → ¬ InOS OS b ∧ ¬ W7.TLow H.tcbs b
  /-- (gen 12, ruling 15:01Z item 3) **The VSpace relation's words lie in no `OS` slot and in no TCB** (the ASID
  table, the pools, the Stage-1 tables and the windows' level-1 tables: `VsFootA`; x86: `TopPlaced.disj` for
  `VsLay`). As `vc`, a placement fact the entry relation does not otherwise carry (A64 P1's `VsTy` does not place
  its tables against the heap). -/
  vs : ∀ b, VsFootA Z.Pp Z.S1 Z.Y kb b → ¬ InOS OS b ∧ ∀ t ∈ H.tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val
  /-- (gen 18, ruling 18:13Z item 4) **The Stage-2 / high-window relation's words lie in no `OS` slot and in no TCB**
  (`ExtFootE`), as `vs`. -/
  ext : ∀ b, ExtFootE Z.X Z.Y Z.T2 b → ¬ InOS OS b ∧ ∀ t ∈ H.tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val

/-- (gen 13, ruling 15:58Z item 1) **Every page of `P` lies inside an `other` object of the heap** (the generalised
`PtH`, the shape A64-S1A's `S1aPtCol` uses: a 4 KiB page `[p, p + 4096)` inside `[q, q + 2^z)`, so the 8 KiB
`other 13` high windows and Stage-2 roots fit later). At `JEntA` it is stated for the P3 pools and Stage-1 tables
`Z.Pp ∪ Z.S1`. -/
def PtHA (H : Heap) (P : Set U64) : Prop :=
  ∀ p ∈ P, ∃ q z, H q = some (.other z) ∧ q.val ≤ p.val ∧ p.val + 4096 ≤ q.val + 2 ^ z

/-- The retained ASID pools, translation tables, VCPUs, typed-heap objects, P1 heap objects
    (covering scheduling contexts `Z.C = H.scs` at size `2 ^ H.scBits c`, endpoints, notifications,
    replies, TCBs, and per-core idle TCBs/SCs), and the spec's idle-SC anchor `fl4Ptr idleScPtr`,
    with their allocation sizes (frozen S3 gen 40, Architect 10:07Z ruling 1). -/
def JointObjectA (Z : XSetsA) (H : Heap) (p : U64) (bytes : Nat) : Prop :=
  (bytes = 4096 ∧ (p ∈ Z.Pp ∨ p ∈ Z.S1 ∨ p ∈ Z.T2 ∨ p ∈ Z.V ∨ p = fl4Ptr Fl4SpecA64.idleScPtr)) ∨
  (bytes = 8192 ∧ (p ∈ Z.X ∨ p ∈ Z.Y)) ∨
  (∃ kind, Z.th p = some kind ∧ bytes = kind.size) ∨
  (∃ k, H p = some k ∧ bytes = 2 ^ k.bits)

/-- Every SC in `H.scs` (which equals `Z.C` in `JEntA`) is a `JointObjectA` at size `2 ^ H.scBits c`. -/
theorem JointObjectA.of_sc {Z : XSetsA} {H : Heap} {c : U64} (hc : c ∈ H.scs) :
    JointObjectA Z H c (2 ^ H.scBits c) := by
  obtain ⟨z, hz⟩ := hc
  refine Or.inr (Or.inr (Or.inr ⟨.sc z, hz, ?_⟩))
  simp [Heap.scBits, hz, HKind.bits]

/-- Each retained object is covered by a key cap at its base, or its allocation is off all untyped regions. -/
def ObjNamedA (Z : XSetsA) (H : Heap) (OS : Set U64) (s : S) : Prop :=
  ∀ p bytes, JointObjectA Z H p bytes →
    (∃ y ∈ OS, RngKeyA (capA st s y) ∧ baseA (capA st s y) = p.val ∧ p.val + bytes ≤ topA (capA st s y) + 1) ∨
    ∀ u ∈ OS, ∀ q b i d, capA st s u = .Untyped q b i d →
      p.val + bytes ≤ q.val ∨ q.val + 2 ^ b.val ≤ p.val

/-- Preserving all slot caps preserves the ownership witnesses. -/
theorem ObjNamedA.keep {Z : XSetsA} {H : Heap} {OS : Set U64} {s s' : S}
    (h : ObjNamedA (st := st) Z H OS s) (hk : OSKeep st OS s s') : ObjNamedA (st := st) Z H OS s' := by
  intro p bytes hp
  rcases h p bytes hp with ⟨y, hy, hkey, hp, hb⟩ | hoff
  · exact Or.inl ⟨y, hy, by rw [hk.capA hy]; exact hkey, by rw [hk.capA hy]; exact hp,
      by rw [hk.capA hy]; exact hb⟩
  · exact Or.inr fun u hu q b i d hc => hoff u hu q b i d ((hk.capA hu).symm.trans hc)

/-- **The entry-level relation `SysInvA ∧ JAtZAX`** (module docstring). -/
structure JEntA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop where
  sys : SysInvA st H Z.Cs OS U Ac Pp Tb Lv ia ie s
  j : JAtZAX (L := L) AR Z s a σ m
  tcbs : H.tcbs = Z.T
  /-- (gen 3, ruling 09:59Z item 1) The P1 heap's SCs are the relation's (x86 `JAtZB.zH`'s SC half). -/
  scs : H.scs = Z.C
  /-- (gen 3, `SchedRestA`) The relation's queue ghosts are A64 P1's queue lists (`SchedQueuesInv`: FL4's ready /
  release queue words hold `Z.Q` / `Z.R`; x86 `SchedCore.ready` / `release`, inside x86's relation). -/
  sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s Z.Q Z.R
  /-- (gen 7, ruling 12:26Z item 1) The slot apartness facts (`SlotApA`; x86: inside `JAtZ` / `TopPlaced`). -/
  ap : SlotApA Z H OS (L.ksb s)
  /-- (gen 13, ruling 15:58Z item 1) The relation's ASID pools are A64 P1's (`VsTy`'s `Pp`). -/
  pp : Z.Pp = Pp
  /-- (gen 13) The relation's Stage-1 tables are among A64 P1's tables (`VsTy`'s `Tb`; VS gen 2 Q2). -/
  s1 : Z.S1 ⊆ Tb
  /-- (gen 13) A64 P1's `HeapKsOff` (S1a fact 1): heap objects off the kernel-state block, `other` ones possibly in
  its two static regions (x86 `JKern.hks` / `hksIn`). -/
  ko : HeapKsOff H (L.ksb s)
  /-- (gen 13) The pools' and Stage-1 tables' pages lie inside `other` objects of `H` (`PtHA`). -/
  ptH : PtHA H (Z.Pp ∪ Z.S1)
  /-- The ASID table is injective on its occupied entries (`SpecVsA.tabInj`). -/
  tabInj : ∀ i j p, σ.archState.armAsidTable i = some p → σ.archState.armAsidTable j = some p → i = j
  /-- The live pools' words have P1's `PoolOff` placement. -/
  poolOff : PoolOff st H Z.Cs OS s
  /-- The retained joint objects are named or off untyped memory. -/
  objNamed : ObjNamedA (st := st) Z H OS s
  /-- The VSpace footprint misses the VCPU words (`VrOK.vc` on this relation's pages). -/
  vsVc : ∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → ¬ VcW Z.V b

/-- Childlessness excludes overlapping key-cap ranges, including a root whose base precedes the untyped frame. -/
theorem keyDisjoint_of_childlessA {T Ω Sg OS : Set U64} {G : MdbGhostA} {s : S}
    (hO : OSOK T Ω Sg OS) (hTr : TreeA st OS G.chains G.par s) (hRev : UtRev st OS s)
    {u q b i : U64} {d : Bool} (hu : u ∈ OS) (hc : capA st s u = .Untyped q b i d)
    (he : cdt.ensure_no_children st s u = ok (core.result.Result.Ok ()))
    {y : U64} (hy : y ∈ OS) (hk : RngKeyA (capA st s y)) :
    DisjRA (capA st s y) q.val (q.val + 2 ^ b.val) := by
  have huy : y ≠ u := fun e => by
    have h := hk.2.1
    rw [e, hc] at h
    cases h
  have hut : isUtA (capA st s u) = true := by rw [hc]; rfl
  have hnd := cdt.ensure_no_children.noDesc hO hTr hu hc (hRev u hu hut) he
  have hdisj : DisjA (capA st s y) (capA st s u) := by
    by_contra hn
    rcases hTr.ut.drange u hu q b i d hc y hy huy hk.1 hn with hd | hd
    · exact hnd y hd
    · have bad := hTr.ut.anc y u hd hut
      rw [hk.2.1] at bad
      cases bad
  have hreg := hTr.ut.reg u hu (by rw [hc]; exact physA_ut _ _ _ _)
  rw [hc] at hreg
  obtain ⟨hbase, htop, _⟩ := ut_rangeA (capA_ut_b hc) hreg
  have hpos : 1 ≤ 2 ^ b.val := Nat.one_le_two_pow
  rcases hdisj with h | h
  · exact Or.inl (by rw [hc, hbase] at h; exact h)
  · exact Or.inr (by rw [hc, htop] at h; omega)

/-- All retained object allocations miss the region of a childless untyped cap. -/
theorem ObjNamedA.disjoint_of_childless {T Ω Sg OS : Set U64} {G : MdbGhostA} {Z : XSetsA} {H : Heap} {s : S}
    (hN : ObjNamedA (st := st) Z H OS s) (hO : OSOK T Ω Sg OS) (hTr : TreeA st OS G.chains G.par s)
    (hRev : UtRev st OS s) {u q b i : U64} {d : Bool} (hu : u ∈ OS) (hc : capA st s u = .Untyped q b i d)
    (he : cdt.ensure_no_children st s u = ok (core.result.Result.Ok ()))
    {p : U64} {bytes : Nat} (hp : JointObjectA Z H p bytes) :
    p.val + bytes ≤ q.val ∨ q.val + 2 ^ b.val ≤ p.val := by
  rcases hN p bytes hp with ⟨y, hy, hk, hbase, htop⟩ | h
  · rcases keyDisjoint_of_childlessA hO hTr hRev hu hc he hy hk with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (hbase ▸ h)
  · exact h u hu q b i d hc

/-- MakePool preserves ownership for the retained objects and names the newly allocated pool. -/
theorem ObjNamedA.of_makePool {Z : XSetsA} {H H' : Heap} {OS : Set U64} {s s' : S}
    {x v frame sb fi bank base : U64} (hN : ObjNamedA (st := st) Z H OS s)
    (hx : capA st s x = .Untyped frame sb fi false) (hv : capA st s v = .Null)
    (hP : PoolPost st H OS s s' x v frame sb bank base) (hFit : frame.val + 4096 ≤ 2 ^ 64)
    (hH' : ∀ p k, H' p = some k → (p = frame ∧ k.bits = 12) ∨ H p = some k)
    (hUt : ∀ u ∈ OffR frame.val (frame.val + 2 ^ sb.val) OS, ∀ p b i d,
      capA st s' u = .Untyped p b i d → ∃ i', capA st s u = .Untyped p b i' d) :
    ObjNamedA (st := st) { Z with Pp := insert frame Z.Pp } H' (OffR frame.val (frame.val + 2 ^ sb.val) OS) s' := by
  intro p bytes hpt
  have hObj : JointObjectA Z H p bytes ∨ (p = frame ∧ bytes = 4096) := by
    rcases hpt with ⟨rfl, hp | hp⟩ | hp | hp | ⟨k, hk, rfl⟩
    · rcases (Set.mem_insert_iff.mp hp) with rfl | hp
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (Or.inl ⟨rfl, Or.inl hp⟩)
    · exact Or.inl (Or.inl ⟨rfl, Or.inr hp⟩)
    · exact Or.inl (Or.inr (Or.inl hp))
    · exact Or.inl (Or.inr (Or.inr (Or.inl hp)))
    · rcases hH' p k hk with ⟨rfl, hb⟩ | hk'
      · exact Or.inr ⟨rfl, by rw [hb]; rfl⟩
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨k, hk', rfl⟩)))
  rcases hObj with hOld | ⟨rfl, rfl⟩
  swap
  · refine Or.inl ⟨v, hP.vR, ?_⟩
    rw [hP.capV]
    refine ⟨RngKeyA.ap _ _, ?_, ?_⟩
    · unfold baseA; rw [ptrA_ap]
    · have hb : fl4_abi.consts.bits.ASID_POOL.val = 12 := by simp [fl4_abi.consts.bits.ASID_POOL]
      have hm := mskA_val (b := fl4_abi.consts.bits.ASID_POOL) (by omega)
      rw [hb] at hm
      unfold topA
      rw [ptrA_ap, sizeA_ap, wa_val, hm]
      norm_num
      rw [Nat.mod_eq_of_lt (by omega)]
  rcases hN p bytes hOld with ⟨y, hy, hk, hb, ht⟩ | h
  · have hyx : y ≠ x := fun e => by have bad := hk.2.1; rw [e, hx] at bad; cases bad
    have hyv : y ≠ v := fun e => by rw [e, hv] at hk; exact RngKeyA.not_null hk
    obtain ⟨hy', hcap⟩ := hP.kept y hy hyx hyv (fun e => RngKeyA.not_null (e ▸ hk))
    exact Or.inl ⟨y, hy', hcap.symm ▸ hk, hcap.symm ▸ hb, hcap.symm ▸ ht⟩
  · apply Or.inr
    intro u hu q b i d hc
    obtain ⟨i', hc'⟩ := hUt u hu q b i d hc
    exact h u hu.1 q b i' d hc'

/-- By `VsRelA.table`, a live pool appears at only one high index in the concrete ASID table. -/
theorem JEntA.poolTable_injA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) {i j p : U64}
    (hi : i.val < 128) (hj : j.val < 128) (hp : p ≠ 0#u64)
    (ei : L.mem s (atAF (L.ksb s) i) = p) (ej : L.mem s (atAF (L.ksb s) j) = p) : i = j := by
  have ti := E.j.1.vs.table i hi
  have tj := E.j.1.vs.table j hj
  rw [ei, optPtrA, if_neg hp] at ti
  rw [ej, optPtrA, if_neg hp] at tj
  have e := congrArg BitVec.toNat (E.tabInj _ _ _ ti tj)
  simp only [BitVec.toNat_ofNat] at e
  change i.val % 128 = j.val % 128 at e
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e
  exact UScalar.eq_of_val_eq e

/-- A step keeping the state-block base and ASID table carries P1's pool placement. -/
theorem poolOff_keepTableA {Z : XSetsA} {H : Heap} {OS : Set U64} {s s' : S}
    (P : PoolOff st H Z.Cs OS s) (hk : L.ksb s' = L.ksb s)
    (h : ∀ i, L.mem s' (core.num.U64.wrapping_add (L.ksb s) (AtOff i)) =
      L.mem s (core.num.U64.wrapping_add (L.ksb s) (AtOff i))) :
    PoolOff st H Z.Cs OS s' := by
  intro i
  have hi := P i
  rw [vspace.asid_table.eq] at hi ⊢
  rw [hk, h i]
  refine (WP.spec_ok _).2 fun hne asid => ?_
  have w := (WP.spec_ok _).1 hi hne asid
  exact ⟨w.al, w.om, w.sg, w.os, RegionOffNodes.ksb hk w.ks⟩

/-! ## Bridges from `BXI` -/

section bxi
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z0 : U64 → Nat} {s : S}

theorem bxi_cpuCs (h : BXI st T Cs Ω H Sg Rp Scs Nt Z0 Ac s) : L.cpu s ∈ Cs := by
  obtain ⟨⟨Q, R, hq⟩, -⟩ := h; exact hq.cur

theorem bxi_curT (h : BXI st T Cs Ω H Sg Rp Scs Nt Z0 Ac s) :
    L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) ∈ T := by
  obtain ⟨⟨Q, R, hq⟩, -⟩ := h; exact hq.curT

theorem bxi_idleT (h : BXI st T Cs Ω H Sg Rp Scs Nt Z0 Ac s) :
    L.mem s (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD) ∈ T := by
  obtain ⟨⟨Q, R, hq⟩, -⟩ := h; exact hq.idleT

theorem bxi_nodes (h : BXI st T Cs Ω H Sg Rp Scs Nt Z0 Ac s) :
    ∀ c ∈ Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (L.nodeAt s c o) := by
  obtain ⟨⟨Q, R, hq⟩, -⟩ := h
  exact fun c hc o h1 h2 => nodeAt_aligned (hq.nodes c hc) h1 h2

end bxi

/-! ## Bridges from `EntryInvA` and `SysL` -/

section ent
variable {H : Heap} {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S}

theorem ent_ksFit (h : Fl4ProofsA64.P2.S1b.EntryInvA st H Cs OS U Ac Pp Tb Lv s) :
    (L.ksb s).val + ksSizeA ≤ 2 ^ 64 := h.ksw

/-- A64 P1's MDB tree at `OS` (`SysL`'s `MdbST`). -/
theorem sysl_tree (h : SysL st H Cs OS ia ie s) : ∃ G par, TreeA st OS G par s := by
  obtain ⟨G, par, lk, -, -, -, -, tr, ut⟩ := h.sys.stz.1.1
  exact ⟨G, par, ⟨lk, tr, ut⟩⟩

/-- **`CdtRelA.tree` from A64 P1's tree** (module docstring). -/
theorem cdtTree_of {th : TypedHeapA} {G : List (List U64)} {par : U64 → Option U64} (h : TreeA st OS G par s)
    (hs : ∀ a, IsSlotA th a → a ∈ OS) (hn : ∀ x ∈ OS, ¬ IsSlotA th x → capA st s x = .Null) :
    TreeA st {a | IsSlotA th a} G par s :=
  h.sub (fun a ha => hs a ha) fun x hx hn' => hn x hx hn'

end ent

/-- **`PlaceA` from `HeapOK`** (module docstring): every object of `th` but an IRQ-node slot is an object of `H` of
the same size and apart from the kernel-state block (S1b's `PlaceA.ks` gives it for an object of `H` that is not
`other`), and the IRQ-node slots are one-slot CNodes of `th` (gen 3: `PlaceA.ks` relaxed, `PlaceA.irq`; their
alignment, fit and apartness come from the block's); (S3 gen 18) no object of `th` is at 0 (`hnz`, `PlaceA.nz`). -/
theorem place_of {th : TypedHeapA} {H : Heap} {kb : U64} (hH : HeapOK H)
    (hth : ∀ p k, th p = some k → ¬ IrqNodeA kb p → ∃ hk, H p = some hk ∧ k.size = 2 ^ hk.bits)
    (hks : ∀ p k, th p = some k → ¬ IrqNodeA kb p → p.val + k.size ≤ kb.val ∨ kb.val + ksSizeA ≤ p.val)
    (hirq : ∀ i : U64, i.val < 5376 → th (irqSlotA kb i) = some (.cnode 0))
    (hkb : kb.val % 32 = 0) (hkf : kb.val + ksSizeA ≤ 2 ^ 64) (hnz : ∀ p k, th p = some k → p ≠ 0#u64) :
    PlaceA th kb := by
  have hI : ∀ p k, th p = some k → IrqNodeA kb p → k.size = 32 ∧ ∃ i : U64, i.val < 5376 ∧
      p.val = kb.val + 43232 + 32 * i.val := by
    rintro p k hp ⟨i, hi, rfl⟩
    rw [hirq i hi] at hp
    cases hp
    exact ⟨rfl, i, hi, irqSlotA_val hkf hi⟩
  have hf : ksSizeA = 788736 := rfl
  refine ⟨fun p k hp => ?_, fun p k hp => ?_, fun p q kp kq hp hq hne => ?_, hks, hirq, hnz⟩
  · by_cases hn : IrqNodeA kb p
    · obtain ⟨e, i, hi, hv⟩ := hI p k hp hn
      rw [e, hv]; omega
    · obtain ⟨hk, e, hs⟩ := hth p k hp hn
      rw [hs]; exact hH.align p hk e
  · by_cases hn : IrqNodeA kb p
    · obtain ⟨e, i, hi, hv⟩ := hI p k hp hn
      rw [e, hv]; omega
    · obtain ⟨hk, e, hs⟩ := hth p k hp hn
      rw [hs]; exact hH.fits p hk e
  · have hv : p.val ≠ q.val := fun e => hne (UScalar.eq_of_val_eq e)
    by_cases hnp : IrqNodeA kb p <;> by_cases hnq : IrqNodeA kb q
    · obtain ⟨e, i, hi, h1⟩ := hI p kp hp hnp
      obtain ⟨e', j, hj, h2⟩ := hI q kq hq hnq
      rw [e, e']; omega
    · obtain ⟨e, i, hi, h1⟩ := hI p kp hp hnp
      have := hks q kq hq hnq
      rw [e]; omega
    · obtain ⟨e', j, hj, h2⟩ := hI q kq hq hnq
      have := hks p kp hp hnp
      rw [e']; omega
    · obtain ⟨hk, e, hs⟩ := hth p kp hp hnp
      obtain ⟨hk', e', hs'⟩ := hth q kq hq hnq
      rw [hs, hs']; exact hH.disj p hk q hk' e e' hne

/-- S1b's `PlaceA.ks` for an object of `th` whose `H` object is not `other`. -/
theorem ks_of_s1b {H : Heap} {OS U Pp : Set U64} {s : S}
    (hP : Fl4ProofsA64.P2.S1b.PlaceA st H OS U Pp s) {p : U64} {k : ObjKindA} {hk : HKind}
    (e : H p = some hk) (hs : k.size = 2 ^ hk.bits) (ho : ∀ z, hk ≠ .other z) :
    p.val + k.size ≤ (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ p.val := by
  rw [hs]; exact hP.ks p hk e ho

/-! ## (gen 13) The VSpace leaves' placement hypotheses from `JEntA` -/

/-- **A page inside an `other` object is off the ASID table** (`HeapKsOff`: an `other` object inside the block is in
the globals or inside the 1 KiB table, too small for a 4 KiB page): no entry of the page is an `AsW` word. -/
theorem ptHA_not_asW {H : Heap} {kb : U64} {P : Set U64} (hH : HeapOK H) (hK : HeapKsOff H kb)
    (hw : kb.val + 788736 ≤ 2 ^ 64) (hP : PtHA H P) {p : U64} (hp : p ∈ P) {i : U64} (hi : i.val < 512) :
    ¬ AsW kb (peAF p i) := by
  obtain ⟨q, z, hq, h1, h2⟩ := hP p hp
  have hf := hH.fits q _ hq
  simp only [HKind.bits] at hf
  have hpv := peAF_valA (p := p) (by omega) hi
  rintro ⟨o, o1, o2, -, e⟩
  have : (peAF p i).val = kb.val + o.val := by
    rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  rcases hK.2 q z hq with h | h | h | h <;> omega

/-- **The kernel-state block is aligned** (`JAtZA.place`: the first IRQ-node slot is a 32-byte CNode at
`ksb + 43232`). -/
theorem JAtZA.ksbAl {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} (J : JAtZA (L := L) AR Z s a σ m) : (L.ksb s).val % 32 = 0 := by
  have h0 : (0#u64 : U64).val < 5376 := by simp
  have h1 := J.place.align _ _ (J.place.irq 0#u64 h0)
  rw [irqSlotA_val J.ksFit h0, show ObjKindA.size (.cnode 0) = 32 from rfl,
    show (0#u64 : U64).val = 0 from rfl] at h1
  omega

/-- **The VS leaves' `hK` / `hT` (and so `hA`) from `JEntA`** (gen 13, ruling 15:58Z item 1): the block is aligned,
and no entry of a Stage-1 table of `Z.S1` (nor of a pool of `Z.Pp`) is an ASID-table word. These are exactly the
hypotheses `hK`, `hT` of `unmap_pageA` / `unmap_page_tableA` and `hA`, `hK` of `write_storePteA` /
`write_clearPteA` at `Tb := Z.S1`. -/
theorem JEntA.vsLeafA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) :
    Aligned (L.ksb s) ∧ (∀ p ∈ Z.S1, ∀ i : U64, i.val < 512 → ¬ AsW (L.ksb s) (peAF p i)) ∧
      (∀ p ∈ Z.Pp, ∀ i : U64, i.val < 512 → ¬ AsW (L.ksb s) (peAF p i)) := by
  have h32 := J.j.1.ksbAl
  refine ⟨show (L.ksb s).val % 8 = 0 by omega, fun p hp i hi => ?_, fun p hp i hi => ?_⟩
  · exact ptHA_not_asW J.sys.ent.heap J.ko J.sys.ent.ksw J.ptH (Or.inr hp) hi
  · exact ptHA_not_asW J.sys.ent.heap J.ko J.sys.ent.ksw J.ptH (Or.inl hp) hi

/-! ## The entry-level frame -/

/-- (gen 3) **The relation's SCs are aligned**: they are `H`'s (`JEntA.scs`), whose SCs are at least 128 bytes
(`HeapOK.scmin`) and aligned to their size. -/
theorem JEntA.scAl {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) : ∀ c ∈ Z.C, Aligned c := by
  intro c hc
  rw [← J.scs] at hc
  obtain ⟨z, hz⟩ := hc
  have h1 := J.sys.ent.heap.align c _ hz
  have h2 := J.sys.ent.heap.scmin c z hz
  simp only [HKind.bits] at h1
  have : 8 ∣ 2 ^ z := ⟨2 ^ (z - 3), by rw [show z = 3 + (z - 3) by omega, pow_add]; simp⟩
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans this (Nat.dvd_of_mod_eq_zero h1))

/-- **`JEntA`'s relation across a P1 step writing off the footprint** (module docstring), the nodes' alignment from
`BXI`, the SCs' from `JEntA.scs` (gen 3: the SC hypothesis is gone). -/
theorem JEntA.writesIn {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {s s' : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) {W : U64 → Prop} (hw : WritesIn st s s' W)
    (hW : ∀ b, W b → ¬ FootA (L := L) Z s b) (hV : ∀ v ∈ Z.V, Aligned v) :
    JAtZAX (L := L) AR Z s' a σ m :=
  J.j.of_writesIn hw hW (FootA.aligned J.j.1 (bxi_nodes J.sys.ent.bxi) J.scAl hV)

end

end

end Fl4ProofsA64.P3
