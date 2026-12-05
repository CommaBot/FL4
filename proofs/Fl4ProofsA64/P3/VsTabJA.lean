/-
P3 (aarch64, A64-P3 S3 gen 21–22): **the `JAtZAX` steps of the Stage-1 maps** — the restart with the in-place cap
write, and the descriptor write — that `P3/VsMapA` (`pt_map_refinesGA`) and `P3/VsMapPageA` (`page_map_refinesGA`)
carry to the `JAtZAX` lifts `pt_map_jA` / `page_map_jA` (`P3/VsMapJA`). The x86 counterparts are
`XTopJointVsMap`'s `JAtZ.vsStepJ` and the restart / cap-write steps of `P3/VsPtMapRel` / `P3/VsFrameMapRel`.

Gen 21 (moved here from `P3/VsMapJA` at gen 22, unchanged, so that the map proofs can use them):
* **`TabOffA Z m s p`** (decode-site hypothesis, ruling (b)): the 512 words of the table `p` are no word of the
  relation's footprint outside the Stage-1 tables (`FootA` at `{Z with S1 := ∅}`), and the spec name `specPtr p` is
  no related object's name outside the Stage-1 tables (`RelPA` at the same ghosts).
* **`ExtVsRelA.of_tabWriteA`**, **`JAtZAX.of_tabWriteA`**: the Stage-2 relation and `JAtZAX` across a write of one
  word of such a table, at new Stage-1 ghosts `S1'` / `Lv'` (new members neither Stage-2 pages nor windows: ruling
  (c), taken on the lift).

Gen 22 (ruling 20:56Z items 1–2):
* `FootA.of_ksA` (the footprint reads the state only through `ksb` / `cpu`), `FootA.s1_monoA`, `TabOffA.of_ksA`,
  `JAtZAX.of_arA` (the arch state enters only through `XTopAtA.ar`), `revA_wr2A` (an in-place cap write keeps every
  slot's revocable bit), `tree_tabWriteA` (a write off the `OS` slots keeps A64 P1's MDB tree), `storePte_eqA`
  (`store_pte`'s outcome is `ptSetA`).
* **`restart_setcapJA`** (x86 `restart_rel` then the cap write of `VsFrameMapRel`): gen 20's `restart_setcapA` with,
  in addition, the cpu kept, the cap write's `WritesIn`, and — given the call-site MDB tree at `OS` and the null
  non-relation slots (`hT` / `hnul`, as `decode_copy_relA`), the old cap non-null, the new cap non-null, `UA`-alike to
  the old one (A64 P1's `TreeA.set_cap`) and `CapObjOkA` — `JAtZAX` at `(s2, σ2)` (`JAtZAX.of_slotWrites`,
  `CdtRelA.mkA`, `cdtTree_of`) and the tree at `OS`.
* **`JAtZAX.of_pteWriteA`**: `JAtZAX` across the descriptor write (`p ∈ S1`, `TabOffA`), the spec side `ptSetA` then
  a machine-state change (`MsA`), at new ghosts `S1'` / `Lv'` given `VsRelA` there (`JAtZAX.of_tabWriteA` and
  `ExtVsRelA.of_tabWriteA`; `p ∉ S2PgE` from `ExtVsRelA.pgd`).
* **`MapJA`** (the lift's obligation in the maps' generalized posts) and **`map_finJA`**: from `restart_setcapJA`'s
  `JAtZAX` and tree, the descriptor write gives `JAtZAX` and the tree after it (`TabOffA` read at the entry state).

Gen 23 (ruling 21:26Z item 1): `FootA.monoA` (the footprint grows with the object sets; `FootA.s1_monoA` now its
corollary, statement unchanged), **`TabOffA.liftA`** (`TabOffA` at new Stage-1 ghosts `S1'` / `Lv'` and a state with
the same `ksb` / `cpu`). **Changed statements (forced, strengthened):** `MapJA`'s conclusion and `map_finJA`'s add
`L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s` (the post state's kernel-state base and core are the entry's), which
`P3/TabNewA`'s `pt_map_jTA` needs to carry `TabOffA` to the post state; `PtMapPostGA` / `PgMapRelGA` (gen 22) inherit
it; the statements of `pt_map_refinesA`, `page_map_refinesA`, `pt_map_jA`, `page_map_jA` are unchanged.

Gen 24 (ruling 21:50Z item 2): **`JAtZAX.of_sameS1A`**, the core of `JAtZAX.of_tabWriteA` (`SameA` / `SpecSameA` at
`{Z with S1 := ∅}` in place of the one-word write; `JAtZAX.of_tabWriteA` now builds them and applies it, statement
unchanged), shared with `P3/FinVsJA`'s Stage-1 unmap lift.

Gen 25 (ruling 22:14Z item 1): **`extZA Z`** (every VSpace table / root / window set emptied), `FootA.extMonoA`,
`RelPA.extMonoA`, **`JAtZAX.of_sameXA`** (`SameA` at `extZA Z`, the spec's globals and `RelPA (extZA Z)` objects kept,
every VCPU an old one and every Stage-2 root / window a member of `Z.X` / `Z.Y`): the core shared by
`JAtZAX.of_sameS1A` (now its corollary, statement unchanged) and `P3/FinVsXA`'s Ext unmap lift. `FootA.monoA` moved
above it (unchanged).

Gen 30 (ruling 01:13Z item 1): **`SlotFrA OS sl c s s'`** (the slot frame of a map: the invoked slot holds `c`,
every `OS` slot keeps its MDB links and, other than `sl`, its cap), `SlotFrA.keepL` / `.keepR`, `slotFr_wr2A`,
`osKeep_tabWriteA` (`tree_tabWriteA` now its corollary, statement unchanged), **`frMapA`** (a frame cap with new
mapping data). **Changed statements (forced):** `restart_setcapJA` adds `SlotFrA OS (cslotAddrA cte) c s s2`;
`MapJA` takes `sl c` and adds `SlotFrA OS sl c s s'`; `map_finJA` takes `F2 : SlotFrA OS sl c s s2`, `sl ∈ OS` and
adds `SlotFrA OS sl c s s3`. `MapJA` stays decoupled from `CarryA`.

Decode-site hypothesis: `TabOffA` (gen 21). No named premise.
-/
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P3.VsUnmapA
import Fl4ProofsA64.P3.VsUniqShrinkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-! ## The table's words and name -/

/-- **A table off the non-Stage-1 footprint** (decode-site hypothesis, module docstring). -/
structure TabOffA (Z : XSetsA) (m : Fl4SpecA64.McState) (s : S) (p : U64) : Prop where
  mem : ∀ i : U64, i.val < 512 → ¬ FootA (L := L) { Z with S1 := ∅ } s (peAF p i)
  obj : ∀ q, RelPA { Z with S1 := ∅ } m q → q ≠ specPtr p

/-! ## The Stage-2 relation across a table write -/

/-- **`ExtVsRelA` across a write into a table outside the Stage-2 pages** (module docstring). -/
theorem ExtVsRelA.of_tabWriteA {Pp Tb Tb' X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem mem' : U64 → U64}
    {σ σ' : Fl4SpecA64.State Unit} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ)
    (hm : ∀ b, ExtFootE X Y T2 b → mem' b = mem b) {p : U64} (hp : p ∉ S2PgE X T2) (hpP : p ∉ Pp)
    (ht : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hk : ∀ q, q ≠ specPtr p → σ'.kheap q = σ.kheap q)
    (hT : ∀ q ∈ Tb', q ∈ Tb ∨ (q ∉ S2PgE X T2 ∧ q ∉ Y)) : ExtVsRelA Pp Tb' X Y T2 Sh2 mem' σ' := by
  have E1 := (E.of_mem hm).of_spec ht fun q hq => hk _ fun e => by
    rw [specPtr_inj e] at hq
    rcases hq with h | h | h
    · exact hpP h
    · exact hp (Or.inr ⟨p, h, Or.inl rfl⟩)
    · exact hp (Or.inl h)
  refine { E1 with pgd := fun q hq => ⟨fun hv => ?_, (E.pgd q hq).2⟩, ypg := fun y hy hv => ?_ }
  · rcases hv with h | h | h
    · exact (E.pgd q hq).1 (Or.inl h)
    · rcases hT q h with h' | ⟨h', -⟩
      · exact (E.pgd q hq).1 (Or.inr (Or.inl h'))
      · exact h' hq
    · exact (E.pgd q hq).1 (Or.inr (Or.inr h))
  · rcases hv with h | h | h
    · exact E.ypg y hy (Or.inl h)
    · rcases hT y h with h' | ⟨-, h'⟩
      · exact E.ypg y hy (Or.inr (Or.inl h'))
      · exact h' hy
    · exact E.ypg y hy (Or.inr (Or.inr h))

/-! ## `JAtZAX` across a table write -/

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s s' : S} {a : A} {σ σ' : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

/-- (gen 23) **The footprint grows with the object sets** (the typed heap and the cores fixed). -/
theorem FootA.monoA {Z Z' : XSetsA} {s : S} {w : U64} (hth : Z'.th = Z.th) (hCs : Z'.Cs = Z.Cs)
    (hT : Z.T ⊆ Z'.T) (hC : Z.C ⊆ Z'.C) (hV : Z.V ⊆ Z'.V) (hPp : Z.Pp ⊆ Z'.Pp) (hS1 : Z.S1 ⊆ Z'.S1)
    (hY : Z.Y ⊆ Z'.Y) (hX : Z.X ⊆ Z'.X) (hT2 : Z.T2 ⊆ Z'.T2) (h : FootA (L := L) Z s w) :
    FootA (L := L) Z' s w := by
  cases h with
  | slot y w hy hw => exact .slot y w (by rw [hth]; exact hy) hw
  | nslot w h =>
    refine .nslot w ?_
    cases h with
    | node c w hc hw => exact .node c w (by rw [hCs]; exact hc) hw
    | cur w hw => exact .cur w hw
    | tcb t w ht hw => exact .tcb t w (hT ht) hw
    | sc c hc => exact .sc c (hC hc)
    | vcpu v w hv hw => exact .vcpu v w (hV hv) hw
    | irq i hi => exact .irq i hi
    | cur2 w hw => exact .cur2 w hw
    | glob w hw => exact .glob w hw
    | tcb2 t w ht hw => exact .tcb2 t w (hT ht) hw
    | sc2 c hc => exact .sc2 c (hC hc)
    | vs w hw =>
      refine .vs w ?_
      cases hw with
      | asid hi h => exact .asid hi h
      | pool p lo hp h => exact .pool p lo (hPp hp) h
      | pt p i hp h => exact .pt p i (hS1 hp) h
      | high y i hy h => exact .high y i (hY hy) h
    | ext w hw =>
      refine .ext w ?_
      cases hw with
      | s2lo r i hr hi => exact .s2lo r i (hX hr) hi
      | s2hi r i hr hi => exact .s2hi r i (hX hr) hi
      | s2pt t i ht hi => exact .s2pt t i (hT2 ht) hi
      | wl0 y hy => exact .wl0 y (hY hy)
      | wlo y i hy hi => exact .wlo y i (hY hy) hi

/-- (gen 25) **The relation's sets with every VSpace table / root / window set emptied** (the pools kept): the
footprint and related objects an Ext unmap's write and spec change stay off (`P3/FinVsXA`). -/
abbrev extZA (Z : XSetsA) : XSetsA := { Z with S1 := ∅, X := ∅, Y := ∅, T2 := ∅ }

theorem FootA.extMonoA {Z : XSetsA} {s : S} {w : U64} (h : FootA (L := L) (extZA Z) s w) :
    FootA (L := L) { Z with S1 := ∅ } s w :=
  FootA.monoA (Z := extZA Z) rfl rfl (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ h => absurd h (Set.notMem_empty _)) (fun _ h => absurd h (Set.notMem_empty _))
    (fun _ h => absurd h (Set.notMem_empty _)) h

theorem RelPA.extMonoA {Z : XSetsA} {m : Fl4SpecA64.McState} {p : Fl4SpecA64.ObjRef} (h : RelPA (extZA Z) m p) :
    RelPA { Z with S1 := ∅ } m p := by
  rcases h with h | h | h | h | ⟨_, h, -⟩ | ⟨_, h, -⟩ | h | ⟨_, h, -⟩ | ⟨_, h, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact absurd h (Set.notMem_empty _)
  · exact absurd h (Set.notMem_empty _)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact absurd h (Set.notMem_empty _)
  · exact absurd h (Set.notMem_empty _)

set_option maxHeartbeats 1000000 in
/-- Frame the non-VSpace relation while replacing the VSpace relations. -/
theorem JAtZAX.of_sameVsA (J : JAtZAX (L := L) AR Z s a σ m) {P0 : Set U64}
    (H : SameA (L := L) { extZA Z with Pp := P0 } s s')
    (HG : SpecGlobA σ σ')
    (hcn : ∀ p r, Z.th p = some (.cnode r) → σ'.kheap (specPtr p) = σ.kheap (specPtr p))
    (htc : ∀ p, Z.th p = some .tcb → σ'.kheap (specPtr p) = σ.kheap (specPtr p))
    (ht : ∀ t ∈ Z.T, σ'.kheap (specPtr t) = σ.kheap (specPtr t))
    (hC : ∀ c ∈ Z.C, σ'.kheap (scRenA m c) = σ.kheap (scRenA m c))
    (hV : ∀ v ∈ Z.V, σ'.kheap (specPtr v) = σ.kheap (specPtr v))
    (hcdt : σ'.cdt = σ.cdt) (horig : σ'.isOriginalCap = σ.isOriginalCap)
    (hv : ∀ p x, σ'.kheap p = some (.archObj (.vcpu x)) → σ.kheap p = some (.archObj (.vcpu x)))
    (hx : ∀ p es, σ'.kheap p = some (.archObj (.ext (.stage2Root es))) → ∃ r ∈ Z.X, specPtr r = p)
    (hy : ∀ p l1, σ'.kheap p = some (.archObj (.ext (.highVSpace l1))) → ∃ r ∈ Z.Y, specPtr r = p)
    {S1' : Set U64} {Lv' : U64 → Nat} (hroot : ∀ q ∈ Z.S1, Z.Lv q = 0 → q ∈ S1' ∧ Lv' q = 0)
    (VR : VsRelA Z.Pp S1' Lv' Z.X Z.Y (L.mem s') (L.ksb s') σ')
    (ER : ExtVsRelA Z.Pp S1' Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') σ')
    (VU : VsUniqA Z.th Z.Pp S1' Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') (L.ksb s') σ') :
    JAtZAX (L := L) AR { Z with S1 := S1', Lv := Lv' } s' a σ' m := by
  obtain ⟨J, V, X0, Y0⟩ := J
  have hT : TcbKeepA Z.T σ σ' := TcbKeepA.of_eq ht
  have R0 : SchedRestA (L := L) { extZA Z with Pp := P0 } s σ m :=
    ⟨J.rest.rq, J.rest.rqDom, J.rest.rel, J.rest.consumed, J.rest.repr, J.rest.curDom, J.rest.domTime, J.rest.prio,
      J.rest.scMem, J.rest.refillMax⟩
  have hR := (R0.of_mem H.toN).of_spec hT hC HG
  have S0 := StateRelA.of_mem (Z := { extZA Z with Pp := P0 }) J.st H
  have C0 := CdtRelA.of_mem (Z := { extZA Z with Pp := P0 }) J.cdt H
  have J' : JAtZA (L := L) AR { Z with S1 := S1', Lv := Lv' } s' a σ' m :=
    { st := ⟨fun p r hp => by rw [hcn p r hp]; exact S0.cnode p r hp, fun t' h => by rw [htc t' h]; exact S0.tcb t' h⟩
      cdt := ⟨C0.tree, by rw [hcdt]; exact C0.cdt, by rw [hcdt]; exact C0.cdt_slot, by rw [horig]; exact C0.orig,
        C0.par_slot, C0.prev⟩
      sch := (SchedRelA.of_mem (Z := { extZA Z with Pp := P0 }) J.sch H.toN).of_spec hT hC HG
      ar := J.ar
      place := by rw [H.ksb]; exact J.place
      irq := (IrqRelA.of_mem (Z := { extZA Z with Pp := P0 }) J.irq H.toN).of_spec HG
      rest := ⟨hR.rq, hR.rqDom, hR.rel, hR.consumed, hR.repr, hR.curDom, hR.domTime, hR.prio, hR.scMem,
        hR.refillMax⟩
      thT := J.thT
      csN := J.csN
      idleT := fun c hc => by rw [(H.toN.node hc).2.1]; exact J.idleT c hc
      idleC := fun c hc => by rw [(H.toN.node hc).2.2.2]; exact J.idleC c hc
      curT := fun c hc => by rw [(H.toN.node hc).1]; exact J.curT c hc
      cscC := fun c hc => by rw [(H.toN.node hc).2.2.1]; exact J.cscC c hc
      ksFit := by rw [H.ksb]; exact J.ksFit
      scOffD := J.scOffD
      cv := fun y hy => by rw [H.cap (Or.inl hy)]; exact J.cv y hy
      pml := fun y hy q mp asid e => by
        rw [H.cap (Or.inl hy)] at e
        obtain ⟨hq, hl⟩ := J.pml y hy q mp asid e
        exact hroot q hq hl
      vs := VR
      ext := ER
      vsu := VU }
  refine ⟨J', ?_, ?_, ?_⟩
  · refine ⟨fun v hv' => ?_, fun q x e => V.back q x (hv q x e), fun t h => ?_,
      fun y hy q e => V.cap y hy q (by rw [← H.cap (Or.inl hy)]; exact e)⟩
    · obtain ⟨x, e, h2⟩ := V.obj v hv'
      rw [(H.toN.vcW hv').1, (H.toN.vcW hv').2, hV v hv']
      exact ⟨x, e, h2⟩
    · obtain ⟨x, e, h1, h2⟩ := V.tcb t h
      rw [(H.toN.tcbW h).2.2.2.1, (H.toN.tcbW h).2.2.2.2, ht t h]
      exact ⟨x, e, h1, h2⟩
  · refine ⟨fun r hr => ?_, fun q es e => hx q es e, fun y hy q l mp asid va e => X0.cap y hy q l mp asid va
      (by rw [← H.cap (Or.inl hy)]; exact e)⟩
    obtain ⟨es, e, -⟩ := ER.s2root r hr
    exact ⟨es, e⟩
  · refine ⟨fun r hr => ?_, fun q l1 e => hy q l1 e, fun y hy q mp asid e => Y0.cap y hy q mp asid
      (by rw [← H.cap (Or.inl hy)]; exact e)⟩
    obtain ⟨l1, e, -⟩ := VR.high r hr
    exact ⟨l1, e⟩

/-- (gen 25) **`JAtZAX` across a change that keeps the footprint and related objects outside every VSpace table /
root / window** (`SameA` at `extZA Z`; the spec: the globals, CDT, original-cap map and the objects of `RelPA` at
`extZA Z` kept, every VCPU an old one, every Stage-2 root / window a member of `Z.X` / `Z.Y`), at new Stage-1 ghosts
given `VsRelA` and `ExtVsRelA` there (which give the Stage-2 / window records' `obj`). The core of
`JAtZAX.of_sameS1A` (gen 24, now its corollary) and of `P3/FinVsXA`'s Ext unmap lift. -/
theorem JAtZAX.of_sameXA (J : JAtZAX (L := L) AR Z s a σ m) (H : SameA (L := L) (extZA Z) s s')
    (HG : SpecGlobA σ σ') (hkh : ∀ p, RelPA (extZA Z) m p → σ'.kheap p = σ.kheap p)
    (hcdt : σ'.cdt = σ.cdt) (horig : σ'.isOriginalCap = σ.isOriginalCap)
    (hv : ∀ p x, σ'.kheap p = some (.archObj (.vcpu x)) → σ.kheap p = some (.archObj (.vcpu x)))
    (hx : ∀ p es, σ'.kheap p = some (.archObj (.ext (.stage2Root es))) → ∃ r ∈ Z.X, specPtr r = p)
    (hy : ∀ p l1, σ'.kheap p = some (.archObj (.ext (.highVSpace l1))) → ∃ r ∈ Z.Y, specPtr r = p)
    {S1' : Set U64} {Lv' : U64 → Nat} (hroot : ∀ q ∈ Z.S1, Z.Lv q = 0 → q ∈ S1' ∧ Lv' q = 0)
    (VR : VsRelA Z.Pp S1' Lv' Z.X Z.Y (L.mem s') (L.ksb s') σ')
    (ER : ExtVsRelA Z.Pp S1' Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') σ')
    (VU : VsUniqA Z.th Z.Pp S1' Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') (L.ksb s') σ') :
    JAtZAX (L := L) AR { Z with S1 := S1', Lv := Lv' } s' a σ' m :=
  J.of_sameVsA (P0 := Z.Pp) H HG
    (fun p _ h => hkh _ (Or.inl ⟨p, by rw [h]; exact Option.some_ne_none _, rfl⟩))
    (fun p h => hkh _ (Or.inl ⟨p, by rw [h]; exact Option.some_ne_none _, rfl⟩))
    (fun t h => hkh _ (Or.inr (Or.inl ⟨t, h, rfl⟩)))
    (fun c h => hkh _ (Or.inr (Or.inr (Or.inl ⟨c, h, rfl⟩))))
    (fun v h => hkh _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, h, rfl⟩)))))
    hcdt horig hv hx hy hroot VR ER VU

/-- (gen 24) **`JAtZAX` across a change that keeps the non-Stage-1 footprint and related objects** (`SameA` /
`SpecSameA` at `{Z with S1 := ∅}`), at new Stage-1 ghosts given `VsRelA` and `ExtVsRelA` there: the core of
`JAtZAX.of_tabWriteA` (one table word) and of `P3/FinVsJA`'s `JAtZAX.of_s1ClearA` (a Stage-1 unmap's outcome).
(Gen 25: a corollary of `JAtZAX.of_sameXA`, statement unchanged.) -/
theorem JAtZAX.of_sameS1A (J : JAtZAX (L := L) AR Z s a σ m) (H : SameA (L := L) { Z with S1 := ∅ } s s')
    (HS : SpecSameA { Z with S1 := ∅ } m σ σ') {S1' : Set U64} {Lv' : U64 → Nat}
    (hroot : ∀ q ∈ Z.S1, Z.Lv q = 0 → q ∈ S1' ∧ Lv' q = 0)
    (VR : VsRelA Z.Pp S1' Lv' Z.X Z.Y (L.mem s') (L.ksb s') σ')
    (ER : ExtVsRelA Z.Pp S1' Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') σ')
    (VU : VsUniqA Z.th Z.Pp S1' Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') (L.ksb s') σ') :
    JAtZAX (L := L) AR { Z with S1 := S1', Lv := Lv' } s' a σ' m :=
  J.of_sameXA ⟨H.ksb, H.cpu, fun w hw => H.mem w hw.extMonoA⟩ HS.toSpecGlobA (fun p hp => HS.kh p hp.extMonoA)
    HS.cdt HS.orig (fun p x e => HS.ext p _ e (Or.inl ⟨x, rfl⟩))
    (fun p es e => J.2.2.1.back p es (HS.ext p _ e (Or.inr (Or.inl ⟨es, rfl⟩))))
    (fun p l1 e => J.2.2.2.back p l1 (HS.ext p _ e (Or.inr (Or.inr ⟨l1, rfl⟩)))) hroot VR ER VU

/-! ## `VsUniqA` across the removal of table descriptors -/

theorem S2WordA.foot {X Y T2 : Set U64} {Sh2 : U64 → Nat} {b : U64} (hxal : ∀ r ∈ X, 8192 ∣ r.val)
    (h : S2WordA X T2 Sh2 b) : ExtFootE X Y T2 b := by
  rcases h with ⟨r, i, hr, hi, rfl⟩ | ⟨t, i, ht, -, hi, rfl⟩
  · exact rootFootE hr (hxal r hr) (by have := s2Top1k; omega)
  · exact .s2pt t i ht hi

/-- A write of zero to an aligned address leaves every aligned word equal or not a table descriptor. -/
theorem wrZero_shrinkA {s : S} {a b : U64} (ha : Aligned a) (hb : Aligned b) :
    L.mem (L.wr s a 0#u64) b = L.mem s b ∨ NotTabA (L.mem (L.wr s a 0#u64) b) := by
  rw [L.mem_wr _ _ _ _ ha hb]
  by_cases e : a = b
  · rw [if_pos e]; right; decide
  · rw [if_neg e]; left; rfl

/-- (Stage 5) **`VsUniqA` across a step that only removes table descriptors** (`VsUniqA.of_shrink`), in `JAtZAX` terms. -/
theorem JAtZAX.vsuShrinkA (J : JAtZAX (L := L) AR Z s a σ m) {s' : S} {σ' : Fl4SpecA64.State Unit}
    (hks : L.ksb s' = L.ksb s)
    (hmE : ∀ b, S2EntryA Z.Pp Z.X Z.T2 Z.Sh2 (L.mem s') σ' b → L.mem s' b = L.mem s b ∨ NotTabA (L.mem s' b))
    (hmV : ∀ b, S1EntryA Z.Pp Z.S1 Z.Y (L.mem s') (L.ksb s) b → L.mem s' b = L.mem s b ∨ NotTabA (L.mem s' b))
    (hA : ∀ b, AsidWordsA Z.Pp (L.ksb s) b → L.mem s' b = L.mem s b) (hP : PoolKeepA Z.Pp σ σ')
    (hc : PtClosedA Z.th Z.S1 Z.T2 (L.mem s) (L.mem s')) :
    VsUniqA Z.th Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') (L.ksb s') σ' := by
  rw [hks]; exact J.1.vsu.of_shrink J.1.ext J.1.vs hmE hmV hA hP hc

/-- The ASID-table and pool words are in the footprint off the Stage-1 tables. -/
theorem AsidWordsA.foot {Z : XSetsA} {s : S} {b : U64} (h : AsidWordsA Z.Pp (L.ksb s) b) :
    FootA (L := L) { Z with S1 := ∅ } s b := by
  rcases h with ⟨hi, hh, rfl⟩ | ⟨p, lo, hp, hl, rfl⟩
  · exact .nslot _ (.vs _ (.asid hi hh))
  · exact .nslot _ (.vs _ (.pool p lo hp hl))

/-- **`VsUniqA` across a change of Stage-1 table words (the footprint off them kept) that removes descriptors.** -/
theorem JAtZAX.vsuShrinkS1A (J : JAtZAX (L := L) AR Z s a σ m) {s' : S} {σ' : Fl4SpecA64.State Unit}
    (H : SameA (L := L) { Z with S1 := ∅ } s s') (HS : SpecSameA { Z with S1 := ∅ } m σ σ')
    (hS1 : ∀ q ∈ Z.S1, ∀ i : U64, i.val < 512 →
      L.mem s' (peAF q i) = L.mem s (peAF q i) ∨ NotTabA (L.mem s' (peAF q i))) :
    VsUniqA Z.th Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') (L.ksb s') σ' :=
  J.vsuShrinkA H.ksb (fun b hb => Or.inl (H.mem b (.nslot b (.ext b (hb.word.foot J.1.ext.xal)))))
    (fun b hbE => by
      obtain ⟨tag, sh, t, i, -, ht, -, hi, hb⟩ := hbE
      subst hb
      rcases ht with ht | ⟨y, hy, rfl⟩
      · exact hS1 t ht i hi
      · exact Or.inl (H.mem _ (.nslot _ (.vs _ (.high y i hy hi)))))
    (fun b hb => H.mem b hb.foot) HS.pool (PtClosedA.of_cap fun y hy => Or.inl (H.cap (Or.inl hy)))

/-- **`JAtZAX` across a write of one word of a table off the non-Stage-1 footprint** (module docstring). -/
theorem JAtZAX.of_tabWriteA (J : JAtZAX (L := L) AR Z s a σ m) {p i : U64} (T : TabOffA (L := L) Z m s p)
    (hi : i.val < 512) (hfa : ∀ w, FootA (L := L) { Z with S1 := ∅ } s w → Aligned w)
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hm : ∀ w, Aligned w → w ≠ peAF p i → L.mem s' w = L.mem s w)
    (HG : SpecGlobA σ σ') (hcdt : σ'.cdt = σ.cdt) (horig : σ'.isOriginalCap = σ.isOriginalCap)
    (hk : ∀ q, q ≠ specPtr p → σ'.kheap q = σ.kheap q)
    (hpx : ∀ ko, σ'.kheap (specPtr p) = some ko → ¬ ExtObjA ko)
    {S1' : Set U64} {Lv' : U64 → Nat} (hroot : ∀ q ∈ Z.S1, Z.Lv q = 0 → q ∈ S1' ∧ Lv' q = 0)
    (VR : VsRelA Z.Pp S1' Lv' Z.X Z.Y (L.mem s') (L.ksb s') σ')
    (ER : ExtVsRelA Z.Pp S1' Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') σ')
    (VU : VsUniqA Z.th Z.Pp S1' Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') (L.ksb s') σ') :
    JAtZAX (L := L) AR { Z with S1 := S1', Lv := Lv' } s' a σ' m := by
  have H : SameA (L := L) { Z with S1 := ∅ } s s' :=
    ⟨hks, hcpu, fun w hw => hm w (hfa w hw) fun e => T.mem i hi (e ▸ hw)⟩
  have HS : SpecSameA { Z with S1 := ∅ } m σ σ' :=
    { toSpecGlobA := HG
      kh := fun q hq => hk q (T.obj q hq)
      ext := fun q ko e hx => by
        by_cases hq : q = specPtr p
        · subst hq; exact absurd hx (hpx ko e)
        · rwa [hk q hq] at e
      cdt := hcdt
      orig := horig }
  exact J.of_sameS1A H HS hroot VR ER VU

/-! ## Small frames (gen 22) -/

/-- (gen 25) The outside-the-slots footprint reads the state only through `ksb` and `cpu`. -/
theorem FootNA.of_ksA {Z : XSetsA} {s s' : S} (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s) {w : U64}
    (h : FootNA (L := L) Z s w) : FootNA (L := L) Z s' w := by
  cases h with
  | node c w hc hw => exact .node c w hc (by simpa only [nodeAt_ksb hks] using hw)
  | cur w hw => exact .cur w (by simpa only [nodeAt_ksb hks, hcpu] using hw)
  | tcb t w ht hw => exact .tcb t w ht hw
  | sc c hc => exact .sc c hc
  | vcpu v w hv hw => exact .vcpu v w hv hw
  | irq i hi => rw [← hks]; exact .irq i hi
  | cur2 w hw => exact .cur2 w (by simpa only [nodeAt_ksb hks, hcpu] using hw)
  | glob w hw => exact .glob w (by rw [hks]; exact hw)
  | tcb2 t w ht hw => exact .tcb2 t w ht hw
  | sc2 c hc => exact .sc2 c hc
  | vs w hw => exact .vs w (by rw [hks]; exact hw)
  | ext w hw => exact .ext w hw

/-- The footprint reads the state only through `ksb` and `cpu` (gen 25: through `FootNA.of_ksA`). -/
theorem FootA.of_ksA {Z : XSetsA} {s s' : S} (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s) {w : U64}
    (h : FootA (L := L) Z s w) : FootA (L := L) Z s' w := by
  cases h with
  | slot y w hy hw => exact .slot y w hy hw
  | nslot w h => exact .nslot w (FootNA.of_ksA hks hcpu h)

/-- The footprint without the Stage-1 tables is part of the footprint. -/
theorem FootA.s1_monoA {Z : XSetsA} {s : S} {w : U64} (h : FootA (L := L) { Z with S1 := ∅ } s w) :
    FootA (L := L) Z s w :=
  FootA.monoA (Z := { Z with S1 := ∅ }) rfl rfl (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ h => absurd h (Set.notMem_empty _)) (fun _ h => h) (fun _ h => h) (fun _ h => h) h

theorem TabOffA.of_ksA {Z : XSetsA} {m : Fl4SpecA64.McState} {s s' : S} {p : U64} (T : TabOffA (L := L) Z m s p)
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s) : TabOffA (L := L) Z m s' p :=
  ⟨fun i hi h => T.mem i hi (FootA.of_ksA hks.symm hcpu.symm h), T.obj⟩

/-- (gen 23) **`TabOffA` at new Stage-1 ghosts and a state with the same `ksb` / `cpu`** (it reads neither `S1` nor
`Lv`: both are emptied or unread in `FootA` / `RelPA` at `{Z with S1 := ∅}`). -/
theorem TabOffA.liftA {Z : XSetsA} {m : Fl4SpecA64.McState} {s s' : S} {p : U64} (T : TabOffA (L := L) Z m s p)
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s) (S1' : Set U64) (Lv' : U64 → Nat) :
    TabOffA (L := L) { Z with S1 := S1', Lv := Lv' } m s' p :=
  ⟨fun i hi h => T.mem i hi (FootA.monoA (Z := { Z with S1 := ∅, Lv := Lv' }) rfl rfl (fun _ h => h) (fun _ h => h)
    (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (FootA.of_ksA hks.symm hcpu.symm h)), T.obj⟩

/-- The arch state enters `JAtZAX` only through `XTopAtA.ar`. -/
theorem JAtZAX.of_arA (J : JAtZAX (L := L) AR Z s a σ m) {a' : A} (h : AR a' Z.hw) :
    JAtZAX (L := L) AR Z s a' σ m :=
  ⟨{ J.1 with ar := h }, J.2.1, J.2.2.1, J.2.2.2⟩

/-- An in-place cap write keeps every `OS` slot's revocable bit. -/
theorem revA_wr2A {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) {s : S} {x0 w0 w1 y : U64} (hx0 : x0 ∈ OS)
    (hy : y ∈ OS) : revA (L.mem (L.wr (L.wr s x0 w0) (wa x0 8#u64) w1)) y = revA (L.mem s) y := by
  unfold revA
  by_cases hyx : y = x0
  · subst hyx
    obtain ⟨v8, -, v24⟩ := vals hO hy
    have a0 := hO.al0 hy
    have a8 := hO.al hy (k := 8#u64) (by simp) (by simp)
    have a24 := hO.al hy (k := 24#u64) (by simp) (by simp)
    rw [L.mem_wr_ne a8 a24 (by omega), L.mem_wr_ne a0 a24 (by omega)]
  · obtain ⟨v8, -, -⟩ := vals hO hx0
    obtain ⟨-, -, -, e⟩ := other_keep (st := st) (s := L.wr s x0 w0) (v := w1) hO hx0 hy hyx
      (hO.al hx0 (k := 8#u64) (by simp) (by simp)) ⟨by omega, by omega⟩
    obtain ⟨-, -, -, f⟩ := other_keep (st := st) (s := s) (v := w0) hO hx0 hy hyx (hO.al0 hx0) ⟨by omega, by omega⟩
    rw [e, f]

/-- (gen 30) A write of a word in no `OS` slot keeps every `OS` slot's words. -/
theorem osKeep_tabWriteA {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) {s s' : S} {b : U64} (hb : ¬ InOS OS b)
    (hm : ∀ w, Aligned w → w ≠ b → L.mem s' w = L.mem s w) : OSKeep st OS s s' := fun y hy => by
    obtain ⟨v8, v16, v24⟩ := vals hO hy
    refine ⟨hm _ (hO.al0 hy) ?_, hm _ (hO.al hy (k := 8#u64) (by simp) (by simp)) ?_,
      hm _ (hO.al hy (k := 16#u64) (by simp) (by simp)) ?_, hm _ (hO.al hy (k := 24#u64) (by simp) (by simp)) ?_⟩ <;>
    · intro e; subst e; exact hb ⟨y, hy, by omega, by omega⟩

/-- A write of a word in no `OS` slot keeps A64 P1's MDB tree. -/
theorem tree_tabWriteA {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) {G : List (List U64)} {par : U64 → Option U64}
    {s s' : S} (h : TreeA st OS G par s) {b : U64} (hb : ¬ InOS OS b)
    (hm : ∀ w, Aligned w → w ≠ b → L.mem s' w = L.mem s w) : TreeA st OS G par s' :=
  h.keepO (osKeep_tabWriteA hO hb hm)

/-- `store_pte`'s outcome at a related table is `ptSetA`. -/
theorem storePte_eqA {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {mem : U64 → U64} {ksb : U64}
    {σ σ' : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ) {p i : U64} (hp : p ∈ Tb) (hi : i.val < 512)
    {pte : Fl4SpecA64.PTE}
    (h : Fl4SpecA64.storePte (Z := Unit) (ptTyA (Lv p)) (specPtr (peAF p i)) pte σ = ({((), σ')}, False)) :
    ∃ t', σ' = ptSetA σ (specPtr p) t' := by
  obtain ⟨t, hk, ht, -⟩ := R.pt p hp
  rw [storePte_runA hk ht (R.al_mod hp) hi pte] at h
  have e := congrArg Prod.fst h
  simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, true_and] at e
  exact ⟨_, e.symm⟩

/-- `store_pte`'s outcome at a related table is `ptSetA`, with the new entry. -/
theorem storePte_eq2A {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {mem : U64 → U64} {ksb : U64}
    {σ σ' : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ) {p i : U64} (hp : p ∈ Tb) (hi : i.val < 512)
    {pte : Fl4SpecA64.PTE}
    (h : Fl4SpecA64.storePte (Z := Unit) (ptTyA (Lv p)) (specPtr (peAF p i)) pte σ = ({((), σ')}, False)) :
    ∃ t', σ' = ptSetA σ (specPtr p) t' ∧ Fl4SpecA64.ptApply t' i.bv = pte := by
  obtain ⟨t, hk, ht, -⟩ := R.pt p hp
  rw [storePte_runA hk ht (R.al_mod hp) hi pte] at h
  have e := congrArg Prod.fst h
  simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, true_and] at e
  exact ⟨_, e.symm, by rw [ptApply_updA t hi hi, if_pos rfl]⟩

/-! ## The slot frame of a map (gen 30) -/

/-- (gen 30, ruling 01:13Z item 1) **The slot frame of a map**: the invoked slot `sl` holds `c`, and every `OS` slot
keeps its MDB links and, other than `sl`, its cap. -/
def SlotFrA (OS : Set U64) (sl : U64) (c : capability.Cap) (s0 s1 : S) : Prop :=
  capAtA (L.mem s1) sl = c ∧ ∀ y ∈ OS, (y ≠ sl → capAtA (L.mem s1) y = capAtA (L.mem s0) y) ∧
    L.mem s1 (wa y 16#u64) = L.mem s0 (wa y 16#u64) ∧ L.mem s1 (wa y 24#u64) = L.mem s0 (wa y 24#u64)

/-- A slot frame after a step keeping the `OS` slots. -/
theorem SlotFrA.keepL {OS : Set U64} {sl : U64} {c : capability.Cap} {s0 s1 s2 : S} (hk : OSKeep st OS s0 s1)
    (h : SlotFrA (L := L) OS sl c s1 s2) : SlotFrA (L := L) OS sl c s0 s2 :=
  ⟨h.1, fun y hy => ⟨fun hne => ((h.2 y hy).1 hne).trans (by rw [capAtA_eq, capAtA_eq]; exact hk.capA hy),
    (h.2 y hy).2.1.trans (hk y hy).2.2.1, (h.2 y hy).2.2.trans (hk y hy).2.2.2⟩⟩

/-- A slot frame before a step keeping the `OS` slots. -/
theorem SlotFrA.keepR {OS : Set U64} {sl : U64} {c : capability.Cap} {s0 s1 s2 : S} (hsl : sl ∈ OS)
    (h : SlotFrA (L := L) OS sl c s0 s1) (hk : OSKeep st OS s1 s2) : SlotFrA (L := L) OS sl c s0 s2 :=
  ⟨by rw [capAtA_eq, hk.capA hsl, ← capAtA_eq]; exact h.1, fun y hy =>
    ⟨fun hne => by rw [capAtA_eq, hk.capA hy, ← capAtA_eq]; exact (h.2 y hy).1 hne,
      (hk y hy).2.2.1.trans (h.2 y hy).2.1, (hk y hy).2.2.2.trans (h.2 y hy).2.2⟩⟩

/-- An in-place cap write at `x0`: every other `OS` slot keeps its cap, every `OS` slot its MDB links. -/
theorem slotFr_wr2A {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) {s0 : S} {x0 w0 w1 : U64} (hx0 : x0 ∈ OS)
    {y : U64} (hy : y ∈ OS) :
    (y ≠ x0 → capAtA (L.mem (L.wr (L.wr s0 x0 w0) (wa x0 8#u64) w1)) y = capAtA (L.mem s0) y) ∧
      L.mem (L.wr (L.wr s0 x0 w0) (wa x0 8#u64) w1) (wa y 16#u64) = L.mem s0 (wa y 16#u64) ∧
      L.mem (L.wr (L.wr s0 x0 w0) (wa x0 8#u64) w1) (wa y 24#u64) = L.mem s0 (wa y 24#u64) := by
  refine ⟨fun hne => by rw [capAtA_eq, capAtA_eq]; exact capA_wr2_other hO hx0 hy hne, ?_⟩
  by_cases hyx : y = x0
  · subst hyx
    obtain ⟨v8, v16, v24⟩ := vals hO hy
    have a0 := hO.al0 hy
    have a8 := hO.al hy (k := 8#u64) (by simp) (by simp)
    have a16 := hO.al hy (k := 16#u64) (by simp) (by simp)
    have a24 := hO.al hy (k := 24#u64) (by simp) (by simp)
    exact ⟨by rw [L.mem_wr_ne a8 a16 (by omega), L.mem_wr_ne a0 a16 (by omega)],
      by rw [L.mem_wr_ne a8 a24 (by omega), L.mem_wr_ne a0 a24 (by omega)]⟩
  · obtain ⟨v8, -, -⟩ := vals hO hx0
    obtain ⟨-, -, e16, e24⟩ := other_keep (st := st) (s := L.wr s0 x0 w0) (v := w1) hO hx0 hy hyx
      (hO.al hx0 (k := 8#u64) (by simp) (by simp)) ⟨by omega, by omega⟩
    obtain ⟨-, -, f16, f24⟩ := other_keep (st := st) (s := s0) (v := w0) hO hx0 hy hyx (hO.al0 hx0)
      ⟨by omega, by omega⟩
    exact ⟨e16.trans f16, e24.trans f24⟩

/-- (gen 30) The frame cap `c` mapped at `asid` / `va` (the cap FL4's `ARMPageMap` writes). -/
def frMapA : capability.Cap → U64 → U64 → capability.Cap
  | .Frame p sz rt d _ e _ _, asid, va => .Frame p sz rt d true e asid va
  | c, _, _ => c

/-! ## The restart and the in-place cap write -/

variable {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}

/-- (gen 22) **The restart site** (the case hypotheses of `JEntA.restartA` and the relation's slots in `OS`, as
`restart_setcapA` takes them), bundled. -/
structure RsSiteA (Z : XSetsA) (H : Heap) (OS Ac Pp Tb : Set U64) (Lv : U64 → Nat) (s : S) : Prop where
  pl : ∃ (Rp Nt : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (sp : U64),
    SysPlace st H Z.Cs H.frame Rp Nt OS s extra sp
  sym : SymL st H Z.Cs s
  run : Runnable (L.mem s (stA (L.curW s)))
  cur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
    L.mem s (scA (L.curW s)) ∈ Ac
  vs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s)
  vc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64
  sub : ∀ y, IsSlotA Z.th y → y ∈ OS

set_option maxHeartbeats 2000000 in
/-- **The caller's restart and the in-place cap write, with `JAtZAX` after them** (module docstring). -/
theorem restart_setcapJA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    {c : capability.Cap} {sc : Fl4SpecA64.Cap} (hEnc : CapRt.EncWf c) (hca : CapRelA c sc)
    (hrt : RootSetA (capAtA (L.mem s) (cslotAddrA cte)) c := by root_nr)
    (hpt : PtSetE Z.th (L.mem s) (cslotAddrA cte) c := by pt_nr) :
    ∃ x s2 σ2, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      obj.Slot.set_cap st (cslotAddrA cte) (L.wr s (stA (L.curW s)) sched.TS_RESTART) c = ok s2 ∧
      ((), σ2) ∈ (Fl4SpecA64.setCap (Z := Unit) sc cte (stUpdA σ σ.curThread x .restart)).1 ∧
      SpecSlotA (stUpdA σ σ.curThread x .restart) σ2 ∧ L.ksb s2 = L.ksb s ∧
      VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s2) (L.ksb s2) σ2 ∧ L.cpu s2 = L.cpu s ∧
      WritesIn st (L.wr s (stA (L.curW s)) sched.TS_RESTART) s2 (W7.CapW H.tcbs {b | InOS OS b} ∅) ∧
      (TreeA st OS Z.G.chains Z.G.par s → (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) →
        c ≠ .Null → capA st s (cslotAddrA cte) ≠ .Null → UA c (capA st s (cslotAddrA cte)) → CapObjOkA Z c →
        PtSrcA Z.th Z.S1 Z.T2 (L.mem s) c →
        JAtZAX (L := L) AR Z s2 a σ2 m ∧ TreeA st OS Z.G.chains Z.G.par s2) ∧
      SlotFrA (L := L) OS (cslotAddrA cte) c s s2 := by
  obtain ⟨⟨Rp, Nt, extra, sp, P⟩, Y, hrun, hcur, hvs, hvc, hsub⟩ := RS
  obtain ⟨x, hkx, hst, hset, E1, -, hOK, -, -⟩ := E.restartA P Y hrun hcur hvs hvc
  obtain ⟨w0, w1, hen, hd⟩ := CapRt.decode_encode _ hEnc
  have hO := E1.sys.ent.os
  have a0x := hO.al0 hos
  have a8x := hO.al hos (k := 8#u64) (by simp) (by simp)
  obtain ⟨v8, -, -⟩ := vals hO hos
  have hw2 : WritesIn st (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (L.wr (L.wr (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA cte) w0) (wa (cslotAddrA cte) 8#u64) w1)
      (W7.CapW H.tcbs {b | InOS OS b} ∅) := by
    have := W7.obj.Slot.set_cap.capw (st := st) (s := L.wr s (stA (L.curW s)) sched.TS_RESTART) (c := c)
      (osw hO hos)
    rw [set_cap_eq hen, WP.spec_ok] at this
    exact this
  have hcpu1 : L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.cpu s := L.cpu_wr _ _ _
  generalize hs1 : L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at hw2 E1 hst hOK hcpu1 ⊢
  generalize hs2 : L.wr (L.wr s1 (cslotAddrA cte) w0) (wa (cslotAddrA cte) 8#u64) w1 = s2 at hw2
  have hksb : L.ksb s2 = L.ksb s := hw2.1.trans (by rw [← hs1]; exact L.ksb_wr _ _ _)
  have hcx : capAtA (L.mem s2) (cslotAddrA cte) = c := by
    have hd' := hd
    unfold capAtA
    rw [← hs2, L.mem_wr_ne a8x a0x (by omega), L.mem_wr_same a0x, L.mem_wr_same a8x]
    rw [CapRt.decode_eq] at hd'
    exact okinj hd'
  have hcapo : ∀ y, IsSlotA Z.th y → y ≠ cslotAddrA cte → capAtA (L.mem s2) y = capAtA (L.mem s1) y := by
    intro y hy hne
    rw [capAtA_eq, capAtA_eq, ← hs2]
    exact capA_wr2_other hO hos (hsub y hy) hne
  have hFr : SlotFrA (L := L) OS (cslotAddrA cte) c s s2 :=
    SlotFrA.keepL hOK ⟨hcx, fun y hy => by rw [← hs2]; exact slotFr_wr2A hO hos hy⟩
  obtain ⟨o, hσ2, hSR, HS⟩ := StateRelA.setAbsA E1.j.1.st E1.j.1.place hab (by rw [hcx]; exact hca) hcapo
  have hW2 : ∀ b, W7.CapW H.tcbs {b | InOS OS b} ∅ b → ¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s1) b := by
    intro b hb hf
    obtain ⟨hno, hnt⟩ := E1.ap.vs b hf
    rcases hb with ⟨t, ht, K, hK, rfl⟩ | ⟨hin, -⟩
    · have hfit := (E1.sq.tcbs t ht).fits
      simp only [Nat.reducePow] at hfit
      rcases hnt t ht with h | h <;> rw [wa_valm] at h <;> omega
    · exact hno hin
  refine ⟨x, s2, _, hkx, hst, hset, by rw [← hs2]; exact set_cap_eq hen, hσ2, HS, hksb,
    ((E1.j.1.vs).of_writesIn hw2 hW2 ((E1.j.1.vs).foot_alignedA E1.vsLeafA.1)).of_specSlot HS HS.asid,
    hw2.2.1.trans hcpu1, hw2, ?_, hFr⟩
  intro hT hnul hcn hc0 hua hok hptc
  have hP1 := E1.j.1.place
  have hcs : IsSlotA Z.th (cslotAddrA cte) := hab.isSlot hP1
  have hc1 : capA st s1 (cslotAddrA cte) = capA st s (cslotAddrA cte) := hOK.capA hos
  have hT2 : TreeA st OS Z.G.chains Z.G.par s2 := by
    rw [← hs2]; exact (hT.keepO hOK).set_cap hO hos hd hcn (by rw [hc1]; exact hc0) (by rw [hc1]; exact hua)
  have C1 := E1.j.1.cdt
  have hC : CdtRelA st Z.th s2 (setObjA (stUpdA σ σ.curThread x .restart) cte.1 o) Z.G :=
    CdtRelA.mkA (cdtTree_of hT2 hsub fun y hy hn => by
        rw [← hs2, capA_wr2_other hO hos hy (fun e => hn (e ▸ hcs)), hOK.capA hy]; exact hnul y hy hn)
      C1.cdt C1.cdt_slot
      (fun sl hsl => by rw [← hs2, revA_wr2A hO hos (hsub _ (hsl.isSlot hP1))]; exact C1.orig sl hsl)
      C1.par_slot C1.po
  refine ⟨E1.j.of_slotWrites hw2 (fun b hb hf => footN_offA E1 b hf hb)
    (FootNA.aligned E1.j.1 (bxi_nodes E1.sys.ent.bxi) E1.scAl E1.ap.vcAl) Z.G HS hSR hC (fun y hy => ?_)
      (PtClosedA.of_set (x := cslotAddrA cte)
        (hptc.congr fun y hy => by rw [capAtA_eq, capAtA_eq, hOK.capA (hsub y hy)]) hcx hcapo
        (by have h0 := hrt; rw [capAtA_eq] at h0 ⊢; rwa [hOK.capA hos])
        (PtSetE.congr (fun y hy => by rw [capAtA_eq, capAtA_eq, hOK.capA (hsub y hy)]) (AbsSlotA.isSlot E1.j.1.place hab) hpt)), hT2⟩
  by_cases hne : y = cslotAddrA cte
  · subst hne; rw [hcx]; exact hok
  · rw [hcapo y hy hne]; exact E1.j.capObj hy

/-! ## The descriptor write -/

/-- **`JAtZAX` across the descriptor write** (module docstring). -/
theorem JAtZAX.of_pteWriteA (J : JAtZAX (L := L) AR Z s a σ m) {p i : U64} (hp : p ∈ Z.S1)
    (T : TabOffA (L := L) Z m s p) (hi : i.val < 512) (hfa : ∀ w, FootA (L := L) Z s w → Aligned w)
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hm : ∀ w, Aligned w → w ≠ peAF p i → L.mem s' w = L.mem s w)
    {t' : Fl4SpecA64.PT} (hms : MsA (ptSetA σ (specPtr p) t') σ')
    {S1' : Set U64} {Lv' : U64 → Nat} (hT : ∀ q ∈ S1', q ∈ Z.S1 ∨ (q ∉ S2PgE Z.X Z.T2 ∧ q ∉ Z.Y))
    (hroot : ∀ q ∈ Z.S1, Z.Lv q = 0 → q ∈ S1' ∧ Lv' q = 0)
    (VR : VsRelA Z.Pp S1' Lv' Z.X Z.Y (L.mem s') (L.ksb s') σ')
    (VU : VsUniqA Z.th Z.Pp S1' Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') (L.ksb s') σ') :
    JAtZAX (L := L) AR { Z with S1 := S1', Lv := Lv' } s' a σ' m := by
  obtain ⟨ms, rfl⟩ := hms
  have hk : ∀ q, q ≠ specPtr p →
      ({ ptSetA σ (specPtr p) t' with machineState := ms } : Fl4SpecA64.State Unit).kheap q = σ.kheap q :=
    fun q hq => by show (ptSetA σ (specPtr p) t').kheap q = _; rw [ptSetA_kheap, if_neg hq]
  have hpS : p ∉ S2PgE Z.X Z.T2 := fun h => (J.1.ext.pgd p h).1 (Or.inr (Or.inl hp))
  have hpP : p ∉ Z.Pp := fun h => by
    obtain ⟨_, h1, -⟩ := J.1.vs.pool p h
    obtain ⟨_, h2, -⟩ := J.1.vs.pt p hp
    rw [h1] at h2; cases h2
  refine JAtZAX.of_tabWriteA (σ' := { ptSetA σ (specPtr p) t' with machineState := ms }) J T hi (fun w h => hfa w (FootA.s1_monoA h)) hks hcpu hm
    (SpecGlobA.ofKey rfl) rfl rfl hk ?_ hroot VR
    (J.1.ext.of_tabWriteA (fun b hb => hm b (hfa b (.nslot b (.ext b hb)))
      fun e => T.mem i hi (e ▸ .nslot b (.ext b hb))) hpS hpP rfl hk hT) VU
  intro ko e hx
  have e' : (ptSetA σ (specPtr p) t').kheap (specPtr p) = some ko := e
  rw [ptSetA_kheap, if_pos rfl] at e'
  cases e'
  rcases hx with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- (Stage 5) **A non-table descriptor written into a Stage-1 table** (a frame map): the ghosts are kept and
`VsUniqA` follows from `VsUniqA.of_shrink` (the new entry is not a table descriptor by the new relation). -/
theorem JAtZAX.of_pteWriteLeafA (J : JAtZAX (L := L) AR Z s a σ m) {p i : U64} (hp : p ∈ Z.S1)
    (T : TabOffA (L := L) Z m s p) (hi : i.val < 512) (hfa : ∀ w, FootA (L := L) Z s w → Aligned w)
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hm : ∀ w, Aligned w → w ≠ peAF p i → L.mem s' w = L.mem s w)
    {t' : Fl4SpecA64.PT} (hms : MsA (ptSetA σ (specPtr p) t') σ')
    (VR : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s') (L.ksb s') σ')
    (hnt : ∀ ppn, Fl4SpecA64.ptApply t' i.bv ≠ .pageTablePTE ppn) :
    JAtZAX (L := L) AR Z s' a σ' m := by
  obtain ⟨ms, hσ'⟩ := hms
  subst hσ'
  have hpP : p ∉ Z.Pp := fun h => by
    obtain ⟨_, h1, -⟩ := J.1.vs.pool p h
    obtain ⟨_, h2, -⟩ := J.1.vs.pt p hp
    rw [h1] at h2; cases h2
  have hk : ∀ q, q ≠ specPtr p →
      ({ ptSetA σ (specPtr p) t' with machineState := ms } : Fl4SpecA64.State Unit).kheap q = σ.kheap q :=
    fun q hq => by show (ptSetA σ (specPtr p) t').kheap q = _; rw [ptSetA_kheap, if_neg hq]
  have hkp : ({ ptSetA σ (specPtr p) t' with machineState := ms } : Fl4SpecA64.State Unit).kheap (specPtr p) =
      some (.archObj (.pageTable t')) := by
    show (ptSetA σ (specPtr p) t').kheap (specPtr p) = _; rw [ptSetA_kheap, if_pos rfl]
  have H : SameA (L := L) { Z with S1 := ∅ } s s' :=
    ⟨hks, hcpu, fun w hw => hm w (hfa w (FootA.s1_monoA hw)) fun e => T.mem i hi (e ▸ hw)⟩
  have VR2 : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s') (L.ksb s) { ptSetA σ (specPtr p) t' with machineState := ms } := by
    rw [← hks]; exact VR
  have VU : VsUniqA Z.th Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') (L.ksb s')
      { ptSetA σ (specPtr p) t' with machineState := ms } := by
    rw [hks]
    refine J.1.vsu.of_shrink J.1.ext J.1.vs ?_ ?_ (fun b hb => H.mem b hb.foot)
      ⟨rfl, fun q hq => hk _ (fun e => hpP (specPtr_inj e ▸ hq))⟩
      (PtClosedA.of_cap fun y hy => Or.inl (H.cap (Or.inl hy)))
    · intro b hb
      exact Or.inl (H.mem b (.nslot b (.ext b (hb.word.foot J.1.ext.xal))))
    · intro b hb
      by_cases hbe : b = peAF p i
      · exact Or.inr (hb.notTab_of_rel VR2 hbe hp hi hkp hnt)
      · obtain ⟨tag, sh, t, j, -, ht, -, hj, hbt⟩ := hb
        subst hbt
        exact Or.inl (hm _ (peAF_alignedA (S1TabA.mod4k J.1.vs ht) hj) hbe)
  exact (J.of_pteWriteA hp T hi hfa hks hcpu hm ⟨ms, rfl⟩ (S1' := Z.S1) (Lv' := Z.Lv) (fun q hq => Or.inl hq)
    (fun q hq hl => ⟨hq, hl⟩) VR VU)

/-- **The lift's obligation** (module docstring): under the call-site MDB tree at `OS`, the null non-relation slots,
every Stage-1 table off the non-Stage-1 footprint and the extra condition `hc`, `JAtZAX` at the ghosts `Z'` and the
tree hold at the outcome (gen 23: and its `ksb` / `cpu` are the entry's, so `TabOffA` carries over, `TabOffA.liftA`;
gen 30: and the slot frame `SlotFrA` of the invoked slot `sl` written with `c`). -/
def MapJA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (m : Fl4SpecA64.McState) (s : S) (hc : Prop)
    (Z' : XSetsA) (s' : S) (a' : A) (σ' : Fl4SpecA64.State Unit) (sl : U64) (c : capability.Cap) : Prop :=
  TreeA st OS Z.G.chains Z.G.par s → (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) →
    (∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) → hc →
    JAtZAX (L := L) AR Z' s' a' σ' m ∧ TreeA st OS Z.G.chains Z.G.par s' ∧ L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
      SlotFrA (L := L) OS sl c s s'

/-- **The descriptor write after `restart_setcapJA`** (module docstring). -/
theorem map_finJA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) {s2 s3 : S} {σ2 σ3 : Fl4SpecA64.State Unit}
    (J2 : JAtZAX (L := L) AR Z s2 a σ2 m) (hT2 : TreeA st OS Z.G.chains Z.G.par s2)
    (hks2 : L.ksb s2 = L.ksb s) (hcpu2 : L.cpu s2 = L.cpu s)
    {p i : U64} (hp : p ∈ Z.S1) (T : TabOffA (L := L) Z m s p) (hi : i.val < 512)
    (hks : L.ksb s3 = L.ksb s2) (hcpu : L.cpu s3 = L.cpu s2)
    (hm : ∀ w, Aligned w → w ≠ peAF p i → L.mem s3 w = L.mem s2 w)
    {t' : Fl4SpecA64.PT} (hms : MsA (ptSetA σ2 (specPtr p) t') σ3)
    {S1' : Set U64} {Lv' : U64 → Nat} (hT : ∀ q ∈ S1', q ∈ Z.S1 ∨ (q ∉ S2PgE Z.X Z.T2 ∧ q ∉ Z.Y))
    (hroot : ∀ q ∈ Z.S1, Z.Lv q = 0 → q ∈ S1' ∧ Lv' q = 0)
    (VR : VsRelA Z.Pp S1' Lv' Z.X Z.Y (L.mem s3) (L.ksb s3) σ3)
    (VU : VsUniqA Z.th Z.Pp S1' Z.X Z.Y Z.T2 Z.Sh2 (L.mem s3) (L.ksb s3) σ3)
    {sl : U64} {c : capability.Cap} (F2 : SlotFrA (L := L) OS sl c s s2) (hsl : sl ∈ OS) :
    JAtZAX (L := L) AR { Z with S1 := S1', Lv := Lv' } s3 a σ3 m ∧ TreeA st OS Z.G.chains Z.G.par s3 ∧
      L.ksb s3 = L.ksb s ∧ L.cpu s3 = L.cpu s ∧ SlotFrA (L := L) OS sl c s s3 := by
  have hN : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (L.nodeAt s2 c o) :=
    fun c hc o h1 h2 => by rw [nodeAt_ksb hks2]; exact bxi_nodes E.sys.ent.bxi c hc o h1 h2
  have hK := osKeep_tabWriteA E.sys.ent.os (E.ap.vs _ (.pt p i hp hi)).1 hm
  exact ⟨J2.of_pteWriteA hp (T.of_ksA hks2 hcpu2) hi (FootA.aligned J2.1 hN E.scAl E.ap.vcAl) hks hcpu hm hms hT hroot VR VU,
    hT2.keepO hK, hks.trans hks2, hcpu.trans hcpu2, F2.keepR hsl hK⟩

/-- (Stage 5) **`map_finJA` for a non-table descriptor** (a frame map): the ghosts are kept, `VsUniqA` follows from the
new relation (`JAtZAX.of_pteWriteLeafA`). -/
theorem map_finJA_leaf (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) {s2 s3 : S}
    {σ2 σ3 : Fl4SpecA64.State Unit}
    (J2 : JAtZAX (L := L) AR Z s2 a σ2 m) (hT2 : TreeA st OS Z.G.chains Z.G.par s2)
    (hks2 : L.ksb s2 = L.ksb s) (hcpu2 : L.cpu s2 = L.cpu s)
    {p i : U64} (hp : p ∈ Z.S1) (T : TabOffA (L := L) Z m s p) (hi : i.val < 512)
    (hks : L.ksb s3 = L.ksb s2) (hcpu : L.cpu s3 = L.cpu s2)
    (hm : ∀ w, Aligned w → w ≠ peAF p i → L.mem s3 w = L.mem s2 w)
    {t' : Fl4SpecA64.PT} (hms : MsA (ptSetA σ2 (specPtr p) t') σ3)
    (VR : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s3) (L.ksb s3) σ3)
    (hnt : ∀ ppn, Fl4SpecA64.ptApply t' i.bv ≠ .pageTablePTE ppn)
    {sl : U64} {c : capability.Cap} (F2 : SlotFrA (L := L) OS sl c s s2) (hsl : sl ∈ OS) :
    JAtZAX (L := L) AR Z s3 a σ3 m ∧ TreeA st OS Z.G.chains Z.G.par s3 ∧
      L.ksb s3 = L.ksb s ∧ L.cpu s3 = L.cpu s ∧ SlotFrA (L := L) OS sl c s s3 := by
  have hN : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (L.nodeAt s2 c o) :=
    fun c hc o h1 h2 => by rw [nodeAt_ksb hks2]; exact bxi_nodes E.sys.ent.bxi c hc o h1 h2
  have hK := osKeep_tabWriteA E.sys.ent.os (E.ap.vs _ (.pt p i hp hi)).1 hm
  exact ⟨J2.of_pteWriteLeafA hp (T.of_ksA hks2 hcpu2) hi (FootA.aligned J2.1 hN E.scAl E.ap.vcAl) hks hcpu hm hms VR hnt,
    hT2.keepO hK, hks.trans hks2, hcpu.trans hcpu2, F2.keepR hsl hK⟩

end

end

end Fl4ProofsA64.P3
